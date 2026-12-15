package org.modalowl;

import java.io.StringWriter;
import java.util.*;
import java.util.function.Predicate;
import java.util.regex.*;
import org.semanticweb.owlapi.manchestersyntax.renderer.ManchesterOWLSyntaxObjectRenderer;
import org.semanticweb.owlapi.manchestersyntax.renderer.ManchesterOWLSyntaxPrefixNameShortFormProvider;
import org.semanticweb.owlapi.model.*;
import org.semanticweb.owlapi.util.ShortFormProvider;

/** Rewrite only complete Manchester tokens. Quoted names, IRIs, comments and
 * annotation strings retain their original spelling, escapes and whitespace. */
final class Manchester {
    // The quoted alternatives are disjoint. Possessive repetition keeps long
    // labels and comments from using a regex stack frame per character.
    private static final Pattern TOKENS = Pattern.compile(
        "#[^\r\n]*|<[^\\s<>]*>|\"(?:\\\\.|[^\"\\\\])*+\"|'(?:\\\\.|[^'\\\\])*+'|[^\\s(){}\\[\\],<>\"'#]+|\\S");
    static final String ROLE = "<" + Compiler.MODAL_ROLE + ">";
    private static final String POSSIBLY = "possibly", NECESSARILY = "necessarily";
    static final Set<String> MODAL = Set.of(POSSIBLY,NECESSARILY);
    private static final Set<String> QUANTIFIERS = Set.of("some","value","only");
    private static final Set<String> COUNTS = Set.of("min","max","exactly");
    private static final Set<String> ENDS = Set.of(")","]","}",",","and","or","subclassof","equivalentto","disjointwith");
    private static final Set<String> FRAMES = Set.of("class:","objectproperty:","dataproperty:","individual:",
        "datatype:","annotationproperty:");

    static String quoted(String name) { return MODAL.contains(name) ? "'" + name + "'" : name; }

    private static String annotations(OWLAxiom ax, ShortFormProvider names) {
        if (!ax.isAnnotated()) return "";
        StringJoiner result = new StringJoiner(", ","Annotations: ","\n        ");
        for (OWLAnnotation annotation : ax.getAnnotations()) result.add(render(annotation,names));
        return result.toString();
    }

    private static String frame(OWLClassExpression subject, ShortFormProvider names) {
        String text = render(subject,names);
        return subject instanceof OWLObjectOneOf ? text : "(" + text + ")";
    }

    // Supply the anonymous frames and annotated sections omitted by OWLAPI 4.
    static String generalAxioms(OWLOntology o, OWLDocumentFormat format) {
        ShortFormProvider names = new ManchesterOWLSyntaxPrefixNameShortFormProvider(format) {
            @Override public String getShortForm(OWLEntity entity) {
                String name = super.getShortForm(entity);
                // OWLAPI resolves a reference using the spelling in its declaration.
                return MODAL.contains(name) ? ":" + name : name;
            }
        };
        StringBuilder out = new StringBuilder();
        for (var ax : new TreeSet<>(o.getAxioms(AxiomType.DISJOINT_UNION))) {
            if (!ax.isAnnotated()) continue;
            out.append("\nClass: ").append(names.getShortForm(ax.getOWLClass()))
                .append("\n    DisjointUnionOf: ").append(annotations(ax,names));
            StringJoiner parts = new StringJoiner(", ");
            for (OWLClassExpression c : ax.getClassExpressions()) parts.add(render(c,names));
            out.append(parts).append('\n');
        }
        for (var ax : new TreeSet<>(o.getAxioms(AxiomType.INVERSE_OBJECT_PROPERTIES))) {
            if (!ax.isAnnotated()) continue;
            out.append("\nObjectProperty: ").append(render(ax.getFirstProperty(),names))
                .append("\n    InverseOf: ").append(annotations(ax,names))
                .append(render(ax.getSecondProperty(),names)).append('\n');
        }
        for (OWLSubClassOfAxiom ax : new TreeSet<>(o.getAxioms(AxiomType.SUBCLASS_OF))) {
            if (!ax.getSubClass().isAnonymous()) continue;
            boolean reverse = !ax.getSuperClass().isAnonymous();
            String left = frame(ax.getSubClass(),names);
            String right = render(ax.getSuperClass(),names);
            out.append("\nClass: ").append(reverse ? right : left)
                .append(reverse ? "\n    SuperClassOf: " : "\n    SubClassOf: ")
                .append(annotations(ax,names)).append(reverse ? left : right).append('\n');
        }
        for (OWLClassAxiom ax : new TreeSet<>(o.getGeneralClassAxioms())) {
            if (!(ax instanceof OWLNaryClassAxiom)) continue;
            Set<OWLClassExpression> classes = ((OWLNaryClassAxiom)ax).getClassExpressions();
            if (classes.size() != 2 || !classes.stream().allMatch(OWLClassExpression::isAnonymous)) continue;
            out.append(ax instanceof OWLEquivalentClassesAxiom ? "\nEquivalentClasses: " : "\nDisjointClasses: ")
                .append(annotations(ax,names));
            StringJoiner operands = new StringJoiner(", ");
            for (OWLClassExpression c : classes) operands.add(render(c,names));
            out.append(operands).append('\n');
        }
        for (OWLHasKeyAxiom key : new TreeSet<>(o.getAxioms(AxiomType.HAS_KEY))) {
            if (!key.getClassExpression().isAnonymous()) continue;
            out.append("\nClass: ").append(frame(key.getClassExpression(),names))
                .append("\n    HasKey: ").append(annotations(key,names));
            StringJoiner properties = new StringJoiner(", ");
            for (OWLPropertyExpression p : key.getPropertyExpressions()) properties.add(render(p,names));
            out.append(properties).append('\n');
        }
        return out.toString();
    }

    // Let the stock reader resolve prefixes, individuals, annotations and
    // fillers. A temporary equivalence carries the anonymous frame subject
    // through parsing. It never becomes part of the returned ontology.
    static String expandHeaders(String text, List<IRI> headers) {
        Matcher tokens = TOKENS.matcher(text);
        StringBuilder out = new StringBuilder();
        int pos = 0;
        boolean header = false;
        while (tokens.find()) {
            String token = tokens.group();
            if (token.startsWith("#")) continue;
            if (header && (token.equals("{") || token.equals("("))) {
                IRI id = IRI.create("urn:uuid:" + UUID.randomUUID());
                headers.add(id);
                out.append(text,pos,tokens.start()).append(id.toQuotedString()).append("\n    EquivalentTo: ");
                pos = tokens.start();
            }
            header = token.equalsIgnoreCase("Class:");
        }
        return headers.isEmpty() ? text : out.append(text,pos,text.length()).toString();
    }

    static void restoreHeaders(OWLOntology o, List<IRI> headers) {
        OWLOntologyManager m = o.getOWLOntologyManager();
        OWLDataFactory df = m.getOWLDataFactory();
        for (IRI id : headers) {
            OWLClass temp = df.getOWLClass(id);
            Set<OWLEquivalentClassesAxiom> defs = o.getEquivalentClassesAxioms(temp);
            Set<OWLSubClassOfAxiom> axioms = o.getSubClassAxiomsForSubClass(temp);
            Set<OWLHasKeyAxiom> keys = o.getHasKeyAxioms(temp);
            Set<OWLAxiom> remove = new HashSet<>(o.getDeclarationAxioms(temp));
            remove.addAll(defs);
            remove.addAll(axioms);
            remove.addAll(keys);
            if (defs.size() != 1 || (axioms.isEmpty() && keys.isEmpty()) || !remove.containsAll(o.getReferencingAxioms(temp)))
                throw new OWLRuntimeException("An anonymous class frame requires a SubClassOf or HasKey section.");
            OWLClassExpression lhs = defs.iterator().next().getClassExpressionsMinus(temp).iterator().next();
            m.removeAxioms(o,remove);
            for (OWLSubClassOfAxiom ax : axioms)
                m.addAxiom(o,df.getOWLSubClassOfAxiom(lhs,ax.getSuperClass(),ax.getAnnotations()));
            for (OWLHasKeyAxiom key : keys)
                m.addAxiom(o,df.getOWLHasKeyAxiom(lhs,key.getPropertyExpressions(),key.getAnnotations()));
        }
    }

    /** Keep the private encoding out of both editor text and profile diagnostics. */
    static String render(OWLObject object, ShortFormProvider names) {
        StringWriter out = new StringWriter();
        object.accept(new ManchesterOWLSyntaxObjectRenderer(out,names) {
            @Override public void visit(OWLObjectSomeValuesFrom e) {
                if (Compiler.modal(e.getProperty())) unary(POSSIBLY,e.getFiller());
                else super.visit(e);
            }
            @Override public void visit(OWLObjectAllValuesFrom e) {
                if (Compiler.modal(e.getProperty())) unary(NECESSARILY,e.getFiller());
                else super.visit(e);
            }
            private void unary(String keyword, OWLClassExpression operand) {
                write(keyword);
                write(' ');
                if (operand.isAnonymous()) write('(');
                operand.accept(this);
                if (operand.isAnonymous()) write(')');
            }
            @Override public void visit(OWLObjectComplementOf e) {
                if (e.getOperand().isAnonymous()) { super.visit(e); return; }
                write("not ");
                e.getOperand().accept(this);
            }
        });
        return out.toString().trim();
    }

    /** Offsets produced by OWLAPI refer to the expanded restriction. Map them
     * back to the text a user typed for error highlighting in the native editor. */
    static final class Translation {
        final String text;
        private final List<Edit> edits;
        Translation(String text, List<Edit> edits) { this.text = text; this.edits = edits; }
        boolean changed() { return !edits.isEmpty(); }
        int sourceOffset(int offset) {
            int shift = 0;
            for (Edit e : edits) {
                if (offset < e.start) break;
                if (offset < e.end) return e.originalStart;
                shift = e.end - e.originalEnd;
            }
            return Math.min(text.length(),Math.max(0,offset)) - shift;
        }
    }
    private static final class Edit {
        final int start, end, originalStart, originalEnd;
        Edit(int start, int end, int originalStart, int originalEnd) {
            this.start = start; this.end = end;
            this.originalStart = originalStart; this.originalEnd = originalEnd;
        }
    }

    static String read(String text) { return translate(text,name -> false).text; }

    static Translation translate(String text, Predicate<String> knownName) {
        if (!text.contains(POSSIBLY) && !text.contains(NECESSARILY))
            return new Translation(text,Collections.emptyList());
        List<String> words = new ArrayList<>();
        List<Integer> starts = new ArrayList<>(), stops = new ArrayList<>();
        Matcher tokens = TOKENS.matcher(text);
        while (tokens.find()) {
            if (tokens.group().startsWith("#")) continue;
            words.add(tokens.group());
            starts.add(tokens.start());
            stops.add(tokens.end());
        }
        int n = words.size();
        // Protégé displays stand-alone entities without quotes and OWLAPI
        // omits the default prefix in frames. Preserve a known name where
        // an operator cannot have an operand, including in older exports.
        Set<String> declared = new HashSet<>();
        for (int i = 1; i < n; i++)
            if (MODAL.contains(words.get(i)) && FRAMES.contains(words.get(i-1).toLowerCase(Locale.ROOT)))
                declared.add(words.get(i));
        boolean[] operator = new boolean[n];
        int[] end = new int[n], closing = new int[n];
        Deque<Integer> brackets = new ArrayDeque<>();
        // Compute the extent of one unary operand. OWLAPI requires parentheses
        // around a restriction used as another restriction's filler.
        for (int i = n-1; i >= 0; i--) {
            String w = words.get(i);
            end[i] = i;
            if (w.equals(")") || w.equals("}") || w.equals("]")) brackets.push(i);
            else if (w.equals("(") || w.equals("{") || w.equals("[")) {
                if (!brackets.isEmpty()) end[i] = brackets.pop();
            } else {
                if (MODAL.contains(w)) {
                    String next = i+1 < n ? words.get(i+1).toLowerCase(Locale.ROOT) : "";
                    if (i+1 == n || endsOperand(next) || QUANTIFIERS.contains(next) || COUNTS.contains(next)
                            || next.equals("self")) {
                        if (!declared.contains(w) && !knownName.test(w))
                            throw new IllegalArgumentException("Missing operand after " + w);
                    } else {
                        operator[i] = true;
                        end[i] = end[i+1];
                        closing[end[i]]++;
                        continue;
                    }
                }
                if (i+1 < n && (w.equalsIgnoreCase("not") || words.get(i+1).equals("["))) {
                    end[i] = end[i+1];
                } else if (i+1 < n && w.equalsIgnoreCase("inverse")) {
                    // OWLAPI renders inverse properties as "inverse (p)".
                    end[i] = restrictionEnd(words,end,end[i+1]);
                } else if (i+1 < n && (words.get(i+1).startsWith("@") || words.get(i+1).startsWith("^^"))) {
                    end[i] = i+1;
                    if (words.get(i+1).equals("^^") && i+2 < n) end[i]++;
                } else end[i] = restrictionEnd(words,end,i);
            }
        }
        List<Edit> edits = new ArrayList<>();
        StringBuilder out = new StringBuilder();
        int pos = 0;
        for (int i = 0; i < n; i++) {
            out.append(text,pos,starts.get(i));
            if (operator[i]) {
                int start = out.length();
                out.append('(').append(ROLE).append(words.get(i).equals(POSSIBLY) ? " some (" : " only (");
                edits.add(new Edit(start,out.length(),starts.get(i),stops.get(i)));
            } else out.append(words.get(i));
            if (closing[i] > 0) {
                int start = out.length();
                for (int j = 0; j < closing[i]; j++) out.append("))");
                edits.add(new Edit(start,out.length(),stops.get(i),stops.get(i)));
            }
            pos = stops.get(i);
        }
        return new Translation(out.append(text,pos,text.length()).toString(),edits);
    }

    private static boolean endsOperand(String token) {
        return ENDS.contains(token.toLowerCase(Locale.ROOT)) || token.endsWith(":");
    }

    private static int restrictionEnd(List<String> words, int[] end, int property) {
        int n = words.size();
        if (property+1 >= n) return property;
        String keyword = words.get(property+1).toLowerCase(Locale.ROOT);
        if (keyword.equals("self")) return property+1;
        if (property+2 < n && QUANTIFIERS.contains(keyword)) return end[property+2];
        if (property+2 < n && COUNTS.contains(keyword))
            return property+3 < n && !endsOperand(words.get(property+3)) ? end[property+3] : property+2;
        return property;
    }

    static String write(String text, Set<String> roleNames) {
        Matcher m = TOKENS.matcher(text);
        List<int[]> spans = new ArrayList<>();
        List<String> tokens = new ArrayList<>();
        while (m.find()) {
            spans.add(new int[]{m.start(),m.end()});
            tokens.add(m.group());
        }
        StringBuilder out = new StringBuilder();
        int pos = 0;
        for (int i = 0; i < tokens.size(); i++) {
            // All operators in this input are still encoded as restrictions.
            // A bare spelling here is an entity in the default namespace.
            if (MODAL.contains(tokens.get(i))) {
                out.append(text,pos,spans.get(i)[0]).append(':');
                pos = spans.get(i)[0];
                continue;
            }
            if (!roleNames.contains(tokens.get(i))) continue;
            if (i > 0 && tokens.get(i-1).equals("ObjectProperty:")) {
                out.append(text,pos,spans.get(i-1)[0]);
                pos = spans.get(i)[1];
            } else if (i+1 < tokens.size() && Set.of("some","only").contains(tokens.get(i+1))) {
                out.append(text,pos,spans.get(i)[0]).append(tokens.get(i+1).equals("some") ? POSSIBLY : NECESSARILY);
                pos = spans.get(++i)[1];
            }
        }
        return out.append(text,pos,text.length()).toString();
    }
}

package org.modalowl;

import java.awt.Color;
import java.awt.Component;
import java.awt.Container;
import java.io.File;
import java.nio.file.*;
import java.util.*;
import java.util.concurrent.CountDownLatch;
import java.util.concurrent.FutureTask;
import java.util.concurrent.TimeUnit;
import javax.swing.*;
import javax.swing.event.DocumentEvent;
import javax.swing.event.DocumentListener;
import javax.swing.text.AttributeSet;
import javax.swing.text.Element;
import javax.swing.text.StyleConstants;
import javax.swing.text.StyledDocument;
import org.protege.editor.core.ProtegeManager;
import org.protege.editor.core.ui.workspace.WorkspaceViewsTab;
import org.protege.editor.owl.*;
import org.protege.editor.owl.model.*;
import org.protege.editor.owl.model.event.EventType;
import org.protege.editor.owl.model.event.OWLModelManagerListener;
import org.protege.editor.owl.model.inference.OWLReasonerManager;
import org.protege.editor.owl.model.inference.ProtegeOWLReasonerInfo;
import org.protege.editor.owl.model.inference.ReasonerStatus;
import org.protege.editor.owl.model.classexpression.OWLExpressionParserException;
import org.protege.editor.owl.model.io.OntologyLoader;
import org.protege.editor.owl.ui.clsdescriptioneditor.*;
import org.protege.editor.owl.ui.editor.OWLObjectEditor;
import org.protege.editor.owl.ui.frame.*;
import org.protege.editor.owl.ui.frame.cls.*;
import org.protege.editor.owl.ui.frame.individual.*;
import org.protege.editor.owl.ui.renderer.KeywordColourMap;
import org.protege.editor.owl.ui.tree.OWLObjectTreeNode;
import org.protege.editor.owl.ui.view.objectproperty.OWLObjectPropertyHierarchyViewComponent;
import org.semanticweb.owlapi.apibinding.OWLManager;
import org.semanticweb.owlapi.formats.RDFXMLDocumentFormat;
import org.semanticweb.owlapi.formats.TurtleDocumentFormat;
import org.semanticweb.owlapi.io.IRIDocumentSource;
import org.semanticweb.owlapi.io.StringDocumentSource;
import org.semanticweb.owlapi.io.StringDocumentTarget;
import org.semanticweb.owlapi.model.*;
import org.semanticweb.owlapi.reasoner.InferenceType;
import org.semanticweb.owlapi.reasoner.OWLReasoner;

public final class EditorUITest {
    private static void require(boolean condition, String message) {
        if (!condition) throw new AssertionError(message);
    }

    /** Also runs without a window server, against the actual Desktop service fields. */
    public static void headless() throws Exception {
        OWLModelManagerImpl model = new OWLModelManagerImpl();
        checkReasonerMenu(model,true);
        OWLExpressionCheckerFactory original = model.getOWLExpressionCheckerFactory();
        var originalFinder = model.getOWLEntityFinder();
        KeywordColourMap colors = new KeywordColourMap();
        try (EditorSyntax syntax = new EditorSyntax(model,colors)) {
            require(model.getOWLExpressionCheckerFactory() instanceof ModalCheckerFactory,"stock checker installation");
            for (String keyword : Manchester.MODAL)
                require(colors.get("and").equals(colors.get(keyword)),keyword + " uses the connective color");
        }
        require(model.getOWLExpressionCheckerFactory() == original,"stock checker restoration");
        require(model.getOWLEntityFinder() == originalFinder,"stock entity finder restoration");
        require(Collections.disjoint(colors.keySet(),Manchester.MODAL),"keyword color restoration");
        colors.put("possibly",colors.get("some"));
        try (EditorSyntax syntax = new EditorSyntax(model,colors)) {
            require(colors.get("some").equals(colors.get("possibly")),"preserve an existing keyword color");
        }
        require(colors.get("some").equals(colors.get("possibly")),"preserve another plugin's color on close");
        checkPropertyFilters(model);
        try (DesktopParsers first = DesktopParsers.install()) {
            try (DesktopParsers second = DesktopParsers.install()) {
                checkOpenManager("examples/weather.ttl");
                checkOpenManager("examples/crew.ttl");
                checkOpenManager("examples/crew.omn");
            }
            checkOpenManager("examples/weather.omn");
            checkActualMembership();
            OWLOntologyManager reader = OWLManager.createOWLOntologyManager();
            OWLOntology plain = reader.loadOntologyFromOntologyDocument(new StringDocumentSource(
                "@prefix owl: <http://www.w3.org/2002/07/owl#> . <urn:test:plain> a owl:Ontology ."));
            require(!(reader.getOntologyFormat(plain) instanceof ModalFormats.Format),"ordinary Turtle parser");
        }
        checkUnregistered();
        checkBlankNodeIds();
    }

    // Discover the factories through the same extension registry as the
    // Reasoner menu. Both entries must work from the single installed JAR.
    private static void checkReasonerMenu(OWLModelManager model, boolean startInBackground) throws Exception {
        OWLReasonerManager choices = model.getOWLReasonerManager();
        Map<String,String> ids = new HashMap<>();
        for (ProtegeOWLReasonerInfo info : choices.getInstalledReasonerFactories())
            if (info instanceof ReasonerInfo)
                require(ids.put(info.getReasonerName(),info.getReasonerId()) == null,"duplicate name");
        require(ids.keySet().equals(Set.of("Modal EL","Modal DL")) && new HashSet<>(ids.values()).size() == 2,
            "missing or duplicate ModalOWL entry " + ids);
        OWLOntologyManager m = OWLManager.createOWLOntologyManager();
        ModalOWL.install(m);
        OWLOntology o = m.loadOntologyFromOntologyDocument(new File("examples/actual.omn"));
        OWLDataFactory df = m.getOWLDataFactory();
        OWLObjectProperty borrows = df.getOWLObjectProperty(IRI.create("urn:library#borrows"));
        OWLObjectProperty handles = df.getOWLObjectProperty(IRI.create("urn:library#handles"));
        OWLObjectProperty marker = df.getOWLObjectProperty(Compiler.MODAL_ROLE);
        OWLNamedIndividual reader = df.getOWLNamedIndividual(IRI.create("urn:library#reader"));
        OWLNamedIndividual book = df.getOWLNamedIndividual(IRI.create("urn:library#book"));
        m.addAxioms(o,Set.of(df.getOWLSubObjectPropertyOfAxiom(borrows,handles),
            df.getOWLObjectPropertyAssertionAxiom(borrows,reader,book)));
        if (startInBackground) {
            OWLOntology active = model.getOWLOntologyManager().createOntology(o.getAxioms());
            SwingUtilities.invokeAndWait(() -> model.setActiveOntology(active));
        }
        Expressions language = new Expressions(o);
        OWLClass child = language.getOWLClass("Child");
        OWLClassExpression back = language.parse("possibly (Adult and possibly Child)");
        String previous = choices.getCurrentReasonerFactoryId();
        try {
            for (String name : List.of("Modal EL","Modal DL","Modal EL")) {
                choices.setCurrentReasonerFactoryId(ids.get(name));
                ProtegeOWLReasonerInfo info = choices.getCurrentReasonerFactory();
                require(name.equals(info.getReasonerName()) && name.equals(info.getReasonerFactory().getReasonerName()),
                    "wrong selection " + name);
                OWLReasoner reasoner = startInBackground ? startReasoner(model) : info.getReasonerFactory().createReasoner(o);
                try {
                    require(reasoner.getReasonerName().equals(name),"engine name " + name);
                    require(reasoner.getSuperObjectProperties(borrows,true).containsEntity(handles)
                        && reasoner.getObjectPropertyValues(reader,handles).containsEntity(book),"inferred property views " + name);
                    require(reasoner.getSuperObjectProperties(marker,true).isEmpty()
                        && reasoner.getObjectPropertyValues(reader,marker).isEmpty(),"browsing the internal property " + name);
                    require(reasoner.getInstances(child,false).containsEntity(language.getOWLIndividual("p")),
                        "actual instance after switching to " + name);
                    require(reasoner.getSubClasses(back,false).containsEntity(child) == name.equals("Modal DL"),
                        "packaged S4/S5 distinction for " + name);
                    if (name.equals("Modal DL")) {
                        require(!reasoner.isSatisfiable(language.parse("not owl:Thing"))
                            && reasoner.isSatisfiable(language.parse("possibly (not owl:Thing)")),
                            "the installed DL reasoner distinguishes absence from possible absence");
                    }
                    if (startInBackground) {
                        var tree = model.getOWLHierarchyManager().getInferredOWLObjectPropertyHierarchyProvider();
                        require(tree.getParents(borrows).contains(handles) && tree.getChildren(handles).contains(borrows),
                            "inferred object property tree " + name);
                        OWLAxiom law = model.getOWLDataFactory().getOWLSubClassOfAxiom(child,language.parse("possibly Adult"));
                        OWLOntology active = model.getActiveOntology();
                        require(reasoner.isEntailed(law),"expected law before editing");
                        SwingUtilities.invokeAndWait(() -> model.applyChange(new RemoveAxiom(active,law)));
                        try {
                            require(choices.getReasonerStatus() == ReasonerStatus.OUT_OF_SYNC,"buffered edit");
                            require(!startReasoner(model).isEntailed(law),"stale law after synchronization: " + name);
                        } finally { SwingUtilities.invokeAndWait(() -> model.applyChange(new AddAxiom(active,law))); }
                    }
                } finally {
                    if (startInBackground) choices.killCurrentReasoner();
                    else reasoner.dispose();
                }
            }
        } finally { choices.setCurrentReasonerFactoryId(previous); }
        System.err.println("Switched between registered Modal EL and Modal DL reasoners successfully.");
    }

    // The desktop posts completion on the Swing thread. Wait off the EDT.
    private static OWLReasoner startReasoner(OWLModelManager model) throws Exception {
        OWLReasonerManager choices = model.getOWLReasonerManager();
        CountDownLatch done = new CountDownLatch(1);
        OWLModelManagerListener listener = e -> {
            if (e.isType(EventType.ONTOLOGY_CLASSIFIED) && choices.getReasonerStatus() == ReasonerStatus.INITIALIZED)
                done.countDown();
        };
        model.addListener(listener);
        try {
            Set<InferenceType> types = EnumSet.of(InferenceType.CLASS_HIERARCHY,InferenceType.CLASS_ASSERTIONS);
            SwingUtilities.invokeAndWait(() -> require(choices.classifyAsynchronously(types),"start classification"));
            require(done.await(20,TimeUnit.SECONDS),"background classification timed out");
            OWLReasoner result = choices.getCurrentReasoner();
            require(choices.getReasonerStatus() == ReasonerStatus.INITIALIZED && result.getRootOntology().equals(model.getActiveOntology())
                && types.stream().allMatch(result::isPrecomputed),"incomplete classification in Protégé");
            return result;
        } finally { model.removeListener(listener); }
    }

    private static void checkActualMembership() throws Exception {
        OWLOntology o = OWLManager.createOWLOntologyManager()
            .loadOntologyFromOntologyDocument(new File("examples/actual.ttl"));
        Expressions expressions = new Expressions(o);
        OWLNamedIndividual p = expressions.getOWLIndividual("p");
        OWLClass child = expressions.getOWLClass("Child");
        OWLReasoner r = new ReasonerInfo.Factory().createReasoner(o);
        try {
            require(r.isConsistent() && r.getInstances(child,false).containsEntity(p),"packaged actual membership");
            require(!r.getSuperClasses(expressions.parse("{p}"),false).containsEntity(child),
                "packaged singleton subclass");
        } finally { r.dispose(); }
    }

    private static void checkPropertyFilters(OWLModelManager model) throws Exception {
        OWLDataFactory df = model.getOWLDataFactory();
        OWLObjectProperty marker = df.getOWLObjectProperty(Compiler.MODAL_ROLE);
        OWLObjectProperty ordinary = df.getOWLObjectProperty(IRI.create("urn:test#ModalOWLPossibilityMarker"));
        OWLObjectProperty top = df.getOWLTopObjectProperty();
        var hierarchy = model.getOWLHierarchyManager();
        var asserted = hierarchy.getOWLObjectPropertyHierarchyProvider();
        var inferred = hierarchy.getInferredOWLObjectPropertyHierarchyProvider();
        OWLOntology o = model.getOWLOntologyManager().createOntology(Set.of(
            df.getOWLSubClassOfAxiom(df.getOWLThing(),df.getOWLObjectSomeValuesFrom(marker,df.getOWLThing())),
            df.getOWLDeclarationAxiom(ordinary)));
        // Protégé updates hierarchy listeners synchronously on the event thread.
        SwingUtilities.invokeAndWait(() -> model.setActiveOntology(o));
        require(asserted.getChildren(top).containsAll(Set.of(marker,ordinary)),"unfiltered property list");
        var original = inferred.getFilter();
        try (EditorSyntax syntax = new EditorSyntax(model,new KeywordColourMap())) {
            require(!asserted.getChildren(top).contains(marker),"internal marker in the object property hierarchy");
            require(asserted.getChildren(top).contains(ordinary),"ordinary property with the same local name");
            require(!inferred.getFilter().test(marker) && inferred.getFilter().test(ordinary),"inferred property filter");
            var matches = model.getOWLEntityFinder().getMatchingOWLObjectProperties("*",false);
            require(matches.contains(ordinary) && !matches.contains(marker),"property search must filter by full IRI");
            asserted.setFilter(p -> !p.equals(ordinary));
            require(Collections.disjoint(asserted.getChildren(top),Set.of(marker,ordinary)),"combined view filter");
            asserted.clearFilter();
            require(!asserted.getChildren(top).contains(marker) && asserted.getChildren(top).contains(ordinary),
                "marker visible after clearing the view filter");
            asserted.setFilter(p -> !p.equals(ordinary));
        }
        require(asserted.getChildren(top).contains(marker) && !asserted.getChildren(top).contains(ordinary),
            "restore the most recent view filter on close");
        require(inferred.getFilter() == original,"restore the inferred filter on close");
    }

    private static void checkOpenManager(String file) throws Exception {
        OWLOntologyManager reader = OntologyLoader.createInterceptingManager(() -> {});
        OWLOntology opened = reader.loadOntologyFromOntologyDocument(new IRIDocumentSource(IRI.create(new File(file))));
        require(opened.containsObjectPropertyInSignature(Compiler.MODAL_ROLE),"Open parser for " + file);
        require(reader.getOntologyFormat(opened) instanceof ModalFormats.Format,"Open format for " + file);
    }

    private static void checkUnregistered() {
        for (OWLOntologyManager manager : List.of(OWLManager.createConcurrentOWLOntologyManager(),
                OWLManager.createOWLOntologyManager())) {
            manager.getOntologyParsers().forEach(factory ->
                require(!(factory instanceof ModalFormats.ParserFactory),"parser registration after last window closed"));
        }
    }

    // Long explicit blank node names exercise RDF4J's JAXB dependency. This
    // must run in the installed bundle class loader, not just on the classpath.
    private static void checkBlankNodeIds() throws Exception {
        OWLOntologyManager m = OWLManager.createOWLOntologyManager();
        ModalOWL.install(m);
        String node = "_:expressionWithMoreThanThirtyTwoCharacters";
        String doc = "@prefix owl: <http://www.w3.org/2002/07/owl#> .\n"
            + "@prefix rdfs: <http://www.w3.org/2000/01/rdf-schema#> .\n"
            + "<urn:A> a owl:Class ; rdfs:subClassOf " + node + " . <urn:B> a owl:Class .\n"
            + node + " owl:possibilityOf <urn:B> .";
        OWLOntology opened = m.loadOntologyFromOntologyDocument(new StringDocumentSource(doc));
        OWLDataFactory df = m.getOWLDataFactory();
        require(opened.containsAxiom(df.getOWLSubClassOfAxiom(df.getOWLClass(IRI.create("urn:A")),
            ModalOWL.possible(df.getOWLClass(IRI.create("urn:B"))))),"long RDF node name in a packaged parser");
    }

    public static void run() throws Exception {
        FutureTask<OWLEditorKit> create = new FutureTask<>(() -> new OWLEditorKit(new OWLEditorKitFactory()));
        SwingUtilities.invokeAndWait(create);
        OWLEditorKit kit = create.get();
        try {
            SwingUtilities.invokeAndWait(() -> {
                try {
                    checkReasonerMenu(kit.getOWLModelManager(),false);
                    exerciseEditors(kit);
                    exerciseObjectProperties(kit);
                } catch (Exception e) { throw new AssertionError(e); }
            });
            exerciseSynchronization(kit);
            SwingUtilities.invokeAndWait(() -> {
                try { exerciseOpen(kit); }
                catch (Exception e) { throw new AssertionError(e); }
            });
        } finally {
            SwingUtilities.invokeAndWait(() -> {
                ProtegeManager.getInstance().getEditorKitManager().removeEditorKit(kit);
                kit.dispose();
            });
        }
        checkUnregistered();
        checkBlankNodeIds();
    }

    private static void exerciseSynchronization(OWLEditorKit kit) throws Exception {
        OWLModelManager model = kit.getOWLModelManager();
        OWLReasonerManager choices = model.getOWLReasonerManager();
        String previous = choices.getCurrentReasonerFactoryId();
        String el = choices.getInstalledReasonerFactories().stream().filter(ElReasonerInfo.class::isInstance)
            .findFirst().orElseThrow().getReasonerId();
        Path file = Files.copy(Path.of("examples/library.omn"),
            Files.createTempDirectory(Path.of(System.getProperty("user.home")),"library-").resolve("library.omn"));
        SwingUtilities.invokeAndWait(() -> {
            model.setLoadErrorHandler(null);
            try { require(kit.handleLoadFrom(file.toUri()),"Open library"); }
            catch (Exception e) { throw new AssertionError(e); }
            choices.setCurrentReasonerFactoryId(el);
        });
        OWLOntology o = model.getActiveOntology();
        Expressions e = new Expressions(o);
        OWLAxiom invalid = model.getOWLDataFactory().getOWLSubClassOfAxiom(e.getOWLClass("Reader"),
            e.parse("necessarily Member"));
        List<String> messages = new ArrayList<>();
        CountDownLatch shown = new CountDownLatch(1);
        javax.swing.Timer watch = new javax.swing.Timer(50,event -> {
            readProfileDialog(messages);
            if (!messages.isEmpty()) shown.countDown();
        });
        try {
            startReasoner(model);
            var tree = model.getOWLHierarchyManager().getInferredOWLObjectPropertyHierarchyProvider();
            require(tree.getParents(e.getOWLObjectProperty("loans")).contains(e.getOWLObjectProperty("handles")),
                "inferred property hierarchy in the desktop workspace");
            SwingUtilities.invokeAndWait(() -> {
                model.applyChange(new AddAxiom(o,invalid));
                watch.start();
                require(choices.classifyAsynchronously(EnumSet.of(InferenceType.CLASS_HIERARCHY)),"synchronize");
            });
            require(shown.await(15,TimeUnit.SECONDS),"missing profile error after synchronization");
            SwingUtilities.invokeAndWait(() -> {
                watch.stop();
                require(messages.size() == 1 && messages.get(0).contains("Reader SubClassOf necessarily Member")
                    && messages.get(0).contains("Select Modal DL"),"synchronization dialog " + messages);
                model.getHistoryManager().undo();
            });
            require(!o.containsAxiom(invalid) && startReasoner(model).getInstances(e.parse("possibly (borrows some Book)"),false)
                .containsEntity(e.getOWLIndividual("Ada")),"recovery after Undo");
        } finally {
            SwingUtilities.invokeAndWait(() -> {
                watch.stop();
                choices.killCurrentReasoner();
                choices.setCurrentReasonerFactoryId(previous);
            });
        }
    }

    private static void exerciseObjectProperties(OWLEditorKit kit) {
        OWLModelManager model = kit.getOWLModelManager();
        OWLDataFactory df = model.getOWLDataFactory();
        OWLObjectProperty marker = df.getOWLObjectProperty(Compiler.MODAL_ROLE);
        OWLObjectProperty real = df.getOWLObjectProperty(IRI.create("urn:test:ui#observes"));
        OWLOntology o = model.getActiveOntology();
        require(o.containsObjectPropertyInSignature(Compiler.MODAL_ROLE),"modal axioms still use the marker");
        model.applyChange(new AddAxiom(o,df.getOWLDeclarationAxiom(real)));

        OWLWorkspace workspace = kit.getOWLWorkspace();
        String id = "org.protege.editor.owl.OWLObjectPropertiesTab";
        WorkspaceViewsTab tab = (WorkspaceViewsTab)workspace.getWorkspaceTab(id);
        boolean temporary = tab == null;
        if (temporary) tab = (WorkspaceViewsTab)workspace.addTabForPlugin(workspace.getOrderedPlugins().stream()
            .filter(p -> p.getId().equals(id)).findFirst().orElseThrow());
        workspace.setSelectedTab(tab);
        OWLObjectPropertyHierarchyViewComponent view = tab.getViewsPane().getViews().stream()
            .map(v -> v.getViewComponent()).filter(OWLObjectPropertyHierarchyViewComponent.class::isInstance)
            .map(OWLObjectPropertyHierarchyViewComponent.class::cast).findFirst().orElseThrow();
        var tree = view.getAssertedTree();
        for (boolean show : new boolean[]{true,false}) {
            view.setShowDeprecatedEntities(show);
            tree.expandAll();
            Set<OWLObject> visible = new HashSet<>();
            for (int i = 0; i < tree.getRowCount(); i++)
                visible.add(((OWLObjectTreeNode<?>)tree.getPathForRow(i).getLastPathComponent()).getOWLObject());
            require(visible.contains(real) && !visible.contains(marker),"Object properties tab shows " + visible);
        }
        List<OWLObjectProperty> matches = view.find("*");
        require(matches.contains(real) && !matches.contains(marker),"Object properties search returned " + matches);
        if (temporary) workspace.removeTab(tab);
        System.err.println("Object properties hierarchy, deprecated entity toggle and Find passed.");
    }

    private static void checkHiddenMarker(OWLModelManager model) {
        OWLDataFactory df = model.getOWLDataFactory();
        OWLObjectProperty marker = df.getOWLObjectProperty(Compiler.MODAL_ROLE);
        var properties = model.getOWLHierarchyManager().getOWLObjectPropertyHierarchyProvider();
        require(properties.containsReference(marker),"the active ontology or an import must contain a modal expression");
        require(!properties.getChildren(df.getOWLTopObjectProperty()).contains(marker),"marker visible in property tree");
        require(!model.getOWLEntityFinder().getMatchingOWLObjectProperties("*",false).contains(marker),
            "marker visible in property search");
    }

    private static void exerciseOpen(OWLEditorKit kit) throws Exception {
        OWLModelManager model = kit.getOWLModelManager();
        // Report parser failures to the test instead of waiting on an error dialog.
        model.setLoadErrorHandler(null);
        // Avoid a source-change prompt when the rapid sequence of progress
        // dialogs refocuses the workspace before Save has recorded its timestamp.
        SwingUtilities.getWindowAncestor(kit.getOWLWorkspace()).setVisible(false);
        OWLOntologyManager manager = model.getOWLOntologyManager();
        Path dir = Files.createTempDirectory(Path.of(System.getProperty("user.home")),"open-");
        Path turtle = Files.copy(Path.of("examples/weather.ttl"),dir.resolve("weather.ttl"));
        Path manchester = Files.writeString(dir.resolve("weather.omn"),
            Files.readString(Path.of("examples/weather.omn")).replace("example.org/weather","example.org/sky"));
        Path xml = dir.resolve("weather.rdf");
        // Each file has its own ontology IRI so all three can be opened in one workspace.
        for (Path file : List.of(turtle,manchester,xml)) {
            require(kit.handleLoadFrom(file.toUri()),"File > Open " + file);
            OWLOntology opened = model.getActiveOntology();
            require(manager.getOntologyDocumentIRI(opened).toURI().equals(file.toUri()),"active document");
            require(manager.getOntologyFormat(opened) instanceof ModalFormats.Format,"recognized modal syntax");
            Expressions names = new Expressions(opened);
            OWLClass forecastedStorm = names.getOWLClass("ForecastedStorm");
            OWLClassExpression possibleStorm = names.parse("possibly Storm");
            require(opened.containsAxiom(model.getOWLDataFactory().getOWLSubClassOfAxiom(forecastedStorm,possibleStorm)),
                "modal subclass from " + file);
            require(model.getRendering(possibleStorm).equals("possibly Storm"),"render after Open");
            OWLClassExpression necessary = names.parse("necessarily possibly Storm");
            require(model.getRendering(necessary).equals("necessarily (possibly Storm)"),"box render after Open");
            model.applyChange(new AddAxiom(opened,model.getOWLDataFactory().getOWLSubClassOfAxiom(forecastedStorm,necessary)));
            if (file.equals(turtle)) {
                OWLReasoner reasoner = new ReasonerInfo.Factory().createReasoner(opened);
                try {
                    require(reasoner.getSuperClasses(forecastedStorm,true).containsEntity(names.getOWLClass("PossibleWeatherEvent")),
                        "packaged class hierarchy after Open");
                } finally { reasoner.dispose(); }
                StringDocumentTarget out = new StringDocumentTarget();
                manager.saveOntology(opened,new RDFXMLDocumentFormat(),out);
                Files.writeString(xml,out.toString().replace("example.org/weather","example.org/rain"));
            }
            model.save(opened);
            String saved = Files.readString(file);
            require(saved.contains(file.equals(manchester) ? "possibly" : "possibilityOf")
                && saved.contains(file.equals(manchester) ? "necessarily" : "necessityOf")
                && !saved.contains("ModalOWLPossibilityMarker"),"Save in original format " + file);
            if (file.equals(turtle)) {
                TurtleDocumentFormat format = new TurtleDocumentFormat();
                format.copyPrefixesFrom(manager.getOntologyFormat(opened).asPrefixOWLOntologyFormat());
                StringDocumentTarget api = new StringDocumentTarget();
                manager.saveOntology(opened,format,api);
                require(saved.equals(api.toString()) && saved.contains("owl:necessityOf [ rdf:type owl:Class"),
                    "Protégé Save should match OWLAPI Turtle export with nested modal expressions");
            }
            Set<OWLLogicalAxiom> axioms = opened.getLogicalAxioms();
            model.reload(opened);
            require(opened.getLogicalAxioms().equals(axioms),"Reload " + file);
            checkHiddenMarker(model);
        }
        Path catalog = Files.createDirectory(dir.resolve("imports"));
        Files.writeString(catalog.resolve("modal.ttl"),
            Files.readString(Path.of("examples/weather.ttl")).replace("https://example.org/weather","urn:test:imported"));
        Files.writeString(catalog.resolve("catalog-v001.xml"),
            "<catalog xmlns=\"urn:oasis:names:tc:entity:xmlns:xml:catalog\">"
            + "<uri name=\"urn:test:imported\" uri=\"modal.ttl\"/></catalog>");
        Path root = Files.writeString(catalog.resolve("root.ttl"),
            "@prefix owl: <http://www.w3.org/2002/07/owl#> .\n"
            + "<urn:test:root> a owl:Ontology ; owl:imports <urn:test:imported> .\n");
        require(kit.handleLoadFrom(root.toUri()),"Open ordinary Turtle with a modal import");
        OWLOntology plain = model.getActiveOntology();
        require(!(manager.getOntologyFormat(plain) instanceof ModalFormats.Format),"standard Turtle format");
        require(plain.getDirectImports().stream().anyMatch(o -> o.containsObjectPropertyInSignature(Compiler.MODAL_ROLE)),
            "catalog-mapped modal import");
        OWLDataFactory df = model.getOWLDataFactory();
        OWLAxiom law = df.getOWLSubClassOfAxiom(df.getOWLClass(IRI.create("urn:test:root#Outlook")),
            ModalOWL.possible(df.getOWLClass(IRI.create("urn:test:imported#Storm"))));
        model.applyChange(new AddAxiom(plain,law));
        model.save(plain);
        String exported = Files.readString(root);
        require(exported.contains("owl:possibilityOf") && exported.contains("###  Generated by the OWL API")
            && !exported.contains("ModalOWLPossibilityMarker"),"first modal edit of an ordinary Turtle file");
        model.reload(plain);
        require(plain.containsAxiom(law) && plain.getDirectImports().size() == 1,
            "reload first modal edit with catalog import");
        checkHiddenMarker(model);
        System.err.println("Standard Open, Save and Reload passed for Turtle, Manchester, RDF/XML and catalog imports.");
    }

    private static void exerciseEditors(OWLEditorKit kit) throws Exception {
        OWLModelManager model = kit.getOWLModelManager();
        require(model.getOWLExpressionCheckerFactory() instanceof ModalCheckerFactory,"editor-kit hook");
        OWLOntologyManager manager = model.getOWLOntologyManager();
        OWLDataFactory df = model.getOWLDataFactory();
        OWLOntology o = manager.createOntology(IRI.create("urn:test:ui"));
        model.setActiveOntology(o);
        ProtegeManager.getInstance().getEditorKitManager().addEditorKit(kit);
        OWLClass a = df.getOWLClass(IRI.create("urn:test:ui#A")), c = df.getOWLClass(IRI.create("urn:test:ui#C"));
        OWLObjectProperty marker = df.getOWLObjectProperty(Compiler.MODAL_ROLE);
        model.applyChanges(List.of(new AddAxiom(o,df.getOWLDeclarationAxiom(a)),new AddAxiom(o,df.getOWLDeclarationAxiom(c))));
        OWLClassExpression possibleC = df.getOWLObjectSomeValuesFrom(marker,c);
        OWLClassExpression necessaryC = df.getOWLObjectAllValuesFrom(marker,c);
        require(!o.containsObjectPropertyInSignature(Compiler.MODAL_ROLE),"first use of a modal operator");

        OWLClassDescriptionFrame frame = new OWLClassDescriptionFrame(kit);
        frame.setRootObject(a);
        try {
            OWLSubClassAxiomFrameSection sub = section(frame,OWLSubClassAxiomFrameSection.class);
            OWLObjectEditor<OWLClassExpression> editor = sub.getEditor();
            ExpressionEditor<?> field = findField(editor.getEditorComponent());
            JTabbedPane tabs = (JTabbedPane)SwingUtilities.getAncestorOfClass(JTabbedPane.class,field);
            require(tabs.getTitleAt(tabs.getSelectedIndex()).equals("Class expression editor"),"native input tab");
            require(tabs.indexOfTab("Class hierarchy") >= 0 && tabs.indexOfTab("Modal Manchester") < 0,
                "built-in class editor tabs");
            setModalText(field,"necessarily C");
            require(field.isWellFormed() && necessaryC.equals(editor.getEditedObject()),"first use of necessarily");
            setModalText(field,"possibly (not owl:Thing)");
            OWLClassExpression canVanish = ModalOWL.possible(df.getOWLObjectComplementOf(df.getOWLThing()));
            require(field.isWellFormed() && canVanish.equals(editor.getEditedObject()),"possible absence in the editor");
            setModalText(field,"possibly C");
            require(field.isWellFormed() && possibleC.equals(editor.getEditedObject()),"SubClass Of input");
            editor.getHandler().handleEditingFinished(editor.getEditedObjects());
            require(o.containsAxiom(df.getOWLSubClassOfAxiom(a,possibleC)),"SubClass Of commit");
            OWLEquivalentClassesAxiomFrameSection eq = section(frame,OWLEquivalentClassesAxiomFrameSection.class);
            OWLObjectEditor<OWLClassExpression> definition = eq.getEditor();
            setModalText(findField(definition.getEditorComponent()),"possibly (C and necessarily possibly A)");
            OWLClassExpression rhs = df.getOWLObjectSomeValuesFrom(marker,
                df.getOWLObjectIntersectionOf(c,df.getOWLObjectAllValuesFrom(marker,df.getOWLObjectSomeValuesFrom(marker,a))));
            require(rhs.equals(definition.getEditedObject()),"nested definition");
            definition.getHandler().handleEditingFinished(definition.getEditedObjects());
            require(o.containsAxiom(df.getOWLEquivalentClassesAxiom(a,rhs)),"Equivalent To commit");

            field.setText("");
            afterHighlighting(field,() -> editor.setEditedObject(possibleC));
            require(field.getText().equals("possibly C"),"reopen existing axiom: " + field.getText());
            checkModalStyle(field);
            afterHighlighting(field,() -> editor.setEditedObject(necessaryC));
            require(field.getText().equals("necessarily C"),"reopen box: " + field.getText());
            checkModalStyle(field);
            StyledDocument names = afterHighlighting(field,() -> field.setText("'possibly' and impossibly"));
            require(!StyleConstants.isBold(names.getCharacterElement(1).getAttributes())
                && !StyleConstants.isBold(names.getCharacterElement(names.getLength()-1).getAttributes()),
                "quoted and longer names should stay plain");
            field.setText("possibly Missing");
            require(!field.isWellFormed(),"unknown operand accepted");
            try { field.createObject(); throw new AssertionError("invalid expression accepted"); }
            catch (OWLExpressionParserException e) {
                require(e.getStartIndex() == 9 && e.getEndIndex() == 16,"error offsets for original text: " + e.getStartIndex()+","+e.getEndIndex());
            }
            field.setText("possibly");
            require(!field.isWellFormed(),"missing operand accepted");
            field.setText("necessarily Missing");
            try { field.createObject(); throw new AssertionError("invalid box accepted"); }
            catch (OWLExpressionParserException e) {
                require(e.getStartIndex() == 12 && e.getEndIndex() == 19,"box error offsets");
            }
            field.setText("necessarily");
            require(!field.isWellFormed(),"missing box operand accepted");
            for (String keyword : Manchester.MODAL) {
                OWLClass named = df.getOWLClass(IRI.create("urn:test:ui#" + keyword));
                model.applyChange(new AddAxiom(o,df.getOWLDeclarationAxiom(named)));
                field.setText("'" + keyword + "'");
                require(named.equals(editor.getEditedObject()),"quoted class " + keyword);
                editor.setEditedObject(named);
                require(field.isWellFormed() && named.equals(editor.getEditedObject()),"reopen class " + keyword);
                field.setText("possibly '" + keyword + "'");
                require(ModalOWL.possible(named).equals(editor.getEditedObject()),"quoted modal operand " + keyword);
            }
        } finally { frame.dispose(); }

        OWLNamedIndividual p = df.getOWLNamedIndividual(IRI.create("urn:test:ui#p"));
        model.applyChange(new AddAxiom(o,df.getOWLDeclarationAxiom(p)));
        OWLIndividualFrame individual = new OWLIndividualFrame(kit);
        individual.setRootObject(p);
        try {
            OWLObjectEditor<OWLClassExpression> editor = section(individual,OWLClassAssertionAxiomTypeFrameSection.class).getEditor();
            ExpressionEditor<?> field = findField(editor.getEditorComponent());
            field.setText("C");
            require(field.isWellFormed() && c.equals(editor.getEditedObject()),"actual type editor");
            editor.getHandler().handleEditingFinished(editor.getEditedObjects());
            require(o.containsAxiom(df.getOWLClassAssertionAxiom(c,p)),"actual type commit");
        } finally { individual.dispose(); }
        OWLSubClassOfAxiom necessary = df.getOWLSubClassOfAxiom(df.getOWLObjectOneOf(p),possibleC);
        OWLGeneralClassAxiomsFrame general = new OWLGeneralClassAxiomsFrame(kit,manager);
        general.setRootObject(o);
        try {
            OWLObjectEditor<OWLClassAxiom> editor = section(general,OWLGeneralClassAxiomsFrameSection.class).getEditor();
            ExpressionEditor<?> field = findField(editor.getEditorComponent());
            setModalText(field,"possibly A SubClassOf possibly C");
            OWLSubClassOfAxiom gci = df.getOWLSubClassOfAxiom(df.getOWLObjectSomeValuesFrom(marker,a),possibleC);
            require(field.isWellFormed() && gci.equals(editor.getEditedObject()),"complete GCI");
            editor.getHandler().handleEditingFinished(editor.getEditedObjects());
            require(o.containsAxiom(gci),"GCI commit");
            OWLObjectEditor<OWLClassAxiom> membership = section(general,OWLGeneralClassAxiomsFrameSection.class).getEditor();
            setModalText(findField(membership.getEditorComponent()),"{p} SubClassOf possibly C");
            require(necessary.equals(membership.getEditedObject()),"necessary instance editor");
            membership.getHandler().handleEditingFinished(membership.getEditedObjects());
            require(o.containsAxiom(necessary),"necessary instance commit");
        } finally { general.dispose(); }
        OWLExpressionCheckerFactory checkers = model.getOWLExpressionCheckerFactory();
        require(checkers.getOWLClassExpressionSetChecker().createObject("A, possibly C, necessarily C").equals(Set.of(a,possibleC,necessaryC)),"class expression list");
        require(checkers.getOWLClassExpressionChecker().createObject("A").equals(a),"ordinary syntax");
        require(model.getOWLObjectRenderer().render(possibleC).equals("possibly C"),"uncached frame rendering");
        OWLClass later = df.getOWLClass(IRI.create("urn:test:ui#Later"));
        model.applyChange(new AddAxiom(o,df.getOWLSubClassOfAxiom(c,later)));
        OWLClassExpression possibleLater = df.getOWLObjectSomeValuesFrom(marker,later);
        require(checkers.getOWLClassExpressionChecker().createObject("possibly Later").equals(possibleLater),"live ontology names");
        StringDocumentTarget saved = new StringDocumentTarget();
        manager.saveOntology(o,new TurtleDocumentFormat(),saved);
        OWLOntologyManager reader = OWLManager.createOWLOntologyManager();
        ModalFormats.install(reader);
        OWLOntology reopened = reader.loadOntologyFromOntologyDocument(new StringDocumentSource(saved.toString()));
        require(reopened.getLogicalAxioms().equals(o.getLogicalAxioms()),"UI-authored axioms on disk");
        OWLReasoner reasoner = new ReasonerInfo.Factory().createReasoner(reopened);
        try {
            require(reasoner.isConsistent() && reasoner.isEntailed(df.getOWLSubClassOfAxiom(a,possibleLater)),"edited ontology classification");
            require(reasoner.getTypes(p,false).containsEntity(c) && reasoner.getInstances(c,false).containsEntity(p),
                "edited actual instance");
            require(reasoner.isEntailed(necessary) && !reasoner.isEntailed(df.getOWLSubClassOfAxiom(df.getOWLObjectOneOf(p),c)),
                "singleton subclass remains necessary");
        }
        finally { reasoner.dispose(); }
        OWLObjectProperty part = df.getOWLObjectProperty(IRI.create("urn:test:ui#part"));
        reader.addAxiom(reopened,df.getOWLTransitiveObjectPropertyAxiom(part));
        reader.addAxiom(reopened,df.getOWLSubClassOfAxiom(a,df.getOWLObjectAllValuesFrom(marker,
            df.getOWLObjectMinCardinality(2,part,c))));
        OWLReasoner invalid = new ReasonerInfo.Factory().createReasoner(reopened);
        try { invalid.isConsistent(); throw new AssertionError("Non-simple count accepted"); }
        catch (ProfileViolation e) { checkProfileDialog(kit,e); }
        finally { invalid.dispose(); }
        System.err.println("Stock SubClass Of, Equivalent To, Types and general class axiom editors passed.");
    }

    private static StyledDocument afterHighlighting(ExpressionEditor<?> field, Runnable edit) throws InterruptedException {
        // Protégé styles each token on a worker thread. Wait for the last token before inspecting the document.
        StyledDocument doc = field.getStyledDocument();
        CountDownLatch styled = new CountDownLatch(1);
        DocumentListener listener = new DocumentListener() {
            public void insertUpdate(DocumentEvent e) {}
            public void removeUpdate(DocumentEvent e) {}
            public void changedUpdate(DocumentEvent e) {
                if (e.getOffset() + e.getLength() == doc.getLength()) styled.countDown();
            }
        };
        doc.addDocumentListener(listener);
        try {
            edit.run();
            require(styled.await(5,TimeUnit.SECONDS),"highlighting timed out for " + field.getText());
            return doc;
        } finally { doc.removeDocumentListener(listener); }
    }

    private static void setModalText(ExpressionEditor<?> field, String text) throws InterruptedException {
        afterHighlighting(field,() -> field.setText(text));
        checkModalStyle(field);
    }

    private static void checkModalStyle(ExpressionEditor<?> field) {
        StyledDocument doc = field.getStyledDocument();
        String text = field.getText();
        Color connective = field.getOWLEditorKit().getOWLWorkspace().getKeyWordColorMap().get("and");
        int and = text.indexOf(" and ");
        for (String keyword : Manchester.MODAL) for (int start = text.indexOf(keyword); start >= 0; start = text.indexOf(keyword,start+keyword.length())) {
            Element token = doc.getCharacterElement(start);
            require(token.getStartOffset() == start && token.getEndOffset() == start+keyword.length(),
                "highlight must cover exactly the keyword in " + text);
            AttributeSet style = token.getAttributes();
            require(StyleConstants.isBold(style) && connective.equals(StyleConstants.getForeground(style)),
                keyword + " highlighting at " + start + " in " + text);
            if (and >= 0) require(style.isEqual(doc.getCharacterElement(and+1).getAttributes()),
                keyword + " should match the style of 'and'");
        }
    }

    // Inspect and close the native dialog in its modal event loop.
    private static void readProfileDialog(List<String> messages) {
        for (java.awt.Window w : java.awt.Window.getWindows()) {
            if (!(w instanceof JDialog) || !w.isShowing()) continue;
            JDialog dialog = (JDialog)w;
            if (!"An error occurred during reasoning".equals(dialog.getTitle())
                    && !"Reasoner error".equals(dialog.getTitle())) continue;
            try {
                for (Component c : dialog.getContentPane().getComponents())
                    if (c instanceof JOptionPane) messages.add(((JOptionPane)c).getMessage().toString());
            } finally { dialog.dispose(); }
        }
    }

    private static void checkProfileDialog(OWLEditorKit kit, ProfileViolation error) {
        List<String> messages = new ArrayList<>();
        SwingUtilities.invokeLater(() -> readProfileDialog(messages));
        new UIReasonerExceptionHandler(kit.getOWLWorkspace()).handle(error);
        require(messages.size() == 1 && messages.get(0).contains("Axiom: A SubClassOf necessarily")
            && messages.get(0).contains("requires a simple object property"),"profile dialog " + messages);
    }

    private static <S> S section(OWLFrame<?> frame, Class<S> type) {
        return frame.getFrameSections().stream().filter(type::isInstance).map(type::cast).findFirst().orElseThrow();
    }
    private static ExpressionEditor<?> findField(Component component) {
        if (component instanceof ExpressionEditor) return (ExpressionEditor<?>)component;
        if (component instanceof JTabbedPane) return findField(((JTabbedPane)component).getSelectedComponent());
        if (component instanceof Container) for (Component child : ((Container)component).getComponents()) {
            ExpressionEditor<?> field = findField(child);
            if (field != null) return field;
        }
        return null;
    }
}

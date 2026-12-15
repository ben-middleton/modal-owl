# Testing the Protégé plugin

These checks use Protégé Desktop 5.6.1, the DL Query tab and the ModalOWL bundle. For the automated checks, run `python3 protege/build.py --test` and `python3 protege/build.py --test-ui` from the repository root. The second command needs a display. The [build instructions](../README.md#build-and-try-it) describe the dependencies.

## Try the two example ontologies

Open a copy of each file with **File → Open**. Select the indicated reasoner, start it, then select **Instances** in **DL Query**. The table lists the expected named individuals.

| Ontology and reasoner | Query | Instances |
| --- | --- | --- |
| [Library](../examples/library.omn) · Modal EL | `possibly (borrows some Book)` | Ada, Rita |
| Library · Modal EL | `returns value Hamlet` | None |
| Library · Modal EL | `possibly (returns value Hamlet)` | Rita |
| [Gallery](../examples/gallery.omn) · Modal DL | `necessarily Work` | Sunrise |
| Gallery · Modal DL | `createdBy value Lin` | Sunrise |
| Gallery · Modal DL | `necessarily inverse (createdBy) min 1 Work` | Lin |
| Gallery · Modal DL | `necessarily possibly OnDisplay` | Sunrise |

In the library, open **Object properties** and switch to the inferred hierarchy. The equivalent properties `loans` and `borrows` belong below `handles`. Under **Individuals by class**, select Rita. Her asserted loan implies that she handles Hamlet. Selecting Copy shows the same identifier as Hamlet because they name the same book.

Add `necessarily Member` under **SubClass Of** for Reader and synchronize Modal EL. The dialog should identify the axiom and suggest Modal DL. Undo the edit and start Modal EL again. Ada and Rita should still answer the first query.

Save the gallery separately in Manchester, Turtle and RDF/XML. Reopen each copy and reload it. Sunrise should retain serial number `2025-9`. Check the comments on the disjoint union, inverse relationship, key and artist credit. RDF writes the credit as `Sunrise createdBy Lin`, reversing the arguments of the inverse assertion. This preserves its meaning.

## Bugs found and repaired

| Reproduction | Failure | Regression check |
| --- | --- | --- |
| Open Turtle or RDF/XML with an annotated inverse relationship and a separate data assertion. | The OWLAPI 4 reader could drop the annotation or an unrelated assertion. The plugin now protects the inverse relationship during parsing, including before the first modal edit. | [Gallery round trips](src/test/java/org/modalowl/IntegrationTest.java) |
| Open RDF with an explicit blank node identifier longer than 32 characters. | The packaged parser could not load JAXB's `HexBinaryAdapter`. The bundle now imports it from Protégé. | [Bundle class loader](src/test/java/org/modalowl/EditorUITest.java) |
| Export annotated inverse assertions, inverse relationships and disjoint unions. | Some comments disappeared. The exporter preserves the annotations without changing the active ontology. | [Gallery round trips](src/test/java/org/modalowl/IntegrationTest.java) |
| Reopen a class called `possibly` or `necessarily`, enter a parenthesized inverse restriction, or save a long quoted string. | Names could become operators, restrictions could end early and the tokenizer could overflow the stack. | [Manchester syntax](src/test/java/org/modalowl/S5Test.java) |
| Edit a modal restriction or inspect an individual's inferred properties. | The EL property tree was empty. Looking up the internal modal marker could interrupt the display of real assertions. | [EL property views](src/test/java/org/modalowl/ElTest.java) and [actual values](../tests/pointed.rs) |
| Synchronize after adding an axiom outside the selected profile. | A generic internal error hid the offending axiom. The desktop now cancels the failed classification and shows the profile diagnostic. | [Desktop synchronization](src/test/java/org/modalowl/EditorUITest.java) |

# Research notes

TLP references use proposition numbers from Ludwig Wittgenstein’s *Tractatus Logico-Philosophicus* (1922). PI section numbers refer to Ludwig Wittgenstein, *Philosophical Investigations*, fourth edition, translated by G. E. M. Anscombe, P. M. S. Hacker and Joachim Schulte (Wiley-Blackwell, 2009). The models are our readings of the passages. Lean verifies the implications within each model. Readers can dispute how faithfully the definitions represent the text.

## Claim register

The status applies to the claim in its row. A counterexample refutes a universal implication. When two examples agree on the evidence and disagree on the conclusion, neither verdict follows from that evidence alone. These are results about the models. We make no claim of formal independence from Lean’s foundations.

| Passage | Proposed inference or question | Status | Evidence |
| --- | --- | --- | --- |
| TLP 1–2 | Agreement on all obtaining states fixes the modeled world. | Proved | `Tractatus.same_facts_iff` |
| TLP 2.1 | An accurate picture determines every state. | Unprovable from accuracy alone | `Tractatus.omission` and the two-lamp example give distinct compatible worlds. |
| TLP 2.1 | A picture has a unique compatible world exactly when complete. | Proved | `Tractatus.fill_accurate` gives existence and `Tractatus.unique_iff_complete` characterizes uniqueness. |
| TLP 2.1 | What grounds the correspondence between signs and objects? | Open | The state vocabulary is supplied in advance. |
| TLP 2.13–2.18 | A complete picture fixes which object each sign represents. | Unprovable from completeness alone | `Tractatus.ambiguous_key` exhibits two distinct bijections for one complete picture and one world. |
| TLP 2.13–2.18 | A single directed edge fixes both endpoints in the two-station example. | Proved | `Tractatus.directed_unique` |
| TLP 2.18 | Does a shared binary relation capture all logical form? | Open | The model assumes a single relation with two argument places. |
| TLP 2.21–2.224 | A picture alone settles its actual truth whenever it makes a claim. | Unprovable from its content alone | `Tractatus.no_picture_only_verdict` rules out a uniformly correct test across worlds. |
| TLP 2.225 | Every picture making a claim can be false. | Proved | `Tractatus.contingent` supplies both verdicts. |
| TLP 2.225 | Every value of the Lean type Picture can be false. | Unprovable with blank pictures admitted | `Tractatus.universal_iff_blank` and the blank example refute this generalization. |
| TLP 2.225 | Would Wittgenstein count the blank representation as a picture? | Open | The Lean type admits it by construction. |
| TLP 3.01 | All true modeled thoughts together determine the world. | Proved | `Tractatus.true_thoughts_determine` uses each state separately. |
| TLP 3.02 | Every possible description counts as a thought. | Unprovable from possibility alone | The empty description in `ThoughtExamples` fits every world and lacks content. |
| TLP 3.03 | Opposite claims about one state can be expressed together by a single picture. | Unprovable under single-valued representation | `Tractatus.contradiction_excluded` proves the negation. |
| TLP 3.03 | Must all human thinking conform to this representation? | Open | The model specifies no cognitive process. |
| TLP 3.11–3.12 | The visible sign alone determines truth in a fixed world. | Unprovable without fixing the key | `Tractatus.key_changes_truth` changes the key while keeping the sign and world fixed. |
| TLP 3.13–3.14 | Equal truth conditions require the same projected ordered pair. | Proved | `Tractatus.same_truth_conditions` constructs a separating world. |
| TLP 3.14 | Does this account of arrangement extend to all propositional signs? | Open | Only positive assertions of one directed link are modeled. |
| TLP 3.2–3.203 | Naming every object guarantees unique recovery of the written pair. | Unprovable from coverage alone | `Tractatus.aliases` gives two names for the only object. |
| TLP 3.2–3.203 | Distinct references guarantee every object can be named. | Unprovable from distinctness alone | `Tractatus.unnamed_object` leaves one of two objects unnamed. |
| TLP 3.203 | Substitution at a fixed source position preserves truth in every network exactly for names of the same object. | Proved | `Tractatus.substitution_iff` |
| TLP 3.2 | Can every proposition be analyzed into simple signs? | Open | The model starts with already analyzed pairs. |
| TLP 3.25 | Every analyzable proposition has one literal list of links. | Unprovable even with unique names | `Tractatus.order_counterexample` exchanges two distinct conjuncts. |
| TLP 3.25 | All valid analyses of a given proposition require the same set of links. | Proved | `Tractatus.unique_requirements` and `Tractatus.same_requirements_suffice` characterize equivalence. |
| TLP 3.25 | Every proposition admits a positive list analysis. | Unprovable in this fragment | `Tractatus.denial_unavailable` gives a negative proposition with no analysis. |
| TLP 3.25 | What counts as identity of complete analyses in Wittgenstein’s sense? | Open | Literal and semantic identity yield different answers here. |
| TLP 3.3 | With two or more objects, full truth conditions fix exactly the references of names used. | Proved | `Tractatus.reference_iff_occurs` allows arbitrary naming keys. |
| TLP 3.3 | Knowing every arrow’s truth value in one world determines the key. | Unprovable from this evidence | `Tractatus.one_world_fails` swaps two stations without changing any verdict. |
| TLP 3.3 | Only propositions have sense and only in them do names have meaning. | Open | The model grants names references and assigns truth conditions to whole arrows by construction. |
| TLP 3.31–3.318 | A single written instance identifies which positions vary. | Unprovable from a single instance in general | `Tractatus.one_instance_ambiguous` gives two patterns sharing a loop but differing elsewhere. |
| TLP 3.31–3.318 | Repeated occurrences of the same variable generate precisely written loops in the two-slot pattern. | Proved | `Tractatus.repeated_iff` |
| TLP 3.318 | Does the one-variable model extend to all propositional forms? | Open | Only two positions and one variable are modeled. |
| PI-65–67 | Pairwise overlap forces a common trait for two members. | Proved | `Family.two_members` |
| PI-65–67 | Pairwise overlap forces a common trait for three members. | Unprovable from this assumption | `Family.converse_fails` refutes the implication using three games. |
| PI-65–67 | Which traits matter to the ordinary concept of a game? | Open | The example fixes its vocabulary in advance. |
| PI-185, 201 | A consistent finite record fixes the answer at a fresh input among all natural-number functions. | Unprovable from these assumptions | `interpretations_diverge` supplies conflicting extensions. |
| PI-202 | Agreement below 1000 ensures agreement at 1000. | Unprovable from these assumptions | `agrees_before_threshold` and `correction_at_1000` give a counterexample. |
| PI-258 | Owner-only access excludes mistaken entries. | Unprovable from this assumption | `Diary.private_pair` exhibits both outcomes. |
| PI-265 | Replaying only the entries permits perfect error detection for all owner-only diaries. | Unprovable from these assumptions | `Memory.no_replay` proves the negation for every replay function. |
| PI-270 | Exact agreement of S and pressure rises settles whether recognition ever failed. | Unprovable from these observations | `PracticalUse.opposite_verdicts` fixes both traces and varies recurrence. |
| PI-270 | Reliable indication plus recurrence at every rise excludes mistaken recognition. | Proved | `PracticalUse.recognition_of_link` |
| PI-270 | How could the diarist justify the link between pressure and recurrence? | Open | The model supplies recurrence as a separate predicate. |
| PI-293 | A verdict depends only on public use exactly when either box can be replaced at fixed use without changing it. | Proved | `Beetle.public_iff` |
| PI-293 | Identical reports establish identical contents, even under truthful occupancy reporting. | Unprovable from these assumptions | `Beetle.same_report` gives equal reports for matching and mismatched boxes. |
| PI-293 | Does the modeled public record exhaust linguistic meaning? | Open | The model records only use of a word by two speakers. |

## Theorem index and assumptions

All names live in the `Wittgenstein` namespace.

| Passage | Theorem | Claim and scope |
| --- | --- | --- |
| TLP 1–2 | `Tractatus.same_facts_iff` | Two worlds coincide exactly when the same states obtain. |
| TLP 1.21 | `Tractatus.vary_one` | With decidable state equality, one state can change while all others stay fixed. |
| TLP 2.1 | `Tractatus.fill_accurate` | Filling every omission with either default preserves all stated values. |
| TLP 2.1 | `Tractatus.omission` | Opposite defaults produce worlds that disagree on any omitted state. |
| TLP 2.1 | `Tractatus.unique_iff_complete` | All compatible worlds coincide exactly when no state is omitted. |
| TLP 2.13–2.18 | `Tractatus.swap_preserves` | Composing a key with a relation-preserving involution preserves and reflects accuracy, even for partial pictures. |
| TLP 2.13–2.18 | `Tractatus.complete_agreement` | All matching keys induce the same truth values on sign pairs when the picture is complete. |
| TLP 2.13–2.18 | `Tractatus.diagram_matches` | The complete diagram of a two-object world fits under the identity key. |
| TLP 2.13–2.18 | `Tractatus.ambiguous_key` | Both identity and exchange fit the two-way line. |
| TLP 2.13–2.18 | `Tractatus.directed_unique` | Every matching key for the one-way arrow is the identity. |
| TLP 2.21–2.222 | `Tractatus.false_iff_disagreement` | Falsity amounts to disagreement on at least one asserted value. |
| TLP 2.21–2.225 | `Tractatus.contingent` | A fixed picture with content is accurate in one world and inaccurate in another. |
| TLP 2.223–2.224 | `Tractatus.no_picture_only_verdict` | A predicate of the picture alone cannot track both verdicts. |
| TLP 2.225 | `Tractatus.universal_iff_blank` | Exactly the pictures omitting every state are accurate in all worlds. |
| TLP 2.225 | `Tractatus.complete_contingent` | A complete picture is contingent when there is at least one state. |
| TLP 3.02 | `Tractatus.thought_possible` | Filling a picture yields a world satisfying all the expressed claims. |
| TLP 3.03 | `Tractatus.contradiction_excluded` | A state cannot receive both Boolean values in a satisfying world. |
| TLP 3–3.02 | `Tractatus.thinkable_iff` | For a nonempty satisfiable description, keep the witness world’s values only at mentioned states. |
| TLP 3.01 | `Tractatus.true_thoughts_determine` | Inclusion of true thoughts forces pointwise equality of worlds. |
| TLP 3.1 | `Tractatus.expressed_thinkable` | Each interpreted arrow expresses one possible, nonempty claim. |
| TLP 3.11–3.12 | `Tractatus.projection_truth` | Satisfying the expressed claim agrees with evaluating the sign through the key. |
| TLP 3.13 | `Tractatus.same_truth_conditions` | Agreement across all worlds is equivalent to equality of projected pairs. |
| TLP 3.14 | `Tractatus.reversal_iff` | Reversal preserves truth in every world exactly when both signs name the same object. |
| TLP 3.11–3.12 | `Tractatus.key_changes_truth` | Two keys give opposite verdicts on one written sign in one directed network. |
| TLP 3.203 | `Tractatus.substitution_iff` | Holding the destination fixed, agreement across all worlds characterizes shared reference. |
| TLP 3.2 | `Tractatus.recover_pair_iff` | Projection of pairs is injective exactly when the key is injective. |
| TLP 3.2 | `Tractatus.express_all_iff` | Projection of pairs is surjective exactly when the key is surjective. |
| TLP 3.203 | `Tractatus.aliases` | Two names can cover one object without distinct references. |
| TLP 3.203 | `Tractatus.unnamed_object` | One name can leave a second object unnamed without introducing aliases. |
| TLP 3.25 | `Tractatus.requirements_iff` | Checking every written link amounts to checking all projected requirements. |
| TLP 3.25 | `Tractatus.unique_requirements` | Each required link is exactly a link forced by the proposition in every satisfying network. |
| TLP 3.25 | `Tractatus.same_requirements_suffice` | Replacing a valid analysis with a list requiring the same links preserves validity. |
| TLP 3.25 | `Tractatus.order_counterexample` | Two different lists express two-way service with the identity key. |
| TLP 3.25 | `Tractatus.denial_unavailable` | The all-links world rules out a positive analysis of a denial. |
| TLP 3.3 | `Tractatus.agreement_iff_used` | Two keys agree on every included arrow across all worlds exactly when they agree on each name used. |
| TLP 3.3 | `Tractatus.unused_can_vary` | Two distinct objects permit different assignments to an unused name with no change in truth conditions. |
| TLP 3.3 | `Tractatus.reference_iff_occurs` | Occurrence characterizes recoverability when the domain has at least two objects. |
| TLP 3.3 | `Tractatus.one_world_fails` | Identity and exchange agree on all arrow verdicts in the symmetric two-station network. |
| TLP 3.31–3.318 | `Tractatus.fixed_target_iff` | With a variable source, the fixed destination characterizes the range. |
| TLP 3.31–3.318 | `Tractatus.repeated_iff` | A repeated variable generates exactly pairs of identical names. |
| TLP 3.31–3.318 | `Tractatus.one_instance_ambiguous` | Given two distinct names, the two patterns overlap but have different ranges. |
| TLP 3.31–3.318 | `Tractatus.substitution_commutes` | Projecting a substituted pair agrees with composing substitution and interpretation. |
| TLP 3.31–3.318 | `Tractatus.repeated_truth_iff` | Two loop instances agree across all worlds exactly when their names share a referent. |
| PI-65–67 | `Family.common_implies_overlap` | One common feature witnesses every pair’s overlap. |
| PI-65–67 | `Family.two_members` | The single pair of distinct Boolean members exhausts the group. |
| PI-65–67 | `Family.games_overlap` | Each pair in the example shares a listed trait. |
| PI-65–67 | `Family.no_common_trait` | Each of the three traits has a counterexample. |
| PI-65–67 | `Family.converse_fails` | The three games refute the converse of the general implication. |
| PI-185 | `arbitrary_answer` | Given a fitting function and an unseen input, changing its output there preserves every sample. |
| PI-185 | `infinitely_many_rules` | A consistent finite list admits a distinct function for each natural number. The proof chooses an input above every recorded one. |
| PI-185 | `plus_two_unique` | Starting at zero and adding two at every step forces the value at index n to be 2n. |
| PI-201 | `interpretations_diverge` | For any proposed answer at a fresh input, one fitting function gives it and another gives its successor. |
| PI-202 | `endorsement_suffices_iff` | Every endorsed answer is correct exactly when there is no endorsed incorrect answer. |
| PI-202 | `self_approval` | Using the same predicate for endorsement and correctness excludes this kind of error. |
| PI-202 | `agrees_before_threshold` | The pupil and exercise accept exactly the same answers below 1000. |
| PI-202 | `correction_at_1000` | The pupil accepts 1004. The exercise rejects it and accepts 1002. |
| PI-202 | `learner_can_err` | The threshold case witnesses an endorsed incorrect answer. |
| PI-258 | `Diary.impression_alone` | Checking entries against themselves excludes mistaken endorsements. |
| PI-258 | `Diary.record_error_iff` | An error occurs exactly when S appears on a day the comparison record excludes. Omissions do not count. |
| PI-258 | `Diary.private_pair` | Two owner-only records give different verdicts on the same entries. |
| PI-258 | `Diary.no_entries_only_test` | No predicate of the entries alone detects errors correctly for every owner-only record. |
| PI-265 | `Memory.no_replay` | Any source computed solely from the entries leaves the two diary cases indistinguishable. |
| PI-265 | `Memory.repeated_recall` | The same holds for a whole sequence of such recollections, even when each uses a different transformation. |
| PI-265 | `Memory.check_iff` | A perfect check exists exactly when identical evidence implies identical error status. |
| PI-265 | `Memory.faithful_on_marked` | Agreement with the record on marked days suffices to detect mistaken entries. |
| PI-270 | `PracticalUse.opposite_verdicts` | Identical entries and rises permit opposite error verdicts even with exact agreement. |
| PI-270 | `PracticalUse.no_pressure_test` | No test of entries and rises alone always detects errors among reliable indicators. |
| PI-270 | `PracticalUse.recognition_iff` | Given reliable indication, absence of false recognition is equivalent to recurrence on every marked day with a rise. |
| PI-270 | `PracticalUse.recognition_of_link` | A rise implying recurrence suffices when every entry indicates a rise. |
| PI-293 | `Beetle.erase_boxes` | Two separate replacements reduce a stable verdict to the empty-box case. |
| PI-293 | `Beetle.public_iff` | Stability is necessary and sufficient for a predicate of the public record to represent the verdict. |
| PI-293 | `Beetle.no_equality_test` | No rule on unrestricted public records always decides equality of box contents. |
| PI-293 | `Beetle.report_reveals` | Under the occupancy convention the first speaker’s report reveals whether their box is nonempty. |
| PI-293 | `Beetle.same_report` | Changing the first object from 0 to 1 preserves both reports while breaking equality with the second object. |

## Where the assumptions matter

- **Expressions.** A pattern has two ordered positions. Each holds a fixed name or the same variable. Substitutions range over names, including aliases. The model fixes the arrow relation and permits loops. No claim about all higher-order variables follows.

- **Context.** We compare keys against the same labeled objects in every possible directed network. This assumes much more information than observed truth values. Keys can assign multiple names to one object. If a key had to be a bijection, the last unused name might be forced by elimination. The single-object test in `ContextExamples` shows why the domain size matters.

- **Analysis.** A proposition is a predicate on networks. A candidate is a finite list of positive links interpreted conjunctively under a fixed key. We require agreement in every Boolean network. The empty list is always satisfied. Comparing sets ignores order, repetition and aliases. The proof uses the freedom to choose a network with exactly the listed links. It does not establish uniqueness for arbitrary languages or a procedure for analyzing ordinary speech.

- **Names.** We take each endpoint as a simple sign. A total function supplies one object per name. The model allows repeated names and self-links, so the pair (x, x) can test coverage of x. The two counterexamples test consequences of this minimal assumption. They leave open whether Wittgenstein would admit aliases in a fully analyzed language.

- **Projection.** The sign is an ordered pair of names. The key may assign different names to the same object. The arrow always asserts a directed link. Worlds allow all binary relations, including asymmetric ones. Restricting worlds to symmetric networks would make the two directions agree even for distinct stations. We compare truth conditions and leave broader theories of meaning open.

- **Thought.** A description collects assertions and denials interpreted jointly. Thinkability requires exact representation by one nonblank picture. This excludes empty content by choice and permits arbitrary collections of claims, including infinite ones. The converse construction uses classical logic to distinguish mentioned states. The world determination theorem assumes every individual state can be described.

- **Truth.** We interpret truth as agreement with every assertion and model a priori truth here as accuracy in every Boolean world. This is a semantic test. It leaves questions about how people acquire knowledge open. A denial counts as content. The empty state type shows why the completeness result needs a nonempty domain. The language permits partial assignments but has no connectives for expressing tautologies or contradictions.

- **Correspondence.** A key maps signs to objects. Reading a world through a key gives an assignment on ordered sign pairs. Completeness fixes that assignment. Recovering a key is a separate question. The general definitions allow arbitrary functions, and the two distinct keys in the counterexample are both permutations. The directed example proves uniqueness only for that particular world.

- **Worlds and pictures.** We model a world as a Boolean assignment over a fixed type of states. This makes extensionality a feature of the representation. All assignments are allowed. A picture assigns true, false or no value to each state, so conflicting assertions about one state cannot occur. These choices explain why every picture has a compatible world. The uniqueness criterion is a consequence of this model, not a quotation from 2.1.

- **Family resemblance.** Every pair must overlap here, a stronger requirement than a chain of similarities. The witness may vary with the pair. A common feature must serve every member at once. The result concerns the specified traits and leaves open other ways of defining games.

- **Boxes.** A Boolean selects one of two speakers. Each occasion records whether that speaker uses the word. A box is empty or contains an object labeled by a natural number. The general theorem allows every combination of record and contents, including empty boxes with unchanged speech. The reporting example restricts combinations by making speech depend on occupancy. A public rule is a logical predicate, with no requirement that it be computable.

- **Admissible rules.** We allow all total functions on natural numbers. A restricted family can behave differently. For instance, within the family f(n) = n + c, a single observation at zero fixes c.
- **Consistency.** Recording both (1, 2) and (1, 4) makes the record impossible for a function to fit. This explains the existence premise in the infinitude result.
- **Error.** The model counts accepting a wrong answer. It leaves out failing to recognize a right answer. We supply the standard of addition explicitly. Its authority and social origin remain open.
- **Privacy.** Reader 0 alone has access. The comparison record may vary independently of the entries. A test given the record as well can use `Diary.record_error_iff`. The proof leaves the reliability of that record unspecified. It makes no claim that a language intelligible only to its speaker is possible or impossible.
- **Recall.** The replay premise says every recollection depends only on the written entries and its position in the sequence. A remembered timetable with additional content may fall outside this premise. The model assumes no statistical independence.
- **Perfect checks.** The reverse direction of `Memory.check_iff` defines a verdict by asking whether any owner-only diary with the observed evidence contains an error. When all matching cases agree, this verdict is correct. The proof gives a logical predicate and leaves open whether a person can compute it.
- **Logical foundations.** There are no project-specific axioms. The example file uses `#print axioms` to distinguish Lean’s logical dependencies from assumptions stated in theorem signatures.

## Adding an argument

Record the claim and its premises. Mark it proved with a checked theorem, or unprovable from those premises with a checked countermodel or a proof of non-derivability. Mark unresolved claims open.

Use a stable passage identifier such as PI-258. Give the source, question, definitions, premises, theorem and interpretive limit. Include a counterexample to a stronger claim where possible. Add the module to the root imports, check an example in [the test file](../tests/Examples.lean), and update the index and diagram. Keep unfinished arguments in the notes until their proofs compile without placeholders.

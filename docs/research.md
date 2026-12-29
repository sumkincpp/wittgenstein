# Research notes

Section numbers refer to Ludwig Wittgenstein, *Philosophical Investigations*, fourth edition, translated by G. E. M. Anscombe, P. M. S. Hacker and Joachim Schulte (Wiley-Blackwell, 2009). The models are our readings of the passages. Lean verifies the implications within each model. Readers can dispute how faithfully the definitions represent the text.

## Theorem index and assumptions

All names live in the `Wittgenstein` namespace.

| Passage | Theorem | Claim and scope |
| --- | --- | --- |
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

## Where the assumptions matter

- **Admissible rules.** We allow all total functions on natural numbers. A restricted family can behave differently. For instance, within the family f(n) = n + c, a single observation at zero fixes c.
- **Consistency.** Recording both (1, 2) and (1, 4) makes the record impossible for a function to fit. This explains the existence premise in the infinitude result.
- **Error.** The model counts accepting a wrong answer. It leaves out failing to recognize a right answer. We supply the standard of addition explicitly. Its authority and social origin remain open.
- **Privacy.** Reader 0 alone has access. The comparison record may vary independently of the entries. A test given the record as well can use `Diary.record_error_iff`. The proof leaves the reliability of that record unspecified. It makes no claim that a language intelligible only to its speaker is possible or impossible.
- **Recall.** The replay premise says every recollection depends only on the written entries and its position in the sequence. A remembered timetable with additional content may fall outside this premise. The model assumes no statistical independence.
- **Perfect checks.** The reverse direction of `Memory.check_iff` defines a verdict by asking whether any owner-only diary with the observed evidence contains an error. When all matching cases agree, this verdict is correct. The proof gives a logical predicate and leaves open whether a person can compute it.
- **Logical foundations.** There are no project-specific axioms. The example file uses `#print axioms` to distinguish Lean’s logical dependencies from assumptions stated in theorem signatures.

## Adding an argument

Use a stable passage identifier such as PI-258. Give the source, question, definitions, premises, theorem and interpretive limit. Include a counterexample to a stronger claim where possible. Add the module to the root imports, check an example in [the test file](../tests/Examples.lean), and update the index and diagram. Keep unfinished arguments in the notes until their proofs compile without placeholders.

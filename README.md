# Wittgenstein in Lean 4

A pupil writes **0, 2, 4, …, 1000, 1004**. Did they make a mistake?

This project studies that question through Ludwig Wittgenstein’s *Philosophical Investigations* (PI), §§185 and 201–202. Lean checks nine public theorems about two models. In the first, any function matching the examples is admissible. In the second, the exercise requires adding two at each step. The pupil’s answer fits the earlier examples and fails the exercise.

## Try it

With [Elan](https://github.com/leanprover/elan) installed, run the following commands. The project pins Lean 4.8.0 and uses only Lean’s bundled libraries.

```sh
git clone https://github.com/sumkincpp/wittgenstein.git
cd wittgenstein
lake build
lake env lean tests/Examples.lean
```

The [examples](tests/Examples.lean) check the threshold case, construct an alternative continuation and print the Lean axioms used by selected proofs. To use the library in your own Lean file, start here.

```lean
import Wittgenstein
open Wittgenstein

example : learner 1000 1004 ∧ ¬ addTwo 1000 1004 :=
  ⟨correction_at_1000.1, correction_at_1000.2.1⟩
```

## Proof dependencies

Arrows point from a premise, definition or result to a use of it. The two branches use different inputs. In the sequence model, 500 is the index of 1000. In the exercise model, 1000 itself is the current number.

```mermaid
flowchart TD
  subgraph R["PI §185 · Sequences"]
    F["Fits · finite observations"] --> A["arbitrary_answer"]
    A --> I["infinitely_many_rules"]
    S["Start at zero and add two at every step"] --> U["plus_two_unique"]
  end
  A --> D["PI §201 · interpretations_diverge"]
  subgraph C["PI §202 · Judgments"]
    M["Mistake"] --> E["endorsement_suffices_iff"]
    E --> P["self_approval"]
    J["learner and addTwo"] --> B["agrees_before_threshold"]
    J --> T["correction_at_1000"]
    T --> L["learner_can_err"]
    M --> L
  end
```

## Repository map

| Path | Role |
| --- | --- |
| [Wittgenstein.lean](Wittgenstein.lean) | Import the whole library |
| [RuleFollowing](Wittgenstein/Investigations/RuleFollowing.lean) | PI-185 · finite evidence and a universal recurrence |
| [Interpretation](Wittgenstein/Investigations/Interpretation.lean) | PI-201 · competing interpretations of one record |
| [Correctness](Wittgenstein/Investigations/Correctness.lean) | PI-202 · endorsement, error and the pupil example |
| [Research notes](docs/research.md) | Theorem index, assumptions, sources and contribution format |
| [Continuous integration](.github/workflows/lean.yml) | Build and check examples on pushes and pull requests |

## Open question

PI §258 describes a diarist recording a sensation with a sign. Does a private record provide a criterion for using that sign correctly? Our result about self-approval applies when endorsement itself settles correctness. Privacy alone does not appear in that premise.

The next investigation will compare a diarist relying on a present impression with one using a separate record. Later topics include family resemblance (PI §65), picture theory (*Tractatus* 2.1) and hinge propositions (*On Certainty* §341).

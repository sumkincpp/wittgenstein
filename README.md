> **Disclosure** - this project used ChatGPT and was created out of curiosity.

# Wittgenstein in Lean 4

A pupil writes **0, 2, 4, …, 1000, 1004**. Did they make a mistake?

This project studies that question through Ludwig Wittgenstein’s *Philosophical Investigations* (PI), §§185 and 201–202. The first nine theorems compare two models. In the first, any function matching the examples is admissible. In the second, the exercise requires adding two at each step. The pupil’s answer fits the earlier examples and fails the exercise.

The library contains 74 public theorems across eighteen modules on selected passages from *Tractatus Logico-Philosophicus* (TLP) 1–3.318 and PI §§65–67, 185, 201–202, 258, 265, 270 and 293.

See the [roadmap](docs/roadmap.md) for coverage, gaps and next steps.

## Proof status

**Proved** means Lean checked the stated theorem. **Unprovable from the stated assumptions** means a checked counterexample satisfies those assumptions while the proposed conclusion fails. **Open** means the project has settled neither direction. An unsuccessful proof attempt alone leaves a question open.

See the [claim register](docs/research.md#claim-register) for the assumptions and witnesses behind each negative result.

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

Arrows point from a premise, definition or result to a use of it. The sequence and judgment branches use different inputs. In the sequence model, 500 is the index of 1000. In the exercise model, 1000 itself is the current number.

```mermaid
flowchart TD
  subgraph TLP["TLP 1–2.1 · Worlds and pictures"]
    TW["World and Fact"] --> TS["same_facts_iff"]
    TW --> TV["vary_one"]
    TP["Picture and Accurate"] --> TF["fill_accurate"]
    TF --> TO["omission"]
    TO --> TU["unique_iff_complete"]
  end
  subgraph Form["TLP 2.13–2.18 · Correspondence"]
    TU --> CA["complete_agreement"]
    LF["Matches"] --> SP["swap_preserves"]
    LF --> DM["diagram_matches"]
    SP --> AK["ambiguous_key"]
    DM --> AK
    LF --> DU["directed_unique"]
  end
  subgraph Truth["TLP 2.21–2.225 · Truth and falsity"]
    TP --> FD["false_iff_disagreement"]
    TF --> CT["contingent"]
    HC["HasContent"] --> CT
    CT --> NV["no_picture_only_verdict"]
    CT --> UB["universal_iff_blank"]
    CT --> CC["complete_contingent"]
  end
  subgraph Thought["TLP 3–3.03 · Thought"]
    TF --> PO["thought_possible"]
    PO --> CE["contradiction_excluded"]
    PO --> TI["thinkable_iff"]
    TI --> TD1["true_thoughts_determine"]
  end
  subgraph Projection["TLP 3.1–3.14 · Signs and projection"]
    TI --> ET["expressed_thinkable"]
    EX["expressed"] --> ET
    EX --> PT["projection_truth"]
    PR["project"] --> EX
    PR --> STC["same_truth_conditions"]
    STC --> REV["reversal_iff"]
    AR["arrow"] --> KC["key_changes_truth"]
  end
  subgraph Names["TLP 3.2–3.203 · Names and objects"]
    STC --> SUB["substitution_iff"]
    PR --> REC["recover_pair_iff"]
    PR --> ALLN["express_all_iff"]
    NK["DistinctReferences and NamesAll"] --> ALI["aliases"]
    NK --> UNN["unnamed_object"]
  end
  subgraph Analysis["TLP 3.25 · Complete analysis"]
    PR --> RQ["Requires"]
    RQ --> RI["requirements_iff"]
    RI --> UR["unique_requirements"]
    RI --> SR["same_requirements_suffice"]
    AN["Analyzes"] --> OC["order_counterexample"]
    AN --> DN["denial_unavailable"]
  end
  subgraph Context["TLP 3.3 · Names in propositions"]
    STC --> AU["agreement_iff_used"]
    AU --> UV["unused_can_vary"]
    AU --> RO["reference_iff_occurs"]
    UV --> RO
    LN["line"] --> OW["one_world_fails"]
  end
  subgraph Expressions["TLP 3.31–3.318 · Substitution"]
    PR --> INS["instantiate"]
    INS --> FT["fixed_target_iff"]
    INS --> RP["repeated_iff"]
    FT --> OI["one_instance_ambiguous"]
    RP --> OI
    INS --> SC["substitution_commutes"]
    STC --> RT["repeated_truth_iff"]
  end
  subgraph Family["PI §§65–67 · Family resemblance"]
    C1["Common and PairwiseOverlap"] --> C2["common_implies_overlap"]
    C1 --> C3["two_members"]
    G1["playsWith"] --> G2["games_overlap"]
    G1 --> G3["no_common_trait"]
    G2 --> G4["converse_fails"]
    G3 --> G4
  end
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
  subgraph Diary["PI §258 · Diary"]
    P --> H["impression_alone"]
    M --> R2["record_error_iff"]
    R2 --> Q["private_pair"]
    H --> Q
    Q --> N["no_entries_only_test"]
  end
  subgraph Memory["PI §265 · Memory"]
    N --> V["no_replay"]
    V --> W["repeated_recall"]
    K["CanCheck"] --> V
    K --> X["check_iff"]
    K --> Y["faithful_on_marked"]
    R2 --> Y
  end
  subgraph Use["PI §270 · Practical use"]
    Q --> O["opposite_verdicts"]
    O --> Z["no_pressure_test"]
    R2 --> G["recognition_iff"]
    G --> F2["recognition_of_link"]
  end
  subgraph Boxes["PI §293 · Beetle in a box"]
    S1["Stable"] --> E1["erase_boxes"]
    E1 --> P1["public_iff"]
    P1 --> N1["no_equality_test"]
    E1 --> N1
    R1["report"] --> V1["report_reveals"]
    R1 --> S2["same_report"]
  end
```

## Repository map

| Path | Role |
| --- | --- |
| [Wittgenstein.lean](Wittgenstein.lean) | Import the whole library |
| [World](Wittgenstein/Tractatus/World.lean) | TLP 1–2 · facts and independent states of affairs |
| [PictureTheory](Wittgenstein/Tractatus/PictureTheory.lean) | TLP 2.1 · accuracy, omission and completeness |
| [LogicalForm](Wittgenstein/Tractatus/LogicalForm.lean) | TLP 2.13–2.18 · signs, objects and symmetry |
| [Truth](Wittgenstein/Tractatus/Truth.lean) | TLP 2.21–2.225 · disagreement and the blank picture |
| [Thought](Wittgenstein/Tractatus/Thought.lean) | TLP 3–3.03 · possibility and the limits of picturing |
| [Projection](Wittgenstein/Tractatus/Projection.lean) | TLP 3.1–3.14 · sign order, interpretation and truth conditions |
| [Names](Wittgenstein/Tractatus/Names.lean) | TLP 3.2–3.203 · substitution, aliases and unnamed objects |
| [Analysis](Wittgenstein/Tractatus/Analysis.lean) | TLP 3.25 · uniqueness and the limits of positive conjunctions |
| [Context](Wittgenstein/Tractatus/Context.lean) | TLP 3.3 · recovering reference from propositions |
| [Expressions](Wittgenstein/Tractatus/Expressions.lean) | TLP 3.31–3.318 · variables and substitution |
| [FamilyResemblance](Wittgenstein/Investigations/FamilyResemblance.lean) | PI-65–67 · shared traits and pairwise overlap |
| [RuleFollowing](Wittgenstein/Investigations/RuleFollowing.lean) | PI-185 · finite evidence and a universal recurrence |
| [Interpretation](Wittgenstein/Investigations/Interpretation.lean) | PI-201 · competing interpretations of one record |
| [Correctness](Wittgenstein/Investigations/Correctness.lean) | PI-202 · endorsement, error and the pupil example |
| [PrivateLanguage](Wittgenstein/Investigations/PrivateLanguage.lean) | PI-258 · private access and the limits of checking entries |
| [Memory](Wittgenstein/Investigations/Memory.lean) | PI-265 · what a second source must distinguish |
| [PracticalUse](Wittgenstein/Investigations/PracticalUse.lean) | PI-270 · pressure readings and recognition |
| [Beetle](Wittgenstein/Investigations/Beetle.lean) | PI-293 · which judgments can public use settle? |
| [Research notes](docs/research.md) | Theorem index, assumptions, sources and contribution format |
| [Continuous integration](.github/workflows/lean.yml) | Build and check examples on pushes and pull requests |

## Can an accurate picture leave something out?

Imagine a room with two independently controlled lamps. A picture shows the desk lamp on and leaves the ceiling outside the frame.

| Desk lamp | Ceiling lamp | Does the picture fit? |
| --- | --- | --- |
| On | On | Yes |
| On | Off | Yes |
| Off | Either | No |

**Proved** — in this model a picture determines exactly one world if and only if it specifies every state of affairs. For any omitted state, Lean constructs two compatible worlds that disagree about it. Saying nothing about the ceiling lamp differs from showing it switched off.

**Unprovable from accuracy alone** — the picture settles the whole room. The argument assumes all combinations are possible. If one switch always controls both lamps together, seeing the desk lamp can settle the ceiling lamp too.

This is a model of what the picture says. It leaves open how marks in a picture come to represent things in the world.

## Can a complete map tell us which station is which?

A map has two dots, A and B. The world has two stations, North and South. A **key** assigns a station to each dot. Suppose the map records every direct connection, including absent ones.

| Map | Actual connections | Keys that fit |
| --- | --- | --- |
| A ↔ B | North ↔ South | A is North or A is South |
| A → B | North → South only | A is North and B is South |

In the first row, swapping stations preserves every connection. In the second, swapping stations reverses the only arrow.

**Proved** — any two keys that fit a complete map agree about every connection between dots. **Unprovable from completeness alone** — the keys assign the same station to each dot. The first row supplies a counterexample even when the keys must be bijections.

The model treats a shared two-place relation as one example of logical form. Whether this captures Wittgenstein’s full account remains open.

## Can a picture establish its own truth?

Keep the drawing fixed and change the room. A drawing of a lit desk lamp says the same thing after someone turns the lamp off. Its truth changes.

| What the drawing says | Lamp on | Lamp off |
| --- | --- | --- |
| The lamp is on | True | False |
| The lamp is off | False | True |
| Nothing about this or any other state | Accurate | Accurate |

**Proved** — for every picture making at least one claim, Lean constructs a world that agrees with it and another that disagrees. A test given only the picture receives identical input in both worlds and cannot always give the correct verdict. Even a complete picture can be false.

**The exception** is the blank picture. It fits every world because it makes no claims. Our reading of TLP 2.225 therefore requires a picture to say something. Whether a blank representation counts as a picture in Wittgenstein’s sense remains open.

## What can a single picture express?

For TLP 3–3.03 we model a thought as a nonblank picture that expresses exactly the claims under consideration. A description can contain any combination of claims about a lamp at one instant.

| Description | Fits some world? | Expressible as one modeled thought? |
| --- | --- | --- |
| The lamp is off | Yes | Yes |
| The lamp is both on and off | No | No |
| No claims | Yes | No |

Lean proves that **a description is expressible exactly when it makes at least one claim and some world satisfies all its claims**. A false thought can still describe a possibility. A contradiction cannot fit a single world in this model.

The proof also gives a reading of TLP 3.01. If every thought true in one world is true in another, the worlds coincide. For each lamp we can form a thought reporting just its actual state. Those reports settle the entire assignment.

Whether human thought must take this form remains open. The model lets us write down a contradiction and reason about it.

## When do two signs say the same thing?

Suppose trains run only from North to South. The arrow means a direct service in the indicated direction. A key tells us which station each letter names.

| Written sign | A names | B names | Claim | True here? |
| --- | --- | --- | --- | --- |
| A → B | North | South | North → South | Yes |
| A → B | South | North | South → North | No |
| B → A | South | North | North → South | Yes |

Changing just the key reverses the claim. Reversing the written order as well restores it. The first and third rows agree in every possible network.

**Proved** — two interpreted signs agree in every modeled world exactly when they pick out the same ordered pair. If they differ, a network containing only the first link distinguishes them. A two-way service can make both directions true today without giving them the same truth conditions.

## Can we recover the names from the stations?

Suppose each letter on the map names exactly one station. Can we express every ordered pair of stations? Can we recover the original letters from the pair they name? The answers can differ.

| Stations | Key | Every pair expressible? | Original letters recoverable for every written pair? |
| --- | --- | --- | --- |
| North | A and B both name North | Yes | No |
| North and South | Only A, naming North | No | Yes |
| North and South | A names North, B names South | Yes | Yes |

Lean proves that **coverage** requires every station to have a name. **Recovery** requires distinct letters to name distinct stations. Both results assume a fixed key and allow a station to occur at both ends of a link.

There is also a test for aliases. Keep the destination fixed and substitute B for A in the departure position. The truth value stays the same in every possible network exactly when A and B name the same station.

## Does a proposition have exactly one complete analysis?

Take “North and South have direct service in both directions.” With A naming North and B naming South, we can write the analysis in two orders.

| Candidate | First requirement | Second requirement |
| --- | --- | --- |
| 1 | A → B | B → A |
| 2 | B → A | A → B |

**Unprovable for literal lists.** The lists differ even with a unique name for each station. Swapping the order of whole claims preserves their conjunction. Reversing a single arrow can change its meaning.

**Proved for sets of required links.** Any two valid analyses require the same links. Imagine a network containing exactly the links on the first list. If the second list demanded an extra link, the two lists would disagree in that network. The same argument works in reverse. Repetitions and aliases also disappear when comparing the required links.

**Existence is separate.** Our lists can only assert that links exist. A network with every link satisfies every such list, so no list can express “There is no direct service from North to South.” This limits the model’s reach. Whether these lists capture Wittgenstein’s idea of complete analysis remains open.

## What can a proposition tell us about a name?

Suppose the only inscription is A → B. We want to know which stations A, B and C name.

| Evidence | What follows? |
| --- | --- |
| The inscription is true in a two-way network between North and South. | Swapping North and South preserves the answer. |
| We know exactly which possible networks make A → B true. | Both endpoints are fixed. |
| C appears nowhere, and there are at least two stations. | We can change C’s assignment without changing any answer. |

**Proved** — with at least two objects and unrestricted naming keys, the truth conditions of a collection of arrows determine a name’s reference exactly when it occurs in the collection. If there is only one object, even an unused name must denote it.

**Open** — does a name have meaning only in a proposition? Our model assigns objects to names in advance. It tests how much of that assignment we can recover. Only complete arrows receive truth values by definition.

## Can one example reveal the variable?

Suppose a route diagram shows **B → B**. Which part can we vary? Try replacing x with each of two names.

| Pattern | x = A | x = B |
| --- | --- | --- |
| x → B | A → B | B → B |
| x → x | A → A | B → B |

**Unprovable from the example alone** — which pattern produced B → B. Lean verifies that the first pattern generates exactly the arrows ending at B. The second generates exactly the written loops because both occurrences of x receive the same name.

Two different written loops can still describe the same route. They agree in every modeled network exactly when their names designate the same station.

## Can a diary check itself?

In PI §258 a diarist writes **S** when a sensation seems to recur. Suppose we check the entries against a separate record that only the diarist can read.

| Case | Days marked S | Days the record allows S | Mistaken entry |
| --- | --- | --- | --- |
| A | 0 and 1 | 0 | Day 1 |
| B | 0 and 1 | 0 and 1 | None |

A test that sees only the written entries gets identical input in both cases. It must give the same verdict twice, so it fails at least once. Lean proves this for every such test in `Diary.no_entries_only_test`.

**Limit of the result.** The model stipulates what the record allows. It leaves open how a diarist could establish that a sensation is the same one as before. Restricting access to a record captures only one sense of privacy.

## Can memory check memory?

In PI §265 Wittgenstein compares checking a recollection with buying several copies of the same newspaper. Consider the two diaries above. Replaying the entries a hundred times gives the same evidence in both cases. Even consulting the record for day 0 leaves the question open. Day 1 is where the records differ.

**When is a perfect check possible?** Lean proves an exact condition. Whenever two cases give the checker identical entries and identical additional evidence, they must agree on whether a mistaken entry exists. A source that accurately reports the record on every marked day suffices. It can omit every unmarked day.

This result concerns a guarantee across all cases. It leaves room for a second recollection to supply fresh information or improve confidence.

## Does a useful sign establish recognition?

In PI §270 the diarist finds a practical use for S as an indicator of a rise in blood pressure. Suppose the instrument confirms every entry.

| Case | S written | Pressure rises | Original sensation recurs | Mistaken recognition |
| --- | --- | --- | --- | --- |
| A | Days 0 and 1 | Days 0 and 1 | Day 0 only | Day 1 |
| B | Days 0 and 1 | Days 0 and 1 | Days 0 and 1 | None |

**Unprovable from these observations** — the diarist correctly recognized the original sensation every time. Case A defeats that conclusion. Case B also rules out inferring that the diarist must have made a mistake.

**Proved with an extra premise** — if every rise implies recurrence of the original sensation, every S is correct. The model stipulates recurrence in each case. How someone could establish that premise remains open.

## What can the beetle in the box tell us?

In PI §293 each speaker can look inside their own box. Imagine both speakers saying “beetle” on every occasion. Could an observer tell whether the contents match?

| First box | Second box | Spoken reports | Contents match |
| --- | --- | --- | --- |
| Object 0 | Object 0 | Both always say “beetle” | Yes |
| Object 1 | Object 0 | Both always say “beetle” | No |

**Unprovable from the reports** — the contents match. Even if each speaker says “beetle” exactly when their box contains something, both rows satisfy that convention.

**Proved** — a judgment can be made from the public record alone exactly when replacing either box’s contents leaves the judgment unchanged for a fixed record. The proof constructs a rule by evaluating the judgment with both boxes empty.

The distinction matters. If speakers signal whether their boxes are occupied, emptying one box changes what they say. The theorem holds speech fixed. Whether this captures everything relevant to meaning remains open.

## What do all games have in common?

In PI §§65–67 Wittgenstein invites us to compare games. Consider three invented games and three traits.

| Game | Timed | Uses a board | Has opponents |
| --- | :---: | :---: | :---: |
| Race | Yes | No | Yes |
| Solo puzzle | Yes | Yes | No |
| Duel | No | Yes | Yes |

The race and puzzle share a clock, the puzzle and duel share a board, and the duel and race have opponents. Every pair shares something. No column has three yeses.

**Proved** — with two games, a trait shared by the pair covers the whole group. Three games already suffice for that inference to fail.

**Unprovable from pairwise overlap** — one of the listed traits belongs to every game. The choice of traits matters. Adding “has rules” as a fourth trait shared by all three would change the answer.

## What remains?

The [roadmap](docs/roadmap.md) separates planned models from open philosophical questions. Next is the distinction between signs and symbols in TLP 3.32–3.328.

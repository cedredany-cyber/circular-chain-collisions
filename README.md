# Reading collisions from noisy circular chains and rigid frameworks

[Hexagon 2612.13061v1](https://hexagonmath.org/2612.13061v1) · [PDF](2612.13061v1.pdf) · [Source ZIP](2612.13061v1.zip) · [BibTeX](2612.13061v1.bib) · [SHA-256](SHA256-HEXAGON.txt)

The PDF and source archive reproduce the public Hexagon files. The [record](https://hexagonmath.org/2612.13061v1) documents AI use, human review and distribution terms (HEX NOAI 1.0). No additional licence is granted for these files. Run `sha256sum -c SHA256-HEXAGON.txt` from this directory to verify both files.

**Daniel Kanaan** · [ORCID](https://orcid.org/0009-0006-5641-1345)

This repository contains the Lean 4 proofs accompanying the manuscript. A collision means that two different labels occupy the same point. Crossing edges alone do not count.

## Results and entry points

Start with [ConstructionVerified.lean](ConstructionVerified.lean). It imports all 126 proof modules. The main namespaces are `SignedWalk.Circle` and `SignedWalk.Circle.Radix`.

| Manuscript topic | Where to start | Scope |
| --- | --- | --- |
| Equal steps | [AngleScale](AngleScale.lean) | For at least two signed steps and a common known angle between 0 and π in a free frame, the sharp pointwise error condition is ε < R sin(θ)/2. |
| Variable steps | [VariableAngle](VariableAngle.lean) and [NoiseSup](NoiseSup.lean) | Sufficient conditions and a two-sided worst-order bound on the constructed family with at least two winning levels. The exact finite threshold is open. |
| Prescribed collision levels | [CollisionTheorem](CollisionTheorem.lean) and [CollisionsVerified](CollisionsVerified.lean) | Exactly the linear forests occur. Reflections remain distinct, giving 16 classes per winning volume. |
| Graph and geometry | [DTreeConstruction](DTreeConstruction.lean), [DTreeFlex](DTreeFlex.lean) and [StandardVol](StandardVol.lean) | The d-tree, infinitesimal rigidity and Euclidean volume. |
| Integer output and generation cost | [CostBuild](CostBuild.lean), [CostExec](CostExec.lean) and [CostTotal](CostTotal.lean) | Fixed dimension, supplied indexed input, layouts and bar order. The cost bound uses a specified register tariff. It does not time the compiler or search for an order. |

## Reproduce the checks

Use Lean 4.36.0, Mathlib v4.36.0 and Python 3.11 or later. Run the following in a fresh checkout with [Elan](https://lean-lang.org/install/) and Git installed. Mathlib is a separate dependency.

```sh
lake update
lake exe cache get
lake env python3 -B check.py
lake env python3 -B replay.py
git diff -- VERIFICATION.txt
```

The Python scripts compile the local modules into `.check` and invoke `leanchecker -v` separately on each module. Keep Python assertions enabled. Use a fresh checkout to avoid reusing previous build artifacts. For a standard Lake build, run `lake build ConstructionVerified`. On other platforms version strings or diagnostic formatting may differ.

The [verification report](VERIFICATION.txt) records source hashes and 489 axiom reports for 466 distinct declarations, including technical lemmas. The allowed dependencies are `propext`, `Classical.choice` and `Quot.sound`. The report checks formal statements. Their correspondence with the paper remains open to independent review. There is no claim of external certification.

## Provenance and rights

Daniel Kanaan chose the questions and directed the investigation. OpenAI ChatGPT and Codex generated the mathematical arguments, proofs, programs, Lean formalizations and prose, and performed the computational checks and literature searches. Daniel Kanaan reports no personal understanding of the proofs and has not verified them himself. There has been no independent human review.

The manuscript uses [HEX NOAI 1.0](https://hexagonmath.org/licenses/nonexclusive-distrib-no-ai-training/1.0/) for distribution via Hexagon. No additional licence is granted here for the manuscript or the proof sources. Lean, Mathlib and their dependencies retain their own terms.

# Recovery of collisions from noisy circular chains

**Daniel Kanaan** · [ORCID](https://orcid.org/0009-0006-5641-1345) · [Hexagon 2612.13061v1](https://hexagonmath.org/2612.13061v1)

A labelled chain on a circle of radius R takes m signed steps with known unsigned angles. The frame is free and the observed position of each vertex can move independently by at most ε. Can one recover exactly which labels coincide? For m ≥ 2 and a common angle a strictly between 0 and π, this is possible exactly when ε < R sin(a)/2. The threshold is unchanged if the centre is observed with the same error bound. For variable angles we give two sufficient conditions for recovery. We also prove that the planar radial and chord equations describe exactly the signed walks, and that nondegenerate steps determine unique signs in fixed coordinates.

## Scope of the comparison

The radius is positive and the order and unsigned angles are known exactly. A collision is equality of labelled vertices. Edge crossings alone do not count. The observation space is a metric space. A frame is a distance-preserving embedding of the Euclidean plane, whose existence is assumed for the necessity direction. Recovery requires one decoder for every frame, sign word and allowed perturbation. Without centre data, the auxiliary centre argument must be harmless for every value. The comparison asks for all ordered pairs, including the trivial diagonal. This is equivalent to the paper's unordered off-diagonal data.

The physical error radius is nonnegative. The Lean implication also allows negative ε, in which case there are no admissible observations. The variable-angle conditions are sufficient, allow zero or one step, and require no observed centre. They do not determine the sharp general threshold. The decoder is an existence assertion for exact real parameters. No finite precision algorithm is claimed. This selection omits the prescribed linear forests, d-tree results, direct-isometry counts, winning volumes, high-volume asymptotics, integer encoding and cost results from the rest of the paper.

| Claim | Lean declaration and proof | Meaning |
| --- | --- | --- |
| Theorem 1 | [`CircularChain.exact_threshold`](Solution.lean) | With at least two steps of angle a in (0,π), recovery is equivalent to ε < R sin(a)/2. Equality already allows ambiguity, both with and without a noisy centre. An externally fixed frame is a different model. |
| Proposition 2 | [`CircularChain.variable_gap`](Solution.lean) | For consecutive angles a,b in (0,π), require 4ε < 2R sin((a+b)/2) − 2R sin(&#124;a−b&#124;/2) at every adjacent pair. The two possible skipping chords can then be distinguished. |
| Proposition 2 | [`CircularChain.near_quarter`](Solution.lean) | The single inequality 2ε/R + ∑ⱼ &#124;θⱼ − π/2&#124; < 1 is sufficient, with angles in (0,π) measured in radians. |
| Signed-step model, §§1–2 | [`CircularChain.chain_iff`](Solution.lean) | Pin the centre at the origin and the first label at (R,0). Radial distances R and consecutive chord lengths R times the distance from (1,0) to (cos θ, sin θ) hold exactly for the signed walks. Angles may be arbitrary and repeated vertices are allowed. |
| Signed-step model, §§1–2 | [`CircularChain.chain_unique`](Solution.lean) | If each angle is strictly between 0 and π, equality of all intrinsic positions determines every sign used in the chain. This is uniqueness in the chosen coordinates, not recovery of orientation from noisy data. |

## Source and verification

Selected adaptation of the author's full companion development (126 modules). Five proof modules and extracts of SignedWalk and Bars supply the geometry. Solution bridges the elementary coordinate model to these lemmas. This branch is self-contained apart from Mathlib and its dependencies. The linked revision remains available for the other results. [Source record](https://github.com/cedredany-cyber/circular-chain-collisions/tree/4b95dc3c4ea4a2bb9f0c02356d8d1dfda0a6123d).

[Challenge.lean](Challenge.lean) states the problem independently and contains one deliberate `sorry` for each of the 5 targets. [Solution.lean](Solution.lean) exposes the proofs. The solution and its local imports contain no proof holes. The only permitted axioms are `propext`, `Quot.sound` and `Classical.choice`. The two modules are checked separately and must not be imported together.

With Elan and Git installed, start at the repository root in a fresh checkout of this revision.

```sh
lake exe cache get
lake build Challenge Solution
```

The toolchain is Lean 4.36.0. [lake-manifest.json](lake-manifest.json) pins Mathlib and its dependencies. Use [comparator.json](comparator.json) with the Palomar verification workflow for the separate comparison. A successful build alone establishes neither registration nor editorial acceptance. See [formalization.yaml](formalization.yaml) for sources and declaration-level correspondence.

## Contributions and licence

Daniel Kanaan initiated and directed the project, specified the research questions and requested counterexamples, a literature review and formal verification. OpenAI ChatGPT and Codex developed the mathematical arguments, examples and proofs, wrote the Lean code and the manuscript, compared the literature and ran the checks. Kanaan reports no personal verification or understanding of any part of the proofs. No independent human review is claimed.

Daniel Kanaan makes the original material in this Lean adaptation available under [CC BY-NC-SA 4.0](LICENSE). Give appropriate credit, link the licence, identify changes, restrict use to noncommercial purposes and share adaptations under the same terms. The article retains HEX NOAI 1.0. Lean, Mathlib and their dependencies retain their own licences.

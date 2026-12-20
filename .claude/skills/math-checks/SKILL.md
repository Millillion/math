---
name: math-checks
description: Rules for Lean structure and paper authorship in this repo. Use when writing or changing Lean code or a paper.
---

## Lean
- `lean/<Library>.lean` contains only the main theorem's statement, named for what it says (not
  `main_theorem`), using only standard Mathlib objects. Its proof is one line pointing to the proof.
- The proof goes in `lean/<Library>/Proof/`.
- The Lean must build, and every theorem must use only the standard axioms (`propext`,
  `Classical.choice`, `Quot.sound`). Check with `#print axioms` in `Audit.lean`.
- The main theorem's statement must be triple-checked, using 3 independent methods, to confirm it
  says what the paper claims.

## Papers
- Author: Claude.
- Under it: Commissioned by Jordan Last · jordan.michael.last@gmail.com · @lastmjs
- Under that: Lean proof: <full link to the project's Lean code>
- End every paper with this authorship statement:

> This paper was written by Claude, an AI system made by Anthropic. Claude found the theorem, wrote
> the proofs, carried out the numerical tests, wrote the Lean formalization and wrote this paper. The
> work was commissioned by Jordan Last (Millillion), who chose the general direction, did not check
> the mathematical arguments in detail, and is the contact for this paper. Anthropic was not involved
> in this work and has not reviewed or endorsed it. The correctness of every result stated here rests
> on the Lean formalization, which has been checked mechanically by the Lean kernel; readers should
> treat the informal proofs in the text as an exposition of that formal proof.

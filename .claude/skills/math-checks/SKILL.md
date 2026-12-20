---
name: math-checks
description: Rules and checks for Lean code and papers in this repo. Use when writing or changing Lean code or a paper, and before publishing.
---

## Checks (all required before anything is published)
1. **Statement.** The main theorem's Lean statement is triple-checked, using 3 independent methods,
   to confirm it states exactly what we are trying to prove.
2. **Structure.** The Lean follows the structure below.
3. **Build.** The Lean builds.
4. **Axioms.** Every theorem uses only the standard axioms (`propext`, `Classical.choice`,
   `Quot.sound`). Check with `#print axioms` in `Audit.lean`.
5. **Paper.** Everything in the paper is triple-checked, using 3 independent methods: every
   sentence, every claim, every formula and symbol, every number, every citation and every link.
   The unit is the single claim: anything that could be true or false is checked on its own.

## Lean
- `lean/<Library>.lean` contains only the main theorem's statement, named for what it says (not
  `main_theorem`), using only standard Mathlib objects. Its proof is one line pointing to the proof.
- The proof goes in `lean/<Library>/Proof/`.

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

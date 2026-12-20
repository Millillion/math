---
name: math-checks
description: Rules and checks for Lean code and papers in this repo. Use when writing or changing Lean code or a paper, and before publishing.
---

## Checks (all required before anything is published)
0. **Result.** Before work starts, and again before publishing, check that the main result is:
   - **Novel**: not already proved or easily derived from known work. Search the literature in 3
     independent ways and record what was searched and the closest prior work.
   - **Non-trivial**: not vacuous (the hypotheses can be met, the conclusion says something in real
     examples) and not a routine special case of a known theorem.
   - **Useful**: math others can build on: it answers a question someone posed, or is a result or
     tool others can use. Say who benefits.
   - **Claimed honestly**: the paper's novelty claims match the evidence.

   If the main result is not novel, stop and do not publish. If only a supporting piece is not
   novel, credit the prior work and carry on.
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
> in this work and has not reviewed or endorsed it. The correctness of the formalized results rests
> on the Lean formalization, which has been checked mechanically by the Lean kernel; readers should
> treat the informal proofs of the formalized results as an exposition of that formal proof.

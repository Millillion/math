# Conjectured D-finite recurrences: first run (2026-12-16)

203 OEIS entries carry a "Conjecture: D-finite with recurrence" line and no remark that it is settled.
`scripts/dfinite.py` proved 18 of them exactly from the closed-form generating function in the entry's name;
180 are not parsed yet (their formula uses notation the parser doesn't read) and 5 timed out (nested radicals).

Reading the full entries afterwards showed that 3 of the 18 already carry a note settling them
(A105696 and A242566 verified by Robert Israel in June 2026; A182959 derived from a first-order recurrence).
That leaves **15 proofs not yet recorded in the OEIS**. All 15 are machine-checked in Lean
(`lean/OeisRecurrences/`, axioms audited by the root `Audit.lean`: only propext, Classical.choice, Quot.sound):

| Entry | Recurrence order | Recurrence holds for | Fails at |
|---|---|---|---|
| A097332 | 3 | all n ≥ 2 | n = 0, 1 (before the recurrence starts) |
| A103973 | 3 | all n ≥ 3 | n = 1, 2 |
| A162479 | 5 | all n | none |
| A190788 | 7 | all n ≥ 8 | n = 7, one step past where an order-7 recurrence would start |
| A212205 | 7 | all n ≥ 7 | n ≤ 6 |
| A234269 | 4 | all n ≥ 4 | n = 2, 3 |
| A239201 | 3 | all n ≥ 3 | n = 2 |
| A242781 | 5 | all n ≥ 5 | n = 2, 3, 4 |
| A243255 | 4 | all n ≥ 3 | n = 1, 2 |
| A244884 | 3 | all n ≥ 5 | n = 3, 4 |
| A244886 | 6 | all n ≥ 5 | n = 1 … 4 |
| A247102 | 4 | all n ≥ 4 | n ≤ 3 |
| A247173 | 5 | all n ≥ 4 | n ≤ 3 |
| A261196 | 3 | all n | none |
| A292461 | 4 | all n ≥ 6 | n = 3, 4, 5 |

"Fails at" is exact: it lists every n where the left side of the recurrence is not zero, read off from the
polynomial G(x) (see the project README). A recurrence of order k can only start at n = k (plus the entry's offset),
so failures below that are expected; A190788, A244884 and A292461 fail a step or two past that point, so their
statements need "for n ≥ …" added.

These are modest results: routine once the generating function is known. Their value is closing open "conjecture"
labels with an exact range of validity.

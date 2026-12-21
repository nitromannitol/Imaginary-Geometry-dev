# Routine acyclic helper extraction request (25.6)

03:11 UTC — The existing strict nonfrozen helper
`IGBlueprint.Lib.N30_2Around.properData_around` is exactly needed at the
half-plane seed in 25.6. Its file imports S30Access solely for the final
`hprop_of_samples` using Survey; there is an actual local import path
N30_2Around → S30Access → S29Lifts → N29_2CalibratedOrdering →
N29_2Assembly → N29_2RelativeCovariance → N29_2CanonicalLine →
N29_2TipLogRead → N29_2AnalyticRead → N29_1MeasurableLift →
N29_1Secants → N29_1Deck → N29_1Dir → N29_1Fresh → S27Common →
CommonGate → GateLines → Arrivals → S25Interior. No frozen change needed.

Proposed exact nonfrozen extraction: around-extraction/N30_2AroundBase.lean
contains the first entire existing namespace before hprop_of_samples,
changing only the import to RayFamilies (additional direct Mathlib/QuantumZipper
imports may be required after compiler feedback). Original public names,
definitions and proofs unchanged. Existing N30_2Around.lean becomes the
board wrapper with original S30Access plus N30_2AroundBase import and only
hprop_of_samples, unchanged body. No duplicate declarations, no mutation of
other lanes. Request lead own/review this source relocation or authorize W1
to apply it at a safe idle; no separate ticket currently. Standard actual-import
probes and gates required. This is a routine Lib import-cycle extraction,
not a math or frozen baseline question.

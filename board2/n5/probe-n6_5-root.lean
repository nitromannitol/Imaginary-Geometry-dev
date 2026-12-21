import IGBlueprint.S06
import IGBlueprint.Lib.N6_5Complete
import IGBlueprint.Lib.N3_2Orders
import IGBlueprint.External.Yu

open IGBlueprint

theorem n6_5_probe (k : ℝ) (w : Word) (hk : flowing k) (hw : w.legal) (h : w.atMostOne) :
    ReversalByPowers k w := by
  exact Lib.N6_5.n6_5_of_inputs k w hk hw h
    n3_2 n6_3 n6_4
    (fun ρ w hw hl hr hρ ht {A B} hA hB =>
      Lib.N3_2.rectangle hk hw hl hr hρ ht hA hB)
    (fun r hpos hsort hcum =>
      External.Yu.one_sided_reversal k hk.1 hk.2.le r hpos hsort hcum)

#print axioms n6_5_probe

import IGBlueprint.Lib.N6_4FinCore

/-! # Node 6.4 from node 4.1

`n6_4_of` has the frozen type of node 6.4 as its conclusion. Its only hypothesis is the frozen
statement of node 4.1, written out in full; it is used at the parameter `k` only.

Outline. The holder law depends only on the genuine side of the word, so it is the resampling law of
node 5.3 for a legal word (`holder_draw`). Two holders with the same ends have one special disk each
and all other disks in common (`Cleft`). In the special disks one takes the law of a chord in a thin
lens, which by `chart_ac` is absolutely continuous with respect to both disk laws. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N6_4Fin

open IGBlueprint

/-- Node 6.4 from its only open input, node 4.1. -/
theorem n6_4_of
    (h41 : ∀ (q : ℝ), 0 < q →
      (∀ (N : Nest) (A B : Launch), N.valid → A.valid N → B.valid N → A.matchesOn N q B →
        Equivalent (A.experiment N q) (B.experiment N q) ∧
        ∃ G, Measurable G ∧ A.agreement N q G ∧ B.agreement N q G) ∧
      (∀ (C : Corridor) (V : Window) (w : Word) (m : ℂ → ℝ), C.fits V →
        w.ordered → Harmonic (points V) m → C.matched q w m → C.comparison V q w m))
    (k : ℝ) (s : Side) (w : Word) (b : ℝ) (hk : flowing k)
    (hw : w.ordered) (hl : ∀ r, 0 ≤ r → -2 < w.cum s r) (hb : -2 < b)
    (c d : Curve) (hc : Holder c s w) (hd : Holder d s w) (hm : SameEndsOff s c d) :
    HolderLaw k w s b c (holderDraw k w s b c) ∧
    HolderLaw k w s b d (holderDraw k w s b d) ∧
    CommonPart (holderDraw k w s b c) (holderDraw k w s b d) := by
  obtain ⟨c1, c2⟩ := holder_draw hk hw hl hb hc
  obtain ⟨d1, d2⟩ := holder_draw hk hw hl hb hd
  refine ⟨c1, d1, ?_⟩
  rw [c2, d2]
  exact common_part hk (h41 k hk.1).1 (h41 k hk.1).2 (legal_sideW hw hl) hb _ _ hc.2.2.1 hm

end IGBlueprint.Lib.N6_4Fin

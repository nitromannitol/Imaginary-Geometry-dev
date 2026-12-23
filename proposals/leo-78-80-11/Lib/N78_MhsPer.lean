import IGBlueprint.Lib.N79_1PosStaCut

/-! # Node 78.1: `strip_periodic` of `MeansFlowRoot.lean` of the other group, words unchanged -/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.E3

/-- The covering of the outer edge reads one turn of the disc per turn of the strip. -/
theorem strip_periodic (I : AnnularCut) (hI : I.marked) (n : ℤ) (w : ℂ) (hw : w ∈ I.openStrip) :
    I.diskLift (deck n w) = I.diskLift w + fullTurn * n * Complex.I ∧ I.diskTurn (deck n w) = I.diskTurn w := by
  obtain ⟨t1, -, -, t4⟩ := Lib.N79_1PosSta.turn_facts hI
  have h0 : ∀ v : ℂ, ∀ k : ℤ, deck k v = v + fullTurn * k * Complex.I := fun v k => by simp only [deck]
  refine ⟨?_, I.periodic_deck (f := I.diskTurn) t4 n hw⟩
  have h2 : I.diskLift (deck n w) - deck n w = I.diskLift w - w :=
    I.periodic_deck (f := fun v => I.diskLift v - v) (fun z hz => by
      simp only [t1 z hz]; simp only [h0]; ring) n hw
  rw [h0 w n] at h2 ⊢
  linear_combination h2

end IGBlueprint.E3

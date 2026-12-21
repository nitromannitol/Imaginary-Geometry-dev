import IGBlueprint.Lib.N28_1BankAccessStep

/-! Q011 B. Append the right records on the new short chart to the
old sequence of original-circle visits. The new records are read
through the old increasing parametrization. -/

set_option autoImplicit false
noncomputable section
open Set
open scoped NNReal Real

namespace IGBlueprint.Lib.N28_1BankContactStep

open N28_1BankState

/-- The original-circle contact record uses the old coordinate until
its cut and the old access reader composed with the new contact
coordinate thereafter. -/
theorem contact_step {W : Angle} {s t : ℝ≥0} {l f a b : ℝ} {X : ℝ→ℝ} {c : ℝ≥0→ℝ}
    (hl : l∈Ico 0 (2*π)) (hfa : f≤a) (hab : a<b)
    (hMono : StrictMonoOn X (Ioo f b)) (hBij : BijOn X (Ioo f b) (Ioo l (2*π)))
    (hOldMono : StrictMonoOn c (hits W s))
    (hOld : ∀ u∈hits W s,c u∈Ioc 0 l ∧ radialTip W u=cis (W 0+c u))
    (y : ℝ≥0→ℝ)
    (hNew : ∀ u∈hits W (s+t),s<u→y u∈Ioc f a ∧ radialTip W u=cis (W 0+X (y u)))
    (hNewMono : StrictMonoOn y (hits W (s+t)∩Ioi s)) :
    let l' := if a=f then l else X a
    l'∈Ico 0 (2*π) ∧ ∃ c' : ℝ≥0→ℝ,StrictMonoOn c' (hits W (s+t)) ∧
      ∀ u∈hits W (s+t),c' u∈Ioc 0 l' ∧ radialTip W u=cis (W 0+c' u) := by
  let l' := if a=f then l else X a
  have hAl : a≠f→l<X a := fun h=>(hBij.mapsTo ⟨lt_of_le_of_ne hfa (Ne.symm h),hab⟩).1
  have hll : l≤l' := by
    by_cases h : a=f
    · simp [l',h]
    · simpa [l',h] using (hAl h).le
  have hupper : l'<2*π := by
    by_cases h : a=f
    · simpa [l',h] using hl.2
    · simpa [l',h] using (hBij.mapsTo ⟨lt_of_le_of_ne hfa (Ne.symm h),hab⟩).2
  let c' (u : ℝ≥0) := if u≤ s then c u else X (y u)
  have hOldHit (u : ℝ≥0) (hu : u∈hits W (s+t)) (hus : u≤ s) : u∈hits W s :=
    ⟨⟨hu.1.1,hus⟩,hu.2⟩
  have hY (u : ℝ≥0) (hu : u∈hits W (s+t)) (hus : s<u) : y u∈Ioo f b :=
    ⟨(hNew u hu hus).1.1,(hNew u hu hus).1.2.trans_lt hab⟩
  refine ⟨⟨hl.1.trans hll,hupper⟩,c',?_,?_⟩
  · intro u hu v hv huv
    by_cases hus : u≤ s
    · by_cases hvs : v≤ s
      · simpa [c',hus,hvs] using hOldMono (hOldHit u hu hus) (hOldHit v hv hvs) huv
      · have hL := (hOld u (hOldHit u hu hus)).1.2
        have hR := (hBij.mapsTo (hY v hv (lt_of_not_ge hvs))).1
        simpa [c',hus,hvs] using hL.trans_lt hR
    · have hvs : ¬v≤ s := fun h=>hus (huv.le.trans h)
      have hM := hNewMono ⟨hu,lt_of_not_ge hus⟩ ⟨hv,lt_of_not_ge hvs⟩ huv
      simpa [c',hus,hvs] using hMono (hY u hu (lt_of_not_ge hus)) (hY v hv (lt_of_not_ge hvs)) hM
  · intro u hu
    by_cases hus : u≤ s
    · obtain ⟨hC,hread⟩ := hOld u (hOldHit u hu hus)
      simpa [c',hus] using And.intro (show c u∈Ioc 0 l' from ⟨hC.1,hC.2.trans hll⟩) hread
    · obtain ⟨hC,hread⟩ := hNew u hu (lt_of_not_ge hus)
      have ha : a≠f := fun he=>hC.1.not_ge (he ▸ hC.2)
      have hXu := hBij.mapsTo (hY u hu (lt_of_not_ge hus))
      have hXa : X (y u)≤X a := hMono.monotoneOn (hY u hu (lt_of_not_ge hus))
        ⟨lt_of_le_of_ne hfa (Ne.symm ha),hab⟩ hC.2
      simpa [c',hus,l',ha] using And.intro (show X (y u)∈Ioc 0 (X a) from ⟨hl.1.trans_lt hXu.1,hXa⟩) hread

end IGBlueprint.Lib.N28_1BankContactStep

#print axioms IGBlueprint.Lib.N28_1BankContactStep.contact_step

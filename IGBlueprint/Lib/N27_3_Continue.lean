import IGBlueprint.Arrivals

/-!
# Node 27.3: continuation of a matched pair up to a later time
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3

theorem continue_match {a b : Passage} {k s t v : ℝ} (hsv : s < v)
    (h0 : a.matchedOut b k s t)
    (hpers : ∀ s t, a.freshAt b s t → a.matchedIn b k s t → a.matchedOut b k s t)
    (hc : let M := fun u w => w ∈ b.I ∧ t < w ∧ a.agreesOn b k s u t w ∧
            Icc t w ⊆ b.I ∧ (∀ y ∈ Icc t w, b.fresh y) ∧ a.freshAt b u w
          IsClosed ({u | u = s ∨ ∃ w, M u w} ∩ Icc s v))
    (hstep : let M := fun u w => w ∈ b.I ∧ t < w ∧ a.agreesOn b k s u t w ∧
               Icc t w ⊆ b.I ∧ (∀ y ∈ Icc t w, b.fresh y) ∧ a.freshAt b u w
             ∀ u ∈ Ico s v, ∀ w, (u = s ∧ w = t ∨ M u w) → a.matchedOut b k u w →
               ∃ u' ∈ Ioc u v, ∃ w', M u' w')
    (hs : s ∈ a.I) (ht : t ∈ b.I) :
    ∃ w ∈ b.I, t < w ∧ a.agreesOn b k s v t w ∧ Icc t w ⊆ b.I ∧
      ∀ y ∈ Icc t w, b.fresh y := by
  have hv : v ∈ {u | u = s ∨ ∃ w, w ∈ b.I ∧ t < w ∧ a.agreesOn b k s u t w ∧
      Icc t w ⊆ b.I ∧ (∀ y ∈ Icc t w, b.fresh y) ∧ a.freshAt b u w} := by
    refine IsClosed.mem_of_ge_of_forall_exists_gt hc (Or.inl rfl) hsv.le ?_
    rintro u ⟨huS, huI⟩
    have key : ∃ w, (u = s ∧ w = t ∨ w ∈ b.I ∧ t < w ∧ a.agreesOn b k s u t w ∧
        Icc t w ⊆ b.I ∧ (∀ y ∈ Icc t w, b.fresh y) ∧ a.freshAt b u w) ∧
        a.matchedOut b k u w := by
      by_cases hu : u = s
      · exact ⟨t, Or.inl ⟨hu, rfl⟩, hu ▸ h0⟩
      · rcases huS with h | ⟨w, hwI, htw, hag, hsub, hfr, hfa⟩
        · exact absurd h hu
        have hsu : s < u := lt_of_le_of_ne huI.1 (Ne.symm hu)
        exact ⟨w, Or.inr ⟨hwI, htw, hag, hsub, hfr, hfa⟩,
          hpers u w hfa ⟨s, hs, t, ht, hsu, htw, hag⟩⟩
    obtain ⟨w, hw, hout⟩ := key
    obtain ⟨u', hu', w', hM⟩ := hstep u huI w hw hout
    exact ⟨u', Or.inr ⟨w', hM⟩, hu'⟩
  rcases hv with h | ⟨w, hwI, htw, hag, hsub, hfr, -⟩
  · exact absurd h hsv.ne'
  exact ⟨w, hwI, htw, hag, hsub, hfr⟩

end IGBlueprint.Lib.N27_3

import IGBlueprint.Lib.N72_8FinTla2Mat

/-!
# Node 72.8, `LapStep`: the path of the partner follows the lap

`fol_inv`: if `Y` follows `X` through a chart, then `X` follows `Y` through the inverse chart. `lap_follow`: `LocalGo` in the tube chart, inverted, with `fol_upto`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_8Fin.Ttl

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_4 (openingWord)
open IGBlueprint.Lib.N72_8Fin.Tsn (Fol FullS StS Match Matched LocalGo)

variable {k : ℝ} {w₁ v : Word} {X₁ XL X Y : Stage} {h h' : HField} {τ : Tsn.Tube}

/-- **The other direction.** -/
theorem fol_inv {Φ Φ' : ℂ → ℂ} {W W' : Set ℂ} (hi : ∀ z ∈ W, Φ z ∈ W' ∧ Φ' (Φ z) = z) {σ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hI : Icc a b ⊆ Ico 0 1)
    (hF : Fol Φ W X Y σ (Icc a b)) : ∃ σ', Fol Φ' W' Y X σ' (Icc (σ a) (σ b)) ∧ ∀ u ∈ Icc a b, σ' (σ u) = u := by
  obtain ⟨h1, h2, h3, h4⟩ := hF
  have hinj := h2.injOn
  have him : σ '' Icc a b = Icc (σ a) (σ b) := by
    refine Subset.antisymm ?_ (intermediate_value_Icc hab h1)
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨h2.monotoneOn ⟨le_rfl, hab⟩ hu hu.1, h2.monotoneOn hu ⟨hab, le_rfl⟩ hu.2⟩
  set σ' := Function.invFunOn σ (Icc a b) with hσ'
  have hl : ∀ u ∈ Icc a b, σ' (σ u) = u := fun u hu => hinj.leftInvOn_invFunOn hu
  refine ⟨σ', ⟨?_, ?_, ?_, ?_⟩, hl⟩
  · rw [← him]; exact N66_1Fin.cont_inv isCompact_Icc h1 hinj
  · rw [← him]
    rintro _ ⟨u, hu, rfl⟩ _ ⟨u', hu', rfl⟩ huu
    rw [hl u hu, hl u' hu']; exact (h2.lt_iff_lt hu hu').1 huu
  · rw [← him]
    rintro _ ⟨u, hu, rfl⟩
    rw [hl u hu]; exact hI hu
  · rw [← him]
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨z, hz, h5, h6⟩ := h4 u hu
    obtain ⟨h7, h8⟩ := hi z hz
    exact ⟨Φ z, h7, h6, by rw [hl u hu, h5, h8]⟩

/-- The inverse of the tube chart on the good part. -/
def bck (τ : Tsn.Tube) : ℂ → ℂ := Function.invFunOn τ.ψ (dom τ)

theorem bck_psi (hτ : τ.Good) {z : ℂ} (hz : z ∈ dom τ) : bck τ (τ.ψ z) = z := ((tube_cont hτ).2.mono (dom_up hτ)).leftInvOn_invFunOn hz

theorem psi_bck {z : ℂ} (hz : z ∈ τ.ψ '' dom τ) : τ.ψ (bck τ z) = z ∧ bck τ z ∈ dom τ :=
  ⟨Function.invFunOn_eq hz, Function.invFunOn_mem hz⟩

theorem bck_cont (hτ : τ.Good) : ContinuousOn (bck τ) (τ.ψ '' dom τ) := by
  obtain ⟨F, h1, h2, h3, -⟩ := hτ.ext
  have hup : ∀ z ∈ dom τ, pt z ∈ closure half := fun z hz => by
    have h5 : z ∈ closure H := by
      rw [show H = {w : ℂ | 0 < w.im} from rfl, Complex.closure_setOfPred_lt_im]; exact dom_up hτ hz
    exact image_closure_subset_closure_image OnePoint.continuous_coe ⟨z, h5, rfl⟩
  have hc := N66_1Fin.cont_inv isClosed_closure.isCompact h1 h2
  have he : ∀ z ∈ dom τ, Function.invFunOn F (closure half) (pt (τ.ψ z)) = pt z := fun z hz => by
    rw [← h3 z (dom_up hτ hz)]; exact h2.leftInvOn_invFunOn (hup z hz)
  have hm : MapsTo (fun y : ℂ => pt y) (τ.ψ '' dom τ) (F '' closure half) := by
    rintro _ ⟨z, hz, rfl⟩; exact ⟨pt z, hup z hz, h3 z (dom_up hτ hz)⟩
  have h4 : ContinuousOn (fun y : ℂ => Function.invFunOn F (closure half) (pt y)) (τ.ψ '' dom τ) := hc.comp OnePoint.continuous_coe.continuousOn hm
  refine (OnePoint.isOpenEmbedding_coe (X := ℂ)).isInducing.continuousOn_iff.2 (h4.congr ?_)
  rintro _ ⟨z, hz, rfl⟩
  show pt (bck τ (τ.ψ z)) = _
  rw [bck_psi hτ hz]; exact (he z hz).symm

/-- **The partner follows the lap**, as long as the lap is in the good part of the tube. -/
theorem lap_follow {Eg : Set StS} (hg : ∀ w v X Y g h, (w, (X, g)) ∈ Eg → (v, (Y, h)) ∈ Eg → ∀ Φ a W J, Match k w v g h Φ a W J →
      ((0 : ℝ) ∈ J → Φ 0 = 0 → openingWord w = openingWord v → ∃ o ∈ Ioo (0 : ℝ) 1, ∃ σ, σ 0 = 0 ∧ Fol Φ (W ∪ Complex.ofReal '' J) X Y σ (Icc 0 o)) ∧
      ∀ o ∈ Ioo (0 : ℝ) 1, ∀ o₁ ∈ Ioo (0 : ℝ) o, ∀ σ, Fol Φ (W ∪ Complex.ofReal '' J) X Y σ (Icc o₁ o) →
        ∃ o₂ ∈ Ioo o 1, ∃ σ', EqOn σ' σ (Icc o₁ o) ∧ Fol Φ (W ∪ Complex.ofReal '' J) X Y σ' (Icc o₁ o₂))
    (hτ : τ.Good) (hM : Match k v w₁ h' h τ.ψ τ.β (points τ.V) (inn τ)) (hop : openingWord v = openingWord w₁)
    (hX : Nice k w₁ X₁ h) (hL : Nice k v XL h') (hXg : (w₁, (X₁, h)) ∈ Eg) (hLg : (v, (XL, h')) ∈ Eg) (hL1 : XL.path.run 1 = pole)
    {T : ℝ} (hT : T ∈ Ioo (0 : ℝ) 1) (hin : ∀ u ∈ Icc 0 T, tr X₁ u ∈ τ.ψ '' dom τ) :
    ∃ σ, σ 0 = 0 ∧ Fol (bck τ) (τ.ψ '' dom τ) X₁ XL σ (Icc 0 T) := by
  have hi1 : ∀ z ∈ dom τ, τ.ψ z ∈ τ.ψ '' dom τ ∧ bck τ (τ.ψ z) = z := fun z hz => ⟨⟨z, hz, rfl⟩, bck_psi hτ hz⟩
  have hi2 : ∀ z ∈ τ.ψ '' dom τ, bck τ z ∈ dom τ ∧ τ.ψ (bck τ z) = z := fun z hz => ⟨(psi_bck hz).2, (psi_bck hz).1⟩
  have hg' := hg v w₁ XL X₁ h' h hLg hXg τ.ψ τ.β _ _ hM
  refine fol_upto hX hL hL1 hT hin (bck_cont hτ) ?_ ?_
  · obtain ⟨o, ho, σ, h1, h2⟩ := hg'.1 (inn_zero hτ) hτ.zero hop
    obtain ⟨σ', h3, h4⟩ := fol_inv hi1 ho.1.le (fun u hu => ⟨hu.1, hu.2.trans_lt ho.2⟩) h2
    have hoo : o ∈ Icc 0 o := ⟨ho.1.le, le_rfl⟩
    rw [h1] at h3
    refine ⟨σ o, ⟨by rw [← h1]; exact h2.2.1 ⟨le_rfl, ho.1.le⟩ hoo ho.1, (h2.2.2.1 hoo).2⟩, σ', ?_, h3⟩
    have h5 := h4 0 ⟨le_rfl, ho.1.le⟩
    rwa [h1] at h5
  · intro o ho σ hσ hF
    have ho1 : o < 1 := ho.2.trans hT.2
    have hoo : o ∈ Icc 0 o := ⟨ho.1.le, le_rfl⟩
    obtain ⟨σ₁, h1, h2⟩ := fol_inv hi2 ho.1.le (fun u hu => ⟨hu.1, hu.2.trans_lt ho1⟩) hF
    rw [hσ] at h1
    set p := σ o with hp
    have hp0 : 0 < p := by rw [← hσ]; exact hF.2.1 ⟨le_rfl, ho.1.le⟩ hoo ho.1
    have hp1 : p < 1 := (hF.2.2.1 hoo).2
    obtain ⟨p₂, hp₂, σ₂, h3, h4⟩ := hg'.2 p ⟨hp0, hp1⟩ (p / 2) ⟨by linarith, by linarith⟩ σ₁ (h1.mono (Icc_subset_Icc (by linarith) le_rfl))
    obtain ⟨σ₃, h5, h6⟩ := fol_glue ⟨by linarith, by linarith⟩ hp₂.1 h1 h4 h3
    have h7 : σ₁ 0 = 0 := by
      have h70 := h2 0 ⟨le_rfl, ho.1.le⟩
      rwa [hσ] at h70
    have hsub : Icc 0 p ⊆ Icc 0 p₂ := Icc_subset_Icc le_rfl hp₂.1.le
    have h8 : σ₃ p = o := by
      rw [fol_unique hX (h6.mono hsub) h1 ⟨hp0.le, le_rfl⟩]; exact h2 o hoo
    have hp20 : (0 : ℝ) ≤ p₂ := (hp0.trans hp₂.1).le
    obtain ⟨σ₄, h9, h10⟩ := fol_inv hi1 hp20 (fun u hu => ⟨hu.1, hu.2.trans_lt hp₂.2⟩) h6
    have h30 : σ₃ 0 = 0 := h5.trans h7
    rw [h30] at h9
    refine ⟨σ₃ p₂, by rw [← h8]; exact h6.2.1 (hsub ⟨hp0.le, le_rfl⟩) ⟨hp20, le_rfl⟩ hp₂.1, σ₄, ?_, h9⟩
    have := h10 0 ⟨le_rfl, hp20⟩; rwa [h30] at this

end IGBlueprint.Lib.N72_8Fin.Ttl

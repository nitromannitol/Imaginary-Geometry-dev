import MoT.Anc3Test
import MoT.S03S2A

/-!
# 15.A51, part B: the length of `h(a ·) + Q log a + b`, for all `a > 0`, `b` at once

`readings_move`: if the one field `h` satisfies the rule of the length (`Anc.EdgeRule`), then all the fields `h(a ·) + Q log a + b` have the readings
of the length. This is needed for the zooms, whose dilation is read from the field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint MoT.Anc
open scoped NNReal ENNReal Real Classical

namespace MoT.S15A51

variable {γ : ℝ} {h : HField} {a b : ℝ}

theorem reg_zero (U : Window) : regular U (fun _ => (0 : ℝ)) = 0 := by
  refine Lib.N25_2.fld_ext fun φ => ?_
  rw [Lib.N25_2.regular_apply (locallyIntegrable_zero.locallyIntegrableOn _)]
  simp

theorem shift_zero {U : Window} (h : Fld U) : shift h 0 = h := by
  unfold shift; rw [reg_zero, add_zero]

/-- The closed half-plane without `0`. -/
theorem edge_set : points hWin ∪ onLine {0}ᶜ = {z : ℂ | 0 ≤ z.im ∧ z ≠ 0} := by
  ext z
  constructor
  · rintro (hz | ⟨x, hx, rfl⟩)
    · have hz' : 0 < z.im := hz
      exact ⟨hz'.le, fun h0 => by simp [h0] at hz'⟩
    · exact ⟨by simp, by simpa using hx⟩
  · rintro ⟨h1, h2⟩
    rcases eq_or_lt_of_le h1 with h3 | h3
    · refine Or.inr ⟨z.re, fun h4 => h2 (Complex.ext h4 h3.symm), Complex.ext (by simp) (by simpa using h3)⟩
    · exact Or.inl h3

/-- The field `h(a ·) + Q log a + b`. -/
abbrev mv (γ a b : ℝ) (h : HField) : HField := shift (chg γ hWin (mulChart (a : ℂ)) h) b

theorem mv_one (γ : ℝ) (h : HField) : mv γ 1 0 h = h := by
  have h1 : mulChart ((1 : ℝ) : ℂ) = id := by funext z; simp [mulChart]
  unfold mv; rw [shift_zero, h1, chg_id]

theorem chg_mv {c : ℝ} (ha : 0 < a) (hc : 0 < c) : chg γ hWin (mulChart (c : ℂ)) (mv γ a b h) = mv γ (a * c) b h := by
  unfold mv shift
  rw [S03S2.chg_add γ (conf_mul_half hc) _ continuousOn_const, chg_comp γ (conf_mul_half ha) (conf_mul_half hc)]
  congr 2
  funext z
  show (a : ℂ) * ((c : ℂ) * z) = ((a * c : ℝ) : ℂ) * z
  rw [Complex.ofReal_mul, mul_assoc]

/-- All additions and all charts of the moved field, read from the rule for `h`. -/
theorem rule_move (H : EdgeRule γ hWin {0}ᶜ h) (ha : 0 < a) {v : ℂ → ℝ} (hv : ContinuousOn v {z | 0 ≤ z.im ∧ z ≠ 0})
    {ψ : ℂ → ℂ} {I : Set ℝ} {g : ℝ → ℝ} (hψ : Conf ψ hWin hWin) (hI : IsOpen I)
    (hg : ∀ x ∈ I, g x ≠ 0 ∧ Tendsto ψ (𝓝[points hWin] (x : ℂ)) (𝓝 (g x : ℂ))) :
    QuantumZipper.IsVagueLimitOnR I (lenSeq γ (chg γ hWin ψ (mv γ a b h + regular hWin v)))
      (qLenOn γ I (chg γ hWin ψ (mv γ a b h + regular hWin v))) ∧
    diffuseSupport I (qLenOn γ I (chg γ hWin ψ (mv γ a b h + regular hWin v))) ∧
    ∀ B ⊆ I, MeasurableSet B → qLenOn γ I (chg γ hWin ψ (mv γ a b h + regular hWin v)) B =
      ∫⁻ x in (fun x => a * g x) '' B, ENNReal.ofReal (Real.exp (γ / 2 * (b + v ((a : ℂ)⁻¹ * x)))) ∂qLen γ h := by
  have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
  have hm := conf_mul_half ha
  set w : ℂ → ℝ := fun z => b + v ((a : ℂ)⁻¹ * z) with hw
  have hwc : ContinuousOn w (points hWin ∪ onLine {0}ᶜ) := by
    rw [edge_set]
    refine continuousOn_const.add (hv.comp (continuous_const.mul continuous_id).continuousOn fun z hz => ⟨?_, ?_⟩)
    · have : ((a : ℂ)⁻¹ * z).im = a⁻¹ * z.im := by rw [← Complex.ofReal_inv, Complex.im_ofReal_mul]
      show 0 ≤ ((a : ℂ)⁻¹ * z).im
      rw [this]; exact mul_nonneg (inv_pos.2 ha).le hz.1
    · exact mul_ne_zero (inv_ne_zero ha0) hz.2
  have hvp : ContinuousOn v (points hWin) := hv.mono (edge_set ▸ subset_union_left)
  have e1 : mv γ a b h + regular hWin v = chg γ hWin (mulChart (a : ℂ)) (h + regular hWin w) := by
    rw [S03S2.chg_add γ hm h (hwc.mono subset_union_left)]
    unfold mv shift
    rw [add_assoc, ← S03S2.reg_add (S03S2.loc_cont continuousOn_const) (S03S2.loc_cont hvp)]
    congr 2
    funext z
    show b + v z = b + v ((a : ℂ)⁻¹ * ((a : ℂ) * z))
    rw [inv_mul_cancel_left₀ ha0]
  have hE : EdgeChart (mulChart (a : ℂ) ∘ ψ) hWin hWin I {0}ᶜ fun x => a * g x := by
    refine ⟨hm.comp hψ, flatEdge_half hI, fun x hx => ⟨mul_ne_zero ha.ne' (hg x hx).1, ?_⟩⟩
    have := (hg x hx).2.const_mul (a : ℂ)
    rw [← Complex.ofReal_mul] at this
    exact this
  have h1 := H w hwc hWin _ I _ hE
  rw [← chg_comp γ hm hψ, ← e1] at h1
  simp only [edgeSeq_half, edgeLen_half] at h1
  exact h1

theorem tendsto_id' (x : ℝ) : Tendsto (id : ℂ → ℂ) (𝓝[points hWin] (x : ℂ)) (𝓝 (x : ℂ)) := tendsto_id.mono_left nhdsWithin_le_nhds

/-- **The length of the moved field**, for all sets. -/
theorem len_move (H : EdgeRule γ hWin {0}ᶜ h) (ha : 0 < a) (A : Set ℝ) :
    qLen γ (mv γ a b h) A = ENNReal.ofReal (Real.exp (γ / 2 * b)) * qLen γ h ((fun x => a * x) '' A) := by
  have h0 := rule_move (b := b) H ha (v := fun _ => 0) continuousOn_const (conf_id hWin) isOpen_compl_singleton
    (g := fun x => x) fun x hx => ⟨hx, tendsto_id' x⟩
  simp only [reg_zero, add_zero, chg_id] at h0
  have h1 := rule_move (b := 0) H one_pos (v := fun _ => 0) continuousOn_const (conf_id hWin) isOpen_compl_singleton
    (g := fun x => x) fun x hx => ⟨hx, tendsto_id' x⟩
  simp only [reg_zero, add_zero, chg_id, mv_one] at h1
  have hn : qLen γ h {0} = 0 := h1.2.1.1 0
  let e : ℝ ≃ᵐ ℝ := (Homeomorph.mulLeft₀ a ha.ne').symm.toMeasurableEquiv
  have he : ∀ A : Set ℝ, e ⁻¹' A = (fun x => a * x) '' A := fun A => ((Homeomorph.mulLeft₀ a ha.ne').toEquiv.image_eq_preimage_symm A).symm
  have key : qLen γ (mv γ a b h) = ENNReal.ofReal (Real.exp (γ / 2 * b)) • (qLen γ h).map e := by
    ext B hB
    have hB' : MeasurableSet (B ∩ {0}ᶜ) := hB.inter (measurableSet_singleton 0).compl
    have e1 : qLen γ (mv γ a b h) B = qLen γ (mv γ a b h) (B ∩ {0}ᶜ) := (measure_inter_conull h0.1.1).symm
    rw [e1]
    refine (h0.2.2 _ inter_subset_right hB').trans ?_
    rw [setLIntegral_const, Measure.smul_apply, e.map_apply, he, smul_eq_mul]
    congr 1
    refine measure_congr (ae_eq_set.2 ⟨?_, ?_⟩)
    · rw [sdiff_eq_empty.2 (image_mono inter_subset_left), measure_empty]
    · refine measure_mono_null ?_ hn
      rintro _ ⟨⟨x, hx, rfl⟩, h2⟩
      by_contra h3
      exact h2 ⟨x, ⟨hx, fun h4 => h3 (by rw [mem_singleton_iff.1 h4]; simp)⟩, rfl⟩
  rw [key, Measure.smul_apply, e.map_apply, he, smul_eq_mul]

/-- **All the fields `h(a ·) + Q log a + b` have the readings of the length.** -/
theorem readings_move (H : EdgeRule γ hWin {0}ᶜ h) (ha : 0 < a) (b : ℝ) : LengthReadings γ (mv γ a b h) := by
  have h0 := rule_move (b := b) H ha (v := fun _ => 0) continuousOn_const (conf_id hWin) isOpen_compl_singleton
    (g := fun x => x) fun x hx => ⟨hx, tendsto_id' x⟩
  simp only [reg_zero, add_zero, chg_id] at h0
  have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
  have hemb : MeasurableEmbedding fun x : ℝ => a * x := measurableEmbedding_mulLeft₀ ha.ne'
  refine ⟨h0.1, h0.2.1, fun u hu => ?_, fun ψ hψ I hI g hg B hB hBm => ?_⟩
  · have h1 := rule_move (b := b) H ha hu (conf_id hWin) isOpen_compl_singleton (g := fun x => x) fun x hx => ⟨hx, tendsto_id' x⟩
    simp only [chg_id] at h1
    ext B hB
    have hB' : MeasurableSet (B ∩ {0}ᶜ) := hB.inter (measurableSet_singleton 0).compl
    have e1 : qLen γ (mv γ a b h + regular hWin u) B = qLen γ (mv γ a b h + regular hWin u) (B ∩ {0}ᶜ) :=
      (measure_inter_conull h1.1.1).symm
    rw [e1, withDensity_apply _ hB]
    refine (h1.2.2 _ inter_subset_right hB').trans ?_
    have e2 : ∀ S : Set ℝ, MeasurableSet S → ((qLen γ (mv γ a b h)).restrict S).map (fun x => a * x) =
        ENNReal.ofReal (Real.exp (γ / 2 * b)) • (qLen γ h).restrict ((fun x => a * x) '' S) := fun S hS => by
      ext T hT
      rw [Measure.map_apply hemb.measurable hT, Measure.restrict_apply (hemb.measurable hT), len_move H ha, Measure.smul_apply,
        Measure.restrict_apply hT, smul_eq_mul, image_preimage_inter]
    have e3 : ∫⁻ x in B, ENNReal.ofReal (Real.exp (γ / 2 * u x)) ∂qLen γ (mv γ a b h) =
        ∫⁻ x in B ∩ {0}ᶜ, ENNReal.ofReal (Real.exp (γ / 2 * u x)) ∂qLen γ (mv γ a b h) :=
      setLIntegral_congr (inter_ae_eq_left_of_ae_eq_univ (ae_eq_univ.2 h0.1.1)).symm
    rw [e3]
    have e4 : ∫⁻ x in B ∩ {0}ᶜ, ENNReal.ofReal (Real.exp (γ / 2 * u x)) ∂qLen γ (mv γ a b h) =
        ∫⁻ x, ENNReal.ofReal (Real.exp (γ / 2 * u ((a : ℂ)⁻¹ * x))) ∂((qLen γ (mv γ a b h)).restrict (B ∩ {0}ᶜ)).map (fun x => a * x) := by
      rw [hemb.lintegral_map]
      refine lintegral_congr fun x => ?_
      rw [Complex.ofReal_mul, inv_mul_cancel_left₀ ha0]
    rw [e4, e2 _ hB', lintegral_smul_measure, smul_eq_mul, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun x => ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, mul_add]
  · have h1 := rule_move (b := b) H ha (v := fun _ => 0) continuousOn_const hψ hI hg
    simp only [reg_zero, add_zero] at h1
    rw [h1.2.2 B hB hBm, setLIntegral_const, len_move H ha, image_image]

theorem readings {H : EdgeRule γ hWin {0}ᶜ h} : LengthReadings γ h := by
  have := readings_move H one_pos 0
  rwa [mv_one] at this

end MoT.S15A51

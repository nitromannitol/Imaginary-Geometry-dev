import IGBlueprint.Lib.N72_3FinRooSca

/-!
# Node 72.3, `RootStep`: a null set does not contain the last swallowed point

`law_scale`: the driver of the chord with one force is invariant under scaling. `tp_null`: for a null set `N` there is a countable set `S` of times, dense in `(0, ∞)`,
such that almost surely at no time of `S` the last swallowed point is in `N`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open InteractingSLE InteractingSLE.MartChar.RealFlow
open QuantumZipper.RS (CPath canonBM measurable_canonBM continuous_canonBM toCPath measurable_toCPath)
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_3Fin.Roo

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N38_3Fin
open IGBlueprint.Lib.ExtMillerWu (cD cT cDr wiener_unique ae_eq_cD measurable_cD)
open IGBlueprint.Lib.BesselHit (scaleBM isPreBrownianReal_scaleBM continuous_scaleBM measurable_scaleBM)

variable {K ρ : ℝ}

theorem measurable_Sc (l : ℝ≥0) : Measurable (Sc l) := measurable_pi_iff.2 fun t => (measurable_pi_apply (l * t)).const_mul _

/-- **The law of the driver is invariant under scaling.** -/
theorem law_scale (hK : 0 < K) (hρ : -2 < ρ) {ν : Measure CPath} (hν : IsBrownianReal canonBM ν) {l : ℝ≥0} (hl : 0 < l) :
    ν.map (fun f => Sc l (cD K ρ f)) = ν.map (cD K ρ) := by
  have hB := hν.toIsPreBrownianReal
  have hsc := isPreBrownianReal_scaleBM hB hl
  have hm := measurable_scaleBM measurable_canonBM l
  have hc := continuous_scaleBM continuous_canonBM l
  have h1 : ∀ᵐ f ∂ν, Bessel.IsBesselPath (ρ + 2) 0 (fun t => -(√K * canonBM t f)) (cT K ρ f) := by
    filter_upwards [Bessel.ae_isBesselPath hB.neg (fun f => (continuous_canonBM f).neg) (fun t => (measurable_canonBM t).neg)
      (div_pos (by linarith : 0 < ρ + 2) hK) le_rfl] with f h
    have h' := h.const_mul (Real.sqrt_pos.2 hK)
    rw [Real.sq_sqrt hK.le, mul_div_cancel₀ _ hK.ne', mul_zero] at h'
    have e : (fun t => √K * (-canonBM) t f) = fun t => -(√K * canonBM t f) := by funext t; simp
    rw [e] at h'
    exact h'
  have h2 := ae_eq_cD (κ := K) (ρ := ρ) (B := scaleBM l canonBM) (W := fun t f => Sc l (cD K ρ f) t)
    (U := fun t f => (√(l : ℝ))⁻¹ * cT K ρ f (l * t)) hK hρ hm hc hsc (ae_of_all _ fun _ _ => rfl)
    (h1.mono fun f h => by
      have h' := BesselHit.IsBesselPath.scale hl h
      have e : (fun t => (√(l : ℝ))⁻¹ * -(√K * canonBM (l * t) f)) = fun t => -(√K * scaleBM l canonBM t f) := by
        funext t; simp only [scaleBM]; ring
      rwa [e] at h')
    (ae_of_all _ fun f t => by simp only [Sc, cD, scaleBM]; ring)
  have h3 : ν.map (toCPath (scaleBM l canonBM) hc) = ν := by
    have := QuantumZipper.RS.isBrownianReal_canonBM hsc hm hc
    exact wiener_unique this hν
  rw [Measure.map_congr h2]
  have := Measure.map_map (μ := ν) (measurable_cD hK hρ) (measurable_toCPath hm hc)
  rw [h3] at this
  exact this.symm

/-- The set of the numbers of a set of positive reals. -/
def Nm (N : Set ℝ) : Set ℝ≥0∞ := {z | z ≠ ⊤ ∧ z ≠ 0 ∧ z.toReal ∈ N}

theorem measurable_Nm {N : Set ℝ} (hN : MeasurableSet N) : MeasurableSet (Nm N) :=
  (measurableSet_singleton _).compl.inter ((measurableSet_singleton _).compl.inter (ENNReal.measurable_toReal hN))

/-- For a fixed number almost every multiple with a square root is outside a null set. -/
theorem sqrt_null {N : Set ℝ} (hN : volume N = 0) (m : ℝ≥0∞) : ∀ᵐ v ∂(volume.restrict (Ioi (0 : ℝ))), ENNReal.ofReal √v * m ∉ Nm N := by
  rw [ae_restrict_iff' measurableSet_Ioi, ae_iff]
  rcases eq_or_ne m ⊤ with rfl | hm
  · refine measure_mono_null (t := ∅) (fun v hv => ?_) measure_empty
    obtain ⟨hv0, hv⟩ := Classical.not_imp.1 hv
    refine (not_not.1 hv).1 (ENNReal.mul_top ?_)
    exact (ENNReal.ofReal_pos.2 (Real.sqrt_pos.2 hv0)).ne'
  rcases eq_or_ne m 0 with rfl | hm0
  · refine measure_mono_null (t := ∅) (fun v hv => ?_) measure_empty
    obtain ⟨-, hv⟩ := Classical.not_imp.1 hv
    exact (not_not.1 hv).2.1 (mul_zero _)
  have hc : 0 < m.toReal := ENNReal.toReal_pos hm0 hm
  refine measure_mono_null (t := (fun y : ℝ => (y / m.toReal) ^ 2) '' N) (fun v hv => ?_)
    (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume (f := fun y : ℝ => (y / m.toReal) ^ 2) (by fun_prop) hN)
  obtain ⟨hv0, hv⟩ := Classical.not_imp.1 hv
  have h1 := (not_not.1 hv).2.2
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at h1
  refine ⟨_, h1, ?_⟩
  simp only
  rw [mul_div_cancel_right₀ _ hc.ne', Real.sq_sqrt (le_of_lt hv0)]

/-- **At almost every fixed time the last swallowed point is not in a null set.** -/
theorem ob_null (hK : 0 < K) (hρ : -2 < ρ) (σ : ℝ) {N : Set ℝ} (hNm : MeasurableSet N) (hN : volume N = 0) {ν : Measure CPath} (hν : IsBrownianReal canonBM ν) :
    ∀ᵐ v ∂(volume.restrict (Ioi (0 : ℝ))), ∀ᵐ f ∂ν, Ob σ (cD K ρ f) v.toNNReal ∉ Nm N := by
  have := ExtYuOne.bm_prob hν
  have hE := measurable_Nm hNm
  have hO : Measurable fun f => Ob σ (cD K ρ f) 1 := (measurable_Ob σ 1).comp (measurable_cD hK hρ)
  have h1 : ∀ᵐ f ∂ν, ∀ᵐ v ∂(volume.restrict (Ioi (0 : ℝ))), ENNReal.ofReal √v * Ob σ (cD K ρ f) 1 ∉ Nm N :=
    ae_of_all _ fun f => sqrt_null hN _
  have h2 : MeasurableSet {p : CPath × ℝ | ENNReal.ofReal √p.2 * Ob σ (cD K ρ p.1) 1 ∉ Nm N} := by
    have h3 : Measurable fun p : CPath × ℝ => ENNReal.ofReal √p.2 * Ob σ (cD K ρ p.1) 1 :=
      (ENNReal.measurable_ofReal.comp (Real.continuous_sqrt.measurable.comp measurable_snd)).mul (hO.comp measurable_fst)
    exact h3 hE.compl
  have h4 := (Measure.ae_ae_comm (μ := ν) (ν := volume.restrict (Ioi (0 : ℝ))) (p := fun f v => ENNReal.ofReal √v * Ob σ (cD K ρ f) 1 ∉ Nm N) h2).1 h1
  filter_upwards [h4, ae_restrict_mem measurableSet_Ioi] with v h5 hv
  have hv' : 0 < v.toNNReal := Real.toNNReal_pos.2 hv
  have h6 : ∀ᵐ w ∂ν.map (cD K ρ), ENNReal.ofReal √v * Ob σ w 1 ∉ Nm N :=
    (ae_map_iff (measurable_cD hK hρ).aemeasurable (((measurable_Ob σ 1).const_mul _) hE.compl)).2 h5
  rw [← law_scale hK hρ hν hv'] at h6
  have h7 := ae_of_ae_map ((measurable_Sc _).comp (measurable_cD hK hρ)).aemeasurable h6
  filter_upwards [h7, ae_pth hK hρ hν] with f h8 h9
  rw [ob_scale h9.1 h9.2.1 hv', Real.coe_toNNReal _ (le_of_lt hv)]
  exact h8

/-- **A null set does not contain the last swallowed point.** -/
theorem tp_null (hK : 0 < K) (hρ : -2 < ρ) (ha : ρ < avoid K) (σ : ℝ) {N : Set ℝ} (hN : volume N = 0) :
    ∃ S : Set ℝ, S.Countable ∧ (∀ a b : ℝ, 0 ≤ a → a < b → ∃ v ∈ S, a < v ∧ v < b) ∧
      Pair K ρ fun w _ => ∀ v ∈ S, 0 < v → ∀ x, 0 < x → Tp (fun s => σ * w s.toNNReal) v x → x ∉ N := by
  obtain ⟨ν, hν, -⟩ := ExtMillerWu.exists_wiener hK hρ ha
  have h0 := ob_null (σ := σ) hK hρ (measurableSet_toMeasurable volume N) (by rw [measure_toMeasurable, hN]) hν
  have h1 : ∀ p : ℚ × ℚ, 0 ≤ p.1 → p.1 < p.2 → ∃ v : ℝ, (p.1 : ℝ) < v ∧ v < p.2 ∧ ∀ᵐ f ∂ν, Ob σ (cD K ρ f) v.toNNReal ∉ Nm (toMeasurable volume N) := fun p hp hpq => by
    have h2 : volume.restrict (Ioi (0 : ℝ)) (Ioo (p.1 : ℝ) p.2) ≠ 0 := by
      have hp' : (0 : ℝ) ≤ p.1 := by exact_mod_cast hp
      have hpq' : (p.1 : ℝ) < p.2 := by exact_mod_cast hpq
      rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.2 fun x hx => mem_Ioi.2 (hp'.trans_lt hx.1), Real.volume_Ioo]
      exact (ENNReal.ofReal_pos.2 (sub_pos.2 hpq')).ne'
    obtain ⟨v, hv, h3⟩ := (frequently_ae_mem_iff.2 h2 |>.and_eventually h0).exists
    exact ⟨v, hv.1, hv.2, h3⟩
  choose! s hs using h1
  refine ⟨s '' {p | 0 ≤ p.1 ∧ p.1 < p.2}, (to_countable _).image _, fun a b ha' hab => ?_, fun ν' hν' => ?_⟩
  · obtain ⟨p, h2, h3⟩ := exists_rat_btwn hab
    obtain ⟨q, h4, h5⟩ := exists_rat_btwn h3
    have h6 : 0 ≤ p := by exact_mod_cast ha'.trans h2.le
    have h7 : p < q := by exact_mod_cast h4
    obtain ⟨h8, h9, -⟩ := hs (p, q) h6 h7
    exact ⟨_, ⟨(p, q), ⟨h6, h7⟩, rfl⟩, h2.trans h8, h9.trans h5⟩
  · rw [wiener_unique hν' hν]
    have h2 : ∀ᵐ f ∂ν, ∀ p : ℚ × ℚ, 0 ≤ p.1 → p.1 < p.2 → Ob σ (cD K ρ f) (s p).toNNReal ∉ Nm (toMeasurable volume N) := by
      refine ae_all_iff.2 fun p => ?_
      by_cases hp : 0 ≤ p.1 ∧ p.1 < p.2
      · exact (hs p hp.1 hp.2).2.2.mono fun f h _ _ => h
      · exact ae_of_all _ fun f h3 h4 => absurd ⟨h3, h4⟩ hp
    filter_upwards [h2, ae_pth hK hρ hν] with f h3 h4
    rintro _ ⟨p, ⟨hp, hpq⟩, rfl⟩ hv x hx ht hxN
    refine h3 p hp hpq ?_
    rw [ob_eq h4.1 h4.2.1 hx (by rwa [Real.coe_toNNReal _ hv.le])]
    exact ⟨ENNReal.ofReal_ne_top, (ENNReal.ofReal_pos.2 hx).ne', by rw [ENNReal.toReal_ofReal hx.le]; exact subset_toMeasurable _ _ hxN⟩

end IGBlueprint.Lib.N72_3Fin.Roo

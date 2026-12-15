import IGBlueprint.Geometry
import Mathlib.Analysis.Complex.TaylorSeries

/-! Helpers for node 3.1: holomorphic self-maps of the disk as a measurable space.

`Self` is the same subtype as `IGBlueprint.DiscSelf` (defined in `S03`), restated here so that
`S03` may import this file. Contents:
* joint measurability of `(w, f) ↦ iteratedDeriv n f w` on `D × Self`;
* the Taylor coefficients `coeff n` are measurable and give `f` on `D`;
* the law of a random element of `Self` is determined by the law of its coefficient sequence;
* composition `comp` stays in `Self`, is measurable, and the composition law of `S03`
  determines the `Self`-valued composition law. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N3_1

abbrev SelfProp (f : ℂ → ℂ) : Prop := DifferentiableOn ℂ f D ∧ MapsTo f D D ∧
  f 0 = 0 ∧ ∃ a : ℝ, 0 < a ∧ deriv f 0 = (a : ℂ) ∧ ∀ z ∉ D, f z = 0

abbrev Self := {f : ℂ → ℂ // SelfProp f}

lemma isOpen_D : IsOpen D := Metric.isOpen_ball

lemma zero_mem_D : (0 : ℂ) ∈ D := Metric.mem_ball_self one_pos

lemma off_D (f : Self) {z : ℂ} (hz : z ∉ D) : f.val z = 0 := by
  obtain ⟨-, -, -, -, -, -, h⟩ := f.2
  exact h z hz

lemma map_zero (f : Self) : f.val 0 = 0 := f.2.2.2.1

lemma mapsTo (f : Self) : MapsTo f.val D D := f.2.2.1

lemma analyticOnNhd (f : Self) : AnalyticOnNhd ℂ f.val D :=
  f.2.1.analyticOnNhd isOpen_D

lemma differentiableOn_iteratedDeriv (f : Self) (n : ℕ) :
    DifferentiableOn ℂ (iteratedDeriv n f.val) D := by
  rw [iteratedDeriv_eq_iterate]
  exact ((analyticOnNhd f).iterated_deriv n).differentiableOn

lemma measurable_eval (z : ℂ) : Measurable fun f : Self => f.val z :=
  (measurable_pi_apply z).comp measurable_subtype_coe

/-- Joint measurability of the iterated derivatives on `D × Self`. -/
lemma measurable_iteratedDeriv (n : ℕ) :
    Measurable fun p : D × Self => iteratedDeriv n p.2.val p.1 := by
  induction n with
  | zero =>
    simp only [iteratedDeriv_zero]
    exact measurable_uncurry_of_continuous_of_measurable
      (u := fun (w : D) (f : Self) => f.val w)
      (fun f => continuousOn_iff_continuous_restrict.1 f.2.1.continuousOn)
      (fun w => measurable_eval w)
  | succ n ih =>
    refine measurable_uncurry_of_continuous_of_measurable
      (u := fun (w : D) (f : Self) => iteratedDeriv (n + 1) f.val w)
      (fun f => continuousOn_iff_continuous_restrict.1
        (differentiableOn_iteratedDeriv f (n + 1)).continuousOn) (fun w => ?_)
    obtain ⟨w, hw⟩ := w
    have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.1 hw
    set ε : ℝ := 1 - ‖w‖ with hε
    have hε0 : 0 < ε := by rw [hε]; linarith
    let s : ℕ → ℝ := fun k => ε / 2 * (1 / ((k : ℝ) + 1))
    have hs0 : ∀ k, 0 < s k := fun k => by positivity
    have hs1 : ∀ k, s k < ε := fun k => by
      have : 1 / ((k : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      calc s k ≤ ε / 2 * 1 := mul_le_mul_of_nonneg_left this (by positivity)
        _ < ε := by linarith
    let t : ℕ → ℂ := fun k => ((s k : ℝ) : ℂ)
    have hmem : ∀ k, w + t k ∈ D := fun k => by
      show w + t k ∈ Metric.ball (0 : ℂ) 1
      rw [mem_ball_zero_iff]
      calc ‖w + t k‖ ≤ ‖w‖ + ‖t k‖ := norm_add_le _ _
        _ = ‖w‖ + s k := by simp [t, Complex.norm_real, abs_of_pos (hs0 k)]
        _ < 1 := by rw [hε] at hs1; linarith [hs1 k]
    have ht : Tendsto t atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k => ?_⟩
      · have h1 : Tendsto s atTop (𝓝 0) := by
          have h2 := (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul (ε / 2)
          rw [mul_zero] at h2
          exact h2
        have h3 := (Complex.continuous_ofReal.tendsto 0).comp h1
        rw [Complex.ofReal_zero] at h3
        exact h3
      · simp only [mem_compl_iff, mem_singleton_iff, t, Complex.ofReal_eq_zero]
        exact (hs0 k).ne'
    have hmeas : ∀ k, Measurable fun f : Self =>
        (t k)⁻¹ • (iteratedDeriv n f.val (w + t k) - iteratedDeriv n f.val w) := by
      intro k
      have h1 : Measurable fun f : Self => iteratedDeriv n f.val (w + t k) :=
        ih.comp (f := fun f : Self => ((⟨w + t k, hmem k⟩ : D), f))
          (measurable_const.prodMk measurable_id)
      have h2 : Measurable fun f : Self => iteratedDeriv n f.val w :=
        ih.comp (f := fun f : Self => ((⟨w, hw⟩ : D), f))
          (measurable_const.prodMk measurable_id)
      simp only [smul_eq_mul]
      exact (h1.sub h2).const_mul _
    refine measurable_of_tendsto_metrizable hmeas (tendsto_pi_nhds.2 fun f => ?_)
    have hd : HasDerivAt (iteratedDeriv n f.val) (iteratedDeriv (n + 1) f.val w) w := by
      rw [iteratedDeriv_succ]
      exact ((differentiableOn_iteratedDeriv f n).differentiableAt
        (isOpen_D.mem_nhds hw)).hasDerivAt
    exact (hasDerivAt_iff_tendsto_slope_zero.1 hd).comp ht

/-- The `n`-th Taylor coefficient at `0`. -/
def coeff (n : ℕ) (f : Self) : ℂ := (n.factorial : ℂ)⁻¹ * iteratedDeriv n f.val 0

lemma measurable_coeff (n : ℕ) : Measurable (coeff n) :=
  ((measurable_iteratedDeriv n).comp (f := fun f : Self => ((⟨0, zero_mem_D⟩ : D), f))
    (measurable_const.prodMk measurable_id)).const_mul _

lemma hasSum_coeff (f : Self) {z : ℂ} (hz : z ∈ D) :
    HasSum (fun n => coeff n f * z ^ n) (f.val z) := by
  have hf : DifferentiableOn ℂ f.val (Metric.ball (0 : ℂ) 1) := f.2.1
  have hz' : z ∈ Metric.ball (0 : ℂ) 1 := hz
  have H := Complex.hasSum_taylorSeries_on_ball hf hz'
  have e : ∀ n : ℕ, ((n.factorial : ℂ)⁻¹ • (z - 0) ^ n • iteratedDeriv n f.val 0) =
      coeff n f * z ^ n := fun n => by
    simp only [coeff, sub_zero, smul_eq_mul]
    ring
  simp only [e] at H
  exact H

/-- The coefficient sequence. -/
def coeffs (f : Self) : ℕ → ℂ := fun n => coeff n f

lemma measurable_coeffs : Measurable coeffs := Measurable.of_eval measurable_coeff

lemma measurable_val_comap_coeffs :
    Measurable[MeasurableSpace.comap coeffs inferInstance] (Subtype.val : Self → ℂ → ℂ) := by
  letI m : MeasurableSpace Self := MeasurableSpace.comap coeffs inferInstance
  have hc : ∀ n, Measurable (coeff n) := fun n =>
    (measurable_pi_apply n).comp (comap_measurable coeffs)
  refine Measurable.of_eval fun z => ?_
  by_cases hz : z ∈ D
  · refine measurable_of_tendsto_metrizable
      (f := fun (N : ℕ) (f : Self) => ∑ n ∈ Finset.range N, coeff n f * z ^ n) (fun N => ?_)
      (tendsto_pi_nhds.2 fun f => (hasSum_coeff f hz).tendsto_sum_nat)
    exact Finset.measurable_sum _ fun n _ => (hc n).mul_const _
  · have h0 : (fun f : Self => f.val z) = fun _ => 0 := funext fun f => off_D f hz
    rw [h0]
    exact measurable_const

/-- The law of a random element of `Self` is determined by the law of its coefficients. -/
lemma eq_of_map_coeffs {μ ν : Measure Self} (h : μ.map coeffs = ν.map coeffs) : μ = ν := by
  ext s hs
  obtain ⟨t, ht, rfl⟩ := hs
  obtain ⟨u, hu, hut⟩ := measurable_val_comap_coeffs ht
  rw [← hut, ← Measure.map_apply measurable_coeffs hu, ← Measure.map_apply measurable_coeffs hu, h]

lemma selfProp_comp (f g : Self) : SelfProp (f.val ∘ g.val) := by
  obtain ⟨hfd, hfm, hf0, a, ha, hfa, -⟩ := f.2
  obtain ⟨hgd, hgm, hg0, b, hb, hgb, hgz⟩ := g.2
  refine ⟨hfd.comp hgd hgm, hfm.comp hgm, by simp [hg0, hf0], a * b, mul_pos ha hb, ?_, ?_⟩
  · have hf' : DifferentiableAt ℂ f.val (g.val 0) := by
      rw [hg0]; exact hfd.differentiableAt (isOpen_D.mem_nhds zero_mem_D)
    have hg' : DifferentiableAt ℂ g.val 0 := hgd.differentiableAt (isOpen_D.mem_nhds zero_mem_D)
    rw [deriv_comp 0 hf' hg', hg0, hfa, hgb]
    push_cast
    ring
  · intro z hz
    simp [hgz z hz, hf0]

/-- Composition, outer map first. -/
def comp (f g : Self) : Self := ⟨f.val ∘ g.val, selfProp_comp f g⟩

lemma measurable_comp : Measurable fun p : Self × Self => comp p.1 p.2 := by
  show Measurable fun p : Self × Self => (⟨p.1.val ∘ p.2.val, selfProp_comp p.1 p.2⟩ : Self)
  refine Measurable.subtype_mk (Measurable.of_eval fun z => ?_)
  by_cases hz : z ∈ D
  · have h1 : Measurable fun p : Self × Self => (⟨p.2.val z, mapsTo p.2 hz⟩ : D) :=
      Measurable.subtype_mk ((measurable_eval z).comp measurable_snd)
    exact (measurable_iteratedDeriv 0).comp (h1.prodMk measurable_fst)
  · have h0 : (fun p : Self × Self => (p.1.val ∘ p.2.val) z) = fun _ => 0 := by
      funext p
      simp [Function.comp, off_D p.2 hz, map_zero p.1]
    rw [h0]
    exact measurable_const

/-- `Measure.map Subtype.val` is injective on measures on a subtype. -/
lemma map_val_injective {α : Type*} [MeasurableSpace α] {P : α → Prop}
    {μ ν : Measure {x // P x}} (h : μ.map Subtype.val = ν.map Subtype.val) : μ = ν := by
  ext s hs
  obtain ⟨t, ht, rfl⟩ := hs
  have := congrArg (fun m : Measure α => m t) h
  simpa [Measure.map_apply measurable_subtype_coe ht] using this

lemma map_comp_eq (μ ν : Measure Self) :
    (μ.prod ν).map (fun fg : Self × Self => fg.1.val ∘ fg.2.val) =
      ((μ.prod ν).map fun fg : Self × Self => comp fg.1 fg.2).map Subtype.val := by
  rw [Measure.map_map measurable_subtype_coe measurable_comp]
  rfl

/-- Equal composition laws (as in `S03`) give equal `Self`-valued composition laws. -/
lemma comp_law_eq {μ ν μ' ν' : Measure Self}
    (h : (μ.prod ν).map (fun fg : Self × Self => fg.1.val ∘ fg.2.val) =
      (μ'.prod ν').map (fun fg : Self × Self => fg.1.val ∘ fg.2.val)) :
    (μ.prod ν).map (fun fg : Self × Self => comp fg.1 fg.2) =
      (μ'.prod ν').map (fun fg : Self × Self => comp fg.1 fg.2) := by
  rw [map_comp_eq, map_comp_eq] at h
  exact map_val_injective h

end IGBlueprint.Lib.N3_1

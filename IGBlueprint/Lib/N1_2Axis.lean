import IGBlueprint.Lib.N1_2
import IGBlueprint.Lib.N1_2Hull

/-!
# Clause 4 of node 1.2

A stage law whose path is a.s. the vertical axis has a driver vanishing a.s., so it cannot have
strictly positive quadratic variation. `axisCurve` restates `S01.axis` with the identical body,
and `QVBody` restates the body of `S01.QuadraticVariation`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N1_2

open IGBlueprint

/-- `S01.axis`, restated with the identical body. -/
def axisCurve : Curve :=
  Curve.ofFun fun t => if t < 1 then north (t/(1-t)) else pole

/-- The body of `S01.QuadraticVariation`. -/
def QVBody (ν : Measure Stage) (q : ℝ) : Prop :=
  ∀ (T : ℝ≥0) (m : ℕ → ℕ) (u : ℕ → ℕ → ℝ≥0),
    (∀ n, Monotone (u n) ∧ u n 0 = 0 ∧ u n (m n) = T) →
    (∀ ε : ℝ≥0, 0 < ε → ∀ᶠ n in atTop, ∀ i < m n, u n (i+1) - u n i ≤ ε) →
    TendstoInMeasure ν (fun n a => ∑ i ∈ Finset.range (m n), (a.W (u n (i+1)) - a.W (u n i))^2)
      atTop (fun _ => q * T)

/-! ### The spherical distance -/

/-- The stereographic factor in `sdist`. -/
def gf (v : ℂ) : ℝ := Real.sqrt (1 + ‖v‖ ^ 2)

theorem gf_pos (v : ℂ) : 0 < gf v := Real.sqrt_pos.2 (by positivity)

theorem gf_le (v : ℂ) : gf v ≤ 1 + ‖v‖ := by
  unfold gf
  calc Real.sqrt (1 + ‖v‖ ^ 2) ≤ Real.sqrt ((1 + ‖v‖) ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [norm_nonneg v])
    _ = 1 + ‖v‖ := Real.sqrt_sq (by positivity)

theorem sph_cases (x : Sph) : x = pole ∨ ∃ z, x = pt z := by
  rcases x with _ | z
  · exact Or.inl rfl
  · exact Or.inr ⟨z, rfl⟩

theorem sdist_pole_pole : sdist pole pole = 2 * Real.arcsin 0 := rfl

theorem sdist_pole_pt (z : ℂ) : sdist pole (pt z) = 2 * Real.arcsin (1 / gf z) := rfl

theorem sdist_pt_pole (z : ℂ) : sdist (pt z) pole = 2 * Real.arcsin (1 / gf z) := rfl

theorem sdist_pt_pt (z w : ℂ) :
    sdist (pt z) (pt w) = 2 * Real.arcsin (‖z - w‖ / (gf z * gf w)) := rfl

theorem sdist_comm (x y : Sph) : sdist x y = sdist y x := by
  rcases sph_cases x with rfl | ⟨z, rfl⟩ <;> rcases sph_cases y with rfl | ⟨w, rfl⟩
  · rfl
  · rw [sdist_pole_pt, sdist_pt_pole]
  · rw [sdist_pole_pt, sdist_pt_pole]
  · rw [sdist_pt_pt, sdist_pt_pt, norm_sub_rev, mul_comm (gf z)]

theorem sdist_le_pi (x y : Sph) : sdist x y ≤ Real.pi := by
  obtain ⟨a, ha⟩ : ∃ a, sdist x y = 2 * Real.arcsin a := ⟨_, rfl⟩
  rw [ha]
  linarith [Real.arcsin_le_pi_div_two a]

theorem sdist_nonneg (x y : Sph) : 0 ≤ sdist x y := by
  rcases sph_cases x with rfl | ⟨z, rfl⟩ <;> rcases sph_cases y with rfl | ⟨w, rfl⟩
  · rw [sdist_pole_pole, Real.arcsin_zero, mul_zero]
  · rw [sdist_pole_pt]
    have := Real.arcsin_nonneg.2 (one_div_pos.2 (gf_pos w)).le
    linarith
  · rw [sdist_pt_pole]
    have := Real.arcsin_nonneg.2 (one_div_pos.2 (gf_pos z)).le
    linarith
  · rw [sdist_pt_pt]
    have := Real.arcsin_nonneg.2
      (div_nonneg (norm_nonneg (z - w)) (mul_pos (gf_pos z) (gf_pos w)).le)
    linarith

theorem sdist_self (x : Sph) : sdist x x = 0 := by
  rcases sph_cases x with rfl | ⟨z, rfl⟩
  · rw [sdist_pole_pole, Real.arcsin_zero, mul_zero]
  · rw [sdist_pt_pt, sub_self, norm_zero, zero_div, Real.arcsin_zero, mul_zero]

/-! ### The closed upper imaginary axis and the pole -/

/-- `x` is the pole or a point `iy` with `y ≥ 0`. -/
def OnAxis (x : Sph) : Prop := ∀ z : ℂ, x = pt z → z.re = 0 ∧ 0 ≤ z.im

theorem onAxis_pole : OnAxis pole := fun z h => absurd h.symm (OnePoint.coe_ne_infty z)

theorem onAxis_pt {z : ℂ} : OnAxis (pt z) ↔ z.re = 0 ∧ 0 ≤ z.im := by
  refine ⟨fun h => h z rfl, fun h w hw => ?_⟩
  obtain rfl : z = w := OnePoint.coe_injective hw
  exact h

/-- Points off the axis are at positive spherical distance from it. -/
theorem sep {x : Sph} (hx : ¬ OnAxis x) : ∃ δ > 0, ∀ c, OnAxis c → δ ≤ sdist x c := by
  rcases sph_cases x with rfl | ⟨z, rfl⟩
  · exact absurd onAxis_pole hx
  rw [onAxis_pt] at hx
  obtain ⟨m, hm, hmz⟩ : ∃ m > 0, ∀ w : ℂ, w.re = 0 → 0 ≤ w.im → m ≤ ‖z - w‖ := by
    by_cases hre : z.re = 0
    · have him : z.im < 0 := by
        by_contra h
        exact hx ⟨hre, not_lt.1 h⟩
      refine ⟨-z.im, by linarith, fun w _ hw => ?_⟩
      have h1 := Complex.abs_im_le_norm (z - w)
      rw [Complex.sub_im] at h1
      have h3 := neg_le_abs (z.im - w.im)
      linarith
    · refine ⟨|z.re|, abs_pos.2 hre, fun w hw _ => ?_⟩
      have h1 := Complex.abs_re_le_norm (z - w)
      rwa [Complex.sub_re, hw, sub_zero] at h1
  have hz := gf_pos z
  obtain ⟨κ, hκ, hκ1, hκ2⟩ : ∃ κ : ℝ, 0 < κ ∧ κ ≤ m / (gf z * (1 + ‖z‖ + m)) ∧ κ ≤ 1 / gf z :=
    ⟨min _ _, lt_min (div_pos hm (mul_pos hz (by positivity))) (one_div_pos.2 hz),
      min_le_left _ _, min_le_right _ _⟩
  refine ⟨2 * Real.arcsin κ, by have := Real.arcsin_pos.2 hκ; linarith, fun c hc => ?_⟩
  rcases sph_cases c with rfl | ⟨w, rfl⟩
  · rw [sdist_pt_pole]
    have := Real.monotone_arcsin hκ2
    linarith
  · rw [onAxis_pt] at hc
    rw [sdist_pt_pt]
    have hd := hmz w hc.1 hc.2
    have hw1 : ‖w‖ ≤ ‖z‖ + ‖z - w‖ := by
      have := norm_sub_le z (z - w)
      rwa [sub_sub_cancel] at this
    have hGw : gf w ≤ 1 + ‖z‖ + ‖z - w‖ := by linarith [gf_le w]
    have hw := gf_pos w
    have key : m / (gf z * (1 + ‖z‖ + m)) ≤ ‖z - w‖ / (gf z * gf w) := by
      rw [div_le_div_iff₀ (mul_pos hz (by positivity)) (mul_pos hz hw)]
      have h1 : m * gf w ≤ m * (1 + ‖z‖ + ‖z - w‖) := mul_le_mul_of_nonneg_left hGw hm.le
      have h2 : m * (1 + ‖z‖ + ‖z - w‖) ≤ ‖z - w‖ * (1 + ‖z‖ + m) := by
        nlinarith [norm_nonneg z]
      nlinarith [mul_le_mul_of_nonneg_left (h1.trans h2) hz.le]
    have := Real.monotone_arcsin (hκ1.trans key)
    linarith

/-! ### Matching cost zero preserves the axis -/

theorem exists_match {p q : RawCurve} (h : matchCost p q = 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ e : unitInterval ≃o unitInterval, ∀ u, sdist (p u) (q (e u)) < δ := by
  unfold matchCost at h
  have hne : ({r | ∃ e : unitInterval ≃o unitInterval,
      r = sSup (range fun u => sdist (p u) (q (e u)))} : Set ℝ).Nonempty :=
    ⟨_, OrderIso.refl _, rfl⟩
  have hlt : sInf {r | ∃ e : unitInterval ≃o unitInterval,
      r = sSup (range fun u => sdist (p u) (q (e u)))} < δ := by
    rw [h]
    exact hδ
  obtain ⟨r, ⟨e, rfl⟩, hr⟩ := exists_lt_of_csInf_lt hne hlt
  refine ⟨e, fun u => lt_of_le_of_lt ?_ hr⟩
  exact le_csSup ⟨Real.pi, by rintro _ ⟨v, rfl⟩; exact sdist_le_pi _ _⟩ ⟨u, rfl⟩

theorem onAxis_of_match {p q : RawCurve} (h : matchCost p q = 0) :
    ((∀ u, OnAxis (q u)) → ∀ u, OnAxis (p u)) ∧ ((∀ u, OnAxis (p u)) → ∀ u, OnAxis (q u)) := by
  refine ⟨fun hq u => ?_, fun hp v => ?_⟩
  · by_contra hx
    obtain ⟨δ, hδ, hsep⟩ := sep hx
    obtain ⟨e, he⟩ := exists_match h hδ
    exact absurd (hsep _ (hq (e u))) (not_le.2 (he u))
  · by_contra hx
    obtain ⟨δ, hδ, hsep⟩ := sep hx
    obtain ⟨e, he⟩ := exists_match h hδ
    have h1 := he (e.symm v)
    rw [OrderIso.apply_symm_apply, sdist_comm] at h1
    exact absurd (hsep _ (hp (e.symm v))) (not_le.2 h1)

theorem onAxis_of_quot {p q : RawCurve}
    (h : Quot.mk (fun f g : RawCurve => matchCost f g = 0) p = Quot.mk _ q) :
    (∀ u, OnAxis (p u)) ↔ ∀ u, OnAxis (q u) := by
  have hE := Quot.eqvGen_exact h
  clear h
  induction hE with
  | rel a b hab => exact ⟨(onAxis_of_match hab).2, (onAxis_of_match hab).1⟩
  | refl => exact Iff.rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ hab hbc => exact hab.trans hbc

theorem ofFun_spec {f : ℝ → Sph} (hf : ContinuousOn f unitInterval) (u : unitInterval) :
    (Classical.epsilon fun p : RawCurve => ∀ u, p u = f u) u = f u :=
  Classical.epsilon_spec (p := fun p : RawCurve => ∀ u, p u = f u)
    ⟨⟨fun u => f u, hf.comp_continuous continuous_subtype_val Subtype.prop⟩, fun _ => rfl⟩ u

theorem onAxis_of_ofFun_eq {f g : ℝ → Sph} (hf : ContinuousOn f unitInterval)
    (hg : ContinuousOn g unitInterval) (h : Curve.ofFun f = Curve.ofFun g)
    (hgA : ∀ u ∈ unitInterval, OnAxis (g u)) : ∀ u ∈ unitInterval, OnAxis (f u) := by
  have h' : Quot.mk (fun f g : RawCurve => matchCost f g = 0)
      (Classical.epsilon fun p : RawCurve => ∀ u, p u = f u) =
      Quot.mk _ (Classical.epsilon fun p : RawCurve => ∀ u, p u = g u) := h
  have hiff := onAxis_of_quot h'
  intro u hu
  have := hiff.2 (fun v => by rw [ofFun_spec hg v]; exact hgA v v.2) ⟨u, hu⟩
  rwa [ofFun_spec hf] at this

/-! ### Continuity of the compactified clock -/

theorem tendsto_clock : Tendsto (fun u : ℝ => (u / (1 - u)).toNNReal) (𝓝[<] 1) atTop := by
  have h1 : Tendsto (fun u : ℝ => 1 - u) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun u hu =>
      Set.mem_Ioi.2 (sub_pos.2 hu)⟩
    have : Tendsto (fun u : ℝ => 1 - u) (𝓝 1) (𝓝 (1 - 1)) :=
      (continuous_const.sub continuous_id).tendsto 1
    rw [sub_self] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun u : ℝ => u * (1 - u)⁻¹) (𝓝[<] 1) atTop :=
    Filter.Tendsto.pos_mul_atTop one_pos (tendsto_id.mono_left nhdsWithin_le_nhds)
      (tendsto_inv_nhdsGT_zero.comp h1)
  have h3 : Tendsto (fun u : ℝ => u / (1 - u)) (𝓝[<] 1) atTop := by
    simpa only [div_eq_mul_inv] using h2
  exact tendsto_real_toNNReal_atTop.comp h3

theorem continuousOn_clock {f : ℝ → Sph} {g : ℝ≥0 → Sph} (hg : Continuous g)
    (hlim : Tendsto g atTop (𝓝 pole))
    (h1 : ∀ u : ℝ, 0 ≤ u → u < 1 → f u = g (u / (1 - u)).toNNReal) (h2 : f 1 = pole) :
    ContinuousOn f unitInterval := by
  have hφ : ∀ u : ℝ, u < 1 → ContinuousAt (fun v : ℝ => g (v / (1 - v)).toNNReal) u := by
    intro u hu
    exact hg.continuousAt.comp (continuous_real_toNNReal.continuousAt.comp
      (continuousAt_id.div (continuousAt_const.sub continuousAt_id) (sub_ne_zero.2 hu.ne')))
  intro u hu
  rcases hu.2.lt_or_eq with hlt | rfl
  · refine ((hφ u hlt).continuousWithinAt).congr_of_eventuallyEq ?_ (h1 u hu.1 hlt)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hlt)] with v hv hv'
    exact h1 v hv.1 hv'
  · have hsub : unitInterval ⊆ (unitInterval ∩ Iio 1) ∪ {1} := by
      intro v hv
      rcases hv.2.lt_or_eq with h | h
      · exact Or.inl ⟨hv, h⟩
      · exact Or.inr h
    refine ContinuousWithinAt.mono ?_ hsub
    refine continuousWithinAt_union.2 ⟨?_, continuousWithinAt_singleton⟩
    rw [ContinuousWithinAt, h2]
    have hT : Tendsto (fun v : ℝ => g (v / (1 - v)).toNNReal) (𝓝[unitInterval ∩ Iio 1] 1)
        (𝓝 pole) :=
      (hlim.comp tendsto_clock).mono_left (nhdsWithin_mono _ inter_subset_right)
    refine hT.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with v hv
    exact (h1 v hv.1.1 hv.2).symm

theorem continuousOn_fromTime {a : Stage} (hlife : a.life = ⊤) (hc : Continuous a.η)
    (hlim : Tendsto (pt ∘ a.η) atTop (𝓝 pole)) : ContinuousOn a.fromTime unitInterval :=
  continuousOn_clock (g := pt ∘ a.η) (OnePoint.continuous_coe.comp hc) hlim
    (fun u _ hu => by simp [Stage.fromTime, hu])
    (by simp [Stage.fromTime, Stage.endPoint, hlife])

theorem continuousOn_axisFun :
    ContinuousOn (fun t : ℝ => if t < 1 then north (t/(1-t)) else pole) unitInterval := by
  refine continuousOn_clock (g := fun y : ℝ≥0 => pt (((y : ℝ) : ℂ) * Complex.I)) ?_ ?_ ?_ ?_
  · exact OnePoint.continuous_coe.comp (by fun_prop)
  · have h : Tendsto (fun y : ℝ≥0 => ((y : ℝ) : ℂ) * Complex.I) atTop (cocompact ℂ) := by
      refine tendsto_cocompact_of_tendsto_dist_comp_atTop 0 ?_
      have : (fun y : ℝ≥0 => dist (((y : ℝ) : ℂ) * Complex.I) 0) = fun y : ℝ≥0 => (y : ℝ) := by
        funext y
        simp
      rw [this]
      exact tendsto_atTop_atTop.2 fun b =>
        ⟨b.toNNReal, fun y hy => (Real.le_coe_toNNReal b).trans (NNReal.coe_le_coe.2 hy)⟩
    have h' : Tendsto (fun y : ℝ≥0 => ((y : ℝ) : ℂ) * Complex.I) atTop (coclosedCompact ℂ) := by
      rw [Filter.coclosedCompact_eq_cocompact]
      exact h
    exact OnePoint.tendsto_coe_infty.comp h'
  · intro u hu0 hu
    simp only [if_pos hu, north]
    rw [Real.coe_toNNReal _ (div_nonneg hu0 (sub_nonneg.2 hu.le))]
  · simp

theorem axis_re (y : ℝ) : ((y : ℂ) * Complex.I).re = 0 := by
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, zero_mul, sub_zero]

theorem axis_im (y : ℝ) : ((y : ℂ) * Complex.I).im = y := by
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_one, zero_mul, add_zero]

/-- **Axis values.** A generated stage with infinite lifetime whose path is the axis stays on
the closed upper imaginary axis. -/
theorem axis_values {a : Stage} (hlife : a.life = ⊤) (hg : a.generated)
    (hpath : a.path = axisCurve) : ∀ s, (a.η s).re = 0 ∧ 0 ≤ (a.η s).im := by
  obtain ⟨hgt, -, -, hlim⟩ := hg
  have hc : Continuous a.η := by
    rw [hlife] at hgt
    obtain ⟨-, hηc, -⟩ := hgt
    exact continuousOn_univ.1 (hηc.mono fun t _ => show (t : ℝ≥0∞) ≤ ⊤ from le_top)
  have hf := continuousOn_fromTime hlife hc (hlim hlife)
  have hA := onAxis_of_ofFun_eq hf continuousOn_axisFun hpath ?_
  · intro s
    obtain ⟨u, hu⟩ : ∃ u : ℝ, u = (s : ℝ) / (1 + s) := ⟨_, rfl⟩
    have h1s : (0 : ℝ) < 1 + s := by positivity
    have hu0 : 0 ≤ u := by rw [hu]; positivity
    have hu1 : u < 1 := by
      rw [hu, div_lt_one h1s]
      linarith
    have e : u * (1 + s) = s := by
      rw [hu]
      exact div_mul_cancel₀ _ h1s.ne'
    have hdiv : u / (1 - u) = s := by
      rw [div_eq_iff (sub_ne_zero.2 hu1.ne')]
      linear_combination e
    have hs : (u / (1 - u)).toNNReal = s := by
      rw [hdiv]
      exact NNReal.eq (Real.coe_toNNReal _ s.2)
    have := hA u ⟨hu0, hu1.le⟩
    simp only [Stage.fromTime, if_pos hu1, hs] at this
    exact onAxis_pt.1 this
  · intro u hu
    by_cases h1 : u < 1
    · simp only [if_pos h1, north]
      refine onAxis_pt.2 ⟨axis_re _, ?_⟩
      rw [axis_im]
      exact div_nonneg hu.1 (sub_nonneg.2 h1.le)
    · simp only [if_neg h1]
      exact onAxis_pole

/-! ### Measurability of a single curve -/

theorem matchCost_nonneg (p q : RawCurve) : 0 ≤ matchCost p q := by
  unfold matchCost
  refine Real.sInf_nonneg ?_
  rintro r ⟨e, rfl⟩
  exact Real.sSup_nonneg (by rintro _ ⟨u, rfl⟩; exact sdist_nonneg _ _)

theorem matchCost_self (p : RawCurve) : matchCost p p = 0 := by
  refine le_antisymm ?_ (matchCost_nonneg p p)
  unfold matchCost
  have hnn : ∀ r ∈ {r | ∃ e : unitInterval ≃o unitInterval,
      r = sSup (range fun u => sdist (p u) (p (e u)))}, 0 ≤ r := by
    rintro r ⟨e, rfl⟩
    exact Real.sSup_nonneg (by rintro _ ⟨u, rfl⟩; exact sdist_nonneg _ _)
  refine (csInf_le ⟨0, hnn⟩ ⟨OrderIso.refl _, rfl⟩).trans (le_of_eq ?_)
  simp [sdist_self]

theorem eq_of_fd_eq_zero {a b : Curve} (h : a.fd b = 0) : a = b := by
  have : Quot.mk (fun f g : RawCurve => matchCost f g = 0) (Quot.out a) =
      Quot.mk _ (Quot.out b) := Quot.sound h
  exact (Quot.out_eq a).symm.trans (this.trans (Quot.out_eq b))

theorem measurableSet_singleton_curve (c : Curve) : MeasurableSet ({c} : Set Curve) := by
  have h : ({c} : Set Curve) = ⋂ n : ℕ, {b | c.fd b < 1 / ((n : ℝ) + 1)} := by
    ext b
    simp only [mem_singleton_iff, mem_iInter]
    constructor
    · rintro rfl n
      show matchCost _ _ < _
      rw [matchCost_self]
      positivity
    · intro hb
      refine (eq_of_fd_eq_zero (le_antisymm ?_ (matchCost_nonneg _ _))).symm
      by_contra hpos
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (not_le.1 hpos)
      exact absurd (hb n) (not_lt.2 hn.le)
  rw [h]
  exact MeasurableSet.iInter fun n => MeasurableSpace.measurableSet_generateFrom ⟨c, _, rfl⟩

/-! ### Clause 4 -/

/-- `not_qv_pos_of_W_zero`, read through an observation `X` with `P.map X = ν`. -/
theorem not_qv_pos_map {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Stage} (hX : AEMeasurable X P) (h : ∀ᵐ ω ∂P, ∀ t, (X ω).W t = 0) {q : ℝ}
    (hq : 0 < q) (hQ : QVBody (P.map X) q) : False := by
  obtain ⟨u, hu1, hu2⟩ := exists_partition
  have hT := hQ 1 (fun n => n + 1) u hu1 hu2 (ENNReal.ofReal (q / 2))
    (ENNReal.ofReal_pos.2 (by positivity))
  have h1 : ∀ n : ℕ, (1 : ℝ≥0∞) ≤ P.map X {a | ENNReal.ofReal (q / 2) ≤ edist
      (∑ i ∈ Finset.range (n+1), (a.W (u n (i+1)) - a.W (u n i))^2) (q * ((1 : ℝ≥0) : ℝ))} := by
    intro n
    refine le_trans ?_ (Measure.le_map_apply hX _)
    set S := X ⁻¹' {a : Stage | ENNReal.ofReal (q / 2) ≤ edist
      (∑ i ∈ Finset.range (n+1), (a.W (u n (i+1)) - a.W (u n i))^2) (q * ((1 : ℝ≥0) : ℝ))}
    have hc : P Sᶜ = 0 := by
      refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 h)
      simp only [S, Set.mem_compl_iff, Set.mem_preimage, Set.mem_ofPred_eq] at hω ⊢
      intro hW
      apply hω
      have hs : (∑ i ∈ Finset.range (n+1), ((X ω).W (u n (i+1)) - (X ω).W (u n i))^2) = 0 := by
        simp [hW]
      rw [hs, NNReal.coe_one, mul_one, edist_dist, dist_comm, Real.dist_eq, sub_zero,
        abs_of_pos hq]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    calc (1 : ℝ≥0∞) = P univ := measure_univ.symm
      _ = P (S ∪ Sᶜ) := by rw [union_compl_self]
      _ ≤ P S + P Sᶜ := measure_union_le _ _
      _ = P S := by rw [hc, add_zero]
  have := ge_of_tendsto' hT h1
  exact absurd this (by simp)

/-- **Core of clause 4.** A stage law of positive variance whose path law is the point mass at
the axis, with infinite lifetime a.s., cannot have quadratic variation `q > 0`. -/
theorem not_qv_pos_axis {q : ℝ} (hq : 0 < q) {w : Word} {ν : Measure Stage}
    (hS : IsStageLaw q w ν) (hP : HasLawOn ν Stage.path (Measure.dirac axisCurve))
    (hQ : QVBody ν q) (hl : ∀ᵐ a ∂ν, a.life = ⊤) : False := by
  obtain ⟨e, X, ⟨hXm, ⟨F, B, hEv⟩, hfg⟩, ⟨-, rfl⟩⟩ := hS
  obtain ⟨hprob, hevo⟩ := hEv
  haveI := hprob
  have hXae : AEMeasurable X e.law := hXm.aemeasurable
  have hpath : ∀ᵐ a ∂(e.law.map X), a.path = axisCurve := by
    have hm : MeasurableSet ({axisCurve}ᶜ : Set Curve) :=
      (measurableSet_singleton_curve _).compl
    have h0 : (e.law.map X) (Stage.path ⁻¹' {axisCurve}ᶜ) = 0 := by
      rw [← Measure.map_apply_of_aemeasurable hP.1 hm, hP.2, Measure.dirac_apply' _ hm]
      simp
    exact ae_iff.2 (measure_mono_null (fun a ha => ha) h0)
  have hgood := (ae_of_ae_map hXae hpath).and (ae_of_ae_map hXae hl)
  have hW : ∀ᵐ ω ∂e.law, ∀ t, (X ω).W t = 0 := by
    filter_upwards [hgood, hfg, hevo.2.2.2.2] with ω hω hfg' hpath'
    obtain ⟨hpa, hlife⟩ := hω
    obtain ⟨hfroz, hgen⟩ := hfg'
    have hW0 : (X ω).W 0 = 0 := hpath'.1
    have hax := axis_values hlife hgen hpa
    have hWc : Continuous (fun s : ℝ => (X ω).W s.toNNReal) :=
      hfroz.1.comp continuous_real_toNNReal
    have hgt : InteractingSLE.IsGeneratingTrace (X ω).W ⊤ (X ω).η := by
      rw [← hlife]
      exact hgen.1
    intro t
    have := eq_zero_of_fwdHull_seg hWc (by simp [hW0])
      (fun t ht => fwdHull_eq_seg_of_trace hgt hax hWc hW0 ht) t (NNReal.coe_nonneg t)
    have ht : (t : ℝ).toNNReal = t := NNReal.eq (Real.coe_toNNReal _ t.2)
    simp only [ht] at this
    exact this
  exact not_qv_pos_map hXae hW hq hQ

/-- **Clause 4 of node 1.2**, with `OneForceConclusion s (fun _ => geodesic) q ρ` unfolded
(`geodesic = Measure.dirac axis`). -/
theorem clause4 (s : Side) :
    ¬ ∃ q ρ : ℝ, 0 < q ∧ (0 ≤ q ∧ -2 < ρ ∧ ∀ x : ℝ, 0 ≤ x →
      ∃ ν, IsStageLaw q (.one s (s.sign*x) ρ) ν ∧
        HasLawOn ν Stage.path (Measure.dirac axisCurve) ∧ QVBody ν q ∧
        (∀ᵐ a ∂ν, a.life = ⊤ ∧ a.toDrive.transports (.one s (s.sign*x) ρ)) ∧
        (q = 0 → Deterministic (Measure.dirac axisCurve) ∧
          ∀ᵐ a ∂ν, ∀ t : ℝ≥0, (a.V s 0 t - a.W t)^2 = x^2 + 2*(ρ+2)*(t : ℝ))) := by
  rintro ⟨q, ρ, hq, -, -, hx⟩
  obtain ⟨ν, hS, hP, hQ, hl, -⟩ := hx 0 le_rfl
  exact not_qv_pos_axis hq hS hP hQ (hl.mono fun a h => h.1)

end IGBlueprint.Lib.N1_2

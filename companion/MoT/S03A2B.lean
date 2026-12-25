import MoT.S03A2A
import MoT.S03A1AF
import MoT.S03F1D

/-!
# A2, part B: the densities of area and length, in one scheme

`Sch T`: a smooth average `φ` at the scale `e^{-(s+a)}` around the point `y s t`, which is near `e t`, `t ∈ T`. The area is the
scheme on `T = ℂ` with `y s z = z`, the length the scheme on `T = ℝ` with `y s x = x + i e^{-s}/2` (`S03A2C`).
`dens_add`: adding a continuous `u` multiplies the density by `e^{λ u(e t)}`, up to a factor `1 + o(1)`, locally uniformly.
`dens_window`: the density is local.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real

namespace MoT.S03A2

open MoT.S03A1A

variable {T : Type} [MetricSpace T] [ProperSpace T] [MeasurableSpace T] [BorelSpace T] [SecondCountableTopology T]

structure Sch (T : Type) [MetricSpace T] where
  φ : ℂ → ℝ
  moll : IsMoll φ
  a : ℝ
  e : T → ℂ
  y : ℝ → T → ℂ
  cont_e : Continuous e
  cont_y : Continuous fun p : ℝ × T => y p.1 p.2
  near : ∀ s t, ‖y s t - e t‖ + Real.exp (-(s + a)) ≤ 2 * Real.exp (-s)
  c : ℝ → ℝ
  cont_c : Continuous c
  c_pos : ∀ s, 0 < c s
  lam : ℝ

variable (S : Sch T) {U V : Window}

/-- The point `(s, t)` is good: the test at `t` of scale `s` stays in `U`. -/
def Sch.ok (U : Window) : Set (ℝ × T) := {p | (p.1 + S.a, S.y p.1 p.2) ∈ good U}

/-- The test. -/
def Sch.test (U : Window) (s : ℝ) (t : T) : Test U := mt U S.φ (s + S.a) (S.y s t)

open Classical in
/-- The density at the scale `e^{-s}`. -/
def Sch.D (h : Fld U) (s : ℝ) (t : T) : ℝ := if (s, t) ∈ S.ok U then S.c s * Real.exp (S.lam * h (S.test U s t)) else 0

/-- The average over the scales `n < s < 2n`. -/
def Sch.den (h : Fld U) (n : ℕ) (t : T) : ℝ := (n : ℝ)⁻¹ * ∫ s in (n : ℝ)..(2 * n : ℝ), S.D h s t

/-- `A` is a set of base points at which small tests stay in `U`. -/
def Sch.Fits (U : Window) (A : Set T) : Prop := IsOpen A ∧ ∀ K, IsCompact K → K ⊆ A → ∀ᶠ s : ℝ in atTop, ∀ t ∈ K, (s, t) ∈ S.ok U

theorem Sch.isOpen_ok (U : Window) : IsOpen (S.ok U) :=
  (isOpen_good U).preimage ((continuous_fst.add continuous_const).prodMk S.cont_y)

theorem Sch.D_nonneg (h : Fld U) (s : ℝ) (t : T) : 0 ≤ S.D h s t := by
  unfold Sch.D; split_ifs
  · exact mul_nonneg (S.c_pos s).le (Real.exp_pos _).le
  · exact le_rfl

theorem Sch.D_ok (h : Fld U) {s : ℝ} {t : T} (hp : (s, t) ∈ S.ok U) : S.D h s t = S.c s * Real.exp (S.lam * h (S.test U s t)) :=
  ite_eq_left hp

theorem Sch.cont_D (h : Fld U) : ContinuousOn (fun p : ℝ × T => S.D h p.1 p.2) (S.ok U) := by
  have hc : Continuous fun p : ℝ × T => (p.1 + S.a, S.y p.1 p.2) := (continuous_fst.add continuous_const).prodMk S.cont_y
  have h1 : ContinuousOn (fun p : ℝ × T => h (S.test U p.1 p.2)) (S.ok U) :=
    ContinuousOn.comp (g := fun q : ℝ × ℂ => h (mt U S.φ q.1 q.2)) (f := fun p : ℝ × T => (p.1 + S.a, S.y p.1 p.2)) (t := good U)
      (continuousOn_eval S.moll h) hc.continuousOn (mapsTo_preimage _ _)
  have h2 : ContinuousOn (fun p : ℝ × T => S.c p.1 * Real.exp (S.lam * h (S.test U p.1 p.2))) (S.ok U) :=
    (S.cont_c.comp continuous_fst).continuousOn.mul (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul h1))
  exact h2.congr fun p hp => S.D_ok h hp

theorem Sch.meas_D (h : Fld U) : Measurable fun p : ℝ × T => S.D h p.1 p.2 := by
  classical
  have h1 := (S.cont_D h).measurable_piecewise (g := fun _ => (0 : ℝ)) continuousOn_const (S.isOpen_ok U).measurableSet
  convert h1 using 1
  funext p
  by_cases hp : p ∈ S.ok U
  · rw [piecewise_eq_of_mem _ _ _ hp]
  · rw [piecewise_eq_of_notMem _ _ _ hp]; exact ite_eq_right hp

theorem meas_int {F : ℝ × T → ℝ} (hF : Measurable F) (a b : ℝ) : Measurable fun t => ∫ s in a..b, F (s, t) := by
  have h1 : Measurable fun p : T × ℝ => F (p.2, p.1) := hF.comp measurable_swap
  have h2 : ∀ c d : ℝ, Measurable fun t => ∫ s in Ioc c d, F (s, t) := fun c d =>
    (h1.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc c d))).measurable
  exact (h2 a b).sub (h2 b a)

theorem Sch.meas_den (h : Fld U) (n : ℕ) : Measurable (S.den h n) :=
  (meas_int (S.meas_D h) (n : ℝ) (2 * n)).const_mul (n : ℝ)⁻¹

theorem Sch.den_nonneg (h : Fld U) (n : ℕ) (t : T) : 0 ≤ S.den h n t := by
  have hle : (n : ℝ) ≤ 2 * n := by have : (0 : ℝ) ≤ n := n.cast_nonneg; linarith
  exact mul_nonneg (inv_nonneg.2 n.cast_nonneg) (intervalIntegral.integral_nonneg hle fun s _ => S.D_nonneg h s t)

/-! ## Tests -/

theorem Sch.test_coe {s : ℝ} {t : T} (hp : (s, t) ∈ S.ok U) (w : ℂ) : S.test U s t w = atScale S.φ (S.y s t) (s + S.a) w :=
  mt_coe S.moll hp w

theorem Sch.near_ball (s : ℝ) (t : T) : Metric.closedBall (S.y s t) (Real.exp (-(s + S.a))) ⊆
    Metric.closedBall (S.e t) (2 * Real.exp (-s)) :=
  Metric.closedBall_subset_closedBall' (by rw [dist_eq_norm, add_comm]; exact S.near s t)

/-- An average of `u` is near `v` if `u` is near `v` on the support. -/
theorem mean_near {ψ : ℂ → ℝ} (hψ : Continuous ψ) (hc : HasCompactSupport ψ) (h0 : ∀ w, 0 ≤ ψ w) (h1 : ∫ w, ψ w = 1) {u : ℂ → ℝ}
    (hu : ContinuousOn u (points U)) (hU : tsupport ψ ⊆ points U) {v δ : ℝ} (h : ∀ w ∈ tsupport ψ, |u w - v| ≤ δ) :
    |(∫ w, u w * ψ w) - v| ≤ δ := by
  have hi := hψ.integrable_of_hasCompactSupport (μ := volume) hc
  have hF : Continuous fun w => u w * ψ w := continuous_mul_supp hψ U.isOpen hU hu
  have hFi := hF.integrable_of_hasCompactSupport (μ := volume) hc.mul_left
  have e : (∫ w, u w * ψ w) - v = ∫ w, (u w * ψ w - v * ψ w) := by
    rw [integral_sub hFi (hi.const_mul v), integral_const_mul, h1, mul_one]
  rw [e, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hi.const_mul δ) (ae_of_all _ fun w => ?_)).trans_eq
    (by rw [integral_const_mul, h1, mul_one])
  rw [← sub_mul, norm_mul, Real.norm_of_nonneg (h0 w), Real.norm_eq_abs]
  by_cases hw : w ∈ tsupport ψ
  · exact mul_le_mul_of_nonneg_right (h w hw) (h0 w)
  · simp [image_eq_zero_of_notMem_tsupport hw]

theorem reg_apply {u : ℂ → ℝ} (hu : ContinuousOn u (points U)) (ψ : Test U) : regular U u ψ = ∫ w, u w * ψ w :=
  Lib.N25_2.regular_apply (hu.locallyIntegrableOn U.isOpen.measurableSet) ψ

/-- Uniform continuity at the points of a compact set. -/
theorem unif_at {u : ℂ → ℝ} {B K : Set ℂ} (hu : ContinuousOn u B) (hK : IsCompact K) (hKB : K ⊆ B) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r > 0, ∀ z ∈ K, ∀ w ∈ B, ‖w - z‖ < r → |u w - u z| ≤ δ := by
  by_contra hcon
  push Not at hcon
  have h1 : ∀ n : ℕ, ∃ p : ℂ × ℂ, p.1 ∈ K ∧ p.2 ∈ B ∧ ‖p.2 - p.1‖ < ((n : ℝ) + 1)⁻¹ ∧ δ < |u p.2 - u p.1| := fun n => by
    obtain ⟨z, hz, w, hw, h2, h3⟩ := hcon _ (by positivity : (0 : ℝ) < ((n : ℝ) + 1)⁻¹)
    exact ⟨(z, w), hz, hw, h2, h3⟩
  choose p hp1 hp2 hp3 hp4 using h1
  obtain ⟨z, hz, σ, hσ, hlim⟩ := hK.tendsto_subseq hp1
  have h0 : Tendsto (fun n => (p (σ n)).2 - (p (σ n)).1) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => (hp3 (σ n)).le) ?_
    exact (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).comp hσ.tendsto_atTop
  have h2 : Tendsto (fun n => (p (σ n)).2) atTop (𝓝 z) := by simpa using h0.add hlim
  have c1 : Tendsto (fun n => u (p (σ n)).2) atTop (𝓝 (u z)) :=
    (hu z (hKB hz)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨h2, Eventually.of_forall fun n => hp2 _⟩)
  have c2 : Tendsto (fun n => u (p (σ n)).1) atTop (𝓝 (u z)) :=
    (hu z (hKB hz)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun n => hKB (hp1 _)⟩)
  have c3 := (c1.sub c2).abs
  rw [sub_self, abs_zero] at c3
  obtain ⟨n, hn⟩ := (c3.eventually (gt_mem_nhds hδ)).exists
  exact absurd hn (not_lt.2 (hp4 (σ n)).le)

/-- `e^{λ x}` near `e^{λ v}`, uniformly for bounded `v`. -/
theorem exp_near (lam M : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ v x : ℝ, |v| ≤ M → |x - v| ≤ δ → |Real.exp (lam * x) - Real.exp (lam * v)| ≤ ε := by
  obtain ⟨r, hr, h⟩ := unif_at (u := fun z : ℂ => Real.exp (lam * z.re)) (B := univ)
    (K := Complex.ofReal '' Metric.closedBall (0 : ℝ) M) (by fun_prop)
    ((isCompact_closedBall _ _).image Complex.continuous_ofReal) (subset_univ _) hε
  refine ⟨r / 2, by positivity, fun v x hv hx => ?_⟩
  have := h v (mem_image_of_mem _ (by simpa using hv)) x trivial (by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; linarith)
  simpa using this

/-! ## Additions -/

theorem exp_neg_lt {r : ℝ} (hr : 0 < r) : ∀ᶠ s : ℝ in atTop, 2 * Real.exp (-s) < r := by
  have : Tendsto (fun s : ℝ => 2 * Real.exp (-s)) atTop (𝓝 (2 * 0)) := (Real.tendsto_exp_neg_atTop_nhds_zero).const_mul 2
  rw [mul_zero] at this
  exact this.eventually (gt_mem_nhds hr)

theorem Sch.dens_add (h : Fld U) {u : ℂ → ℝ} {A : Set T} (hA : S.Fits U A) (hu : ContinuousOn u (points U ∪ S.e '' A)) {K : Set T}
    (hK : IsCompact K) (hKA : K ⊆ A) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ s : ℝ in atTop, ∀ t ∈ K, (s, t) ∈ S.ok U ∧
      |S.D (h + regular U u) s t - Real.exp (S.lam * u (S.e t)) * S.D h s t| ≤ ε * S.D h s t := by
  have hK' : IsCompact (S.e '' K) := hK.image S.cont_e
  have hKB : S.e '' K ⊆ points U ∪ S.e '' A := (image_mono hKA).trans subset_union_right
  obtain ⟨M, hM⟩ := hK'.exists_bound_of_continuousOn (hu.mono hKB)
  obtain ⟨δ, hδ, hexp⟩ := exp_near S.lam M hε
  obtain ⟨r, hr, hur⟩ := unif_at hu hK' hKB hδ
  filter_upwards [hA.2 K hK hKA, exp_neg_lt hr] with s hs hsr t ht
  have hp := hs t ht
  refine ⟨hp, ?_⟩
  have hts : tsupport (S.test U s t) ⊆ Metric.closedBall (S.y s t) (Real.exp (-(s + S.a))) := by
    have : (S.test U s t : ℂ → ℝ) = atScale S.φ (S.y s t) (s + S.a) := funext (S.test_coe hp)
    rw [this]; exact atScale_tsupport S.moll _ _
  have hm : |(∫ w, u w * S.test U s t w) - u (S.e t)| ≤ δ := by
    refine mean_near (U := U) (S.test U s t).continuous (S.test U s t).hasCompactSupport (fun w => ?_) ?_
      (hu.mono subset_union_left) (S.test U s t).tsupport_subset fun w hw => ?_
    · rw [S.test_coe hp]; exact atScale_nonneg S.moll _ _ _
    · simp only [S.test_coe hp]; exact integral_atScale_one S.moll _ _
    · refine hur _ (mem_image_of_mem _ ht) w (Or.inl ((S.test U s t).tsupport_subset hw)) ?_
      exact (mem_closedBall_iff_norm.1 (S.near_ball s t (hts hw))).trans_lt hsr
  have e1 : (h + regular U u) (S.test U s t) = h (S.test U s t) + ∫ w, u w * S.test U s t w := by
    rw [← reg_apply (hu.mono subset_union_left)]; rfl
  have h2 := hexp _ _ (by simpa using hM _ (mem_image_of_mem _ ht)) hm
  rw [S.D_ok _ hp, S.D_ok _ hp, e1, mul_add, Real.exp_add]
  have h3 : 0 ≤ S.c s * Real.exp (S.lam * h (S.test U s t)) := mul_nonneg (S.c_pos s).le (Real.exp_pos _).le
  rw [show S.c s * (Real.exp (S.lam * h (S.test U s t)) * Real.exp (S.lam * ∫ w, u w * S.test U s t w)) -
      Real.exp (S.lam * u (S.e t)) * (S.c s * Real.exp (S.lam * h (S.test U s t))) =
    (Real.exp (S.lam * ∫ w, u w * S.test U s t w) - Real.exp (S.lam * u (S.e t))) *
      (S.c s * Real.exp (S.lam * h (S.test U s t))) by ring, abs_mul, abs_of_nonneg h3]
  exact mul_le_mul_of_nonneg_right h2 h3

theorem Sch.int_D (h : Fld U) {a b : ℝ} {t : T} (hok : ∀ s ∈ uIcc a b, (s, t) ∈ S.ok U) :
    IntervalIntegrable (fun s => S.D h s t) volume a b :=
  ((S.cont_D h).comp (continuous_id.prodMk continuous_const).continuousOn hok).intervalIntegrable

theorem Sch.den_add (h : Fld U) {u : ℂ → ℝ} {A : Set T} (hA : S.Fits U A) (hu : ContinuousOn u (points U ∪ S.e '' A)) {K : Set T}
    (hK : IsCompact K) (hKA : K ⊆ A) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ t ∈ K,
      |S.den (h + regular U u) n t - Real.exp (S.lam * u (S.e t)) * S.den h n t| ≤ ε * S.den h n t := by
  obtain ⟨s₀, hs₀⟩ := eventually_atTop.1 (S.dens_add h hA hu hK hKA hε)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop s₀] with n hn t ht
  have hle : (n : ℝ) ≤ 2 * n := by have : (0 : ℝ) ≤ n := n.cast_nonneg; linarith
  have hok : ∀ s ∈ uIcc (n : ℝ) (2 * n), (s, t) ∈ S.ok U := fun s hs => by
    rw [uIcc_of_le hle] at hs; exact (hs₀ s (hn.trans hs.1) t ht).1
  have i1 := S.int_D (h + regular U u) hok
  have i2 := S.int_D h hok
  unfold Sch.den
  rw [show ∀ x y z w : ℝ, x * y - z * (x * w) = x * (y - z * w) by intros; ring, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub i1 (i2.const_mul _), abs_mul, abs_of_nonneg (inv_nonneg.2 n.cast_nonneg), mul_left_comm,
    ← intervalIntegral.integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 n.cast_nonneg)
  rw [← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le hle (ae_of_all _ fun s hs => ?_) (i2.const_mul ε)
  exact (hs₀ s (hn.trans hs.1.le) t ht).2

/-! ## Finite on compact sets -/

theorem Sch.den_bdd (h : Fld U) {A : Set T} (hA : S.Fits U A) {K : Set T} (hK : IsCompact K) (hKA : K ⊆ A) :
    ∀ᶠ n : ℕ in atTop, ∃ C : ℝ, ∀ t ∈ K, S.den h n t ≤ C := by
  obtain ⟨s₀, hs₀⟩ := eventually_atTop.1 (hA.2 K hK hKA)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop s₀] with n hn
  have hle : (n : ℝ) ≤ 2 * n := by have : (0 : ℝ) ≤ n := n.cast_nonneg; linarith
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (n : ℝ)) (b := 2 * n)).prod hK).exists_bound_of_continuousOn
    ((S.cont_D h).mono fun p hp => hs₀ p.1 (hn.trans hp.1.1) p.2 hp.2)
  refine ⟨(n : ℝ)⁻¹ * (C * |2 * (n : ℝ) - n|), fun t ht => mul_le_mul_of_nonneg_left ((le_abs_self _).trans ?_) (inv_nonneg.2 n.cast_nonneg)⟩
  rw [← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
  rw [uIoc_of_le hle] at hs
  exact hC (s, t) ⟨⟨hs.1.le, hs.2⟩, ht⟩

/-! ## The density is local -/

theorem Sch.ok_mono (hVU : V ≤ U) : S.ok V ⊆ S.ok U := fun _ hp => Subset.trans hp hVU

theorem Sch.D_window (hVU : V ≤ U) (h : Fld U) {s : ℝ} {t : T} (hp : (s, t) ∈ S.ok V) :
    S.D (restrictField V h) s t = S.D h s t := by
  have hp' := S.ok_mono hVU hp
  rw [S.D_ok _ hp, S.D_ok _ hp', Lib.N2_3R.restrictField_apply hVU]
  congr 4
  ext w
  rw [S03F1.asTest_apply hVU, S.test_coe hp, S.test_coe hp']

theorem Sch.den_window (hVU : V ≤ U) (h : Fld U) {n : ℕ} {t : T} (hp : ∀ s : ℝ, n ≤ s → (s, t) ∈ S.ok V) :
    S.den (restrictField V h) n t = S.den h n t := by
  have hle : (n : ℝ) ≤ 2 * n := by have : (0 : ℝ) ≤ n := n.cast_nonneg; linarith
  unfold Sch.den
  congr 1
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le hle] at hs
  exact S.D_window hVU h (hp s hs.1)

end MoT.S03A2

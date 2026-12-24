import IGBlueprint.Lib.PrintedP5S6aCharts
import IGBlueprint.Lib.PrintedP5S6aTrace
import IGBlueprint.Lib.N79_1RingUnique

/-!
# IG IV, Theorem 1.7: the chart of a simple arc read from a ray which covers it

Let `K` be a hull which contains the arc moved by `-q`. The map `psi` reads the exterior disk of `K` in
the exterior disk of the arc. It is a conformal map of the punctured disk into itself; it extends across
the circle at the points over the two sides of the arc. The harmonic field of the ray differs from the
field of the arc by the harmonic part, the logarithm `N` of `u (F u - b) / e^T` and the logarithm `Λ`
of `u psi' u / psi u`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.PrintedP5

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N24_3Fin
open IGBlueprint.Lib.N21_3 (puncDisc)

/-! ## The punctured disk and the chart of a hull -/

theorem isPreconnected_punc : IsPreconnected (puncDisc : Set ℂ) := by
  have h : (puncDisc : Set ℂ) = Complex.exp '' {z : ℂ | z.re < 0} := by
    ext w
    rw [mem_punc]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨Complex.log w, ?_, Complex.exp_log h2⟩
      show (Complex.log w).re < 0
      rw [Complex.log_re]
      exact Real.log_neg (norm_pos_iff.2 h2) h1
    · rintro ⟨z, hz, rfl⟩
      refine ⟨?_, Complex.exp_ne_zero _⟩
      rw [Complex.norm_exp, Real.exp_lt_one_iff]
      exact hz
  rw [h]
  exact (convex_halfSpace_re_lt 0).isPreconnected.image _ Complex.continuous_exp.continuousOn

theorem nhds_punc : 𝓝[(puncDisc : Set ℂ)] (0 : ℂ) = 𝓝[≠] 0 := by
  have h : (puncDisc : Set ℂ) = {0}ᶜ ∩ ball 0 1 := by
    ext w
    rw [mem_punc]
    simp [and_comm]
  rw [h]
  exact nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds (ball_mem_nhds 0 one_pos))

theorem tendsto_F_zero {K : Set ℂ} (h : Hull K) :
    Tendsto (F K) (𝓝[(puncDisc : Set ℂ)] 0) (cocompact ℂ) := by
  rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
  set c := Real.exp (capOf K) with hc
  have h1 : Tendsto (fun w : ℂ => c * ‖w‖⁻¹ + -(5 * c)) (𝓝[(puncDisc : Set ℂ)] 0) atTop := by
    refine tendsto_atTop_add_const_right _ _ (Tendsto.const_mul_atTop (Real.exp_pos _) ?_)
    rw [nhds_punc]
    exact tendsto_inv_nhdsGT_zero.comp tendsto_norm_nhdsNE_zero
  refine tendsto_atTop_mono' _ ?_ h1
  filter_upwards [self_mem_nhdsWithin] with w hw
  obtain ⟨hw1, hw0⟩ := mem_punc.1 hw
  have h2 := h.F_est hw1.le hw0
  rw [← hc] at h2
  have h3 : ‖(c : ℂ) / w‖ = c * ‖w‖⁻¹ := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, div_eq_mul_inv]
  have h4 := norm_sub_norm_le ((c : ℂ) / w) (F K w)
  rw [norm_sub_rev] at h4
  linarith

theorem tendsto_J_far {K : Set ℂ} (h : Hull K) : Tendsto (J K) (cocompact ℂ ⊓ 𝓟 (ext K)) (𝓝 0) := by
  set c := Real.exp (capOf K) with hc
  have hc0 : 0 < c := Real.exp_pos _
  have h1 : Tendsto (fun z : ℂ => ‖z‖ + -(5 * c)) (cocompact ℂ ⊓ 𝓟 (ext K)) atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_norm_cocompact_atTop.mono_left inf_le_left)
  have h2 := h1.const_div_atTop c
  refine squeeze_zero_norm' ?_ h2
  filter_upwards [h1.eventually_gt_atTop 0,
    (mem_inf_of_right (mem_principal_self _) : ext K ∈ cocompact ℂ ⊓ 𝓟 (ext K))] with z hz hze
  have hw := h.J_mem hze
  obtain ⟨hw1, hw0⟩ := mem_punc.1 hw
  have h3 := h.F_est hw1.le hw0
  rw [h.F_J hze, ← hc] at h3
  have h4 : ‖(c : ℂ) / J K z‖ = c / ‖J K z‖ := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hc0.le]
  have h5 := norm_sub_norm_le z ((c : ℂ) / J K z)
  rw [h4] at h5
  have h6 : ‖z‖ + -(5 * c) ≤ c / ‖J K z‖ := by linarith
  have hn : 0 < ‖J K z‖ := norm_pos_iff.2 hw0
  rw [le_div_iff₀ hz]
  rw [le_div_iff₀ hn] at h6
  linarith

theorem tendsto_sub_cocompact (b : ℂ) : Tendsto (fun z : ℂ => z - b) (cocompact ℂ) (cocompact ℂ) :=
  (Homeomorph.subRight b).map_cocompact.le

/-! ## The chart of the arc in the exterior disk of the hull -/

/-- The exterior disk of the arc read in the exterior disk of `K`. -/
def psi (arc : ℝ → ℂ) (K : Set ℂ) (q u : ℂ) : ℂ := J (baseArc arc) (F K u - (arc 0 - q))

/-- `psi`, with its value at zero. -/
def psih (arc : ℝ → ℂ) (K : Set ℂ) (q u : ℂ) : ℂ := if u = 0 then 0 else psi arc K q u

/-- The function `u (F u - b) / e^T`, with its value at zero. -/
def betah (K : Set ℂ) (b u : ℂ) : ℂ := if u = 0 then 1 else u * (F K u - b) / Real.exp (capOf K)

section Psi

variable {arc : ℝ → ℂ} (h : ArcData arc) {K : Set ℂ} (hK : Hull K) {q : ℂ}
  (hq : ∀ w ∈ arc '' Icc 0 1, w - q ∈ K)
include h hK hq

theorem F_sub_mem {u : ℂ} (hu : u ∈ (puncDisc : Set ℂ)) :
    F K u - (arc 0 - q) ∈ ext (baseArc arc) := by
  have h1 : F K u + q ∉ arc '' Icc 0 1 := fun hc => by
    have h2 := hq _ hc
    rw [add_sub_cancel_right] at h2
    exact Hull.ext_disjoint (hK.F_mem hu) h2
  have h3 := h.mem_ext h1
  rwa [show F K u + q - arc 0 = F K u - (arc 0 - q) by ring] at h3

theorem psi_mem {u : ℂ} (hu : u ∈ (puncDisc : Set ℂ)) : psi arc K q u ∈ (puncDisc : Set ℂ) :=
  h.hull.J_mem (F_sub_mem h hK hq hu)

theorem psi_diff : DifferentiableOn ℂ (psi arc K q) (puncDisc : Set ℂ) :=
  h.hull.J_diff.comp (hK.F_diff.sub_const _) fun _ hu => F_sub_mem h hK hq hu

theorem psi_inj : InjOn (psi arc K q) (puncDisc : Set ℂ) := by
  intro a ha b hb hab
  have h1 := congrArg (F (baseArc arc)) hab
  rw [psi, psi, h.hull.F_J (F_sub_mem h hK hq ha), h.hull.F_J (F_sub_mem h hK hq hb)] at h1
  exact hK.F_inj ha hb (sub_left_inj.1 h1)

theorem psi_tendsto_zero : Tendsto (psi arc K q) (𝓝[(puncDisc : Set ℂ)] 0) (𝓝 0) := by
  refine (tendsto_J_far h.hull).comp (tendsto_inf.2 ⟨?_, tendsto_principal.2 ?_⟩)
  · exact (tendsto_sub_cocompact _).comp (tendsto_F_zero hK)
  · filter_upwards [self_mem_nhdsWithin] with u hu
    exact F_sub_mem h hK hq hu

omit h hK hq in
theorem psih_of_ne {u : ℂ} (hu : u ∈ (puncDisc : Set ℂ)) : psih arc K q u = psi arc K q u :=
  ite_eq_right (mem_punc.1 hu).2

theorem psih_diff : DifferentiableOn ℂ (psih arc K q) (ball 0 1) := by
  refine (Complex.differentiableOn_compl_singleton_and_continuousAt_iff (c := (0 : ℂ))
    (ball_mem_nhds 0 one_pos)).1 ⟨?_, ?_⟩
  · exact (psi_diff h hK hq).congr fun u hu => psih_of_ne hu
  · rw [continuousAt_iff_punctured_nhds, show psih arc K q 0 = 0 from ite_eq_left rfl, ← nhds_punc]
    refine (psi_tendsto_zero h hK hq).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact (psih_of_ne hu).symm

theorem psih_maps : MapsTo (psih arc K q) (ball 0 1) (ball 0 1) := by
  intro u hu
  rcases eq_or_ne u 0 with h0 | h0
  · rw [psih, ite_eq_left h0]; exact mem_ball_self one_pos
  · have hp : u ∈ (puncDisc : Set ℂ) := mem_punc.2 ⟨mem_ball_zero_iff.1 hu, h0⟩
    rw [psih_of_ne hp]
    exact mem_ball_zero_iff.2 (mem_punc.1 (psi_mem h hK hq hp)).1

theorem psih_ne {u : ℂ} (hu : u ∈ (puncDisc : Set ℂ)) : psih arc K q u ≠ 0 := by
  rw [psih_of_ne hu]
  exact (mem_punc.1 (psi_mem h hK hq hu)).2

theorem psih_inj : InjOn (psih arc K q) (ball 0 1) := by
  intro a ha b hb hab
  have hp : ∀ u ∈ ball (0 : ℂ) 1, u ≠ 0 → u ∈ (puncDisc : Set ℂ) := fun u hu h0 =>
    mem_punc.2 ⟨mem_ball_zero_iff.1 hu, h0⟩
  have h00 : psih arc K q 0 = 0 := ite_eq_left rfl
  rcases eq_or_ne a 0 with ha0 | ha0 <;> rcases eq_or_ne b 0 with hb0 | hb0
  · rw [ha0, hb0]
  · rw [ha0, h00] at hab
    exact absurd hab.symm (psih_ne h hK hq (hp b hb hb0))
  · rw [hb0, h00] at hab
    exact absurd hab (psih_ne h hK hq (hp a ha ha0))
  · rw [psih_of_ne (hp a ha ha0), psih_of_ne (hp b hb hb0)] at hab
    exact psi_inj h hK hq (hp a ha ha0) (hp b hb hb0) hab

theorem psih_deriv_ne {u : ℂ} (hu : u ∈ ball (0 : ℂ) 1) : deriv (psih arc K q) u ≠ 0 :=
  IGBlueprint.Lib.N79_1Ring.deriv_ne_zero_of_injOn isOpen_ball (psih_diff h hK hq)
    (psih_inj h hK hq) hu

/-- The logarithm of `u psi' u / psi u` which vanishes at zero. -/
theorem exists_log_psi : ∃ Λ : ℂ → ℂ, DifferentiableOn ℂ Λ (ball 0 1) ∧ Λ 0 = 0 ∧
    ∀ u ∈ (puncDisc : Set ℂ),
      Complex.exp (Λ u) = u * deriv (psih arc K q) u / psih arc K q u := by
  have hd := psih_diff h hK hq
  have h00 : psih arc K q 0 = 0 := ite_eq_left rfl
  have h0b : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hsl : ∀ u : ℂ, u ≠ 0 → dslope (psih arc K q) 0 u = psih arc K q u / u := by
    intro u hu
    rw [dslope_of_ne _ hu, slope_def_field, h00, sub_zero, sub_zero]
  have hne : ∀ u ∈ ball (0 : ℂ) 1, dslope (psih arc K q) 0 u ≠ 0 := by
    intro u hu
    rcases eq_or_ne u 0 with h0 | h0
    · rw [h0, dslope_same]
      exact psih_deriv_ne h hK hq h0b
    · rw [hsl u h0]
      exact div_ne_zero (psih_ne h hK hq (mem_punc.2 ⟨mem_ball_zero_iff.1 hu, h0⟩)) h0
  obtain ⟨Λ, h1, h2, h3⟩ := IGBlueprint.Lib.N21_3.exists_log_ball
    (h := fun u => deriv (psih arc K q) u / dslope (psih arc K q) 0 u)
    ((hd.deriv isOpen_ball).div ((Complex.differentiableOn_dslope (ball_mem_nhds 0 one_pos)).2 hd) hne)
    (fun u hu => div_ne_zero (psih_deriv_ne h hK hq hu) (hne u hu))
    (by rw [dslope_same, div_self (psih_deriv_ne h hK hq h0b)])
  refine ⟨Λ, h1, h2, fun u hu => ?_⟩
  obtain ⟨hu1, hu0⟩ := mem_punc.1 hu
  rw [h3 u (mem_ball_zero_iff.2 hu1), hsl u hu0, div_div_eq_mul_div, mul_comm]

omit h hq in
theorem betah_diff : DifferentiableOn ℂ (betah K (arc 0 - q)) (ball 0 1) := by
  set b := arc 0 - q with hb
  set c := Real.exp (capOf K) with hc
  have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
  have heq : ∀ u ∈ (puncDisc : Set ℂ), betah K b u = u * (F K u - b) / c := fun u hu =>
    ite_eq_right (mem_punc.1 hu).2
  refine (Complex.differentiableOn_compl_singleton_and_continuousAt_iff (c := (0 : ℂ))
    (ball_mem_nhds 0 one_pos)).1 ⟨?_, ?_⟩
  · exact ((differentiableOn_id.mul (hK.F_diff.sub_const b)).div_const (c : ℂ)).congr heq
  · rw [continuousAt_iff_punctured_nhds, show betah K b 0 = 1 from ite_eq_left rfl, ← nhds_punc]
    have h1 : Tendsto (fun u => u * F K u) (𝓝[(puncDisc : Set ℂ)] 0) (𝓝 c) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have h2 : Tendsto (fun u : ℂ => 5 * c * ‖u‖) (𝓝[(puncDisc : Set ℂ)] 0) (𝓝 0) := by
        have h3 := (((continuous_norm (E := ℂ)).tendsto 0).const_mul (5 * c)).mono_left
          (nhdsWithin_le_nhds (s := (puncDisc : Set ℂ)))
        rwa [norm_zero, mul_zero] at h3
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h2
      filter_upwards [self_mem_nhdsWithin] with u hu
      obtain ⟨hu1, hu0⟩ := mem_punc.1 hu
      have h4 := hK.F_est hu1.le hu0
      rw [← hc] at h4
      rw [show u * F K u - (c : ℂ) = u * (F K u - (c : ℂ) / u) by field_simp, norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right h4 (norm_nonneg _)
    have h5 : Tendsto (fun u : ℂ => u * b) (𝓝[(puncDisc : Set ℂ)] 0) (𝓝 0) := by
      have h6 := ((continuous_id.mul continuous_const).tendsto (0 : ℂ)).mono_left
        (nhdsWithin_le_nhds (s := (puncDisc : Set ℂ))) (f := fun u : ℂ => u * b)
      simpa using h6
    have h7 := (h1.sub h5).div_const (c : ℂ)
    rw [sub_zero, div_self hc0] at h7
    refine h7.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    rw [heq u hu, hb]
    ring

theorem exists_log_beta : ∃ N : ℂ → ℂ, DifferentiableOn ℂ N (ball 0 1) ∧ N 0 = 0 ∧
    ∀ u ∈ (puncDisc : Set ℂ),
      Complex.exp (N u) = u * (F K u - (arc 0 - q)) / Real.exp (capOf K) := by
  obtain ⟨N, h1, h2, h3⟩ := IGBlueprint.Lib.N21_3.exists_log_ball (betah_diff hK)
    (fun u hu => by
      rcases eq_or_ne u 0 with h0 | h0
      · rw [betah, ite_eq_left h0]; exact one_ne_zero
      have hp : u ∈ (puncDisc : Set ℂ) := mem_punc.2 ⟨mem_ball_zero_iff.1 hu, h0⟩
      rw [betah, ite_eq_right h0]
      refine div_ne_zero (mul_ne_zero h0 fun hz => ?_)
        (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne')
      refine Hull.ext_disjoint (F_sub_mem h hK hq hp) ?_
      rw [hz]
      exact ⟨0, ⟨le_rfl, zero_le_one⟩, sub_self _⟩)
    (ite_eq_left rfl)
  refine ⟨N, h1, h2, fun u hu => ?_⟩
  obtain ⟨hu1, hu0⟩ := mem_punc.1 hu
  rw [h3 u (mem_ball_zero_iff.2 hu1), betah, ite_eq_right hu0]

end Psi

/-! ## The boundary values of `N` -/

/-- The boundary value of `N` at a point of the circle. -/
def cN (N : ℂ → ℂ) (a : ℂ) : ℂ := limUnder (𝓝[(puncDisc : Set ℂ)] a) N

section Boundary

variable {K : Set ℂ} (hK : Hull K) {b : ℂ} {N : ℂ → ℂ} (hNc : ContinuousOn N (puncDisc : Set ℂ))
  (hN : ∀ u ∈ (puncDisc : Set ℂ), Complex.exp (N u) = u * (F K u - b) / Real.exp (capOf K))
include hK hNc hN

theorem exists_boundary_N {a : ℂ} (ha : ‖a‖ = 1) (hab : F K a ≠ b) :
    Complex.exp (cN N a) = a * (F K a - b) / Real.exp (capOf K) ∧
      Tendsto N (𝓝[(puncDisc : Set ℂ)] a) (𝓝 (cN N a)) ∧
      ContinuousWithinAt (cN N) (sphere 0 1) a := by
  set P : ℂ → ℂ := fun u => u * (F K u - b) / Real.exp (capOf K) with hP
  have h0 : ∀ u ∈ ball a (1 / 2), u ≠ 0 := by
    intro u hu hu0
    rw [hu0, mem_ball, dist_zero_left, ha] at hu
    linarith
  have hPc : ContinuousOn P (closedBall 0 1 ∩ ball a (1 / 2)) := by
    refine (continuousOn_id.mul ((hK.F_cont.mono ?_).sub continuousOn_const)).div_const _
    exact fun u hu => ⟨hu.1, h0 u hu.2⟩
  have hPa : P a ≠ 0 := by
    refine div_ne_zero (mul_ne_zero ?_ (sub_ne_zero.2 hab))
      (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne')
    exact norm_pos_iff.1 (by rw [ha]; exact one_pos)
  obtain ⟨c, hc, δ, hδ, hδ2, hsl, heq⟩ := exists_boundary_log ha (by norm_num : (0 : ℝ) < 1 / 2)
    hPc hPa hNc fun u hu => hN u hu.1
  have hT : Tendsto N (𝓝[(puncDisc : Set ℂ)] a) (𝓝 c) :=
    tendsto_boundary_log ha hδ hδ2 hPc hPa heq
  have := neBot_punc ha
  have hcN : cN N a = c := hT.limUnder_eq
  have hnear : ∀ a' ∈ sphere (0 : ℂ) 1 ∩ ball a δ, cN N a' = c + Complex.log (P a' / P a) := by
    intro a' ha'
    have ha1 : ‖a'‖ = 1 := mem_sphere_zero_iff_norm.1 ha'.1
    have := neBot_punc ha1
    refine Tendsto.limUnder_eq ?_
    have hmem : a' ∈ closedBall (0 : ℂ) 1 ∩ ball a δ := ⟨mem_closedBall_zero_iff.2 ha1.le, ha'.2⟩
    have hle : 𝓝[(puncDisc : Set ℂ)] a' ≤ 𝓝[closedBall 0 1 ∩ ball a (1 / 2)] a' := by
      refine nhdsWithin_le_of_mem (inter_mem ?_ ?_)
      · filter_upwards [self_mem_nhdsWithin] with u hu
        exact mem_closedBall_zero_iff.2 (mem_punc.1 hu).1.le
      · exact mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds (ball_subset_ball hδ2 ha'.2))
    have h1 : Tendsto (fun u => P u / P a) (𝓝[(puncDisc : Set ℂ)] a') (𝓝 (P a' / P a)) :=
      (((hPc a' ⟨hmem.1, ball_subset_ball hδ2 ha'.2⟩).div_const (P a)).tendsto).mono_left hle
    have h2 := (h1.clog (hsl a' hmem)).const_add c
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds ha'.2)] with u h3 h4
    exact (heq u ⟨h3, h4⟩).symm
  refine ⟨by rw [hcN, hc], by rw [hcN]; exact hT, ?_⟩
  have haS : a ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.2 ha
  have h1 : ContinuousWithinAt (fun a' => c + Complex.log (P a' / P a)) (sphere 0 1) a := by
    have h2 : ContinuousWithinAt (fun a' => P a' / P a) (sphere 0 1) a := by
      refine ((hPc a ⟨sphere_subset_closedBall haS, mem_ball_self (by norm_num)⟩).div_const
        (P a)).mono_of_mem_nhdsWithin (inter_mem ?_ ?_)
      · exact mem_of_superset self_mem_nhdsWithin sphere_subset_closedBall
      · exact mem_nhdsWithin_of_mem_nhds (ball_mem_nhds a (by norm_num))
    refine (h2.clog ?_).const_add c
    rw [div_self hPa]
    exact one_mem_slitPlane
  refine h1.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds a hδ)] with x h3 h4
    exact hnear x ⟨h3, h4⟩
  · exact hnear a ⟨haS, mem_ball_self hδ⟩

end Boundary

/-! ## The extension across a side -/

section Side

variable {arc : ℝ → ℂ} (h : ArcData arc) {K : Set ℂ} (hK : Hull K) {q : ℂ}
  (hq : ∀ w ∈ arc '' Icc 0 1, w - q ∈ K)
include h hK hq

/-- **The extension of `psi` across the point of a side.** `θ` is the point of the arc's circle,
`cis t` the point of the hull's circle above it. -/
theorem side_core {φ : ℝ → ℝ} (hF : ∀ u, F (baseArc arc) (cis u) = arc (φ u) - arc 0)
    (hφI : ∀ u, φ u ∈ Icc (0 : ℝ) 1) {θ a b : ℝ} (hθ : θ ∈ Ioo a b) (hm : InjOn φ (Icc a b))
    {x : ℂ} {ρ : ℝ} (hF1 : ∀ w ∈ ball x ρ, w ∉ arc '' Icc 0 1 → w - q ∈ ext K)
    (hθx : arc (φ θ) ∈ ball x ρ) :
    ∃ (t : ℝ) (Ψ : ℂ → ℂ) (ε d r : ℝ), 0 < ε ∧ ε ≤ 1 / 2 ∧ 0 < d ∧ 0 < r ∧
      Tendsto (fun z => J K (arcSide arc θ z - q)) (𝓝[halfDisk r] (0 : ℂ)) (𝓝 (cis t)) ∧
      F K (cis t) = arc (φ θ) - q ∧ DifferentiableOn ℂ Ψ (ball (cis t) ε) ∧
      EqOn Ψ (psi arc K q) ((puncDisc : Set ℂ) ∩ ball (cis t) ε) ∧ Ψ (cis t) = cis θ ∧
      cis t * deriv Ψ (cis t) = Ψ (cis t) / d := by
  have h0x : arcSide arc θ 0 = arc (φ θ) := by
    have := arcSide_real hF θ 0
    simpa using this
  have hδ : 0 < ρ - dist (arc (φ θ)) x := sub_pos.2 (mem_ball.1 hθx)
  obtain ⟨R, hR, -, hfc, hfi, hfd, hfm⟩ := exists_sideChart h hF hφI hθ hm hδ
  have hm' : ∀ z ∈ halfDisk R, arcSide arc θ z - q ∈ ext K := by
    intro z hz
    obtain ⟨h1, h2⟩ := hfm hz
    refine hF1 _ (mem_ball.2 ?_) h2
    rw [h0x, mem_ball] at h1
    linarith [dist_triangle (arcSide arc θ z) (arc (φ θ)) x]
  obtain ⟨θT, A, hθc, hθm, hlim, hAd, hAe, hA0, d, hd, hAd0⟩ :=
    hull_side hK (f := arcSide arc θ) (c := q) hR hfc (hfi.mono subset_closure) hfd hm' fun y _ => by
      rw [arcSide_real hF]
      exact hq _ (mem_image_of_mem _ (hφI _))
  have h0I : (0 : ℝ) ∈ Ioo (-R) R := ⟨neg_lt_zero.2 hR, hR⟩
  have hlim0 : Tendsto (fun z => J K (arcSide arc θ z - q)) (𝓝[halfDisk R] (0 : ℂ))
      (𝓝 (cis (θT 0))) := by
    have := (hlim 0 h0I).1
    rwa [Complex.ofReal_zero] at this
  have hFa : F K (cis (θT 0)) = arc (φ θ) - q := by
    have := (hlim 0 h0I).2
    rwa [Complex.ofReal_zero, h0x] at this
  -- `A` is real on the real segment
  have hAr : ∀ y ∈ Ioo (-R) R, ‖Complex.exp (I * A y)‖ = 1 := by
    intro y hy
    have hyb : (y : ℂ) ∈ ball (0 : ℂ) R := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]
      exact hy
    have : (𝓝[halfDisk R] (y : ℂ)).NeBot := neBot_halfDisk' hy
    have h1 : Tendsto (fun z => Complex.exp (I * A z)) (𝓝[halfDisk R] (y : ℂ))
        (𝓝 (Complex.exp (I * A y))) :=
      (((hAd.continuousOn.continuousAt (isOpen_ball.mem_nhds hyb)).const_mul I).cexp).tendsto.mono_left
        nhdsWithin_le_nhds
    have h2 : Tendsto (fun z => Complex.exp (I * A z)) (𝓝[halfDisk R] (y : ℂ)) (𝓝 (cis (θT y))) := by
      refine (hlim y hy).1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact hAe z hz
    rw [tendsto_nhds_unique h1 h2]
    exact norm_cis' _
  set a₀ := cis (θT 0) with ha0def
  have ha0 : ‖a₀‖ = 1 := norm_cis' _
  have ha0' : a₀ ≠ 0 := norm_pos_iff.1 (by rw [ha0]; exact one_pos)
  set ξ : ℂ → ℂ := fun z => Complex.exp (I * A z) with hξ
  have hξ0 : ξ 0 = a₀ := by
    show Complex.exp (I * A 0) = a₀
    rw [hA0, ha0def, mul_comm]
    rfl
  have h0R : (0 : ℂ) ∈ ball (0 : ℂ) R := mem_ball_self hR
  have hAan := hAd.analyticOnNhd isOpen_ball
  have hξd : ∀ z ∈ ball (0 : ℂ) R, HasDerivAt ξ (ξ z * (I * deriv A z)) z := fun z hz =>
    (((hAan z hz).differentiableAt.hasDerivAt).const_mul I).cexp
  have hξs : HasStrictDerivAt ξ (a₀ * (I * d)) 0 := by
    have h1 := (((hAan 0 h0R).hasStrictDerivAt).const_mul I).cexp
    rw [hAd0, show Complex.exp (I * A 0) = a₀ from hξ0] at h1
    exact h1
  have hd' : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hd.ne'
  have hξ'0 : a₀ * (I * d) ≠ 0 := mul_ne_zero ha0' (mul_ne_zero I_ne_zero hd')
  set Φ := (hξs.hasStrictFDerivAt_equiv hξ'0).toOpenPartialHomeomorph ξ with hΦ
  have hΦc : (Φ : ℂ → ℂ) = ξ := (hξs.hasStrictFDerivAt_equiv hξ'0).toOpenPartialHomeomorph_coe
  have h0s : (0 : ℂ) ∈ Φ.source :=
    (hξs.hasStrictFDerivAt_equiv hξ'0).mem_toOpenPartialHomeomorph_source
  have hgood : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ Φ.source ∧ z ∈ ball (0 : ℂ) R ∧ deriv A z ≠ 0 := by
    have h1 : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ Φ.source := Φ.open_source.mem_nhds h0s
    have h2 : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ ball (0 : ℂ) R := isOpen_ball.mem_nhds h0R
    refine h1.and (h2.and ?_)
    refine (hAan 0 h0R).deriv.continuousAt.eventually_ne ?_
    rw [hAd0]; exact hd'
  obtain ⟨r, hr, hrg⟩ := Metric.eventually_nhds_iff_ball.1 hgood
  have hrs : ball (0 : ℂ) r ⊆ Φ.source := fun z hz => (hrg z hz).1
  have hWo : IsOpen (Φ '' ball 0 r) := Φ.isOpen_image_of_subset_source isOpen_ball hrs
  have haW : a₀ ∈ Φ '' ball 0 r := ⟨0, mem_ball_self hr, by rw [hΦc, hξ0]⟩
  obtain ⟨ε₀, hε₀, hεW⟩ := Metric.isOpen_iff.1 hWo a₀ haW
  set ε := min ε₀ (1 / 2) with hε
  have hε0 : 0 < ε := lt_min hε₀ (by norm_num)
  have hε2 : ε ≤ 1 / 2 := min_le_right _ _
  have hinv : ∀ u ∈ ball a₀ ε, Φ.symm u ∈ ball (0 : ℂ) r ∧ ξ (Φ.symm u) = u ∧ u ∈ Φ.target := by
    intro u hu
    obtain ⟨z, hz, hzu⟩ := hεW (ball_subset_ball (min_le_left _ _) hu)
    have h1 : Φ.symm u = z := by rw [← hzu, Φ.left_inv (hrs hz)]
    refine ⟨h1 ▸ hz, ?_, hzu ▸ Φ.map_source (hrs hz)⟩
    rw [h1, ← hΦc, hzu]
  set χ : ℂ → ℂ := ⇑Φ.symm with hχ
  have hχd : ∀ u ∈ ball a₀ ε, HasDerivAt χ (ξ (χ u) * (I * deriv A (χ u)))⁻¹ u := by
    intro u hu
    obtain ⟨h1, h2, h3⟩ := hinv u hu
    obtain ⟨-, h4, h5⟩ := hrg _ h1
    refine Φ.hasDerivAt_symm h3 (mul_ne_zero ?_ (mul_ne_zero I_ne_zero h5)) ?_
    · exact Complex.exp_ne_zero _
    · rw [hΦc]; exact hξd _ h4
  have hχ0 : χ a₀ = 0 := by
    have h1 : Φ 0 = a₀ := by rw [hΦc, hξ0]
    rw [hχ, ← h1, Φ.left_inv h0s]
  set Ψ : ℂ → ℂ := fun u => Complex.exp (((θ : ℂ) + χ u) * I) with hΨ
  have hΨd : ∀ u ∈ ball a₀ ε,
      HasDerivAt Ψ (Ψ u * ((ξ (χ u) * (I * deriv A (χ u)))⁻¹ * I)) u := fun u hu =>
    (((hχd u hu).const_add (θ : ℂ)).mul_const I).cexp
  have haε : a₀ ∈ ball a₀ ε := mem_ball_self hε0
  -- points of the disk near `a₀` come from the upper half disk
  set S := (puncDisc : Set ℂ) ∩ ball a₀ ε with hS
  have hSeq : S = ball (0 : ℂ) 1 ∩ ball a₀ ε := by
    ext u
    refine ⟨fun hu => ⟨mem_ball_zero_iff.2 (mem_punc.1 hu.1).1, hu.2⟩, fun hu => ⟨mem_punc.2
      ⟨mem_ball_zero_iff.1 hu.1, fun h0 => ?_⟩, hu.2⟩⟩
    have := mem_ball.1 hu.2
    rw [h0, dist_zero_left, ha0] at this
    linarith
  have hSpre : IsPreconnected S := by
    rw [hSeq]
    exact ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
  have him : ∀ u ∈ S, (χ u).im ≠ 0 := by
    intro u hu h0
    obtain ⟨h1, h2, -⟩ := hinv u hu.2
    have h3 : χ u = ((χ u).re : ℂ) := Complex.ext (by simp) (by simp [h0])
    have h4 : (χ u).re ∈ Ioo (-R) R := by
      have h5 := mem_ball_zero_iff.1 (hrg _ h1).2.1
      exact abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt h5)
    have h6 := hAr _ h4
    rw [← h3] at h6
    have h7 : ‖u‖ = 1 := by
      rw [← h2]; exact h6
    exact (mem_punc.1 hu.1).1.ne h7
  have hχc : ContinuousOn χ S := fun u hu => (hχd u hu.2).continuousAt.continuousWithinAt
  -- one point where the imaginary part is positive
  obtain ⟨u₁, hu₁S, hu₁⟩ : ∃ u ∈ S, 0 < (χ u).im := by
    have h1 : Tendsto (fun t : ℝ => ξ ((t : ℂ) * I)) (𝓝[>] 0) (𝓝 a₀) := by
      have h2 : ContinuousAt ξ 0 := (hξd 0 h0R).continuousAt
      have h3 : Tendsto (fun t : ℝ => (t : ℂ) * I) (𝓝[>] 0) (𝓝 0) := by
        have h4 : Continuous fun t : ℝ => (t : ℂ) * I := Complex.continuous_ofReal.mul continuous_const
        have h5 := h4.tendsto 0
        rw [show ((0 : ℝ) : ℂ) * I = 0 by simp] at h5
        exact h5.mono_left nhdsWithin_le_nhds
      rw [← hξ0]
      exact h2.tendsto.comp h3
    have h4 : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t < min r R ∧ ξ ((t : ℂ) * I) ∈ ball a₀ ε := by
      refine (eventually_mem_nhdsWithin.mono fun t ht => ht).and ?_
      refine Eventually.and ?_ (h1.eventually (ball_mem_nhds a₀ hε0))
      exact mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_min hr hR))
    obtain ⟨t, ht0, htr, htb⟩ := h4.exists
    have hn : ‖(t : ℂ) * I‖ = t := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg ht0.le]
    have hth : (t : ℂ) * I ∈ halfDisk R :=
      mem_halfDisk'.2 ⟨by simpa using ht0, by rw [hn]; exact htr.trans_le (min_le_right _ _)⟩
    have htr' : (t : ℂ) * I ∈ ball (0 : ℂ) r :=
      mem_ball_zero_iff.2 (by rw [hn]; exact htr.trans_le (min_le_left _ _))
    have hmem : ξ ((t : ℂ) * I) ∈ (puncDisc : Set ℂ) := by
      have := hK.J_mem (hm' _ hth)
      rwa [hAe _ hth] at this
    refine ⟨_, ⟨hmem, htb⟩, ?_⟩
    have h5 : χ (ξ ((t : ℂ) * I)) = (t : ℂ) * I := by
      rw [hχ, ← hΦc, Φ.left_inv (hrs htr')]
    rw [h5]
    simpa using ht0
  have hpos : ∀ u ∈ S, 0 < (χ u).im := by
    intro u hu
    by_contra hc
    have h1 : (χ u).im < 0 := lt_of_le_of_ne (not_lt.1 hc) (him u hu)
    have hoc := (hSpre.image _ (Complex.continuous_im.comp_continuousOn hχc)).ordConnected
    obtain ⟨v, hv, hv0⟩ := hoc.out (mem_image_of_mem _ hu) (mem_image_of_mem _ hu₁S)
      ⟨h1.le, hu₁.le⟩
    exact him v hv hv0
  have hEq : EqOn Ψ (psi arc K q) S := by
    intro u hu
    obtain ⟨h1, h2, -⟩ := hinv u hu.2
    have h3 : χ u ∈ halfDisk R :=
      mem_halfDisk'.2 ⟨hpos u hu, mem_ball_zero_iff.1 (hrg _ h1).2.1⟩
    have h4 : J K (arcSide arc θ (χ u) - q) = u := (hAe _ h3).trans h2
    have h5 : F K u = arcSide arc θ (χ u) - q := by
      conv_lhs => rw [← h4]
      exact hK.F_J (hm' _ h3)
    show Complex.exp (((θ : ℂ) + χ u) * I) = J (baseArc arc) (F K u - (arc 0 - q))
    rw [h5, show arcSide arc θ (χ u) - q - (arc 0 - q) =
      F (baseArc arc) (Complex.exp (((θ : ℂ) + χ u) * I)) by rw [arcSide]; ring]
    exact (h.hull.J_F (exp_side_punc (hpos u hu))).symm
  have hΨa : Ψ a₀ = cis θ := by
    show Complex.exp (((θ : ℂ) + χ a₀) * I) = _
    rw [hχ0, add_zero]
    rfl
  refine ⟨θT 0, Ψ, ε, d, R, hε0, hε2, hd, hR, hlim0, hFa,
    fun u hu => (hΨd u hu).differentiableAt.differentiableWithinAt, hEq, hΨa, ?_⟩
  rw [(hΨd a₀ haε).deriv, hχ0, hξ0, hAd0]
  field_simp
  rfl

end Side

end IGBlueprint.PrintedP5

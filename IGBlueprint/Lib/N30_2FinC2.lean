import IGBlueprint.Lib.N30_2FinDefs
import IGBlueprint.Lib.N27_3K1
import IGBlueprint.Lib.N30_2ComponentTest
import QuantumZipper.Proofs.Thm18.LWExcMaxPrin

/-!
# Node 30.2, step C2: uniqueness of the mean in the plane

Let `u` be harmonic off `K`, at most `a` near `K` in the component `C` of `x`, and of growth `o(log)` on the
circles of radius `2^(2^k)`. For `z₀ ∈ K` and a small disc `closedBall z₀ ρ ⊆ O` compare `u` with
`a + δ log (‖z - z₀‖ / ρ)` in `C ∩ ball 0 (2^(2^k)) \ closedBall z₀ ρ`: this barrier is at least `a` there, so
`u ≤ a + δ log (‖x - z₀‖ / ρ)`, and `δ → 0`. No distinction between bounded and unbounded components is needed.
The difference of the two means vanishes off `K`, and `K` is too thin to carry a distribution in `H^{-1/8}`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric
open scoped ENNReal

namespace IGBlueprint.Lib.N30_2FinC2
open IGBlueprint IGBlueprint.Lib.N30_2Fin

/-- The value of the barrier on the circle of radius `2^(2^k)`. -/
theorem log_lower {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) {z₀ : ℂ} {k : ℕ} (hk : 1 ≤ k)
    (hz₀ : 2 * ‖z₀‖ ≤ 2 ^ (2 ^ k)) {z : ℂ} (hz : ‖z‖ = 2 ^ (2 ^ k)) :
    (2 : ℝ) ^ k / 4 ≤ Real.log (‖z - z₀‖ / ρ) := by
  set R : ℝ := 2 ^ (2 ^ k) with hR
  have hR0 : 0 < R := by positivity
  have h1 : R / 2 ≤ ‖z - z₀‖ := by
    have := norm_sub_norm_le z z₀
    linarith
  have h2 : R / 2 ≤ ‖z - z₀‖ / ρ := by
    rw [le_div_iff₀ hρ]
    nlinarith
  have h3 : Real.log (R / 2) ≤ Real.log (‖z - z₀‖ / ρ) := Real.log_le_log (by positivity) h2
  have h4 : Real.log (R / 2) = 2 ^ k * Real.log 2 - Real.log 2 := by
    rw [Real.log_div hR0.ne' two_ne_zero, hR, Real.log_pow]
    push_cast
    ring
  have h5 : (2 : ℝ) ≤ 2 ^ k := by
    calc (2 : ℝ) = 2 ^ 1 := (pow_one _).symm
      _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
  nlinarith [Real.log_two_gt_d9]

/-- **Maximum principle with the logarithm as barrier.** -/
theorem le_of_near {K : Set ℂ} (hK : IsClosed K) {z₀ : ℂ} (hz₀ : z₀ ∈ K) {u : ℂ → ℝ}
    (hu : Harmonic Kᶜ u) {x : ℂ} (hx : x ∈ Kᶜ) {a : ℝ} {O : Set ℂ} (hO : IsOpen O) (hKO : K ⊆ O)
    (hn : ∀ z ∈ connectedComponentIn Kᶜ x ∩ O, u z ≤ a) (ha : 0 ≤ a)
    (hfar : ∀ ε > 0, ∀ᶠ k : ℕ in atTop, ∀ z ∈ sphere (0 : ℂ) (2 ^ (2 ^ k)), z ∈ Kᶜ → u z ≤ ε * 2 ^ k) :
    u x ≤ a := by
  set C := connectedComponentIn Kᶜ x with hC
  have hCo : IsOpen C := hK.isOpen_compl.connectedComponentIn
  have hxC : x ∈ C := mem_connectedComponentIn hx
  have hCK : C ⊆ Kᶜ := connectedComponentIn_subset _ _
  have hCcl : ∀ z ∈ closure C, z ∉ K → z ∈ C := by
    intro z hz hzK
    by_contra h
    have ho := N30_2ComponentTest.isOpen_diff_connectedComponentIn hK.isOpen_compl x
    obtain ⟨y, hy, hy'⟩ := mem_closure_iff.1 hz _ ho ⟨hzK, h⟩
    exact hy.2 hy'
  by_cases hxO : x ∈ O
  · exact hn x ⟨hxC, hxO⟩
  obtain ⟨ρ₀, hρ₀, hρ₀O⟩ := Metric.isOpen_iff.1 hO z₀ (hKO hz₀)
  set ρ := min (ρ₀ / 2) 1 with hρdef
  have hρ : 0 < ρ := by positivity
  have hρ1 : ρ ≤ 1 := min_le_right _ _
  have hρO : closedBall z₀ ρ ⊆ O := (closedBall_subset_ball
    ((min_le_left _ _).trans_lt (half_lt_self hρ₀))).trans hρ₀O
  have hxρ : ρ < ‖x - z₀‖ := by
    by_contra! h
    exact hxO (hρO (by rwa [mem_closedBall, dist_eq_norm]))
  let b : ℂ → ℝ := fun z => Real.log (‖z - z₀‖ / ρ)
  have hbh : ∀ z, z ≠ z₀ → InnerProductSpace.HarmonicAt b z := by
    intro z hz
    have hρc : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.ne'
    have h1 : AnalyticAt ℂ (fun w : ℂ => (w - z₀) / (ρ : ℂ)) z := by fun_prop (disch := assumption)
    have h2 := h1.harmonicAt_log_norm (div_ne_zero (sub_ne_zero.2 hz) hρc)
    have h3 : b = fun w : ℂ => Real.log ‖(w - z₀) / (ρ : ℂ)‖ := by
      funext w
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hρ.le]
    rwa [h3]
  have hb0 : ∀ z, ρ ≤ ‖z - z₀‖ → 0 ≤ b z := fun z hz =>
    Real.log_nonneg ((one_le_div hρ).2 hz)
  have key : ∀ δ > 0, u x ≤ a + δ * b x := by
    intro δ hδ
    have e1 : ∀ᶠ k : ℕ in atTop, 2 * ‖z₀‖ + ‖x‖ + 1 ≤ (2 : ℝ) ^ (2 ^ k) := by
      have h : Tendsto (fun k : ℕ => (2 : ℝ) ^ (2 ^ k)) atTop atTop :=
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).comp
          (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
      exact h.eventually_ge_atTop _
    obtain ⟨k, hk1, hk2, hk3⟩ := (e1.and ((hfar (δ / 4) (by positivity)).and
      (eventually_ge_atTop 1))).exists
    set R : ℝ := 2 ^ (2 ^ k) with hR
    have hnx := norm_nonneg x
    have hnz := norm_nonneg z₀
    let U : Set ℂ := (C ∩ ball 0 R) \ closedBall z₀ ρ
    have hUo : IsOpen U := (hCo.inter isOpen_ball).sdiff isClosed_closedBall
    have hUρ : ∀ z ∈ U, ρ < ‖z - z₀‖ := fun z hz => by
      have := hz.2
      rwa [mem_closedBall, dist_eq_norm, not_le] at this
    let f : ℂ → ℝ := fun z => u z - (a + δ * b z)
    have hfh : ∀ z ∈ C, z ≠ z₀ → InnerProductSpace.HarmonicAt f z := by
      intro z hz hz'
      exact (hu z (hCK hz)).sub ((InnerProductSpace.harmonicAt_const a).add ((hbh z hz').const_smul (c := δ)))
    have hUz : ∀ z ∈ C, z ≠ z₀ := fun z hz h => hCK hz (h ▸ hz₀)
    have hfr : ∀ z ∈ frontier U, ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ y ∈ U, dist y z < η → f y ≤ ε := by
      intro z hz ε hε
      rw [hUo.frontier_eq] at hz
      suffices h : ∀ᶠ y in 𝓝 z, y ∈ U → f y ≤ ε by
        obtain ⟨η, hη, h⟩ := Metric.eventually_nhds_iff.1 h
        exact ⟨η, hη, fun y hy hd => h hd hy⟩
      by_cases hzK : z ∈ K
      · filter_upwards [hO.mem_nhds (hKO hzK)] with y hyO hyU
        have h1 := hn y ⟨hyU.1.1, hyO⟩
        have h2 := mul_nonneg hδ.le (hb0 y (hUρ y hyU).le)
        show u y - (a + δ * b y) ≤ ε
        linarith
      · have hzC : z ∈ C := hCcl z (closure_mono (fun y hy => hy.1.1) hz.1) hzK
        have hzR : ‖z‖ ≤ R := by
          have : z ∈ closedBall (0 : ℂ) R :=
            closure_minimal (fun y hy => ball_subset_closedBall hy.1.2) isClosed_closedBall hz.1
          exact mem_closedBall_zero_iff.1 this
        have hzρ : ρ ≤ ‖z - z₀‖ :=
          closure_minimal (s := U) (t := {y | ρ ≤ ‖y - z₀‖}) (fun y hy => (hUρ y hy).le)
            (isClosed_le continuous_const (by fun_prop)) hz.1
        have hfz : f z ≤ 0 := by
          show u z - (a + δ * b z) ≤ 0
          rcases hzR.lt_or_eq with hlt | heq
          · have hzb : z ∈ closedBall z₀ ρ := by
              by_contra h
              exact hz.2 ⟨⟨hzC, mem_ball_zero_iff.2 hlt⟩, h⟩
            have h1 := hn z ⟨hzC, hρO hzb⟩
            have h2 := mul_nonneg hδ.le (hb0 z hzρ)
            linarith
          · have h1 := hk2 z (mem_sphere_zero_iff_norm.2 heq) hzK
            have h2 : (2 : ℝ) ^ k / 4 ≤ b z := log_lower hρ hρ1 hk3 (by linarith) heq
            have h3 := mul_le_mul_of_nonneg_left h2 hδ.le
            nlinarith
        have hcont : ContinuousAt f z := (hfh z hzC (hUz z hzC)).1.continuousAt
        filter_upwards [hcont.eventually_lt_const (hfz.trans_lt hε)] with y hy _ using hy.le
    have hle := QuantumZipper.Thm18Asm.LWFar.lwExc_harm_le_zero hUo
      (fun z hz => hfh z hz.1.1 (hUz z hz.1.1)) hfr
      (fun ε _ => ⟨R, fun y hy hyR => absurd (mem_ball_zero_iff.1 hy.1.2) (not_lt.2 hyR)⟩) x
      ⟨⟨hxC, mem_ball_zero_iff.2 (by linarith)⟩, by
        rw [mem_closedBall, dist_eq_norm, not_le]; exact hxρ⟩
    have hle' : u x - (a + δ * b x) ≤ 0 := hle
    linarith
  have ht : Tendsto (fun δ : ℝ => a + δ * b x) (𝓝[>] 0) (𝓝 a) := by
    have h : Tendsto (fun δ : ℝ => a + δ * b x) (𝓝 0) (𝓝 (a + 0 * b x)) := by
      exact (continuous_const.add (continuous_id.mul continuous_const)).tendsto _
    rw [zero_mul, add_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto ht (by filter_upwards [self_mem_nhdsWithin] with δ hδ using key δ hδ)

/-- A distribution which is locally in `H^{-1/8}` and vanishes off a thin compact set is zero. -/
theorem eq_of_off {ζ : ℕ → PlaneTest} (hζ : ∀ k : ℕ, EqOn (ζ k) 1 (closedBall 0 k)) {K : Set ℂ}
    {M₁ M₂ : PlaneField} (hK : IsClosed K) (hd : dimH K < ENNReal.ofReal (7/4 : ℝ))
    (h₁ : ∀ k, InteractingSLE.Sobolev.negSobolevSq (1/8) M₁ (ζ k) < ⊤)
    (h₂ : ∀ k, InteractingSLE.Sobolev.negSobolevSq (1/8) M₂ (ζ k) < ⊤)
    (h : ∀ φ : PlaneTest, Disjoint (tsupport φ) K → M₁ φ = M₂ φ) : M₁ = M₂ := by
  refine sub_eq_zero.1 (InteractingSLE.Sobolev.eq_zero_of_cutoff_bound_of_dimH_lt (ε := 1/8)
    (by norm_num) (by norm_num) (E := K) ?_ ?_ (fun φ => ?_) fun φ hφ => ?_)
  · rw [hK.closure_eq]; exact inter_subset_left
  · intro L _ _
    refine (dimH_mono inter_subset_left).trans_lt ?_
    convert hd using 2; norm_num
  · obtain ⟨r, hr⟩ := φ.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : ℂ)
    obtain ⟨k, hk⟩ := exists_nat_ge r
    exact ⟨ζ k, (hζ k).mono (hr.trans (closedBall_subset_closedBall hk)),
      InteractingSLE.Sobolev.negSobolevSq_sub_lt_top (h₁ k) (h₂ k)⟩
  · show M₁ φ - M₂ φ = 0
    rw [h φ hφ, sub_self]

/-- **Uniqueness in the plane** (step C2 of node 30.2). -/
theorem plane_unique : PlaneUnique := by
  intro ζ hζ K M₁ M₂ hK ⟨z₀, hz₀⟩ hd h₁ h₂ hnear
  have hKc := hK.isClosed
  have hKo := hKc.isOpen_compl
  have hKU : Kᶜ ⊆ points (⊤ : Window) := fun _ _ => trivial
  obtain ⟨g₁, hg₁, hr₁⟩ := h₁.harm
  obtain ⟨g₂, hg₂, hr₂⟩ := h₂.harm
  have hv₁ : ∀ z ∈ Kᶜ, hvalue M₁ z = g₁ z := fun z hz => N26_2.hvalue_eq hKo hKU hg₁ hr₁ hz
  have hv₂ : ∀ z ∈ Kᶜ, hvalue M₂ z = g₂ z := fun z hz => N26_2.hvalue_eq hKo hKU hg₂ hr₂ hz
  have hv : ∀ z ∈ Kᶜ, hvalue (M₁ - M₂) z = g₁ z - g₂ z := fun z hz =>
    N27_3K1.hvalue_sub hKo hKU hg₁ hg₂ hr₁ hr₂ hz
  have hfar : ∀ ε > 0, ∀ᶠ k : ℕ in atTop, ∀ z ∈ sphere (0 : ℂ) (2 ^ (2 ^ k)), z ∈ Kᶜ →
      |g₁ z - g₂ z| ≤ ε * 2 ^ k := by
    intro ε hε
    filter_upwards [h₁.far (ε / 2) (half_pos hε), h₂.far (ε / 2) (half_pos hε)] with k e1 e2 z hz hzK
    have f1 := e1 z hz
    have f2 := e2 z hz
    rw [hv₁ z hzK] at f1
    rw [hv₂ z hzK] at f2
    calc |g₁ z - g₂ z| ≤ |g₁ z| + |g₂ z| := abs_sub _ _
      _ ≤ ε * 2 ^ k := by linarith
  have hsmall : ∀ x ∈ Kᶜ, ∀ a > 0, |g₁ x - g₂ x| ≤ a := by
    intro x hx a ha
    obtain ⟨O, hO, hKO, hn⟩ := hnear x hx a ha
    have hn' : ∀ z ∈ connectedComponentIn Kᶜ x ∩ O, |g₁ z - g₂ z| ≤ a := fun z hz => by
      rw [← hv z (connectedComponentIn_subset _ _ hz.1)]; exact hn z hz
    refine abs_le'.2 ⟨?_, ?_⟩
    · exact le_of_near hKc hz₀ (u := fun z => g₁ z - g₂ z) (fun z hz => (hg₁ z hz).sub (hg₂ z hz)) hx hO hKO
        (fun z hz => (le_abs_self _).trans (hn' z hz)) ha.le fun ε hε => by
          filter_upwards [hfar ε hε] with k h z hz hzK using (le_abs_self _).trans (h z hz hzK)
    · rw [neg_sub]
      exact le_of_near hKc hz₀ (u := fun z => g₂ z - g₁ z) (fun z hz => (hg₂ z hz).sub (hg₁ z hz)) hx hO hKO
        (fun z hz => (le_abs_self _).trans ((abs_sub_comm _ _).trans_le (hn' z hz))) ha.le fun ε hε => by
          filter_upwards [hfar ε hε] with k h z hz hzK using
            (le_abs_self _).trans ((abs_sub_comm _ _).trans_le (h z hz hzK))
  have heq : ∀ x ∈ Kᶜ, g₁ x = g₂ x := fun x hx => by
    refine sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm (le_of_forall_pos_le_add fun a ha => ?_) (abs_nonneg _)))
    rw [zero_add]; exact hsmall x hx a ha
  refine eq_of_off hζ hKc hd h₁.reg h₂.reg fun φ hφ => ?_
  have hsub : tsupport φ ⊆ Kᶜ := subset_compl_iff_disjoint_right.2 hφ
  rw [hr₁ φ hsub, hr₂ φ hsub]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  beta_reduce
  by_cases hz : z ∈ tsupport φ
  · rw [heq z (hsub hz)]
  · rw [image_eq_zero_of_notMem_tsupport hz, mul_zero, mul_zero]

end IGBlueprint.Lib.N30_2FinC2

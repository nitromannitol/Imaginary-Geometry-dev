import IGBlueprint.Lib.N80_2FinMeanB

/-!
# Node 80.2: `pieceMean`, part 3: the mean of the field in the disk

The proofs are those of the other group (`80.2/P25_pieceMean.lean`), with their names; what the four files repeat stands once, in `N80_2FinDefs`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Root802

open QuantumZipper LQGMetric SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal
  IGBlueprint.Lib.N76_1CircleRead IGBlueprint.Lib.N76_1CircleIndex IGBlueprint.Lib.N76_1ZeroWidth
  IGBlueprint.Lib.N76_1CoupledProbe IGBlueprint.Lib.N76_1CirclePatch IGBlueprint.Lib.N76_1PushedTest
  IGBlueprint.Lib.N76_1TargetSmooth IGBlueprint.Lib.N76_1SourceMixture IGBlueprint.Lib.N76_1TargetDensity
  IGBlueprint.Lib.N76_1BumpScale IGBlueprint.Lib.N76_1Fin

-- the curve space keeps only the topology of its metric, as elsewhere in the library
attribute [-instance] curveTopology

section MeanMain
open IGBlueprint.Lib.N79_2

/-! ### The regular part of the mean -/

lemma regular_spec (p : PairParameters) {J : AnnularCut} (hJ : J.marked) :
    AnnularCut.harmonicCylinder p J (J.regularMean p) ∧
    ∀ y ∈ Ioo 0 (2 * π), y - 2 * π * (⌊y / (2 * π)⌋ : ℤ) ∉ J.rightBank.changes →
      Tendsto (J.regularMean p) (𝓝[strip J.modulus] ((J.modulus:ℂ) + y * Complex.I))
        (𝓝 (AnnularCut.rightHeight p J y + AnnularCut.γ p * y)) := by
  have hm : 0 < J.modulus := hJ.2.2.2.1
  obtain ⟨hdd, hdn, hld, hle, hl0, hec, hem, he0, heI, het⟩ := edge_facts J hJ
  have hiff (u : ℂ → ℝ) : AnnularCut.harmonicCylinder p J u ↔
      IsCylinder J.modulus p.r J.driver J.force (-π * chi p.q / 2) (-lam p.q) (lam p.q - p.r)
        J.rightBank u := by
    have hd (z : ℂ) : deck 1 z = z + (2 * π : ℝ) * Complex.I := by simp [deck, fullTurn]
    unfold AnnularCut.harmonicCylinder IsCylinder Harmonic
    simp only [hd]
    rfl
  have hex : ∃ u, AnnularCut.harmonicCylinder p J u := by
    obtain ⟨u, hu⟩ := exists_isCylinder hm p.r J.driver J.force (-π * chi p.q / 2)
      (-lam p.q) (lam p.q - p.r) J.outer.jumps hec hem.injective
    exact ⟨u, (hiff u).2 hu⟩
  have hreg : AnnularCut.harmonicCylinder p J (J.regularMean p) := Classical.epsilon_spec hex
  refine ⟨hreg, fun y _ hy => ?_⟩
  set v := J.regularMean p with hv
  obtain ⟨hvh, hvp, ⟨C, hvC⟩, hvl, hvr⟩ := (hiff v).1 hreg
  have hC0 : 0 ≤ C := by
    have h := hvC ((J.modulus / 2 : ℝ) : ℂ)
      (show ((J.modulus / 2 : ℝ) : ℂ).re ∈ Ioo 0 J.modulus by
        rw [Complex.ofReal_re]; exact ⟨by linarith, by linarith⟩)
    exact (abs_nonneg _).trans h
  set fL : ℝ → ℝ := fun y => leftData p.r J.driver J.force (-π * chi p.q / 2) (-lam p.q)
    (lam p.q - p.r) y + p.r / (2 * π) * y with hfL
  set fR : ℝ → ℝ := fun y => rightData p.r J.rightBank.value y + p.r / (2 * π) * y with hfR
  set cl : ℝ → ℝ := fun t => max (-C) (min C t) with hcl
  have hclc : Continuous cl := continuous_const.max (continuous_const.min continuous_id)
  have hclb (t : ℝ) : |cl t| ≤ C :=
    abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hclid (t : ℝ) (ht : |t| ≤ C) : cl t = t := by
    obtain ⟨h1, h2⟩ := abs_le.1 ht
    simp only [hcl]
    rw [min_eq_right h2, max_eq_right h1]
  have hbm : Measurable J.rightBank.value := by
    refine Measurable.ite measurableSet_Ioo ?_ measurable_const
    exact (measurable_jumpSteps J.outer.jumps).comp hec.measurable
  have hfLm : Measurable fL :=
    (measurable_leftData _ _ _ _ _ _).add (measurable_id.const_mul _)
  have hfRm : Measurable fR := (measurable_rightData _ hbm).add (measurable_id.const_mul _)
  set gL : ℝ → ℝ := fun y => cl (fL y) with hgL
  set gR : ℝ → ℝ := fun y => cl (fR y) with hgR
  have hpL : Function.Periodic gL (2 * π) := fun y => by
    exact congrArg cl (leftData_periodic p.r J.driver J.force (-π * chi p.q / 2) (-lam p.q)
      (lam p.q - p.r) y)
  have hpR : Function.Periodic gR (2 * π) := fun y => by
    exact congrArg cl (rightData_periodic p.r J.rightBank.value y)
  obtain ⟨u, huh, hup, huC, hul, hur⟩ := strip2 hm (hclc.measurable.comp hfLm)
    (hclc.measurable.comp hfRm) (fun s => hclb _) (fun s => hclb _) hpL hpR
  set E : Set ℝ := (range fun j : ℤ => J.driver + 2 * π * j) ∪
    (range fun j : ℤ => J.force + 2 * π * j) ∪
    ⋃ n : ℤ, (fun c : ℝ => c + 2 * π * n) '' (J.rightBank.changes : Set ℝ) with hE
  have hEc : E.Countable :=
    ((countable_range _).union (countable_range _)).union
      (countable_iUnion fun _ => J.rightBank.changes.countable_toSet.image _)
  have hl (y : ℝ) (hy : y ∉ E) :
      ∀ j : ℤ, y ≠ J.driver + 2 * π * j ∧ y ≠ J.force + 2 * π * j :=
    fun j => ⟨fun h => hy (Or.inl (Or.inl ⟨j, h.symm⟩)), fun h => hy (Or.inl (Or.inr ⟨j, h.symm⟩))⟩
  have hr (y : ℝ) (hy : y ∉ E) : y - 2 * π * (⌊y / (2 * π)⌋ : ℤ) ∉ J.rightBank.changes :=
    fun h => hy (Or.inr (mem_iUnion.2 ⟨⌊y / (2 * π)⌋, _, h, by ring⟩))
  have h0 : (0 : ℝ) ∈ (J.rightBank.changes : Set ℝ) := Finset.mem_insert_self _ _
  have hbc : ∀ w ∈ Ioo (0 : ℝ) (2 * π), w ∉ (J.rightBank.changes : Set ℝ) →
      ContinuousAt J.rightBank.value w := by
    intro w hw hn
    have h := eventually_readSteps (b := jumpSteps J.outer.jumps) (e := J.edgeAngle)
      (T := 2 * π) (valid_of_jumps _) hec.continuousOn hem.injective.injOn hw hn
    exact continuousAt_const.congr (h.mono fun z hz => hz.symm)
  -- the data are bounded where they are continuous
  have hbdL (y : ℝ) (hy : ∀ j : ℤ, y ≠ J.driver + 2 * π * j ∧ y ≠ J.force + 2 * π * j) :
      |fL y| ≤ C := by
    have h := hvl y hy
    refine le_of_tendsto h.abs ?_
    filter_upwards [Ioo_mem_nhdsGT hm] with x hx
    exact hvC _ (by simpa using hx)
  have hbdR (y : ℝ) (hy : y - 2 * π * (⌊y / (2 * π)⌋ : ℤ) ∉ J.rightBank.changes) :
      |fR y| ≤ C := by
    have h := hvr y hy
    refine le_of_tendsto h.abs ?_
    filter_upwards [Ioo_mem_nhdsLT hm] with x hx
    exact hvC _ (by simpa using hx)
  have hcL (y : ℝ) (hy : ∀ j : ℤ, y ≠ J.driver + 2 * π * j ∧ y ≠ J.force + 2 * π * j) :
      ContinuousAt gL y := hclc.continuousAt.comp (continuousAt_leftData hy)
  have hcR (y : ℝ) (hy : y - 2 * π * (⌊y / (2 * π)⌋ : ℤ) ∉ J.rightBank.changes) :
      ContinuousAt gR y :=
    hclc.continuousAt.comp (continuousAt_rightData (S := (J.rightBank.changes : Set ℝ)) h0 hbc hy)
  have h := eq_zero_of_zero_limits hm (d := v - u) (C := C + C) (E := E)
    (fun z hz => (hvh z hz).sub (huh z hz))
    (fun z hz => by simp only [Pi.sub_apply, hvp z hz, hup z])
    (fun z hz => (abs_sub _ _).trans (add_le_add (hvC z hz) (huC z hz))) hEc
    (fun y hy => by
      have h1 := hul y (hcL y (hl y hy))
      rw [show (cl ∘ fL) y = fL y from hclid _ (hbdL y (hl y hy))] at h1
      have h := (hvl y (hl y hy)).sub h1
      change Tendsto _ _ (𝓝 (fL y - fL y)) at h
      rwa [sub_self] at h)
    (fun y hy => by
      have h1 : Tendsto (fun x : ℝ => u (x + y * Complex.I)) (𝓝[<] J.modulus) (𝓝 (gR y)) := by
        refine (hur y (hcR y (hr y hy))).comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
        · have hc : Continuous fun x : ℝ => (x:ℂ) + y * Complex.I := by fun_prop
          exact (hc.tendsto J.modulus).mono_left nhdsWithin_le_nhds
        · filter_upwards [Ioo_mem_nhdsLT hm] with x hx
          show ((x:ℂ) + y * Complex.I).re ∈ Ioo 0 J.modulus
          simpa using hx
      rw [show gR y = fR y from hclid _ (hbdR y (hr y hy))] at h1
      have h := (hvr y (hr y hy)).sub h1
      change Tendsto _ _ (𝓝 (fR y - fR y)) at h
      rwa [sub_self] at h)
  have hu := hur y (hcR y hy)
  rw [show (cl ∘ fR) y = fR y from hclid _ (hbdR y hy)] at hu
  refine hu.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  have := h w hw
  simp only [Pi.sub_apply] at this
  linarith

/-! ### The harmonic function of the disk -/

/-- The angle in `(0, 2π]` of a point of the circle. -/
def argT (ζ : ℂ) : ℝ := π + Complex.arg (-ζ)

lemma argT_cis {y : ℝ} (hy : y ∈ Ioo 0 (2 * π)) :
    argT (cis y) = y ∧ ContinuousAt argT (cis y) := by
  have h1 : -cis y = Complex.exp (((y - π : ℝ) : ℂ) * Complex.I) := by
    unfold cis
    rw [show (((y - π : ℝ) : ℂ) * Complex.I) = (y:ℂ) * Complex.I - (π:ℂ) * Complex.I by
      push_cast; ring, Complex.exp_sub, Complex.exp_pi_mul_I]
    ring
  have h2 : Complex.arg (-cis y) = y - π := by
    rw [h1, Complex.arg_exp_mul_I, toIocMod_eq_self]
    exact ⟨by linarith [hy.1], by linarith [hy.2, Real.pi_pos]⟩
  refine ⟨by unfold argT; rw [h2]; ring, ?_⟩
  have h3 : -cis y ∈ Complex.slitPlane := by
    refine Complex.mem_slitPlane_iff_arg.2 ⟨?_, ?_⟩
    · rw [h2]; intro h; linarith [hy.2]
    · rw [h1]; exact Complex.exp_ne_zero _
  exact continuousAt_const.add
    (ContinuousAt.comp (g := Complex.arg) (Complex.continuousAt_arg h3) continuousAt_id.neg)

lemma disk_data (p : PairParameters) {J : AnnularCut} :
    ∃ G : ℂ → ℝ, Measurable G ∧ (∃ C, ∀ ζ, |G ζ| ≤ C) ∧
      ∀ y ∈ Ioo 0 fullTurn, y ∉ J.outer.boundary.changes →
        ContinuousAt G (cis y) ∧ G (cis y) = J.outer.boundary.value y + AnnularCut.γ p * y := by
  have hb : J.outer.boundary.value = (jumpSteps J.outer.jumps).value := rfl
  have hargm : Measurable argT :=
    measurable_const.add (Complex.measurable_arg.comp measurable_neg)
  have hargb (ζ : ℂ) : |argT ζ| ≤ 2 * π := by
    have h1 := Complex.neg_pi_lt_arg (-ζ)
    have h2 := Complex.arg_le_pi (-ζ)
    rw [abs_le]; unfold argT
    exact ⟨by linarith [Real.pi_pos], by linarith⟩
  refine ⟨fun ζ => J.outer.boundary.value (argT ζ) + AnnularCut.γ p * argT ζ, ?_, ?_, ?_⟩
  · rw [hb]
    exact ((measurable_jumpSteps _).comp hargm).add (hargm.const_mul _)
  · refine ⟨(J.outer.jumps.map fun m => |m.2|).sum + |AnnularCut.γ p| * (2 * π), fun ζ => ?_⟩
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [hb]; exact abs_jumpSteps_le _ _
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hargb ζ) (abs_nonneg _)
  · intro y hy hn
    have hy' : y ∈ Ioo 0 (2 * π) := hy
    obtain ⟨h1, h2⟩ := argT_cis hy'
    refine ⟨?_, by simp only [h1]⟩
    have h3 : ∀ m ∈ J.outer.jumps, m.1 ≠ y := by
      intro m hm h
      refine hn ?_
      show y ∈ (J.outer.jumps.map Prod.fst).toFinset
      exact List.mem_toFinset.2 (List.mem_map.2 ⟨m, hm, h⟩)
    have h4 : ContinuousAt J.outer.boundary.value y := by
      rw [hb]
      exact continuousAt_const.congr
        ((eventually_jumpSum J.outer.jumps h3).mono fun z hz => hz.symm)
    have h5 : ContinuousAt J.outer.boundary.value (argT (cis y)) := by rw [h1]; exact h4
    exact (ContinuousAt.comp (g := J.outer.boundary.value) h5 h2).add (h2.const_mul _)

lemma norm_cis_ray (t θ : ℝ) :
    ‖Complex.exp ((t:ℂ) + θ * Complex.I)‖ = Real.exp t := by
  rw [Complex.norm_exp]; simp

lemma ray_tendsto (θ : ℝ) :
    Tendsto (fun t : ℝ => Complex.exp ((t:ℂ) + θ * Complex.I)) (𝓝[<] 0) (𝓝[D] (cis θ)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have hc : Continuous fun t : ℝ => Complex.exp ((t:ℂ) + θ * Complex.I) := by fun_prop
    have h := hc.tendsto 0
    simp only [Complex.ofReal_zero, zero_add] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht
    show Complex.exp ((t:ℂ) + θ * Complex.I) ∈ Metric.ball (0:ℂ) 1
    rw [mem_ball_zero_iff, norm_cis_ray, Real.exp_lt_one_iff]
    exact ht

/-- Almost every angle of one turn is a point of continuity of the disk data. -/
lemma ae_good (M : OuterObservation) :
    ∀ᵐ θ : ℝ, θ ∈ uIoc 0 (2 * π) → θ ∈ Ioo 0 fullTurn ∧ θ ∉ M.boundary.changes := by
  have h1 : ∀ᵐ θ : ℝ, θ ∉ (M.boundary.changes : Set ℝ) :=
    M.boundary.changes.countable_toSet.ae_notMem _
  have h2 : ∀ᵐ θ : ℝ, θ ∉ ({2 * π} : Set ℝ) := (countable_singleton _).ae_notMem _
  filter_upwards [h1, h2] with θ a b hθ
  rw [uIoc_of_le (by positivity)] at hθ
  exact ⟨⟨hθ.1, lt_of_le_of_ne hθ.2 b⟩, a⟩

lemma diskMean_eq (p : PairParameters) {J : AnnularCut} {G : ℂ → ℝ} (hG : Measurable G)
    {C : ℝ} (hC : ∀ ζ, |G ζ| ≤ C)
    (hGs : ∀ y ∈ Ioo 0 fullTurn, y ∉ J.outer.boundary.changes →
      ContinuousAt G (cis y) ∧ G (cis y) = J.outer.boundary.value y + AnnularCut.γ p * y) :
    J.outer.diskMean p 0 = (2 * π)⁻¹ * ∫ θ in (0:ℝ)..2 * π, G (cis θ) := by
  set Pr : (ℂ → ℝ) → Prop := fun h =>
    Harmonic D h ∧ (∃ L, ∀ z ∈ D, |h z| ≤ L) ∧
      ∀ y ∈ Ioo 0 fullTurn, y ∉ J.outer.boundary.changes → Tendsto h (𝓝[D] (cis y))
        (𝓝 (J.outer.boundary.value y + AnnularCut.γ p * y)) with hPr
  have hex : ∃ h, Pr h := by
    obtain ⟨h, hh, hb, hl⟩ := disk_dirichlet hG hC
    refine ⟨h, hh, ⟨C, hb⟩, fun y hy hn => ?_⟩
    have hs : cis y ∈ sphere (0:ℂ) 1 := by
      rw [mem_sphere_zero_iff_norm]; exact Complex.norm_exp_ofReal_mul_I y
    have := hl (cis y) hs (hGs y hy hn).1.continuousWithinAt
    rwa [(hGs y hy hn).2] at this
  have hspec : Pr (J.outer.diskMean p) := Classical.epsilon_spec hex
  obtain ⟨hh, ⟨L, hL⟩, hl⟩ := hspec
  set h := J.outer.diskMean p with hhdef
  have h1 (t : ℝ) (ht : t < 0) :
      ∫ θ in (0:ℝ)..2 * π, h (Complex.exp ((t:ℂ) + θ * Complex.I)) = 2 * π * h 0 := by
    have hr : |Real.exp t| = Real.exp t := abs_of_pos (Real.exp_pos _)
    have h2 := InnerProductSpace.HarmonicOnNhd.circleAverage_eq (f := h) (c := 0)
      (R := Real.exp t) (by
        rw [hr]
        exact fun z hz => hh z (closedBall_subset_ball (Real.exp_lt_one_iff.2 ht) hz))
    rw [Real.circleAverage_def, smul_eq_mul] at h2
    have h3 : ∫ θ in (0:ℝ)..2 * π, h (circleMap 0 (Real.exp t) θ) =
        ∫ θ in (0:ℝ)..2 * π, h (Complex.exp ((t:ℂ) + θ * Complex.I)) := by
      refine intervalIntegral.integral_congr fun θ _ => ?_
      simp only [circleMap, zero_add, Complex.ofReal_exp, Complex.exp_add]
    rw [h3] at h2
    rw [← h2, mul_inv_cancel_left₀ (by positivity : (2 * π : ℝ) ≠ 0)]
  have h4 : Tendsto (fun t : ℝ => ∫ θ in (0:ℝ)..2 * π, h (Complex.exp ((t:ℂ) + θ * Complex.I)))
      (𝓝[<] 0) (𝓝 (∫ θ in (0:ℝ)..2 * π, G (cis θ))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => L)
      ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have hc : Continuous fun θ : ℝ => h (Complex.exp ((t:ℂ) + θ * Complex.I)) := by
        have hg : Continuous fun θ : ℝ => Complex.exp ((t:ℂ) + θ * Complex.I) := by fun_prop
        refine continuous_iff_continuousAt.2 fun θ => ?_
        have hmem : Complex.exp ((t:ℂ) + θ * Complex.I) ∈ D := by
          show _ ∈ Metric.ball (0:ℂ) 1
          rw [mem_ball_zero_iff, norm_cis_ray, Real.exp_lt_one_iff]; exact ht
        exact ContinuousAt.comp (g := h) (hh _ hmem).1.continuousAt hg.continuousAt
      exact hc.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with t ht
      refine Eventually.of_forall fun θ _ => ?_
      refine hL _ ?_
      show _ ∈ Metric.ball (0:ℂ) 1
      rw [mem_ball_zero_iff, norm_cis_ray, Real.exp_lt_one_iff]; exact ht
    · filter_upwards [ae_good J.outer] with θ hθ hm
      obtain ⟨a, b⟩ := hθ hm
      rw [(hGs θ a b).2]
      exact (hl θ a b).comp (ray_tendsto θ)
  have h5 : Tendsto (fun t : ℝ => ∫ θ in (0:ℝ)..2 * π, h (Complex.exp ((t:ℂ) + θ * Complex.I)))
      (𝓝[<] 0) (𝓝 (2 * π * h 0)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (h1 t ht).symm
  have h6 := tendsto_nhds_unique h5 h4
  rw [← h6, inv_mul_cancel_left₀ (by positivity : (2 * π : ℝ) ≠ 0)]

/-! ### Assembly -/

/-- A function of period `2 π I` on the strip has all the integer periods. -/
lemma per_int {m : ℝ} {f : ℂ → ℝ}
    (h : ∀ w ∈ strip m, f (w + ((2 * π : ℝ) : ℂ) * Complex.I) = f w) {w : ℂ} (hw : w ∈ strip m)
    (j : ℤ) : f (w + ((2 * π * j : ℝ) : ℂ) * Complex.I) = f w := by
  have hp : Function.Periodic (fun t : ℝ => f (w + (t:ℂ) * Complex.I)) (2 * π) := by
    intro t
    have := h _ (strip_shift hw t)
    try simp only
    rw [show w + ((t + 2 * π : ℝ) : ℂ) * Complex.I =
      w + (t:ℂ) * Complex.I + ((2 * π : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact this
  have := (hp.int_mul j) 0
  simp only [zero_add, Complex.ofReal_zero, zero_mul, add_zero] at this
  rw [mul_comm (2 * π)]
  exact this

/-- The physical mean read in the disk coordinate. -/
lemma mean_data (p : PairParameters) {J : AnnularCut} (hJ : J.marked) :
    ∃ (M : ℂ → ℝ),
      (∀ w ∈ strip J.modulus, J.physicalMean p (localCoord J.outer.diskChart (J.diskLog w)) = M w) ∧
      (∀ w, M w = J.regularMean p w + AnnularCut.γ p * ((J.diskLift w).im - w.im) +
        chi p.q * J.diskTurn w) ∧
      InnerProductSpace.HarmonicOnNhd M (strip J.modulus) ∧
      (∀ w ∈ strip J.modulus, M (w + ((2 * π : ℝ) : ℂ) * Complex.I) = M w) := by
  have hm : 0 < J.modulus := hJ.2.2.2.1
  obtain ⟨hdd, hdn, hld, hle, hl0, hec, hem, he0, heI, het⟩ := edge_facts J hJ
  obtain ⟨L, d0, hd0, hLd, hLe, hLp, hLt, hturn⟩ := log_deriv J hJ
  have hreg := (regular_spec p hJ).1
  set M : ℂ → ℝ := fun w => J.regularMean p w + AnnularCut.γ p * ((J.diskLift w).im - w.im) +
    chi p.q * J.diskTurn w with hM
  have hMp : ∀ w ∈ strip J.modulus, M (w + ((2 * π : ℝ) : ℂ) * Complex.I) = M w := by
    intro w hw
    have h1 : J.regularMean p (w + ((2 * π : ℝ) : ℂ) * Complex.I) = J.regularMean p w := by
      have h := hreg.2.1 w hw
      have hd : deck 1 w = w + ((2 * π : ℝ) : ℂ) * Complex.I := by simp [deck, fullTurn]
      rwa [hd] at h
    have h2 : J.diskTurn (w + ((2 * π : ℝ) : ℂ) * Complex.I) = J.diskTurn w := by
      rw [hturn _ (strip_shift hw _), hturn w hw, hLp w hw]
    simp only [hM]
    rw [h1, h2, lift_add J hJ hw]
    have h3 : (J.diskLift w + ((2 * π : ℝ) : ℂ) * Complex.I).im -
        (w + ((2 * π : ℝ) : ℂ) * Complex.I).im = (J.diskLift w).im - w.im := by
      simp
    rw [h3]
  refine ⟨M, fun w hw => ?_, fun w => rfl, ?_, hMp⟩
  · have hcr := cut_read J hJ hw
    have hpole : pole ∉ J.outer.region := fun h =>
      connectedComponentIn_subset _ _ h (Or.inl ⟨1, unitInterval.one_mem, hJ.1.1⟩)
    have hne : J.logPoint w ≠ pole := fun h => hpole (h ▸ hcr.2.2.1)
    have h1 : pt (localCoord J.outer.diskChart (J.diskLog w)) = J.logPoint w := by
      show pt (value (J.outer.diskChart (pt (J.diskLog w)))) = _
      rw [hcr.2.1]
      exact IGBlueprint.Lib.N79_2.pt_value hne
    set z := localCoord J.outer.diskChart (J.diskLog w) with hz
    set Pr : ℂ → Prop := fun w' => w'.re ∈ Ioo 0 J.modulus ∧ w'.im ∈ Ico 0 fullTurn ∧
      J.logPoint w' = pt z with hPr
    have hex : ∃ w', Pr w' := by
      set n : ℤ := ⌊w.im / (2 * π)⌋ with hn
      set w' := w + ((2 * π * (-n : ℤ) : ℝ) : ℂ) * Complex.I with hw'
      have h2π : (0:ℝ) < 2 * π := by positivity
      have hre : w'.re = w.re := by simp [hw']
      have him : w'.im = w.im - 2 * π * n := by
        simp [hw']; ring
      refine ⟨w', ?_, ?_, ?_⟩
      · rw [hre]; exact hw
      · rw [him]
        have a := Int.floor_le (w.im / (2 * π))
        have b := Int.lt_floor_add_one (w.im / (2 * π))
        rw [← hn] at a b
        rw [le_div_iff₀ h2π] at a
        rw [div_lt_iff₀ h2π] at b
        show w.im - 2 * π * n ∈ Ico 0 (2 * π)
        exact ⟨by linarith, by linarith⟩
      · rw [h1]
        have h3 : Complex.exp (w' - (J.modulus:ℂ)) = Complex.exp (w - (J.modulus:ℂ)) := by
          refine Complex.exp_eq_exp_iff_exists_int.2 ⟨-n, ?_⟩
          rw [hw']; push_cast; ring
        unfold AnnularCut.logPoint
        rw [h3]
    have hspec : Pr (Classical.epsilon Pr) := Classical.epsilon_spec hex
    set w' := Classical.epsilon Pr with hw'
    have hw's : w' ∈ strip J.modulus := hspec.1
    have h4 : J.diskLog w = J.diskLog w' := by
      unfold AnnularCut.diskLog
      rw [hspec.2.2, h1]
    obtain ⟨j, hj⟩ := diskLog_inj J hJ hw hw's h4
    show M w' = M w
    rw [hj]
    exact per_int hMp hw j
  · intro w hw
    have hU : IsOpen (strip J.modulus) := isOpen_strip J.modulus
    have h1 := hreg.1 w hw
    have h2 : InnerProductSpace.HarmonicAt (fun w => AnnularCut.γ p * ((J.diskLift w).im - w.im)) w := by
      have ha : AnalyticAt ℂ (fun w => J.diskLift w - w) w :=
        (hld.analyticAt (hU.mem_nhds hw)).sub analyticAt_id
      exact (ha.harmonicAt_im.const_smul (c := AnnularCut.γ p))
    have h3 : InnerProductSpace.HarmonicAt (fun w => chi p.q * J.diskTurn w) w := by
      have h4 := (hLd.analyticAt (hU.mem_nhds hw)).harmonicAt_im.const_smul (c := chi p.q)
      refine (InnerProductSpace.harmonicAt_congr_nhds ?_).1 h4
      filter_upwards [hU.mem_nhds hw] with v hv
      show chi p.q * (L v).im = chi p.q * J.diskTurn v
      rw [hturn v hv]
    exact (h1.add h2).add h3

/-- Near every point of the window the physical mean is the real part of a holomorphic
function. -/
lemma mean_local (p : PairParameters) {J : AnnularCut} (hJ : J.marked) {u : ℂ}
    (hu : u ∈ points (diskWin J)) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G u ∧
      (fun z => J.physicalMean p (localCoord J.outer.diskChart z)) =ᶠ[𝓝 u] fun z => (G z).re := by
  have hm : 0 < J.modulus := hJ.2.2.2.1
  obtain ⟨hdd, hdn, hld, hle, hl0, hec, hem, he0, heI, het⟩ := edge_facts J hJ
  obtain ⟨M, hHM, -, hMh, hMp⟩ := mean_data p hJ
  obtain ⟨F, κ, hFd, hFv, -⟩ := holo_of_harmonic hm hMh hMp
  obtain ⟨w, hw, hwu⟩ := diskLog_surj J hJ hu
  have hU : IsOpen (strip J.modulus) := isOpen_strip J.modulus
  have han : AnalyticAt ℂ J.diskLog w := hdd.analyticAt (hU.mem_nhds hw)
  have hder : deriv J.diskLog w ≠ 0 := by
    have h1 : J.diskLog =ᶠ[𝓝 w] fun v => Complex.exp (J.diskLift v) := by
      filter_upwards [hU.mem_nhds hw] with v hv
      exact (hle v hv).symm
    rw [h1.deriv_eq]
    have h2 := ((hld.differentiableAt (hU.mem_nhds hw)).hasDerivAt).cexp
    rw [h2.deriv]
    exact mul_ne_zero (Complex.exp_ne_zero _) (lift_deriv_ne J hJ hw)
  have hstr := han.hasStrictDerivAt.hasStrictFDerivAt_equiv hder
  set e := hstr.toOpenPartialHomeomorph J.diskLog with he
  have hec' : (e : ℂ → ℂ) = J.diskLog := hstr.toOpenPartialHomeomorph_coe
  have hws : w ∈ e.source := hstr.mem_toOpenPartialHomeomorph_source
  have hwt : u ∈ e.target := by
    have := e.map_source hws
    rwa [hec', hwu] at this
  have hsymm : e.symm u = w := by
    have := e.left_inv hws
    rwa [hec', hwu] at this
  have hcont : ContinuousAt e.symm u := e.continuousAt_symm hwt
  have hd0 : ∀ᶠ v in 𝓝 w, deriv J.diskLog v ≠ 0 ∧ v ∈ strip J.modulus := by
    refine Filter.Eventually.and ?_ (hU.mem_nhds hw)
    exact han.deriv.continuousAt.eventually_ne hder
  have hev : ∀ᶠ v in 𝓝 u, v ∈ e.target ∧ deriv J.diskLog (e.symm v) ≠ 0 ∧
      e.symm v ∈ strip J.modulus := by
    refine Filter.Eventually.and (e.open_target.mem_nhds hwt) ?_
    have h1 : Tendsto e.symm (𝓝 u) (𝓝 w) := by rw [← hsymm]; exact hcont
    exact h1.eventually hd0
  have hsd : ∀ᶠ v in 𝓝 u, DifferentiableAt ℂ e.symm v := by
    filter_upwards [hev] with v hv
    have h1 : HasDerivAt e (deriv J.diskLog (e.symm v)) (e.symm v) := by
      rw [hec']
      exact (hdd.differentiableAt (hU.mem_nhds hv.2.2)).hasDerivAt
    exact (e.hasDerivAt_symm hv.1 hv.2.1 h1).differentiableAt
  have hsa : AnalyticAt ℂ e.symm u := Complex.analyticAt_iff_eventually_differentiableAt.2 hsd
  have hFa : AnalyticAt ℂ F (e.symm u) := by
    rw [hsymm]; exact hFd.analyticAt (hU.mem_nhds hw)
  refine ⟨F ∘ e.symm, hFa.comp hsa, ?_⟩
  filter_upwards [hev] with v hv
  have h1 : J.diskLog (e.symm v) = v := by
    have := e.right_inv hv.1
    rwa [hec'] at this
  have h2 := hHM _ hv.2.2
  rw [h1] at h2
  rw [h2]
  exact hFv _ hv.2.2

/-- The annulus near the outer circle lies in the window. -/
lemma annulus_sub {J : AnnularCut} (hJ : J.marked) {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 1)
    (htc : testCircle J a) :
    ∃ a' ∈ Ioo 0 a, ∀ u : ℂ, a' < ‖u‖ → ‖u‖ < 1 → u ∈ points (diskWin J) := by
  have hmc := mean_chart J hJ
  have hbij : BijOn J.outer.diskChart disc J.outer.region := hJ.1.2.2.2.1.1.2.2.1
  have hout : ∀ u : ℂ, a ≤ ‖u‖ → ‖u‖ < 1 → u ∈ points (diskWin J) := by
    intro u h1 h2
    have huD : u ∈ D := by
      show u ∈ Metric.ball (0:ℂ) 1
      rwa [mem_ball_zero_iff]
    have hud : pt u ∈ disc := ⟨u, huD, rfl⟩
    refine (hmc.1 u).2 ⟨huD, hbij.mapsTo hud, fun hf => ?_⟩
    obtain ⟨x, ⟨v, hv, rfl⟩, hx⟩ := htc hf
    have hv' : ‖v‖ < a := by simpa using hv
    have hvd : pt v ∈ disc := ⟨v, by
      show v ∈ Metric.ball (0:ℂ) 1
      rw [mem_ball_zero_iff]; exact hv'.trans ha.2, rfl⟩
    have := OnePoint.coe_injective (hbij.injOn hvd hud hx)
    rw [this] at hv'
    exact absurd h1 (not_le.2 hv')
  have hsub : sphere (0:ℂ) a ⊆ points (diskWin J) := by
    intro u hu
    rw [mem_sphere_zero_iff_norm] at hu
    exact hout u hu.ge (hu ▸ ha.2)
  have hopen : IsOpen (points (diskWin J)) := isOpen_interior
  obtain ⟨δ, hδ, hsubδ⟩ := (isCompact_sphere (0:ℂ) a).exists_thickening_subset_open hopen hsub
  refine ⟨a - min δ (a / 2), ⟨?_, ?_⟩, fun u h1 h2 => ?_⟩
  · have := min_le_right δ (a / 2)
    linarith [ha.1]
  · have := lt_min hδ (half_pos ha.1)
    linarith
  by_cases hu : a ≤ ‖u‖
  · exact hout u hu h2
  · have hu' := not_le.1 hu
    have hn : 0 < ‖u‖ := by
      have := min_le_right δ (a / 2)
      linarith [ha.1]
    refine hsubδ (Metric.mem_thickening_iff.2 ⟨((a / ‖u‖ : ℝ) : ℂ) * u, ?_, ?_⟩)
    · rw [mem_sphere_zero_iff_norm, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (div_pos ha.1 hn), div_mul_cancel₀ _ hn.ne']
    · rw [dist_eq_norm, show u - ((a / ‖u‖ : ℝ) : ℂ) * u = ((1 - a / ‖u‖ : ℝ) : ℂ) * u by
        push_cast; ring, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have h3 : 1 - a / ‖u‖ ≤ 0 := by
        rw [sub_nonpos, one_le_div hn]; exact hu'.le
      rw [abs_of_nonpos h3, neg_sub, sub_mul, div_mul_cancel₀ _ hn.ne', one_mul]
      have := min_le_left δ (a / 2)
      linarith

/-- Bounds on a collar of the outer edge. -/
lemma collar {J : AnnularCut} (hJ : J.marked) {L : ℂ → ℂ}
    (hLp : ∀ w ∈ strip J.modulus, L (w + ((2 * π : ℝ) : ℂ) * Complex.I) = L w)
    (hLt : ∀ y : ℝ, ∃ t : ℝ, Tendsto L
      (𝓝[strip J.modulus] ((J.modulus:ℂ) + y * Complex.I)) (𝓝 (t:ℂ)))
    {a : ℝ} (ha : a < 0) :
    ∃ x1 ∈ Ioo 0 J.modulus, ∃ B : ℝ, ∀ w ∈ strip J.modulus, x1 < w.re →
      a < (J.diskLift w).re ∧ |(J.diskLift w).im - w.im| ≤ B ∧ |(L w).im| ≤ B := by
  have hm : 0 < J.modulus := hJ.2.2.2.1
  set m := J.modulus with hmdef
  have hlocal : ∀ y : ℝ, ∃ r > 0, ∃ B : ℝ, ∀ w ∈ strip m,
      w ∈ ball ((m:ℂ) + y * Complex.I) r →
      a < (J.diskLift w).re ∧ |(J.diskLift w).im - w.im| ≤ B ∧ |(L w).im| ≤ B := by
    intro y
    have h1 := lift_edge J hJ y
    rw [← hmdef] at h1
    obtain ⟨t, h2⟩ := hLt y
    have hre : ∀ᶠ w in 𝓝[strip m] ((m:ℂ) + y * Complex.I), a < (J.diskLift w).re := by
      have h := (Complex.continuous_re.tendsto _).comp h1
      have e : ((J.edgeAngle y : ℂ) * Complex.I).re = 0 := by simp
      rw [e] at h
      exact h.eventually (eventually_gt_nhds ha)
    have him : ∀ᶠ w in 𝓝[strip m] ((m:ℂ) + y * Complex.I),
        |(J.diskLift w).im - w.im| < |J.edgeAngle y - y| + 1 := by
      have h := ((Complex.continuous_im.tendsto _).comp h1).sub
        ((Complex.continuous_im.tendsto ((m:ℂ) + y * Complex.I)).mono_left
          (nhdsWithin_le_nhds (s := strip m)))
      have e : ((J.edgeAngle y : ℂ) * Complex.I).im - ((m:ℂ) + y * Complex.I).im =
          J.edgeAngle y - y := by simp
      rw [e] at h
      exact h.abs.eventually (eventually_lt_nhds (lt_add_one _))
    have hL : ∀ᶠ w in 𝓝[strip m] ((m:ℂ) + y * Complex.I), |(L w).im| < 1 := by
      have h := (Complex.continuous_im.tendsto _).comp h2
      rw [Complex.ofReal_im] at h
      have h' := h.abs
      rw [abs_zero] at h'
      exact h'.eventually (eventually_lt_nhds one_pos)
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhdsWithin_iff.1 (hre.and (him.and hL))
    refine ⟨r, hr, max (|J.edgeAngle y - y| + 1) 1, fun w hw hwb => ?_⟩
    have h := hsub ⟨hwb, hw⟩
    exact ⟨h.1, h.2.1.le.trans (le_max_left _ _), h.2.2.le.trans (le_max_right _ _)⟩
  choose r hr B hB using hlocal
  set K : Set ℂ := (fun y : ℝ => (m:ℂ) + y * Complex.I) '' Icc 0 (2 * π) with hK
  have hKc : IsCompact K := isCompact_Icc.image (by fun_prop)
  obtain ⟨t, ht⟩ := isCompact_Icc.elim_finite_subcover
    (s := Icc (0:ℝ) (2 * π))
    (fun y : ℝ => (fun s : ℝ => (m:ℂ) + s * Complex.I) ⁻¹' ball ((m:ℂ) + y * Complex.I) (r y))
    (fun y => isOpen_ball.preimage (by fun_prop))
    (fun y _ => mem_iUnion.2 ⟨y, mem_ball_self (hr y)⟩)
  set O : Set ℂ := ⋃ y : ℝ, ⋃ _ : y ∈ t, ball ((m:ℂ) + y * Complex.I) (r y) with hO
  have hOo : IsOpen O := isOpen_biUnion fun _ _ => isOpen_ball
  have hKO : K ⊆ O := by
    rintro _ ⟨s, hs, rfl⟩
    have := ht hs
    rw [mem_iUnion₂] at this
    obtain ⟨y, hy, h⟩ := this
    exact mem_biUnion hy h
  obtain ⟨ε, hε, hεO⟩ := hKc.exists_thickening_subset_open hOo hKO
  set Bs : ℝ := ∑ y ∈ t, |B y| with hBs
  have hmin : 0 < min ε (m / 2) := lt_min hε (by linarith)
  refine ⟨m - min ε (m / 2), ⟨?_, by linarith⟩, Bs, fun w hw hx => ?_⟩
  · have := min_le_right ε (m / 2)
    linarith
  set n : ℤ := ⌊w.im / (2 * π)⌋ with hn
  have h2π : (0:ℝ) < 2 * π := by positivity
  set w' := w + ((2 * π * (-n : ℤ) : ℝ) : ℂ) * Complex.I with hw'
  have hre : w'.re = w.re := by simp [hw']
  have him : w'.im = w.im - 2 * π * n := by
    simp [hw']; ring
  have him' : w'.im ∈ Icc 0 (2 * π) := by
    have a1 := Int.floor_le (w.im / (2 * π))
    have b1 := Int.lt_floor_add_one (w.im / (2 * π))
    rw [← hn] at a1 b1
    rw [le_div_iff₀ h2π] at a1
    rw [div_lt_iff₀ h2π] at b1
    rw [him]
    exact ⟨by linarith, by linarith⟩
  have hw's : w' ∈ strip m := by
    show w'.re ∈ Ioo 0 m
    rw [hre]; exact hw
  have hwO : w' ∈ O := by
    refine hεO (Metric.mem_thickening_iff.2 ⟨(m:ℂ) + w'.im * Complex.I, ⟨w'.im, him', rfl⟩, ?_⟩)
    have e : w' - ((m:ℂ) + w'.im * Complex.I) = ((w'.re - m : ℝ) : ℂ) := by
      apply Complex.ext
      · simp
      · simp
    rw [dist_eq_norm, e, Complex.norm_real, Real.norm_eq_abs, hre,
      abs_of_nonpos (by linarith [hw.2] : w.re - m ≤ 0)]
    have := min_le_left ε (m / 2)
    linarith
  rw [hO, mem_iUnion₂] at hwO
  obtain ⟨y, hy, hyb⟩ := hwO
  have hbound := hB y w' hw's hyb
  have hBy : B y ≤ Bs :=
    (le_abs_self _).trans (Finset.single_le_sum (f := fun y => |B y|) (fun _ _ => abs_nonneg _) hy)
  have hwe : w = w' + ((2 * π * n : ℝ) : ℂ) * Complex.I := by
    rw [hw']; push_cast; ring
  have hlift : J.diskLift w = J.diskLift w' + ((2 * π * n : ℝ) : ℂ) * Complex.I := by
    have h := per_int (m := m) (f := fun v => ((J.diskLift v - v).re)) (fun v hv => by
      try simp only
      rw [lift_add J hJ hv, add_sub_add_right_eq_sub]) hw's n
    have h' := per_int (m := m) (f := fun v => ((J.diskLift v - v).im)) (fun v hv => by
      try simp only
      rw [lift_add J hJ hv, add_sub_add_right_eq_sub]) hw's n
    rw [← hwe] at h h'
    have h2 : J.diskLift w - w = J.diskLift w' - w' := Complex.ext h h'
    linear_combination h2 + hwe
  have hLw : L w = L w' := by
    have h := per_int (m := m) (f := fun v => (L v).im) (fun v hv => by
      try simp only
      rw [hLp v hv]) hw's n
    have h' := per_int (m := m) (f := fun v => (L v).re) (fun v hv => by
      try simp only
      rw [hLp v hv]) hw's n
    rw [← hwe] at h h'
    exact Complex.ext h' h
  refine ⟨?_, ?_, ?_⟩
  · have : (J.diskLift w).re = (J.diskLift w').re := by rw [hlift]; simp
    rw [this]; exact hbound.1
  · have : (J.diskLift w).im - w.im = (J.diskLift w').im - w'.im := by
      rw [hlift, him]; simp; ring
    rw [this]; exact hbound.2.1.trans hBy
  · rw [hLw]; exact hbound.2.2.trans hBy

end MeanMain

end IGBlueprint.Root802

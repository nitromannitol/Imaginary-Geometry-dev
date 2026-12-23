import IGBlueprint.Lib.N21_2FinTests
import IGBlueprint.Lib.N21_2FinFiber

/-! # Node 21.2: Borel readings of the exterior and of the exterior mean -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_2Fin

open N21_3 N20_0

variable {Ω : Type} [MeasurableSpace Ω] {R : Ω → PlaneRay}

/-- The open annuli which exhaust the punctured disk. -/
def ann (j : ℕ) : Set ℂ := {w | 1 / ((j : ℝ) + 2) < ‖w‖ ∧ ‖w‖ < 1 - 1 / ((j : ℝ) + 2)}

/-- The closed annuli. -/
def cann (j : ℕ) : Set ℂ := {w | 1 / ((j : ℝ) + 2) ≤ ‖w‖ ∧ ‖w‖ ≤ 1 - 1 / ((j : ℝ) + 2)}

theorem isOpen_ann (j : ℕ) : IsOpen (ann j) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

theorem isCompact_cann (j : ℕ) : IsCompact (cann j) := by
  refine (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)) fun w hw => ?_
  rw [mem_closedBall_zero_iff]
  have : (0 : ℝ) < 1 / ((j : ℝ) + 2) := by positivity
  linarith [hw.2]

theorem ann_subset (j : ℕ) : ann j ⊆ cann j := fun _ h => ⟨h.1.le, h.2.le⟩

theorem cann_punc (j : ℕ) : cann j ⊆ (puncDisc : Set ℂ) := fun w hw => by
  have : (0 : ℝ) < 1 / ((j : ℝ) + 2) := by positivity
  exact ⟨mem_ball_zero_iff.2 (by linarith [hw.2]), fun h => by
    have h0 : w = 0 := h
    have h1 := hw.1
    rw [h0, norm_zero] at h1
    linarith⟩

theorem exists_ann {K : Set ℂ} (hK : IsCompact K) (hp : K ⊆ (puncDisc : Set ℂ)) : ∃ j, K ⊆ ann j := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, empty_subset _⟩
  obtain ⟨a, ha, hmin⟩ := hK.exists_isMinOn hne continuous_norm.continuousOn
  obtain ⟨b, hb, hmax⟩ := hK.exists_isMaxOn hne continuous_norm.continuousOn
  have h1 : 0 < ‖a‖ := norm_pos_iff.2 fun h => (hp ha).2 h
  have h2 : ‖b‖ < 1 := mem_ball_zero_iff.1 (hp hb).1
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt (lt_min h1 (sub_pos.2 h2))
  have h3 : 1 / ((j : ℝ) + 2) < 1 / ((j : ℝ) + 1) := one_div_lt_one_div_of_lt (by positivity) (by linarith)
  refine ⟨j, fun w hw => ⟨?_, ?_⟩⟩
  · exact (h3.trans (hj.trans_le (min_le_left _ _))).trans_le (hmin hw)
  · have h4 : ‖w‖ ≤ ‖b‖ := hmax hw
    have h5 := h3.trans (hj.trans_le (min_le_right _ _))
    linarith

/-- **The event that a ball lies in the exterior is Borel.** -/
theorem measurableSet_ball_exterior (hR : Measurable R) (hg : ∀ ω, (R ω).generated) (u : ℝ) (c : ℂ) {ρ : ℝ}
    (hρ : 0 < ρ) : MeasurableSet {ω | closedBall c ρ ⊆ (R ω).exterior u} := by
  obtain ⟨F, G, hF, hG, hc, hE⟩ := exists_measurable_exteriorCorrection_from_trace default u
  have hη : Measurable fun ω => (R ω).η := measurable_planeη.comp hR
  have hf : ∀ ω, ∀ w ∈ (puncDisc : Set ℂ), F (R ω).η w = chart ((R ω).inv u) w := fun ω w hw =>
    (hE (R ω) (hg ω)).1 (by rw [points_punctured]; exact hw)
  have hset : {ω | closedBall c ρ ⊆ (R ω).exterior u} = {ω | ∃ j : ℕ, ∀ i : ℕ, ctr i ∈ ball c ρ → ∀ k : ℕ, ∃ i' : ℕ,
      ctr i' ∈ ann j ∧ dist (F (R ω).η (ctr i')) (ctr i) < 1 / ((k : ℝ) + 1)} := by
    ext ω
    have hr := rd (hg ω) u
    have hcont : ContinuousOn (chart ((R ω).inv u)) (puncDisc : Set ℂ) :=
      (isConformalBijection_chart hr).1.continuousOn
    constructor
    · intro h
      obtain ⟨j, hj⟩ := exists_ann (K := (R ω).jCoord u '' closedBall c ρ)
        ((isCompact_closedBall c ρ).image_of_continuousOn ((differentiableOn_jCoord hr).continuousOn.mono h))
        (by rintro _ ⟨z, hz, rfl⟩; exact jCoord_mem hr (h hz))
      refine ⟨j, fun i hi k => ?_⟩
      have hi' := ball_subset_closedBall hi
      have hw := hj ⟨_, hi', rfl⟩
      have hwp := jCoord_mem hr (h hi')
      have h1 := (hcont.continuousAt (puncDisc.isOpen.mem_nhds hwp)).eventually
        (ball_mem_nhds _ (show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity))
      obtain ⟨V, hV, hVo, hwV⟩ := _root_.mem_nhds_iff.1 (h1.and ((isOpen_ann j).mem_nhds hw))
      obtain ⟨i', hy⟩ := (TopologicalSpace.denseRange_denseSeq ℂ).exists_mem_open hVo ⟨_, hwV⟩
      have h2 : dist (chart ((R ω).inv u) (ctr i')) (chart ((R ω).inv u) ((R ω).jCoord u (ctr i))) < 1 / ((k : ℝ) + 1) ∧
        ctr i' ∈ ann j := hV hy
      refine ⟨i', h2.2, ?_⟩
      rw [hf ω _ (cann_punc j (ann_subset j h2.2))]
      have h3 := h2.1
      rwa [chart_jCoord hr (h hi')] at h3
    · rintro ⟨j, hj⟩
      have hcl : IsClosed (chart ((R ω).inv u) '' cann j) :=
        ((isCompact_cann j).image_of_continuousOn (hcont.mono (cann_punc j))).isClosed
      have h1 : ball c ρ ∩ range ctr ⊆ chart ((R ω).inv u) '' cann j := by
        rintro _ ⟨hi, i, rfl⟩
        rw [← hcl.closure_eq]
        refine Metric.mem_closure_iff.2 fun ε hε => ?_
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
        obtain ⟨i', hi', h2⟩ := hj i hi k
        rw [hf ω _ (cann_punc j (ann_subset j hi')), dist_comm] at h2
        exact ⟨_, ⟨_, ann_subset j hi', rfl⟩, h2.trans hk⟩
      have h2 : closedBall c ρ ⊆ chart ((R ω).inv u) '' cann j := by
        rw [← closure_ball c hρ.ne']
        refine closure_minimal ?_ hcl
        exact ((TopologicalSpace.denseRange_denseSeq ℂ).open_subset_closure_inter isOpen_ball).trans
          (closure_minimal h1 hcl)
      show closedBall c ρ ⊆ (R ω).exterior u
      rw [← exterior_eq hr]
      exact h2.trans (image_mono (cann_punc j))
  rw [hset]
  refine measurableSet_setOfPred.2 (Measurable.exists fun j => Measurable.forall fun i => Measurable.forall fun _ =>
    Measurable.forall fun k => Measurable.exists fun i' => measurable_const.and (measurableSet_setOfPred.1 ?_))
  exact measurableSet_lt (((measurable_pi_apply (ctr i')).comp (hF.comp hη)).dist measurable_const) measurable_const

/-- The exterior mean at a fixed point is Borel when the point is always in the exterior. -/
theorem measurable_extMean_version (hR : Measurable R) (hg : ∀ ω, (R ω).generated) (p : Seed) {u : ℝ} {z : ℂ}
    (hz : ∀ ω, z ∈ (R ω).exterior u) : Measurable fun ω => (R ω).extMean p u z := by
  have hU : Measurable fun ω => (R ω).U u := (measurable_rayU u).comp hR
  have hX : Measurable fun ω => (R ω).X u := (measurable_rayX u).comp hR
  have hj := measurable_jCoord_version hR hg hz
  have hc := measurable_chartTerm_version hR hg p hz
  have hcis : Measurable cis := by unfold cis; fun_prop
  have h : (fun ω => (R ω).extMean p u z) = fun ω =>
      (p.C - (-(R ω).U u + p.ρ * (-((R ω).U u + (R ω).X u)) / 2) / Real.sqrt p.q -
        2 / Real.sqrt p.q * (1 - (R ω).jCoord u z * cis (-(-(R ω).U u))).arg -
        p.ρ / Real.sqrt p.q * (1 - (R ω).jCoord u z * cis (-(-((R ω).U u + (R ω).X u)))).arg) + (R ω).chartTerm p u z := by
    funext ω
    exact congrArg (· + (R ω).chartTerm p u z) (harmonic_recip _ _ _ _ _ _)
  rw [h]
  refine Measurable.add ?_ hc
  refine ((measurable_const.sub ((hU.neg.add ((measurable_const.mul (hU.add hX).neg).div_const 2)).div_const _)).sub
    (measurable_const.mul (Complex.measurable_arg.comp (measurable_const.sub (hj.mul (hcis.comp hU.neg.neg)))))).sub
    (measurable_const.mul (Complex.measurable_arg.comp (measurable_const.sub (hj.mul (hcis.comp (hU.add hX).neg.neg)))))

/-- **The tested exterior mean is Borel on the event that the ball lies in the exterior.** -/
theorem measurable_tested (hR : Measurable R) (hg : ∀ ω, (R ω).generated) (p : Seed) (u : ℝ) {c : ℂ} {ρ : ℝ}
    (hρ : 0 < ρ) (ψ : PlaneTest) (hψ : tsupport (ψ : ℂ → ℝ) ⊆ closedBall c ρ) :
    Measurable fun ω => if closedBall c ρ ⊆ (R ω).exterior u then ∫ z, (R ω).extMean p u z * ψ z else 0 := by
  have hE := measurableSet_ball_exterior hR hg u c hρ
  by_cases hne : ∃ ω₀, closedBall c ρ ⊆ (R ω₀).exterior u
  swap
  · have : (fun ω => if closedBall c ρ ⊆ (R ω).exterior u then ∫ z, (R ω).extMean p u z * ψ z else 0) = fun _ => 0 := by
      funext ω; exact ite_eq_right fun h => hne ⟨ω, h⟩
    rw [this]; exact measurable_const
  obtain ⟨ω₀, h₀⟩ := hne
  let R' : Ω → PlaneRay := fun ω => if closedBall c ρ ⊆ (R ω).exterior u then R ω else R ω₀
  have hR' : Measurable R' := Measurable.ite hE hR measurable_const
  have hs' : ∀ ω, closedBall c ρ ⊆ (R' ω).exterior u := fun ω => by
    by_cases h : closedBall c ρ ⊆ (R ω).exterior u
    · simp only [R', h, ite_true]
    · simp only [R', h, ite_false]; exact h₀
  have hg' : ∀ ω, (R' ω).generated := fun ω => by
    by_cases h : closedBall c ρ ⊆ (R ω).exterior u
    · simp only [R', h, ite_true]; exact hg ω
    · simp only [R', h, ite_false]; exact hg ω₀
  have h0 : ∀ z ∉ closedBall c ρ, ψ z = 0 := fun z hz => image_eq_zero_of_notMem_tsupport fun h => hz (hψ h)
  have hcont : ∀ ω, Continuous fun z => (R' ω).extMean p u z * ψ z := fun ω => by
    have hO := isOpen_exterior (hg' ω) u
    refine continuous_iff_continuousAt.2 fun z => ?_
    by_cases hz : z ∈ closedBall c ρ
    · exact ((contOn_extMean (hg' ω) p (W := ⟨_, hO⟩) subset_rfl).continuousAt (hO.mem_nhds (hs' ω hz))).mul
        ψ.continuous.continuousAt
    · have h1 : (fun z => (R' ω).extMean p u z * ψ z) =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hz] with w hw
        rw [h0 w hw, mul_zero]
      exact continuousAt_const.congr h1.symm
  have hm : ∀ z, Measurable fun ω => (R' ω).extMean p u z * ψ z := fun z => by
    by_cases hz : z ∈ closedBall c ρ
    · exact (measurable_extMean_version hR' hg' p fun ω => hs' ω hz).mul_const _
    · simp_rw [h0 z hz, mul_zero]; exact measurable_const
  have h1 : Measurable (Function.uncurry fun (z : ℂ) ω => (R' ω).extMean p u z * ψ z) :=
    measurable_uncurry_of_continuous_of_measurable hcont hm
  have h2 : Measurable fun ω => ∫ z, (R' ω).extMean p u z * ψ z :=
    (h1.stronglyMeasurable.integral_prod_left' (μ := volume)).measurable
  have h3 : (fun ω => if closedBall c ρ ⊆ (R ω).exterior u then ∫ z, (R ω).extMean p u z * ψ z else 0) = fun ω =>
      if closedBall c ρ ⊆ (R ω).exterior u then ∫ z, (R' ω).extMean p u z * ψ z else 0 := by
    funext ω
    by_cases h : closedBall c ρ ⊆ (R ω).exterior u
    · simp only [R', h, ite_true]
    · simp only [h, ite_false]
  rw [h3]
  exact Measurable.ite hE h2 measurable_const

end IGBlueprint.Lib.N21_2Fin

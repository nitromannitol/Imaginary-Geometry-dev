import IGBlueprint.Pockets
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.CurveMeasCore
import IGBlueprint.Lib.N1_1LiftMeas
import IGBlueprint.Lib.N15_6R

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical Real

/-! `Pocket.ofChord` is a Borel condition on a measurable family of pockets and chords. -/

namespace IGBlueprint.Lib.N34_4.OfChordMeas

open IGBlueprint

local instance : BorelSpace Sph := ⟨rfl⟩
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable

variable {Z : Type*} [MeasurableSpace Z]

theorem cdist {X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y] {f g : X → Y} {s : Set X}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) : ContinuousOn (fun x => dist (f x) (g x)) s :=
  continuous_dist.comp_continuousOn (hf.prodMk hg)

/-- A zero on a compact set is a Borel condition. -/
theorem meas_ex {Y : Type*} [TopologicalSpace Y] [SecondCountableTopology Y] {C : Set Y}
    (hC : IsCompact C) (φ : Z → Y → ℝ) (hm : ∀ y ∈ C, Measurable fun z => φ z y)
    (hc : ∀ z, ContinuousOn (φ z) C) : MeasurableSet {z | ∃ y ∈ C, φ z y = 0} := by
  rcases C.eq_empty_or_nonempty with h | h
  · simp [h]
  have : Nonempty C := h.to_subtype
  have : CompactSpace C := isCompact_iff_compactSpace.1 hC
  let d := TopologicalSpace.denseSeq C
  have he : {z | ∃ y ∈ C, φ z y = 0}
      = ⋂ n : ℕ, ⋃ m : ℕ, {z | |φ z (d m)| < 1 / ((n : ℝ) + 1)} := by
    ext z
    have hcz : Continuous fun y : C => |φ z y| := ((hc z).restrict).abs
    simp only [mem_setOf_eq, mem_iInter, mem_iUnion]
    constructor
    · rintro ⟨y, hy, h0⟩ n
      have ho : IsOpen {y : C | |φ z y| < 1 / ((n : ℝ) + 1)} := isOpen_lt hcz continuous_const
      have hne : {y : C | |φ z y| < 1 / ((n : ℝ) + 1)}.Nonempty :=
        ⟨⟨y, hy⟩, by simp [h0]; positivity⟩
      obtain ⟨m, hm'⟩ := (TopologicalSpace.denseRange_denseSeq C).exists_mem_open ho hne
      exact ⟨m, hm'⟩
    · intro h'
      obtain ⟨y, -, hy⟩ := isCompact_univ.exists_isMinOn univ_nonempty hcz.continuousOn
      refine ⟨y, y.2, ?_⟩
      by_contra h0
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.2 h0)
      obtain ⟨m, hm'⟩ := h' n
      have h1 : |φ z y| ≤ |φ z (d m)| := hy (mem_univ (d m))
      linarith
  rw [he]
  refine MeasurableSet.iInter fun n => MeasurableSet.iUnion fun m => ?_
  exact measurableSet_lt (hm _ (d m).2).abs measurable_const

/-- Joint measurability of a family continuous in its first variable, read along a map. -/
theorem meas_read {Y β : Type*} [TopologicalSpace Y] [TopologicalSpace.MetrizableSpace Y]
    [SecondCountableTopology Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    [TopologicalSpace β] [TopologicalSpace.PseudoMetrizableSpace β] [MeasurableSpace β]
    [SecondCountableTopology β] [BorelSpace β]
    (u : Y → Z → β) (hc : ∀ z, Continuous fun y => u y z) (hm : ∀ y, Measurable (u y))
    {g : Z → Y} (hg : Measurable g) : Measurable fun z => u (g z) z :=
  (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
    (u := fun y z => u y z) hc fun y => (hm y).stronglyMeasurable).measurable.comp
    (hg.prodMk measurable_id)

theorem meas_superset {D : Z → Window} (hD : Measurable D) {U : Set ℂ} (hU : IsOpen U) :
    MeasurableSet {z | U ⊆ points (D z)} := by
  have h : {V : Window | U ⊆ points V} = {V : Window | (U \ points V).Nonempty}ᶜ := by
    ext V
    change U ⊆ points V ↔ ¬ (U \ points V).Nonempty
    rw [diff_nonempty, not_not]
  have h1 : MeasurableSet {V : Window | (U \ points V).Nonempty} :=
    MeasurableSpace.measurableSet_generateFrom ⟨U, hU, rfl⟩
  have h2 : MeasurableSet {V : Window | U ⊆ points V} := h ▸ h1.compl
  exact hD h2

theorem continuous_run (c : Curve) : Continuous c.run := by
  have h : c.run = fun t => c.rep (projIcc (0:ℝ) 1 zero_le_one t) := by
    funext t
    unfold Curve.run
    by_cases ht : t ∈ unitInterval
    · rw [dif_pos ht, projIcc_of_mem zero_le_one ht]
    · rw [dif_neg ht]
      by_cases h0 : t < 0
      · rw [if_pos h0, projIcc_of_le_left zero_le_one h0.le]; rfl
      · have h1 : 1 ≤ t := by
          by_contra h1
          exact ht ⟨not_lt.1 h0, (not_le.1 h1).le⟩
        rw [if_neg h0, projIcc_of_right_le zero_le_one h1]; rfl
  rw [h]
  exact c.rep.continuous.comp continuous_projIcc

def Hn (n : ℕ) : Set ℂ := {z | 1 / ((n : ℝ) + 1) ≤ z.im ∧ ‖z‖ ≤ n + 1}

theorem isCompact_Hn (n : ℕ) : IsCompact (Hn n) := by
  have h : Hn n = closedBall 0 (n + 1) ∩ {z : ℂ | 1 / ((n : ℝ) + 1) ≤ z.im} := by
    ext z; simp [Hn, and_comm]
  rw [h]
  exact (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Complex.continuous_im)

theorem Hn_sub (n : ℕ) : Hn n ⊆ H := fun z hz =>
  show 0 < z.im from lt_of_lt_of_le (by positivity) hz.1

theorem mem_Hn {z : ℂ} (hz : z ∈ H) : ∃ n, z ∈ Hn n := by
  have hz' : 0 < z.im := hz
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hz'
  obtain ⟨m, hm⟩ := exists_nat_ge ‖z‖
  refine ⟨max n m, ?_, ?_⟩
  · refine le_trans ?_ hn.le
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast Nat.succ_le_succ (le_max_left n m)
  · have : (m : ℝ) ≤ (max n m : ℕ) := by exact_mod_cast le_max_right n m
    linarith

def Rn (σ : Side) (n : ℕ) : Set ℝ := {r | 1 / ((n : ℝ) + 1) ≤ σ.sign * r ∧ |r| ≤ n + 1}

theorem isCompact_Rn (σ : Side) (n : ℕ) : IsCompact (Rn σ n) := by
  have h : Rn σ n = closedBall 0 (n + 1) ∩ {r : ℝ | 1 / ((n : ℝ) + 1) ≤ σ.sign * r} := by
    ext r; simp [Rn, and_comm]
  rw [h]
  exact (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const (continuous_const.mul continuous_id))

theorem Rn_sub (σ : Side) (n : ℕ) : Rn σ n ⊆ σ.ray := fun r hr =>
  show 0 < σ.sign * r from lt_of_lt_of_le (by positivity) hr.1

theorem mem_Rn {σ : Side} {r : ℝ} (hr : r ∈ σ.ray) : ∀ᶠ n in atTop, r ∈ Rn σ n := by
  have hr' : 0 < σ.sign * r := hr
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr'
  obtain ⟨m, hm⟩ := exists_nat_ge |r|
  filter_upwards [eventually_ge_atTop n, eventually_ge_atTop m] with k hk hk'
  refine ⟨le_trans (one_div_le_one_div_of_le (by positivity) ?_) hn.le, ?_⟩
  · exact_mod_cast Nat.succ_le_succ hk
  · have : (m : ℝ) ≤ k := by exact_mod_cast hk'
    linarith

theorem pt_mem_cl {z : ℂ} (hz : z ∈ closure H) : pt z ∈ closure half :=
  image_closure_subset_closure_image OnePoint.continuous_coe ⟨z, hz, rfl⟩

theorem real_mem_cl (r : ℝ) : pt (r : ℂ) ∈ closure half := by
  apply pt_mem_cl
  have h : closure H = {z : ℂ | 0 ≤ z.im} := Complex.closure_setOfPred_lt_im 0
  rw [h]
  simp

theorem pole_mem_cl : pole ∈ closure half := by
  refine mem_closure_of_tendsto (f := fun n : ℕ => pt (((n : ℝ) + 1 : ℝ) * Complex.I))
    (b := atTop) ?_ (Eventually.of_forall fun n => ⟨_, ?_, rfl⟩)
  · have h : Tendsto (fun n : ℕ => (((n : ℝ) + 1 : ℝ) : ℂ) * Complex.I) atTop (cocompact ℂ) := by
      rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
      have h1 : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
        tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
      refine h1.congr fun n => ?_
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [← coclosedCompact_eq_cocompact] at h
    exact OnePoint.tendsto_coe_infty.comp h
  · show 0 < (((((n : ℝ) + 1 : ℝ)) : ℂ) * Complex.I).im
    simp; positivity

theorem isOpen_half : IsOpen half := OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_lt continuous_const Complex.continuous_im)

theorem isOpen_onSphere (W : Window) : IsOpen (onSphere W) :=
  OnePoint.isOpenEmbedding_coe.isOpenMap _ W.isOpen

theorem pole_not_mem (W : Window) : pole ∉ onSphere W := fun ⟨_, _, h⟩ =>
  OnePoint.coe_ne_infty _ h

theorem isCompact_cl : IsCompact (closure half) := isClosed_closure.isCompact

theorem isCompact_edge : IsCompact (closure half \ half) :=
  isCompact_cl.diff isOpen_half

theorem isCompact_halfc : IsCompact halfᶜ := isOpen_half.isClosed_compl.isCompact

theorem pt_H_mem_cl {w : ℂ} (hw : w ∈ H) : pt w ∈ closure half := subset_closure ⟨w, hw, rfl⟩

theorem cont_pt : Continuous pt := OnePoint.continuous_coe

theorem cont_real {F : SphereMap} (hF : ContinuousOn F (closure half)) :
    Continuous fun r : ℝ => F (pt r) :=
  hF.comp_continuous (cont_pt.comp Complex.continuous_ofReal) real_mem_cl

theorem cont_up {F : SphereMap} (hF : ContinuousOn F (closure half)) :
    ContinuousOn (fun w : ℂ => F (pt w)) H :=
  hF.comp cont_pt.continuousOn fun _ hw => pt_H_mem_cl hw

theorem measurable_value : Measurable value := by
  refine measurable_of_continuousOn_compl_singleton pole fun p hp => ?_
  refine ContinuousAt.continuousWithinAt ?_
  induction p using OnePoint.rec with
  | infty => exact absurd rfl hp
  | coe w => exact OnePoint.continuousAt_coe.2 continuousAt_id

theorem cont_value : ContinuousOn value {pole}ᶜ := by
  intro p hp
  refine ContinuousAt.continuousWithinAt ?_
  induction p using OnePoint.rec with
  | infty => exact absurd rfl hp
  | coe w => exact OnePoint.continuousAt_coe.2 continuousAt_id

theorem meas_infDist_image {Y : Type*} [TopologicalSpace Y] [SecondCountableTopology Y]
    {K : Set Y} (g : Z → Y → Sph) (hm : ∀ y ∈ K, Measurable fun z => g z y)
    (hc : ∀ z, ContinuousOn (g z) K) (x : Sph) :
    Measurable fun z => infDist x (g z '' K) := by
  rcases K.eq_empty_or_nonempty with h | h
  · simp [h]
  have : Nonempty K := h.to_subtype
  let d := TopologicalSpace.denseSeq K
  refine measurable_of_Iio fun q => ?_
  have he : (fun z => infDist x (g z '' K)) ⁻¹' Iio q = ⋃ n, {z | dist x (g z (d n)) < q} := by
    ext z
    simp only [mem_preimage, mem_Iio, mem_iUnion, mem_setOf_eq]
    rw [infDist_lt_iff (h.image _)]
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, hlt⟩
      have hcz : Continuous fun y : K => dist x (g z y) :=
        continuous_const.dist (hc z).restrict
      obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq K).exists_mem_open
        (isOpen_lt hcz continuous_const) ⟨⟨y, hy⟩, hlt⟩
      exact ⟨n, hn⟩
    · rintro ⟨n, hn⟩
      exact ⟨_, ⟨_, (d n).2, rfl⟩, hn⟩
  rw [he]
  exact MeasurableSet.iUnion fun n =>
    measurableSet_lt (measurable_const.dist (hm _ (d n).2)) measurable_const

theorem meas_infDist_compl {D : Z → Window} (hD : Measurable D) (x : Sph) :
    Measurable fun z => infDist x (onSphere (D z))ᶜ := by
  refine measurable_of_Iio fun q => ?_
  have he : (fun z => infDist x (onSphere (D z))ᶜ) ⁻¹' Iio q
      = {z | pole ∉ ball x q ∧ pt ⁻¹' ball x q ⊆ points (D z)}ᶜ := by
    ext z
    simp only [mem_preimage, mem_Iio, mem_compl_iff, mem_setOf_eq]
    rw [infDist_lt_iff ⟨pole, pole_not_mem _⟩]
    constructor
    · rintro ⟨y, hy, hlt⟩ ⟨hp, hs⟩
      have hyb : y ∈ ball x q := mem_ball'.2 hlt
      induction y using OnePoint.rec with
      | infty => exact hp hyb
      | coe w => exact hy ⟨w, hs hyb, rfl⟩
    · intro h
      by_contra hne
      push Not at hne
      have hsub : ball x q ⊆ onSphere (D z) := fun y hy => by
        by_contra hy'
        exact absurd (mem_ball'.1 hy) (not_lt.2 (hne y hy'))
      refine h ⟨fun hp => pole_not_mem _ (hsub hp), fun w hw => ?_⟩
      obtain ⟨w', hw', he'⟩ := hsub hw
      rwa [OnePoint.coe_injective he'] at hw'
  rw [he]
  refine MeasurableSet.compl ?_
  by_cases hp : pole ∈ ball x q
  · simp [hp]
  · simp only [hp, not_false_eq_true, true_and]
    exact meas_superset hD (isOpen_ball.preimage cont_pt)

theorem mem_iff_pos (W : Window) (x : Sph) : x ∈ onSphere W ↔ 0 < infDist x (onSphere W)ᶜ := by
  rw [← (isOpen_onSphere W).isClosed_compl.notMem_iff_infDist_pos ⟨pole, pole_not_mem _⟩]
  exact not_not.symm

theorem ray_closure (σ : Side) :
    closure σ.physicalRay ⊆ insert (pt 0) (insert pole σ.physicalRay) := by
  set S : Set Sph := insert pole (pt '' (Complex.ofReal '' {r | 0 ≤ σ.sign * r})) with hS
  have hSc : IsClosed S := by
    rw [OnePoint.isClosed_iff_of_mem (s := S) (show (OnePoint.infty : Sph) ∈ S from mem_insert _ _)]
    have h : ((↑) : ℂ → OnePoint ℂ) ⁻¹' S = Complex.ofReal '' {r | 0 ≤ σ.sign * r} := by
      ext w
      constructor
      · rintro (h | ⟨w', hw', he⟩)
        · exact absurd h (OnePoint.coe_ne_infty w)
        · rwa [OnePoint.coe_injective he] at hw'
      · exact fun h => Or.inr ⟨w, h, rfl⟩
    rw [h]
    exact Complex.isometry_ofReal.isClosedEmbedding.isClosedMap _
      (isClosed_le continuous_const (continuous_const.mul continuous_id))
  have hsub : σ.physicalRay ⊆ S := by
    rintro _ ⟨r, hr, rfl⟩
    exact Or.inr ⟨(r:ℂ), ⟨r, le_of_lt (show 0 < σ.sign * r from hr), rfl⟩, rfl⟩
  intro y hy
  rcases closure_minimal hsub hSc hy with rfl | ⟨w, ⟨r, hr, rfl⟩, rfl⟩
  · exact Or.inr (Or.inl rfl)
  have hsg : σ.sign ≠ 0 := by cases σ <;> norm_num [Side.sign]
  rcases (show 0 ≤ σ.sign * r from hr).lt_or_eq with h | h
  · exact Or.inr (Or.inr ⟨r, h, rfl⟩)
  · rcases mul_eq_zero.1 h.symm with h' | h'
    · exact absurd h' hsg
    · subst h'; exact Or.inl (by simp)

theorem isComp_iff {S O : Set ℂ} (hO : IsOpen O) (hc : IsConnected O) :
    IsComp S O ↔ O ⊆ S ∧ closure O ∩ S ⊆ O := by
  constructor
  · rintro ⟨z, hz, he⟩
    refine ⟨he ▸ connectedComponentIn_subset _ _, fun w hw => ?_⟩
    have hzO : z ∈ O := he ▸ mem_connectedComponentIn hz
    have hsub : O ⊆ S := he ▸ connectedComponentIn_subset _ _
    have h1 : IsPreconnected (insert w O) :=
      hc.isPreconnected.subset_closure (subset_insert _ _) (insert_subset hw.1 subset_closure)
    have h2 := h1.subset_connectedComponentIn (mem_insert_of_mem _ hzO) (insert_subset hw.2 hsub)
    rw [← he] at h2
    exact h2 (mem_insert _ _)
  · rintro ⟨hsub, hcl⟩
    obtain ⟨z, hz⟩ := hc.nonempty
    refine ⟨z, hsub hz, Subset.antisymm
      (hc.isPreconnected.subset_connectedComponentIn hz hsub) ?_⟩
    refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hO
      ⟨z, mem_connectedComponentIn (hsub hz), hz⟩ ?_
    exact fun w hw => hcl ⟨hw.1, connectedComponentIn_subset _ _ hw.2⟩

/-- Holomorphy by the Cauchy formula at countably many disks and points. -/
theorem meas_hol (g : Z → ℂ → ℂ) (hm : ∀ w ∈ H, Measurable fun z => g z w)
    (hc : ∀ z, ContinuousOn (g z) H) : MeasurableSet {z | DifferentiableOn ℂ (g z) H} := by
  have hHo : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
  let d := TopologicalSpace.denseSeq ℂ
  let cf : Z → ℂ → ℝ → ℂ → ℂ := fun z c r w =>
    (2 * π * Complex.I : ℂ)⁻¹ • ∮ ζ in C(c, r), (ζ - w)⁻¹ • g z ζ
  have he : {z | DifferentiableOn ℂ (g z) H} = {z | ∀ (i : ℕ) (r : ℚ), 0 < (r:ℝ) →
      closedBall (d i) r ⊆ H → ∀ q, d q ∈ ball (d i) (r:ℝ) → cf z (d i) r (d q) = g z (d q)} := by
    ext z
    constructor
    · intro h i r _ hsub q hq
      exact DiffContOnCl.two_pi_i_inv_smul_circleIntegral_sub_inv_smul
        (h.mono ((closure_ball_subset_closedBall).trans hsub)).diffContOnCl hq
    · intro h w hw
      obtain ⟨ε, hε, hεH⟩ := Metric.isOpen_iff.1 hHo w hw
      obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show ε/4 < ε/2 by linarith)
      have hr0 : (0:ℝ) < r := lt_trans (by positivity) hr1
      obtain ⟨_, hmem, ⟨i, rfl⟩⟩ := Metric.dense_iff.1
        (TopologicalSpace.denseRange_denseSeq ℂ) w (r/2) (by positivity)
      have hsub : closedBall (d i) (r:ℝ) ⊆ H := by
        refine Subset.trans (fun y hy => ?_) hεH
        rw [mem_ball]
        have h1 := dist_triangle y (d i) w
        rw [mem_closedBall] at hy
        rw [mem_ball] at hmem
        change dist (d i) w < _ at hmem
        linarith
      have hwb : w ∈ ball (d i) (r:ℝ) := by
        rw [mem_ball']
        rw [mem_ball] at hmem
        change dist (d i) w < _ at hmem
        linarith
      have hci : CircleIntegrable (g z) (d i) r :=
        ((hc z).mono (sphere_subset_closedBall.trans hsub)).circleIntegrable hr0.le
      have hG : DifferentiableOn ℂ (cf z (d i) r) (ball (d i) r) := by
        have h1 := hasFPowerSeriesOn_cauchy_integral (R := (r:ℝ).toNNReal) (c := d i) (f := g z)
          (by rwa [Real.coe_toNNReal _ hr0.le]) (Real.toNNReal_pos.2 hr0)
        rw [Real.coe_toNNReal _ hr0.le] at h1
        have h2 := h1.differentiableOn
        rw [Metric.eball_coe, Real.coe_toNNReal _ hr0.le] at h2
        exact h2
      have heq : EqOn (g z) (cf z (d i) r) (ball (d i) r) := by
        have h1 : EqOn (g z) (cf z (d i) r) (ball (d i) r ∩ range d) := by
          rintro _ ⟨hq, q, rfl⟩
          exact (h i r hr0 hsub q hq).symm
        exact h1.of_subset_closure ((hc z).mono (ball_subset_closedBall.trans hsub))
          hG.continuousOn inter_subset_left
          ((TopologicalSpace.denseRange_denseSeq ℂ).open_subset_closure_inter isOpen_ball)
      exact ((hG.differentiableAt (isOpen_ball.mem_nhds hwb)).congr_of_eventuallyEq
        (heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hwb))).differentiableWithinAt
  rw [he, setOf_forall]
  refine MeasurableSet.iInter fun i => ?_
  rw [setOf_forall]
  refine MeasurableSet.iInter fun r => ?_
  by_cases hr : 0 < (r:ℝ)
  swap
  · simp [hr]
  by_cases hsub : closedBall (d i) (r:ℝ) ⊆ H
  swap
  · simp [hsub]
  simp only [hr, hsub, forall_const]
  rw [setOf_forall]
  refine MeasurableSet.iInter fun q => ?_
  by_cases hq : d q ∈ ball (d i) (r:ℝ)
  swap
  · simp [hq]
  simp only [hq, forall_const]
  have hci : ∀ θ, circleMap (d i) r θ ∈ H := fun θ => hsub (circleMap_mem_closedBall _ hr.le _)
  refine measurableSet_eq_fun ?_ (hm _ (hsub (ball_subset_closedBall hq)))
  refine Measurable.const_smul (M := ℂ) ?_ _
  let u : ℝ → Z → ℂ := fun θ z => deriv (circleMap (d i) r) θ •
    ((circleMap (d i) r θ - d q)⁻¹ • g z (circleMap (d i) r θ))
  have hu : StronglyMeasurable (Function.uncurry u) := by
    refine stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable (fun z => ?_)
      fun θ => ?_
    · have h1 : Continuous fun θ => deriv (circleMap (d i) r) θ := by
        have : deriv (circleMap (d i) r) = fun θ => circleMap 0 r θ * Complex.I :=
          funext fun θ => deriv_circleMap _ _ _
        rw [this]
        exact (continuous_circleMap 0 r).mul continuous_const
      refine h1.smul ((((continuous_circleMap _ _).sub continuous_const).inv₀ fun θ => ?_).smul
        ((hc z).comp_continuous (continuous_circleMap _ _) hci))
      exact sub_ne_zero.2 (circleMap_ne_mem_ball hq θ)
    · exact (((hm _ (hci θ)).const_smul ((circleMap (d i) r θ - d q)⁻¹)).const_smul
        (deriv (circleMap (d i) r) θ)).stronglyMeasurable
  have hint := hu.integral_prod_left'
    (μ := volume.restrict (Ioc (0:ℝ) (2 * π)))
  have h2 : (fun z => ∮ ζ in C(d i, r), (ζ - d q)⁻¹ • g z ζ)
      = fun z => ∫ θ, Function.uncurry u (θ, z) ∂volume.restrict (Ioc (0:ℝ) (2 * π)) := by
    funext z
    exact intervalIntegral.integral_of_le Real.two_pi_pos.le
  rw [h2]
  exact hint.measurable

theorem core (σ : Side) (f : Z → SphereMap) (a : Z → ℂ → ℝ) (D : Z → Window) (c : Z → Curve)
    (s t : Z → ℝ) (hf : ∀ y, Measurable fun z => f z y)
    (hfc : ∀ z, ContinuousOn (f z) (closure half)) (ha : ∀ w, Measurable fun z => a z w)
    (hac : ∀ z, ContinuousOn (a z) H) (hD : Measurable D) (hc : Measurable c)
    (hs : Measurable s) (ht : Measurable t) :
    MeasurableSet {z | (Pocket.mk σ (s z) (t z) (D z) (f z) (a z)).ofChord (c z)} := by
  have hHo : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
  -- the curves read
  let e : Z → Curve := fun z => (c z).part (s z) (t z)
  have he : Measurable e := CurveMeas.measurable_part.comp (hc.prodMk (hs.prodMk ht))
  have hrun : ∀ (b : Z → Curve), Measurable b → ∀ u, Measurable fun z => (b z).run u :=
    fun b hb u => (N1_1.measurable_run u).comp hb
  have hrunc : ∀ (z : Z) (b : Z → Curve), Continuous (b z).run := fun z b => continuous_run (b z)
  have hC : ∀ (x : Z → Sph), Measurable x → Measurable fun z => infDist (x z) (onSphere (D z))ᶜ :=
    fun x hx => meas_read (fun y z => infDist y (onSphere (D z))ᶜ)
      (fun z => continuous_infDist_pt _) (fun y => meas_infDist_compl hD y) hx
  have hT : ∀ (b : Z → Curve), Measurable b → ∀ (x : Z → Sph), Measurable x →
      Measurable fun z => infDist (x z) ((b z).run '' unitInterval) :=
    fun b hb x hx => meas_read (fun y z => infDist y ((b z).run '' unitInterval))
      (fun z => continuous_infDist_pt _)
      (fun y => meas_infDist_image (fun z => (b z).run) (fun u _ => hrun b hb u)
        (fun z => (hrunc z b).continuousOn) y) hx
  have hI : IsCompact (unitInterval : Set ℝ) := isCompact_Icc
  -- continuity of the chart
  have cr : ∀ z, Continuous fun r : ℝ => f z (pt r) := fun z => cont_real (hfc z)
  have cu : ∀ z, ContinuousOn (fun w : ℂ => f z (pt w)) H := fun z => cont_up (hfc z)
  have mf : ∀ {x y : Z → Sph}, Measurable x → Measurable y → Measurable fun z => dist (x z) (y z) :=
    fun hx hy => hx.dist hy
  -- maps into the domain
  let B2 : Z → Prop := fun z => ¬ ∃ n, ∃ w ∈ Hn n, infDist (f z (pt w)) (onSphere (D z))ᶜ = 0
  have m2 : MeasurableSet {z | B2 z} := by
    change MeasurableSet {z | ∃ n, ∃ w ∈ Hn n, infDist (f z (pt w)) (onSphere (D z))ᶜ = 0}ᶜ
    refine MeasurableSet.compl ?_
    rw [setOf_exists]
    exact MeasurableSet.iUnion fun n => meas_ex (isCompact_Hn n)
      (fun z w => infDist (f z (pt w)) (onSphere (D z))ᶜ) (fun w _ => hC _ (hf _))
      fun z => (continuous_infDist_pt _).comp_continuousOn ((cu z).mono (Hn_sub n))
  have maps : ∀ z, B2 z → ∀ w ∈ H, f z (pt w) ∈ onSphere (D z) := by
    intro z h w hw
    obtain ⟨n, hn⟩ := mem_Hn hw
    rw [mem_iff_pos]
    exact lt_of_le_of_ne infDist_nonneg fun h0 => h ⟨n, w, hn, h0.symm⟩
  -- injectivity
  let B3 : Z → Prop := fun z => ¬ ∃ n : ℕ, ∃ p ∈ (closure half ×ˢ closure half) ∩
      {p : Sph × Sph | 1 / ((n:ℝ) + 1) ≤ dist p.1 p.2}, dist (f z p.1) (f z p.2) = 0
  have m3 : MeasurableSet {z | B3 z} := by
    refine MeasurableSet.compl (s := {z | ∃ n : ℕ, ∃ p ∈ (closure half ×ˢ closure half) ∩
      {p : Sph × Sph | 1 / ((n:ℝ) + 1) ≤ dist p.1 p.2}, dist (f z p.1) (f z p.2) = 0}) ?_
    rw [setOf_exists]
    refine MeasurableSet.iUnion fun n => meas_ex ((isCompact_cl.prod isCompact_cl).inter_right
      (isClosed_le continuous_const continuous_dist))
      (fun z p => dist (f z p.1) (f z p.2)) (fun p _ => mf (hf _) (hf _)) fun z => ?_
    exact cdist ((hfc z).comp continuousOn_fst fun p hp => hp.1.1)
      ((hfc z).comp continuousOn_snd fun p hp => hp.1.2)
  have inj : ∀ z, B3 z ↔ InjOn (f z) (closure half) := by
    intro z
    constructor
    · intro h u hu v hv huv
      by_contra hne
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (dist_pos.2 hne)
      exact h ⟨n, (u, v), ⟨⟨hu, hv⟩, hn.le⟩, by simp [huv]⟩
    · rintro h ⟨n, p, ⟨⟨hu, hv⟩, hd⟩, h0⟩
      have heq := h hu hv (dist_eq_zero.1 h0)
      rw [mem_setOf_eq, heq, dist_self] at hd
      exact absurd hd (not_le.2 (by positivity))
  -- surjectivity
  let dc := TopologicalSpace.denseSeq ℂ
  let B4 : Z → Prop := fun z => ∀ q, pt (dc q) ∈ onSphere (D z) →
    ∃ k ∈ closure half, dist (f z k) (pt (dc q)) = 0
  have m4 : MeasurableSet {z | B4 z} := by
    rw [setOf_forall]
    refine MeasurableSet.iInter fun q => ?_
    have h1 : MeasurableSet {z | pt (dc q) ∈ onSphere (D z)} := by
      simp only [mem_iff_pos]
      exact measurableSet_lt measurable_const (meas_infDist_compl hD _)
    have h2 : MeasurableSet {z | ∃ k ∈ closure half, dist (f z k) (pt (dc q)) = 0} :=
      meas_ex isCompact_cl (fun z k => dist (f z k) (pt (dc q)))
        (fun k _ => mf (hf _) measurable_const) fun z => cdist (hfc z) continuousOn_const
    exact MeasurableSet.imp h1 h2
  let B5 : Z → Prop := fun z => ¬ ∃ n : ℕ, ∃ k ∈ closure half \ half,
    max 0 (1 / ((n:ℝ) + 1) - infDist (f z k) (onSphere (D z))ᶜ) = 0
  have m5 : MeasurableSet {z | B5 z} := by
    refine MeasurableSet.compl (s := {z | ∃ n : ℕ, ∃ k ∈ closure half \ half,
      max 0 (1 / ((n:ℝ) + 1) - infDist (f z k) (onSphere (D z))ᶜ) = 0}) ?_
    rw [setOf_exists]
    refine MeasurableSet.iUnion fun n => meas_ex isCompact_edge
      (fun z k => max 0 (1 / ((n:ℝ) + 1) - infDist (f z k) (onSphere (D z))ᶜ))
      (fun k _ => measurable_const.max (measurable_const.sub (hC _ (hf _)))) fun z => ?_
    exact (Continuous.max continuous_const continuous_id :
        Continuous fun t : ℝ => max (0:ℝ) t).comp_continuousOn
      (ContinuousOn.sub continuousOn_const
        ((continuous_infDist_pt _).comp_continuousOn ((hfc z).mono diff_subset)))
  have surj : ∀ z, B2 z → B3 z → (B4 z ∧ B5 z ↔ SurjOn (f z) half (onSphere (D z))) := by
    intro z h2 h3
    have hinj := (inj z).1 h3
    constructor
    · rintro ⟨h4, h5⟩
      have h6 : onSphere (D z) ⊆ f z '' closure half := by
        have hcl : IsClosed (f z '' closure half) :=
          (isCompact_cl.image_of_continuousOn (hfc z)).isClosed
        have h7 : points (D z) ⊆ pt ⁻¹' (f z '' closure half) := by
          have h8 : points (D z) ∩ range dc ⊆ pt ⁻¹' (f z '' closure half) := by
            rintro _ ⟨hw, q, rfl⟩
            obtain ⟨k, hk, hk0⟩ := h4 q ⟨_, hw, rfl⟩
            exact ⟨k, hk, dist_eq_zero.1 hk0⟩
          exact ((TopologicalSpace.denseRange_denseSeq ℂ).open_subset_closure_inter
            (D z).isOpen).trans (closure_minimal h8 (hcl.preimage cont_pt))
        rintro _ ⟨w, hw, rfl⟩
        exact h7 hw
      intro y hy
      obtain ⟨k, hk, rfl⟩ := h6 hy
      by_cases hkh : k ∈ half
      · exact ⟨k, hkh, rfl⟩
      have hp := (mem_iff_pos _ _).1 hy
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hp
      exact absurd ⟨n, k, ⟨hk, hkh⟩, max_eq_left (by linarith)⟩ h5
    · intro h
      refine ⟨fun q hq => ?_, ?_⟩
      · obtain ⟨k, hk, hk'⟩ := h hq
        exact ⟨k, subset_closure hk, by simp [hk']⟩
      · rintro ⟨n, k, ⟨hk, hkh⟩, h0⟩
        have h1 : 1 / ((n:ℝ) + 1) ≤ infDist (f z k) (onSphere (D z))ᶜ := by
          have := (le_max_right 0 (1 / ((n:ℝ) + 1) - infDist (f z k) (onSphere (D z))ᶜ)).trans h0.le
          linarith
        have hmem : f z k ∈ onSphere (D z) :=
          (mem_iff_pos _ _).2 (lt_of_lt_of_le (by positivity) h1)
        obtain ⟨k', hk', he'⟩ := h hmem
        exact hkh (hinj (subset_closure hk') hk he' ▸ hk')
  -- endpoints
  let B6 : Z → Prop := fun z => f z (pt 0) = (c z).run (s z) ∧ f z pole = (c z).run (t z)
  have m6 : MeasurableSet {z | B6 z} := by
    have hr : ∀ (v : Z → ℝ), Measurable v → Measurable fun z => (c z).run (v z) :=
      fun v hv => meas_read (fun u z => (c z).run u) (fun z => continuous_run _)
        (fun u => hrun c hc u) hv
    exact (measurableSet_eq_fun (hf _) (hr s hs)).inter (measurableSet_eq_fun (hf _) (hr t ht))
  -- holomorphy
  let g : Z → ℂ → ℂ := fun z w => value (f z (pt w))
  have mg : ∀ w, Measurable fun z => g z w := fun w => measurable_value.comp (hf _)
  have mE : MeasurableSet {z | B2 z ∧ DifferentiableOn ℂ (g z) H} := by
    have h1 : MeasurableSet {y : {z // B2 z} | DifferentiableOn ℂ (g y.1) H} :=
      meas_hol (fun y : {z // B2 z} => g y.1) (fun w _ => (mg w).comp measurable_subtype_coe)
        fun y => cont_value.comp (cu y.1) fun w hw => by
          obtain ⟨_, _, h⟩ := maps y.1 y.2 w hw
          exact fun h' => OnePoint.coe_ne_infty _ (h.trans h')
    convert MeasurableSet.subtype_image (show MeasurableSet {z | B2 z} from m2) h1 using 1
    ext z
    exact ⟨fun h => ⟨⟨z, h.1⟩, h.2, rfl⟩, fun ⟨y, hy, he⟩ => he ▸ ⟨y.2, hy⟩⟩
  -- derivative and argument
  haveI : Nonempty H := ⟨⟨Complex.I, show (0:ℝ) < Complex.I.im by simp⟩⟩
  let dh := TopologicalSpace.denseSeq H
  let B8 : Z → Prop := fun z => (¬ ∃ n, ∃ w ∈ Hn n, ‖deriv (g z) w‖ = 0) ∧
    ∀ q, deriv (g z) (dh q) = (‖deriv (g z) (dh q)‖ : ℂ) * cis (a z (dh q))
  have mE8 : MeasurableSet {z | (B2 z ∧ DifferentiableOn ℂ (g z) H) ∧ B8 z} := by
    let E := {z // B2 z ∧ DifferentiableOn ℂ (g z) H}
    have md : ∀ w ∈ H, Measurable fun y : E => deriv (g y.1) w := by
      intro w hw
      refine measurable_of_tendsto_metrizable
        (f := fun (n : ℕ) (y : E) => ((1 / ((n:ℝ) + 1) : ℝ) : ℂ)⁻¹ •
          (g y.1 (w + ((1 / ((n:ℝ) + 1) : ℝ) : ℂ)) - g y.1 w))
        (fun n => (((mg (w + ((1 / ((n:ℝ) + 1) : ℝ) : ℂ))).comp
            (measurable_subtype_coe (p := fun z => B2 z ∧ DifferentiableOn ℂ (g z) H))).sub
          ((mg w).comp measurable_subtype_coe)).const_smul
            (((1 / ((n:ℝ) + 1) : ℝ) : ℂ)⁻¹)) ?_
      refine tendsto_pi_nhds.2 fun y => ?_
      have hd := (y.2.2.differentiableAt (hHo.mem_nhds hw)).hasDerivAt
      refine (hasDerivAt_iff_tendsto_slope_zero.1 hd).comp
        (tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩)
      · have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        exact (Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero).comp this
      · exact Complex.ofReal_ne_zero.2 (ne_of_gt (by positivity))
    have h1 : MeasurableSet {y : E | B8 y.1} := by
      refine MeasurableSet.inter ?_ ?_
      · refine MeasurableSet.compl (s := {y : E | ∃ n, ∃ w ∈ Hn n, ‖deriv (g y.1) w‖ = 0}) ?_
        rw [setOf_exists]
        refine MeasurableSet.iUnion fun n => meas_ex (isCompact_Hn n)
          (fun (y : E) w => ‖deriv (g y.1) w‖) (fun w hw => (md w (Hn_sub n hw)).norm) fun y => ?_
        exact ((y.2.2.deriv hHo).continuousOn.mono (Hn_sub n)).norm
      · change MeasurableSet {y : E | ∀ q, deriv (g y.1) (dh q)
          = (‖deriv (g y.1) (dh q)‖ : ℂ) * cis (a y.1 (dh q))}
        rw [setOf_forall]
        refine MeasurableSet.iInter fun q => ?_
        have hq := md _ (dh q).2
        refine measurableSet_eq_fun hq ((Complex.measurable_ofReal.comp hq.norm).mul ?_)
        unfold cis
        exact Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp
          ((ha _).comp measurable_subtype_coe)).mul_const _)
    convert MeasurableSet.subtype_image mE h1 using 1
    ext z
    exact ⟨fun h => ⟨⟨z, h.1⟩, h.2, rfl⟩, fun ⟨y, hy, he⟩ => he ▸ ⟨y.2, hy⟩⟩
  -- the domain is a component
  let Ba : Z → Prop := fun z => (¬ ∃ n, ∃ p ∈ Hn n ×ˢ halfᶜ, dist (f z (pt p.1)) p.2 = 0) ∧
    (¬ ∃ n, ∃ p ∈ Hn n ×ˢ (unitInterval : Set ℝ), dist (f z (pt p.1)) ((c z).run p.2) = 0)
  have ma : MeasurableSet {z | Ba z} := by
    refine MeasurableSet.inter ?_ ?_
    · refine MeasurableSet.compl (s := {z | ∃ n, ∃ p ∈ Hn n ×ˢ halfᶜ,
        dist (f z (pt p.1)) p.2 = 0}) ?_
      rw [setOf_exists]
      exact MeasurableSet.iUnion fun n => meas_ex ((isCompact_Hn n).prod isCompact_halfc)
        (fun z p => dist (f z (pt p.1)) p.2) (fun p _ => mf (hf _) measurable_const) fun z =>
        cdist (((cu z).mono (Hn_sub n)).comp continuousOn_fst fun p hp => hp.1)
          continuousOn_snd
    · refine MeasurableSet.compl (s := {z | ∃ n, ∃ p ∈ Hn n ×ˢ (unitInterval : Set ℝ),
        dist (f z (pt p.1)) ((c z).run p.2) = 0}) ?_
      rw [setOf_exists]
      exact MeasurableSet.iUnion fun n => meas_ex ((isCompact_Hn n).prod hI)
        (fun z p => dist (f z (pt p.1)) ((c z).run p.2)) (fun p _ => mf (hf _) (hrun c hc _))
        fun z => cdist (((cu z).mono (Hn_sub n)).comp continuousOn_fst fun p hp => hp.1)
          ((continuous_run _).comp continuous_snd).continuousOn
  let Bb : Z → Prop := fun z => ¬ ∃ n : ℕ, ∃ k ∈ closure half,
    infDist (f z k) (onSphere (D z))ᶜ + max 0 (1 / ((n:ℝ) + 1) - infDist (f z k) halfᶜ)
      + max 0 (1 / ((n:ℝ) + 1) - infDist (f z k) ((c z).run '' unitInterval)) = 0
  have mb : MeasurableSet {z | Bb z} := by
    refine MeasurableSet.compl (s := {z | ∃ n : ℕ, ∃ k ∈ closure half,
      infDist (f z k) (onSphere (D z))ᶜ + max 0 (1 / ((n:ℝ) + 1) - infDist (f z k) halfᶜ)
      + max 0 (1 / ((n:ℝ) + 1) - infDist (f z k) ((c z).run '' unitInterval)) = 0}) ?_
    rw [setOf_exists]
    refine MeasurableSet.iUnion fun n => meas_ex isCompact_cl
      (fun z k => infDist (f z k) (onSphere (D z))ᶜ
        + max 0 (1 / ((n:ℝ) + 1) - infDist (f z k) halfᶜ)
        + max 0 (1 / ((n:ℝ) + 1) - infDist (f z k) ((c z).run '' unitInterval)))
      (fun k _ => ((hC _ (hf _)).add (measurable_const.max (measurable_const.sub
        ((continuous_infDist_pt _).measurable.comp (hf _))))).add
        (measurable_const.max (measurable_const.sub (hT c hc _ (hf _))))) fun z => ?_
    have h1 : ∀ S : Set Sph, ContinuousOn (fun k => infDist (f z k) S) (closure half) :=
      fun S => (continuous_infDist_pt S).comp_continuousOn (hfc z)
    have h2 : ∀ S : Set Sph, ContinuousOn
        (fun k => max (0:ℝ) (1 / ((n:ℝ) + 1) - infDist (f z k) S)) (closure half) := fun S =>
      (Continuous.max continuous_const continuous_id :
          Continuous fun t : ℝ => max (0:ℝ) t).comp_continuousOn
        (ContinuousOn.sub continuousOn_const (h1 S))
    exact ContinuousOn.add (ContinuousOn.add (h1 _) (h2 _)) (h2 _)
  -- the base ray
  let B9 : Z → Prop := fun z => ¬ ∃ n m : ℕ, ∃ r ∈ Rn σ n,
    dist (f z (pt r)) (pt 0) * dist (f z (pt r)) pole
      * max 0 (1 / ((m:ℝ) + 1) - infDist (f z (pt r)) σ.physicalRay) = 0
  have m9 : MeasurableSet {z | B9 z} := by
    refine MeasurableSet.compl (s := {z | ∃ n m : ℕ, ∃ r ∈ Rn σ n,
      dist (f z (pt r)) (pt 0) * dist (f z (pt r)) pole
        * max 0 (1 / ((m:ℝ) + 1) - infDist (f z (pt r)) σ.physicalRay) = 0}) ?_
    rw [setOf_exists]
    refine MeasurableSet.iUnion fun n => ?_
    rw [setOf_exists]
    refine MeasurableSet.iUnion fun m => meas_ex (isCompact_Rn σ n)
      (fun z r => dist (f z (pt r)) (pt 0) * dist (f z (pt r)) pole
        * max 0 (1 / ((m:ℝ) + 1) - infDist (f z (pt r)) σ.physicalRay))
      (fun r _ => ((mf (hf _) measurable_const).mul (mf (hf _) measurable_const)).mul
        (measurable_const.max (measurable_const.sub
          ((continuous_infDist_pt _).measurable.comp (hf _))))) fun z => ?_
    exact ((((cr z).dist continuous_const).mul ((cr z).dist continuous_const)).mul
      (continuous_const.max (continuous_const.sub
        ((continuous_infDist_pt _).comp (cr z))))).continuousOn
  let B10 : Z → Prop := fun z => ¬ ∃ n, ∃ p ∈ Rn σ n ×ˢ (unitInterval : Set ℝ),
    dist (f z (pt p.1)) ((c z).run p.2) = 0
  have m10 : MeasurableSet {z | B10 z} := by
    refine MeasurableSet.compl (s := {z | ∃ n, ∃ p ∈ Rn σ n ×ˢ (unitInterval : Set ℝ),
      dist (f z (pt p.1)) ((c z).run p.2) = 0}) ?_
    rw [setOf_exists]
    exact MeasurableSet.iUnion fun n => meas_ex ((isCompact_Rn σ n).prod hI)
      (fun z p => dist (f z (pt p.1)) ((c z).run p.2)) (fun p _ => mf (hf _) (hrun c hc _))
      fun z => (((cr z).comp continuous_fst).dist ((continuous_run _).comp continuous_snd)).continuousOn
  -- the other ray and the arc
  let B12 : Z → Prop := fun z => ¬ ∃ n m : ℕ, ∃ r ∈ Rn σ.opp n,
    dist (f z (pt r)) ((e z).run 0) * dist (f z (pt r)) ((e z).run 1)
      * max 0 (1 / ((m:ℝ) + 1) - infDist (f z (pt r)) ((e z).run '' unitInterval)) = 0
  have m12 : MeasurableSet {z | B12 z} := by
    refine MeasurableSet.compl (s := {z | ∃ n m : ℕ, ∃ r ∈ Rn σ.opp n,
      dist (f z (pt r)) ((e z).run 0) * dist (f z (pt r)) ((e z).run 1)
        * max 0 (1 / ((m:ℝ) + 1) - infDist (f z (pt r)) ((e z).run '' unitInterval)) = 0}) ?_
    rw [setOf_exists]
    refine MeasurableSet.iUnion fun n => ?_
    rw [setOf_exists]
    refine MeasurableSet.iUnion fun m => meas_ex (isCompact_Rn σ.opp n)
      (fun z r => dist (f z (pt r)) ((e z).run 0) * dist (f z (pt r)) ((e z).run 1)
        * max 0 (1 / ((m:ℝ) + 1) - infDist (f z (pt r)) ((e z).run '' unitInterval)))
      (fun r _ => ((mf (hf _) (hrun e he _)).mul (mf (hf _) (hrun e he _))).mul
        (measurable_const.max (measurable_const.sub (hT e he _ (hf _))))) fun z => ?_
    exact ((((cr z).dist continuous_const).mul ((cr z).dist continuous_const)).mul
      (continuous_const.max (continuous_const.sub
        ((continuous_infDist_pt _).comp (cr z))))).continuousOn
  have hJ : closure σ.opp.physicalRay ⊆ closure half := by
    refine closure_minimal ?_ isClosed_closure
    rintro _ ⟨r, -, rfl⟩
    exact real_mem_cl r
  let B13 : Z → Prop := fun z => ¬ ∃ m k : ℕ, ∃ u ∈ Icc (1 / ((m:ℝ) + 2)) (1 - 1 / ((m:ℝ) + 2)),
    dist ((e z).run u) (f z (pt 0)) * dist ((e z).run u) (f z pole)
      * max 0 (1 / ((k:ℝ) + 1) - infDist ((e z).run u) (f z '' closure σ.opp.physicalRay)) = 0
  have m13 : MeasurableSet {z | B13 z} := by
    refine MeasurableSet.compl (s := {z | ∃ m k : ℕ,
      ∃ u ∈ Icc (1 / ((m:ℝ) + 2)) (1 - 1 / ((m:ℝ) + 2)),
      dist ((e z).run u) (f z (pt 0)) * dist ((e z).run u) (f z pole)
        * max 0 (1 / ((k:ℝ) + 1) - infDist ((e z).run u) (f z '' closure σ.opp.physicalRay))
          = 0}) ?_
    rw [setOf_exists]
    refine MeasurableSet.iUnion fun m => ?_
    rw [setOf_exists]
    refine MeasurableSet.iUnion fun k => meas_ex isCompact_Icc
      (fun z u => dist ((e z).run u) (f z (pt 0)) * dist ((e z).run u) (f z pole)
        * max 0 (1 / ((k:ℝ) + 1) - infDist ((e z).run u) (f z '' closure σ.opp.physicalRay)))
      (fun u _ => ((mf (hrun e he _) (hf _)).mul (mf (hrun e he _) (hf _))).mul
        (measurable_const.max (measurable_const.sub
          (meas_read (fun y z => infDist y (f z '' closure σ.opp.physicalRay))
            (fun z => continuous_infDist_pt _)
            (fun y => meas_infDist_image f (fun v _ => hf v) (fun z => (hfc z).mono hJ) y)
            (hrun e he u))))) fun z => ?_
    have h1 := continuous_run (e z)
    exact (((h1.dist continuous_const).mul (h1.dist continuous_const)).mul
      (continuous_const.max (continuous_const.sub
        ((continuous_infDist_pt _).comp h1)))).continuousOn
  -- the calibration on the ray
  let B14 : Z → Prop := fun z => ∀ n m : ℕ, ∃ k : ℕ, ∀ q,
    infDist (dh q : ℂ) (Complex.ofReal '' Rn σ n) < 1 / ((k:ℝ) + 1) →
      |a z (dh q)| ≤ 1 / ((m:ℝ) + 1)
  have m14 : MeasurableSet {z | B14 z} := by
    change MeasurableSet {z | ∀ n m : ℕ, ∃ k : ℕ, ∀ q, _}
    simp only [setOf_forall, setOf_exists]
    refine MeasurableSet.iInter fun n => MeasurableSet.iInter fun m => MeasurableSet.iUnion fun k =>
      MeasurableSet.iInter fun q => MeasurableSet.iInter fun _ => ?_
    exact measurableSet_le (ha _).norm measurable_const
  have cal : ∀ z, B14 z ↔ ∀ x ∈ σ.ray, Tendsto (a z) (𝓝[H] (x:ℂ)) (𝓝 0) := by
    intro z
    have hden : ∀ w ∈ H, w ∈ closure (range fun q => (dh q : ℂ)) := by
      intro w hw
      have h1 := (TopologicalSpace.denseRange_denseSeq H) ⟨w, hw⟩
      rw [closure_subtype] at h1
      rwa [← range_comp] at h1
    constructor
    · intro h x hx
      rw [Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
      obtain ⟨n, hn⟩ := (mem_Rn hx).exists
      obtain ⟨k, hk⟩ := h n m
      refine ⟨1 / ((k:ℝ) + 1), by positivity, fun w hw hwx => ?_⟩
      have hle : |a z w| ≤ 1 / ((m:ℝ) + 1) := by
        let O := H ∩ ball (x:ℂ) (1 / ((k:ℝ) + 1))
        have hO : IsOpen O := hHo.inter isOpen_ball
        have hwO : w ∈ closure (O ∩ range fun q => (dh q : ℂ)) :=
          closure_mono (by rw [inter_comm]) (hO.inter_closure ⟨⟨hw, hwx⟩, hden w hw⟩ |> id)
        have hmaps : MapsTo (a z) (O ∩ range fun q => (dh q : ℂ)) {v | |v| ≤ 1 / ((m:ℝ) + 1)} := by
          rintro _ ⟨⟨_, hq⟩, q, rfl⟩
          exact hk q (lt_of_le_of_lt (infDist_le_dist_of_mem ⟨x, hn, rfl⟩) hq)
        have h1 := ContinuousWithinAt.mem_closure
          (((hac z).continuousAt (hHo.mem_nhds hw)).continuousWithinAt) hwO hmaps
        rwa [(isClosed_le continuous_abs continuous_const).closure_eq] at h1
      rw [Real.dist_0_eq_abs]
      exact lt_of_le_of_lt hle hm
    · intro h n m
      by_contra hne
      push Not at hne
      choose q hq hq' using hne
      have hRne : (Complex.ofReal '' Rn σ n).Nonempty := by
        have := (infDist_nonneg (x := (dh (q 0) : ℂ)) (s := Complex.ofReal '' Rn σ n))
        by_contra h0
        rw [not_nonempty_iff_eq_empty] at h0
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show (0:ℝ) < 1/((m:ℝ)+1) by positivity)
        have h1 := hq' k
        have hx : ∀ x ∈ σ.ray, x ∉ Rn σ n := fun x _ hx => by
          have : (x:ℂ) ∈ Complex.ofReal '' Rn σ n := ⟨x, hx, rfl⟩
          rw [h0] at this
          exact this
        have hsg : σ.sign * σ.sign = 1 := by cases σ <;> norm_num [Side.sign]
        refine hx σ.sign (show 0 < σ.sign * σ.sign by rw [hsg]; norm_num) ⟨?_, ?_⟩
        · rw [hsg, div_le_one (by positivity)]
          have : (0:ℝ) ≤ n := n.cast_nonneg
          linarith
        · have : |σ.sign| = 1 := by cases σ <;> norm_num [Side.sign]
          rw [this]
          have : (0:ℝ) ≤ n := n.cast_nonneg
          linarith
      have hex : ∀ k, ∃ x ∈ Rn σ n, dist (dh (q k) : ℂ) (x:ℂ) < 1 / ((k:ℝ) + 1) := by
        intro k
        obtain ⟨_, ⟨x, hx, rfl⟩, hd⟩ := (infDist_lt_iff hRne).1 (hq k)
        exact ⟨x, hx, hd⟩
      choose x hx hxd using hex
      obtain ⟨x0, hx0, φ, hφ, hlim⟩ := (isCompact_Rn σ n).tendsto_subseq hx
      have hq2 : Tendsto (fun k => (dh (q (φ k)) : ℂ)) atTop (𝓝[H] (x0:ℂ)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k => (dh _).2⟩
        refine (Complex.continuous_ofReal.tendsto x0 |>.comp hlim).congr_dist ?_
        refine squeeze_zero (fun _ => dist_nonneg) (fun k => ?_)
          ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop)
        rw [dist_comm]
        exact (hxd (φ k)).le
      have h1 := ((h x0 (Rn_sub σ n hx0)).comp hq2).abs
      rw [abs_zero] at h1
      have h2 : 1 / ((m:ℝ) + 1) ≤ 0 :=
        ge_of_tendsto h1 (Eventually.of_forall fun k => (hq' (φ k)).le)
      exact absurd h2 (not_le.2 (by positivity))
  -- assembly
  have hall : MeasurableSet {z | (0 ≤ s z ∧ s z < t z ∧ t z ≤ 1) ∧
      ((B2 z ∧ DifferentiableOn ℂ (g z) H) ∧ B8 z) ∧ B3 z ∧ B4 z ∧ B5 z ∧ B6 z ∧ Ba z ∧ Bb z ∧
      B9 z ∧ B10 z ∧ (e z).Simple ∧ B12 z ∧ B13 z ∧ B14 z} := by
    refine MeasurableSet.inter ((measurableSet_le measurable_const hs).inter
      ((measurableSet_lt hs ht).inter (measurableSet_le ht measurable_const))) ?_
    exact mE8.inter (m3.inter (m4.inter (m5.inter (m6.inter (ma.inter (mb.inter (m9.inter
      (m10.inter ((he N15_6P.measurableSet_simple).inter (m12.inter (m13.inter m14)))))))))))
  convert hall using 1
  ext z
  -- the chart
  have hstrip : StripChart (f z) (onSphere (D z)) ((c z).run (s z)) ((c z).run (t z)) ↔
      (B2 z ∧ DifferentiableOn ℂ (g z) H) ∧ B3 z ∧ B4 z ∧ B5 z ∧ B6 z := by
    constructor
    · rintro ⟨⟨⟨⟨-, -, hbij, -, hol⟩, -⟩, h0, h1⟩, hinj⟩
      have h2 : B2 z := by
        rintro ⟨n, w, hw, hw0⟩
        have := (mem_iff_pos _ _).1 (hbij.mapsTo ⟨w, Hn_sub n hw, rfl⟩)
        exact absurd hw0 this.ne'
      have h3 := (inj z).2 hinj
      refine ⟨⟨h2, fun w hw => ?_⟩, h3, ((surj z h2 h3).2 hbij.surjOn).1,
        ((surj z h2 h3).2 hbij.surjOn).2, h0, h1⟩
      refine (hol w ⟨w, hw, rfl⟩ fun h => ?_).differentiableWithinAt
      exact pole_not_mem _ (h ▸ hbij.mapsTo ⟨w, hw, rfl⟩)
    · rintro ⟨⟨h2, hol⟩, h3, h4, h5, h6⟩
      have hinj := (inj z).1 h3
      have hbij : BijOn (f z) half (onSphere (D z)) := by
        refine ⟨?_, hinj.mono subset_closure, (surj z h2 h3).1 ⟨h4, h5⟩⟩
        rintro _ ⟨w, hw, rfl⟩
        exact maps z h2 w hw
      have hhalf : IsConnected half :=
        ((convex_halfSpace_im_gt 0).isConnected ⟨Complex.I, show (0:ℝ) < Complex.I.im by simp⟩).image
          pt cont_pt.continuousOn
      have hfh : ContinuousOn (f z) half := (hfc z).mono subset_closure
      refine ⟨⟨⟨⟨⟨isOpen_half, hhalf⟩, ⟨isOpen_onSphere _, ?_⟩, hbij, hfh, ?_⟩, hfc z⟩,
        h6.1, h6.2⟩, hinj⟩
      · rw [← hbij.image_eq]
        exact hhalf.image _ hfh
      · rintro w ⟨w', hw', he'⟩ -
        rw [← OnePoint.coe_injective he']
        exact hol.differentiableAt (hHo.mem_nhds hw')
  -- the component
  have hcomp : (B2 z ∧ DifferentiableOn ℂ (g z) H) → B3 z → B4 z → B5 z → B6 z →
      (IsComp (H \ (c z).finiteTrace) (points (D z)) ↔ Ba z ∧ Bb z) := by
    intro h2 h3 h4 h5 h6
    obtain ⟨⟨⟨⟨-, hreg, hbij, -, -⟩, -⟩, -⟩, -⟩ := hstrip.2 ⟨h2, h3, h4, h5, h6⟩
    have hD' : IsConnected (points (D z)) := by
      have h := hreg.2
      exact ⟨by
        obtain ⟨_, w, hw, -⟩ := h.nonempty
        exact ⟨w, hw⟩,
        (OnePoint.isOpenEmbedding_coe.isInducing.isPreconnected_image).1 h.isPreconnected⟩
    rw [isComp_iff (O := points (D z)) (show IsOpen (points (D z)) from (D z).isOpen) hD']
    have himg : closure (onSphere (D z)) = f z '' closure half := by
      rw [← hbij.image_eq]
      refine Subset.antisymm (closure_minimal (image_mono subset_closure)
        (isCompact_cl.image_of_continuousOn (hfc z)).isClosed) ?_
      exact (hfc z).image_closure
    have hcl : ∀ w, w ∈ closure (points (D z)) ↔ pt w ∈ closure (onSphere (D z)) := by
      intro w
      rw [OnePoint.isOpenEmbedding_coe.isInducing.closure_eq_preimage_closure_image]
      rfl
    have hpt : ∀ w, w ∈ points (D z) ↔ pt w ∈ onSphere (D z) := fun w =>
      (OnePoint.coe_injective.mem_set_image).symm
    have hS : ∀ w, w ∈ H \ (c z).finiteTrace ↔ pt w ∈ half ∧ pt w ∉ (c z).trace := fun w =>
      and_congr_left' (OnePoint.coe_injective.mem_set_image).symm
    have htr : ((c z).run '' unitInterval).Nonempty := ⟨_, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    refine and_congr ?_ ?_
    · constructor
      · intro h
        have key : ∀ w ∈ H, f z (pt w) ∈ half ∧ f z (pt w) ∉ (c z).trace := by
          intro w hw
          obtain ⟨w', hw', he'⟩ := hbij.mapsTo ⟨w, hw, rfl⟩
          rw [← he']
          exact (hS w').1 (h hw')
        constructor
        · rintro ⟨n, p, ⟨hp1, hp2⟩, h0⟩
          exact hp2 (dist_eq_zero.1 h0 ▸ (key _ (Hn_sub n hp1)).1)
        · rintro ⟨n, p, ⟨hp1, hp2⟩, h0⟩
          exact (key _ (Hn_sub n hp1)).2 ⟨p.2, hp2, (dist_eq_zero.1 h0).symm⟩
      · rintro ⟨ha1, ha2⟩ w hw
        rw [hS]
        obtain ⟨_, ⟨w', hw', rfl⟩, he'⟩ := hbij.surjOn ((hpt w).1 hw)
        obtain ⟨n, hn⟩ := mem_Hn hw'
        rw [← he']
        constructor
        · by_contra h
          exact ha1 ⟨n, (w', f z (pt w')), ⟨hn, h⟩, dist_self _⟩
        · rintro ⟨u, hu, hue⟩
          exact ha2 ⟨n, (w', u), ⟨hn, hu⟩, by simp [hue]⟩
    · constructor
      · rintro h ⟨n, k, hk, h0⟩
        have p1 : 0 ≤ infDist (f z k) (onSphere (D z))ᶜ := infDist_nonneg
        have p2 := le_max_left 0 (1 / ((n:ℝ) + 1) - infDist (f z k) halfᶜ)
        have p3 := le_max_left 0 (1 / ((n:ℝ) + 1) - infDist (f z k) ((c z).run '' unitInterval))
        have q1 : infDist (f z k) (onSphere (D z))ᶜ = 0 := by linarith
        have q2 := le_max_right 0 (1 / ((n:ℝ) + 1) - infDist (f z k) halfᶜ)
        have q3 := le_max_right 0 (1 / ((n:ℝ) + 1) - infDist (f z k) ((c z).run '' unitInterval))
        have hn : (0:ℝ) < 1 / ((n:ℝ) + 1) := by positivity
        have hh : f z k ∈ half := by
          by_contra hh
          have := infDist_zero_of_mem (show f z k ∈ halfᶜ from hh)
          linarith
        have ht' : f z k ∉ (c z).trace := by
          intro ht'
          have := infDist_zero_of_mem (show f z k ∈ (c z).run '' unitInterval from ht')
          linarith
        obtain ⟨w, hw, hwk⟩ := hh
        have h7 : w ∈ points (D z) := by
          refine h ⟨?_, (hS w).2 ⟨?_, ?_⟩⟩
          · rw [hcl, himg]
            exact ⟨k, hk, hwk.symm⟩
          · exact ⟨w, hw, rfl⟩
          · rwa [show pt w = f z k from hwk]
        have := (mem_iff_pos _ _).1 ((hpt w).1 h7)
        rw [show pt w = f z k from hwk] at this
        linarith
      · intro h w hw
        obtain ⟨hw1, hw2⟩ := hw
        rw [hS] at hw2
        rw [hcl, himg] at hw1
        obtain ⟨k, hk, hkw⟩ := hw1
        rw [hpt]
        by_contra hnot
        have h1 : 0 < infDist (pt w) halfᶜ :=
          (isOpen_half.isClosed_compl.notMem_iff_infDist_pos ⟨pole, fun ⟨_, _, h⟩ =>
            OnePoint.coe_ne_infty _ h⟩).1 (not_not.2 hw2.1)
        have h2' : 0 < infDist (pt w) ((c z).run '' unitInterval) :=
          ((hI.image (continuous_run _)).isClosed.notMem_iff_infDist_pos htr).1 hw2.2
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min h1 h2')
        have h3' : infDist (pt w) (onSphere (D z))ᶜ = 0 := infDist_zero_of_mem hnot
        refine h ⟨n, k, hk, ?_⟩
        have l1 := hn.le.trans (min_le_left _ _)
        have l2 := hn.le.trans (min_le_right _ _)
        rw [hkw, h3', max_eq_left (sub_nonpos.2 l1), max_eq_left (sub_nonpos.2 l2)]
        simp
  -- the rays
  have hray : ∀ τ : Side, τ.physicalRay ⊆ closure half ∧ pt 0 ∉ τ.physicalRay ∧
      pole ∉ τ.physicalRay := by
    intro τ
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨r, -, rfl⟩
      exact real_mem_cl r
    · rintro ⟨r, hr, h⟩
      have h' : (r:ℂ) = 0 := OnePoint.coe_injective h
      rw [Complex.ofReal_eq_zero] at h'
      subst h'
      exact lt_irrefl (0:ℝ) (by simpa [Side.ray] using hr)
    · rintro ⟨r, -, h⟩
      exact OnePoint.coe_ne_infty _ h
  have h00 : pt 0 ∈ closure half := by simpa using real_mem_cl 0
  have hbase : B3 z → ((f z '' σ.physicalRay ⊆ σ.physicalRay) ↔ B9 z) := by
    intro _
    constructor
    · rintro h ⟨n, m, r, hr, h0⟩
      have h1 : f z (pt r) ∈ σ.physicalRay := h ⟨_, ⟨r, Rn_sub σ n hr, rfl⟩, rfl⟩
      rcases mul_eq_zero.1 h0 with h0 | h0
      · rcases mul_eq_zero.1 h0 with h0 | h0
        · exact (hray σ).2.1 (dist_eq_zero.1 h0 ▸ h1)
        · exact (hray σ).2.2 (dist_eq_zero.1 h0 ▸ h1)
      · rw [infDist_zero_of_mem h1] at h0
        have := (le_max_right 0 (1 / ((m:ℝ) + 1) - 0)).trans h0.le
        rw [sub_zero] at this
        exact absurd this (not_le.2 (by positivity))
    · rintro h _ ⟨_, ⟨r, hr, rfl⟩, rfl⟩
      change f z (pt r) ∈ σ.physicalRay
      obtain ⟨n, hn⟩ := (mem_Rn hr).exists
      by_contra hnot
      apply h
      by_cases hc' : f z (pt r) ∈ closure σ.physicalRay
      · refine ⟨n, 0, r, hn, ?_⟩
        rcases ray_closure σ hc' with h1 | h1 | h1
        · rw [h1]; simp
        · rw [h1]; simp
        · exact absurd h1 hnot
      · have hp : 0 < infDist (f z (pt r)) σ.physicalRay := by
          have hne : σ.physicalRay.Nonempty := ⟨_, r, hr, rfl⟩
          rw [← infDist_closure]
          exact (isClosed_closure.notMem_iff_infDist_pos hne.closure).1 hc'
        obtain ⟨m, hm⟩ := exists_nat_one_div_lt hp
        exact ⟨n, m, r, hn, by rw [max_eq_left (by linarith), mul_zero]⟩
  have hdis : Disjoint (f z '' σ.physicalRay) (c z).trace ↔ B10 z := by
    constructor
    · rintro h ⟨n, p, ⟨hp1, hp2⟩, h0⟩
      exact Set.disjoint_left.1 h ⟨_, ⟨p.1, Rn_sub σ n hp1, rfl⟩, rfl⟩
        ⟨p.2, hp2, (dist_eq_zero.1 h0).symm⟩
    · intro h
      refine Set.disjoint_left.2 ?_
      rintro _ ⟨_, ⟨r, hr, rfl⟩, rfl⟩ ⟨u, hu, hue⟩
      obtain ⟨n, hn⟩ := (mem_Rn hr).exists
      exact h ⟨n, (r, u), ⟨hn, hu⟩, dist_eq_zero.2 hue.symm⟩
  have harc : B3 z → (e z).Simple →
      (f z '' σ.opp.physicalRay = (e z).openTrace ↔ B12 z ∧ B13 z) := by
    intro h3 hsim
    have hinj := (inj z).1 h3
    have hopen : ∀ y, y ∈ (e z).openTrace ↔ y ∈ (e z).run '' unitInterval ∧
        y ≠ (e z).run 0 ∧ y ≠ (e z).run 1 := by
      intro y
      have m0 : (0:ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
      have m1 : (1:ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
      constructor
      · rintro ⟨u, hu, rfl⟩
        have hu' : u ∈ unitInterval := Ioo_subset_Icc_self hu
        exact ⟨⟨u, hu', rfl⟩, fun h => hu.1.ne' (hsim hu' m0 h),
          fun h => hu.2.ne (hsim hu' m1 h)⟩
      · rintro ⟨⟨u, hu, rfl⟩, h0, h1⟩
        refine ⟨u, ⟨lt_of_le_of_ne hu.1 fun h => h0 (by rw [h]),
          lt_of_le_of_ne hu.2 fun h => h1 (by rw [h])⟩, rfl⟩
    rw [Subset.antisymm_iff]
    refine and_congr ?_ ?_
    · constructor
      · rintro h ⟨n, m, r, hr, h0⟩
        have h1 := (hopen _).1 (h ⟨_, ⟨r, Rn_sub _ n hr, rfl⟩, rfl⟩)
        change f z (pt r) ∈ _ ∧ f z (pt r) ≠ _ ∧ f z (pt r) ≠ _ at h1
        rcases mul_eq_zero.1 h0 with h0 | h0
        · rcases mul_eq_zero.1 h0 with h0 | h0
          · exact h1.2.1 (dist_eq_zero.1 h0)
          · exact h1.2.2 (dist_eq_zero.1 h0)
        · rw [infDist_zero_of_mem h1.1] at h0
          have := (le_max_right 0 (1 / ((m:ℝ) + 1) - 0)).trans h0.le
          rw [sub_zero] at this
          exact absurd this (not_le.2 (by positivity))
      · rintro h _ ⟨_, ⟨r, hr, rfl⟩, rfl⟩
        change f z (pt r) ∈ (e z).openTrace
        obtain ⟨n, hn⟩ := (mem_Rn hr).exists
        rw [hopen]
        refine ⟨?_, fun h' => h ⟨n, 0, r, hn, by rw [h']; simp⟩,
          fun h' => h ⟨n, 0, r, hn, by rw [h']; simp⟩⟩
        by_contra hnot
        have hp : 0 < infDist (f z (pt r)) ((e z).run '' unitInterval) :=
          ((hI.image (continuous_run _)).isClosed.notMem_iff_infDist_pos
            ⟨_, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩).1 hnot
        obtain ⟨m, hm⟩ := exists_nat_one_div_lt hp
        exact h ⟨n, m, r, hn, by rw [max_eq_left (by linarith), mul_zero]⟩
    · have hsubI : ∀ m : ℕ, Icc (1 / ((m:ℝ) + 2)) (1 - 1 / ((m:ℝ) + 2)) ⊆ Ioo (0:ℝ) 1 := by
        intro m u hu
        have : (0:ℝ) < 1 / ((m:ℝ) + 2) := by positivity
        exact ⟨lt_of_lt_of_le this hu.1, lt_of_le_of_lt hu.2 (by linarith)⟩
      have hne : (f z '' closure σ.opp.physicalRay).Nonempty :=
        ⟨_, _, subset_closure ⟨σ.opp.sign, show 0 < σ.opp.sign * σ.opp.sign by
          cases σ <;> norm_num [Side.sign, Side.opp], rfl⟩, rfl⟩
      have hcl : IsClosed (f z '' closure σ.opp.physicalRay) :=
        (isClosed_closure.isCompact.image_of_continuousOn ((hfc z).mono hJ)).isClosed
      constructor
      · rintro h ⟨m, k, u, hu, h0⟩
        obtain ⟨y, hy, hye⟩ := h ⟨u, hsubI m hu, rfl⟩
        have hyc : y ∈ closure half := (hray _).1 hy
        rcases mul_eq_zero.1 h0 with h0 | h0
        · rcases mul_eq_zero.1 h0 with h0 | h0
          · have := hinj hyc h00 (hye.trans (dist_eq_zero.1 h0))
            exact (hray _).2.1 (this ▸ hy)
          · have := hinj hyc pole_mem_cl (hye.trans (dist_eq_zero.1 h0))
            exact (hray _).2.2 (this ▸ hy)
        · rw [infDist_zero_of_mem (show (e z).run u ∈ f z '' closure σ.opp.physicalRay from
            ⟨y, subset_closure hy, hye⟩)] at h0
          have := (le_max_right 0 (1 / ((k:ℝ) + 1) - 0)).trans h0.le
          rw [sub_zero] at this
          exact absurd this (not_le.2 (by positivity))
      · rintro h _ ⟨u, hu, rfl⟩
        obtain ⟨m, hm⟩ : ∃ m : ℕ, u ∈ Icc (1 / ((m:ℝ) + 2)) (1 - 1 / ((m:ℝ) + 2)) := by
          obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show 0 < min u (1 - u) from
            lt_min hu.1 (by linarith [hu.2]))
          have h1 : 1 / ((m:ℝ) + 2) ≤ 1 / ((m:ℝ) + 1) :=
            one_div_le_one_div_of_le (by positivity) (by linarith)
          exact ⟨m, by linarith [min_le_left u (1 - u)], by linarith [min_le_right u (1 - u)]⟩
        have h0 : (e z).run u ≠ f z (pt 0) := fun h' => h ⟨m, 0, u, hm, by rw [h']; simp⟩
        have h1 : (e z).run u ≠ f z pole := fun h' => h ⟨m, 0, u, hm, by rw [h']; simp⟩
        have h2 : (e z).run u ∈ f z '' closure σ.opp.physicalRay := by
          by_contra hnot
          have hp := (hcl.notMem_iff_infDist_pos hne).1 hnot
          obtain ⟨k, hk⟩ := exists_nat_one_div_lt hp
          exact h ⟨m, k, u, hm, by rw [max_eq_left (by linarith), mul_zero]⟩
        obtain ⟨y, hy, hye⟩ := h2
        rcases ray_closure _ hy with h' | h' | h'
        · exact absurd (h' ▸ hye).symm h0
        · exact absurd (h' ▸ hye).symm h1
        · exact ⟨y, h', hye⟩
  -- the calibration
  have hcal : (B2 z ∧ DifferentiableOn ℂ (g z) H) → B3 z →
      ((Lift H (g z) (a z) ∧ ∀ x ∈ σ.ray, Tendsto (a z) (𝓝[H] (x:ℂ)) (𝓝 0)) ↔
        B8 z ∧ B14 z) := by
    intro h2 _
    rw [cal z]
    refine and_congr_left' ?_
    constructor
    · rintro ⟨-, h⟩
      refine ⟨?_, fun q => (h _ (dh q).2).2⟩
      rintro ⟨n, w, hw, h0⟩
      exact (h w (Hn_sub n hw)).1 (norm_eq_zero.1 h0)
    · rintro ⟨h0, h1⟩
      refine ⟨hac z, fun w hw => ⟨fun h => ?_, ?_⟩⟩
      · obtain ⟨n, hn⟩ := mem_Hn hw
        exact h0 ⟨n, w, hn, by simp [h]⟩
      have hd : ContinuousOn (deriv (g z)) H := (h2.2.deriv hHo).continuousOn
      have h3' : EqOn (deriv (g z)) (fun w => (‖deriv (g z) w‖ : ℂ) * cis (a z w)) H := by
        have h4 : EqOn (deriv (g z)) (fun w => (‖deriv (g z) w‖ : ℂ) * cis (a z w))
            (range fun q => (dh q : ℂ)) := by
          rintro _ ⟨q, rfl⟩
          exact h1 q
        refine h4.of_subset_closure hd ?_ (by rintro _ ⟨q, rfl⟩; exact (dh q).2) ?_
        · refine (Complex.continuous_ofReal.comp_continuousOn hd.norm).mul ?_
          unfold cis
          exact Complex.continuous_exp.comp_continuousOn
            ((Complex.continuous_ofReal.comp_continuousOn (hac z)).mul continuousOn_const)
        · intro v hv
          have h5 := (TopologicalSpace.denseRange_denseSeq H) ⟨v, hv⟩
          rw [closure_subtype] at h5
          rwa [← range_comp] at h5
      exact h3' hw
  -- conclusion
  change (0 ≤ s z ∧ s z < t z ∧ t z ≤ 1 ∧ IsComp (H \ (c z).finiteTrace) (points (D z)) ∧
    StripChart (f z) (onSphere (D z)) ((c z).run (s z)) ((c z).run (t z)) ∧
    f z '' σ.physicalRay ⊆ σ.physicalRay ∧ Disjoint (f z '' σ.physicalRay) (c z).trace ∧
    f z '' σ.opp.physicalRay = (e z).openTrace ∧ (e z).Simple ∧
    (Lift H (g z) (a z) ∧ ∀ x ∈ σ.ray, Tendsto (a z) (𝓝[H] (x:ℂ)) (𝓝 0))) ↔ _
  simp only [mem_setOf_eq]
  constructor
  · rintro ⟨p1, p2, p3, pc, ps, pb, pd, pa, psim, pcal⟩
    obtain ⟨h2, h3, h4, h5, h6⟩ := hstrip.1 ps
    have hab := (hcomp h2 h3 h4 h5 h6).1 pc
    have h89 := (hcal h2 h3).1 pcal
    have h12 := (harc h3 psim).1 pa
    exact ⟨⟨p1, p2, p3⟩, ⟨h2, h89.1⟩, h3, h4, h5, h6, hab.1, hab.2, (hbase h3).1 pb, hdis.1 pd,
      psim, h12.1, h12.2, h89.2⟩
  · rintro ⟨⟨p1, p2, p3⟩, ⟨h2, h8⟩, h3, h4, h5, h6, ha', hb', h9, h10, hsim, h12, h13, h14⟩
    exact ⟨p1, p2, p3, (hcomp h2 h3 h4 h5 h6).2 ⟨ha', hb'⟩, hstrip.2 ⟨h2, h3, h4, h5, h6⟩,
      (hbase h3).2 h9, hdis.2 h10, (harc h3 hsim).2 ⟨h12, h13⟩, hsim, (hcal h2 h3).2 ⟨h8, h14⟩⟩

/-- `ofChord` is Borel on a measurable family of pockets and chords. -/
theorem measurableSet_ofChord {X : Type*} [MeasurableSpace X] {p : X → Pocket} {c : X → Curve}
    (hp : Measurable p) (hc : Measurable c) : MeasurableSet {x | (p x).ofChord (c x)} := by
  have hτ : Measurable fun x => ((p x).side, (p x).first, (p x).last, (p x).dom, (p x).chart,
      (p x).arg, decide (ContinuousOn (p x).chart (closure half) ∧ ContinuousOn (p x).arg H)) :=
    (comap_measurable _).comp hp
  have m1 := hτ.fst
  have m2 := hτ.snd.fst
  have m3 := hτ.snd.snd.fst
  have m4 := hτ.snd.snd.snd.fst
  have m5 := hτ.snd.snd.snd.snd.fst
  have m6 := hτ.snd.snd.snd.snd.snd.fst
  have m7 := hτ.snd.snd.snd.snd.snd.snd
  have hflag : MeasurableSet {x | ContinuousOn (p x).chart (closure half)
      ∧ ContinuousOn (p x).arg H} := by
    have h := m7 (measurableSet_singleton true)
    convert h using 1
    ext x
    simp
  have hσ : ∀ σ, MeasurableSet {x | (ContinuousOn (p x).chart (closure half)
      ∧ ContinuousOn (p x).arg H) ∧ (p x).side = σ} := fun σ =>
    hflag.inter (m1 (show MeasurableSet ({σ} : Set Side) from trivial))
  have he : {x | (p x).ofChord (c x)} = ⋃ σ ∈ ({Side.left, Side.right} : Set Side),
      Subtype.val '' {y : {x // (ContinuousOn (p x).chart (closure half)
        ∧ ContinuousOn (p x).arg H) ∧ (p x).side = σ} |
          (Pocket.mk σ (p y.1).first (p y.1).last (p y.1).dom (p y.1).chart
            (p y.1).arg).ofChord (c y.1)} := by
    ext x
    have hmk : Pocket.mk (p x).side (p x).first (p x).last (p x).dom (p x).chart (p x).arg
        = p x := rfl
    simp only [mem_setOf_eq, mem_iUnion]
    constructor
    · intro h
      refine ⟨(p x).side, ?_, ⟨x, ⟨?_, ?_⟩, rfl⟩, ?_, rfl⟩
      · cases (p x).side <;> simp
      · exact h.2.2.2.2.1.1.1.2
      · exact h.2.2.2.2.2.2.2.2.2.1.1
      · exact h
    · rintro ⟨σ, -, ⟨y, hy1, hy2⟩, hy, rfl⟩
      subst hy2
      exact hy
  rw [he]
  refine MeasurableSet.biUnion (Set.toFinite _).countable fun σ _ =>
    MeasurableSet.subtype_image (hσ σ) ?_
  have mv := measurable_subtype_coe (p := fun x => (ContinuousOn (p x).chart (closure half)
        ∧ ContinuousOn (p x).arg H) ∧ (p x).side = σ)
  let E := {x // (ContinuousOn (p x).chart (closure half)
    ∧ ContinuousOn (p x).arg H) ∧ (p x).side = σ}
  exact core (Z := E) σ (fun y : E => (p y.1).chart) (fun y : E => (p y.1).arg)
    (fun y : E => (p y.1).dom) (fun y : E => c y.1) (fun y : E => (p y.1).first)
    (fun y : E => (p y.1).last)
    (fun w => (measurable_pi_apply w).comp (m5.comp mv)) (fun y => y.2.1.1)
    (fun w => (measurable_pi_apply w).comp (m6.comp mv)) (fun y => y.2.1.2)
    (m4.comp mv) (hc.comp mv) (m2.comp mv) (m3.comp mv)

end IGBlueprint.Lib.N34_4.OfChordMeas

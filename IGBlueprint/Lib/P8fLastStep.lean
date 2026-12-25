import IGBlueprint.Lib.P8fLocality
import IGBlueprint.Lib.P8fExhaust
import IGBlueprint.Lib.N21_2GivenCondDistrib
import IGBlueprint.Lib.N27_3K1Fib
import IGBlueprint.Lib.N27_1FinCond
import IGBlueprint.Lib.N26_1FinField
import IGBlueprint.Lib.N21_3Clopen
import IGBlueprint.Lib.N25_4FinSel
import IGBlueprint.Lib.N25_3_NoPlaneGreen
import IGBlueprint.Lib.N24_2_FieldRead
import IGBlueprint.Lib.N25_1LocalExits
import IGBlueprint.Lib.N28_2FinFam
import IGBlueprint.Lib.N28_2FinMove
import IGBlueprint.Lib.N43_1FinHalf
import IGBlueprint.Lib.N22_1PrefixRead
import IGBlueprint.Lib.N22_1MarkovCore
import IGBlueprint.Lib.N22_1ExitRead
import IGBlueprint.Lib.N22_1FinPost
import IGBlueprint.Lib.N29_12FinGraph

/-!
The last step of the second line statements. Given the second line, the
field on the other side is a zero-boundary Gaussian field plus a harmonic
function of the line, and the exits of the first line from compact windows
are read from that field near the window. Hence, given the second line, the
first line read in windows exhausting that side has the law of the same
reading of a flow line of that field.
-/

noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory Metric
open scoped ENNReal NNReal Real Classical
open LQGMetric InteractingSLE.GFF

namespace IGBlueprint.Lib.P8f

open IGBlueprint IGBlueprint.Lib IGBlueprint.PrintedIV

/-! ## Reading the exit window -/

/-- The window near `V`, inside `O`, whose field gives the exit from `V`. -/
def locA {κ : ℝ} (hk : flowing κ) {V O : Window} (hV : exitWindow V O)
    (hO : properData O 0) : Window :=
  Classical.choose (exit_ray_local hk hV hO)

theorem locA_le {κ : ℝ} (hk : flowing κ) {V O : Window} (hV : exitWindow V O)
    (hO : properData O 0) : locA hk hV hO ≤ O :=
  (Classical.choose_spec (exit_ray_local hk hV hO)).1

/-- The reading of the line up to its exit of `V`. -/
def locG {κ : ℝ} (hk : flowing κ) {V O : Window} (hV : exitWindow V O)
    (hO : properData O 0) : Fld (locA hk hV hO) → PlaneRay :=
  Classical.choose (Classical.choose_spec (exit_ray_local hk hV hO)).2

theorem locG_spec {κ : ℝ} (hk : flowing κ) {V O : Window} (hV : exitWindow V O)
    (hO : properData O 0) :
    Measurable (locG hk hV hO) ∧
      ∀ (U : Window) (m : ℂ → ℝ), properData U m → O ≤ U →
        ∀ᵐ x ∂exitJoint (Seed.flow κ 0 0) m V U,
          x.1 = locG hk hV hO (restrictDist (locA hk hV hO) x.2) :=
  have h := Classical.choose_spec (Classical.choose_spec (exit_ray_local hk hV hO)).2
  ⟨h.1, h.2.1⟩

/-! ## Elementary facts -/

theorem ae_fst_of_ae_compProd {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [SFinite μ] {κ : Kernel α β} [IsMarkovKernel κ] {p : α → Prop}
    (h : ∀ᵐ z ∂μ ⊗ₘ κ, p z.1) : ∀ᵐ y ∂μ, p y := by
  set N := toMeasurable (μ ⊗ₘ κ) {z : α × β | ¬ p z.1} with hN
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have h0 : (μ ⊗ₘ κ) N = 0 := by rw [hN, measure_toMeasurable]; exact h
  rw [Measure.compProd_apply hNm,
    lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hNm)] at h0
  refine h0.mono fun y hy => by_contra fun hc => ?_
  have e : Prod.mk y ⁻¹' N = univ :=
    eq_univ_of_forall fun b => subset_toMeasurable _ _ (show ¬ p (y, b).1 from hc)
  have hy' : κ y (Prod.mk y ⁻¹' N) = 0 := hy
  rw [e, measure_univ] at hy'
  exact one_ne_zero hy'

theorem meas_glue {α β γ : Type*} [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSpace γ] {f : α × β → γ}
    (h : ∀ a, Measurable fun b => f (a, b)) : Measurable f := by
  intro s hs
  have e : f ⁻¹' s = ⋃ a, Prod.fst ⁻¹' {a} ∩ Prod.snd ⁻¹' ((fun b => f (a, b)) ⁻¹' s) := by
    ext ⟨a, b⟩; simp
  rw [e]
  exact MeasurableSet.iUnion fun a =>
    (measurable_fst (measurableSet_singleton a)).inter (measurable_snd (h a hs))

/-! ## The complement of the line -/

/-- The complement of the line in `D`, as a window. -/
def lineWin (D : Window) (y : OpenPath) : Window := win (lineCompl D y)

theorem points_lineWin (D : Window) (y : OpenPath) : points (lineWin D y) = lineCompl D y :=
  points_win_open (isOpen_lineCompl D y)

theorem measurable_lineWin (D : Window) : Measurable (lineWin D) := by
  refine measurable_generateFrom fun B hB => ?_
  obtain ⟨U, hU, rfl⟩ := hB
  have e : lineWin D ⁻¹' {V : Window | (U \ points V).Nonempty} =
      {y : OpenPath | U ⊆ lineCompl D y}ᶜ := by
    ext y
    simp only [mem_preimage, mem_setOf_eq, mem_compl_iff, points_lineWin, diff_nonempty]
  rw [e]
  refine MeasurableSet.compl ?_
  obtain ⟨F, hFc, hFU, hFun, hmono⟩ := hU.exists_iUnion_isClosed
  have e2 : {y : OpenPath | U ⊆ lineCompl D y} =
      ⋂ n : ℕ, {y : OpenPath | F n ∩ closedBall 0 n ⊆ lineCompl D y} := by
    ext y
    simp only [mem_setOf_eq, mem_iInter]
    refine ⟨fun h n => inter_subset_left.trans ((hFU n).trans h), fun h w hw => ?_⟩
    rw [← hFun] at hw
    obtain ⟨n, hn⟩ := mem_iUnion.1 hw
    obtain ⟨m, hm⟩ := exists_nat_ge ‖w‖
    refine h (max n m) ⟨hmono (le_max_left _ _) hn, ?_⟩
    rw [mem_closedBall, dist_zero_right]
    exact hm.trans (by exact_mod_cast le_max_right n m)
  rw [e2]
  exact MeasurableSet.iInter fun n =>
    measurableSet_subset_lineCompl D ((isCompact_closedBall _ _).inter_left (hFc n))

theorem mem_side_iff (D : Window) (z : ℂ) (y : OpenPath) :
    z ∈ points (otherSide D z y) ↔ z ∈ lineCompl D y := by
  rw [points_otherSide]
  exact ⟨fun h => connectedComponentIn_subset _ _ h, fun h => mem_connectedComponentIn h⟩

theorem measurableSet_mem_side (D : Window) (z : ℂ) :
    MeasurableSet {y : OpenPath | z ∈ points (otherSide D z y)} := by
  have e : {y : OpenPath | z ∈ points (otherSide D z y)} = {y | {z} ⊆ lineCompl D y} := by
    ext y
    rw [mem_setOf_eq, mem_side_iff, mem_setOf_eq, singleton_subset_iff]
  rw [e]
  exact measurableSet_subset_lineCompl D isCompact_singleton

theorem compact_subset_gU {S K : Set ℂ} (hS : IsOpen S) (hK : IsCompact K) (hKS : K ⊆ S) :
    ∀ᶠ m in atTop, K ⊆ gU m (gT S m) := by
  obtain ⟨δ, hδ, hsub⟩ := hK.exists_cthickening_subset_open hS hKS
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  have t2 : Tendsto (fun m : ℕ => (2 : ℝ) ^ m) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  filter_upwards [t2.eventually_ge_atTop (5 / δ), t2.eventually_ge_atTop (R + 1)] with m hm hmR
  intro k hk
  have h2 : (0 : ℝ) < 2 ^ m := by positivity
  obtain ⟨s, hs, hs1, hs2⟩ := near_gp m k
  refine mem_iUnion₂.2 ⟨s, Finset.mem_filter.2 ⟨?_, ?_⟩, mem_ball.2 hs⟩
  · have hk' : ‖k‖ ≤ R := by simpa using hR hk
    have coord (b : ℤ) (x : ℝ) (hx : |x| ≤ R) (h : |(b : ℝ) - x * 2 ^ m| ≤ 1 / 2) :
        |b| ≤ 4 ^ (m + 1) := by
      have h1 : |x * 2 ^ m| ≤ R * 2 ^ m := by
        rw [abs_mul, abs_of_pos h2]; exact mul_le_mul_of_nonneg_right hx h2.le
      have h3 : |(b : ℝ)| ≤ R * 2 ^ m + 1 := by
        have := abs_sub_abs_le_abs_sub (b : ℝ) (x * 2 ^ m); linarith
      have h4 : (4 : ℝ) ^ (m + 1) = 4 * (2 ^ m * 2 ^ m) := by
        rw [pow_succ, show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]; ring
      have h5 : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ one_le_two
      have h6 : |(b : ℝ)| ≤ (4 : ℝ) ^ (m + 1) := by
        rw [h4]
        nlinarith [mul_le_mul_of_nonneg_right (show R ≤ 2 ^ m by linarith) h2.le]
      exact_mod_cast h6
    exact Finset.mem_product.2
      ⟨Finset.mem_Icc.2 (abs_le.1 (coord _ _ ((Complex.abs_re_le_norm k).trans hk') hs1)),
        Finset.mem_Icc.2 (abs_le.1 (coord _ _ ((Complex.abs_im_le_norm k).trans hk') hs2))⟩
  · refine fun x hx => hsub (mem_cthickening_of_dist_le x k δ K hk ?_)
    have h1 : dist x k ≤ 4 / 2 ^ m + 1 / 2 ^ m :=
      (dist_triangle x (gp m s) k).trans
        (add_le_add (mem_closedBall.1 hx) (by rw [dist_comm]; exact hs.le))
    refine h1.trans ?_
    rw [← add_div, div_le_iff₀ h2]
    rw [div_le_iff₀ hδ] at hm
    linarith

/-! ## The conditional law of the field on the other side -/

/-- A countable family of tests of `D`, dense in the tests of every smaller window. -/
def sTest (D : Window) (i : ℕ × Finset (ℤ × ℤ) × ℕ × ℕ) : Test D :=
  asTest D ⇑(distGen (win (gU i.1 i.2.1)) i.2.2)

theorem ae_side_char (D : Window) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (e : Ω → OpenPath) (he : AEMeasurable e P) (g : Ω → Fld D)
    (K : Kernel OpenPath (Fld D)) [IsMarkovKernel K] (hK : Given P e g K)
    (M : OpenPath → Fld D) (hM : Measurable M)
    (hG : GreenGiven P (readSigma P e) g (fun x => M (e x)) (fun x => lineCompl D (e x))) :
    ∀ᵐ y ∂P.map e, ∀ i, ∫ f, cis (f (sTest D i)) ∂K y =
      charGaussian (M y (sTest D i)) (greenCov (lineCompl D y) (sTest D i) (sTest D i)) := by
  have : Nonempty (Fld D) := ⟨0⟩
  rw [ae_all_iff]; intro i
  have hm : Measurable fun f : Fld D => cis (f (sTest D i)) :=
    N27_1Fin.cis_cont.measurable.comp (measurable_distOn_apply (sTest D i))
  have h2 : Measurable fun y => greenCov (lineCompl D y) (sTest D i) (sTest D i) := by
    have h3 := (N25_4Fin.measurable_gc (sTest D i)).comp (measurable_lineWin D)
    have e3 : (fun y => greenCov (lineCompl D y) (sTest D i) (sTest D i)) =
        (fun V : Window => greenCov (points V) (sTest D i) (sTest D i)) ∘ lineWin D := by
      funext y
      simp only [Function.comp_apply, points_lineWin]
    rw [e3]; exact h3
  have hcc : Continuous fun q : ℝ × ℝ => charGaussian q.1 q.2 := by
    unfold charGaussian; fun_prop
  have hs : MeasurableSet {y | ∫ f, cis (f (sTest D i)) ∂K y =
      charGaussian (M y (sTest D i)) (greenCov (lineCompl D y) (sTest D i) (sTest D i))} :=
    measurableSet_eq_fun (hm.stronglyMeasurable.integral_kernel (κ := K)).measurable
      (hcc.measurable.comp (((measurable_distOn_apply (sTest D i)).comp hM).prodMk h2))
  refine (ae_map_iff he hs).2 ?_
  filter_upwards [N27_3K1.fib_condExp hK hm fun f => (N24_2.norm_cis_one _).le,
    hG.2.2 (sTest D i)] with x h4 h5
  rw [← h4, h5]

theorem side_law_at (D : Window) (z : ℂ) (y : OpenPath) (μ : Measure (Fld D))
    [IsProbabilityMeasure μ] (T : Fld D) (m : ℂ → ℝ)
    (hadm : LQGMetric.ZBAdmissible (lineWin D y))
    (hm : Harmonic (lineCompl D y) m) (hrep : Represents T (lineCompl D y) m)
    (hchar : ∀ i, ∫ f, cis (f (sTest D i)) ∂μ =
      charGaussian (T (sTest D i)) (greenCov (lineCompl D y) (sTest D i) (sTest D i))) :
    μ.map (restrictField (otherSide D z y)) = gffLaw (otherSide D z y) m := by
  set S := otherSide D z y with hSdef
  have hSp : points S = connectedComponentIn (lineCompl D y) z := points_otherSide D z y
  have hSsub : points S ⊆ lineCompl D y := hSp ▸ connectedComponentIn_subset _ _
  have hSL : S ≤ lineWin D y := by
    show points S ⊆ points (lineWin D y)
    rw [points_lineWin]; exact hSsub
  have hSD : S ≤ D := show points S ⊆ points D from hSsub.trans diff_subset
  have hS' : LQGMetric.ZBAdmissible S := InteractingSLE.GFF.zbAdmissible_mono hSL hadm
  have hloc : LocallyIntegrableOn m (points S) :=
    (N25_2.continuousOn_of_harmonic (hm.mono hSsub)).locallyIntegrableOn S.isOpen.measurableSet
  have hh := N2_3R.measurable_restrictField hSD
  refine N27_1Fin.map_eq_gff hS' hloc
    (N26_1Fin.gff_of_char (P := μ) (h := restrictField S) hS' hloc hh fun φ => ?_)
  simp_rw [N2_3R.restrictField_apply hSD]
  obtain ⟨n, hn⟩ := (compact_subset_gU S.isOpen φ.hasCompactSupport φ.tsupport_subset).exists
  set T' := gT (points S) n with hT'
  set C : Window := win (gU n T') with hCdef
  have hC : points C = gU n T' := points_win_open (isOpen_gU _ _)
  have hCS : C ≤ S := show points C ⊆ points S by rw [hC]; exact gU_subset _ _
  have hCL : C ≤ lineWin D y := hCS.trans hSL
  have hCD : C ≤ D := hCS.trans hSD
  set φ' : Test C := asTest C φ with hφ'
  have eφ' : ⇑φ' = ⇑φ := N2_3.coe_asTest φ (hC ▸ hn)
  obtain ⟨j, hj⟩ := N27_1Fin.exists_seq_test φ'
  have ecoe : ∀ (U : Window), C ≤ U → ∀ ψ : Test C, ⇑(N2_3R.incl C U ψ) = ⇑ψ := by
    intro U hCU ψ
    funext w
    simp [N2_3R.incl, TestFunction.monoCLM_apply, hCU]
  have eD : ⇑(asTest D φ) = ⇑φ :=
    N2_3.coe_asTest φ (φ.tsupport_subset.trans (show points S ⊆ points D from hSD))
  have einclD : N2_3R.incl C D φ' = asTest D φ := by
    refine DFunLike.coe_injective ?_
    rw [ecoe D hCD, eD, eφ']
  have eseq : ∀ i, sTest D (n, T', j i) = N2_3R.incl C D (distGen C (j i)) :=
    fun i => N2_3R.asTest_eq hCD (distGen C (j i))
  have hconv : Tendsto (fun i => sTest D (n, T', j i)) atTop (𝓝 (asTest D φ)) := by
    rw [← einclD]
    refine (((N2_3R.incl C D).continuous.tendsto φ').comp hj).congr fun i => (eseq i).symm
  have h8 : Tendsto (fun i => ∫ f, cis (f (sTest D (n, T', j i))) ∂μ) atTop
      (𝓝 (∫ f, cis (f (asTest D φ)) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) (fun k => ?_)
      (integrable_const _) (fun k => ae_of_all _ fun f => (N24_2.norm_cis_one _).le)
      (ae_of_all _ fun f => ?_)
    · exact (N27_1Fin.cis_cont.measurable.comp (measurable_distOn_apply _)).aestronglyMeasurable
    · exact (N27_1Fin.cis_cont.tendsto _).comp ((f.continuous.tendsto _).comp hconv)
  have h6 : Tendsto (fun i => T (sTest D (n, T', j i))) atTop (𝓝 (T (asTest D φ))) :=
    (T.continuous.tendsto _).comp hconv
  have h5 : Tendsto (fun i => greenCov (lineCompl D y) (sTest D (n, T', j i))
      (sTest D (n, T', j i))) atTop (𝓝 (greenCov (lineCompl D y) φ φ)) := by
    have h := N27_1Fin.tendsto_cov (U := lineWin D y) (A := lineWin D y) hadm le_rfl
      (((N2_3R.incl C (lineWin D y)).continuous.tendsto φ').comp hj)
    rw [points_lineWin] at h
    have e1 : ⇑(N2_3R.incl C (lineWin D y) φ') = ⇑φ := by rw [ecoe _ hCL, eφ']
    have e2 : ∀ i, ⇑(N2_3R.incl C (lineWin D y) (distGen C (j i))) =
        ⇑(sTest D (n, T', j i)) := fun i => by
      rw [ecoe _ hCL, eseq, ecoe _ hCD]
    rw [e1] at h
    refine h.congr fun i => ?_
    simp only [Function.comp_apply]
    rw [e2]
  have hcc : Continuous fun q : ℝ × ℝ => charGaussian q.1 q.2 := by
    unfold charGaussian; fun_prop
  have h7 := (hcc.tendsto _).comp (h6.prodMk_nhds h5)
  have key : ∫ f, cis (f (asTest D φ)) ∂μ =
      charGaussian (T (asTest D φ)) (greenCov (lineCompl D y) φ φ) :=
    tendsto_nhds_unique h8 (h7.congr fun i => (hchar (n, T', j i)).symm)
  have hT : T (asTest D φ) = ∫ w, m w * φ w := by
    rw [hrep (asTest D φ) (by rw [eD]; exact φ.tsupport_subset.trans hSsub), eD]
  have hcov : greenCov (lineCompl D y) φ φ = greenCov (points S) φ φ := by
    have hVo := isOpen_lineCompl D y
    have hrest : IsOpen (lineCompl D y \ points S) := by
      refine isOpen_iff_mem_nhds.2 fun w hw => mem_of_superset
        (hVo.connectedComponentIn.mem_nhds (mem_connectedComponentIn hw.1)) fun v hv => ?_
      refine ⟨connectedComponentIn_subset _ _ hv, fun hv' => hw.2 ?_⟩
      rw [hSp] at hv' ⊢
      rw [connectedComponentIn_eq hv', ← connectedComponentIn_eq hv]
      exact mem_connectedComponentIn hw.1
    exact N21_3.zeroGFFTestCov_eq_of_isClopen_general S.isOpen hSsub hrest
      fun w hw => image_eq_zero_of_notMem_tsupport fun h => hw (φ.tsupport_subset h)
  rw [key, hT, hcov]

/-! ## The reading of the line as a measurable function of the field -/

/-- The exit from `V`, read from the field near `V`. -/
def lray {κ : ℝ} (hk : flowing κ) (V O : Window) {E : Window} (f : Fld E) : PlaneRay :=
  if h : exitWindow V O ∧ properData O 0 then
    locG hk h.1 h.2 (restrictDist (locA hk h.1 h.2) f)
  else ⟨fun _ => 0, fun _ => 0, fun _ => 0⟩

theorem measurable_lray {κ : ℝ} (hk : flowing κ) (V O E : Window) :
    Measurable fun f : Fld E => lray hk V O f := by
  by_cases h : exitWindow V O ∧ properData O 0
  · have e : (fun f : Fld E => lray hk V O f) =
        fun f => locG hk h.1 h.2 (restrictDist (locA hk h.1 h.2) f) :=
      funext fun f => dif_pos h
    rw [e]
    exact (locG_spec hk h.1 h.2).1.comp (measurable_restrictDist _)
  · have e : (fun f : Fld E => lray hk V O f) =
        fun _ => (⟨fun _ => 0, fun _ => 0, fun _ => 0⟩ : PlaneRay) :=
      funext fun f => dif_neg h
    rw [e]
    exact measurable_const

theorem measurable_turnIdx : Measurable N22_1Fin.turn := by
  refine measurable_to_countable' fun n => ?_
  have e : N22_1Fin.turn ⁻¹' {n} = {u | u = fracTurn u + n * fullTurn} := by
    ext u; exact N22_1Fin.turn_eq_iff u n
  rw [e]
  exact measurableSet_eq_fun measurable_id (N22_1Fin.measurable_fracTurn.add_const _)

/-- A measurable version of the exit path and exit integer. -/
def rdV (V : Window) (z : ℂ) (r : PlaneRay) : Curve × ℤ :=
  ((N22_1.prefixRead ((N20_0.planeContinuous r).exitTime V, r)).map (translate z),
    N22_1Fin.turn ((N20_0.planeContinuous r).U ((N20_0.planeContinuous r).exitTime V)))

theorem measurable_rdV (V : Window) (z : ℂ) : Measurable (rdV V z) := by
  refine Measurable.prodMk ?_ ?_
  · exact (N29_12Fin.measurable_translated z).comp
      (N22_1.measurable_prefixRead.comp
        ((N22_1.measurable_exitTime_version V).prodMk measurable_id))
  · exact measurable_turnIdx.comp
      (N20_0.measurable_planeEval N20_0.measurable_planeContinuous N20_0.planeContinuous_cont
        (N22_1.measurable_exitTime_version V)).1

theorem rdV_eq (V : Window) (z : ℂ) {r : PlaneRay} (hr : r ∈ N22_1.PrefixRegular) :
    rdV V z r = ((r.exitPath V).map (translate z), r.index (r.exitTime V)) := by
  have hc : r ∈ N20_0.planeCont := hr.1
  have hp : N20_0.planeContinuous r = r := if_pos hc
  unfold rdV
  rw [hp, N22_1.prefixRead_eq hr]
  rfl

/-- The reading of the line in the windows `c (k y n)`. -/
def rd {κ : ℝ} (hk : flowing κ) (c : ℕ → Window) (k : OpenPath → ℕ → ℕ) (z : ℂ) {E : Window}
    (p : OpenPath × Fld E) : OpenPath × (ℕ → ℤ) :=
  (fun n => (rdV (c (k p.1 n)) z (lray hk (c (k p.1 n)) (c (k p.1 (n+1))) p.2)).1,
   fun n => (rdV (c (k p.1 n)) z (lray hk (c (k p.1 n)) (c (k p.1 (n+1))) p.2)).2)

theorem measurable_index_pair {E : Window} (k : OpenPath → ℕ → ℕ)
    (hkm : ∀ n, Measurable fun y => k y n) (n : ℕ) :
    Measurable fun p : OpenPath × Fld E => ((k p.1 n, k p.1 (n+1)), p.2) :=
  (((hkm n).comp measurable_fst).prodMk ((hkm (n+1)).comp measurable_fst)).prodMk measurable_snd

/-- Measurability of a reading chosen by two measurable indices of the path. -/
theorem measurable_at_indices {E : Window} {β : Type*} [MeasurableSpace β] (k : OpenPath → ℕ → ℕ)
    (hkm : ∀ n, Measurable fun y => k y n) (n : ℕ) (F : ℕ → ℕ → Fld E → β)
    (hF : ∀ a b, Measurable (F a b)) :
    Measurable fun p : OpenPath × Fld E => F (k p.1 n) (k p.1 (n+1)) p.2 := by
  have hG : Measurable fun q : (ℕ × ℕ) × Fld E => F q.1.1 q.1.2 q.2 :=
    meas_glue (f := fun q : (ℕ × ℕ) × Fld E => F q.1.1 q.1.2 q.2) fun a => hF a.1 a.2
  exact hG.comp (measurable_index_pair k hkm n)

theorem measurable_rd {κ : ℝ} (hk : flowing κ) (c : ℕ → Window) (k : OpenPath → ℕ → ℕ)
    (hkm : ∀ n, Measurable fun y => k y n) (z : ℂ) (E : Window) :
    Measurable (rd hk c k z (E := E)) := by
  have h (n : ℕ) : Measurable fun p : OpenPath × Fld E =>
      rdV (c (k p.1 n)) z (lray hk (c (k p.1 n)) (c (k p.1 (n+1))) p.2) :=
    measurable_at_indices k hkm n (fun a b f => rdV (c a) z (lray hk (c a) (c b) f))
      fun a b => (measurable_rdV (c a) z).comp (measurable_lray hk (c a) (c b) E)
  exact (measurable_pi_iff.2 fun n => (h n).fst).prodMk (measurable_pi_iff.2 fun n => (h n).snd)

theorem measurableSet_good_rays {κ : ℝ} (hk : flowing κ) (c : ℕ → Window) (k : OpenPath → ℕ → ℕ)
    (hkm : ∀ n, Measurable fun y => k y n) (E : Window) :
    MeasurableSet {p : OpenPath × Fld E |
      ∀ n, lray hk (c (k p.1 n)) (c (k p.1 (n+1))) p.2 ∈ N22_1.PrefixRegular} := by
  have h (n : ℕ) : Measurable fun p : OpenPath × Fld E =>
      lray hk (c (k p.1 n)) (c (k p.1 (n+1))) p.2 := by
    have ha (a : ℕ × ℕ) : Measurable fun f : Fld E => lray hk (c a.1) (c a.2) f :=
      measurable_lray hk (c a.1) (c a.2) E
    have hG : Measurable fun q : (ℕ × ℕ) × Fld E => lray hk (c q.1.1) (c q.1.2) q.2 :=
      meas_glue (f := fun q : (ℕ × ℕ) × Fld E => lray hk (c q.1.1) (c q.1.2) q.2) ha
    exact hG.comp (measurable_index_pair k hkm n)
  rw [setOf_forall]
  exact MeasurableSet.iInter fun n => h n N22_1.measurableSet_prefixRegular

theorem around_mono {S D : Window} (z : ℂ) (h : S ≤ D) : around S z ≤ around D z :=
  fun _ hw => N25_1Fin.mem_around.2 (h (N25_1Fin.mem_around.1 hw))

theorem restrictDist_move {A S D : Window} (z : ℂ) (c : ℝ) (hSD : S ≤ D) (hA : A ≤ around S z)
    (b : Fld D) :
    restrictDist A (moveField (around D z) z c b) =
      restrictDist A (moveField (around S z) z c (restrictField S b)) := by
  refine ContinuousLinearMap.ext fun φ => ?_
  show moveField (around D z) z c b (testIncl A (around D z) φ)
    = moveField (around S z) z c (restrictField S b) (testIncl A (around S z) φ)
  rw [N28_2Fin.moveField_apply N28_2Fin.around_maps,
    N28_2Fin.moveField_apply N28_2Fin.around_maps, N2_3R.restrictField_apply hSD]
  have e1 : ⇑(testIncl A (around D z) φ) = ⇑φ :=
    coe_testIncl (hA.trans (around_mono z hSD)) φ
  have e2 : ⇑(testIncl A (around S z) φ) = ⇑φ := coe_testIncl hA φ
  have e3 : ∀ X : Window, ∀ hX : ∀ w ∈ points (around X z), w + z ∈ points X,
      ∀ ψ : Test (around X z), ⇑(N28_2Fin.bk z hX ψ) = fun w => ψ (w - z) :=
    fun _ _ _ => rfl
  have e4 : asTest D ⇑(N28_2Fin.bk z N28_2Fin.around_maps (testIncl A (around S z) φ)) =
      N28_2Fin.bk z N28_2Fin.around_maps (testIncl A (around D z) φ) := by
    refine DFunLike.coe_injective ?_
    rw [N2_3.coe_asTest _ ((N28_2Fin.bk z N28_2Fin.around_maps
      (testIncl A (around S z) φ)).tsupport_subset.trans (show points S ⊆ points D from hSD)),
      e3, e3, e1, e2]
  have e5 : mass (testIncl A (around D z) φ) = mass (testIncl A (around S z) φ) := by
    unfold mass
    rw [e1, e2]
  rw [e4, e5]

theorem lray_move {κ : ℝ} (hk : flowing κ) {V O S D : Window} (z : ℂ) (c : ℝ) (hSD : S ≤ D)
    (h : exitWindow V O ∧ properData O 0) (hO : O ≤ around S z) (b : Fld D) :
    lray hk V O (moveField (around D z) z c b) =
      lray hk V O (moveField (around S z) z c (restrictField S b)) := by
  unfold lray
  rw [dif_pos h, dif_pos h, restrictDist_move z c hSD ((locA_le hk h.1 h.2).trans hO) b]

theorem windows_of_exhausts {U : Window} {W : ℕ → Window} (hX : Exhausts U W) (n : ℕ) :
    (exitWindow (W n) (W (n+1)) ∧ properData (W (n+1)) 0) ∧ W (n+1) ≤ U ∧
      exitWindow (W n) U := by
  have h1 := hX.1 n
  have h2 := (hX.1 (n+1)).1
  have hb : Bornology.IsBounded (points (W (n+1))) := h2.2.2.1.isBounded.subset subset_closure
  have hadm : LQGMetric.ZBAdmissible (W (n+1)) := LQGMetric.zbAdmissible_of_isBounded hb
  have hne : W (n+1) ≠ ⊤ := fun h => N25_3.NoPlaneGreen (h ▸ hadm)
  refine ⟨⟨⟨h1.1.1, h1.1.2.1, h1.2⟩, ⟨⟨0, h2.1⟩, hadm⟩, h2.2.1, h2.1, hne, ?_⟩,
    subset_closure.trans h2.2.2.2, h1.1⟩
  exact fun w _ => ⟨contDiffAt_const, Eventually.of_forall fun x =>
    congrFun (InnerProductSpace.laplacian_const (c := (0 : ℝ))) x⟩

/-- Under the law over the side, the reading is the exit of the line. -/
theorem ae_reading_side {κ : ℝ} (hk : flowing κ) {S : Window} {m : ℂ → ℝ} {z : ℂ} (c : ℝ)
    (hGr : Greenian S) (hne : S ≠ ⊤) (hconn : IsConnected (points S))
    (hm : Harmonic (points S) m) (hz : z ∈ points S) {V O : Window}
    (h : exitWindow V O ∧ properData O 0) (hOU : O ≤ around S z)
    (hVU : exitWindow V (around S z)) :
    ∀ᵐ x ∂maximal (Seed.flow κ 0 0) (around S z) (fun w => m (w + z) + c),
      Ray.stop (around S z) V x.1 = lray hk V O x.2 ∧ lray hk V O x.2 ∈ N22_1.PrefixRegular := by
  have E := N43_1Fin.exitLaws_around (m := m) hk hGr hne hconn hm hz c
  have hlaw := N25_1Fin.law_stop (P := maximal (Seed.flow κ 0 0) (around S z)
      (fun w => m (w + z) + c)) (γ := Prod.fst) (X := Prod.snd) E
    ⟨measurable_id.aemeasurable, Measure.map_id⟩ hVU
  have t1 := (locG_spec hk h.1 h.2).2 _ _ E.data hOU
  have t2 : ∀ᵐ w ∂exitJoint (Seed.flow κ 0 0) (fun w => m (w + z) + c) V (around S z),
      w.1 ∈ N22_1.PrefixRegular := by
    filter_upwards [(E.pres V hVU).2.1] with w hw
    exact N22_1.prefixRegular_of_cont (N22_1.continuous_stopped_plane hw.1 hw.2.1) hw.2.1.1.1
  rw [← hlaw.2] at t1 t2
  filter_upwards [ae_of_ae_map hlaw.1 t1, ae_of_ae_map hlaw.1 t2] with x h1 h2
  have e : lray hk V O x.2 = locG hk h.1 h.2 (restrictDist (locA hk h.1 h.2) x.2) := dif_pos h
  refine ⟨h1.trans e.symm, ?_⟩
  rw [e, ← h1]
  exact h2

/-! ## The last step -/

theorem last_step {κ : ℝ} (hk : flowing κ) (D : Window) (z₁ : ℂ) (hz : z₁ ∈ points D) (θ : ℝ)
    (c : ℕ → Window) (k : OpenPath → ℕ → ℕ) (hkm : ∀ n, Measurable fun y => k y n)
    (hW : SideExhausts D z₁ (fun y n => c (k y n)))
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → OpenPath) (he : AEMeasurable e P) (g : Ω → Fld D) (hg : AEMeasurable g P)
    (a : Ω → Ray) (M : OpenPath → Fld D) (hM : Measurable M)
    (hside : ∀ᵐ x ∂P, z₁ ∈ points (otherSide D z₁ (e x)))
    (hA : ∀ᵐ y ∂P.map e, ∀ A : Window, points A = lineCompl D y → LQGMetric.ZBAdmissible A)
    (hH : ∀ᵐ y ∂P.map e, HarmonicDist (M y) (lineCompl D y))
    (hG : GreenGiven P (readSigma P e) g (fun x => M (e x)) (fun x => lineCompl D (e x)))
    (hread : ∀ (V O : Window) (hV : exitWindow V O) (hO : properData O 0),
      ∀ᵐ x ∂P, O ≤ around (otherSide D z₁ (e x)) z₁ →
        Ray.stop (around D z₁) V (a x) =
          locG hk hV hO (restrictDist (locA hk hV hO)
            (moveField (around D z₁) z₁ (θ * (Seed.flow κ 0 0).σ) (g x)))) :
    let W := fun y n => c (k y n)
    let R := fun x => cutReading D z₁ (W (e x)) (a x)
    AEMeasurable R P ∧
    ∃ Q₀ : Kernel OpenPath (OpenPath × (ℕ → ℤ)), IsMarkovKernel Q₀ ∧
      P.map (fun x => (e x, R x)) = (P.map e).compProd Q₀ ∧
      ∀ᵐ y ∂P.map e, z₁ ∈ points (otherSide D z₁ y) →
        ∃ m : ℂ → ℝ, let bU := Background.proper (otherSide D z₁ y) m
          bU.fits (Seed.flow κ 0 0) ∧
          ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (Q : Measure Ω') (h' : Ω' → Fld bU.U)
            (γ' : Ω' → Ray),
            IsProbabilityMeasure Q ∧ HasLawOn Q h' bU.law ∧
              RaySample bU (Seed.flow κ 0 0) Q z₁ θ h' γ' ∧
              Q₀ y = Q.map (fun x => cutReading bU.U z₁ (W y) (γ' x)) := by
  intro W R
  have : StandardBorelSpace (Fld D) := LQGMetric.standardBorelSpace_distOn D
  have : Nonempty (Fld D) := ⟨0⟩
  have : IsProbabilityMeasure (P.map e) := (Measure.isProbabilityMeasure_map_iff he).2 inferInstance
  set K := condDistrib g e P with hKdef
  have hK : Given P e g K := N21_2.given_condDistrib he hg
  set c₀ := θ * (Seed.flow κ 0 0).σ with hc₀
  set mv : Fld D → Fld (around D z₁) := moveField (around D z₁) z₁ c₀ with hmvdef
  have hmv : Measurable mv := N28_2Fin.measurable_moveField N28_2Fin.around_maps
  set F' : OpenPath × Fld D → OpenPath × (ℕ → ℤ) := fun q => rd hk c k z₁ (q.1, mv q.2) with hF'def
  have hF' : Measurable F' := (measurable_rd hk c k hkm z₁ _).comp
    (measurable_fst.prodMk (hmv.comp measurable_snd))
  have hsy : ∀ᵐ y ∂P.map e, z₁ ∈ points (otherSide D z₁ y) :=
    (ae_map_iff he (measurableSet_mem_side D z₁)).2 hside
  have hch := ae_side_char D P e he g K hK M hM hG
  have hgood : ∀ᵐ y ∂P.map e, ∃ m : ℂ → ℝ, z₁ ∈ points (otherSide D z₁ y) ∧
      Greenian (otherSide D z₁ y) ∧ otherSide D z₁ y ≠ ⊤ ∧
      IsConnected (points (otherSide D z₁ y)) ∧ Harmonic (points (otherSide D z₁ y)) m ∧
      (K y).map (restrictField (otherSide D z₁ y)) = gffLaw (otherSide D z₁ y) m := by
    filter_upwards [hsy, hch, hA, hH] with y h1 h2 h3 h4
    obtain ⟨m, hm, hrep⟩ := h4
    have hadm : LQGMetric.ZBAdmissible (lineWin D y) := h3 _ (points_lineWin D y)
    have hp : points (otherSide D z₁ y) = connectedComponentIn (lineCompl D y) z₁ :=
      points_otherSide D z₁ y
    have hsub : points (otherSide D z₁ y) ⊆ lineCompl D y := hp ▸ connectedComponentIn_subset _ _
    have hSL : otherSide D z₁ y ≤ lineWin D y := by
      show points (otherSide D z₁ y) ⊆ points (lineWin D y)
      rw [points_lineWin]; exact hsub
    have hS' : LQGMetric.ZBAdmissible (otherSide D z₁ y) :=
      InteractingSLE.GFF.zbAdmissible_mono hSL hadm
    refine ⟨m, h1, ⟨⟨z₁, h1⟩, hS'⟩, fun h => N25_3.NoPlaneGreen (h ▸ hS'), ?_, hm.mono hsub,
      side_law_at D z₁ y (K y) (M y) m hadm hm hrep h2⟩
    rw [hp]
    exact isConnected_connectedComponentIn_iff.2 ((mem_side_iff D z₁ y).1 h1)
  -- the reading is regular under the conditional law
  have hPR : ∀ᵐ y ∂P.map e, ∀ᵐ b ∂K y,
      ∀ n, lray hk (W y n) (W y (n+1)) (mv b) ∈ N22_1.PrefixRegular := by
    filter_upwards [hgood] with y hy
    obtain ⟨m, h1, hGr, hne, hconn, hm, hlaw⟩ := hy
    rw [ae_all_iff]; intro n
    obtain ⟨hw, hOU, hVU⟩ := windows_of_exhausts (hW y h1) n
    have hSD : otherSide D z₁ y ≤ D := by
      show points (otherSide D z₁ y) ⊆ points D
      rw [points_otherSide]
      exact (connectedComponentIn_subset _ _).trans diff_subset
    have E := N43_1Fin.exitLaws_around (m := m) hk hGr hne hconn hm h1 c₀
    have h2 := ae_reading_side hk c₀ hGr hne hconn hm h1 hw hOU hVU
    have hs : MeasurableSet {w : Fld (around (otherSide D z₁ y) z₁) |
        lray hk (W y n) (W y (n+1)) w ∈ N22_1.PrefixRegular} :=
      measurable_lray hk _ _ _ N22_1.measurableSet_prefixRegular
    have h3 : ∀ᵐ w ∂gffLaw (around (otherSide D z₁ y) z₁) (fun w => m (w + z₁) + c₀),
        lray hk (W y n) (W y (n+1)) w ∈ N22_1.PrefixRegular := by
      rw [← N28_2Fin.maximal_snd E]
      exact (ae_map_iff measurable_snd.aemeasurable hs).2 (h2.mono fun x hx => hx.2)
    have hmc : ContinuousOn m (points (otherSide D z₁ y)) := N25_2.continuousOn_of_harmonic hm
    have hm1 : Measurable (moveField (around (otherSide D z₁ y) z₁) z₁ c₀ :
        Fld (otherSide D z₁ y) → _) := N28_2Fin.measurable_moveField N28_2Fin.around_maps
    rw [← N28_2Fin.moveField_law hGr hmc, ← hlaw,
      Measure.map_map hm1 (N2_3R.measurable_restrictField hSD)] at h3
    have h4 := ae_of_ae_map
      (hm1.comp (N2_3R.measurable_restrictField hSD)).aemeasurable h3
    refine h4.mono fun b hb => ?_
    show lray hk (W y n) (W y (n+1)) (moveField (around D z₁) z₁ c₀ b) ∈ N22_1.PrefixRegular
    rw [lray_move hk z₁ c₀ hSD hw hOU b]
    exact hb
  have hx : ∀ᵐ x ∂P, ∀ n,
      lray hk (W (e x) n) (W (e x) (n+1)) (mv (g x)) ∈ N22_1.PrefixRegular := by
    have hs : MeasurableSet {q : OpenPath × Fld D |
        ∀ n, lray hk (c (k q.1 n)) (c (k q.1 (n+1))) (mv q.2) ∈ N22_1.PrefixRegular} :=
      (measurable_fst.prodMk (hmv.comp measurable_snd))
        (measurableSet_good_rays hk c k hkm (around D z₁))
    have h1 : ∀ᵐ q ∂(P.map e) ⊗ₘ K, q ∈ {q : OpenPath × Fld D |
        ∀ n, lray hk (c (k q.1 n)) (c (k q.1 (n+1))) (mv q.2) ∈ N22_1.PrefixRegular} :=
      (Measure.ae_compProd_iff hs).2 hPR
    rw [hKdef, compProd_map_condDistrib he hg] at h1
    exact ae_of_ae_map (he.prodMk hg) h1
  have hR : R =ᵐ[P] fun x => F' (e x, g x) := by
    have hr : ∀ᵐ x ∂P, ∀ i j : ℕ, exitWindow (c i) (c j) ∧ properData (c j) 0 →
        c j ≤ around (otherSide D z₁ (e x)) z₁ →
          Ray.stop (around D z₁) (c i) (a x) = lray hk (c i) (c j) (mv (g x)) := by
      rw [ae_all_iff]; intro i
      rw [ae_all_iff]; intro j
      by_cases h : exitWindow (c i) (c j) ∧ properData (c j) 0
      · filter_upwards [hread (c i) (c j) h.1 h.2] with x hx' _ hle
        have e1 : lray hk (c i) (c j) (mv (g x)) =
            locG hk h.1 h.2 (restrictDist (locA hk h.1 h.2) (mv (g x))) := dif_pos h
        rw [e1]
        exact hx' hle
      · exact ae_of_all _ fun x h' => absurd h' h
    filter_upwards [hr, hx, hside] with x h1 h2 h3
    have e1 (n : ℕ) : Ray.stop (around D z₁) (W (e x) n) (a x) =
        lray hk (W (e x) n) (W (e x) (n+1)) (mv (g x)) := by
      obtain ⟨hw, hOU, -⟩ := windows_of_exhausts (hW (e x) h3) n
      exact h1 _ _ hw hOU
    show cutReading D z₁ (W (e x)) (a x) = F' (e x, g x)
    refine Prod.ext (funext fun n => ?_) (funext fun n => ?_)
    · show (((Ray.stop (around D z₁) (W (e x) n) (a x)).exitPath (W (e x) n)).map (translate z₁))
        = (rdV (W (e x) n) z₁ (lray hk (W (e x) n) (W (e x) (n+1)) (mv (g x)))).1
      rw [e1 n, rdV_eq _ _ (h2 n)]
    · show (Ray.stop (around D z₁) (W (e x) n) (a x)).index
          ((Ray.stop (around D z₁) (W (e x) n) (a x)).exitTime (W (e x) n))
        = (rdV (W (e x) n) z₁ (lray hk (W (e x) n) (W (e x) (n+1)) (mv (g x)))).2
      rw [e1 n, rdV_eq _ _ (h2 n)]
  have hQ (y : OpenPath) : ((Kernel.id ×ₖ K).map F') y = (K y).map fun b => F' (y, b) := by
    rw [Kernel.map_apply _ hF', Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod,
      Measure.map_map hF' measurable_prodMk_left]
    rfl
  refine ⟨(hF'.comp_aemeasurable (he.prodMk hg)).congr hR.symm, (Kernel.id ×ₖ K).map F',
    Kernel.IsMarkovKernel.map _ hF', ?_, ?_⟩
  · have hpair : Measurable fun q : OpenPath × Fld D => (q.1, F' q) := measurable_fst.prodMk hF'
    have e3 : P.map (fun x => (e x, R x)) =
        (P.map fun x => (e x, g x)).map fun q => (q.1, F' q) := by
      rw [AEMeasurable.map_map_of_aemeasurable hpair.aemeasurable (he.prodMk hg)]
      exact Measure.map_congr (hR.mono fun x hx' => by simp [Function.comp, hx'])
    rw [e3, ← compProd_map_condDistrib he hg, ← hKdef]
    ext s hs
    rw [Measure.map_apply hpair hs, Measure.compProd_apply (hpair hs), Measure.compProd_apply hs]
    refine lintegral_congr fun y => ?_
    rw [hQ, Measure.map_apply (show Measurable fun b => F' (y, b) from
      hF'.comp measurable_prodMk_left) (measurable_prodMk_left hs)]
    rfl
  · filter_upwards [hgood] with y hy _
    obtain ⟨m, h1, hGr, hne, hconn, hm, hlaw⟩ := hy
    refine ⟨m, ⟨Or.inl ⟨hGr, hne, hm, rfl⟩, hconn, fun h => absurd h hne⟩, ?_⟩
    set U1 := otherSide D z₁ y with hU1
    have hSD : U1 ≤ D := by
      show points U1 ⊆ points D
      rw [hU1, points_otherSide]
      exact (connectedComponentIn_subset _ _).trans diff_subset
    have E := N43_1Fin.exitLaws_around (m := m) hk hGr hne hconn hm h1 c₀
    set Q := maximal (Seed.flow κ 0 0) (around U1 z₁) (fun w => m (w + z₁) + c₀) with hQdef
    have hm1 : MapsTo (fun w : ℂ => w + z₁) (points (around U1 z₁)) (points U1) :=
      N28_2Fin.around_maps
    have hm2 : MapsTo (fun w : ℂ => w + (-z₁)) (points U1) (points (around U1 z₁)) := by
      intro w hw
      refine N25_1Fin.mem_around.2 ?_
      show w + -z₁ + z₁ ∈ points U1
      rwa [neg_add_cancel_right]
    have hmf : Measurable (moveField (around U1 z₁) z₁ c₀ : Fld U1 → _) :=
      N28_2Fin.measurable_moveField N28_2Fin.around_maps
    have hmb : Measurable (moveField U1 (-z₁) (-c₀) : Fld (around U1 z₁) → Fld U1) :=
      N28_2Fin.measurable_moveField hm2
    have hmc : ContinuousOn m (points U1) := N25_2.continuousOn_of_harmonic hm
    have hsnd : Q.map Prod.snd = gffLaw (around U1 z₁) (fun w => m (w + z₁) + c₀) :=
      N28_2Fin.maximal_snd E
    have hmv1 := N28_2Fin.moveField_law (z := z₁) (c := c₀) hGr hmc
    have hback : ∀ b : Fld (around U1 z₁),
        moveField (around U1 z₁) z₁ c₀ (moveField U1 (-z₁) (-c₀) b) = b := by
      intro b
      have h := N25_1.moveField_inv (U := around U1 z₁) (V := U1) (-z₁) (-c₀) hm2
        (by simpa only [neg_neg] using hm1) b
      simpa only [neg_neg] using h
    refine ⟨MaxPair (around U1 z₁), inferInstance, Q,
      fun x => moveField U1 (-z₁) (-c₀) x.2, Prod.fst, E.max.1, ?_, ?_, ?_⟩
    · refine ⟨(hmb.comp measurable_snd).aemeasurable, ?_⟩
      have e5 : (Background.proper U1 m).law = gffLaw U1 m := if_neg hne
      rw [e5]
      show Q.map (moveField U1 (-z₁) (-c₀) ∘ Prod.snd) = gffLaw U1 m
      rw [← Measure.map_map hmb measurable_snd, hsnd, ← hmv1, Measure.map_map hmb hmf]
      have e6 : moveField U1 (-z₁) (-c₀) ∘ moveField (around U1 z₁) z₁ c₀ =
          (id : Fld U1 → Fld U1) :=
        funext fun b => N25_1.moveField_inv z₁ c₀ hm1 hm2 b
      rw [e6, Measure.map_id]
    · refine ⟨h1, measurable_fst.aemeasurable, ?_⟩
      have hne' : (Background.proper U1 m).U ≠ ⊤ := hne
      dsimp only
      rw [if_neg hne']
      have e7 : (fun x : MaxPair (around U1 z₁) =>
          (x.1, moveField (around U1 z₁) z₁ c₀ (moveField U1 (-z₁) (-c₀) x.2))) = id :=
        funext fun x => by rw [hback]; rfl
      show HasLawOn Q (fun x : MaxPair (around U1 z₁) =>
        (x.1, moveField (around U1 z₁) z₁ c₀ (moveField U1 (-z₁) (-c₀) x.2))) Q
      rw [e7]
      exact ⟨measurable_id.aemeasurable, Measure.map_id⟩
    · show ((Kernel.id ×ₖ K).map F') y =
        Q.map (fun x => cutReading U1 z₁ (W y) x.1)
      rw [hQ]
      have e8 : (fun b => F' (y, b)) = fun b =>
          rd hk c k z₁ (y, moveField (around U1 z₁) z₁ c₀ (restrictField U1 b)) := by
        funext b
        have h (n : ℕ) : lray hk (W y n) (W y (n+1)) (mv b) = lray hk (W y n) (W y (n+1))
            (moveField (around U1 z₁) z₁ c₀ (restrictField U1 b)) := by
          obtain ⟨hw, hOU, -⟩ := windows_of_exhausts (hW y h1) n
          exact lray_move hk z₁ c₀ hSD hw hOU b
        refine Prod.ext (funext fun n => ?_) (funext fun n => ?_)
        · exact congrArg (fun r => (rdV (W y n) z₁ r).1) (h n)
        · exact congrArg (fun r => (rdV (W y n) z₁ r).2) (h n)
      have hrd : Measurable fun w : Fld (around U1 z₁) => rd hk c k z₁ (y, w) :=
        (measurable_rd hk c k hkm z₁ _).comp measurable_prodMk_left
      have hr := N2_3R.measurable_restrictField hSD
      have e9 : (K y).map (fun b => F' (y, b)) =
          Q.map (fun x => rd hk c k z₁ (y, x.2)) := by
        rw [e8]
        have e10 : Q.map (fun x => rd hk c k z₁ (y, x.2)) =
            (Q.map Prod.snd).map (fun w => rd hk c k z₁ (y, w)) :=
          (Measure.map_map hrd measurable_snd).symm
        rw [e10, hsnd, ← hmv1, ← hlaw, Measure.map_map hmf hr,
          Measure.map_map hrd (hmf.comp hr)]
        rfl
      rw [e9]
      refine Measure.map_congr ?_
      have h2 : ∀ᵐ x ∂Q, ∀ n,
          Ray.stop (around U1 z₁) (W y n) x.1 = lray hk (W y n) (W y (n+1)) x.2 ∧
          lray hk (W y n) (W y (n+1)) x.2 ∈ N22_1.PrefixRegular := by
        rw [ae_all_iff]; intro n
        obtain ⟨hw, hOU, hVU⟩ := windows_of_exhausts (hW y h1) n
        exact ae_reading_side hk c₀ hGr hne hconn hm h1 hw hOU hVU
      filter_upwards [h2] with x h3
      refine Prod.ext (funext fun n => ?_) (funext fun n => ?_)
      · show (rdV (W y n) z₁ (lray hk (W y n) (W y (n+1)) x.2)).1
          = ((Ray.stop (around U1 z₁) (W y n) x.1).exitPath (W y n)).map (translate z₁)
        rw [(h3 n).1, rdV_eq _ _ (h3 n).2]
      · show (rdV (W y n) z₁ (lray hk (W y n) (W y (n+1)) x.2)).2
          = (Ray.stop (around U1 z₁) (W y n) x.1).index
              ((Ray.stop (around U1 z₁) (W y n) x.1).exitTime (W y n))
        rw [(h3 n).1, rdV_eq _ _ (h3 n).2]

end IGBlueprint.Lib.P8f

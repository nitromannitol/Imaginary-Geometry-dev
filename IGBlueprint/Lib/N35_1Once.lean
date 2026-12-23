import IGBlueprint.Lib.N35_1Compare
import IGBlueprint.Lib.N35_1PlaneFill
import IGBlueprint.Lib.N35_1Circle

/-! Node 35.1: the growth visits no label twice. In the plane the contour is at a marked point
once (34.5), the entrance ray is its strictly increasing time change, and the exit ray of a disk
inherits the property through `disk_of_plane`. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real Classical
namespace IGBlueprint.Lib.N35_1
open IGBlueprint IGBlueprint.Lib N21_2 N22_1 N25_2 N27_5 LQGMetric InteractingSLE.GFF

/-- The path is at `q` at most once. -/
def OnceAt (η : ℝ → ℂ) (q : ℂ) := ∀ s t : ℝ, η s = q → η t = q → s = t

/-- Two rational times at distance `1/(k+1)` or more, both close to `q`. -/
private def Near (η : ℝ → ℂ) (q : ℂ) (N k : ℕ) :=
  ∀ m : ℕ, ∃ a b : ℚ, |(a : ℝ)| ≤ N ∧ |(b : ℝ)| ≤ N ∧ 1/((k : ℝ)+1) ≤ (b : ℝ) - a ∧
    ‖η a - q‖ < 1/((m : ℝ)+1) ∧ ‖η b - q‖ < 1/((m : ℝ)+1)

private theorem onceAt_iff {η : ℝ → ℂ} (hη : Continuous η) (q : ℂ) :
    OnceAt η q ↔ ∀ N k, ¬Near η q N k := by
  constructor
  · intro h N k hn
    choose a b ha hb hab h1 h2 using hn
    have hK : IsCompact (Icc (-(N : ℝ)) N ×ˢ Icc (-(N : ℝ)) N) := isCompact_Icc.prod isCompact_Icc
    obtain ⟨p, -, φ, hφ, hlim⟩ := hK.tendsto_subseq (x := fun m => ((a m : ℝ), (b m : ℝ)))
      fun m => ⟨abs_le.1 (ha m), abs_le.1 (hb m)⟩
    have hs : Tendsto (fun m => (a (φ m) : ℝ)) atTop (𝓝 p.1) :=
      (continuous_fst.tendsto p).comp hlim
    have ht : Tendsto (fun m => (b (φ m) : ℝ)) atTop (𝓝 p.2) :=
      (continuous_snd.tendsto p).comp hlim
    have hz : Tendsto (fun m => 1/((φ m : ℝ)+1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
    have hq : ∀ (c : ℕ → ℚ) (s : ℝ), Tendsto (fun m => (c (φ m) : ℝ)) atTop (𝓝 s) →
        (∀ m, ‖η (c m) - q‖ < 1/((m : ℝ)+1)) → η s = q := by
      intro c s hc hcl
      have h3 : Tendsto (fun m => η (c (φ m)) - q) atTop (𝓝 (η s - q)) :=
        ((hη.tendsto s).comp hc).sub_const q
      have h4 : Tendsto (fun m => η (c (φ m)) - q) atTop (𝓝 0) :=
        squeeze_zero_norm (fun m => (hcl (φ m)).le) hz
      exact sub_eq_zero.1 (tendsto_nhds_unique h3 h4)
    have hst := h p.1 p.2 (hq a p.1 hs h1) (hq b p.2 ht h2)
    have hgap : 1/((k : ℝ)+1) ≤ p.2 - p.1 := ge_of_tendsto' (ht.sub hs) fun m => hab (φ m)
    rw [hst, sub_self] at hgap
    exact absurd hgap (not_le.2 (by positivity))
  · intro h s t hs ht
    by_contra hne
    wlog hst : s < t generalizing s t with H
    · exact H t s ht hs (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hst) (Ne.symm hne))
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show 0 < (t-s)/2 by linarith)
    obtain ⟨N, hN⟩ := exists_nat_ge (|s| + |t| + 1)
    refine h N k fun m => ?_
    have hm : (0 : ℝ) < 1/((m : ℝ)+1) := by positivity
    have near : ∀ u, η u = q → ∀ δ > (0 : ℝ),
        ∃ c : ℚ, |(c : ℝ) - u| < δ ∧ ‖η c - q‖ < 1/((m : ℝ)+1) := by
      intro u hu δ hδ
      have hO : IsOpen {x : ℝ | |x - u| < δ ∧ ‖η x - q‖ < 1/((m : ℝ)+1)} :=
        (isOpen_lt (continuous_abs.comp (continuous_sub_right u)) continuous_const).inter
          (isOpen_lt (continuous_norm.comp (hη.sub continuous_const)) continuous_const)
      exact Rat.denseRange_cast.exists_mem_open hO
        ⟨u, by simpa using hδ, by rw [hu, sub_self, norm_zero]; exact hm⟩
    have hδ : 0 < min (1/2 : ℝ) ((t-s)/4) := lt_min (by norm_num) (by linarith)
    obtain ⟨a, ha, ha'⟩ := near s hs _ hδ
    obtain ⟨b, hb, hb'⟩ := near t ht _ hδ
    have h1 := abs_lt.1 (ha.trans_le (min_le_left _ _))
    have h2 := abs_lt.1 (hb.trans_le (min_le_left _ _))
    have h3 := abs_lt.1 (ha.trans_le (min_le_right _ _))
    have h4 := abs_lt.1 (hb.trans_le (min_le_right _ _))
    have h5 := le_abs_self s
    have h6 := neg_abs_le s
    have h7 := le_abs_self t
    have h8 := neg_abs_le t
    have h9 := abs_nonneg s
    have h10 := abs_nonneg t
    refine ⟨a, b, abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩,
      by linarith, ha', hb'⟩

private theorem measurable_once (q : ℂ) :
    Measurable (fun c : PlaneCode => OnceAt (decodePlane c).η q) := by
  have h : (fun c : PlaneCode => OnceAt (decodePlane c).η q) =
      fun c => ∀ N k, ¬Near (decodePlane c).η q N k :=
    funext fun c => propext (onceAt_iff (N21_2.decodePlane_cont c).1.2 q)
  rw [h]
  refine Measurable.forall fun N => Measurable.forall fun k => Measurable.not ?_
  unfold Near
  refine Measurable.forall fun m => Measurable.exists fun a => Measurable.exists fun b =>
    Measurable.and measurable_const (Measurable.and measurable_const
      (Measurable.and measurable_const (Measurable.and ?_ ?_)))
  all_goals
    exact measurableSet_setOfPred.1
      (measurableSet_lt ((measurable_code_eta _).sub_const q).norm measurable_const)

/-- **The entrance ray is at a marked point once**, for countably many marks. -/
theorem entrance_once (h34_5 : type_of% @IGBlueprint.n34_5) (mk : ℕ → ℂ) (hmk : ∀ i, mk i ≠ 0) :
    ∀ᵐ q ∂entrance (ordinaryInversion 2), ∀ i, OnceAt q.1.η (mk i) := by
  have hk2 : flowing 2 := (N34_3.Parameters 2 (by norm_num) le_rfl).1
  have hper : (Seed.flow 2 0 0).r = period 2 := (N34_3.Parameters 2 (by norm_num) le_rfl).2.2.1
  set s := Seed.flow 2 0 0 with hs
  have hgood : s.good := PlaneTurn.flow_good hk2
  have hrs : 0 < s.r := N21_2.seed_r_pos hgood
  have hp : (ordinaryInversion 2).good := good_inversion
  set p := ordinaryInversion 2 with hpd
  set P : Measure PlaneField := (Background.plane (period 2)).law with hP
  have hlaw : P = (wpField s.r).map ModField.rep := by
    rw [hP, ← hper]
    exact N28_3.plane_background_law hgood
  haveI : IsProbabilityMeasure P := by
    rw [hlaw]
    haveI : IsProbabilityMeasure (wpField s.r) := (N21_2.wpField_isWP s hgood).1
    exact (Measure.isProbabilityMeasure_map_iff (N21_2.measurable_rep hrs).aemeasurable).2
      inferInstance
  have hh : HasLawOn P (id : PlaneField → PlaneField) (Background.plane (period 2)).law :=
    ⟨measurable_id.aemeasurable, Measure.map_id⟩
  obtain ⟨F, hF⟩ := N29_1.exists_planeVersion_of_good hgood (by
    change (2 : ℝ) < 4
    norm_num)
  have hsample : ∀ (w : ℂ) (θ : ℝ), ∃ Y : PlaneField → Ray,
      RaySample (.plane (period 2)) s P w θ id Y := by
    intro w θ
    have h1 := N34_3.exists_sample_at hgood (P := P) (h := id) (by rw [hper]; exact hh) hF w θ
    rwa [hper] at h1
  have hfit : (Background.plane (period 2)).fits (.flow 2 0 0) := by
    refine ⟨Or.inr ⟨rfl, rfl, ?_⟩, ?_, fun _ => by rw [← hs, hper]; rfl⟩
    · change 0 < period 2
      exact hper ▸ hrs
    · exact isConnected_univ
  set zz : ℕ → ℂ := fun i => (mk i)⁻¹ with hzz
  choose YL hYL using fun i => hsample (zz i) (π/2)
  choose YR hYR using fun i => hsample (zz i) (-π/2)
  obtain ⟨hmarks, hproj⟩ := h34_5 2 P zz (fun _ => 0) id (fun i => YL i) (fun i => YR i) hk2
    inferInstance (fun i => ⟨hfit, hh, hYL i⟩) (fun i => ⟨hfit, hh, hYR i⟩)
  obtain ⟨e, X, hX, -, -, hae, -⟩ := hproj 0
  have hcont : ∀ᵐ q ∂entrance p, q.1 ∈ N20_0.planeCont := by
    have hgen : ∀ᵐ q ∂entrance p, q.1.generated :=
      (N24_5.isEntrance hp).2.2.1.mono fun q hq t => (hq.2 t).1
    have hXc : ∀ᵐ q ∂entrance p, Continuous q.1.X :=
      ae_of_ae_map measurable_fst.aemeasurable
        (((N24_5.isEntrance hp).1.1.symm ▸ (N21_3.rayLaw_planeLaw p hp).2.1).mono
          fun _ h => h.2.1)
    filter_upwards [hgen, hXc] with q hg hx
    exact ⟨⟨N24_5.continuous_U_of_generated hg, N24_5.continuous_η_of_generated hg⟩, hx⟩
  have hcontP : ∀ᵐ x ∂P, X x ∈ N20_0.planeCont := by
    have h := hcont
    rw [← hX.2] at h
    exact ae_of_ae_map hX.1 h
  have honceP : ∀ᵐ x ∂P, ∀ i, OnceAt (decodePlane (encodePlane (X x))).η (mk i) := by
    filter_upwards [hmarks, hae, hcontP] with x hm hx hc i
    have hmono : StrictMonoOn (e x).A (e x).I := hx.2.2.2 (by
      change (8 : ℝ) ≤ 16 / 2
      norm_num)
    obtain ⟨hI, hη, hchain⟩ := hx.2.1
    obtain ⟨⟨-, -, -, -, -, -, hAs, hne⟩, -⟩ := hchain
    have hval : ∀ t ∈ (e x).I,
        (X x).η ((e x).A t) = ((ordinaryContour 2 x).η t)⁻¹ ∧
          (ordinaryContour 2 x).η t ≠ 0 := by
      intro t ht
      have heq : (e x).η t = (ordinaryContour 2 x).η t := (hη t ht).trans (sub_zero _)
      have hz : (ordinaryContour 2 x).η t ≠ 0 := heq ▸ (hne t ht).1
      have hinc : (e x).increasingAt t := by
        refine ⟨ht, fun ⟨u, hu, v, hv, hut, htv, huv⟩ => ?_⟩
        exact absurd huv (hmono hu hv (hut.trans htv)).ne
      have h := hx.2.2.1.2 t hinc
      rw [heq, N21_3.invert_pt, if_neg hz] at h
      exact ⟨(OnePoint.coe_injective h).symm, hz⟩
    rw [decodePlane_encode hc]
    intro a b ha hb
    have hsur : ∀ u : ℝ, ∃ t ∈ (e x).I, (e x).A t = u := fun u => by
      have : u ∈ (e x).A '' (e x).I := hAs ▸ mem_univ u
      exact this
    have key : ∀ u, (X x).η u = mk i → ∀ t ∈ (e x).I, (e x).A t = u →
        t = (ordinaryContour 2 x).through (zz i) := by
      intro u hu t ht htu
      have h1 := (hval t ht).1
      rw [htu, hu] at h1
      have h2 : (ordinaryContour 2 x).η t = zz i := by
        change _ = (mk i)⁻¹
        rw [h1, inv_inv]
      have h3 : t ∈ (ordinaryContour 2 x).η ⁻¹' ({zz i} : Set ℂ) := h2
      have h4 : (ordinaryContour 2 x).η ⁻¹' ({zz i} : Set ℂ) =
          {(ordinaryContour 2 x).through (zz i)} := hm i
      rw [h4] at h3
      exact h3
    obtain ⟨s', hs', hsa⟩ := hsur a
    obtain ⟨t', ht', htb⟩ := hsur b
    rw [← hsa, ← htb, key a ha s' hs' hsa, key b hb t' ht' htb]
  have henc : Measurable (fun q : PlaneRay × WPField p.r => encodePlane q.1) :=
    measurable_encodePlane.comp measurable_fst
  have hS : MeasurableSet {q : PlaneRay × WPField p.r |
      ∀ i, OnceAt (decodePlane (encodePlane q.1)).η (mk i)} :=
    (measurableSet_setOfPred.2 (Measurable.forall fun i => measurable_once _)).preimage henc
  have hE : ∀ᵐ q ∂entrance p, ∀ i, OnceAt (decodePlane (encodePlane q.1)).η (mk i) := by
    rw [← hX.2, ae_map_iff hX.1 hS]
    exact honceP
  filter_upwards [hE, hcont] with q hq hc i
  have h := hq i
  rwa [decodePlane_encode hc] at h

/-- The same for the ray stopped at the exit of a window of the disk. -/
private theorem exit_once (h32_2 : type_of% @IGBlueprint.n32_2)
    (h34_5 : type_of% @IGBlueprint.n34_5) (c : ℝ) {V : Window} (hV : exitWindow V dWin)
    (mk : ℕ → ℂ) (hmk : ∀ i, mk i ≠ 0) {J : Measure (ExitPair dWin)}
    (hJ : ExitPrescription (ordinaryInversion 2) (fun _ => c) V J) :
    ∀ᵐ y ∂J, ∀ i, mk i ∈ points V →
      OnceAt (decodePlane (encodePlane y.1)).η (mk i) := by
  obtain ⟨W, -, -, hW⟩ := disk_of_plane (ordinaryInversion 2) good_inversion dWin V (fun _ => c)
    (properData_disk c) hV
  have hM : MeasurableSet {y : PlaneCode × Fld W |
      ∀ i, mk i ∈ points V → OnceAt (decodePlane y.1).η (mk i)} :=
    (measurableSet_setOfPred.2 (Measurable.forall fun i =>
      Measurable.imp measurable_const (measurable_once _))).preimage measurable_fst
  refine hW _ hM ?_ J hJ
  filter_upwards [entrance_spread h32_2 h34_5, entrance_once h34_5 mk hmk] with q hq ho i g _
  obtain ⟨hcont, hzero, hunb, -⟩ := hq
  set e := liftRay q.1 i with he
  have hec : e ∈ N20_0.planeCont := liftRay_cont hcont i
  have hηc : Continuous q.1.η := hcont.1.2
  change ∀ j, mk j ∈ points V → OnceAt (decodePlane (encodePlane (e.exitRay V))).η (mk j)
  rw [decodePlane_encode (exitRay_mem_planeCont hec V)]
  intro j hj
  set T := e.exitTime V with hT
  have hx : ∀ t, (e.exitRay V).η t = q.1.η (min T t) := fun t => rfl
  have hbound : Bornology.IsBounded (points V) := by
    refine (Metric.isBounded_ball (x := (0 : ℂ)) (r := 1)).subset ?_
    rw [← points_dWin_ball]
    exact subset_closure.trans hV.2.2.2
  have hSne : {s | q.1.η s ∉ points V}.Nonempty := by
    obtain ⟨M, hM⟩ := hbound.exists_norm_le
    obtain ⟨n, hn⟩ := exists_nat_gt M
    obtain ⟨t, ht⟩ := hunb n
    exact ⟨t, fun h => not_lt.2 ((hM _ h).trans hn.le) ht⟩
  have hSbdd : BddBelow {s | q.1.η s ∉ points V} := by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 V.isOpen 0 hV.1
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    obtain ⟨N, hN⟩ := hzero k
    refine ⟨-(N : ℝ), fun s hs => le_of_lt (lt_of_not_ge fun h => hs (hball ?_))⟩
    have hclosed : IsClosed {t : ℝ | ‖q.1.η t‖ ≤ 1 / ((k : ℝ) + 1)} :=
      isClosed_le hηc.norm continuous_const
    have hsub : Iio (-(N : ℝ)) ∩ range ((↑) : ℚ → ℝ) ⊆
        {t : ℝ | ‖q.1.η t‖ ≤ 1 / ((k : ℝ) + 1)} := by
      rintro _ ⟨h1, r, rfl⟩
      exact hN r (le_of_lt h1)
    have hmem : s ∈ closure (Iio (-(N : ℝ)) ∩ range ((↑) : ℚ → ℝ)) := by
      have h1 := Rat.denseRange_cast.open_subset_closure_inter (isOpen_Iio (a := -(N : ℝ)))
      have h2 := closure_mono h1
      rw [closure_closure, closure_Iio] at h2
      exact h2 h
    have h3 := closure_minimal hsub hclosed hmem
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_le_of_lt h3 hk
  have hTmem : q.1.η T ∉ points V :=
    (V.isOpen.isClosed_compl.preimage hηc).csInf_mem hSne hSbdd
  have key : ∀ u, q.1.η (min T u) = mk j → q.1.η u = mk j ∧ u < T := by
    intro u hu
    have h : u < T := lt_of_not_ge fun h => hTmem (by
      rw [min_eq_left h] at hu
      rw [hu]
      exact hj)
    rw [min_eq_right h.le] at hu
    exact ⟨hu, h⟩
  intro s t hs ht
  rw [hx] at hs ht
  exact ho j s t (key s hs).1 (key t ht).1

variable {Ω : Type} [MeasurableSpace Ω] {a : ℂ} {R m θ : ℝ}
  {P : Measure Ω} {z w : ℕ → ℂ} {A B : View351 a R Ω}

/-- **The growth visits no label twice.** -/
theorem once351 (h32_2 : type_of% @IGBlueprint.n32_2) (h34_5 : type_of% @IGBlueprint.n34_5)
    (d : Pair351 P m θ z w A B) (C : View351 a R Ω) (hC : Law351 P m θ z w C) :
    ∀ᵐ x ∂P, ∀ i s t, At351 a R w (C.growth x) i s → At351 a R w (C.growth x) i t → s = t := by
  have hlaw := hC.2.1
  set c := shift351 θ - m with hc
  set mk : ℕ → ℂ := fun i => push351 a R (w i) with hmkd
  have hmk : ∀ i, mk i ≠ 0 := by
    intro i
    have hi : w i ∈ points (ext351 a R) := (d.labels ▸ mem_range_self i :
      w i ∈ dyadicSeeds (ext351 a R)).1
    rw [points_ext351] at hi
    have h0 : R < ‖w i - a‖ := hi
    refine div_ne_zero (by exact_mod_cast d.radius.ne') fun h => ?_
    rw [h, norm_zero] at h0
    exact absurd d.radius (not_lt.2 h0.le)
  have hn := n22_1 (ordinaryInversion 2) dWin (fun _ => c) good_inversion (properData_disk c)
  have hex := exhausts_disk
  have hmax : Maximal (ordinaryInversion 2) dWin (fun _ => c) (exhauster dWin)
      (maximal (ordinaryInversion 2) dWin (fun _ => c)) :=
    Classical.epsilon_spec (hn.2.2.1 _ hex).exists
  obtain ⟨-, -, hlevel⟩ := hmax
  have honce : ∀ n, ∀ᵐ x ∂P, ∀ i, mk i ∈ points (exhauster dWin n) →
      OnceAt (C.growth x n).η (mk i) := by
    intro n
    have hpres : ExitPrescription (ordinaryInversion 2) (fun _ => c) (exhauster dWin n)
        (exitJoint (ordinaryInversion 2) (fun _ => c) (exhauster dWin n) dWin) :=
      Classical.epsilon_spec (hn.1 _ (hex.1 n).1).1.exists
    have h : ∀ᵐ y ∂exitJoint (ordinaryInversion 2) (fun _ => c) (exhauster dWin n) dWin,
        y.1 ∈ N20_0.planeCont ∧ ∀ i, mk i ∈ points (exhauster dWin n) →
          OnceAt (decodePlane (encodePlane y.1)).η (mk i) := by
      filter_upwards [N22_1.exit_continuous hpres,
        exit_once h32_2 h34_5 c (hex.1 n).1 mk hmk hpres] with y h1 h2
      exact ⟨h1, h2⟩
    rw [← (hlevel n).2] at h
    have h' := ae_of_ae_map (hlevel n).1 h
    rw [← hlaw.2] at h'
    filter_upwards [ae_of_ae_map hlaw.1 h'] with x hx i hi
    have h2 := hx.2 i hi
    rwa [decodePlane_encode hx.1] at h2
  filter_upwards [ae_all_iff.2 honce, growth_regular hlaw] with x hx hreg i s t hs ht
  obtain ⟨⟨n1, h1⟩, hsi⟩ := hs
  obtain ⟨⟨n2, h2⟩, hti⟩ := ht
  obtain ⟨b, hb1, hbound⟩ := atPoint_bound hreg.1 hreg.2 n1
  have hmem : mk i ∈ points dWin := by
    rw [points_dWin_ball, mem_ball_zero_iff]
    change ‖push351 a R (w i)‖ < 1
    rw [← hsi]
    exact (hbound s h1).trans_lt hb1
  rw [← hex.2, mem_iUnion] at hmem
  obtain ⟨n3, h3⟩ := hmem
  have hmono : Monotone fun n => points (exhauster dWin n) :=
    monotone_nat_of_le_succ fun n => subset_closure.trans (hex.1 n).2.2
  set n := max (max n1 n2) n3 with hnd
  have hsn : s ≤ Ray.endTime dWin (C.growth x) n :=
    h1.trans (endTime_mono hreg.1 hreg.2 ((le_max_left _ _).trans (le_max_left _ _))).1
  have htn : t ≤ Ray.endTime dWin (C.growth x) n :=
    h2.trans (endTime_mono hreg.1 hreg.2 ((le_max_right _ _).trans (le_max_left _ _))).1
  rw [atPoint_disk hreg.1 hreg.2 hsn] at hsi
  rw [atPoint_disk hreg.1 hreg.2 htn] at hti
  exact hx n i (hmono (le_max_right _ _) h3) s t hsi hti

end IGBlueprint.Lib.N35_1

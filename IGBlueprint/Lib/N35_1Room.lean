import IGBlueprint.Lib.N35_1Defs
import IGBlueprint.Lib.N35_1Growth
import IGBlueprint.Lib.N35_1Compare
import IGBlueprint.Lib.N35_1PlaneFill
import IGBlueprint.Lib.N26_1FinPast

/-!
# Node 35.1: a disk swept before an exit, all of whose labels escape

The growth, stopped at its first exit, is a disk version of the plane contour, so its trace contains a
disk (`Fine` and `exit_fine`, as in the proof that the visits are dense). A label in that disk is
visited, and a visited label escapes; the latter is the one input not proved here.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real Classical
namespace IGBlueprint.Lib.N35_1
open IGBlueprint IGBlueprint.Lib N21_2 N22_1 N27_5

variable {Ω : Type} [MeasurableSpace Ω] {a : ℂ} {R m θ : ℝ}
  {P : Measure Ω} {z w : ℕ → ℂ} {A B : View351 a R Ω}

private def FineRoom (V : Window) (c : PlaneCode) :=
  ∀ a b : ℚ, a < b → (∀ r : ℚ, r ≤ b → (decodePlane c).η r ∈ points V) →
    Fills (decodePlane c).η a b

private theorem measurable_fine_room (V : Window) : Measurable (FineRoom V) := by
  unfold FineRoom
  refine Measurable.forall fun a => Measurable.forall fun b => Measurable.imp measurable_const
    (Measurable.imp (Measurable.forall fun r => Measurable.imp measurable_const ?_)
      (measurable_fills a b))
  exact measurableSet_setOfPred.1 (V.isOpen.measurableSet.preimage (measurable_code_eta r))

/-- The disk version of the spread of the entrance ray. -/
private theorem exit_fine_room (h32_2 : type_of% @IGBlueprint.n32_2)
    (h34_5 : type_of% @IGBlueprint.n34_5) (c : ℝ) {V : Window} (hV : exitWindow V dWin)
    {J : Measure (ExitPair dWin)}
    (hJ : ExitPrescription (ordinaryInversion 2) (fun _ => c) V J) :
    ∀ᵐ y ∂J, FineRoom V (encodePlane y.1) := by
  obtain ⟨W, -, -, hW⟩ := disk_of_plane (ordinaryInversion 2) good_inversion dWin V (fun _ => c)
    (properData_disk c) hV
  have hM : MeasurableSet {y : PlaneCode × Fld W | FineRoom V y.1} :=
    (measurableSet_setOfPred.2 (measurable_fine_room V)).preimage measurable_fst
  refine hW _ hM ?_ J hJ
  filter_upwards [entrance_spread h32_2 h34_5] with q hq i g _
  obtain ⟨hcont, hzero, hunb, hfill⟩ := hq
  set e := liftRay q.1 i with he
  have hec : e ∈ N20_0.planeCont := liftRay_cont hcont i
  have hηe : e.η = q.1.η := rfl
  have hηc : Continuous q.1.η := hcont.1.2
  change FineRoom V (encodePlane (e.exitRay V))
  unfold FineRoom
  rw [decodePlane_encode (exitRay_mem_planeCont hec V)]
  intro a b hab hin
  set T := e.exitTime V with hT
  have hx : ∀ t, (e.exitRay V).η t = q.1.η (min T t) := fun t => rfl
  -- the ray leaves `V`, and not before a certain time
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
  have hbT : (b : ℝ) ≤ T := by
    by_contra h
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (not_le.1 h)
    have h1 := hin r (by exact_mod_cast hr2.le)
    rw [hx, min_eq_left hr1.le] at h1
    exact hTmem h1
  obtain ⟨c₁, c₂, ρ, hρ, h⟩ := hfill a b hab
  refine ⟨c₁, c₂, ρ, hρ, fun v₁ v₂ hv k => ?_⟩
  obtain ⟨t, hat, htb, ht⟩ := h v₁ v₂ hv k
  refine ⟨t, hat, htb, ?_⟩
  rw [hx, min_eq_right ((show (t : ℝ) ≤ b by exact_mod_cast htb).trans hbT)]
  exact ht

/-- **The swept disk**, from the escape of the visited labels. -/
theorem room351_of_escapes (h32_2 : type_of% @IGBlueprint.n32_2)
    (h34_5 : type_of% @IGBlueprint.n34_5) (d : Pair351 P m θ z w A B)
    (hesc : ∀ᵐ x ∂P, ∀ i t, At351 a R w (A.growth x) i t →
      Outer351 a R (A.sample.additional w x) i) :
    ∀ᵐ x ∂P, ∃ o s, Swept351 a R (A.growth x) o s ∧
      ∀ i, w i ∈ Metric.ball o s → Outer351 a R (A.sample.additional w x) i := by
  have hlaw := d.l.2.1
  set c := shift351 θ - m with hc
  have hn := n22_1 (ordinaryInversion 2) dWin (fun _ => c) good_inversion (properData_disk c)
  have hex := exhausts_disk
  have hmax : Maximal (ordinaryInversion 2) dWin (fun _ => c) (exhauster dWin)
      (maximal (ordinaryInversion 2) dWin (fun _ => c)) :=
    Classical.epsilon_spec (hn.2.2.1 _ hex).exists
  obtain ⟨-, -, hlevel⟩ := hmax
  have hfine : ∀ᵐ x ∂P, (A.growth x 0).stoppedAt (exhauster dWin 0) ∧
      (A.growth x 0) ∈ N20_0.planeCont ∧
      FineRoom (exhauster dWin 0) (encodePlane (A.growth x 0)) := by
    have hpres : ExitPrescription (ordinaryInversion 2) (fun _ => c) (exhauster dWin 0)
        (exitJoint (ordinaryInversion 2) (fun _ => c) (exhauster dWin 0) dWin) :=
      Classical.epsilon_spec (hn.1 _ (hex.1 0).1).1.exists
    have h : ∀ᵐ y ∂exitJoint (ordinaryInversion 2) (fun _ => c) (exhauster dWin 0) dWin,
        y.1.stoppedAt (exhauster dWin 0) ∧ y.1 ∈ N20_0.planeCont ∧
          FineRoom (exhauster dWin 0) (encodePlane y.1) := by
      filter_upwards [hpres.2.1, N22_1.exit_continuous hpres,
        exit_fine_room h32_2 h34_5 c (hex.1 0).1 hpres] with y h1 h2 h3
      exact ⟨h1.1, h2, h3⟩
    rw [← (hlevel 0).2] at h
    have h' := ae_of_ae_map (hlevel 0).1 h
    rw [← hlaw.2] at h'
    exact ae_of_ae_map hlaw.1 h'
  filter_upwards [hfine, growth_regular hlaw, hesc] with x hx hreg hout
  obtain ⟨hstop, hcont, hfill⟩ := hx
  set X := A.growth x with hX
  set V := exhauster dWin 0 with hV
  set T := (X 0).exitTime V with hT
  obtain ⟨q, hqT⟩ := exists_rat_lt T
  obtain ⟨p, hpq⟩ := exists_rat_lt (q : ℝ)
  have hpq' : p < q := by exact_mod_cast hpq
  have hin : ∀ u : ℝ, u ≤ q → (X 0).η u ∈ points V := fun u hu =>
    hstop.2.1 u (hu.trans_lt hqT)
  have hdec : decodePlane (encodePlane (X 0)) = X 0 := decodePlane_encode hcont
  have hF : Fills (X 0).η p q := by
    have h := hfill p q hpq'
    rw [hdec] at h
    exact h fun r hr => hin r (by exact_mod_cast hr)
  have hηc : Continuous (X 0).η := hcont.1.2
  set O := interior ((X 0).η '' Icc (p : ℝ) q) with hO
  have hOne : O.Nonempty := (fills_iff hηc hpq').1 hF
  have hOD : O ⊆ points dWin := by
    intro y hy
    obtain ⟨u, hu, rfl⟩ := interior_subset hy
    exact (hex.1 0).1.2.2.2 (subset_closure (hin u hu.2))
  obtain ⟨ζ, hζO, hζ0⟩ : ∃ ζ ∈ O, ζ ≠ 0 := by
    obtain ⟨y, hy⟩ := hOne
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior y hy
    by_cases hy0 : y = 0
    · have h2 : ((ε/2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
      refine ⟨((ε/2 : ℝ) : ℂ), hball ?_, h2⟩
      rw [hy0, Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith)]
      linarith
    · exact ⟨y, hy, hy0⟩
  have hζ1 : ‖ζ‖ < 1 := by
    have h := hOD hζO
    rw [points_dWin_ball] at h
    simpa using h
  have hR := d.radius
  have hR0 : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hR.ne'
  set v0 := a + (R : ℂ) / ζ with hv0
  have hv0a : v0 - a = (R : ℂ) / ζ := by rw [hv0]; ring
  have hfar : R < ‖v0 - a‖ := by
    rw [hv0a, norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le,
      lt_div_iff₀ (norm_pos_iff.2 hζ0)]
    exact mul_lt_of_lt_one_right hR hζ1
  have hpush : push351 a R v0 = ζ := by
    unfold push351
    rw [hv0a, div_div_cancel₀ hR0]
  have hext : points (ext351 a R) = {v : ℂ | R < ‖v - a‖} :=
    (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).interior_eq
  have hsub : ∀ v ∈ {v : ℂ | R < ‖v - a‖}, v - a ≠ 0 := by
    intro v hv h
    have h' : R < ‖v - a‖ := hv
    rw [h, norm_zero] at h'
    exact absurd h' (not_lt.2 hR.le)
  have hcontOn : ContinuousOn (push351 a R) {v : ℂ | R < ‖v - a‖} :=
    continuousOn_const.div (continuousOn_id.sub continuousOn_const) hsub
  have hU : IsOpen ({v : ℂ | R < ‖v - a‖} ∩ push351 a R ⁻¹' O) :=
    hcontOn.isOpen_inter_preimage
      (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm) isOpen_interior
  obtain ⟨s, hs, hball⟩ := Metric.isOpen_iff.1 hU v0 ⟨hfar, by
    show push351 a R v0 ∈ O
    rw [hpush]; exact hζO⟩
  have htrace : (Ray.code dWin X 0).finiteTrace = (X 0).trace T :=
    N26_1Fin.finiteTrace_prefix (hreg.2 0).1
  refine ⟨v0, s, ⟨hs, ?_, 0, ?_⟩, fun i hi => ?_⟩
  · rw [hext]
    exact fun v hv => (hball hv).1
  · intro v hv
    obtain ⟨u, hu, e⟩ := interior_subset (hball hv).2
    rw [htrace]
    exact mem_insert_of_mem _ ⟨u, hu.2.trans hqT.le, e⟩
  · obtain ⟨u, hu, e⟩ := interior_subset (hball hi).2
    have huT : u ≤ Ray.endTime dWin X 0 := hu.2.trans hqT.le
    refine hout i u ⟨⟨0, huT⟩, ?_⟩
    rw [atPoint_disk hreg.1 hreg.2 huT]
    exact e

end IGBlueprint.Lib.N35_1

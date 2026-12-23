import IGBlueprint.Lib.N35_1Defs
import IGBlueprint.Lib.N35_1Growth
import IGBlueprint.Lib.N35_1Compare
import IGBlueprint.Lib.N35_1PlaneFill

/-! Node 35.1: the visits of the labels are dense in the time of the growth. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real Classical
namespace IGBlueprint.Lib.N35_1
open IGBlueprint IGBlueprint.Lib N21_2 N22_1 N27_5

variable {Ω : Type} [MeasurableSpace Ω] {a : ℂ} {R m θ : ℝ}
  {P : Measure Ω} {z w : ℕ → ℂ} {A B : View351 a R Ω}

private theorem dyadic_mem_open {G : Set ℂ} (hG : IsOpen G) (hne : G.Nonempty) :
    ∃ v ∈ G, ∃ (j : ℕ) (a b : ℤ), v = ((a : ℂ) + b * Complex.I) / 2 ^ j := by
  obtain ⟨z0, hz0⟩ := hne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hG z0 hz0
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1/2 : ℝ) < 1)
  have h2 : (0 : ℝ) < 2 ^ j := by positivity
  set p : ℤ := ⌊z0.re * 2 ^ j⌋ with hp
  set q : ℤ := ⌊z0.im * 2 ^ j⌋ with hq
  set v : ℂ := ((p : ℂ) + q * Complex.I) / 2 ^ j with hv
  have hj' : 1 / (2 : ℝ) ^ j < ε / 2 := by rwa [one_div_pow] at hj
  have hfl : ∀ t : ℝ, |(⌊t * 2 ^ j⌋ : ℝ) / 2 ^ j - t| < ε / 2 := by
    intro t
    have h1 := Int.floor_le (t * 2 ^ j)
    have h3 := Int.lt_floor_add_one (t * 2 ^ j)
    refine lt_of_le_of_lt ?_ hj'
    rw [div_sub' h2.ne', abs_div, abs_of_pos h2]
    exact div_le_div_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) h2.le
  have hvc : v = ⟨(p : ℝ) / 2 ^ j, (q : ℝ) / 2 ^ j⟩ := by
    have : v = (((p : ℝ) / 2 ^ j : ℝ) : ℂ) + (((q : ℝ) / 2 ^ j : ℝ) : ℂ) * Complex.I := by
      rw [hv]
      push_cast
      ring
    rw [this]
    apply Complex.ext <;> simp [-Complex.ofReal_div, -Complex.ofReal_pow]
  refine ⟨v, hball ?_, j, p, q, rfl⟩
  rw [Metric.mem_ball, dist_eq_norm]
  refine lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _) ?_
  have hre : (v - z0).re = (p : ℝ) / 2 ^ j - z0.re := by rw [hvc]; rfl
  have him : (v - z0).im = (q : ℝ) / 2 ^ j - z0.im := by rw [hvc]; rfl
  rw [hre, him]
  have h1 := hfl z0.re
  have h3 := hfl z0.im
  rw [← hp] at h1
  rw [← hq] at h3
  linarith

/-- The pushed labels meet every nonempty open subset of the disk. -/
private theorem push_mem_open {O : Set ℂ} (hR : 0 < R) (hw : range w = dyadicSeeds (ext351 a R))
    (hO : IsOpen O) (hne : O.Nonempty) (hD : O ⊆ points dWin) :
    ∃ i, push351 a R (w i) ∈ O := by
  have hext : points (ext351 a R) = {v : ℂ | R < ‖v - a‖} :=
    (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).interior_eq
  have hsub : ∀ v ∈ {v : ℂ | R < ‖v - a‖}, v - a ≠ 0 := by
    intro v hv h
    rw [mem_ofPred_eq, h, norm_zero] at hv
    linarith
  obtain ⟨z0, hz0⟩ : (O \ {0}).Nonempty := by
    obtain ⟨z1, hz1⟩ := hne
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO z1 hz1
    by_cases h : z1 = 0
    · refine ⟨((ε / 2 : ℝ) : ℂ), hball ?_, ?_⟩
      · rw [h, Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (half_pos hε)]
        exact half_lt_self hε
      · exact mem_singleton_iff.not.2 (Complex.ofReal_ne_zero.2 (half_pos hε).ne')
    · exact ⟨z1, hz1, h⟩
  set G : Set ℂ := {v : ℂ | R < ‖v - a‖} ∩ push351 a R ⁻¹' (O \ {0}) with hG
  have hGopen : IsOpen G := by
    refine ContinuousOn.isOpen_inter_preimage ?_
      (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm)
      (hO.sdiff isClosed_singleton)
    exact continuousOn_const.div (continuousOn_id.sub continuousOn_const) hsub
  have hz0n : z0 ≠ 0 := mem_singleton_iff.not.1 hz0.2
  have hz0lt : ‖z0‖ < 1 := by
    have h : z0 ∈ points dWin := hD hz0.1
    rw [points_dWin_ball, Metric.mem_ball, dist_zero_right] at h
    exact h
  have hGne : G.Nonempty := by
    have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hR.ne'
    refine ⟨a + R / z0, ?_, ?_⟩
    · rw [mem_ofPred_eq, add_sub_cancel_left, norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hR, lt_div_iff₀ (norm_pos_iff.2 hz0n)]
      exact mul_lt_of_lt_one_right hR hz0lt
    · have : push351 a R (a + R / z0) = z0 := by
        unfold push351
        rw [add_sub_cancel_left, div_div_cancel₀ hRc]
      rw [mem_preimage, this]
      exact hz0
  obtain ⟨v, hv, hdy⟩ := dyadic_mem_open hGopen hGne
  have hvw : v ∈ range w := by
    rw [hw]
    exact ⟨hext ▸ hv.1, hdy⟩
  obtain ⟨i, hi⟩ := hvw
  exact ⟨i, hi ▸ hv.2.1⟩

/-- The interior of the trace of a level of the growth, read from codes. -/
private def Fine (V : Window) (c : PlaneCode) :=
  ∀ a b : ℚ, a < b → (∀ r : ℚ, r ≤ b → (decodePlane c).η r ∈ points V) →
    Fills (decodePlane c).η a b

private theorem measurable_fine (V : Window) : Measurable (Fine V) := by
  unfold Fine
  refine Measurable.forall fun a => Measurable.forall fun b => Measurable.imp measurable_const
    (Measurable.imp (Measurable.forall fun r => Measurable.imp measurable_const ?_)
      (measurable_fills a b))
  exact measurableSet_setOfPred.1 (V.isOpen.measurableSet.preimage (measurable_code_eta r))

/-- The disk version of the spread of the entrance ray. -/
private theorem exit_fine (h32_2 : type_of% @IGBlueprint.n32_2)
    (h34_5 : type_of% @IGBlueprint.n34_5) (c : ℝ) {V : Window} (hV : exitWindow V dWin)
    {J : Measure (ExitPair dWin)}
    (hJ : ExitPrescription (ordinaryInversion 2) (fun _ => c) V J) :
    ∀ᵐ y ∂J, Fine V (encodePlane y.1) := by
  obtain ⟨W, -, -, hW⟩ := disk_of_plane (ordinaryInversion 2) good_inversion dWin V (fun _ => c)
    (properData_disk c) hV
  have hM : MeasurableSet {y : PlaneCode × Fld W | Fine V y.1} :=
    (measurableSet_setOfPred.2 (measurable_fine V)).preimage measurable_fst
  refine hW _ hM ?_ J hJ
  filter_upwards [entrance_spread h32_2 h34_5] with q hq i g _
  obtain ⟨hcont, hzero, hunb, hfill⟩ := hq
  set e := liftRay q.1 i with he
  have hec : e ∈ N20_0.planeCont := liftRay_cont hcont i
  have hηe : e.η = q.1.η := rfl
  have hηc : Continuous q.1.η := hcont.1.2
  change Fine V (encodePlane (e.exitRay V))
  unfold Fine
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

/-- **The visits are dense.** -/
theorem dense351 (h32_2 : type_of% @IGBlueprint.n32_2) (h34_5 : type_of% @IGBlueprint.n34_5)
    (d : Pair351 P m θ z w A B) :
    ∀ C : View351 a R Ω, Law351 P m θ z w C → ∀ᵐ x ∂P, ∀ s t, s < t →
      Ray.live dWin (C.growth x) t →
        ∃ i u, s < u ∧ u < t ∧ At351 a R w (C.growth x) i u := by
  intro C hC
  have hlaw := hC.2.1
  set c := shift351 θ - m with hc
  have hn := n22_1 (ordinaryInversion 2) dWin (fun _ => c) good_inversion (properData_disk c)
  have hex := exhausts_disk
  have hmax : Maximal (ordinaryInversion 2) dWin (fun _ => c) (exhauster dWin)
      (maximal (ordinaryInversion 2) dWin (fun _ => c)) :=
    Classical.epsilon_spec (hn.2.2.1 _ hex).exists
  obtain ⟨-, -, hlevel⟩ := hmax
  have hfine : ∀ n, ∀ᵐ x ∂P, (C.growth x n).stoppedAt (exhauster dWin n) ∧
      (C.growth x n) ∈ N20_0.planeCont ∧
      Fine (exhauster dWin n) (encodePlane (C.growth x n)) := by
    intro n
    have hpres : ExitPrescription (ordinaryInversion 2) (fun _ => c) (exhauster dWin n)
        (exitJoint (ordinaryInversion 2) (fun _ => c) (exhauster dWin n) dWin) :=
      Classical.epsilon_spec (hn.1 _ (hex.1 n).1).1.exists
    have h : ∀ᵐ y ∂exitJoint (ordinaryInversion 2) (fun _ => c) (exhauster dWin n) dWin,
        y.1.stoppedAt (exhauster dWin n) ∧ y.1 ∈ N20_0.planeCont ∧
          Fine (exhauster dWin n) (encodePlane y.1) := by
      filter_upwards [hpres.2.1, N22_1.exit_continuous hpres,
        exit_fine h32_2 h34_5 c (hex.1 n).1 hpres] with y h1 h2 h3
      exact ⟨h1.1, h2, h3⟩
    rw [← (hlevel n).2] at h
    have h' := ae_of_ae_map (hlevel n).1 h
    rw [← hlaw.2] at h'
    exact ae_of_ae_map hlaw.1 h'
  filter_upwards [ae_all_iff.2 hfine, growth_regular hlaw] with x hx hreg s t hst ⟨n, hn'⟩
  obtain ⟨hstop, hcont, hfill⟩ := hx n
  set X := C.growth x with hX
  set V := exhauster dWin n with hV
  set T := (X n).exitTime V with hT
  have htT : t ≤ T := hn'
  obtain ⟨p, hsp, hpt⟩ := exists_rat_btwn hst
  obtain ⟨q, hpq, hqt⟩ := exists_rat_btwn hpt
  have hpq' : p < q := by exact_mod_cast hpq
  have hqT : (q : ℝ) < T := hqt.trans_le htT
  have hin : ∀ u : ℝ, u ≤ q → (X n).η u ∈ points V := fun u hu =>
    hstop.2.1 u (hu.trans_lt hqT)
  have hdec : decodePlane (encodePlane (X n)) = X n := decodePlane_encode hcont
  have hF : Fills (X n).η p q := by
    have h := hfill p q hpq'
    rw [hdec] at h
    exact h fun r hr => hin r (by exact_mod_cast hr)
  have hηc : Continuous (X n).η := hcont.1.2
  set O := interior ((X n).η '' Icc (p : ℝ) q) with hO
  have hOne : O.Nonempty := (fills_iff hηc hpq').1 hF
  have hOD : O ⊆ points dWin := by
    intro y hy
    obtain ⟨u, hu, rfl⟩ := interior_subset hy
    exact (hex.1 n).1.2.2.2 (subset_closure (hin u hu.2))
  obtain ⟨i, hi⟩ := push_mem_open d.radius d.labels isOpen_interior hOne hOD
  obtain ⟨u, hu, hηu⟩ := interior_subset hi
  have huT : u ≤ Ray.endTime dWin X n := hu.2.trans hqT.le
  refine ⟨i, u, hsp.trans_le hu.1, hu.2.trans_lt hqt, ⟨n, huT⟩, ?_⟩
  rw [atPoint_disk hreg.1 hreg.2 huT]
  exact hηu

end IGBlueprint.Lib.N35_1

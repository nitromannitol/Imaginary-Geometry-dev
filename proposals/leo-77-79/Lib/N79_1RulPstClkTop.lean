import IGBlueprint.Lib.N79_1RulPstClk

/-!
# `ClockStep`

`eta C t` is the point of the curve `C` at which the clock `kap` of the beginning of `C` comes to `t`. In the clock `kap` each simple half path
is again a simple half path.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1RulPst.Clk

open IGBlueprint N79_1Rul N79_1RulMov N79_1RulWll N79_1RulPst
open IGBlueprint.Lib.N29_8Fin (hcurve)
open IGBlueprint.Lib.N79_1RulWst (runTo)
open IGBlueprint.Lib.N62_7Fin (Clocked Clk exists_clocked ofFun_reparam)
open N40_4Fin (hcf hcf_cont)

/-- The rational places. -/
def Qp : Type := {q : ℚ // (q : ℝ) ∈ Icc (0 : ℝ) 1}

instance : Countable Qp := inferInstanceAs (Countable {q : ℚ // (q : ℝ) ∈ Icc (0 : ℝ) 1})
instance : Nonempty Qp := ⟨⟨0, by simp⟩⟩

/-- The candidate `q` for the place at which the clock comes to `t`. -/
def cand (C : Curve) (t : ℝ≥0) (q : Qp) : ℝ := if t ≤ kap (C.part 0 q.1) then (q.1 : ℝ) else 1

/-- The place at which the clock comes to `t`. -/
def plc (C : Curve) (t : ℝ≥0) : ℝ := ⨅ q : Qp, cand C t q

/-- **The path in its clock.** -/
def eta (C : Curve) (t : ℝ≥0) : ℂ := value (C.run (plc C t))

theorem measurable_eta (t : ℝ≥0) : Measurable fun C => eta C t := by
  have h1 : Measurable fun C => plc C t := by
    refine Measurable.iInf fun q => Measurable.ite ?_ measurable_const measurable_const
    exact measurableSet_le measurable_const
      (measurable_kap.comp (CurveMeas.measurable_part.comp (f := fun C : Curve => (C, (0 : ℝ), (q.1 : ℝ))) (measurable_id.prodMk measurable_const)))
  exact N1_1.measurable_value.comp (N77_2Fin.meas_runs.comp (measurable_id.prodMk h1))

variable {X : HalfPath}

theorem runTo_injOn (hi : Function.Injective X.η) {s : ℝ≥0} (hs : s ≠ 0) :
    InjOn (fun u : ℝ => pt (X.η (s * u).toNNReal)) (Icc 0 1) := fun a ha b hb h => by
  have hs' : (0 : ℝ) < s := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hs)
  have h1 := (Real.toNNReal_eq_toNNReal_iff (mul_nonneg s.2 ha.1) (mul_nonneg s.2 hb.1)).1 (hi (OnePoint.coe_injective h))
  exact mul_left_cancel₀ hs'.ne' h1

/-- An initial piece of an initial piece. -/
theorem runTo_part {s : ℝ≥0} {φ : ℝ → ℝ} (hφ : Clocked (fun u : ℝ => pt (X.η (s * u).toNNReal)) φ) {β : ℝ}
    (hβ : β ∈ Icc (0 : ℝ) 1) : (runTo X s).part 0 (φ β) = runTo X (s * β).toNNReal := by
  rw [runTo_coe, runTo_coe, N63_7Fin.part_begin hφ hβ]
  congr 1; funext u
  rw [Real.coe_toNNReal ((s : ℝ) * β) (mul_nonneg s.2 hβ.1), mul_assoc]

/-- **The path is read from its initial piece.** -/
theorem eta_runTo (hX : X.valid) (hi : Function.Injective X.η) (hk : ∀ s : ℝ≥0, kap (runTo X s) = s) (s t : ℝ≥0) :
    eta (runTo X s) t = X.η (min t s) := by
  obtain ⟨φ, hφ⟩ := exists_clocked (runTo_cont hX s).continuousOn
  have hrun : ∀ u ∈ Icc (0 : ℝ) 1, (runTo X s).run (φ u) = pt (X.η (s * u).toNNReal) := fun u hu => by
    rw [runTo_coe]; exact hφ.run u hu
  rcases eq_or_ne s 0 with rfl | hs
  · have hmem : plc (runTo X (0 : ℝ≥0)) t ∈ Icc (0 : ℝ) 1 := by
      have hc : ∀ q : Qp, cand (runTo X (0 : ℝ≥0)) t q ∈ Icc (0 : ℝ) 1 := fun q => by
        unfold cand; split_ifs
        · exact q.2
        · exact ⟨zero_le_one, le_rfl⟩
      exact ⟨le_ciInf fun q => (hc q).1, (ciInf_le ⟨0, by rintro _ ⟨q, rfl⟩; exact (hc q).1⟩ (Classical.arbitrary Qp)).trans (hc _).2⟩
    obtain ⟨u, hu, e⟩ := hφ.surj hmem
    unfold eta
    rw [← e, hrun u hu]
    simp only [NNReal.coe_zero, zero_mul, Real.toNNReal_zero, min_eq_right (zero_le (a := t))]
    rfl
  have hs' : (0 : ℝ) < s := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hs)
  have hst : StrictMonoOn φ (Icc 0 1) := hφ.strict fun a b ha hab hb =>
    ⟨b, ⟨hab.le, le_rfl⟩, fun e => hab.ne' (runTo_injOn hi hs ⟨ha.trans hab.le, hb⟩ ⟨ha, hab.le.trans hb⟩ e)⟩
  set β : ℝ := (min t s : ℝ≥0) / s with hβ
  have hms : ((min t s : ℝ≥0) : ℝ) ≤ s := NNReal.coe_le_coe.2 (min_le_right t s)
  have hβI : β ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hs').2 hms⟩
  have hsβ : (s : ℝ) * β = (min t s : ℝ≥0) := mul_div_cancel₀ _ hs'.ne'
  -- the clock at the place `φ b`
  have hkp : ∀ b ∈ Icc (0 : ℝ) 1, (t ≤ kap ((runTo X s).part 0 (φ b)) ↔ (t : ℝ) ≤ s * b) := fun b hb => by
    rw [runTo_part hφ hb, hk]
    exact Real.le_toNNReal_iff_coe_le (mul_nonneg s.2 hb.1)
  have hlow : ∀ q : Qp, φ β ≤ cand (runTo X s) t q := fun q => by
    unfold cand; split_ifs with h
    · obtain ⟨b, hb, e⟩ := hφ.surj q.2
      rw [← e] at h ⊢
      refine hφ.mono hβI hb ?_
      have h1 := (hkp b hb).1 h
      rw [hβ, div_le_iff₀ hs', mul_comm]
      exact (NNReal.coe_le_coe.2 (min_le_left t s)).trans h1
    · exact (hφ.maps hβI).2
  have hbd : BddBelow (range (cand (runTo X s) t)) := ⟨φ β, by rintro _ ⟨q, rfl⟩; exact hlow q⟩
  have hplc : plc (runTo X s) t = φ β := by
    refine le_antisymm (le_of_forall_gt fun y hy => ?_) (le_ciInf hlow)
    rcases (hφ.maps hβI).2.eq_or_lt with h1 | h1
    · refine (ciInf_le hbd (Classical.arbitrary Qp)).trans_lt (lt_of_le_of_lt ?_ hy)
      rw [h1]; unfold cand; split_ifs
      · exact (Classical.arbitrary Qp).2.2
      · exact le_rfl
    · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_min hy h1)
      have hq : (q : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨(hφ.maps hβI).1.trans hq1.le, (hq2.trans_le (min_le_right _ _)).le⟩
      refine (ciInf_le hbd ⟨q, hq⟩).trans_lt (lt_of_le_of_lt (le_of_eq ?_) (hq2.trans_le (min_le_left _ _)))
      obtain ⟨b, hb, e⟩ := hφ.surj hq
      have hβb : β < b := (hst.lt_iff_lt hβI hb).1 (by rw [e]; exact hq1)
      have hts : t ≤ s := by
        by_contra hn
        have : β = 1 := by rw [hβ, min_eq_right (not_le.1 hn).le]; exact div_self hs'.ne'
        linarith [hb.2]
      refine ite_eq_left ?_
      show t ≤ kap ((runTo X s).part 0 (q : ℝ))
      rw [← e, hkp b hb]
      rw [min_eq_left hts] at hsβ
      rw [← hsβ]; exact mul_le_mul_of_nonneg_left hβb.le hs'.le
  unfold eta
  rw [hplc, hrun β hβI, hsβ, Real.toNNReal_coe]
  rfl

/-- The path in another time. -/
def slow (X : HalfPath) (e : ℝ≥0 ≃o ℝ≥0) : HalfPath := ⟨fun s => X.η (e s)⟩

theorem slow_valid (hX : X.valid) (e : ℝ≥0 ≃o ℝ≥0) : (slow X e).valid := by
  refine ⟨hX.1.comp e.continuous, ?_, fun t => hX.2.2.1 _, hX.2.2.2.1.comp e.tendsto_atTop, ?_⟩
  · show X.η (e 0) = 0
    rw [show e 0 = 0 from e.map_bot]; exact hX.2.1
  · exact hX.2.2.2.2.preimage e.toHomeomorph.isOpenMap

theorem slow_runTo (hX : X.valid) (e : ℝ≥0 ≃o ℝ≥0) (s : ℝ≥0) : runTo (slow X e) s = runTo X (e s) := by
  have e0 : e 0 = 0 := e.map_bot
  rw [runTo_coe, runTo_coe]
  rcases eq_or_ne s 0 with rfl | hs
  · congr 1; funext u; simp [slow, e0]
  have hp : (0 : ℝ) < e s := by
    have : e 0 < e s := e.strictMono (pos_iff_ne_zero.2 hs)
    rw [e0] at this; exact this
  have hle : ∀ u ∈ Icc (0 : ℝ) 1, (s * u : ℝ).toNNReal ≤ s := fun u hu => Real.toNNReal_le_iff_le_coe.2 (mul_le_of_le_one_right s.2 hu.2)
  refine ofFun_reparam (φ := fun u => (e (s * u).toNNReal : ℝ) / e s) (runTo_cont hX (e s)).continuousOn ⟨?_, ?_, ?_⟩ fun u hu => ?_
  · intro a ha b hb hab
    exact div_le_div_of_nonneg_right (NNReal.coe_le_coe.2 (e.monotone (Real.toNNReal_le_toNNReal (mul_le_mul_of_nonneg_left hab s.2)))) hp.le
  · intro u hu
    exact ⟨by positivity, (div_le_one hp).2 (NNReal.coe_le_coe.2 (e.monotone (hle u hu)))⟩
  · intro y hy
    have hs' : (0 : ℝ) < s := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hs)
    set v : ℝ≥0 := e.symm ((e s : ℝ) * y).toNNReal with hv
    have h1 : v ≤ s := by
      rw [hv, ← e.symm_apply_apply s]
      refine e.symm.monotone ?_
      rw [e.symm_apply_apply]
      exact Real.toNNReal_le_iff_le_coe.2 (mul_le_of_le_one_right hp.le hy.2)
    refine ⟨(v : ℝ) / s, ⟨by positivity, (div_le_one hs').2 h1⟩, ?_⟩
    show (e ((s : ℝ) * (v / s)).toNNReal : ℝ) / e s = y
    rw [mul_div_cancel₀ _ hs'.ne', Real.toNNReal_coe, hv, e.apply_symm_apply, Real.coe_toNNReal _ (mul_nonneg hp.le hy.1), mul_div_cancel_left₀ _ hp.ne']
  · show pt (X.η ((e s : ℝ) * ((e (s * u).toNNReal : ℝ) / e s)).toNNReal) = _
    rw [mul_div_cancel₀ _ hp.ne', Real.toNNReal_coe]; rfl

theorem slow_hcurve (hX : X.valid) (e : ℝ≥0 ≃o ℝ≥0) : hcurve (slow X e) = hcurve X := by
  have hI : ∀ t, un t ∈ Icc (0 : ℝ) 1 := fun t => Ico_subset_Icc_self (un_mem t)
  have hd : ∀ u ∈ Icc (0 : ℝ) 1, ¬ u < 1 → u = 1 := fun u hu h => hu.2.antisymm (not_lt.1 h)
  refine ofFun_reparam (g := hcf X) (φ := fun u => if u < 1 then un (e (tm u).toNNReal) else 1) (hcf_cont hX) ⟨?_, ?_, ?_⟩ fun u hu => ?_
  · intro a ha b hb hab
    show (if a < 1 then _ else _) ≤ if b < 1 then _ else _
    by_cases h2 : b < 1
    · rw [ite_eq_left (hab.trans_lt h2), ite_eq_left h2]
      exact un_mono.monotone (e.monotone (Real.toNNReal_le_toNNReal (tm_mono.monotoneOn ⟨ha.1, hab.trans_lt h2⟩ ⟨hb.1, h2⟩ hab)))
    · rw [ite_eq_right h2]; split_ifs
      · exact (hI _).2
      · exact le_rfl
  · intro u hu
    show (if u < 1 then _ else _) ∈ _
    split_ifs
    · exact hI _
    · exact ⟨zero_le_one, le_rfl⟩
  · intro y hy
    by_cases h : y < 1
    · refine ⟨un (e.symm (tm y).toNNReal), hI _, ?_⟩
      show (if _ < (1 : ℝ) then _ else _) = y
      rw [ite_eq_left (un_mem _).2, tm_un, e.apply_symm_apply, un_tm ⟨hy.1, h⟩]
    · exact ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [hd y hy h]⟩
  · by_cases h : u < 1
    · simp only [ite_eq_left h, hcf, ite_eq_left (un_mem _).2]
      rw [show (un (e (tm u).toNNReal) / (1 - un (e (tm u).toNNReal))).toNNReal = e (tm u).toNNReal from tm_un _]
      rfl
    · simp only [ite_eq_right h, hcf, lt_irrefl, ite_false]

/-- **The places of the curve of the whole path in the time of the path.** -/
theorem exists_places (hX : X.valid) (hi : Function.Injective X.η) : ∃ N : ℝ≥0 ≃o ℝ≥0, ∀ s : ℝ≥0, upTo X s = runTo X (N s) := by
  obtain ⟨φ, hφ, hs⟩ := hcf_clock hX hi
  have hI : ∀ t, un t ∈ Icc (0 : ℝ) 1 := fun t => Ico_subset_Icc_self (un_mem t)
  have h01 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hp : ∀ t, φ (un t) ∈ Ico (0 : ℝ) 1 := fun t => ⟨(hφ.maps (hI t)).1, by
    have := hs (hI t) h01 (un_mem t).2
    rwa [hφ.one] at this⟩
  have hm : StrictMono fun t : ℝ≥0 => (tm (φ (un t))).toNNReal := fun s t h => by
    have h1 := tm_mono (hp s) (hp t) (hs (hI s) (hI t) (un_mono h))
    exact (Real.toNNReal_lt_toNNReal_iff (lt_of_le_of_lt (div_nonneg (hp s).1 (by linarith [(hp s).2])) h1)).2 h1
  have hsu : Function.Surjective fun t : ℝ≥0 => (tm (φ (un t))).toNNReal := fun s => by
    obtain ⟨u, hu, e⟩ := hφ.surj (hI s)
    have h1 : u < 1 := lt_of_le_of_ne hu.2 fun h => by
      rw [h, hφ.one] at e; exact (un_mem s).2.ne' e
    refine ⟨(tm u).toNNReal, ?_⟩
    show (tm (φ (un (tm u).toNNReal))).toNNReal = s
    rw [un_tm ⟨hu.1, h1⟩, e, tm_un]
  refine ⟨(hm.orderIsoOfSurjective _ hsu).symm, fun s => ?_⟩
  set t := (hm.orderIsoOfSurjective _ hsu).symm s with ht
  have h1 : (tm (φ (un t))).toNNReal = s := (hm.orderIsoOfSurjective _ hsu).apply_symm_apply s
  have h2 := place_run hX hφ (un_mem t)
  rw [tm_un] at h2
  rw [← h2]
  unfold upTo ending
  rw [ite_eq_right ENNReal.coe_ne_top, ENNReal.coe_toReal]
  congr 1
  show un s = _
  rw [← h1, un_tm (hp t)]

end IGBlueprint.Lib.N79_1RulPst.Clk

namespace IGBlueprint.Lib.N79_1RulPst

open IGBlueprint

open Clk

/-- **Part 2: a clock.** -/
theorem clockStep : ClockStep := by
  refine ⟨kap, eta, measurable_kap, measurable_eta, fun X hX hi => ?_⟩
  obtain ⟨hm, hs⟩ := kap_props hX hi
  obtain ⟨N, hN⟩ := exists_places hX hi
  set K : ℝ≥0 ≃o ℝ≥0 := hm.orderIsoOfSurjective _ hs with hK
  have hKa : ∀ t, K t = kap (N79_1RulWst.runTo X t) := fun t => rfl
  have hv := slow_valid hX K.symm
  have hj : Function.Injective (slow X K.symm).η := hi.comp K.symm.injective
  have hk : ∀ s : ℝ≥0, kap (N79_1RulWst.runTo (slow X K.symm) s) = s := fun s => by
    rw [slow_runTo hX, ← hKa, K.apply_symm_apply]
  refine ⟨slow X K.symm, N.trans K, hv, hj, slow_hcurve hX _, fun s => ?_, fun s t => ⟨hk s, eta_runTo hv hj hk s t⟩⟩
  rw [slow_runTo hX, hN]
  show N79_1RulWst.runTo X (K.symm (K (N s))) = _
  rw [K.symm_apply_apply]

end IGBlueprint.Lib.N79_1RulPst

import IGBlueprint.Lib.N61_1F

/-!
# Node 61.1, step (F): the stopped test for almost every dilation

* A skip landing of a stopped curve `c.through U` is a skip landing of `c`
  (`exists_skips_of_through`).
* The event "a skip landing lies in `N'`" is Borel for Borel `N'`: a skip landing is the first visit
  of `Fz b q M` at a positive time, before any visit of the levels `Fz b (y + 1/(n+1)) n` above a
  rational `0 ≤ y < q` (`sk_of_skips`, `skips_of_sk`, `Bad`).
* For almost every `k > 0`, the stopped law of the dilated word charges no curve with a skip landing
  in a given null set (`ae_avoid_stopped`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N61_1

open IGBlueprint IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.N2_9

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

local notation "I" => unitInterval

/-! ### Prefixes -/

theorem exists_tmul_eq {τ v : I} (hv : v ≤ τ) : ∃ s, tmul τ s = v := by
  have hv' : (v : ℝ) ≤ τ := hv
  rcases eq_or_lt_of_le τ.2.1 with h0 | hpos
  · refine ⟨0, Subtype.ext ?_⟩
    show (τ : ℝ) * 0 = v
    linarith [v.2.1]
  · refine ⟨⟨v / τ, div_nonneg v.2.1 τ.2.1, (div_le_one hpos).2 hv'⟩, Subtype.ext ?_⟩
    show (τ : ℝ) * (v / τ) = v
    exact mul_div_cancel₀ _ hpos.ne'

theorem tmul_le (τ s : I) : tmul τ s ≤ τ :=
  show (τ : ℝ) * s ≤ τ from mul_le_of_le_one_right τ.2.1 s.2.2

theorem tmul_mono (τ : I) {s s' : I} (h : s' ≤ s) : tmul τ s' ≤ tmul τ s :=
  show (τ : ℝ) * s' ≤ τ * s from mul_le_mul_of_nonneg_left h τ.2.1

theorem tmul_zero (τ : I) : tmul τ 0 = 0 := Subtype.ext (mul_zero (τ : ℝ))

/-- **A skip landing of a stopped curve is a skip landing of the curve.** -/
theorem exists_skips_of_through {c : Curve} {U : Set Sph} {s : Side} {x : ℝ}
    (h : ∃ t, skips (c.through U) s t x) : ∃ t, skips c s t x := by
  have hm := matchCost_through c U
  rw [exists_skips_iff] at h ⊢
  obtain ⟨hray, h0, hran, y, hy, hz⟩ := h
  rw [range_rep_eq hm] at hran
  obtain ⟨s1, hs1⟩ := hran
  have hv : c.rep (tmul (tau c U) s1) = realPt x := hs1
  refine ⟨hray, fun h0' => h0 ?_, ⟨_, hv⟩, y, hy, fun z hz' => hz z ?_⟩
  · rw [apply_zero_eq hm]
    show c.rep (tmul (tau c U) 0) = realPt x
    rw [tmul_zero]
    exact h0'
  · rw [preVisit_eq hm]
    obtain ⟨u, hu, hu'⟩ := hz'
    have hut : u ≤ tau c U := by
      by_contra hlt
      push_neg at hlt
      exact hu' _ ((tmul_le _ _).trans hlt.le) hv
    obtain ⟨s2, hs2⟩ := exists_tmul_eq hut
    refine ⟨s2, ?_, fun s3 hs3 => ?_⟩
    · show c.rep (tmul (tau c U) s2) = realPt z
      rw [hs2]
      exact hu
    · show c.rep (tmul (tau c U) s3) ≠ realPt x
      exact hu' _ ((tmul_mono _ hs3).trans (le_of_eq hs2))

/-! ### The Borel skip event -/

def sOf : Bool → Side
  | true => .right
  | false => .left

theorem sign_sOf (b : Bool) : (sOf b).sign = sg b := by cases b <;> rfl

/-- First visit of `Fz b q M` at a positive time, before any visit of the levels above `y`. -/
def Sk (b : Bool) (q : ℚ) (M : ℕ) (y : ℚ) : Set Curve :=
  {A | (0 : ℝ) ≤ y ∧ 0 < A.firstTime (Fz b q M) ∧ G b q M A ∈ Fz b q M ∧
    ∀ n : ℕ, A.firstTime (Fz b q M) ≤ A.firstTime (Fz b (y + 1 / ((n : ℚ) + 1)) n)}

theorem measurableSet_Sk (b : Bool) (q : ℚ) (M : ℕ) (y : ℚ) : MeasurableSet (Sk b q M y) := by
  have h1 := measurable_firstTime (isClosed_Fz b q M)
  have e : Sk b q M y = {_A : Curve | (0 : ℝ) ≤ y} ∩ ({A | 0 < A.firstTime (Fz b q M)} ∩
      (G b q M ⁻¹' Fz b q M ∩ ⋂ n : ℕ, {A | A.firstTime (Fz b q M) ≤
        A.firstTime (Fz b (y + 1 / ((n : ℚ) + 1)) n)})) := by
    ext A
    simp only [Sk, mem_setOf_eq, mem_inter_iff, mem_preimage, mem_iInter]
  rw [e]
  exact (MeasurableSet.const _).inter ((measurableSet_lt measurable_const h1).inter
    (((measurable_G b q M) (isClosed_Fz b q M).measurableSet).inter
      (MeasurableSet.iInter fun n => measurableSet_le h1 (measurable_firstTime (isClosed_Fz _ _ _)))))

theorem sk_of_skips {A : Curve} {s : Side} {t x : ℝ} (h : skips A s t x) :
    ∃ b q M y, y < q ∧ A ∈ Sk b q M y ∧ G b q M A = realPt x := by
  obtain ⟨⟨ht0, ht1⟩, hrun, hray, y, hy, hz⟩ := h
  have hray' : 0 < s.sign * x := hray
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (max_lt hy hray')
  obtain ⟨y', hy1, hy2⟩ := exists_rat_btwn hq1
  obtain ⟨M, hM⟩ := exists_nat_ge (s.sign * x)
  have hy0 : (0 : ℝ) ≤ y' := (le_max_right _ _).trans hy1.le
  have hyy : y < y' := (le_max_left _ _).trans_lt hy1
  have hq0 : (0 : ℝ) < q := hy0.trans_lt hy2
  have hxZ : x ∈ Z (bOf s) q M := by
    refine ⟨⟨?_, ?_⟩, hq0⟩
    · show (q : ℝ) ≤ sg (bOf s) * x
      rw [sg_bOf]
      exact hq2.le
    · show sg (bOf s) * x ≤ M
      rw [sg_bOf]
      exact hM
  have htI : t ∈ I := ⟨ht0.le, ht1⟩
  -- no real point above `y` before `t`
  have hbefore : ∀ (q' : ℚ) (M' : ℕ), y < q' → ∀ u ∈ {t ∈ I | A.run t ∈ Fz (bOf s) q' M'},
      t ≤ u := by
    intro q' M' hq' u hu
    obtain ⟨huI, z, hzZ, hzr⟩ := hu
    by_contra hlt
    push_neg at hlt
    have h1 := hz z ⟨u, ⟨huI.1, hlt⟩, hzr.symm⟩
    have h2 : (q' : ℝ) ≤ sg (bOf s) * z := hzZ.1.1
    rw [sg_bOf] at h2
    linarith
  have hft : A.firstTime (Fz (bOf s) q M) = t := by
    refine le_antisymm (csInf_le (bdd_first A _) (mem_insert_of_mem _ ⟨htI, ⟨x, hxZ, hrun.symm⟩⟩))
      (le_csInf ⟨1, mem_insert _ _⟩ fun u hu => ?_)
    rcases hu with rfl | hu
    · exact ht1
    · exact hbefore q M (hyy.trans (by exact_mod_cast hy2)) u hu
  have hG : G (bOf s) q M A = realPt x := by
    show A.rep (tau A (Fz (bOf s) q M)) = realPt x
    rw [show tau A (Fz (bOf s) q M) = ⟨t, htI⟩ from Subtype.ext hft, ← run_of_mem htI]
    exact hrun
  refine ⟨bOf s, q, M, y', by exact_mod_cast hy2, ⟨hy0, by rw [hft]; exact ht0, ⟨x, hxZ, hG.symm⟩,
    fun n => ?_⟩, hG⟩
  rw [hft]
  refine le_csInf ⟨1, mem_insert _ _⟩ fun u hu => ?_
  rcases hu with rfl | hu
  · exact ht1
  · refine hbefore _ n ?_ u hu
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    push_cast
    linarith

theorem skips_of_sk {A : Curve} {b : Bool} {q : ℚ} {M : ℕ} {y : ℚ} (hyq : y < q)
    (hA : A ∈ Sk b q M y) : ∃ t x, skips A (sOf b) t x ∧ G b q M A = realPt x := by
  obtain ⟨hy0, ht0, ⟨x, hxZ, hGx⟩, hn⟩ := hA
  have hq1 : (q : ℝ) ≤ sg b * x := hxZ.1.1
  have hyq' : (y : ℝ) < q := by exact_mod_cast hyq
  have htI : A.firstTime (Fz b q M) ∈ I := ⟨ht0.le, firstTime_le_one _ _⟩
  refine ⟨A.firstTime (Fz b q M), x, ⟨⟨ht0, firstTime_le_one _ _⟩, ?_, ?_, y, ?_, ?_⟩, hGx.symm⟩
  · rw [run_of_mem htI]
    exact hGx.symm
  · show 0 < (sOf b).sign * x
    rw [sign_sOf]
    linarith
  · rw [sign_sOf]
    linarith
  · rintro z ⟨u, ⟨hu0, hut⟩, hrun⟩
    rw [sign_sOf]
    by_contra hlt
    push_neg at hlt
    obtain ⟨n1, hn1⟩ := exists_nat_one_div_lt (sub_pos.2 hlt)
    obtain ⟨n2, hn2⟩ := exists_nat_ge (sg b * z)
    obtain ⟨m, hm⟩ : ∃ m : ℕ, n1 ≤ m ∧ n2 ≤ m := ⟨max n1 n2, le_max_left _ _, le_max_right _ _⟩
    have hm1 : ((n1 : ℕ) : ℝ) ≤ ((m : ℕ) : ℝ) := Nat.cast_le.2 hm.1
    have hm2 : ((n2 : ℕ) : ℝ) ≤ ((m : ℕ) : ℝ) := Nat.cast_le.2 hm.2
    have hd : 1 / ((m : ℝ) + 1) ≤ 1 / ((n1 : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have hd0 : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    have hmem : A.run u ∈ Fz b (y + 1 / ((m : ℚ) + 1)) m := by
      refine ⟨z, ⟨⟨?_, ?_⟩, ?_⟩, hrun.symm⟩
      · show ((y + 1 / ((m : ℚ) + 1) : ℚ) : ℝ) ≤ sg b * z
        push_cast
        linarith
      · show sg b * z ≤ ((m : ℕ) : ℝ)
        linarith
      · show (0 : ℝ) < ((y + 1 / ((m : ℚ) + 1) : ℚ) : ℝ)
        push_cast
        linarith
    have huI : u ∈ I := ⟨hu0, hut.le.trans (firstTime_le_one _ _)⟩
    have h3 : A.firstTime (Fz b (y + 1 / ((m : ℚ) + 1)) m) ≤ u :=
      csInf_le (bdd_first A _) (mem_insert_of_mem _ ⟨huI, hmem⟩)
    have h4 := hn m
    linarith

/-- The Borel event "a skip landing lies in `N'`". -/
def Bad (N' : Set ℝ) : Set Curve :=
  ⋃ b, ⋃ q, ⋃ M, ⋃ y, ⋃ (_ : y < q), Sk b q M y ∩ G b q M ⁻¹' (realPt '' N')

theorem measurableSet_Bad {N' : Set ℝ} (hN' : MeasurableSet N') : MeasurableSet (Bad N') := by
  have hI : MeasurableSet (realPt '' N') :=
    hN'.image_of_continuousOn_injOn continuous_realPt.continuousOn realPt_injective.injOn
  exact MeasurableSet.iUnion fun b => MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun M =>
    MeasurableSet.iUnion fun y => MeasurableSet.iUnion fun _ =>
      (measurableSet_Sk b q M y).inter ((measurable_G b q M) hI)

theorem mem_Bad {N' : Set ℝ} {A : Curve} {s : Side} {t x : ℝ} (h : skips A s t x) (hx : x ∈ N') :
    A ∈ Bad N' := by
  obtain ⟨b, q, M, y, hyq, hA, hG⟩ := sk_of_skips h
  exact mem_iUnion.2 ⟨b, mem_iUnion.2 ⟨q, mem_iUnion.2 ⟨M, mem_iUnion.2 ⟨y, mem_iUnion.2 ⟨hyq,
    hA, show G b q M A ∈ realPt '' N' from ⟨x, hx, hG.symm⟩⟩⟩⟩⟩⟩

theorem exists_of_mem_Bad {N' : Set ℝ} {A : Curve} (h : A ∈ Bad N') :
    ∃ s t x, skips A s t x ∧ x ∈ N' := by
  simp only [Bad, mem_iUnion] at h
  obtain ⟨b, q, M, y, hyq, hA, z, hz, hzG⟩ := h
  obtain ⟨t, x, hs, hG⟩ := skips_of_sk hyq hA
  rw [hG] at hzG
  exact ⟨sOf b, t, x, hs, realPt_injective hzG ▸ hz⟩

/-- The union of boxes is closed. -/
theorem isClosed_union (L : Boxes) : IsClosed L.union := by
  have e : L.union = closure half ∩ ⋃ i, pt '' Metric.closedBall ((L.x i : ℝ) : ℂ) (L.r i) := by
    ext p
    constructor
    · rintro ⟨hp, hne, i, hi⟩
      refine ⟨hp, mem_iUnion.2 ⟨i, ?_⟩⟩
      cases p using OnePoint.rec with
      | infty => exact absurd rfl hne
      | coe z =>
        refine ⟨z, ?_, rfl⟩
        rw [Metric.mem_closedBall, dist_eq_norm]
        exact hi
    · rintro ⟨hp, hU⟩
      obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.1 hU
      refine ⟨hp, fun h => OnePoint.coe_ne_infty z h, i, ?_⟩
      rw [Metric.mem_closedBall, dist_eq_norm] at hz
      exact hz
  rw [e]
  exact isClosed_closure.inter (isClosed_iUnion_of_finite fun i =>
    ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed)

/-- **(F), stopped form.** For almost every `k > 0`, the stopped law of the dilated word is
carried by a Borel set of curves with no skip landing in `N`. -/
theorem ae_avoid_stopped {q : ℝ} {w : Word} (hq : 0 < q) (hw : w.ordered) (L : Boxes)
    {N : Set ℝ} (hN : volume N = 0) :
    ∀ᵐ k ∂volume, 0 < k → ∃ B : Set Curve, MeasurableSet B ∧ L.stopped q (wdil k w) B = 0 ∧
      ∀ A ∉ B, ∀ s t x, skips A s t x → x ∉ N := by
  obtain ⟨N', hNN', hN'm, hN'0⟩ := exists_measurable_superset_of_null hN
  filter_upwards [ae_avoid_wdil hq hw hN'0] with k hk hkpos
  refine ⟨Bad N', measurableSet_Bad hN'm, ?_, fun A hA s t x hs hx => hA (mem_Bad hs (hNN' hx))⟩
  unfold Boxes.stopped
  rw [Measure.map_apply (measurable_through (isClosed_union L)) (measurableSet_Bad hN'm)]
  refine measure_mono_null (fun A hA => ?_) (ae_iff.1 (hk hkpos))
  obtain ⟨s, t, x, hs, hx⟩ := exists_of_mem_Bad hA
  obtain ⟨t', ht'⟩ := exists_skips_of_through ⟨t, hs⟩
  exact fun hall => hall s t' x ht' hx

end IGBlueprint.Lib.N61_1

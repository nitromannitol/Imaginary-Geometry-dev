import IGBlueprint.Lib.N37_4FinGrpMea

/-!
# Node 37.4, `MeasStep` and `LocalStep`: the part in a face is measurable, second half

`w` are the paths of the stages of a ray. `Cod.vis`, `Cod.upt`, `Cod.cut`: the visits, the times and the parts in terms of `w`. `aem_resp`:
the part of a random ray in a fixed face is measurable, and so is the event of a visit. `ae_code`: the paths of a second ray.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N25_6Fin
open IGBlueprint.Lib.N28_2Fin (Fine low_alive)

variable {X : Type} [MeasurableSpace X]

/-- **A random curve is measurable if its points are.** -/
theorem aem_ofFun {μ : Measure X} {F : X → ℝ → Sph} (hF : ∀ u, Measurable fun x => F x u) (hc : ∀ᵐ x ∂μ, ContinuousOn (F x) (Icc 0 1)) :
    AEMeasurable (fun x => Curve.ofFun (F x)) μ := by
  set N : Set X := toMeasurable μ {x | ¬ ContinuousOn (F x) (Icc 0 1)} with hN
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN0 : μ N = 0 := by rw [hN, measure_toMeasurable]; exact ae_iff.1 hc
  have hNc : ∀ x, x ∉ N → ContinuousOn (F x) (Icc 0 1) := fun x hx => by
    by_contra hp; exact hx (subset_toMeasurable _ _ hp)
  let R : X → RawCurve := fun x => if h : x ∉ N then ⟨fun u => F x u, continuousOn_iff_continuous_domRestrict.1 (hNc x h)⟩ else ContinuousMap.const _ (pt 0)
  have hR : Measurable R := by
    let _ : MetricSpace Sph := CurveBorel.sphMetric
    refine ContinuousMap.measurable_iff_eval.2 fun u => ?_
    have : (fun x => R x u) = fun x => if x ∉ N then F x u else pt 0 := by
      funext x
      by_cases h : x ∉ N
      · rw [ite_eq_left h]; show (dite _ _ _ : RawCurve) u = _; rw [dite_eq_left h]; rfl
      · rw [ite_eq_right h]; show (dite _ _ _ : RawCurve) u = _; rw [dite_eq_right h]; rfl
    rw [this]
    exact Measurable.ite hNm.compl (hF u) measurable_const
  refine ⟨fun x => Curve.ofRaw (R x), N29_8Plane.measurable_ofRaw.comp hR, ?_⟩
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN0] with x hx
  refine (N1_2.ofFun_eq_ofRaw fun u => ?_ : Curve.ofFun (F x) = Curve.ofRaw (R x))
  show (dite _ _ _ : RawCurve) u = _
  rw [dite_eq_left hx]; rfl

/-! ### The part in terms of the paths of the stages -/

namespace Cod

/-- The paths of the stages. -/
abbrev Pth := ℕ → C(ℝ, ℂ)

variable (U C : Window)

/-- The end of a stage. -/
def tm (n : ℕ) (w : Pth) : ℝ := sInf {s | w n s ∈ (points (exhauster U n))ᶜ}

/-- The live times in a set. -/
def live (O : Set ℂ) (w : Pth) : Set ℝ := ⋃ n, {t | t ≤ tm U n w ∧ t ∈ {t | w n t ∈ O}}

/-- The ray leaves the face. -/
def lvs (w : Pth) : Prop := (live U (points C) w).Nonempty ∧ BddAbove (live U (points C) w) ∧ ∃ n, sSup (live U (points C) w) ≤ tm U n w

/-- The times of the parts. -/
def upt (i : ℕ) (w : Pth) : ℝ := if lvs U C w then sSup (live U (points C) w) else
  if BddBelow (live U (points C) w) then
    sInf {t | sInf (live U (points C) w) ≤ t ∧ t ∈ live U (points (exhauster U i))ᶜ w} else tm U i w

/-- The stage of a time. -/
def stg (v : ℝ) (w : Pth) : ℕ := sInf {n | v ≤ tm U n w}

/-- The function of a part. -/
def cut (i : ℕ) (w : Pth) (u : ℝ) : Sph := let v := upt U C i w
  if BddBelow (live U (points C) w) then pt (w (stg U v w) (min v (sInf (live U (points C) w) + (v - sInf (live U (points C) w)) * u)))
  else if u ≤ 0 then pt 0 else pt (w (stg U v w) (min v (v + Real.log u)))

variable {U C}

theorem measurable_tm (n : ℕ) : Measurable (tm U n) :=
  (hm_closed (X := Pth) (exhauster U n).isOpen.isClosed_compl (measurable_pi_apply n)).inf

theorem hm_live_open {O : Set ℂ} (hO : IsOpen O) : HM (live U O) := HM.iUnion fun n => (hm_open hO (measurable_pi_apply n)).upto (measurable_tm n)

theorem hm_live_closed {O : Set ℂ} (hO : IsClosed O) : HM (live U O) := HM.iUnion fun n => (hm_closed hO (measurable_pi_apply n)).upto (measurable_tm n)

theorem measurable_lvs : MeasurableSet {w | lvs U C w} := by
  have h := hm_live_open (U := U) C.isOpen
  refine h.nonempty.inter (h.bddAbove.inter ?_)
  have : {w | ∃ n, sSup (live U (points C) w) ≤ tm U n w} = ⋃ n, {w | sSup (live U (points C) w) ≤ tm U n w} := by ext w; simp
  show MeasurableSet {w | ∃ n, sSup (live U (points C) w) ≤ tm U n w}
  rw [this]
  exact MeasurableSet.iUnion fun n => measurableSet_le h.sup (measurable_tm n)

theorem measurable_upt (i : ℕ) : Measurable (upt U C i) := by
  have h := hm_live_open (U := U) C.isOpen
  exact Measurable.ite measurable_lvs h.sup (Measurable.ite h.bddBelow
    ((hm_live_closed (exhauster U i).isOpen.isClosed_compl).from' h.inf).inf (measurable_tm i))

theorem measurable_stg {v : Pth → ℝ} (hv : Measurable v) : Measurable fun w => stg U (v w) w := by
  have h : ∀ w : Pth, ∃ n, v w ≤ tm U n w ∨ ¬ ∃ m, v w ≤ tm U m w := fun w => by
    by_cases h : ∃ m, v w ≤ tm U m w
    · exact h.imp fun n hn => Or.inl hn
    · exact ⟨0, Or.inr h⟩
  have e : (fun w => stg U (v w) w) = fun w => Nat.find (h w) := by
    funext w
    by_cases h' : ∃ m, v w ≤ tm U m w
    · have h1 : stg U (v w) w = Nat.find h' := Nat.sInf_def h'
      rw [h1]
      exact Nat.find_congr' fun {n} => ⟨Or.inl, fun h => h.resolve_right (not_not.2 h')⟩
    · have h1 : {n | v w ≤ tm U n w} = ∅ := eq_empty_of_forall_notMem fun n hn => h' ⟨n, hn⟩
      show sInf {n | v w ≤ tm U n w} = _
      rw [h1, Nat.sInf_empty]
      exact ((Nat.find_eq_zero (h w)).2 (Or.inr h')).symm
  rw [e]
  refine measurable_find h fun n => ?_
  have h1 : ∀ m, MeasurableSet {w : Pth | v w ≤ tm U m w} := fun m => measurableSet_le hv (measurable_tm m)
  have h2 : MeasurableSet {w : Pth | ∃ m, v w ≤ tm U m w} := by
    have : {w : Pth | ∃ m, v w ≤ tm U m w} = ⋃ m, {w | v w ≤ tm U m w} := by ext w; simp
    rw [this]; exact MeasurableSet.iUnion h1
  exact (h1 n).union h2.compl

theorem measurable_val {k : Pth → ℕ} (hk : Measurable k) {r : Pth → ℝ} (hr : Measurable r) : Measurable fun w : Pth => pt (w (k w) (r w)) := by
  have h1 : Measurable fun z : Pth × ℕ => z.1 z.2 := measurable_from_prod_countable_left fun n => measurable_pi_apply n
  have h2 : Continuous fun z : C(ℝ, ℂ) × ℝ => z.1 z.2 := by fun_prop
  exact OnePoint.continuous_coe.measurable.comp (h2.measurable.comp ((h1.comp (measurable_id.prodMk hk)).prodMk hr))

theorem measurable_cut (i : ℕ) (u : ℝ) : Measurable fun w => cut U C i w u := by
  have h := hm_live_open (U := U) C.isOpen
  have hv := measurable_upt (U := U) (C := C) i
  refine Measurable.ite h.bddBelow (measurable_val (measurable_stg hv) (hv.min (h.inf.add ((hv.sub h.inf).mul_const u)))) ?_
  by_cases hu : u ≤ 0
  · simp only [ite_eq_left hu]; exact measurable_const
  · simp only [ite_eq_right hu]; exact measurable_val (measurable_stg hv) (hv.min (hv.add_const _))

/-! ### The part of a ray -/

/-- A set of times and its closure in the live times. -/
theorem sandwich {S T : Set ℝ} (h1 : S ⊆ T) (h2 : T ⊆ closure S) : (BddBelow T ↔ BddBelow S) ∧ (BddAbove T ↔ BddAbove S) ∧ sInf T = sInf S ∧ sSup T = sSup S := by
  have a1 : BddBelow T ↔ BddBelow S := ⟨fun h => h.mono h1, fun h => h.closure.mono h2⟩
  have a2 : BddAbove T ↔ BddAbove S := ⟨fun h => h.mono h1, fun h => h.closure.mono h2⟩
  refine ⟨a1, a2, ?_, ?_⟩
  · rcases S.eq_empty_or_nonempty with h0 | h0
    · have : T = ∅ := by rw [h0, closure_empty] at h2; exact subset_empty_iff.1 h2
      rw [h0, this]
    by_cases hb : BddBelow S
    · refine le_antisymm (csInf_le_csInf (a1.2 hb) h0 h1) (le_csInf (h0.mono h1) fun t ht => ?_)
      exact closure_minimal (fun s hs => csInf_le hb hs) isClosed_Ici (h2 ht)
    · rw [Real.sInf_of_not_bddBelow hb, Real.sInf_of_not_bddBelow (mt a1.1 hb)]
  · rcases S.eq_empty_or_nonempty with h0 | h0
    · have : T = ∅ := by rw [h0, closure_empty] at h2; exact subset_empty_iff.1 h2
      rw [h0, this]
    by_cases hb : BddAbove S
    · refine le_antisymm (csSup_le (h0.mono h1) fun t ht => ?_) (csSup_le_csSup (a2.2 hb) h0 h1)
      exact closure_minimal (fun s hs => le_csSup hb hs) isClosed_Iic (h2 ht)
    · rw [Real.sSup_of_not_bddAbove hb, Real.sSup_of_not_bddAbove (mt a2.1 hb)]

variable {q : Ray} {w : Pth} (h : Fine U q) (hw : ∀ n, (q n).η = w n)
include hw

theorem end_eq (n : ℕ) : Ray.endTime U q n = tm U n w := by
  show sInf {s | (q n).η s ∉ points (exhauster U n)} = _
  rw [hw]; rfl

theorem alive_iff {t : ℝ} : t ∈ Alive U q ↔ ∃ n, t ≤ tm U n w := by
  show (∃ n, t ≤ Ray.endTime U q n) ↔ _
  simp only [end_eq hw]

include h in
theorem live_eq (O : Set ℂ) : {t | t ∈ Alive U q ∧ posAt U q t ∈ O} = live U O w := by
  ext t
  simp only [live, mem_iUnion, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨n, hn⟩, h2⟩
    refine ⟨n, by rw [← end_eq hw]; exact hn, ?_⟩
    rwa [(h.walks.read hn).2, hw] at h2
  · rintro ⟨n, hn, h2⟩
    rw [← end_eq hw] at hn
    refine ⟨⟨n, hn⟩, ?_⟩
    rwa [(h.walks.read hn).2, hw]

include h in
theorem inFace_eq : Ray.inFace U q C = live U (points C) w := by
  rw [← live_eq h hw]
  ext t; exact mem_inFace

include h in
theorem facts : (BddBelow (Ray.visitTimes U q C) ↔ BddBelow (live U (points C) w)) ∧ sInf (Ray.visitTimes U q C) = sInf (live U (points C) w) ∧
    sSup (Ray.visitTimes U q C) = sSup (live U (points C) w) ∧ (Leaves U q C ↔ lvs U C w) := by
  have h0 : Ray.visitTimes U q C ⊆ closure (Ray.inFace U q C) := fun t ht => ht.1
  obtain ⟨h1, h2, h3, h4⟩ := sandwich inFace_visit h0
  rw [inFace_eq h hw] at h1 h2 h3 h4
  refine ⟨h1, h3, h4, ?_, ?_⟩
  · rintro ⟨t, ht, hb⟩
    have h5 : sSup (Ray.visitTimes U q C) = t := IsGreatest.csSup_eq ⟨ht, hb⟩
    refine ⟨?_, h2.1 ⟨t, hb⟩, ?_⟩
    · rw [← inFace_eq h hw]; exact closure_nonempty_iff.1 ⟨t, h0 ht⟩
    · rw [← h4, h5]; exact (alive_iff hw).1 ht.2
  · rintro ⟨a1, a2, a3⟩
    rw [← inFace_eq h hw] at a1 a2 a3
    refine ⟨sSup (Ray.inFace U q C), ⟨csSup_mem_closure a1 a2, (alive_iff hw).2 a3⟩, fun t ht => ?_⟩
    exact closure_minimal (fun s hs => le_csSup a2 hs) isClosed_Iic (h0 ht)

include h in
theorem upto_eq (i : ℕ) : upto U q C i = upt U C i w := by
  obtain ⟨h1, h2, h3, h4⟩ := facts (C := C) h hw
  unfold upto upt
  rw [h2, h3, end_eq hw]
  have e : {t | sInf (live U (points C) w) ≤ t ∧ Ray.live U q t ∧ Ray.atPoint U 0 q t ∉ points (exhauster U i)} =
      {t | sInf (live U (points C) w) ≤ t ∧ t ∈ live U (points (exhauster U i))ᶜ w} := by
    rw [← live_eq h hw (points (exhauster U i))ᶜ]
    ext t
    show _ ∧ _ ∧ _ ↔ _ ∧ t ∈ Alive U q ∧ posAt U q t ∈ (points (exhauster U i))ᶜ
    rw [N27_6Fin.atPoint_zero]; rfl
  rw [e]
  by_cases hl : lvs U C w
  · rw [ite_eq_left hl, ite_eq_left (h4.2 hl)]
  · rw [ite_eq_right hl, ite_eq_right (mt h4.1 hl)]
    by_cases hb : BddBelow (live U (points C) w)
    · rw [ite_eq_left hb, ite_eq_left (h1.2 hb)]
    · rw [ite_eq_right hb, ite_eq_right (mt h1.1 hb)]

omit hw in
theorem fun_cont {f : ℝ → ℂ} (hf : Continuous f) (h0 : Tendsto f atBot (𝓝 0)) (v : ℝ) :
    ContinuousOn (fun u : ℝ => if u ≤ 0 then pt 0 else pt (f (min v (v + Real.log u)))) (Icc 0 1) := by
  have h3 : Tendsto (fun u : ℝ => min v (v + Real.log u)) (𝓝[>] 0) atBot :=
    tendsto_atBot_mono (fun u => min_le_right _ _) (tendsto_atBot_add_const_left _ v Real.tendsto_log_nhdsGT_zero)
  have h4 : Tendsto (fun u : ℝ => pt (f (min v (v + Real.log u)))) (𝓝[>] 0) (𝓝 (pt 0)) := (OnePoint.continuous_coe.tendsto _).comp (h0.comp h3)
  intro u hu
  rcases hu.1.eq_or_lt with h5 | h5
  · subst h5
    have h2 : Tendsto (fun u : ℝ => if u ≤ 0 then pt 0 else pt (f (min v (v + Real.log u)))) (𝓝[≥] 0) (𝓝 (pt 0)) := by
      rw [← Ioi_insert, nhdsWithin_insert, tendsto_sup]
      refine ⟨?_, h4.congr' ?_⟩
      · rw [tendsto_pure_left]
        intro s hs
        rw [ite_eq_left le_rfl]; exact mem_of_mem_nhds hs
      · filter_upwards [self_mem_nhdsWithin] with u hu
        exact (ite_eq_right (not_le.2 hu)).symm
    show Tendsto _ _ (𝓝 (if (0 : ℝ) ≤ 0 then pt 0 else _))
    rw [ite_eq_left le_rfl]
    exact h2.mono_left (nhdsWithin_mono _ fun u hu => hu.1)
  · have h6 : ContinuousAt (fun u : ℝ => pt (f (min v (v + Real.log u)))) u :=
      OnePoint.continuous_coe.continuousAt.comp (hf.continuousAt.comp (continuousAt_const.min (continuousAt_const.add (Real.continuousAt_log h5.ne'))))
    refine (h6.congr ?_).continuousWithinAt
    filter_upwards [Ioi_mem_nhds h5] with y hy
    exact (ite_eq_right (not_le.2 hy)).symm

include h in
theorem cut_cont (i : ℕ) : ContinuousOn (cut U C i w) (Icc 0 1) := by
  by_cases hb : BddBelow (live U (points C) w)
  · have e : cut U C i w = fun u => pt (w (stg U (upt U C i w) w) (min (upt U C i w)
        (sInf (live U (points C) w) + (upt U C i w - sInf (live U (points C) w)) * u))) := funext fun u => ite_eq_left hb
    rw [e]
    exact (OnePoint.continuous_coe.comp ((w _).continuous.comp (by fun_prop))).continuousOn
  · have e : cut U C i w = fun u => if u ≤ 0 then pt 0 else pt (w (stg U (upt U C i w) w) (min (upt U C i w) (upt U C i w + Real.log u))) :=
      funext fun u => ite_eq_right hb
    rw [e]
    refine fun_cont (w _).continuous ?_ _
    rw [← hw]; exact (h.walks.geo _).1

include h in
/-- **The part of a ray, from the paths of the stages.** -/
theorem resp_eq : resp U q C = ⟨fun i => Curve.ofFun (cut U C i w), decide (lvs U C w)⟩ := by
  obtain ⟨h1, h2, h3, h4⟩ := facts (C := C) h hw
  unfold resp
  congr 1
  · funext i
    rw [upto_eq h hw]
    set v := upt U C i w
    have hη : ∀ s, (Ray.atClock U q v).η s = w (stg U v w) (min v s) := fun s => by
      show (q (sInf {n | v ≤ Ray.endTime U q n})).η (min v s) = _
      simp only [end_eq hw]
      rw [hw]; rfl
    by_cases hb : BddBelow (live U (points C) w)
    · have e : entry U q C = some (sInf (live U (points C) w)) := by unfold entry; rw [ite_eq_left (h1.2 hb), h2]
      rw [e]
      show (Ray.atClock U q v).portion (sInf (live U (points C) w)) v = _
      unfold PlaneRay.portion
      congr 1
      funext u
      rw [hη]
      exact (ite_eq_left hb).symm
    · have e : entry U q C = none := ite_eq_right (mt h1.1 hb)
      rw [e]
      show ((Ray.atClock (around U 0) q v).prefixTo v).map (translate 0) = _
      rw [map_zero, N25_6Fin.around_zero]
      unfold PlaneRay.prefixTo
      congr 1
      funext u
      rw [hη]
      exact (ite_eq_right hb).symm
  · exact decide_eq_decide.2 h4

end Cod

/-- **The part in a face is measurable**, and so is the event of a visit. -/
theorem aem_resp {U : Window} {μ : Measure X} {q : X → Ray} {w : X → ℕ → C(ℝ, ℂ)} (hw : AEMeasurable w μ)
    (h : ∀ᵐ x ∂μ, Fine U (q x) ∧ ∀ n, (q x n).η = w x n) (C : Window) :
    AEMeasurable (fun x => resp U (q x) C) μ ∧ NullMeasurableSet {x | Enters U (q x) C} μ := by
  have h' : ∀ᵐ x ∂μ, Fine U (q x) ∧ ∀ n, (q x n).η = hw.mk w x n := by
    filter_upwards [h, hw.ae_eq_mk] with x h1 h2; rw [← h2]; exact h1
  constructor
  · have h1 : AEMeasurable (fun x => ((fun i => Curve.ofFun (Cod.cut U C i (hw.mk w x)) : OpenPath), decide (Cod.lvs U C (hw.mk w x)))) μ := by
      refine AEMeasurable.prodMk (aemeasurable_pi_iff.2 fun i => aem_ofFun (fun u => (Cod.measurable_cut i u).comp hw.measurable_mk) ?_) ?_
      · exact h'.mono fun x hx => Cod.cut_cont hx.1 hx.2 i
      · refine (measurable_to_bool ?_).aemeasurable
        have : (fun x => decide (Cod.lvs U C (hw.mk w x))) ⁻¹' {true} = {x | Cod.lvs U C (hw.mk w x)} := by ext x; simp
        rw [this]; exact hw.measurable_mk Cod.measurable_lvs
    refine (respEquiv.symm.measurable.comp_aemeasurable h1).congr ?_
    exact h'.mono fun x hx => (Cod.resp_eq hx.1 hx.2).symm
  · refine ((hw.measurable_mk (Cod.hm_live_open (U := U) C.isOpen).nonempty).nullMeasurableSet).congr ?_
    refine h'.mono fun x hx => propext ?_
    show (Cod.live U (points C) (hw.mk w x)).Nonempty ↔ (Ray.inFace U (q x) C).Nonempty
    rw [Cod.inFace_eq hx.1 hx.2]

end IGBlueprint.Lib.N37_4Fin

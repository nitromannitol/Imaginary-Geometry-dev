import IGBlueprint.Lib.N27_1_StageRead
import IGBlueprint.Lib.N27_1_LabelRegular
import IGBlueprint.Lib.PlaneIndex

/-! Node 27.1, pieces 9.08 and 9.09. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1.Q025
open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 N25_6
open N22_1 N20_0

namespace StageRead

theorem shift_mem {a : PlaneRay} (h : a ∈ planeCont) (l : ℤ) : a.addIndex l ∈ planeCont :=
  ⟨⟨h.1.1.add continuous_const, h.1.2⟩, h.2⟩

namespace Good
variable {V : Window} {γ : Ray} (g : Good V γ) {n : ℕ} {l : ℤ} {y : PlaneRay} {t : ℝ}
include g

theorem seq_eq (hy : y = (γ n).addIndex l ∨ y = ((γ n).addIndex l).absolute t)
    (ht : t < Ray.endTime V γ n) (m : ℕ) :
    seq V n t y m = ((γ m).absolute t).addIndex l :=
  g.cut_eq hy ht m

/-- The index shift read from the first component. -/
theorem shift_eq (hy : y = (γ n).addIndex l ∨ y = ((γ n).addIndex l).absolute t)
    (ht : t < Ray.endTime V γ n) :
    shift V t (seq V n t y 0) =
      if V = ⊤ then (γ 0).index (min t (Ray.endTime V γ 0)) + l else 0 := by
  unfold shift
  by_cases hV : V = ⊤
  swap
  · rw [if_neg hV, if_neg hV]
  rw [if_pos hV, if_pos hV]
  have ha := g.seq_eq hy ht 0
  have hpc : planeContinuous (seq V n t y 0) = seq V n t y 0 :=
    planeContinuous_eq_of_mem (cont_seq V n t y 0)
  rw [hpc, ha]
  have htime : (if hit V 0 (((γ 0).absolute t).addIndex l) then
      min t ((((γ 0).absolute t).addIndex l).exitTime (exhauster V 0)) else t) =
      min t (Ray.endTime V γ 0) := by
    by_cases h0 : Ray.endTime V γ 0 ≤ t
    · have e : (γ 0).absolute t = γ 0 := by
        calc (γ 0).absolute t = ((γ 0).absolute (Ray.endTime V γ 0)).absolute t := by
              rw [g.frozen 0]
          _ = (γ 0).absolute (Ray.endTime V γ 0) := by
              rw [N22_1.absolute_absolute, min_eq_left h0]
          _ = γ 0 := g.frozen 0
      rw [e]
      have hh : hit V 0 ((γ 0).addIndex l) := g.out 0
      rw [if_pos hh]
      rfl
    · have h0' : t < Ray.endTime V γ 0 := not_le.1 h0
      have hh : ¬hit V 0 (((γ 0).absolute t).addIndex l) := by
        refine not_not_intro ?_
        exact g.inside 0 ((min_le_left _ _).trans_lt h0')
      rw [if_neg hh, min_eq_left h0'.le]
  rw [htime, N26_1.index_addIndex]
  congr 1
  have hU : ((γ 0).absolute t).U (min t (Ray.endTime V γ 0)) =
      (γ 0).U (min t (Ray.endTime V γ 0)) := by
    change (γ 0).U (min t (min t (Ray.endTime V γ 0))) = _
    rw [min_eq_right (min_le_left t _)]
  have h1 := N22_1.index_spec ((γ 0).absolute t) (min t (Ray.endTime V γ 0))
  have h2 := N22_1.index_spec (γ 0) (min t (Ray.endTime V γ 0))
  rw [hU, h2] at h1
  have hpi : fullTurn ≠ 0 := by unfold fullTurn; positivity
  exact_mod_cast (mul_right_cancel₀ hpi h1).symm

theorem read_eq (hl : V ≠ ⊤ → l = 0)
    (hy : y = (γ n).addIndex l ∨ y = ((γ n).addIndex l).absolute t)
    (ht : t < Ray.endTime V γ n) : read V n t y = Ray.history V γ t := by
  funext i
  unfold read
  rw [g.shift_eq hy ht, g.seq_eq hy ht i]
  unfold Ray.history
  by_cases hV : V = ⊤
  · simp only [if_pos hV]
    unfold liftRay PlaneRay.addIndex
    congr 1
    funext s
    push_cast
    ring
  · simp only [if_neg hV, hl hV]
    unfold liftRay PlaneRay.addIndex
    congr 1
    funext s
    push_cast
    ring

end Good
end StageRead

namespace Items
variable {Ω : Type} [MeasurableSpace Ω] {k : ℝ} {d : Exp Ω}

theorem stageStop (hd : d.valid k) {n : ℕ} {J : Measure (ExitPair (ctr d))}
    (hs : DominatesStage d k n J) :
    ∃ τ : PlaneRay → ℝ, exitStop (exhauster (ctr d) n) J τ ∧
      ∀ᵐ x ∂d.P, τ (d.γ x 0 n) = min (d.T x) (Ray.endTime (ctr d) (d.γ x 0) n) := by
  have hl := LabelRegular hd.1 0
  have hgood : ∀ᵐ x ∂d.P, StageRead.Good (ctr d) (d.γ x 0) := by
    filter_upwards [hl.1, hl.2.1] with x h1 h2
    exact ⟨hl.2.2, h2, h1⟩
  have hE : ∀ t : ℝ, ∃ E : Set Ray, MeasurableSet E ∧
      ∀ᵐ x ∂d.P, (d.T x ≤ t ↔ Ray.history (ctr d) (d.γ x 0) t ∈ E) := by
    intro t
    obtain ⟨B, ⟨E, hE, rfl⟩, h⟩ := hd.2.1.1.2 t
    exact ⟨E, hE, h⟩
  choose E hEm hE using hE
  set X : PlaneRay → ℝ := fun y => (planeContinuous y).exitTime (exhauster (ctr d) n) with hXdef
  have hXm : Measurable X := N22_1.measurable_exitTime_version (exhauster (ctr d) n)
  set τ : PlaneRay → ℝ := fun y => (⨅ q : ℚ,
    if StageRead.read (ctr d) n q y ∈ E q ∧ (q:ℝ) < X y then (((q:ℝ)):EReal)
    else ((X y : ℝ):EReal)).toReal with hτdef
  have hread : ∀ t : ℝ, Measurable fun y => StageRead.read (ctr d) n t y := fun t =>
    (StageRead.measurable_read (ctr d) n).comp (measurable_const.prodMk measurable_id)
  have hτ : Measurable τ := by
    refine measurable_ereal_toReal.comp (Measurable.iInf fun q => ?_)
    refine Measurable.ite (MeasurableSet.inter (hread q (hEm q))
      (measurableSet_lt measurable_const hXm)) measurable_const ?_
    exact measurable_coe_real_ereal.comp hXm
  have hmem : ∀ l : ℤ, ∀ᵐ x ∂d.P, (orbitStage d n l x) ∈ planeCont := by
    intro l
    filter_upwards [hgood] with x g
    exact StageRead.shift_mem (g.cont n).1 _
  have hX : ∀ l : ℤ, ∀ᵐ x ∂d.P,
      X (orbitStage d n l x) = Ray.endTime (ctr d) (d.γ x 0) n := by
    intro l
    filter_upwards [hmem l] with x h
    simp only [hXdef, planeContinuous_eq_of_mem h]
    rfl
  have hval : ∀ l : ℤ, ∀ᵐ x ∂d.P,
      τ (orbitStage d n l x) = min (d.T x) (Ray.endTime (ctr d) (d.γ x 0) n) := by
    intro l
    filter_upwards [hgood, hX l, ae_all_iff.2 (fun q : ℚ => hE (q:ℝ))] with x g hXx hq
    have hl0 : ctr d ≠ ⊤ → (if ctr d = ⊤ then l else 0) = 0 := fun h => if_neg h
    have hterm : ∀ q : ℚ, (StageRead.read (ctr d) n q (orbitStage d n l x) ∈ E q ∧
          (q:ℝ) < Ray.endTime (ctr d) (d.γ x 0) n) ↔
        (d.T x ≤ q ∧ (q:ℝ) < Ray.endTime (ctr d) (d.γ x 0) n) := by
      intro q
      refine and_congr_left fun h => ?_
      unfold orbitStage
      rw [g.read_eq hl0 (Or.inl rfl) h]
      exact (hq q).symm
    have hinf : (⨅ q : ℚ, if StageRead.read (ctr d) n q (orbitStage d n l x) ∈ E q ∧
          (q:ℝ) < X (orbitStage d n l x) then (((q:ℝ)):EReal)
          else ((X (orbitStage d n l x) : ℝ):EReal)) =
        ((min (d.T x) (Ray.endTime (ctr d) (d.γ x 0) n) : ℝ) : EReal) := by
      rw [hXx, iInf_congr fun q => if_congr (hterm q) rfl rfl]
      refine le_antisymm ?_ (le_iInf fun q => ?_)
      · refine le_of_forall_gt_imp_ge_of_dense fun b hb => ?_
        obtain ⟨q, hq1, hq2⟩ := EReal.lt_iff_exists_rat_btwn.1 hb
        refine (iInf_le _ q).trans ?_
        by_cases h : (q:ℝ) < Ray.endTime (ctr d) (d.γ x 0) n
        · have hT : d.T x ≤ q := by
            rcases min_lt_iff.1 (EReal.coe_lt_coe_iff.1 hq1) with h' | h'
            · exact h'.le
            · exact absurd h (not_lt.2 h'.le)
          rw [if_pos ⟨hT, h⟩]
          exact hq2.le
        · rw [if_neg (fun c => h c.2)]
          exact (EReal.coe_le_coe_iff.2 (not_lt.1 h)).trans hq2.le
      · split_ifs with h
        · exact EReal.coe_le_coe_iff.2 ((min_le_left _ _).trans h.1)
        · exact EReal.coe_le_coe_iff.2 (min_le_right _ _)
    simp only [hτdef]
    rw [hinf, EReal.toReal_coe]
  have horb : ∀ l : ℤ, AEMeasurable (orbitStage d n l) d.P := by
    intro l
    have h0 : AEMeasurable (fun x => d.γ x 0) d.P := (hd.1.2.2.2.2.1 0).2.1
    exact (PlaneTurn.measurable_planeRay_addIndex _).comp_aemeasurable
      ((measurable_pi_apply n).comp_aemeasurable h0)
  have htrans : ∀ p : PlaneRay → Prop, MeasurableSet {y | p y} →
      (∀ l : ℤ, ∀ᵐ x ∂d.P, p (orbitStage d n l x)) → ∀ᵐ y ∂(J.map Prod.fst), p y := by
    intro p hp h
    refine hs.2.ae_le ?_
    exact Measure.ae_sum_iff.2 fun l => (ae_map_iff (horb l) hp).2 (h l)
  refine ⟨τ, ⟨⟨hτ.aemeasurable, fun t => ?_⟩, ?_⟩, ?_⟩
  · set D : Set PlaneRay := {y | (planeContinuous y).η t ∉ points (exhauster (ctr d) n) ∨
      StageRead.read (ctr d) n t y ∈ E t} with hD
    have hDm : MeasurableSet D := by
      have h := (measurable_planeEval measurable_planeContinuous planeContinuous_cont
        (measurable_const (a := t))).2.2
      exact (h (exhauster (ctr d) n).isOpen.measurableSet).compl.union (hread t (hEm t))
    refine ⟨(fun y : PlaneRay => y.absolute t) ⁻¹' D, ⟨D, hDm, rfl⟩, ?_⟩
    have habs : Measurable fun y => (planeContinuous y).absolute t :=
      N22_1.measurable_absolute_cont (R := planeContinuous) measurable_planeContinuous
        planeContinuous_cont measurable_const
    have hmain : ∀ᵐ y ∂(J.map Prod.fst),
        y ∈ planeCont → (τ y ≤ t ↔ (planeContinuous y).absolute t ∈ D) := by
      refine htrans _ ?_ fun l => ?_
      · exact MeasurableSet.imp measurableSet_planeCont
          (MeasurableSet.iff (measurableSet_le hτ measurable_const) (habs hDm))
      filter_upwards [hgood, hmem l, hval l, hE t] with x g hm hv hT _
      rw [hv, planeContinuous_eq_of_mem hm]
      have hm' : (orbitStage d n l x).absolute t ∈ planeCont := absolute_mem_planeCont hm _
      have hη : (planeContinuous ((orbitStage d n l x).absolute t)).η t =
          (d.γ x 0 n).η t := by
        rw [planeContinuous_eq_of_mem hm']
        change (d.γ x 0 n).η (min t t) = _
        rw [min_self]
      simp only [hD, mem_setOf_eq, hη, g.final_iff n t]
      by_cases h : Ray.endTime (ctr d) (d.γ x 0) n ≤ t
      · exact ⟨fun _ => Or.inl h, fun _ => (min_le_right _ _).trans h⟩
      · have h' := not_le.1 h
        have hl0 : ctr d ≠ ⊤ → (if ctr d = ⊤ then l else 0) = 0 := fun h => if_neg h
        have hr : StageRead.read (ctr d) n t ((orbitStage d n l x).absolute t) =
            Ray.history (ctr d) (d.γ x 0) t := g.read_eq hl0 (Or.inr rfl) h'
        rw [hr, ← hT, min_le_iff]
        simp only [h, or_false, false_or]
    have hpc : ∀ᵐ y ∂(J.map Prod.fst), y ∈ planeCont :=
      htrans _ measurableSet_planeCont hmem
    filter_upwards [hmain, hpc] with y h1 h2
    have h3 := h1 h2
    rw [planeContinuous_eq_of_mem h2] at h3
    exact h3
  · have hmain : ∀ᵐ y ∂(J.map Prod.fst), τ y ≤ X y := by
      refine htrans _ (measurableSet_le hτ hXm) fun l => ?_
      filter_upwards [hval l, hX l] with x h1 h2
      rw [h1, h2]
      exact min_le_right _ _
    have hpc : ∀ᵐ y ∂(J.map Prod.fst), y ∈ planeCont :=
      htrans _ measurableSet_planeCont hmem
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable (hmain.and hpc)] with a h
    have h1 := h.1
    simp only [hXdef, planeContinuous_eq_of_mem h.2] at h1
    exact h1
  · filter_upwards [hval 0] with x h
    have e : orbitStage d n 0 x = d.γ x 0 n := by
      unfold orbitStage
      rw [ite_self, planeRay_addIndex_zero]
    rwa [e] at h

theorem stageCode (hd : d.valid k) (n : ℕ) :
    ∃ (A : Set Rc) (Y : Rc → ℝ × PlaneRay) (B : ℝ × PlaneRay → Rc),
      MeasurableSet A ∧ Measurable Y ∧ Measurable B ∧
      ∀ᵐ x ∂d.P, (d.rc x ∈ A ↔ strictAt d n x) ∧
        (d.rc x ∈ A → Y (d.rc x) = restored n (d.rc x) ∧
          B (Y (d.rc x)) = d.rc x) := by
  have hl := LabelRegular hd.1 0
  have hgood : ∀ᵐ x ∂d.P, StageRead.Good (ctr d) (d.γ x 0) := by
    filter_upwards [hl.1, hl.2.1] with x h1 h2
    exact ⟨hl.2.2, h2, h1⟩
  obtain ⟨f, hf, hfa⟩ := hd.2.2.2
  have hcomp : Measurable fun r : Rc => planeContinuous (r.1.2 n) :=
    measurable_planeContinuous.comp
      ((measurable_pi_apply n).comp (measurable_snd.comp measurable_fst))
  set A : Set Rc :=
    {r | (planeContinuous (r.1.2 n)).η r.1.1 ∈ points (exhauster (ctr d) n)} with hA
  set Y : Rc → ℝ × PlaneRay :=
    fun r => (r.1.1, liftRay (planeContinuous (r.1.2 n)) r.2.1) with hY
  set B : ℝ × PlaneRay → Rc := fun q =>
    ((q.1, StageRead.read (ctr d) n q.1 q.2),
      StageRead.shift (ctr d) q.1 (StageRead.seq (ctr d) n q.1 q.2 0),
      f (q.1, StageRead.read (ctr d) n q.1 q.2)) with hB
  have hAm : MeasurableSet A := by
    have h := (measurable_planeEval hcomp (fun r => planeContinuous_cont _)
      (measurable_fst.comp measurable_fst)).2.2
    exact h (exhauster (ctr d) n).isOpen.measurableSet
  have hYm : Measurable Y :=
    (measurable_fst.comp measurable_fst).prodMk
      (N22_1.measurable_liftRay hcomp (fun r => planeContinuous_cont _)
        (measurable_fst.comp measurable_snd))
  have hBm : Measurable B := by
    have hr := StageRead.measurable_read (ctr d) n
    have h1 : Measurable fun q : ℝ × PlaneRay => (q.1, StageRead.read (ctr d) n q.1 q.2) :=
      measurable_fst.prodMk hr
    exact h1.prodMk (((StageRead.measurable_shift (ctr d)).comp
      (measurable_fst.prodMk (StageRead.measurable_seq (ctr d) n 0))).prodMk (hf.comp h1))
  refine ⟨A, Y, B, hAm, hYm, hBm, ?_⟩
  filter_upwards [hgood, hfa] with x g hfx
  set j : ℤ := if ctr d = ⊤ then
    (d.γ x 0 0).index (min (d.T x) (Ray.endTime (ctr d) (d.γ x 0) 0)) else 0 with hj
  have hrc : d.rc x =
      ((d.T x, Ray.history (ctr d) (d.γ x 0) (d.T x)), j, d.s x, d.i x) := rfl
  have hn : Ray.history (ctr d) (d.γ x 0) (d.T x) n =
      ((d.γ x 0 n).absolute (d.T x)).addIndex (-j) := rfl
  have hmem : Ray.history (ctr d) (d.γ x 0) (d.T x) n ∈ planeCont := by
    rw [hn]
    exact StageRead.shift_mem (absolute_mem_planeCont (g.cont n).1 _) _
  have hpc := planeContinuous_eq_of_mem hmem
  have hiff : d.rc x ∈ A ↔ strictAt d n x := by
    have hη : (planeContinuous (Ray.history (ctr d) (d.γ x 0) (d.T x) n)).η (d.T x) =
        (d.γ x 0 n).η (d.T x) := by
      rw [hpc, hn]
      change (d.γ x 0 n).η (min (d.T x) (d.T x)) = _
      rw [min_self]
    rw [hrc]
    simp only [hA, mem_setOf_eq, hη]
    unfold strictAt
    rw [← not_le, ← g.final_iff n (d.T x), not_not]
  refine ⟨hiff, fun h => ?_⟩
  have ht : d.T x < Ray.endTime (ctr d) (d.γ x 0) n := hiff.1 h
  have hYx : Y (d.rc x) = restored n (d.rc x) := by
    rw [hrc]
    simp only [hY, hpc]
    rfl
  refine ⟨hYx, ?_⟩
  have hres : restored n (d.rc x) = (d.T x, (d.γ x 0 n).absolute (d.T x)) := by
    rw [hrc]
    unfold restored
    simp only [hn]
    congr 1
    rw [PlaneTurn.addIndex_addIndex, neg_add_cancel, planeRay_addIndex_zero]
  rw [hYx, hres]
  have hy : (d.γ x 0 n).absolute (d.T x) = (d.γ x 0 n).addIndex 0 ∨
      (d.γ x 0 n).absolute (d.T x) = ((d.γ x 0 n).addIndex 0).absolute (d.T x) :=
    Or.inr (by rw [planeRay_addIndex_zero])
  have hr := g.read_eq (fun _ => rfl) hy ht
  have hsh : StageRead.shift (ctr d) (d.T x) (StageRead.seq (ctr d) n (d.T x)
      ((d.γ x 0 n).absolute (d.T x)) 0) = j := by
    rw [g.shift_eq hy ht, hj]
    simp only [add_zero]
  have hfx' : f (d.T x, Ray.history (ctr d) (d.γ x 0) (d.T x)) = (d.s x, d.i x) := hfx
  rw [hrc]
  simp only [hB, hr, hsh, hfx']

end Items
end IGBlueprint.Lib.N27_1.Q025

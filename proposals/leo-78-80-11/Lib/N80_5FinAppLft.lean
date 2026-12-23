import IGBlueprint.Lib.N80_5FinLvl
import IGBlueprint.Lib.N22_1LiftGeometry
import IGBlueprint.Lib.N22_1ExitRecordStop
import IGBlueprint.Lib.N22_1FinCore

/-! # Node 80.5: `LevelApproach` reads the free lift of the ray

No hypothesis of `UnderExit` fixes the lift of the angle `U` of the ray `a`: all of them are kept when
`U` is turned by any measurable integer function of the history. Since `stopRead` contains the lift,
`LevelApproach` then says that every measurable integer function of the history is known from the level
cut on the event of that level (`levelApproach_reads`). -/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N80_5FinApp

open IGBlueprint IGBlueprint.Root80_5
open IGBlueprint.Lib.N20_0 (planeCont planeContinuous measurable_planeContinuous planeContinuous_cont
  measurable_planeEval)
open IGBlueprint.Lib.N22_1 (liftRay liftRay_canonical measurable_liftRay)

/-- What `UnderExit` asks of the ray at one history, except measurability. -/
def RayAt (V : Window) (t0 : ℝ) (g a : PlaneRay) : Prop :=
  a.stoppedAt V ∧ a.canonicalTo (a.exitTime V) ∧ (∀ s ≤ a.exitTime V, a.η s = g.η s) ∧
    ∃ s ≤ t0, g.η s ∉ points V

theorem rayAt_lift {V : Window} {t0 : ℝ} {g a : PlaneRay} (h : RayAt V t0 g a) (i : ℤ) :
    RayAt V t0 g (liftRay a i) := by
  refine ⟨⟨h.1.1, h.1.2.1, ?_⟩, liftRay_canonical h.2.1 i, h.2.2.1, h.2.2.2⟩
  show liftRay (a.exitRay V) i = liftRay a i
  rw [h.1.2.2]

theorem rayAt_cont (p : Seed) {V : Window} {t0 : ℝ} {g a : PlaneRay} (h : RayAt V t0 g a) :
    a ∈ planeCont := by
  have h1 : N22_1Fin.Adm p V a := ⟨h.1, ⟨h.2.1.1, h.2.1.2.1⟩, fun _ => h.2.1.2⟩
  exact ⟨⟨h1.good.1, h1.good.2.1⟩, h1.good.2.2⟩

/-- The number of whole turns of the lift at the exit. -/
def turns (V : Window) (a : PlaneRay) : ℤ := ⌊a.U (a.exitTime V) / fullTurn⌋

/-- The ray whose lift at the exit has exactly `n` whole turns. -/
def relift (V : Window) (a : PlaneRay) (n : ℤ) : PlaneRay := liftRay a (n - turns V a)

theorem turns_relift (V : Window) (a : PlaneRay) (n : ℤ) : turns V (relift V a n) = n := by
  have hf : (0 : ℝ) < fullTurn := by unfold fullTurn; positivity
  show ⌊(a.U (a.exitTime V) + ((n - turns V a : ℤ) : ℝ) * fullTurn) / fullTurn⌋ = n
  rw [add_div, mul_div_assoc, div_self hf.ne', mul_one, Int.floor_add_intCast]
  show turns V a + (n - turns V a) = n
  ring

theorem aemeasurable_relift {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {a : Ω → PlaneRay}
    (ha : AEMeasurable a P) (V : Window) (hc : ∀ᵐ x ∂P, a x ∈ planeCont) {n : Ω → ℤ}
    (hn : Measurable n) : AEMeasurable (fun x => relift V (a x) (n x)) P := by
  set b : Ω → PlaneRay := fun x => planeContinuous (ha.mk a x) with hb
  have hbm : Measurable b := measurable_planeContinuous.comp ha.measurable_mk
  have hbc : ∀ x, b x ∈ planeCont := fun x => planeContinuous_cont _
  have hT : Measurable fun x => (b x).exitTime V :=
    (N22_1.measurable_exitTime_version V).comp ha.measurable_mk
  have hU := (measurable_planeEval hbm hbc hT).1
  have ht : Measurable fun x => turns V (b x) := (hU.div_const _).floor
  refine ⟨fun x => liftRay (b x) (n x - turns V (b x)),
    measurable_liftRay hbm hbc (hn.sub ht), ?_⟩
  filter_upwards [ha.ae_eq_mk, hc] with x h1 h2
  have : b x = a x := by
    show planeContinuous (ha.mk a x) = a x
    rw [← h1]; exact if_pos h2
  rw [this]; rfl

/-- The event that the lift at the end has `j` whole turns. -/
def turnsAre (j : ℤ) : Set PlaneRay := {e | ∀ᶠ N : ℕ in atTop, ⌊e.U N / fullTurn⌋ = j}

theorem measurableSet_turnsAre (j : ℤ) : MeasurableSet (turnsAre j) := by
  have h : ∀ N : ℕ, MeasurableSet {e : PlaneRay | ⌊e.U N / fullTurn⌋ = j} := fun N =>
    (((measurable_pi_apply (N : ℝ)).comp N20_0.measurable_planeU).div_const fullTurn).floor
      (measurableSet_singleton j)
  have e : turnsAre j = ⋃ m : ℕ, ⋂ N : ℕ, ⋂ _ : m ≤ N, {e : PlaneRay | ⌊e.U N / fullTurn⌋ = j} := by
    ext x; simp [turnsAre, eventually_atTop]
  rw [e]
  exact .iUnion fun m => .iInter fun N => .iInter fun _ => h N

theorem mem_turnsAre {V : Window} {a : PlaneRay} (_h : a.stoppedAt V) (j : ℤ) :
    a.absolute (a.exitTime V) ∈ turnsAre j ↔ turns V a = j := by
  have h1 : ∀ᶠ N : ℕ in atTop, (a.absolute (a.exitTime V)).U N = a.U (a.exitTime V) := by
    filter_upwards [eventually_ge_atTop ⌈a.exitTime V⌉₊] with N hN
    show a.U (min _ _) = _
    rw [min_eq_left ((Nat.le_ceil _).trans (by exact_mod_cast hN))]
  constructor
  · intro h2
    obtain ⟨N, h3, h4⟩ := (h1.and h2).exists
    rw [← h4, h3]; rfl
  · intro h2
    filter_upwards [h1] with N hN
    rw [hN]; exact h2

/-- The exit time is a stop of the law of a random stopped ray. -/
theorem exitStop_exit {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {U V : Window} {b : Ω → PlaneRay}
    {H : Ω → Fld U} (hb : AEMeasurable b P) (hH : AEMeasurable H P)
    (hc : ∀ᵐ x ∂P, b x ∈ planeCont) (hs : ∀ᵐ x ∂P, (b x).stoppedAt V) :
    exitStop V (P.map fun x => (b x, H x)) (fun e => e.exitTime V) := by
  have hpair : AEMeasurable (fun x => (b x, H x)) P := hb.prodMk hH
  have hfst : (P.map (fun x => (b x, H x))).map Prod.fst = P.map b := by
    rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hpair]; rfl
  refine ⟨?_, ae_of_all _ fun _ => le_rfl⟩
  rw [hfst]
  have hc' : ∀ᵐ e ∂P.map b, e ∈ planeCont := (ae_map_iff hb N20_0.measurableSet_planeCont).2 hc
  refine ⟨N22_1.aemeasurable_exitTime measurable_id hc' V, fun t => ?_⟩
  refine ⟨(fun e : PlaneRay => e.absolute t) ⁻¹' N22_1.hitPast V,
    MeasurableSpace.measurableSet_comap.2 ⟨_, N22_1.measurableSet_hitPast V, rfl⟩, ?_⟩
  have h1 : MeasurableSet {e : PlaneRay | (planeContinuous e).exitTime V ≤ t} :=
    N22_1.measurable_exitTime_version V measurableSet_Iic
  have h2 : MeasurableSet {e : PlaneRay | (planeContinuous e).absolute t ∈ N22_1.hitPast V} :=
    N22_1.measurable_absolute_cont measurable_planeContinuous planeContinuous_cont
      measurable_const (N22_1.measurableSet_hitPast V)
  have h3 : MeasurableSet {e : PlaneRay | (planeContinuous e).exitTime V ≤ t ↔
      (planeContinuous e).absolute t ∈ N22_1.hitPast V} := by
    have e1 : {e : PlaneRay | (planeContinuous e).exitTime V ≤ t ↔
        (planeContinuous e).absolute t ∈ N22_1.hitPast V} =
        ({e | (planeContinuous e).exitTime V ≤ t} ∩
          {e | (planeContinuous e).absolute t ∈ N22_1.hitPast V}) ∪
        ({e | (planeContinuous e).exitTime V ≤ t}ᶜ ∩
          {e | (planeContinuous e).absolute t ∈ N22_1.hitPast V}ᶜ) := by
      ext e
      simp only [mem_setOf_eq, mem_union, mem_inter_iff, mem_compl_iff]
      tauto
    rw [e1]; exact (h1.inter h2).union (h1.compl.inter h2.compl)
  have h4 : ∀ᵐ e ∂P.map b, (planeContinuous e).exitTime V ≤ t ↔
      (planeContinuous e).absolute t ∈ N22_1.hitPast V := by
    refine (ae_map_iff hb h3).2 ?_
    filter_upwards [hc, hs] with x h5 h6
    rw [show planeContinuous (b x) = b x from if_pos h5]
    exact (N22_1.hitPast_absolute_iff h5 h6.1 h6.2.1).symm
  filter_upwards [hc', h4] with e h5 h6
  rwa [show planeContinuous e = e from if_pos h5] at h6

/-- The number of turns is read at the exit. -/
theorem turns_read {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {U V : Window} {b : Ω → PlaneRay}
    {H : Ω → Fld U} (hb : AEMeasurable b P) (hH : AEMeasurable H P)
    (hc : ∀ᵐ x ∂P, b x ∈ planeCont) (hs : ∀ᵐ x ∂P, (b x).stoppedAt V) (j : ℤ) :
    MeasurableSet[readSigma (P.map fun x => (b x, H x)) (stopRead (fun e => e.exitTime V))]
      {y : ExitPair U | y.1 ∈ turnsAre j} := by
  have hpair : AEMeasurable (fun x => (b x, H x)) P := hb.prodMk hH
  have hm : MeasurableSet {y : ExitPair U | y.1 ∈ turnsAre j} :=
    measurable_fst (measurableSet_turnsAre j)
  refine MeasurableSpace.measurableSet_generateFrom ⟨hm, ?_⟩
  refine ⟨stopRead (fun e => e.exitTime V) ⁻¹' {z | z.2 ∈ turnsAre j},
    MeasurableSpace.measurableSet_comap.2 ⟨_, measurable_snd (measurableSet_turnsAre j), rfl⟩, ?_⟩
  have h2 : MeasurableSet {e : PlaneRay |
      (planeContinuous e).absolute ((planeContinuous e).exitTime V) ∈ turnsAre j} :=
    N22_1.measurable_absolute_cont measurable_planeContinuous planeContinuous_cont
      (N22_1.measurable_exitTime_version V) (measurableSet_turnsAre j)
  have h1 := measurableSet_turnsAre j
  have h3 : MeasurableSet {e : PlaneRay | e ∈ planeCont ∧ (e ∈ turnsAre j ↔
      (planeContinuous e).absolute ((planeContinuous e).exitTime V) ∈ turnsAre j)} := by
    have e1 : {e : PlaneRay | e ∈ planeCont ∧ (e ∈ turnsAre j ↔
        (planeContinuous e).absolute ((planeContinuous e).exitTime V) ∈ turnsAre j)} =
        planeCont ∩ ((turnsAre j ∩ {e | (planeContinuous e).absolute ((planeContinuous e).exitTime V) ∈
          turnsAre j}) ∪ ((turnsAre j)ᶜ ∩ {e | (planeContinuous e).absolute
            ((planeContinuous e).exitTime V) ∈ turnsAre j}ᶜ)) := by
      ext e
      simp only [mem_setOf_eq, mem_union, mem_inter_iff, mem_compl_iff]
      tauto
    rw [e1]
    exact N20_0.measurableSet_planeCont.inter ((h1.inter h2).union (h1.compl.inter h2.compl))
  have h4 : ∀ᵐ y ∂P.map (fun x => (b x, H x)), y.1 ∈ planeCont ∧ (y.1 ∈ turnsAre j ↔
      (planeContinuous y.1).absolute ((planeContinuous y.1).exitTime V) ∈ turnsAre j) := by
    refine (ae_map_iff hpair (measurable_fst h3)).2 ?_
    filter_upwards [hc, hs] with x h5 h6
    refine ⟨h5, ?_⟩
    show b x ∈ turnsAre j ↔ (planeContinuous (b x)).absolute _ ∈ turnsAre j
    rw [show planeContinuous (b x) = b x from if_pos h5,
      show (b x).absolute ((b x).exitTime V) = b x from h6.2.2]
  filter_upwards [h4] with y h5
  have h6 := h5.2
  rw [show planeContinuous y.1 = y.1 from if_pos h5.1] at h6
  exact h6

/-- **What `LevelApproach` says.** Every measurable integer function `n` of the whole history (hence
also of the field off the cut) is known from the level cut on the event of its level, for levels which approach the exit time of the ray. -/
theorem levelApproach_reads (p : PairParameters)
    (T : (M : OuterObservation) → (ℕ → ℝ) → Measure (markedHistory M) → Prop)
    (hA : LevelApproach p T) :
    UnderExit p T fun M s P _ a _ _ _ =>
      ∃ V : Window, exitWindow V (win (pt ⁻¹' M.region)) ∧ (∀ᵐ x ∂P, (a x).stoppedAt V) ∧
      ∀ K : LevelIndex s → markedHistory M → AnnularCut, (∀ i, IsLevelCut p s P i (K i)) →
      ∀ n : markedHistory M → ℤ, Measurable n →
        ∃ idx : ℕ → markedHistory M → LevelIndex s, (∀ k i j,
          Known P (MeasurableSpace.comap (K i) inferInstance) {x | n x = j ∧ idx k x = i}) ∧
          ∀ᵐ x ∂P, (∀ k, (a x).exitTime V ≤ (K (idx k x) x).time) ∧
            Tendsto (fun k => (K (idx k x) x).time) atTop (𝓝 ((a x).exitTime V)) := by
  intro M hMg hMm s μ hsel R hR ζ hζ L hL hRL hfib hT
  filter_upwards [hA M hMg hMm s μ hsel R hR ζ hζ L hL hRL hfib hT] with c hc
  intro hdisk V a hV ha hax m H hmd hH hgff hres τ hτ
  refine ⟨V, hV, hax.mono fun x h => h.1, fun K hK n hn => ?_⟩
  have hax' : ∀ᵐ x ∂L c, RayAt V (x.1 0).time ((x.1 0).geometricRay) (a x) := hax
  set b : markedHistory M → PlaneRay := fun x => relift V (a x) (n x) with hb
  have hbm : AEMeasurable b (L c) :=
    aemeasurable_relift ha V (hax'.mono fun x h => rayAt_cont (p.seed c) h) hn
  have hbx : ∀ᵐ x ∂L c, RayAt V (x.1 0).time ((x.1 0).geometricRay) (b x) :=
    hax'.mono fun x h => rayAt_lift h _
  have hbc : ∀ᵐ x ∂L c, b x ∈ planeCont := hbx.mono fun x h => rayAt_cont (p.seed c) h
  have hbs : ∀ᵐ x ∂L c, (b x).stoppedAt V := hbx.mono fun x h => h.1
  obtain ⟨idx, h1, h0⟩ := hc hdisk V b hV hbm hbx m H hmd hH hgff hres _
    (exitStop_exit hbm hH.aemeasurable hbc hbs) K hK
  refine ⟨idx, fun k i j => ?_, h0.mono fun x h => ⟨h.2.1, h.2.2⟩⟩
  obtain ⟨B, hB, h2⟩ := h1 k i _ (turns_read hbm hH.aemeasurable hbc hbs j)
  refine ⟨B, hB, ?_⟩
  filter_upwards [h2, hbs] with x h3 h4
  rw [← h3]
  have h5 : b x ∈ turnsAre j ↔ n x = j := by
    have h6 := mem_turnsAre h4 j
    rw [show (b x).absolute ((b x).exitTime V) = b x from h4.2.2] at h6
    rw [h6, show turns V (b x) = n x from turns_relift V (a x) (n x)]
  show (n x = j ∧ idx k x = i) ↔ (b x ∈ turnsAre j ∧ idx k x = i)
  rw [h5]

end IGBlueprint.Lib.N80_5FinApp

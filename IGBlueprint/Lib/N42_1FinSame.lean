import IGBlueprint.Lib.N42_1FinSkel

/-!
# Node 42.1: the step of the state without its field

`same_step`: along a good strand, the walk steps to the state `skStep k u S r` with the field
transported by its chart.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N42_1Fin

open IGBlueprint IGBlueprint.Lib.N7_3Fin

variable {k : ℝ} {b : Steps} {u : BoundaryPlan} {S : Skel} {c c' : Outward} {i : BoundaryTurn} {h : HField}

theorem Conf.congr {f g : ℂ → ℂ} (hf : Conf f) (h : EqOn g f IGBlueprint.H) : Conf g :=
  ⟨hf.hol.congr h, hf.inj.congr h.symm, hf.maps.congr h.symm⟩

/-- The active field in the chart of the state. -/
theorem fld_flow {q : Curve} (hgeo : Geo S.f q) (hhol : Hol S.f) (hm : ContinuousOn S.m IGBlueprint.H)
    {v : Word} {a : Stage} (hr : Reg v a) {t : ℝ≥0} (ht : (t : ℝ≥0∞) ≤ a.life) {B : Stage}
    (hB : B = RootData.stopped a t) :
    a.active k (S.fld h) t = pullAdd hWin (localCoord (S.f ∘ a.zipChart t)) (flowM k S B) h ∧
      ContinuousOn (flowM k S B) IGBlueprint.H := by
  have hW : Continuous a.toDrive.realDriver := hr.fr.1.comp continuous_real_toNNReal
  have hW0 : a.toDrive.realDriver 0 = 0 := by
    unfold Drive.realDriver
    rw [Real.toNNReal_zero]
    exact hr.zero
  obtain ⟨h1, h2, h3, h4⟩ := hr.unzip ht
  have hu : Conf (a.unzip t) := ⟨h2, h4, h3⟩
  have hf := hgeo.conf hhol
  have hlt := N37_3.continuousOn_logTerm hW hW0 t.coe_nonneg
  have hBl : B.life.toNNReal = t := by
    rw [hB]
    rfl
  have e1 : EqOn (B.unzip B.life.toNNReal) (a.unzip t) IGBlueprint.H := by
    rw [hBl, hB]
    exact unzip_stopped hr t
  -- the derivative term only reads the driver up to the time
  have e2 : EqOn (N37_3.logTerm B.toDrive.realDriver B.life.toNNReal) (N37_3.logTerm a.toDrive.realDriver t)
      IGBlueprint.H := by
    intro z hz
    unfold N37_3.logTerm
    have e3 : QuantumZipper.fwdMapInv B.toDrive.realDriver B.life.toNNReal z = a.unzip t z := e1 hz
    rw [e3, hBl]
    refine congrArg Complex.im ?_
    refine congrFun (QuantumZipper.CharFunRhs.logDerivFwd_eq_of_eqOn t.coe_nonneg fun s hs => ?_) _
    rw [hB]
    show a.W (min t s.toNNReal) = a.W s.toNNReal
    rw [min_eq_right (Real.toNNReal_le_iff_le_coe.2 hs.2)]
  have e4 : EqOn (flowM k S B) (fun z => S.m (a.unzip t z) + chi k * N37_3.logTerm a.toDrive.realDriver t z)
      IGBlueprint.H := by
    intro z hz
    unfold flowM
    rw [e1 hz, e2 hz]
  have hc : ContinuousOn (fun z => chi k * N37_3.logTerm a.toDrive.realDriver t z) IGBlueprint.H :=
    continuousOn_const.mul hlt
  refine ⟨?_, ((hm.comp h2.continuousOn h3).add hc).congr e4⟩
  have h5 := hf.pullAdd_comp hu hm hc h
  refine Eq.trans h5 (pullAdd_congr (localCoord_comp h1).symm e4.symm h)

theorem fld_walk {q : Curve} (hgeo : Geo S.f q) (hhol : Hol S.f) (hm : ContinuousOn S.m IGBlueprint.H)
    (y : ℝ) : pullAdd hWin (fun z => z + (y : ℂ)) (fun _ => 0) (S.fld h) =
      pullAdd hWin (localCoord (S.f ∘ translate (y : ℂ))) (fun z => S.m (z + (y : ℂ))) h ∧
      ContinuousOn (fun z => S.m (z + (y : ℂ))) IGBlueprint.H := by
  have hu := conf_shift y
  have hf := hgeo.conf hhol
  refine ⟨?_, hm.comp hu.hol.continuousOn hu.maps⟩
  refine Eq.trans (hf.pullAdd_comp hu hm continuousOn_const h) (pullAdd_congr ?_ ?_ h)
  · exact (localCoord_comp (f := S.f) (ζ := translate (y : ℂ)) fun z _ => rfl).symm
  · intro z _
    show S.m (z + (y : ℂ)) + 0 = _
    rw [add_zero]

/-- The log of an active step. -/
def flowLog (S : Skel) (i : BoundaryTurn) (r : Stage × Bool) : WordLog :=
  S.log ++ [⟨i.θ, some r.1, none, r.1.life, r.2, decide (r.1.life = ⊤ ∨ usedB i S r = true)⟩]

def flowIdx (S : Skel) (i : BoundaryTurn) (r : Stage × Bool) : ℕ :=
  if r.1.life = ⊤ ∨ usedB i S r = true then S.idx + 1 else S.idx

theorem skFlow_top {r : Stage × Bool} (hl : r.1.life = ⊤) : skFlow k S i r =
    ⟨S.f, S.w, S.q.join (r.1.path.map S.f), true, i.θ, S.m, flowLog S i r, flowIdx S i r⟩ :=
  ite_eq_left hl

theorem skFlow_fin {r : Stage × Bool} (hl : r.1.life ≠ ⊤) : skFlow k S i r =
    ⟨S.f ∘ r.1.zipChart r.1.life.toNNReal, r.1.reword (S.turn k i) r.1.life.toNNReal,
      S.q.join ((r.1.segment r.1.life.toNNReal).map S.f), false, i.θ, flowM k S r.1, flowLog S i r,
      flowIdx S i r⟩ :=
  ite_eq_right hl

/-- **An active step.** -/
theorem same_flow (hS : SSt k b u S) (hd : S.done = false) (hg : StrandOK k (S.turn k i) (S.strand k i h))
    (hT : OwnT (i.test S.log)) :
    Same ((S.out h).flow k i) ((skFlow k S i (recT (i.test S.log) (S.strand k i h))).out h) ∧
      ContinuousOn (skFlow k S i (recT (i.test S.log) (S.strand k i h))).m IGBlueprint.H := by
  obtain ⟨hfit, hhol⟩ := hS.st.live hd
  have hu := used_iff hg hT
  rw [recT_good hg] at hu ⊢
  set a := S.strand k i h with ha
  have hB : (cutStage a (min (i.test S.log a) a.life)).life = min (i.test S.log a) a.life :=
    cutStage_life (min_le_right _ _)
  have hused : (((cutStage a (min (i.test S.log a) a.life)).life = ⊤ ∨
      usedB i S (cutStage a (min (i.test S.log a) a.life), decide (a.life ≤ i.test S.log a)) = true) ↔
        i.test S.log a ≤ a.life) := by
    rw [← hu]
    unfold usedB
    rw [decide_eq_true_iff]
  have hft : ftime (S.out h) k i = min (i.test S.log a) a.life := rfl
  have hlog : ∀ t, t = min (i.test S.log a) a.life →
      flowLog S i (cutStage a (min (i.test S.log a) a.life), decide (a.life ≤ i.test S.log a)) =
      S.log ++ [⟨i.θ, some (cutStage a t), none, t, decide (a.life ≤ i.test S.log a),
        decide (i.test S.log a ≤ a.life)⟩] := by
    rintro t rfl
    refine congrArg (fun e => S.log ++ [e]) ?_
    rw [WordEvent.mk.injEq]
    exact ⟨rfl, rfl, rfl, hB, rfl, decide_eq_decide.2 hused⟩
  have hidx : flowIdx S i (cutStage a (min (i.test S.log a) a.life), decide (a.life ≤ i.test S.log a)) =
      if i.test S.log a ≤ a.life then S.idx + 1 else S.idx := by
    unfold flowIdx
    simp only [hused]
  rcases lt_or_eq_of_le (le_top : ftime (S.out h) k i ≤ ⊤) with ht | ht
  · rw [flow_fin ht]
    have hne := ht.ne
    rw [hft] at hne
    have hB2 : cutStage a (min (i.test S.log a) a.life) =
        RootData.stopped a (min (i.test S.log a) a.life).toNNReal := by
      unfold cutStage
      rw [ite_eq_right hne]
    have hle : ((min (i.test S.log a) a.life).toNNReal : ℝ≥0∞) ≤ a.life := by
      rw [ENNReal.coe_toNNReal hne]
      exact min_le_right _ _
    obtain ⟨h1, h2⟩ := fld_flow (k := k) (h := h) hfit.geo hhol hS.cont hg.reg hle hB2
    rw [skFlow_fin (by rw [hB]; exact hne)]
    refine ⟨⟨?_, ?_, ?_, rfl, rfl, (hlog _ hft).symm, hidx.symm, fun _ => ?_⟩, h2⟩
    · show S.f ∘ a.zipChart _ = S.f ∘ _
      rw [hB, hB2, zipChart_stopped hg.reg]
      rfl
    · show a.reword _ _ = _
      rw [hB, hB2]
      exact (reword_stopped a _ _).symm
    · show S.q.join _ = S.q.join _
      rw [hB, hB2, segment_stopped]
      rfl
    · show a.active k (S.fld h) _ = pullAdd hWin (localCoord (S.f ∘ _)) _ h
      rw [hB]
      refine Eq.trans h1 ?_
      rw [hB2, zipChart_stopped hg.reg]
  · rw [flow_top ht]
    rw [hft] at ht
    have hB2 : cutStage a (min (i.test S.log a) a.life) = a := by
      unfold cutStage
      rw [ite_eq_left ht]
    rw [skFlow_top (by rw [hB]; exact ht)]
    refine ⟨⟨rfl, rfl, ?_, rfl, rfl, (hlog _ (hft.symm.trans rfl)).symm, hidx.symm,
      fun h => Bool.noConfusion h⟩, hS.cont⟩
    show S.q.join _ = S.q.join _
    rw [hB2]
    rfl

/-- **A walk step.** -/
theorem same_walk (hS : SSt k b u S) (hd : S.done = false) :
    Same ((S.out h).goAlong k i) ((skWalk k S i).out h) ∧ ContinuousOn (skWalk k S i).m IGBlueprint.H := by
  obtain ⟨hfit, hhol⟩ := hS.st.live hd
  have e1 : wside (S.out h) k i = wside (S.out 0) k i := rfl
  have e2 : wtime (S.out h) k i = wtime (S.out 0) k i := rfl
  have e3 : wend (S.out h) k i = wend (S.out 0) k i := rfl
  have e4 : (S.out h).state.turn k i.θ = (S.out 0).state.turn k i.θ := rfl
  unfold skWalk
  rcases lt_or_eq_of_le (le_top : wtime (S.out 0) k i ≤ ⊤) with ht | ht
  · obtain ⟨h1, h2⟩ := fld_walk (h := h) hfit.geo hhol hS.cont (wend (S.out 0) k i)
    rw [walk_fin (c := S.out h) (e2 ▸ ht), walk_fin ht]
    simp only [ite_eq_right ht.ne]
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => h1⟩, h2⟩
  · rw [walk_top (c := S.out h) (e2 ▸ ht), walk_top ht]
    simp only [ite_eq_left ht]
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun h => Bool.noConfusion h⟩, hS.cont⟩

/-- The strands of the active steps are good. -/
theorem same_step (hS : SSt k b u S) (hg : Launch k u (S.out h))
    (hT : ∀ i ∈ u, OwnT (i.test S.log)) :
    Same ((S.out h).step k u) ((skStep k u S (record k u S h)).out h) ∧
      ContinuousOn (skStep k u S (record k u S h)).m IGBlueprint.H := by
  by_cases he : (S.out h).ended u
  · have he' : S.done = true ∨ u.length ≤ S.idx := he
    rw [step_ended he]
    unfold skStep
    rw [ite_eq_left he']
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩, hS.cont⟩
  · have he' : ¬ (S.done = true ∨ u.length ≤ S.idx) := he
    obtain ⟨hd, i, hi, hidx⟩ := exists_turn he
    have hd' : S.done = false := hd
    have hidx' : u[S.idx]? = some i := hidx
    unfold skStep record
    rw [ite_eq_right he', ite_eq_right he', hidx']
    dsimp only
    by_cases hr : (S.turn k i).ready
    · have hr' : (S.out h).state.runs k i.θ := ⟨hd, hr⟩
      rw [step_flow he hidx hr', ite_eq_left hr, ite_eq_left hr]
      exact same_flow hS hd' (hg i hidx hr').ok (hT i hi)
    · have hr' : ¬ (S.out h).state.runs k i.θ := fun h => hr h.2
      rw [step_walk he hidx hr', ite_eq_right hr]
      exact same_walk hS hd'

theorem Same.step (e : Same c c') : Same (c.step k u) (c'.step k u) := by
  have hee : c.ended u ↔ c'.ended u := by
    unfold Outward.ended
    rw [e.done, e.idx]
  by_cases he : c.ended u
  · rw [step_ended he, step_ended (hee.1 he)]
    exact e
  · obtain ⟨hd, i, hi, hidx⟩ := exists_turn he
    have he' := fun h => he (hee.2 h)
    have hidx' : u[c'.index]? = some i := by rw [← e.idx]; exact hidx
    have hs := e.strand (k := k) hd i.θ
    have ht := e.turn (k := k) i.θ
    have hh := e.h hd
    have hrr : c.state.runs k i.θ ↔ c'.state.runs k i.θ := by
      unfold SwitchState.runs
      rw [e.done, ht]
    by_cases hr : c.state.runs k i.θ
    · rw [step_flow he hidx hr, step_flow he' hidx' (hrr.1 hr)]
      have h1 : ftime c k i = ftime c' k i := by
        unfold ftime
        rw [hs, e.log]
      rcases lt_or_eq_of_le (le_top : ftime c k i ≤ ⊤) with ht' | ht'
      · rw [flow_fin ht', flow_fin (h1 ▸ ht')]
        rw [← h1, ← hs, ← ht, ← e.f, ← e.q, ← hh, ← e.log, ← e.idx]
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
      · rw [flow_top ht', flow_top (h1 ▸ ht')]
        rw [← h1, ← hs, ← e.f, ← e.q, ← hh, ← e.log, ← e.idx, ← e.w]
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
    · rw [step_walk he hidx hr, step_walk he' hidx' (fun h => hr (hrr.2 h))]
      have h0 : wside c k i = wside c' k i := by
        unfold wside
        rw [ht]
      have h1 : wtime c k i = wtime c' k i := by
        unfold wtime
        rw [h0, ht, e.log]
      have h2 : wend c k i = wend c' k i := by
        unfold wend
        rw [h0, h1]
      rcases lt_or_eq_of_le (le_top : wtime c k i ≤ ⊤) with ht' | ht'
      · rw [walk_fin ht', walk_fin (h1 ▸ ht')]
        rw [← h2, ← h1, ← h0, ← ht, ← e.f, ← e.q, ← hh, ← e.log, ← e.idx]
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
      · rw [walk_top ht', walk_top (h1 ▸ ht')]
        rw [← h1, ← h0, ← ht, ← e.f, ← e.q, ← hh, ← e.log, ← e.idx, ← e.w]
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

theorem Same.launch (e : Same c c') (hg : Launch k u c') : Launch k u c := by
  intro i hidx hr
  have h1 := e.turn (k := k) i.θ
  have h2 := e.strand (k := k) hr.1 i.θ
  rw [h1, h2]
  refine hg i (by rw [← e.idx]; exact hidx) ⟨by rw [← e.done]; exact hr.1, ?_⟩
  rw [← h1]
  exact hr.2

theorem Same.trans {c₁ c₂ c₃ : Outward} (e : Same c₁ c₂) (e' : Same c₂ c₃) : Same c₁ c₃ :=
  ⟨e.f.trans e'.f, e.w.trans e'.w, e.q.trans e'.q, e.done.trans e'.done, e.l.trans e'.l,
    e.log.trans e'.log, e.idx.trans e'.idx, fun h => (e.h h).trans (e'.h (e.done ▸ h))⟩

theorem Same.symm (e : Same c c') : Same c' c :=
  ⟨e.f.symm, e.w.symm, e.q.symm, e.done.symm, e.l.symm, e.log.symm, e.idx.symm,
    fun h => (e.h (e.done.trans h)).symm⟩

end IGBlueprint.Lib.N42_1Fin

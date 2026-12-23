import IGBlueprint.Lib.N47_4FinVCnt

/-!
# Node 47.4: the chord after the first letter, at the tip of a slit

`slit_cont`: `chord_cont` at the tip of the slit of a candidate.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N47_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin IGBlueprint.Lib.N47_3Fin IGBlueprint.Lib.N47_2Fin

variable {K k : ℝ} {b : Steps} {F : SphereMap} {D : HitBook} {l : WordLog} {g : HField} {θ : ℝ} {i : HitName} {N : ℕ}

/-- The program with one more letter in front. -/
def cns (θ : ℝ) (i : HitName) (j : List (angs × ℕ) × angs) : HitProgram := ⟨(θ, i) :: (prg j.1 j.2).tests, (prg j.1 j.2).last⟩

theorem cns_plan (j : List (angs × ℕ) × angs) : after (planOf (cns θ i j) D F) l = PC θ i j.1 j.2 D F l := planOf_cons

theorem mem_cns (j : List (angs × ℕ) × angs) : planOf (cns θ i j) D F = hitTurn F (pt '' D.tests i) (θ - π) :: planOf (prg j.1 j.2) D F := by
  have h := planOf_cons (θ := θ) (i := i) (T := (prg j.1 j.2).tests) (q := (prg j.1 j.2).last) (D := D) (F := F) (l := [])
  have e : ∀ u : BoundaryPlan, after u [] = u := fun u => by
    unfold after; exact (List.map_congr_left fun i _ => rfl).trans (List.map_id u)
  rw [e, e] at h; exact h

/-- The conclusion for the chord after the first letter. -/
def Cont (K : ℝ) (b : Steps) (θ : ℝ) (i : HitName) (D : HitBook) (F : SphereMap) (l : WordLog) (g : HField) (N : ℕ) : Prop :=
  (N47_2Fin.tipChord (Outward.atStage (dual K) b [fst₁ θ i D F l] g N) K).trace ⊆ closure half ∧
    ((N47_2Fin.tipChord (Outward.atStage (dual K) b [fst₁ θ i D F l] g N) K).map
      ((Outward.atStage (dual K) b [fst₁ θ i D F l] g N).state.chart ∘ exchange)).trace ⊆ closure (goodC (dual K) b θ i D F l g N)

/-- The condition for the chord after the first letter. -/
def Fst (k : ℝ) (b : Steps) (θ : ℝ) (i : HitName) (D : HitBook) (F : SphereMap) (l : WordLog) (g : HField) (N : ℕ) : Prop :=
  (∀ m < N, ¬ (Outward.atStage k b [fst₁ θ i D F l] g m).ended [fst₁ θ i D F l]) ∧
    (Outward.atStage k b [fst₁ θ i D F l] g N).insideTip ∧ (Outward.atStage k b [fst₁ θ i D F l] g N).index = 1

theorem cns_valid (hF : ContinuousOn F half) (hθ : θ ∈ rationalAngles) (j : List (angs × ℕ) × angs) :
    (planOf (cns θ i j) D F).valid ∧ ∀ a ∈ planOf (cns θ i j) D F, |a.θ| ≤ π / 2 := by
  have h1 := pc_valid (i := i) (D := D) (l := []) hF hθ j.1 j.2
  rw [← cns_plan] at h1
  have e : after (planOf (cns θ i j) D F) [] = planOf (cns θ i j) D F := (List.map_congr_left fun i _ => rfl).trans (List.map_id _)
  rwa [e] at h1

theorem one_valid (hF : ContinuousOn F half) (hθ : θ ∈ rationalAngles) :
    (planOf ⟨[(θ, i)], none⟩ D F).valid ∧ ∀ a ∈ planOf ⟨[(θ, i)], none⟩ D F, |a.θ| ≤ π / 2 := by
  have h1 := cons_valid (i := i) (D := D) (l := []) (v := []) hF hθ (by simp) (by simp)
  have e : after (planOf ⟨[(θ, i)], none⟩ D F) [] = planOf ⟨[(θ, i)], none⟩ D F := (List.map_congr_left fun i _ => rfl).trans (List.map_id _)
  rwa [← planOf_one, e] at h1

section Meas

variable {P : Measure HField} [IsProbabilityMeasure P] {u : BoundaryPlan} {c : HField → Outward}
  {n : ℕ} {C : Type} [MeasurableSpace C] [StandardBorelSpace C] {d : HField → C} {Φ : C → Skel} {γ : WordLog → C}

theorem null_cont (hK : 4 < K) (hθ : θ ∈ rationalAngles) (hF : ContinuousOn F half) (h : Inv P (dual K) b u c n d Φ γ)
    (hG : ∀ᵐ ω ∂P, (c ω).state.done = false → ((c ω).stepMean (dual K)).permits (dual K) tipPlan) (N : ℕ) :
    NullMeasurableSet {ω | ω ∈ {ω | (c ω).state.done = false} → US (logG F (c ω).log) → Fst (dual K) ((c ω).stepMean (dual K)) θ i D F (c ω).log (c ω).state.h N →
      Cont K ((c ω).stepMean (dual K)) θ i D F (c ω).log (c ω).state.h N} P := by
  have hk := dual_flowing hK
  have : Countable angs := angs_countable.to_subtype
  have hE := inv_live h
  set Q := P.restrict {ω | (c ω).state.done = false} with hQ
  have hac : Q ≪ P := Measure.restrict_le_self.absolutelyContinuous
  have hlive : ∀ᵐ ω ∂Q, (c ω).state.done = false := ae_restrict_mem₀ hE
  set V₁ : BoundaryPlan := planOf ⟨[(θ, i)], none⟩ D F with hV₁
  have v1 := one_valid (i := i) (D := D) hF hθ
  have g1 : ∀ᵐ ω ∂P, (c ω).state.done = false → ((c ω).stepMean (dual K)).permits (dual K) V₁ :=
    hG.mono fun ω h hl => permits_between hk (h hl) v1.2
  have g2 : ∀ j : List (angs × ℕ) × angs, ∀ᵐ ω ∂P, (c ω).state.done = false → ((c ω).stepMean (dual K)).permits (dual K) (planOf (cns θ i j) D F) := fun j =>
    hG.mono fun ω h hl => permits_between hk (h hl) (cns_valid hF hθ j).2
  have hr := inv_runL hk v1.1 h g1
  set y : HField → Outward := fun ω => runL (dual K) V₁ (c ω) N with hyd
  have hy : MO y Q := (hr N).1
  have hst : ∀ᵐ ω ∂Q, St (dual K) ((c ω).stepMean (dual K)) V₁ (y ω) := by
    filter_upwards [hac.ae_le (hr N).2, hlive] with ω e1 e2 using st_pre (st_after.1 (e1 e2).1)
  have hh := (hst.mono fun ω h hd => (⟨(h.live hd).1.geo.cont, (h.live hd).1.geo.maps⟩ : ContinuousOn (y ω).state.chart (closure half) ∧ MapsTo (y ω).state.chart (closure half) (closure half)))
  -- the condition
  have c1 : NullMeasurableSet {ω | US (logG F (c ω).log)} Q := (h.mo.mono hac).log.nullMeasurableSet_preimage (measurable_US hF)
  have c2 : NullMeasurableSet {ω | ∀ m < N, ¬ (runL (dual K) V₁ (c ω) m).ended V₁} Q := by
    simp only [ofPred_forall]
    exact NullMeasurableSet.iInter fun m => NullMeasurableSet.iInter fun _ => (null_ended (hr m).1).compl
  have c3 := null_insideL hk v1.1 h g1 N
  have c4 : NullMeasurableSet {ω | (y ω).index = 1} Q := hy.idx.nullMeasurableSet_preimage (measurableSet_singleton 1)
  -- the chord
  have hex : ContinuousOn exchange (closure half) := N17_2Rev.continuous_exchange.continuousOn
  have t1 := aem_tcg hK hy
  have t2 : AEMeasurable (fun ω => (clip (tcg K (y ω))).map (if (y ω).state.done = false then (y ω).state.chart ∘ exchange else id)) Q := by
    refine aemeasurable_mapCurve ?_ (fun p hp => ?_) (measurable_clip.comp_aemeasurable t1) (Eventually.of_forall fun _ => clip_sub _)
    · filter_upwards [hh] with ω e1
      split_ifs with e2
      · exact (e1 e2).1.comp hex N17_2Raw.mapsTo_exchange
      · exact continuousOn_id
    · have e1 : NullMeasurableSet {ω | (y ω).state.done = false} Q := hy.done.nullMeasurableSet_preimage (measurableSet_singleton false)
      refine (aem_ite e1 (hy.chart (exchange p) (N17_2Raw.mapsTo_exchange hp)) (aemeasurable_const (b := p))).congr (Eventually.of_forall fun ω => ?_)
      show (if (y ω).state.done = false then _ else p) = (if (y ω).state.done = false then _ else id) p
      split_ifs <;> rfl
  have t3 : NullMeasurableSet {ω | (tcg K (y ω)).trace ⊆ closure half} Q := t1.nullMeasurableSet_preimage N12_1Fin.measurableSet_sub
  have t4 := null_cover (ι := List (angs × ℕ) × angs) (S := fun j => {ω | ∀ m < j.1.length,
      (runOf (dual K) (after (planOf (cns θ i j) D F) (c ω).log) (c ω) (N + m + 1)).insideTip})
    (Y := fun j ω => (runL (dual K) (planOf (cns θ i j) D F) (c ω) (N + j.1.length)).state.past) t2 (fun j => by
      simp only [ofPred_forall]
      exact NullMeasurableSet.iInter fun m => NullMeasurableSet.iInter fun _ => null_insideL hk (cns_valid hF hθ j).1 h (g2 j) _)
    fun j => (inv_runL hk (cns_valid hF hθ j).1 h (g2 j) _).1.past
  refine null_live hE (((c1.inter (c2.inter (c3.inter c4))).compl).union (t3.inter t4)) ?_
  filter_upwards [(hr N).2] with ω hω hl
  replace hl : (c ω).state.done = false := hl
  have hst' := (hω hl).1
  have e2 : {z | ∃ j : List (angs × ℕ) × angs, (∀ m < j.1.length, (runOf (dual K) (after (planOf (cns θ i j) D F) (c ω).log) (c ω) (N + m + 1)).insideTip) ∧
      z ∈ (runL (dual K) (planOf (cns θ i j) D F) (c ω) (N + j.1.length)).state.past.trace} =
        goodC (dual K) ((c ω).stepMean (dual K)) θ i D F (c ω).log (c ω).state.h N := by
    ext z
    refine exists_congr fun j => ?_
    show ((∀ m < j.1.length, (runOf (dual K) (after (planOf (cns θ i j) D F) (c ω).log) (c ω) (N + m + 1)).insideTip) ∧
      z ∈ (runOf (dual K) (after (planOf (cns θ i j) D F) (c ω).log) (c ω) (N + j.1.length)).state.past.trace) ↔ _
    rw [cns_plan]
    exact Iff.rfl
  -- translation of the condition
  have w1 : ω ∈ {ω | ∀ m < N, ¬ (runL (dual K) V₁ (c ω) m).ended V₁} ∩ ({ω | (runOf (dual K) (after V₁ (c ω).log) (c ω) N).insideTip} ∩ {ω | (y ω).index = 1}) ↔
      Fst (dual K) ((c ω).stepMean (dual K)) θ i D F (c ω).log (c ω).state.h N := by
    refine and_congr (forall_congr' fun m => imp_congr_right fun _ => not_congr ?_) Iff.rfl
    exact pre_ended
  constructor
  · rintro (h1 | h1) h2 h3
    · exact absurd ⟨h2, w1.2 h3⟩ h1
    · obtain ⟨h4, h5⟩ := h1
      have hyl : (y ω).state.done = false :=
        (live_of_inside hst' h3.2.1 : (runOf (dual K) (after V₁ (c ω).log) (c ω) N).state.done = false)
      have e1 : tcg K (y ω) = N47_2Fin.tipChord (Outward.atStage (dual K) ((c ω).stepMean (dual K)) [fst₁ θ i D F (c ω).log] (c ω).state.h N) K := tcg_live hyl
      have h4' : (tcg K (y ω)).trace ⊆ closure half := h4
      have h5' : ((clip (tcg K (y ω))).map (if (y ω).state.done = false then (y ω).state.chart ∘ exchange else id)).trace ⊆ closure _ := h5
      rw [e2, ite_eq_left hyl, show clip (tcg K (y ω)) = tcg K (y ω) from ite_eq_left h4', e1] at h5'
      rw [e1] at h4'
      exact ⟨h4', h5'⟩
  · intro h1
    by_cases h2 : ω ∈ {ω | US (logG F (c ω).log)} ∩ ({ω | ∀ m < N, ¬ (runL (dual K) V₁ (c ω) m).ended V₁} ∩
        ({ω | (runOf (dual K) (after V₁ (c ω).log) (c ω) N).insideTip} ∩ {ω | (y ω).index = 1}))
    · have h3 := w1.1 h2.2
      obtain ⟨h4, h5⟩ := h1 h2.1 h3
      have hyl : (y ω).state.done = false :=
        (live_of_inside hst' h3.2.1 : (runOf (dual K) (after V₁ (c ω).log) (c ω) N).state.done = false)
      have e1 : tcg K (y ω) = N47_2Fin.tipChord (Outward.atStage (dual K) ((c ω).stepMean (dual K)) [fst₁ θ i D F (c ω).log] (c ω).state.h N) K := tcg_live hyl
      have h4' : (tcg K (y ω)).trace ⊆ closure half := by rw [e1]; exact h4
      refine Or.inr ⟨h4', ?_⟩
      show ((clip (tcg K (y ω))).map (if (y ω).state.done = false then (y ω).state.chart ∘ exchange else id)).trace ⊆ closure _
      rw [e2, ite_eq_left hyl, show clip (tcg K (y ω)) = tcg K (y ω) from ite_eq_left h4', e1]
      exact h5
    · exact Or.inl h2

end Meas

/-- **The chord after the first letter, at the tip of the slit.** -/
theorem slit_cont (hK : 4 < K) {w : Word} (hw : w.branching K) {d : Candidate} (hd : d.valid K w) (hθ : θ ∈ rationalAngles)
    (hF : ContinuousOn F (closure half)) (hi : InjOn F (closure half)) (hm : MapsTo F half disc) :
    ∀ᵐ h ∂(cb d K w).law, let c := Outward.result (dual K) (cb d K w) d.plan h
      c.state.done = false → ∀ N, Fst (dual K) (c.stepMean (dual K)) θ i D F c.log c.state.h N →
        Cont K (c.stepMean (dual K)) θ i D F c.log c.state.h N := by
  have hk := dual_flowing hK
  have : IsProbabilityMeasure ((d.profile K w).moved d.x).law := prob_law hk (cb_valid d K w)
  obtain ⟨C, m1, m2, e, Φ, γ, n, hI⟩ := slit_inv hK hw hd
  have hG := slit_permits hK hw hd
  have h1 := ae_all_iff.2 fun N => inv_transferL (c := Outward.result (dual K) (cb d K w) d.plan) (G := fun b' => b'.permits (dual K) tipPlan)
    (q := fun l b' g => US (logG F l) → Fst (dual K) b' θ i D F l g N → Cont K b' θ i D F l g N) hk.1 hI hG (fun l b' hb' hp => by
      by_cases hL : US (logG F l)
      · filter_upwards [chord_cont (i := i) (D := D) hK hb' hp hθ hF hi hm hL] with g hg _ hf using hg N hf.1 hf.2.1 hf.2.2
      · exact Eventually.of_forall fun g h => absurd h hL) (null_cont hK hθ (hF.mono subset_closure) hI hG N)
  filter_upwards [h1, slit_stateV hK hw hd tipPlan_valid fun j hj => by obtain ⟨s, rfl⟩ := mem_tipPlan hj; exact abs_θ s] with h h2 h3 c hl N hf
  have hgeo := (h3.1.live hl).1.geo
  exact h2 N hl (US.of_ext (Γ := F ∘ c.state.chart) (hF.comp hgeo.cont hgeo.maps) fun z => congrArg F (h3.2 hl z)) hf

end IGBlueprint.Lib.N47_4Fin

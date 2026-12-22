import IGBlueprint.Lib.N42_1FinFibG

/-!
# Node 42.1: one step for a fixed state

`step_ok`: for a state `S` which is good under `κ`, the launched strand is almost surely good, and given
the record of the step the field and the current field have the characters of the next state.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N42_1Fin

open IGBlueprint IGBlueprint.Lib.N7_3Fin

structure StepOK (κ : Measure HField) (k : ℝ) (u : BoundaryPlan) (S : Skel) : Prop where
  launch : ∀ᵐ h ∂κ, Launch k u (S.out h)
  char : ∀ φ : HTest, κ[fun h : HField => cis (h φ) | observed (record k u S)] =ᵐ[κ]
    fun h => charGaussian (κ[fun h : HField => h φ | observed (record k u S)] h)
      (gc (offC (skStep k u S (record k u S h)).q) φ φ)
  field : ∀ φ : HTest, ∀ᵐ h ∂κ, (skStep k u S (record k u S h)).done = false →
    κ[fun h => cis (shift ((skStep k u S (record k u S h)).gf h)
      ((skStep k u S (record k u S h)).l * chi k) φ) | observed (record k u S)] h =
      charGaussian (∫ z, (skStep k u S (record k u S h)).w.mean k z * φ z) (gc IGBlueprint.H φ φ)

variable {κ : Measure HField} [IsProbabilityMeasure κ] {k : ℝ} {b : Steps} {u : BoundaryPlan} {S S' : Skel}
  {i : BoundaryTurn}

/-- Nothing is read. -/
theorem condExp_const_obs {R : Type} [MeasurableSpace R] {r : HField → R} {r₀ : R} (hr : ∀ h, r h = r₀)
    (f : HField → ℂ) : κ[f | observed r] = fun _ => ∫ h, f h ∂κ := by
  have h1 : r = fun _ => r₀ := funext hr
  have h2 : observed r = ⊥ := by
    rw [h1]
    exact MeasurableSpace.comap_const r₀
  rw [h2, condExp_bot]

theorem condExp_const_obs' {R : Type} [MeasurableSpace R] {r : HField → R} {r₀ : R} (hr : ∀ h, r h = r₀)
    (f : HField → ℝ) : κ[f | observed r] = fun _ => ∫ h, f h ∂κ := by
  have h1 : r = fun _ => r₀ := funext hr
  have h2 : observed r = ⊥ := by
    rw [h1]
    exact MeasurableSpace.comap_const r₀
  rw [h2, condExp_bot]

theorem Skel.ended_iff (S : Skel) (h : HField) : (S.out h).ended u ↔ S.done = true ∨ u.length ≤ S.idx :=
  Iff.rfl

/-- A step without a strand. -/
theorem step_const (hr : ∀ h, record k u S h = (zeroStage, false)) (hS : ∀ r, skStep k u S r = S')
    (hl : ∀ h, Launch k u (S.out h)) (hG : GaussOn κ (offC S'.q) id)
    (hf : S'.done = false → κ.map (fun h => shift (S'.fld h) (S'.l * chi k)) = S'.w.field k)
    (hm : S'.done = false → Measurable S'.fld) : StepOK κ k u S := by
  refine ⟨Eventually.of_forall hl, fun φ => ?_, fun φ => ?_⟩
  · simp only [hS]
    rw [condExp_const_obs hr, condExp_const_obs' hr]
    exact Eventually.of_forall fun _ => hG φ
  · simp only [hS]
    rw [condExp_const_obs hr]
    refine Eventually.of_forall fun _ hd => ?_
    simp only [Skel.gf_live hd]
    exact char_of_map ((measurable_shift _).comp (hm hd)) (hf hd) φ

theorem no_launch (h : S.done = true ∨ u.length ≤ S.idx) (g : HField) : Launch k u (S.out g) := by
  intro i hidx hr
  rcases h with h1 | h1
  · have h2 : S.done = false := hr.1
    rw [h1] at h2
    exact Bool.noConfusion h2
  · have h2 : u[S.idx]? = some i := hidx
    rw [List.getElem?_eq_none h1] at h2
    exact absurd h2 (by simp)

theorem ended_ok (hF : FibOK κ k b u S) (h : S.done = true ∨ u.length ≤ S.idx) : StepOK κ k u S := by
  refine step_const (S' := S) (fun g => ?_) (fun r => ?_) (no_launch h) hF.gauss hF.field
    fun hd => hF.sst.meas_fld hd
  · unfold record
    exact ite_eq_left h
  · unfold skStep
    exact ite_eq_left h

theorem line_off {s : Side} {y₀ : ℝ} (hy : 0 ≤ s.sign * y₀) : Disjoint (linePiece 0 y₀).trace half := by
  rw [linePiece_trace hy, disjoint_left]
  rintro _ ⟨x, -, rfl⟩
  exact realPt_not_half x

theorem ray_off (s : Side) : Disjoint (alongRay s).trace half := by
  rw [alongRay_trace, disjoint_left]
  rintro _ (rfl | ⟨x, -, rfl⟩)
  · exact pole_not_half
  · exact realPt_not_half x

/-- **A walk step.** -/
theorem walk_ok (hk : flowing k) (hu : ∀ i ∈ u, ∀ j ∈ u, |i.θ - j.θ| ≤ π) (hF : FibOK κ k b u S)
    (he : ¬ (S.done = true ∨ u.length ≤ S.idx)) (hi : i ∈ u) (hidx : u[S.idx]? = some i)
    (hd : S.done = false) (hr : ¬ (S.turn k i).ready) : StepOK κ k u S := by
  obtain ⟨hfit, hhol, hc⟩ := hF.sst.conf hd
  have hn : ¬ ((S.out 0).state.turn k i.θ).ready := hr
  have hcum := wside_dead (c := S.out 0) (turnW_ordered hfit.ord _) hn
  have hrec : ∀ g, record k u S g = (zeroStage, false) := fun g => by
    unfold record
    rw [ite_eq_right he, hidx]
    exact ite_eq_right hr
  have hstep : ∀ r, skStep k u S r = skWalk k S i := fun r => by
    unfold skStep
    rw [ite_eq_right he, hidx]
    exact ite_eq_right hr
  have hla : ∀ g, Launch k u (S.out g) := fun g j hj hj' => by
    have h2 : u[S.idx]? = some j := hj
    rw [hidx] at h2
    obtain rfl := Option.some_injective _ h2
    exact absurd hj'.2 hr
  rcases lt_or_eq_of_le (le_top : wtime (S.out 0) k i ≤ ⊤) with ht | ht
  · obtain ⟨-, h2⟩ := walk_fit hk hu hfit hi hcum wend_nonneg fun x hx hx' => wend_free hx hx'
    have hW : skWalk k S i = ⟨S.f ∘ translate (wend (S.out 0) k i : ℂ),
        (S.turn k i).atNewRoot k (wend (S.out 0) k i),
        S.q.join ((linePiece 0 (wend (S.out 0) k i)).map S.f), false, i.θ,
        fun z => S.m (z + (wend (S.out 0) k i : ℂ)), (skWalk k S i).log, (skWalk k S i).idx⟩ := by
      unfold skWalk
      rw [walk_fin ht]
      simp only [ite_eq_right ht.ne]
      rfl
    rw [hW] at hstep
    have hsub : (linePiece 0 (wend (S.out 0) k i)).trace ⊆ closure half := by
      rw [linePiece_trace wend_nonneg]
      rintro _ ⟨x, -, rfl⟩
      exact realPt_mem x
    refine step_const hrec hstep hla ?_ (fun _ => ?_) fun _ => ?_
    · show GaussOn κ (offC (S.q.join _)) id
      rw [hfit.geo.off_same hsub (line_off wend_nonneg) h2]
      exact hF.gauss
    · have hm := hF.sst.meas_fld hd
      have h3 := map_turn hk.1 ((measurable_shift _).comp hm) (hF.field hd) (i.θ - S.l)
      have h4 := map_root hk.1 ((measurable_shift _).comp ((measurable_shift _).comp hm)) h3
        (wend (S.out 0) k i)
      refine Eq.trans ?_ h4
      congr 1
      funext h
      show shift (pullAdd hWin (localCoord (S.f ∘ translate _)) _ h) (i.θ * chi k) =
        pullAdd hWin _ (fun _ => 0) (shift (shift (S.fld h) (S.l * chi k)) ((i.θ - S.l) * chi k))
      rw [N25_2Pin.shift_shift, (conf_shift _).pull_shift continuousOn_const,
        ← (fld_walk hfit.geo hhol hF.sst.cont (wend (S.out 0) k i)).1]
      congr 1
      ring
    · obtain ⟨h3, h4⟩ := fld_walk (h := 0) hfit.geo hhol hF.sst.cont (wend (S.out 0) k i)
      have h5 : (fun h : HField => pullAdd hWin (fun z => z + (wend (S.out 0) k i : ℂ)) (fun _ => 0) (S.fld h)) =
          Skel.fld ⟨S.f ∘ translate (wend (S.out 0) k i : ℂ), (S.turn k i).atNewRoot k (wend (S.out 0) k i),
            S.q.join ((linePiece 0 (wend (S.out 0) k i)).map S.f), false, i.θ,
            fun z => S.m (z + (wend (S.out 0) k i : ℂ)), (skWalk k S i).log, (skWalk k S i).idx⟩ :=
        funext fun h => (fld_walk (h := h) hfit.geo hhol hF.sst.cont (wend (S.out 0) k i)).1
      rw [← h5]
      exact ((conf_shift _).meas_pull continuousOn_const).comp (hF.sst.meas_fld hd)
  · obtain ⟨-, -, h2⟩ := walk_ray hk hfit hi hcum fun x hx hx' =>
      absurd (ht ▸ wtime_le hx hx') (not_le.2 ENNReal.ofReal_lt_top)
    have hW : skWalk k S i = ⟨S.f, S.w, S.q.join ((alongRay (wside (S.out 0) k i)).map S.f), true, i.θ,
        S.m, (skWalk k S i).log, (skWalk k S i).idx⟩ := by
      unfold skWalk
      rw [walk_top ht]
      simp only [ite_eq_left ht]
      rfl
    rw [hW] at hstep
    have hsub : (alongRay (wside (S.out 0) k i)).trace ⊆ closure half := by
      rw [alongRay_trace]
      rintro _ (rfl | ⟨x, -, rfl⟩)
      · exact N1_1.pole_mem_closure_half
      · exact realPt_mem x
    refine step_const hrec hstep hla ?_ (fun h => Bool.noConfusion h) fun h => Bool.noConfusion h
    show GaussOn κ (offC (S.q.join _)) id
    rw [hfit.geo.off_same hsub (ray_off _) h2]
    exact hF.gauss

/-- **One step for a fixed state.** -/
theorem step_ok (hk : flowing k) (hu : ∀ i ∈ u, ∀ j ∈ u, |i.θ - j.θ| ≤ π) (ha : b.permits k u)
    (hT : ∀ i ∈ u, OwnT (i.test S.log)) (hF : FibOK κ k b u S) : StepOK κ k u S := by
  by_cases he : S.done = true ∨ u.length ≤ S.idx
  · exact ended_ok hF he
  obtain ⟨hd, i, hi, hidx⟩ := exists_turn (c := S.out 0) he
  have hd' : S.done = false := hd
  have hidx' : u[S.idx]? = some i := hidx
  by_cases hr : (S.turn k i).ready
  · have hrec : record k u S = recT (i.test S.log) ∘ S.strand k i := by
      funext g
      unfold record
      rw [ite_eq_right he, hidx']
      exact ite_eq_left hr
    have hstep : ∀ r, skStep k u S r = skFlow k S i r := fun r => by
      unfold skStep
      rw [ite_eq_right he, hidx']
      exact ite_eq_left hr
    refine ⟨?_, fun φ => ?_, fun φ => ?_⟩
    · filter_upwards [ae_good_strand hk ha hF hd' hi hr] with h hg j hj _
      have h2 : u[S.idx]? = some j := hj
      rw [hidx'] at h2
      obtain rfl := Option.some_injective _ h2
      exact hg
    · rw [hrec]
      simp only [hstep]
      exact flow_char hk hu ha hF hd' hi hr (hT i hi) φ
    · rw [hrec]
      simp only [hstep]
      have hl : ∀ r, (skFlow k S i r).l = i.θ := fun r => by
        by_cases h1 : r.1.life = ⊤
        · rw [skFlow_top h1]
        · rw [skFlow_fin h1]
      simp only [hl]
      exact flow_field hk ha hF hd' hi hr (hT i hi) φ
  · exact walk_ok hk hu hF he hi hidx' hd' hr

end IGBlueprint.Lib.N42_1Fin

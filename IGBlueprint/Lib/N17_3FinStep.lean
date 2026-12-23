import IGBlueprint.Lib.N17_3FinPath
import IGBlueprint.Lib.N17_3FinCarry
import IGBlueprint.Lib.N17_2Big

/-!
# Node 17.3: the step for a path and a reversed path with reflected arms

A path which passes the gaps of the arms `a'` is reversed and reflected; a second path passes the gaps of `a`, where
`a'` are the reflected arms. Both then traverse the same chambers in the same order. `passes_glue`: if their pieces
are close at level `m`, the paths are close at level `m + 1`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N17_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N15_8Fin hiding glue
open IGBlueprint.Lib.N17_2Layout (mapK mapK_of)

local notation "I" => unitInterval

/-- The reflection of the strip as a homeomorphism. -/
def smH : Sph ≃ₜ Sph where
  toFun := stripMirror
  invFun := stripMirror
  left_inv := sm_invol
  right_inv := sm_invol
  continuous_toFun := sm_cont
  continuous_invFun := sm_cont

/-- The reflected chamber. -/
def mateS (C : Chamber) : Chamber := C.flip.image stripMirror

theorem mateS_mateS (C : Chamber) : mateS (mateS C) = C := by
  cases C with
  | mk U x y =>
    show (⟨stripMirror '' (stripMirror '' U), stripMirror (stripMirror x), stripMirror (stripMirror y)⟩ : Chamber) = _
    rw [sm_invol, sm_invol, ← image_comp, show stripMirror ∘ stripMirror = id from funext sm_invol, image_id]

theorem mateS_enum {a a' : Arms} {N : Set ℕ} {E : ℕ → Chamber} (h : Enum N E (allGaps a))
    (hF : mateS '' allGaps a = allGaps a') : Enum N (fun i => mateS (E i)) (allGaps a') := by
  refine ⟨fun i hi j hj he => h.1 hi hj ?_, ?_⟩
  · have := congrArg mateS he
    simpa only [mateS_mateS] using this
  · rw [← hF, ← h.2, image_image]

theorem part_sub (c : Curve) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) (hst : s ≤ t) : (c.part s t).trace ⊆ c.trace := by
  rw [N15_1.trace_part c hs.1 hst ht.2]
  rintro _ ⟨r, -, rfl⟩; exact N9_8.run_mem_trace c r

theorem moved_sub {c : Curve} (hc : c.trace ⊆ closure half) {T : Sph ≃ₜ Sph}
    (hT : MapsTo T (closure half) (closure half)) (r : Bool) : ((turn r c).map T).trace ⊆ closure half := by
  rw [N6_3Fin.map_trace_of T.continuous]
  rintro _ ⟨z, hz, rfl⟩
  exact hT (turn_trace isClosed_closure hc hz)

/-- **The deterministic step.** -/
theorem passes_glue {a a' : Arms} (hF : mateS '' allGaps a = allGaps a') {c c' : Curve} (hc : Passes a' c)
    (hc' : Passes a c') {N : Set ℕ} {E : ℕ → Chamber} (hE : Enum N E (allGaps a)) {T : Sph ≃ₜ Sph}
    (hT : MapsTo T (closure half) (closure half)) (h0 : T pole = pt 0) (h1 : T (realPt (-1)) = pole) {C : Chamber}
    (hC : C.marked) {ε : ℝ} {m : ℕ} (hz0 : ε / 32 ≤ sdist (C.chart (T (pt 0))) C.enter)
    (hz1 : ε / 32 ≤ sdist (C.chart (T (pt 0))) C.leave)
    (hp : ∀ i ∈ N, (mapK C.chart ((turn true ((mateS (E i)).piece c)).map (smH.trans T)),
      mapK C.chart (((E i).piece c').map T)) ∈ N17_2Raw.E32 ε m) :
    (mapK C.chart ((turn true c).map (smH.trans T)), mapK C.chart (c'.map T)) ∈ N17_2Raw.E32 ε (m + 1) := by
  have hCc := chart_spec hC
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  set S := smH.trans T with hS
  have hSm : MapsTo S (closure half) (closure half) := fun z hz =>
    hT ((MapsTo.closure (fun _ h => sm_half h) sm_cont) hz)
  obtain ⟨l1, o1, t, ht, ht0, hside⟩ := hc.laid N _ (mateS_enum hE hF)
  obtain ⟨l2, o2, -⟩ := hc'.laid N E hE
  -- the two clocks
  have q1 : ContinuousOn (fun s => (S ∘ c.run) (1 - s)) I := back_run (homeo_run S)
  have q2 : ContinuousOn (T ∘ c'.run) I := homeo_run T
  obtain ⟨φ, hφ⟩ := clocked_fun q1
  obtain ⟨ψ, hψ⟩ := clocked_fun q2
  rw [← rev_map_fun c S] at hφ
  rw [← map_fun c' T] at hψ
  have b1 := (l1.move S).back
  have b2 := l2.move T
  have k1 := b1.clock hφ
  have k2 := b2.clock hψ
  have hsym : ∀ {s : ℝ}, s ∈ I → 1 - s ∈ I := fun hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have tr1 : (c.rev.map S).trace ⊆ closure half := moved_sub hc.within hSm true
  have tr2 : (c'.map T).trace ⊆ closure half := moved_sub hc'.within hT false
  have p1 : ∀ i ∈ N, (c.rev.map S).part (φ (1 - (mateS (E i)).last c)) (φ (1 - (mateS (E i)).first c)) =
      (turn true ((mateS (E i)).piece c)).map S := by
    intro i hi
    rw [hφ.part q1 (b1.mem_u hi) (b1.mem_v hi) (b1.data.1 i hi).2.1.le (k1.data.1 i hi).2.1]
    exact part_back c S _ _
  have p2 : ∀ i ∈ N, (c'.map T).part (ψ ((E i).first c')) (ψ ((E i).last c')) = ((E i).piece c').map T := by
    intro i hi
    rw [hψ.part q2 (b2.mem_u hi) (b2.mem_v hi) (b2.data.1 i hi).2.1.le (k2.data.1 i hi).2.1]
    exact part_move c' T _ _
  classical
  have hfl : ∀ i ∈ N, (E i).enter ∈ Floor ∧ (E i).leave ∈ Floor := fun i hi =>
    (hc'.good _ (hE.2 ▸ mem_image_of_mem E hi)).2.2
  rw [show (turn true c).map S = c.rev.map S from rfl, mapK_of tr1, mapK_of tr2]
  refine N17_2Step.chamber_glue (t := φ (1 - t)) (e := fun i j => decide (pos (E j).enter ≤ pos (E i).leave)) hK tr1 tr2
    hCc.1.1.2 k1.data k2.data (fun i hi j hj hij => ?_) (fun i hi j hj hij => ?_) (hφ.maps (hsym ht)).1
    (hφ.maps (hsym ht)).2 (fun i hi => ?_) ?_ ?_ fun i hi => ?_
  · rw [decide_eq_true_iff]
    refine Iff.trans ?_ (b1.clock_order hφ hi hj hij).symm
    rw [sub_le_sub_iff_left, o1 j hj i hi hij.symm]
    show _ ↔ pos (stripMirror (E i).leave) ≤ pos (stripMirror (E j).enter)
    rw [pos_sm (hfl i hi).2, pos_sm (hfl j hj).1, sub_le_sub_iff_left]
  · rw [decide_eq_true_iff]
    exact ((b2.clock_order hψ hi hj hij).trans (o2 i hi j hj hij)).symm
  · have m1 := l1.mem_u hi
    have m2 := l1.mem_v hi
    rcases hside i hi with h | h
    · exact Or.inr (hφ.mono (hsym ht) (hsym m2) (by linarith))
    · exact Or.inl (hφ.mono (hsym m1) (hsym ht) (by linarith))
  · rw [hφ.run _ (hsym ht)]
    show _ ≤ sdist (C.chart ((c.rev.map S).start)) (C.chart (S (c.run (1 - (1 - t)))))
    rw [hφ.ends.1, sub_sub_cancel, ht0]
    show _ ≤ sdist (C.chart (T (stripMirror (c.run (1 - 0))))) (C.chart (T (stripMirror (pt 0))))
    rw [sub_zero, show c.run 1 = realPt (-1) from hc.finish, sm_mark, sm_zero, h0, hCc.1.2.1, CurveBorel.sdist_comm]
    exact hz0
  · rw [hφ.run _ (hsym ht)]
    show _ ≤ sdist (C.chart (S (c.run (1 - (1 - t))))) (C.chart ((c.rev.map S).finish))
    rw [hφ.ends.2, sub_sub_cancel, ht0]
    show _ ≤ sdist (C.chart (T (stripMirror (pt 0)))) (C.chart (T (stripMirror (c.run (1 - 1)))))
    rw [sub_self, show c.run 0 = pole from hc.start, sm_pole, sm_zero, h1, hCc.1.2.2]
    exact hz1
  · have e1 := p1 i hi
    have e2 := p2 i hi
    have h2 := hp i hi
    have w1 : ((turn true ((mateS (E i)).piece c)).map S).trace ⊆ closure half :=
      moved_sub ((part_sub c (l1.mem_u hi) (l1.mem_v hi) (l1.data.1 i hi).2.1.le).trans hc.within) hSm true
    have w2 : (((E i).piece c').map T).trace ⊆ closure half :=
      moved_sub ((part_sub c' (l2.mem_u hi) (l2.mem_v hi) (l2.data.1 i hi).2.1.le).trans hc'.within) hT false
    rw [mapK_of w1, mapK_of w2] at h2
    show (((c.rev.map S).part (φ (1 - (mateS (E i)).last c)) (φ (1 - (mateS (E i)).first c))).map C.chart,
      ((c'.map T).part (ψ ((E i).first c')) (ψ ((E i).last c'))).map C.chart) ∈ _
    rw [e1, e2]
    exact h2

end IGBlueprint.Lib.N17_3Fin

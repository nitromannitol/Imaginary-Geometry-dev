import IGBlueprint.Lib.N78_MzaArr
import IGBlueprint.Lib.N78_MyvTxt
import IGBlueprint.Lib.N78_Mxy
import IGBlueprint.Lib.N78_MylGod
import IGBlueprint.Lib.N78_MufJtp
import IGBlueprint.Lib.N78_MxwPic
import IGBlueprint.Lib.N78_MstStp

/-!
# Node 78.1, `cx_mass`: `LandStep` for the fields whose seed line meets the boundary line (`LandStepM`)

`wit_arrives`: the boundary line after the stop arrives in the receiver. `wit_cross`: the cut of the trial with the held crossing. `landT`: both halves, for the fields with `Touch`.
`landStepM`: the step for the corrected witness (`Merged`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Mza

open IGBlueprint IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N78_Mxf IGBlueprint.Lib.N78_Mxy
open IGBlueprint.Lib.N78_Muf (wOf ta)

attribute [-instance] IGBlueprint.curveTopology

/-- The seed line `L` meets the boundary line `X`, for the first time away from the two ends, and is in the open half plane before. -/
structure Touch (X L : Curve) : Prop where
  mem : (L.through X.trace).finish ∈ X.trace
  ne : (L.through X.trace).finish ≠ pt 0
  fin : (L.through X.trace).finish ≠ pole
  bef : ∀ q ∈ (L.through X.trace).trace, q = (L.through X.trace).finish ∨ q ∈ half

variable {p : PairParameters} {e : Exp} {δ : Decor} {u D : ℝ} {j : Bool} {G : Set (DirectedPair × (Ray × Ray))} {x x' : DirectedPair} {γ : Ray × Ray} {h : HField}

theorem lens_inc (hO : SeedM.Good (ta j x')) (hj : pr x' j = pr x j) (hH : Holds (pr x j) (e.seed (!j))) :
    (heldLift (pr x j)).line ∧ (lensM e j x).incident (heldLift (pr x j)) ((heldLift (pr x j)).translate 1) := by
  have h1 : ∃ l, gapLensProp (heldLift (pr x j)) (liftSeed (heldLift (pr x j)) (e.seed (!j))) l := (Classical.epsilon_spec hH).2
  have h2 : gapLensProp (heldLift (pr x j)) (liftSeed (heldLift (pr x j)) (e.seed (!j))) (lensM e j x) := Classical.epsilon_spec h1
  have h3 : (heldLift (pr x' j)).line := hO.1.1
  exact ⟨hj ▸ h3, h2.1⟩

/-- **The boundary line of a witness arrives.** -/
theorem wit_arrives (W : Witness p e δ u D j G x h x' γ) (hG : DecorGood p e δ x' γ) (hO : SeedM.Good (ta j x')) (hH : Holds (pr x j) (e.seed (!j)))
    (hX : N7_4Fin.Line (lineAt p j h)) (hT : Touch (lineAt p j h) (seedCurve p.q (movingWord p j) (zM e j x) 0 h)) {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1)
    (hoff : Disjoint ((lineAt p j h).part 0 a).trace (edgeOf (lensM e j x) (obs e δ x' γ))) :
    Arrives (obs e δ x' γ) (lensM e j x) (!j) (((lineAt p j h).part a 1).through (edgeOf (lensM e j x) (obs e δ x' γ))) := by
  obtain ⟨-, hS, hj, -, htr, haux, -⟩ := W
  obtain ⟨hal, hinc⟩ := lens_inc hO hj hH
  have ho : orderedLifts (heldLift (pr x j)) (relativeLift (heldLift (pr x j)) (pr x' (!j))) (pr x j, pr x' (!j)) := by
    have := hO
    rw [← hj]; exact this
  have hlk := look_cont hal hinc
  have hcr := (N77_5Second.triple_of ho).2.2.2.2.2.2.2.1 _ hinc
  obtain ⟨s, t, h0, hst, h1, hXm⟩ := piece_look ho.2.1 hinc.1 hcr htr hX.sub
  have L := lands_of (j := !j) hS.1 hG
  refine arrives_line hG.1 L hlk hX.sub hX.alive h0 hst h1 hXm (q := (aux e x' γ (!j)).finish) ?_ rfl ha hoff
  -- the end of the auxiliary is a point of the piece
  set L₀ := (seedCurve p.q (movingWord p j) (zM e j x) 0 h).through (lineAt p j h).trace with hL₀
  have hpt : ∀ q ∈ L₀.trace, atInfinity (lensM e j x).project q = look (lensM e j x) q ∧ q ∈ closure half := fun q hq => by
    have h2 : q ∈ closure half ∧ q ≠ pt 0 ∧ q ≠ pole := by
      rcases hT.bef q hq with h3 | h3
      · rw [h3]; exact ⟨hX.sub hT.mem, hT.ne, hT.fin⟩
      · obtain ⟨z, hz, rfl⟩ := h3
        exact ⟨subset_closure ⟨z, hz, rfl⟩, fun h4 => by have : z = 0 := OnePoint.coe_injective h4
                                                         rw [this] at hz; exact lt_irrefl (0:ℝ) hz, OnePoint.coe_ne_infty _⟩
    exact ⟨proj_look hal (N77_5Second.line_translate hal 1) hinc h2.1 h2.2.1 h2.2.2, h2.1⟩
  have e1 : aux e x' γ (!j) = L₀.map (look (lensM e j x)) := by
    rw [haux]; exact N60_4Fin.map_congr fun q hq => (hpt q hq).1
  obtain ⟨φ, -, -, g3, -, g5, -⟩ := N78_MxpB.ThroughMap.map_clock (hlk.mono fun q hq => (hpt q hq).2 : ContinuousOn (look (lensM e j x)) L₀.trace)
  have e2 := g5 1 ⟨zero_le_one, le_rfl⟩
  rw [g3, ← e1] at e2
  exact ⟨_, hT.mem, e2.symm⟩

/-- **The rest after the stop.** -/
theorem rest_part {S : Stop} (hS : S.good) {E : Set Sph} {X : Curve} (hX : X.run 0 = pt 0) (ha : S.alive E X) :
    ∃ a ∈ Icc (0:ℝ) 1, S.rest X = X.part a 1 ∧ Disjoint (X.part 0 a).trace E := by
  cases S with
  | none =>
    refine ⟨0, ⟨le_rfl, zero_le_one⟩, (N60_4Fin.part_all X).symm, ?_⟩
    rw [N15_1.trace_part X le_rfl le_rfl zero_le_one, Icc_self, image_singleton, disjoint_singleton_left, hX]
    exact ha
  | some S =>
    obtain ⟨t, ht, e⟩ := (hS.1.2.2 X ha.1.1).1
    obtain ⟨s, hs, e1, e2⟩ : ∃ s ∈ unitInterval, X.part 0 s = S.cut X ∧ X.part s 1 = S.tail X :=
      Classical.epsilon_spec (p := fun c => ∃ t ∈ unitInterval, X.part 0 t = S.cut X ∧ X.part t 1 = c) ⟨_, t, ht, e, rfl⟩
    exact ⟨s, hs, e2.symm, by rw [e1]; exact ha.2.1⟩

/-- **The cut of the trial with the held crossing.** -/
theorem wit_cross (hS : Succeeds e δ u D x γ) : (wOf e δ u D j x γ).1.marked ∧ (wOf e δ u D j x γ).1.outer = obs e δ x γ ∧
    (∃ B, (wOf e δ u D j x γ).1.ordered (if !j then ((wOf e δ u D j x γ).2, B) else (B, (wOf e δ u D j x γ).2))) ∧
      (wOf e δ u D j x γ).2.finish ∈ (wOf e δ u D j x γ).1.receive (! !j) := by
  obtain ⟨-, -, ⟨-, -, hI, -, -⟩, -⟩ := id hS
  have h1 : cutProp (obs e δ x γ) x (u - (cutLevel u D (obs e δ x γ) : ℝ)) (cut (obs e δ x γ) x (u - (cutLevel u D (obs e δ x γ) : ℝ))) :=
    Classical.epsilon_spec hI
  set I := cut (obs e δ x γ) x (u - (cutLevel u D (obs e δ x γ) : ℝ)) with hIdef
  have h2 : crossProp I x (Classical.epsilon (crossProp I x)) := Classical.epsilon_spec h1.2.2.2.2.2.2
  have h3 : wOf e δ u D j x γ = (I, pr (Classical.epsilon (crossProp I x)) j) := by
    show cxW j (trialMap e δ u D x γ 0) = _
    unfold trialMap
    rw [dite_eq_left hS]
    rfl
  rw [h3]
  refine ⟨h1.2.2.2.1, h1.1, ?_, ?_⟩
  · cases j
    · exact ⟨_, h2.1.1⟩
    · exact ⟨_, h2.1.1⟩
  · cases j
    · exact h2.1.2.1
    · exact h2.1.2.2

/-- **`LandStep` for the fields with `Touch`.** -/
theorem landT (p : PairParameters) (P : Measure DirectedPair) (hp : p.good) (hP : OrderedResampling p P) (δ : Decor) (ht : TrueData p P δ) (e : Exp) (j : Bool) :
    ∃ G : Set (DirectedPair × (Ray × Ray)), Conull p P e G ∧ ∀ (u D : ℝ) (x : DirectedPair), SameLens e j (pr x j) → ∀ S : Stop, S.good →
      ∀ᵐ h ∂(movingWord p j).field p.q, Touch (lineAt p j h) (seedCurve p.q (movingWord p j) (zM e j x) 0 h) → ∀ x' γ, Witness p e δ u D j G x h x' γ →
        let w := wOf e δ u D j x' γ
        let E := edgeOf (lensM e j x) (obs e δ x' γ)
        S.alive E (lineAt p j h) → TipFits (lensM e j x) w.1.stub S (lineAt p j h) →
          Arrives (obs e δ x' γ) (lensM e j x) (!j) ((S.rest (lineAt p j h)).through E) ∧
            ∀ D₀ ∈ w.1.disks w.2 (!j), (closure D₀.U ∩ w.1.oneEdge).Nonempty → ∀ v, w.1.terminalWord p (!j) w.2 D₀ v →
              ∀ (T : Set ℂ) (tip : Sph) (F : SphereMap), ChamberFits (lensM e j x) w.1 D₀ T E tip F →
                ∀ᵐ c ∂chordal p.q v, Arrives (obs e δ x' γ) (lensM e j x) (!j) ((c.map F).through E) →
                  ((c.map D₀.chart).through w.1.oneEdge).finish ∈ w.1.receive (!j) := by
  have hq : ordinary p.q := ⟨hp.1.1, hp.1.2.le⟩
  have : IsProbabilityMeasure P := hP.1
  refine ⟨{q | (Base e q.1 q.2 → DecorGood p e δ q.1 q.2) ∧ SeedM.Good (ta j q.1)}, fun S => ?_, fun u D x hs S hS => ?_⟩
  · have h1 := goodOn_of_pieces p P hp hP δ ht P rfl e S
    have h2 : ∀ᵐ ω ∂S.μ, SeedM.Good (ta j (S.X ω)) := ae_of_ae_map S.hX (by rw [S.law]; exact N78_Muf.good_ta hP j)
    filter_upwards [h1, h2] with ω a b
    exact ⟨a, b⟩
  · have hw := N78_Mst.moving_ready p hp j
    filter_upwards [N7_4Fin.ae_line hq hw] with h hX hT x' γ W
    have hSc := W.2.1
    have hG : DecorGood p e δ x' γ := W.1.1 hSc.1
    have hO : SeedM.Good (ta j x') := W.1.2
    intro w E ha _
    refine ⟨?_, fun D₀ hD hl v hv T tip F hF => ?_⟩
    · obtain ⟨a, h1, h2, h3⟩ := rest_part hS hX.zero ha
      rw [h2]
      exact wit_arrives W hG hO hs.1 hX hT h1 h3
    · obtain ⟨c1, c2, ⟨B, c3⟩, c4⟩ := wit_cross (j := j) hSc
      obtain ⟨hal, hinc⟩ := lens_inc hO W.2.2.1 hs.1
      filter_upwards [N7_4Fin.ae_line' hq hv.1] with c hc hA
      exact land_read (p := p) c1 (c2 ▸ hG.2.1) c3 c4 hD hl (look_cont hal hinc) hF hc.zero hc.sub (c2 ▸ hA)

theorem point_mem (hs : SameLens e j (pr x j)) : zM e j x ∈ H := by
  have h3 : ∃ l, gapLensProp (heldLift (pr x j)) (liftSeed (heldLift (pr x j)) (e.seed (!j))) l := (Classical.epsilon_spec hs.1).2
  have h4 : gapLensProp (heldLift (pr x j)) (liftSeed (heldLift (pr x j)) (e.seed (!j))) (lensM e j x) := Classical.epsilon_spec h3
  exact (Classical.epsilon_spec h4.2.2.2).1

/-- Before its end the seed line is in the open half plane. -/
theorem seed_open {q : ℝ} {w : Word} {z : ℂ} (hq : flowing q) (hz : z ∈ H) : ∀ᵐ h ∂w.field q, ∀ v ∈ Ico (0:ℝ) 1, (seedCurve q w z 0 h).run v ∈ half := by
  have hW := N62_2Fin.ae_wlk (θ := 0) hq (N7_1H.stepsOf_valid q w) hz
  rw [N43_2Fin.law_stepsOf w] at hW
  filter_upwards [hW] with h ⟨p, h1⟩ v hv
  rw [show seedCurve q w z 0 h = halfPath q 0 (N7_1H.stepsOf q w) z h from congrFun (N78_Mpk.seedCurve_eq hz) h]
  rcases hv.1.eq_or_lt with h2 | h2
  · rw [← h2]; exact (congrArg (· ∈ half) h1.start).mpr ⟨z, hz, rfl⟩
  · exact h1.open_sub ⟨v, ⟨h2, hv.2⟩, rfl⟩

/-- The seed line which merges with the boundary line. -/
theorem touch_merged {X L : Curve} (hL : ∀ v ∈ Ico (0:ℝ) 1, L.run v ∈ half) (h : Merged X L) : Touch X L := by
  obtain ⟨t, ht, -, h2⟩ := h
  have ht' := Ico_subset_Icc_self ht
  have hm : L.run t ∈ X.trace := h2 ⟨t, ⟨le_rfl, ht.2.le⟩, rfl⟩
  have hT := N4_1.firstTime_mem L X.trace
  have h1 : L.firstTime X.trace < 1 := (N4_1.firstTime_le ht' hm).trans_lt ht.2
  have ef : (L.through X.trace).finish = L.run (L.firstTime X.trace) := N79_1RulPst.through_finish _ _
  have hin : (L.through X.trace).finish ∈ half := ef ▸ hL _ ⟨hT.1, h1⟩
  obtain ⟨z, hz, ez⟩ := id hin
  refine ⟨?_, ?_, ?_, fun q hq => Or.inr ?_⟩
  · rw [ef]; exact N4_6ClosedHit.first_hits (N9_8.isClosed_trace _) (not_disjoint_iff.2 ⟨_, ⟨t, ht', rfl⟩, hm⟩)
  · rw [← ez]
    intro h4
    have h5 : z = 0 := OnePoint.coe_injective h4
    rw [h5] at hz; exact lt_irrefl (0:ℝ) hz
  · rw [← ez]; exact OnePoint.coe_ne_infty _
  · rw [N6_3Fin.trace_through] at hq
    obtain ⟨v, hv, rfl⟩ := hq
    exact hL v ⟨hv.1, hv.2.trans_lt h1⟩

/-- **`LandStepM`** (N78_MyvTxt). -/
theorem landStepM : N78_Myv.LandStepM := fun p P hp hP u _ δ _ _ ht e D j => by
  obtain ⟨G, h1, h2⟩ := landT p P hp hP δ ht e j
  refine ⟨G, h1, .of_forall fun x hs S hS => ?_⟩
  filter_upwards [h2 u D x hs S hS, seed_open (w := movingWord p j) hp.1 (point_mem hs)] with h a b x' γ W
  exact a (touch_merged b W.2) x' γ W.1

end IGBlueprint.Lib.N78_Mza

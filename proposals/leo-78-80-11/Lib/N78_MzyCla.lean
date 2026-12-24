import IGBlueprint.Lib.N78_MzyLns
import IGBlueprint.Lib.N78_MzyRay
import IGBlueprint.Lib.N78_MzeEdg
import IGBlueprint.Lib.N78_MyzEnt
import IGBlueprint.Lib.N78_MzaLin

/-!
# Node 78.1, `TrialBackStep`: the landing clause of `Base`

`wall_side`: `look l` of the two half lines is on the two lines of the lens. **`lands_clause`**: an auxiliary whose ray has `Ends` and whose end is on its path, not on the other path, lands
at a real point of the side which `landsAt` asks for.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mzy
open IGBlueprint IGBlueprint.Lib IGBlueprint.E3
open IGBlueprint.Lib.N78_Mxy (look)
open IGBlueprint.Lib.N78_Mze (junk ofFun_junk bank_time)
open IGBlueprint.Lib.N77_5Second (Span pl)
open IGBlueprint.Lib.N77_5FinFst.Len (ex)

attribute [-instance] IGBlueprint.curveTopology

local notation "I" => unitInterval

/-- The two half lines are read on the two lines of the lens, the point 0 on both. -/
theorem wall_side {a c : Passage} {A C : Curve} (ha : a.lifts A) (hc : c.lifts C) {l : Lens} (hl : l.incident a c) :
    (∀ y : ℝ, 0 < y → look l (realPt y) ∈ A.trace) ∧ (∀ y : ℝ, y < 0 → look l (realPt y) ∈ C.trace) ∧ look l (pt 0) ∈ A.trace ∧ look l (pt 0) ∈ C.trace := by
  obtain ⟨hv, -, w1, w2, w3, w4⟩ := hl
  obtain ⟨s, t, S⟩ := N77_5Second.exists_span hv ha.1 w1
  obtain ⟨s', t', S'⟩ := N77_5Second.exists_span hv hc.1 w2
  have h0 : look l (pt 0) = ex a s ∧ look l (pt 0) = ex c s' := by
    rw [N78_Myw.look_of N78_Myw.zero_half]
    exact ⟨by rw [show l.chart (pt 0) = _ from S.entry], by rw [show l.chart (pt 0) = _ from S'.entry]⟩
  refine ⟨fun y hy => ?_, fun y hy => ?_, ?_, ?_⟩
  · obtain ⟨θ, -, hθ⟩ := bank_time hv ha.1 S .right w3
    rw [N78_Mxi.lifts_trace ha]
    obtain ⟨h1, h2⟩ := hθ (Real.log y)
    rw [show Side.sign .right = 1 from rfl, one_mul, Real.exp_log hy] at h2
    exact ⟨_, ⟨S.s0.1.trans h1.1.le, h1.2.le.trans S.t1.2⟩, h2.symm⟩
  · obtain ⟨θ, -, hθ⟩ := bank_time hv hc.1 S' .left w4
    rw [N78_Mxi.lifts_trace hc]
    obtain ⟨h1, h2⟩ := hθ (Real.log (-y))
    rw [show Side.sign .left = -1 from rfl, neg_one_mul, Real.exp_log (neg_pos.2 hy), neg_neg] at h2
    exact ⟨_, ⟨S'.s0.1.trans h1.1.le, h1.2.le.trans S'.t1.2⟩, h2.symm⟩
  · rw [h0.1, N78_Mxi.lifts_trace ha]; exact ⟨s, S.s0, rfl⟩
  · rw [h0.2, N78_Mxi.lifts_trace hc]; exact ⟨s', S'.s0, rfl⟩

/-- A curve of the half plane from an inner point, moved by `l.project`: if this is a continuous curve which misses the pole, then at the end the map is `look l` or the end is `0`, and then
`look l` has the same value. -/
theorem end_look {a c : Passage} (ha : a.line) (hc : c.line) {l : Lens} (hl : l.incident a c) (hlk : ContinuousOn (look l) (closure half)) {X : Curve} (hX : X.trace ⊆ closure half)
    (h0 : X.run 0 ∈ half) (hco : ContinuousOn (atInfinity l.project ∘ X.run) I) (hp : ∀ t ∈ I, atInfinity l.project (X.run t) ≠ pole) :
    X.run 1 ≠ pole ∧ atInfinity l.project (X.run 1) = look l (X.run 1) := by
  have m1 : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  have np : ∀ t ∈ I, X.run t ≠ pole := fun t ht h => hp t ht (by rw [h]; rfl)
  refine ⟨np 1 m1, ?_⟩
  by_cases h1 : X.run 1 = pt 0
  swap
  · exact N78_Mza.proj_look ha hc hl (hX ⟨1, m1, rfl⟩) h1 (np 1 m1)
  obtain ⟨t1, t2, t3⟩ := N78_Mwd.firstTime_spec (M := X) (p := pt 0) ⟨1, m1, h1⟩
  set τ := X.firstTime {pt 0}
  have hpos : 0 < τ := t1.1.lt_of_ne fun h => StrongMarkov.pt_zero_not_mem_half (by rw [← t2, ← h]; exact h0)
  have hsub : Icc 0 τ ⊆ I := Icc_subset_Icc_right t1.2
  have c1 : ContinuousOn (atInfinity l.project ∘ X.run) (Icc 0 τ) := hco.mono hsub
  have c2 : ContinuousOn (look l ∘ X.run) (Icc 0 τ) := hlk.comp (N17_2Window.continuous_run X).continuousOn fun t ht => hX ⟨t, hsub ht, rfl⟩
  have heq : EqOn (atInfinity l.project ∘ X.run) (look l ∘ X.run) (Ico 0 τ) := fun t ht => by
    have htI := hsub ⟨ht.1, ht.2.le⟩
    exact N78_Mza.proj_look ha hc hl (hX ⟨t, htI, rfl⟩) (fun h => not_le.2 ht.2 (t3 t htI h)) (np t htI)
  have h2 := heq.of_subset_closure c1 c2 Ico_subset_Icc_self (by rw [closure_Ico hpos.ne]) (show τ ∈ Icc 0 τ from ⟨hpos.le, le_rfl⟩)
  have h3 : atInfinity l.project (X.run τ) = look l (X.run τ) := h2
  rw [h1, ← t2]; exact h3

theorem look_cont2 {a c : Passage} (ha : a.line) (hc : c.line) {l : Lens} (hl : l.incident a c) : ContinuousOn (look l) (closure half) := by
  have h1 : ContinuousOn (fun y => expPacked (l.chart y)) (closure half) :=
    N53_2Fin.exp_cont.comp hl.1.2.2.1 fun y hy => N78_SlnFin.closure_room_Pts ha hc hl (hl.1.2.2.2.1.mapsTo hy)
  exact h1.congr fun y hy => ite_eq_left hy

/-- The limit path starts at the seed. -/
theorem start_of_good {γ : Ray} (h : γ ∈ RayW.Good) {u : ℂ} (hu : u.im = 1) : (Ray.limitPath hWin u γ).start = pt u := by
  obtain ⟨c, h1, -, e⟩ := RayW.limit_of_good h hu
  have h2 : ∀ i, (RayW.pre γ i).start = pt 0 := fun i => by
    unfold RayW.pre N22_1.prefixRead
    rw [N4_3Rep.start_ofRaw, RayW.raw_apply (h.1 i)]
    simp [N22_1.prefixFun]
  have h3 : c.start = pt 0 := by
    refine tendsto_nhds_unique ((N4_3Start.continuous_start.tendsto c).comp h1) ?_
    rw [show Curve.start ∘ RayW.pre γ = fun _ => pt 0 from funext h2]
    exact tendsto_const_nhds
  rw [e, N6_3Fin.map_start_of (RayW.translate_cont' u), h3, RayW.translate_pt, zero_add]

/-- **The landing clause.** -/
theorem lands_clause {e : Exp} {y : DirectedPair} {γ : Ray × Ray} {i : Bool} (h0 : orderedLifts (liftA y) (liftB y) y) (hl : ∃ l, lensProp e y i l)
    (hr : rayOf γ i ∈ RayW.Good ∧ Ends (chartSeed e y i) (rayOf γ i)) (hju : junk.finish ∉ (pr y i).trace ∨ junk.finish = pt 0 ∨ junk.finish = pole)
    (hz : pt 0 ∈ (pr y (!i)).trace) (hin : (aux e y γ i).finish ∈ (pr y i).trace) (hout : (aux e y γ i).finish ∉ (pr y (!i)).trace) (hp : pole ∉ (aux e y γ i).trace) :
    ∃ t, landsAt e y i (rayOf γ i) t ∧ (aux e y γ i).finish = pt ((lensOf e y i).project (t : ℂ)) := by
  have hs := E3.seed_height hl
  have hlP : lensProp e y i (lensOf e y i) := Classical.epsilon_spec hl
  set l := lensOf e y i with hldef
  set X := Ray.limitPath hWin (chartSeed e y i) (rayOf γ i) with hXdef
  have ha : aux e y γ i = Curve.ofFun (atInfinity l.project ∘ X.run) := rfl
  have hX : X.trace ⊆ closure half := RayW.trace_of_good hr.1 hs
  have hfp : (aux e y γ i).finish ≠ pole := fun h => hp (h ▸ ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩)
  have hf0 : (aux e y γ i).finish ≠ pt 0 := fun h => hout (h ▸ hz)
  have hco : ContinuousOn (atInfinity l.project ∘ X.run) I := by
    by_contra hn
    have h1 := ofFun_junk hn
    rw [← ha] at h1
    rw [h1] at hin hfp hf0
    rcases hju with h | h | h
    exacts [h hin, hf0 h, hfp h]
  have htr : ∀ t ∈ I, atInfinity l.project (X.run t) ∈ (aux e y γ i).trace := fun t ht => by
    rw [ha, N5_2.trace_ofFun hco]; exact ⟨t, ht, rfl⟩
  have hfin : (aux e y γ i).finish = atInfinity l.project (X.run 1) := by
    rw [ha]
    show (Curve.ofRaw _).finish = _
    rw [N4_3Rep.finish_ofRaw]
    exact N1_2.ofFun_spec hco 1
  obtain ⟨⟨k, hinc⟩, -, -⟩ := hlP
  have A1 : ∀ m, ((liftA y).translate m).lifts y.1 := fun m => N78_Mxl.lifts_translate h0.1 m
  have B1 : ∀ m, ((liftB y).translate m).lifts y.2 := fun m => N78_Mxl.lifts_translate h0.2.1 m
  have hst : X.run 0 ∈ half := by
    rw [show X.run 0 = pt (chartSeed e y i) from start_of_good hr.1 hs]
    exact ⟨_, by show 0 < (chartSeed e y i).im; rw [hs]; exact one_pos, rfl⟩
  -- the clause for the two lines of the lens
  have main : ∀ {a c : Passage} {A C : Curve}, a.lifts A → c.lifts C → l.incident a c → (if e.side i ≠ i then A = pr y i ∧ C = pr y (!i) else A = pr y (!i) ∧ C = pr y i) →
      ∃ t, landsAt e y i (rayOf γ i) t ∧ (aux e y γ i).finish = pt (l.project (t : ℂ)) := fun {a c A C} la lc hi hAC => by
    have hlk : ContinuousOn (look l) (closure half) := look_cont2 la.1 lc.1 hi
    obtain ⟨n1, n2⟩ := end_look la.1 lc.1 hi hlk hX hst hco fun t ht h => hp (h ▸ htr t ht)
    obtain ⟨w1, w2, w3, w4⟩ := wall_side la lc hi
    rcases bd_iff.1 hr.2.1 with h1 | ⟨t, h1⟩
    · exact absurd h1 n1
    have h1' : X.run 1 = realPt t := h1
    have h2 : (aux e y γ i).finish = look l (realPt t) := by rw [hfin, n2, h1']
    refine ⟨t, ⟨?_, ?_⟩, by rw [hfin, h1']; rfl⟩
    · rcases lt_trichotomy t 0 with ht | ht | ht
      · have h3 := w2 t ht
        rw [← h2] at h3
        split_ifs at hAC ⊢ with hc
        · rw [hAC.2] at h3; exact absurd h3 hout
        · exact ht
      · rw [ht, show realPt 0 = pt 0 from N78_Myp.zero_eq.symm] at h2
        rw [← h2] at w3 w4
        split_ifs at hAC with hc
        · rw [hAC.2] at w4; exact absurd w4 hout
        · rw [hAC.1] at w3; exact absurd w3 hout
      · have h3 := w1 t ht
        rw [← h2] at h3
        split_ifs at hAC ⊢ with hc
        · exact ht
        · rw [hAC.1] at h3; exact absurd h3 hout
    · have h3 := hr.2.2
      rw [show (Ray.limitPath hWin (chartSeed e y i) (rayOf γ i)).finish = realPt t from h1] at h3
      exact h3
  cases hsd : e.side i
  · rw [hsd, ite_eq_right (by simp)] at hinc
    refine main (B1 _) (A1 _) hinc ?_
    cases i <;> simp [hsd, pr]
  · rw [hsd, ite_eq_left rfl] at hinc
    refine main (A1 _) (B1 _) hinc ?_
    cases i <;> simp [hsd, pr]

end IGBlueprint.Lib.N78_Mzy

import IGBlueprint.Lib.N47_3FinHat
import IGBlueprint.Lib.N47_3FinLeg

/-!
# Node 47.3, `ContStep`: the times at which the letters change

`stg`: the first stage at which the letter `j` is reached. `Aimed`: the tests of the plan are the first visits of closed sets. `Prg.legs`: the path of a plan
with the times of its letters is a `Legs`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N47_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N47_2Fin (runOf)
open IGBlueprint.Lib.N62_8Fin (Sample)

local notation "𝕀" => unitInterval

variable {k : ℝ} {C : Set Sample} {b : Steps} {r : ℝ} {v : BoundaryPlan} {c : Outward} {ω : HField} {j m n N : ℕ} {i : BoundaryTurn}
  {τ τ' : ℝ} {aim : ℕ → Set Sph}

/-! ### The first stage of a letter -/

/-- The first stage at which the letter `j` is reached, or the path is complete. -/
def stg (k : ℝ) (v : BoundaryPlan) (c : Outward) (j : ℕ) : ℕ := sInf {n | j ≤ (runOf k v c n).index ∨ (runOf k v c n).state.done = true}

theorem stg_mem (hN : (runOf k v c N).ended v) (hj : j ≤ v.length) :
    N ∈ {n | j ≤ (runOf k v c n).index ∨ (runOf k v c n).state.done = true} := hN.symm.imp (fun h => hj.trans h) id

theorem stg_spec (hN : (runOf k v c N).ended v) (hj : j ≤ v.length) :
    j ≤ (runOf k v c (stg k v c j)).index ∨ (runOf k v c (stg k v c j)).state.done = true := Nat.sInf_mem ⟨N, stg_mem hN hj⟩

theorem stg_le (hN : (runOf k v c N).ended v) (hj : j ≤ v.length) : stg k v c j ≤ N := Nat.sInf_le (stg_mem hN hj)

theorem stg_lt (h : n < stg k v c j) : (runOf k v c n).index < j ∧ (runOf k v c n).state.done = false := by
  have h1 := Nat.notMem_of_lt_sInf h
  rw [mem_ofPred_eq, not_or] at h1
  exact ⟨not_le.1 h1.1, by simpa using h1.2⟩

theorem stg_zero : stg k v c 0 = 0 := Nat.eq_zero_of_le_zero (Nat.sInf_le (Or.inl (Nat.zero_le _)))

theorem stg_mono (hN : (runOf k v c N).ended v) (hj : n ≤ v.length) (h : m ≤ n) : stg k v c m ≤ stg k v c n := by
  refine Nat.sInf_le ?_
  exact (stg_spec hN hj).imp (fun h1 => h.trans h1) id

theorem stg_idx (hN : (runOf k v c N).ended v) (hj : j ≤ v.length) (hd : (runOf k v c (stg k v c j)).state.done = false) :
    (runOf k v c (stg k v c j)).index = j := by
  have h1 : j ≤ (runOf k v c (stg k v c j)).index := (stg_spec hN hj).resolve_right fun h => by rw [hd] at h; exact Bool.noConfusion h
  refine le_antisymm ?_ h1
  rcases Nat.eq_zero_or_pos (stg k v c j) with h | h
  · rw [h]; exact Nat.zero_le _
  · obtain ⟨n, hn⟩ : ∃ n, stg k v c j = n + 1 := ⟨stg k v c j - 1, by omega⟩
    have h2 := (stg_lt (k := k) (v := v) (c := c) (j := j) (n := n) (by omega)).1
    rw [hn, Run.succ_eq]
    exact index_step.2.trans h2

/-! ### The tests -/

/-- The tests of the turn `i` at the stage `x` are the first visits of `A`. -/
structure Aim (k r : ℝ) (c x : Outward) (i : BoundaryTurn) (A : Set Sph) : Prop where
  flow : x.state.runs k i.θ → ∀ t : ℝ≥0, i.test x.log (x.state.strand k i.θ) ≤ t ↔
    ∃ s ≤ t, emb r c (x.state.chart (pt ((x.state.strand k i.θ).η s))) ∈ A
  walk : ∀ s : Side, ∀ t : ℝ≥0, i.walk x.log s ≤ t ↔ ∃ s' ≤ t, emb r c (x.state.chart (realPt (s.sign * s'))) ∈ A

/-- The tests of the plan are the first visits of the sets `aim j`. -/
def Aimed (k r : ℝ) (v : BoundaryPlan) (c : Outward) (aim : ℕ → Set Sph) : Prop :=
  ∀ n i, (runOf k v c n).state.done = false → v[(runOf k v c n).index]? = some i → Aim k r c (runOf k v c n) i (aim (runOf k v c n).index)

/-- One stage of the path: `Z` in the chart of the stage is what is new, and its points before the end are not in `A`. If the letter is used up by the
stage, then the end is in `A`. -/
structure Piece (k r : ℝ) (c x y : Outward) (A : Set Sph) (Z : Set Sph) : Prop where
  zero : pt 0 ∈ Z
  trace : y.state.past.trace = x.state.past.trace ∪ x.state.chart '' Z
  miss : ∀ p ∈ Z, emb r c (x.state.chart p) ∉ A ∨ x.state.chart p = y.state.past.finish
  hit : y.state.done = false → x.index < y.index → emb r c y.state.past.finish ∈ A

theorem top_pt {X : Stage} {w : Word} (hX : Reg w X) (hl : X.life = ⊤) {p : Sph} (hp : p ∈ X.path.trace) : p = pole ∨ ∃ s : ℝ≥0, p = pt (X.η s) := by
  rw [N9_2Path.trace_path hX.gen] at hp
  obtain ⟨u, -, rfl⟩ := hp
  unfold Stage.fromTime
  split_ifs
  · exact Or.inr ⟨_, rfl⟩
  · unfold Stage.endPoint
    rw [ite_eq_left hl]; exact Or.inl rfl

variable (h : Prg k C b r v c ω)
include h

theorem Prg.piece_flow (hd : (runOf k v c n).state.done = false) (hidx : v[(runOf k v c n).index]? = some i) (hr : (runOf k v c n).state.runs k i.θ)
    {A : Set Sph} (hA : Aim k r c (runOf k v c n) i A) : ∃ Z, Piece k r c (runOf k v c n) (runOf k v c (n + 1)) A Z := by
  have hSt := h.st (n + 1)
  have hfit := ((h.st n).live hd).1
  have hs := (h.launch n i hidx hr).ok
  have hi : i ∈ v := List.mem_of_getElem? hidx
  have he : ¬ (runOf k v c n).ended v := by
    rintro (h | h)
    · rw [hd] at h; exact Bool.noConfusion h
    · rw [List.getElem?_eq_none h] at hidx; exact absurd hidx (by simp)
  have hstep : runOf k v c (n + 1) = (runOf k v c n).flow k i := by rw [Run.succ_eq, step_flow he hidx hr]
  have hAm := hA.flow hr
  set x := runOf k v c n with hx
  set X := x.state.strand k i.θ with hX
  have e2 : ftime x k i ≤ X.life := min_le_right _ _
  have e3 : ftime x k i ≤ i.test x.log X := min_le_left _ _
  have hpoint : ∀ s : ℝ≥0, (s : ℝ≥0∞) < ftime x k i → emb r c (x.state.chart (pt (X.η s))) ∉ A := fun s h1 h2 =>
    absurd ((hAm s).2 ⟨s, le_rfl, h2⟩) (not_le.2 (h1.trans_le e3))
  rcases lt_or_eq_of_le (le_top : ftime x k i ≤ ⊤) with ht | ht
  · have hT : ((ftime x k i).toNNReal : ℝ≥0∞) = ftime x k i := ENNReal.coe_toNNReal ht.ne
    have ht' : ((ftime x k i).toNNReal : ℝ≥0∞) ≤ X.life := hT.trans_le e2
    have hm := N7_3Fin.map_facts (seg_sub hs.reg ht') hfit.geo.cont
    have hfin : (runOf k v c (n + 1)).state.past.finish = x.state.chart (pt (X.η (ftime x k i).toNNReal)) := by
      rw [hstep, flow_fin ht]
      show (x.state.past.join ((X.segment _).map x.state.chart)).finish = _
      rw [N42_1Fin.finish_join (by rw [hm.1, seg_start hs.reg, hfit.geo.tip]), hm.2.1, N40_1Fin.seg_finish hs.reg]
    refine ⟨(X.segment (ftime x k i).toNNReal).trace, seg_start hs.reg ▸ N7_3Fin.start_mem _, ?_, fun p hp => ?_, fun hd' hlt => ?_⟩
    · rw [hstep, flow_fin ht]
      exact (flow_fit h.hk h.ang hfit hi hs ht').2
    · obtain ⟨s, hs', rfl⟩ := segment_pt hs.reg _ hp
      rcases hs'.eq_or_lt with e | e
      · exact Or.inr (by rw [hfin, e])
      · exact Or.inl (hpoint s (hT ▸ ENNReal.coe_lt_coe.2 e))
    · have h1 : i.test x.log X ≤ X.life := by
        by_contra hn
        rw [hstep, flow_fin ht] at hlt
        dsimp only at hlt
        rw [ite_eq_right hn] at hlt
        exact lt_irrefl _ hlt
      have h2 : i.test x.log X = ftime x k i := (min_eq_left h1).symm
      obtain ⟨s, hs', h3⟩ := (hAm (ftime x k i).toNNReal).1 (by rw [hT]; exact h2.le)
      have h4 : s = (ftime x k i).toNNReal := by
        refine le_antisymm hs' (ENNReal.coe_le_coe.1 ?_)
        rw [hT, ← h2]
        exact (hAm s).2 ⟨s, le_rfl, h3⟩
      rw [hfin, ← h4]
      exact h3
  · have hl : X.life = ⊤ := top_le_iff.1 (ht ▸ e2)
    have hdone : (runOf k v c (n + 1)).state.done = true := by rw [hstep, flow_top ht]
    refine ⟨X.path.trace, ?_, ?_, fun p hp => ?_, fun hd' => by rw [hdone] at hd'; exact absurd hd' (by simp)⟩
    · rw [← (hs.reg.path_facts hs.pos hl).1]; exact N7_3Fin.start_mem _
    · rw [hstep, flow_top ht]
      exact (flow_path h.hk hfit hi hs hl).2.2
    · rcases top_pt hs.reg hl hp with rfl | ⟨s, rfl⟩
      · right; rw [hSt.dead hdone, hfit.geo.inf]
      · exact Or.inl (hpoint s (ht ▸ ENNReal.coe_lt_top))

theorem Prg.piece_walk (hd : (runOf k v c n).state.done = false) (hidx : v[(runOf k v c n).index]? = some i) (hr : ¬ (runOf k v c n).state.runs k i.θ)
    {A : Set Sph} (hA : Aim k r c (runOf k v c n) i A) : ∃ Z, Piece k r c (runOf k v c n) (runOf k v c (n + 1)) A Z := by
  have hSt := h.st (n + 1)
  have hfit := ((h.st n).live hd).1
  have hi : i ∈ v := List.mem_of_getElem? hidx
  have he : ¬ (runOf k v c n).ended v := by
    rintro (h | h)
    · rw [hd] at h; exact Bool.noConfusion h
    · rw [List.getElem?_eq_none h] at hidx; exact absurd hidx (by simp)
  have hstep : runOf k v c (n + 1) = (runOf k v c n).goAlong k i := by rw [Run.succ_eq, step_walk he hidx hr]
  have hn : ¬ ((runOf k v c n).state.turn k i.θ).ready := fun h => hr ⟨hd, h⟩
  have hAm := hA.walk
  set x := runOf k v c n with hx
  have hcum := wside_dead (turnW_ordered hfit.ord _) hn
  have hAm := hAm (wside x k i)
  set s := wside x k i with hs
  have hss : ∀ z : ℝ, 0 ≤ s.sign * z → z = s.sign * ((s.sign * z).toNNReal : ℝ) := fun z hz => by
    rw [Real.coe_toNNReal _ hz, ← mul_assoc, N7_3Fin.sign_sq, one_mul]
  have e3 : wtime x k i ≤ i.walk x.log s := min_le_left _ _
  have hpoint : ∀ z : ℝ, 0 ≤ s.sign * z → ((s.sign * z).toNNReal : ℝ≥0∞) < wtime x k i → emb r c (x.state.chart (realPt z)) ∉ A := fun z hz h1 h2 => by
    rw [hss z hz] at h2
    exact absurd ((hAm _).2 ⟨_, le_rfl, h2⟩) (not_le.2 (h1.trans_le e3))
  rcases lt_or_eq_of_le (le_top : wtime x k i ≤ ⊤) with ht | ht
  · have hT : ((wtime x k i).toNNReal : ℝ≥0∞) = wtime x k i := ENNReal.coe_toNNReal ht.ne
    have hw : 0 ≤ s.sign * wend x k i := wend_nonneg
    have hwe : wend x k i = s.sign * ((wtime x k i).toNNReal : ℝ) := rfl
    have hsub : (linePiece 0 (wend x k i)).trace ⊆ closure half := by
      rw [linePiece_trace hw]; rintro _ ⟨z, -, rfl⟩; exact N6_4Fin.realPt_mem z
    have hm := N7_3Fin.map_facts hsub hfit.geo.cont
    have hfin : (runOf k v c (n + 1)).state.past.finish = x.state.chart (realPt (wend x k i)) := by
      rw [hstep, walk_fin ht]
      show (x.state.past.join ((linePiece 0 _).map x.state.chart)).finish = _
      rw [N42_1Fin.finish_join (by rw [hm.1, line_beg, hfit.geo.tip]), hm.2.1, line_fin]
    refine ⟨(linePiece 0 (wend x k i)).trace, line_beg (wend x k i) ▸ N7_3Fin.start_mem _, ?_, fun p hp => ?_, fun hd' hlt => ?_⟩
    · rw [hstep, walk_fin ht]
      exact (walk_fit h.hk h.ang hfit hi hcum wend_nonneg fun x hx hx' => wend_free hx hx').2
    · rw [linePiece_trace hw] at hp
      obtain ⟨z, ⟨h1, h2⟩, rfl⟩ := hp
      rcases h2.eq_or_lt with e | e
      · have : z = wend x k i := mul_left_cancel₀ (N7_3Fin.sign_ne s) e
        exact Or.inr (by rw [hfin, this])
      · refine Or.inl (hpoint z h1 ?_)
        rw [← hT, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, Real.coe_toNNReal _ h1]
        rwa [hwe, ← mul_assoc, N7_3Fin.sign_sq, one_mul] at e
    · have h1 : i.walk x.log s ≤ Outward.lengthToVertex (x.state.turn k i.θ) s := by
        by_contra hn
        rw [hstep, walk_fin ht] at hlt
        dsimp only at hlt
        rw [ite_eq_right hn] at hlt
        exact lt_irrefl _ hlt
      have h2 : i.walk x.log s = wtime x k i := (min_eq_left h1).symm
      obtain ⟨t, ht', h3⟩ := (hAm (wtime x k i).toNNReal).1 (by rw [hT]; exact h2.le)
      have h4 : t = (wtime x k i).toNNReal := by
        refine le_antisymm ht' (ENNReal.coe_le_coe.1 ?_)
        rw [hT, ← h2]
        exact (hAm t).2 ⟨t, le_rfl, h3⟩
      rw [hfin, hwe, ← h4]
      exact h3
  · have hdone : (runOf k v c (n + 1)).state.done = true := by rw [hstep, walk_top ht]
    refine ⟨(alongRay s).trace, ?_, ?_, fun p hp => ?_, fun hd' => by rw [hdone] at hd'; exact absurd hd' (by simp)⟩
    · rw [← N14_1.alongRay_start s]; exact N7_3Fin.start_mem _
    · rw [hstep, walk_top ht]
      exact (walk_ray h.hk hfit hi hcum fun z hz hz' => absurd (ht ▸ wtime_le hz hz') (not_le.2 ENNReal.ofReal_lt_top)).2.2
    · rw [N7_3Fin.alongRay_trace] at hp
      rcases hp with rfl | ⟨z, hz, rfl⟩
      · right; rw [hSt.dead hdone, hfit.geo.inf]
      · exact Or.inl (hpoint z hz (ht ▸ ENNReal.coe_lt_top))

/-- **One stage.** -/
theorem Prg.piece (hA : Aimed k r v c aim) (hd : (runOf k v c n).state.done = false) (hj : (runOf k v c n).index = j) (hjv : j < v.length) :
    ∃ Z, Piece k r c (runOf k v c n) (runOf k v c (n + 1)) (aim j) Z := by
  have hidx : v[(runOf k v c n).index]? = some v[j] := by rw [hj]; exact List.getElem?_eq_getElem hjv
  have hAm := hA n _ hd hidx
  rw [hj] at hAm
  by_cases hr : (runOf k v c n).state.runs k v[j].θ
  exacts [h.piece_flow hd hidx hr hAm, h.piece_walk hd hidx hr hAm]

end IGBlueprint.Lib.N47_3Fin

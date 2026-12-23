import IGBlueprint.Lib.N40_4FinPkn
import IGBlueprint.Lib.N40_4FinGrs
import IGBlueprint.Lib.N40_4FinQDet

/-!
# Node 40.4: the entry history is known from the ray after the entry, for almost all fields

`gap_known`: the statement for two good fields.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_4Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.StrictPlan (run)
open IGBlueprint.HeldRay (change)
open IGBlueprint.Lib.N22_1Fin (Good rayCode rayDecode rayDecode_rayCode StdAe RayPath)
open IGBlueprint.Lib.N42_4Fin (snc snc_valid snc_cases plan_ind stg Crs before_some crs_of not_end ck ck_lt)

variable {p : Seed} {u : StrictPlan} {h h' : PlaneField} {q : ℝ} {K : ℝ} {d d' : Walls} {l : Lens}

theorem agr_of_cod {v : StrictPlan} (hg : (run v p h).e ∈ Good) (hg' : (run v p h').e ∈ Good) (e : codL v p q h = codL v p q h') :
    Agr (run v p h).e (run v p h').e q := by
  have h1 : (run v p h).e.absolute q = (run v p h').e.absolute q := by
    rw [← rayDecode_rayCode (N22_1Fin.good_absolute hg q), ← rayDecode_rayCode (N22_1Fin.good_absolute hg' q)]
    exact congrArg rayDecode e
  intro t ht
  have e1 := congrFun (congrArg PlaneRay.U h1) t
  have e2 := congrFun (congrArg PlaneRay.X h1) t
  have e3 := congrFun (congrArg PlaneRay.η h1) t
  have hm : min q t = t := min_eq_right ht
  change (run v p h).e.U (min q t) = (run v p h').e.U (min q t) at e1
  change (run v p h).e.X (min q t) = (run v p h').e.X (min q t) at e2
  change (run v p h).e.η (min q t) = (run v p h').e.η (min q t) at e3
  rw [hm] at e1 e2 e3
  exact ⟨e1, e2, e3⟩

/-- The entry comes before the time `q`, and at most `N` changes come before it. -/
def Erl (N : ℕ) (q : ℝ) (b : Option (ℝ × ℤ × PlaneRay × Instructions × (ℝ → N40_2Rep.WL))) : Prop :=
  ∀ y, b = some y → y.1 < q ∧ y.2.2.2.1.length ≤ N

theorem next_gt {s : ℝ} {N : ℕ} {L : Instructions} (hs : L.Pairwise fun x y => x.2 < y.2) (hN : (L.filter fun i => decide (i.2 ≤ s)).length ≤ N) :
    ∀ x, L[N]? = some x → s < x.2 := by
  intro x hx
  by_contra hc
  have hc := not_lt.1 hc
  obtain ⟨hl, hx'⟩ := List.getElem?_eq_some_iff.1 hx
  have h1 : ((L.take (N + 1)).filter fun i => decide (i.2 ≤ s)) = L.take (N + 1) := by
    refine List.filter_eq_self.2 fun y hy => decide_eq_true ?_
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
    rw [List.length_take] at hj
    rw [List.getElem_take]
    rcases (show j ≤ N by omega).lt_or_eq with h2 | rfl
    · exact ((List.pairwise_iff_getElem.1 hs j N _ hl h2).trans_le (by rw [hx']; exact hc)).le
    · rw [hx']; exact hc
  have h2 := ((List.take_sublist (N + 1) L).filter fun i => decide (i.2 ≤ s)).length_le
  rw [h1, List.length_take] at h2
  omega

/-- **The entry history from the ray.** -/
theorem gap_known (hu : u.valid) (hv : l.valid) (N : Nic u p d l h) (N' : Nic u p d' l h') (M : Mf u p h) (M' : Mf u p h') {n : ℕ}
    (hA : codL (cut u n) p q h = codL (cut u n) p q h') (hE : Erl n q (beforeGap u p l h)) : beforeGap u p l h = beforeGap u p l h' := by
  by_cases hne : l.entry = pt (-1)
  · unfold beforeGap; simp only [hne, ite_true]
  have full : ∀ {g : PlaneField} {d : Walls}, Nic u p d l g → Btw u p d g ∧ l.crosses (line u p g).packedLine := fun hN => by
    have h1 := hN.btw u.changes.length
    have h2 := hN.crs u.changes.length
    rw [cut_full u le_rfl] at h1 h2
    exact ⟨h1, h2⟩
  have B := (full N).1
  have B' := (full N').1
  obtain ⟨S, S', C⟩ := crs_of hv B.hb (full N).2
  rcases C.entry_time with ⟨h1, -⟩ | ⟨s, -, h2⟩
  · exact absurd h1 hne
  have e1 := before_some B hne h2
  obtain ⟨hsq, hlen⟩ := hE _ e1
  have hN := next_gt (stg (p := p) (h := h) u hu).sorted (N := n) (s := s) hlen
  have hA := agr_of_cod (N.good n) (N'.good n) hA
  have hN' := next_after hu N.good N'.good hA hsq.le hN
  have A1 := cut_pre (p := p) (h := h) u hu n s hN
  have A2 := cut_pre (p := p) (h := h') u hu n s hN'
  have A := A1.trans ((hA.mono hsq.le).trans A2.symm)
  obtain ⟨o1, o2⟩ := obs_det hu N.good N'.good M M' A le_rfl
  have h3 : packed ((line u p h').pos s) = l.entry := by
    rw [← h2, B.pos, B'.pos, N29_1.tipLog_congr (A s le_rfl).1.symm]
    exact congrArg (insert 0) (image_congr fun t ht => (A t ht).2.2.symm)
  rw [e1, before_some B' hne h3, o1, o2]

end IGBlueprint.Lib.N40_4Fin

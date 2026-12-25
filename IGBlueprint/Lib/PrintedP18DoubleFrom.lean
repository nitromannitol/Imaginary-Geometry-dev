import IGBlueprint.Lib.PrintedP18Double
import IGBlueprint.Lib.PrintedP4UnionRuns
import IGBlueprint.Lib.PrintedP4FullTrace
import IGBlueprint.Lib.PrintedP4FullStart
import IGBlueprint.Lib.N27_5FinHRDet
import IGBlueprint.Lib.N27_1Q10All

/-!
# IG IV, Theorem 1.8, last sentence, at a tip on another line: the line is such a flow line

`rayDoubleFrom` proves `RayDoubleFrom`, the part (a) in the upper half plane: after its last stop,
as long as it stays off `∂D_N ∖ ηᵢ([0,tᵢ))`, the line itself is a flow line of the conditional
field from its tip in the sense of `FromDoubleRay`.

The one geometric fact is `Lines.fresh_rest`: a point which the line visits for the first time
after its last stop lies in the domain which is left. Such times are dense.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical NNReal ENNReal Real

namespace IGBlueprint.PrintedIV.P18

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin

namespace Lines

variable {p q N : ℕ} {Ω : Type} (S : Lines p q N Ω)

theorem isClosed_seen (j : Fin N) (ω : Ω) : IsClosed (S.seen j ω) := by
  unfold Lines.seen
  rcases S.ξ j with i | i
  · exact isClosed_closure
  · simp only [Sum.elim_inr]
    split_ifs
    exacts [isClosed_closure, isClosed_empty, isClosed_closure]

theorem isClosed_others (a : Fin p ⊕ Fin q) (ω : Ω) : IsClosed (S.others a ω) :=
  isClosed_iUnion_of_finite fun j => isClosed_iUnion_of_finite fun _ => S.isClosed_seen j ω

/-- What is drawn of the line `i` lies in the closure of its past up to the last stop. -/
theorem seen_subset_earlier {i : Fin q} {ω : Ω} {s : ℝ} (hs : S.rayStop i ω s) {j : Fin N}
    (hj : S.ξ j = .inr i) : S.seen j ω ⊆ (S.ray i ω).earlier s := by
  have hle := hs.2 j hj
  unfold Lines.seen
  rw [hj]
  simp only [Sum.elim_inr]
  split_ifs with h1 h2
  · rw [h1] at hle
    exact absurd (top_le_iff.1 hle) (EReal.coe_ne_top s)
  · exact empty_subset _
  · refine earlier_mono (a := S.ray i ω) ?_
    rw [← EReal.coe_le_coe_iff, EReal.coe_toReal h1 h2]
    exact hle

theorem all_subset {i : Fin q} {ω : Ω} {s : ℝ} (hs : S.rayStop i ω s) :
    S.all ω ⊆ S.others (.inr i) ω ∪ (S.ray i ω).earlier s := by
  refine iUnion_subset fun j x hx => ?_
  by_cases hj : S.ξ j = .inr i
  · exact Or.inr (S.seen_subset_earlier hs hj hx)
  · exact Or.inl (mem_iUnion₂.2 ⟨j, hj, hx⟩)

/-- **A new point lies in the domain which is left.** -/
theorem fresh_rest {i : Fin q} {ω : Ω} {s v : ℝ} (hs : S.rayStop i ω s) (hsv : s < v)
    (hH : (S.ray i ω).pos v ∈ H) (hoff : (S.ray i ω).pos v ∉ S.stopSet i ω s)
    (hv : (S.ray i ω).fresh v) : (S.ray i ω).pos v ∈ S.rest ω := by
  have hnew : (S.ray i ω).pos v ∉ (S.ray i ω).earlier s := N27_5FinHR.fresh_off hv hsv
  refine ⟨hH, fun hall => ?_⟩
  rcases S.all_subset hs hall with h | h
  · refine hoff ⟨h, ?_⟩
    rintro ⟨u, ⟨huI, hus⟩, hu⟩
    exact hnew (hu ▸ subset_closure ⟨u, ⟨huI, hus.le⟩, rfl⟩)
  · exact hnew h

/-- The line has points in the domain which is left in every time interval after its last stop. -/
theorem dense_rest {i : Fin q} {ω : Ω} {s t : ℝ} (hF : Fine (around hWin (S.z i)) (S.γ i ω))
    (hs : S.rayStop i ω s)
    (hfree : ∀ v ∈ Icc s t, v ∈ (S.ray i ω).I ∧ (S.ray i ω).pos v ∈ H ∧
      (S.ray i ω).pos v ∉ S.stopSet i ω s)
    {a b : ℝ} (ha : s ≤ a) (hab : a < b) (hb : b ≤ t) :
    ∃ v ∈ Ioo a b, (S.ray i ω).pos v ∈ S.rest ω := by
  have hbI : b ∈ N25_6Fin.Alive (around hWin (S.z i)) (S.γ i ω) := (hfree b ⟨ha.trans hab.le, hb⟩).1
  obtain ⟨r, u, h1, h2, h3, h4⟩ :=
    hF.exists_fresh (p := .flow S.k 0 0) (θ := S.θ i) (j := 0) hbI hab
  have hm : (r + u) / 2 ∈ Icc r u := ⟨by linarith, by linarith⟩
  have hv := hfree ((r + u) / 2) ⟨by linarith, by linarith⟩
  exact ⟨(r + u) / 2, ⟨by linarith, by linarith⟩,
    S.fresh_rest hs (by linarith) hv.2.1 hv.2.2 (h4.2.2 _ hm)⟩

end Lines

variable {Ω : Type} [MeasurableSpace Ω] {p q N : ℕ}

/-- The line itself is a flow line of the conditional field from its tip, wherever the tip lies. -/
theorem ae_fromDoubleRay {Gap : (p : ℕ) → (Fin p → ℝ) → (Fin p → ℝ) → Prop} (P : Measure Ω)
    [IsProbabilityMeasure P] (S : Lines p q N Ω) (hS : S.legal Gap P) :
    ∀ᵐ ω ∂P, ∀ (i : Fin q) (s : ℝ), S.rayStop i ω s → ∀ t, s < t →
      (∀ v ∈ Icc s t, v ∈ (S.ray i ω).I ∧ (S.ray i ω).pos v ∈ H ∧
        (S.ray i ω).pos v ∉ S.stopSet i ω s) →
      S.FromDoubleRay i ω s (S.γ i ω) t := by
  obtain ⟨hk, hb, hgff, hlaw, -, hγ, -, -, -, -, -, -, -, hzs, hC⟩ := id hS
  have hF : ∀ᵐ ω ∂P, ∀ i, Fine (around hWin (S.z i)) (S.γ i ω) :=
    ae_all_iff.2 fun i => ae_ray_fine hk hb (hγ i)
  have hreg : ∀ᵐ ω ∂P, ∀ i, N25_1Fin.Rg (.flow S.k 0 0) (around hWin (S.z i)) (S.γ i ω) :=
    ae_all_iff.2 fun i => N27_1Q10.ae_rg1 (N26_1Fin.flow_good S.k hk) (N43_1Fin.half_fits hb) (hγ i)
  have hrun := ae_all_iff.2 fun i : Fin q => union_follows_ray_closed P S.k S.b S.h hk hb hgff hlaw
    (S.z i) (S.θ i) (S.γ i) (hγ i) S.zs (S.C (.inr i)) hzs (hC (.inr i))
  filter_upwards [hF, hreg, hrun] with ω h1 h2 h3 i s hstop t hst hfree
  have hcont : ∀ v ∈ Icc s t, ContinuousAt (S.ray i ω).pos v := fun v hv =>
    localArc_cont ((h1 i).isPath.arc v (hfree v hv).1)
  refine
    { lt := hst
      regular := h2 i
      past := fun _ _ => rfl
      free := hfree
      dense := fun a b ha hab hbt => S.dense_rest (h1 i) hstop hfree ha hab hbt
      side := ?_
      goes := ?_ }
  · intro r hr C _ ε hε
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 (hcont r ⟨hr.1, hr.2.le⟩) ε hε
    obtain ⟨v, hv, hvr⟩ := S.dense_rest (h1 i) hstop hfree hr.1
      (show r < min t (r + min ε δ) from lt_min hr.2 (by linarith [lt_min hε hδ])) (min_le_left _ _)
    have h4 : v < t := hv.2.trans_le (min_le_left _ _)
    have h5 : v < r + min ε δ := hv.2.trans_le (min_le_right _ _)
    have h6 : v < r + ε := by linarith [min_le_left ε δ]
    refine ⟨v, ⟨hv.1, lt_min h4 h6⟩, v, ⟨hv.1, h6⟩, (hfree v ⟨hr.1.trans hv.1.le, h4.le⟩).1,
      JoinedIn.refl ⟨hvr, hball ?_⟩⟩
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hv.1, min_le_right ε δ]
  · intro v hsv hvt C hoff
    have hopen : ∀ᶠ u in 𝓝 v, (S.ray i ω).pos u ∈ (S.others (.inr i) ω)ᶜ :=
      (hcont v ⟨hsv.le, hvt.le⟩).eventually ((S.isClosed_others _ ω).isOpen_compl.mem_nhds hoff)
    obtain ⟨δ, hδ, hnear⟩ := Metric.eventually_nhds_iff.1 hopen
    set s' := max s (v - δ / 2) with hs'
    have hs1 : s ≤ s' := le_max_left _ _
    have hs2 : s' < v := max_lt hsv (by linarith)
    obtain ⟨n, a, c, ha, hav, hvc, hI, hoffc, hjoin⟩ := h3 i s' (S.others (.inr i) ω)
      (S.isClosed_others _ ω) v hs2 fun u hu =>
        ⟨(hfree u ⟨by linarith [hu.1], by linarith [hu.2]⟩).1, hnear (by
          rw [Real.dist_eq, abs_lt]
          constructor <;> linarith [hu.1, hu.2, le_max_right s (v - δ / 2)])⟩
    refine ⟨n, a, c, hs1.trans_lt ha, hav, hvc, hI, hoffc, joinedBy_mono ?_ hjoin⟩
    refine sdiff_subset_sdiff_right ((S.all_subset hstop).trans (union_subset_union_right _ ?_))
    exact earlier_mono (a := S.ray i ω) hs1

/-- **Part (a) in the upper half plane**: the line itself is a flow line of the conditional field
from its tip on another line. -/
theorem rayDoubleFrom (P : Measure Ω) [IsProbabilityMeasure P] (S : Lines p q N Ω)
    (hS : S.legal (fun _ x φ => BoundaryNarrow x φ) P) : RayDoubleFrom P S := by
  filter_upwards [ae_fromDoubleRay P S hS] with ω h i s hs _ _ t hst hfree
  exact h i s hs t hst hfree

end IGBlueprint.PrintedIV.P18

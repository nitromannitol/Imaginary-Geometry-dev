import IGBlueprint.Lib.N32_3FinBd
import IGBlueprint.Lib.N32_2FinDefs

/-!
# Node 32.3, step `PastStep`: the contour between two seeds contains the two rays up to their merger

`gap_dense`: a ray is, before its merger with the ray from another seed, in the open strip about that seed at a dense set of times.
`join`: the parts of the rays from `u` and `v` before their merger are in the image of the interval between the visits to `u` and `v`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N32_3Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N31_6Fin
open IGBlueprint.Lib.N32_1Fin hiding CodeStep
open IGBlueprint.Lib.N32_2Fin (Full)
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)

variable {k : ℝ} {e e' : ℂ → PlaneRay} {S : Set ℂ} {c : Contour} {T : ℂ → ℝ} {u v : ℂ} {d : ℤ}

/-- Before the merger the lift is off the walls and off the line of the opposite angle at a dense set of times. -/
theorem gap_dense (W : World k e e' S) (hu : u ∈ S) (hv : v ∈ S) {b : ℝ → ℂ} (hb : Continuous b)
    (hp : prj v b = pth e u) (hst : ∀ r, b r ∈ Strip (e v) 0) {s : ℝ}
    (hs : ∀ s' t', Mat (pth e u) (pth e v) s' t' → s ≤ s') (m : ℤ) {r : ℝ} (hr : r ≤ s) :
    r ∈ closure {r | b r ∈ Gap (e v) 0 ∧ b r ∉ range (line (e' v) m)} := by
  have nL := W.nL v hv
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  have hw : ∀ q < r, ∀ s' t', Mat (pth e u) (pth e v) s' t' → q < s' := fun q hq s' t' h =>
    hq.trans_le (hr.trans (hs s' t' h))
  obtain ⟨p₁, q₁, h2, h3, h4, h5⟩ := exists_out hb (closed_line nL 0) (by linarith : r - ε / 2 < r - ε / 4)
    (no_run_before W hu hv hb hp (by linarith) (hw _ (by linarith)) 0)
  obtain ⟨p₂, q₂, h6, h7, h8, h9⟩ := exists_out hb (closed_line nL (0 + 1)) h3
    (no_run_before W hu hv hb hp (by linarith) (hw _ (by linarith)) (0 + 1))
  obtain ⟨_, ⟨x, hx, rfl⟩, h10⟩ := not_subset.1 (W.sw.noRun hu hv b hb hp m p₂ q₂ h7)
  refine ⟨x, ⟨gap_of_strip nL (hst x) (h5 x ⟨h6.trans hx.1, hx.2.trans h8⟩) (h9 x hx), h10⟩, ?_⟩
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [hx.1, hx.2]

/-- A point on the left of `v` and on the right of `u` is visited between `u` and `v`. -/
theorem visit_btw (W : World k e e' S) (hS : Dense S) (F : Full e e' S c T) (hu : u ∈ S) (hv : v ∈ S) {d' : ℤ}
    (hd : Alt (e v) (e' v) d) (hd' : Alt (e u) (e' u) d') {q : ℂ}
    (h : q ∈ Lf e e' d v ∧ q ∈ closure (Rt e e' d' u) ∨ q ∈ Rt e e' d' u ∧ q ∈ closure (Lf e e' d v)) :
    q ∈ c.η '' Icc (T u) (T v) := by
  rw [← (isCompact_Icc.image F.thru.cont).isClosed.closure_eq]
  refine mem_closure_iff.2 fun O hO hq => ?_
  obtain ⟨w, hw, h1, h2, h3⟩ : ∃ w ∈ S, w ∈ O ∧ w ∈ Lf e e' d v ∧ w ∈ Rt e e' d' u := by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨w, hw, h3, h4⟩ := dense_meet hS (hO.inter (open_lf W hv d)) (open_rt W hu d') ⟨hq, h1⟩ h2
      exact ⟨w, hw, h3.1, h3.2, h4⟩
    · obtain ⟨w, hw, h3, h4⟩ := dense_meet hS (hO.inter (open_rt W hu d')) (open_lf W hv d) ⟨hq, h1⟩ h2
      exact ⟨w, hw, h3.1, h4, h3.2⟩
  exact ⟨w, h1, T w, ⟨((F.thru.lt u hu w hw).1 (lt_of_rt W hw hu hd' h3)).le,
    ((F.thru.lt w hw v hv).1 (lt_of_lf W hw hv hd h2)).le⟩, F.thru.val w hw⟩

/-- **The contour between two seeds contains the two rays up to their merger.** -/
theorem join (W : World k e e' S) (hS : Dense S) (F : Full e e' S c T) (hu : u ∈ S) (hv : v ∈ S) (h : Lt e u v) {s t : ℝ}
    (hl : ∀ s' t', Mat (pth e u) (pth e v) s' t' → s ≤ s' ∧ t ≤ t') :
    (∀ r ≤ s, pth e u r ∈ c.η '' Icc (T u) (T v)) ∧ ∀ r ≤ t, pth e v r ∈ c.η '' Icc (T u) (T v) := by
  obtain ⟨d, hd⟩ := W.alt v hv
  obtain ⟨d', hd'⟩ := W.alt u hu
  have hcl : IsClosed (c.η '' Icc (T u) (T v)) := (isCompact_Icc.image F.thru.cont).isClosed
  have h' : Idx e 0 v u 1 := (idx_one W hv hu h.1.symm 0).2 fun h3 =>
    (antiStep k e e' S W u hu v hv h.1).1 h ⟨h.1.symm, h3⟩
  constructor
  · obtain ⟨a, b, hb, hp, hst, -, -, h1, -⟩ := idx_side W hu hv h.1 hd h.2
    obtain ⟨-, h1⟩ := h1 rfl
    refine fun r hr => (closure_minimal ?_ (hcl.preimage (W.ridge hu).cont))
      (gap_dense W hu hv hb hp hst (fun s' t' hm => (hl s' t' hm).1) (0 + 1 - d) hr)
    rintro x ⟨h2, h3⟩
    refine visit_btw W hS F hu hv hd hd' (Or.inl ⟨⟨b x, ⟨h2.1, ?_⟩, congrFun hp x⟩, (ray_closure W hu hd' x).2.1⟩)
    have : b x ∈ upSet (line (e' v) (0 + 1 - d)) ∪ downSet (line (e' v) (0 + 1 - d)) := by
      rw [(properLine (W.nR v hv) _).sides.2.2.2.1]; exact h3
    exact this.resolve_left fun h => not_up_down (W.nR v hv) h (h1 (mem_range_self x))
  · obtain ⟨a, b, hb, hp, hst, -, -, -, h1⟩ := idx_side W hv hu h.1.symm hd' h'
    obtain ⟨-, h1⟩ := h1 rfl
    refine fun r hr => (closure_minimal ?_ (hcl.preimage (W.ridge hv).cont))
      (gap_dense W hv hu hb hp hst (fun s' t' hm => (hl t' s' hm.symm).2) (0 + 1 - d') hr)
    rintro x ⟨h2, h3⟩
    refine visit_btw W hS F hu hv hd hd' (Or.inr ⟨⟨b x, ⟨?_, h2.2⟩, congrFun hp x⟩, (ray_closure W hv hd x).1.1⟩)
    have : b x ∈ upSet (line (e' u) (0 + 1 - d')) ∪ downSet (line (e' u) (0 + 1 - d')) := by
      rw [(properLine (W.nR u hu) _).sides.2.2.2.1]; exact h3
    exact this.resolve_right fun h => not_down_up (W.nR u hu) h (h1 (mem_range_self x))

end IGBlueprint.Lib.N32_3Fin

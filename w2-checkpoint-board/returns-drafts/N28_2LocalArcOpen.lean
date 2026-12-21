import IGBlueprint.Lib.N28_2MatchedInTransport

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- Every locally simple arc has a neighborhood of locally simple
visits, with the same directed secant lift restricted to smaller
closed intervals. -/
theorem localArc_open (a : Passage) : IsOpen {s | a.localArc s} := by
  apply isOpen_iff_mem_nhds.2
  intro s hs
  obtain ⟨d,hd,hI,hc,hi,harg⟩ := hs
  refine Filter.mem_of_superset (Ioo_mem_nhds (show s-d < s by linarith)
    (show s < s+d by linarith)) ?_
  intro t ht
  let e := min (t-(s-d)) (s+d-t)/2
  have he : 0 < e := half_pos (lt_min (sub_pos.2 ht.1) (sub_pos.2 ht.2))
  have hsub : Icc (t-e) (t+e) ⊆ Icc (s-d) (s+d) := by
    intro x hx
    dsimp [e] at hx
    exact ⟨by linarith [hx.1,min_le_left (t-(s-d)) (s+d-t)],
      by linarith [hx.2,min_le_right (t-(s-d)) (s+d-t)]⟩
  have hsec : secantDomain (Icc (t-e) (t+e)) ⊆ secantDomain (Icc (s-d) (s+d)) :=
    fun z hz => ⟨hsub hz.1,hsub hz.2.1,hz.2.2⟩
  exact ⟨e,he,hsub.trans hI,hc.mono hsub,hi.mono hsub,harg.1.mono hsec,
    fun z hz => harg.2 z (hsec hz)⟩

namespace LocalClockMatch

/-- Recenter a local correspondence anywhere in its open time
neighborhood without changing its physical clock or secants. -/
def recenter {k : ℝ} {a A : Passage} {s u : ℝ}
    (M : LocalClockMatch k a A s u) {x : ℝ} (hx : M.J ∈ 𝓝 x) :
    LocalClockMatch k a A x (M.R x) :=
  ⟨M.J,M.R,hx,M.source,rfl,M.target,M.mono,M.cont,M.pos,M.secant⟩

end LocalClockMatch

end IGBlueprint.Lib.N28_2

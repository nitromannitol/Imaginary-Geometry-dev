import IGBlueprint.S27Arrival

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- A fresh visit cannot have the same point at any earlier time
in its own passage. -/
theorem fresh_ne_earlier {a : Passage} {s t : ℝ} (hf : a.fresh t)
    (hs : s ∈ a.I) (hst : s < t) : a.pos s ≠ a.pos t := by
  intro he
  let N := Ioi ((s+t)/2)
  have hN : N ∈ 𝓝 t := Ioi_mem_nhds (by dsimp [N]; linarith)
  apply hf.2.2 N hN
  apply subset_closure
  refine ⟨s,⟨⟨hs,hst.le⟩,?_⟩,he⟩
  change ¬ (s+t)/2 < s
  linarith

/-- An entire fresh interval is an injective directed arc. -/
theorem freshInterval_injective {a : Passage} {u v : ℝ}
    (hf : a.freshInterval u v) : InjOn a.pos (Icc u v) := by
  intro s hs t ht he
  rcases lt_trichotomy s t with h | h | h
  · exact False.elim (fresh_ne_earlier (hf.2.2 t ht) (hf.2.1 hs) h he)
  · exact h
  · exact False.elim (fresh_ne_earlier (hf.2.2 s hs) (hf.2.1 ht) h he.symm)

/-- Local continuity at every point of a fresh interval gives
continuity of the entire closed arc. -/
theorem freshInterval_continuous {a : Passage} {u v : ℝ}
    (hf : a.freshInterval u v) : ContinuousOn a.pos (Icc u v) := by
  intro t ht
  obtain ⟨d,hd,_,hc,_,_⟩ := (hf.2.2 t ht).1
  have hn : Icc (t-d) (t+d) ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  exact ((hc t (mem_of_mem_nhds hn)).continuousAt hn).continuousWithinAt

end IGBlueprint.Lib.N28_2

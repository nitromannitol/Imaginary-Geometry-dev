import IGBlueprint.Lib.N4_1ReferenceDilation

/-! Node 6.4, interior tips. The first-visit cut at a closed set commutes with
a sphere map that is continuous and injective on a compact set containing the
curve and the closed set. -/

set_option autoImplicit false
noncomputable section
open Set Topology

namespace IGBlueprint.Lib.N6_4

open IGBlueprint InteractingSLE

/-- **First-visit cuts commute with locally injective maps.** -/
theorem through_map_injOn {g : SphereMap} {K : Set Sph} (hK : IsCompact K) {c : Curve}
    (hc : c.trace ⊆ K) (hg : ContinuousOn g K) (hi : InjOn g K)
    {E : Set Sph} (hE : IsClosed E) (hEK : E ⊆ K) :
    (c.map g).through (g '' E) = (c.through E).map g := by
  let τ := N6_1C.tau c E
  let p := c.rep
  have hpK : ∀ u, p u ∈ K := fun u => hc (N17_2Chart.rep_mem_trace c u)
  let q := N17_2Chart.comp g p hg hpK
  have hp : ∀ u : unitInterval, u < τ → p u ∉ E := fun u hu => N6_1C.rep_not_mem_of_lt c E hu
  have he : p τ ∈ E ∨ τ = 1 := by
    by_cases hex : ∃ u : unitInterval, c.rep u ∈ E
    · obtain ⟨u,hu,hm⟩ := N6_1C.exists_first hE c hex
      have h : u = τ := Subtype.ext hu
      exact Or.inl (h ▸ hm)
    · exact Or.inr (Subtype.ext (N6_1C.firstTime_eq_one (not_exists.1 hex)))
  have hq : ∀ u : unitInterval, u < τ → q u ∉ g '' E := by
    rintro u hu ⟨e,heE,hge⟩
    have hpe : p u = e := hi (hpK u) (hEK heE) hge.symm
    exact hp u hu (hpe ▸ heE)
  have hqe : q τ ∈ g '' E ∨ τ = 1 := he.imp (fun h => ⟨p τ,h,rfl⟩) id
  have hmap := N17_2Chart.map_eq hK hc hg
  have hcutK : ∀ u, N6_1C.cut.curry (c.rep,τ) u ∈ K := fun u => hpK (N6_1C.tmul τ u)
  rw [hmap,N6_1.through_ofRaw q hq hqe,N6_1C.through_eq,N17_2Chart.map_ofRaw hK hcutK hg]
  rfl

end IGBlueprint.Lib.N6_4

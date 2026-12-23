import IGBlueprint.SectorGaps
import IGBlueprint.S42OccupiedData
import IGBlueprint.Lib.N6_4IntThrough
import IGBlueprint.Lib.N34_3_StripChart
import IGBlueprint.Lib.N7_3Base

/-! 46.1, the piece `projection`, second clause: the past of the chord up to the label projects to the past of the
projected chord up to the physical label. The exponential chart need not be injective on the sector (two walls may
be translates); it is enough that the label is the only point of the sector over the physical label. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex

namespace IGBlueprint.Lib.N46_1

open IGBlueprint InteractingSLE

/-- A first-visit cut at a closed set commutes with a sphere map which has no other preimage of the image set on a
compact set holding the curve and the set. -/
theorem through_map_sole {g : SphereMap} {K : Set Sph} (hK : IsCompact K) {c : Curve}
    (hc : c.trace ⊆ K) (hg : ContinuousOn g K) {E : Set Sph} (hE : IsClosed E) (hEK : E ⊆ K)
    (hsole : ∀ x ∈ K, g x ∈ g '' E → x ∈ E) :
    (c.map g).through (g '' E) = (c.through E).map g := by
  let τ := Lib.N6_1C.tau c E
  let p := c.rep
  have hpK : ∀ u, p u ∈ K := fun u => hc (Lib.N17_2Chart.rep_mem_trace c u)
  let q := Lib.N17_2Chart.comp g p hg hpK
  have hp : ∀ u : unitInterval, u < τ → p u ∉ E := fun u hu => Lib.N6_1C.rep_not_mem_of_lt c E hu
  have he : p τ ∈ E ∨ τ = 1 := by
    by_cases hex : ∃ u : unitInterval, c.rep u ∈ E
    · obtain ⟨u, hu, hm⟩ := Lib.N6_1C.exists_first hE c hex
      have h : u = τ := Subtype.ext hu
      exact Or.inl (h ▸ hm)
    · exact Or.inr (Subtype.ext (Lib.N6_1C.firstTime_eq_one (not_exists.1 hex)))
  have hq : ∀ u : unitInterval, u < τ → q u ∉ g '' E := fun u hu h =>
    hp u hu (hsole _ (hpK u) h)
  have hqe : q τ ∈ g '' E ∨ τ = 1 := he.imp (fun h => ⟨p τ, h, rfl⟩) id
  have hmap := Lib.N17_2Chart.map_eq hK hc hg
  have hcutK : ∀ u, Lib.N6_1C.cut.curry (c.rep, τ) u ∈ K := fun u => hpK (Lib.N6_1C.tmul τ u)
  rw [hmap, Lib.N6_1.through_ofRaw q hq hqe, Lib.N6_1C.through_eq,
    Lib.N17_2Chart.map_ofRaw hK hcutK hg]
  rfl

/-- The past of a chord of the packed sector up to a label projects to the past of the projected chord up to the
exponential of the label. -/
theorem prefix_project (p : Seed) (d : Walls) (c : Curve) (u : ℂ)
    (hc : c.trace ⊆ packedSector p d) (hu : u ∈ sectorInterior p d)
    (hmiss : ∀ w : ℂ, Complex.exp w = Complex.exp u → w ∈ sectorClosed p d → w ∈ sectorInterior p d)
    (hinj : InjOn Complex.exp (sectorInterior p d)) :
    ((c.map expPacked).through {pt (Complex.exp u)}).trace =
      expPacked '' (c.through {packed u}).trace := by
  have hucl : u ∈ sectorClosed p d := ⟨subset_closure hu.1, subset_closure hu.2⟩
  have humem : packed u ∈ packedSector p d := Or.inr (Or.inr ⟨u, hucl, rfl⟩)
  have hcont : ContinuousOn expPacked (packedSector p d) := by
    refine (Lib.N34_3.continuousOn_expPacked_gap (sectorClosed p d)).mono fun x hx => ?_
    rcases hx with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  set K : Set Sph := c.trace ∪ {packed u} with hKdef
  have hK : IsCompact K := (Lib.N37_3.isCompact_trace c).union isCompact_singleton
  have hKS : K ⊆ packedSector p d := union_subset hc (singleton_subset_iff.2 humem)
  have hg : ContinuousOn expPacked K := hcont.mono hKS
  have hgE : expPacked '' {packed u} = {pt (Complex.exp u)} := by
    rw [image_singleton, Lib.N34_3.expPacked_packed_gap]
  have hsole : ∀ x ∈ K, expPacked x ∈ expPacked '' {packed u} → x ∈ ({packed u} : Set Sph) := by
    intro x hx h
    rw [hgE, mem_singleton_iff] at h
    rcases hKS hx with h1 | h1 | ⟨w, hw, rfl⟩
    · rw [h1, Lib.N34_3.expPacked_neg_one] at h
      exact absurd (OnePoint.coe_injective h).symm (Complex.exp_ne_zero u)
    · rw [mem_singleton_iff.1 h1, Lib.N34_3.expPacked_one] at h
      exact absurd h.symm (OnePoint.coe_ne_infty _)
    · rw [Lib.N34_3.expPacked_packed_gap] at h
      have hew : Complex.exp w = Complex.exp u := OnePoint.coe_injective h
      rw [mem_singleton_iff, hinj (hmiss w hew hw) hu hew]
  have hthrough := through_map_sole hK (subset_union_left (s := c.trace) (t := {packed u})) hg
    isClosed_singleton (subset_union_right (s := c.trace) (t := {packed u})) hsole
  rw [hgE] at hthrough
  rw [hthrough]
  have hsub : (c.through {packed u}).trace ⊆ K :=
    (Lib.N15_3G1Cut.trace_through_subset c _).trans
      (by
        rintro _ ⟨t, ht, rfl⟩
        exact Or.inl ⟨t, ⟨ht.1, ht.2.trans (Lib.N2_9.firstTime_le_one c _)⟩, rfl⟩)
  exact Lib.N7_3Base.curve_trace_map hK hg hsub

end IGBlueprint.Lib.N46_1

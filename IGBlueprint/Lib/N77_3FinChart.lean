import IGBlueprint.Lib.N25_6LandExt
import IGBlueprint.Lib.N16_1FinMob
import IGBlueprint.Lib.N23_1PrefixCharts
import IGBlueprint.Lib.N13_1FinSlit
import IGBlueprint.Lib.N13_1FinUniq
import IGBlueprint.Lib.N14_2FinReturn
import IGBlueprint.Lib.N74_1Circle

/-!
# Node 77.3: half-plane charts of a component with two prescribed ends

* `exists_chordChart`: a component `U` of the complement of a locally connected continuum has a chart of the
  half-plane with `0` and `∞` at two given distinct boundary points;
* `chart_out`: a chart which extends to the closed half-plane maps the boundary off the domain;
* `isOpen_image`: such a chart maps open subsets of the half-plane to open sets;
* `isComp_of_frontier`, `locConn_range`, `locConn_trace`: components and local connectedness.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N77_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.SphereRiemann (LocConn exists_extended locallyConnectedSpace_of_locConn
  locConn_of_locallyConnectedSpace)
open IGBlueprint.Lib.HydroBdry (T T_pt T_image_half holoAt_T mem_H_ne extended_comp isRegion_half')

theorem half_compact : IsCompact (closure half) := isClosed_closure.isCompact

theorem closure_eq {f : SphereMap} {U : Region} (hf : Extended f half U) : closure U = f '' closure half := by
  have h1 : f '' half = U := hf.1.2.2.1.image_eq
  refine Subset.antisymm ?_ ?_
  · refine closure_minimal ?_ (half_compact.image_of_continuousOn hf.2).isClosed
    rw [← h1]
    exact image_mono subset_closure
  · rw [← h1]
    exact hf.2.image_closure

/-- The point of a chart over a boundary point is on the boundary. -/
theorem over_real {f : SphereMap} {U : Region} (hf : Extended f half U) {a : Sph} (ha : a ∈ closure U \ U) :
    ∃ p, f p = a ∧ (p = pole ∨ ∃ x : ℝ, p = realPt x) := by
  obtain ⟨p, hp, rfl⟩ := (closure_eq hf) ▸ ha.1
  refine ⟨p, rfl, ?_⟩
  rcases N13_1Fin.shut_cases hp with h | h | h | ⟨s, x, -, h⟩
  · exact .inl h
  · exact absurd (hf.1.2.2.1.mapsTo h) ha.2
  · exact .inr ⟨0, by rw [h]; simp [realPt]⟩
  · exact .inr ⟨_, h⟩

/-- **A chart of the half-plane with two prescribed ends.** -/
theorem exists_chordChart {F U : Region} (hF : IsCompact F) (hFc : IsConnected F) (hFn : F.Nontrivial)
    (hFl : LocConn F) (hU : IsComp Fᶜ U) {a b : Sph} (ha : a ∈ closure U \ U) (hb : b ∈ closure U \ U)
    (hab : a ≠ b) : ∃ f, ChordChart f U a b := by
  obtain ⟨g, hg⟩ := exists_extended hF hFc hFn (locallyConnectedSpace_of_locConn hFl) hU
  have hg1 : Extended (g ∘ T) half U := extended_comp hg T_image_half isRegion_half' fun z hz => by
    have hz' : z ∈ H := N6_6.mem_of_pt_mem_half hz
    exact ⟨_, T_pt (mem_H_ne hz'), holoAt_T (mem_H_ne hz')⟩
  obtain ⟨p, hp, hp'⟩ := over_real hg1 hb
  obtain ⟨S, hS, hSp⟩ : ∃ S : SphereMap, N16_1Fin.Mob S ∧ S pole = p := by
    rcases hp' with h | ⟨x, h⟩
    · refine ⟨translate (0 : ℝ), N16_1Fin.mob_translate 0, ?_⟩
      rw [h]; rfl
    · refine ⟨translate x ∘ exchange, (N16_1Fin.mob_translate x).comp N16_1Fin.mob_exchange, ?_⟩
      rw [Function.comp_apply, N6_3.exchange_pole, h, N16_1Fin.translate_pt, zero_add]
      rfl
  have hg2 : Extended ((g ∘ T) ∘ S) half U := hS.pre hg1
  have hb2 : ((g ∘ T) ∘ S) pole = b := by rw [Function.comp_apply, hSp, hp]
  obtain ⟨p', hp1, hp2⟩ := over_real hg2 ha
  rcases hp2 with h | ⟨y, h⟩
  · exact absurd (by rw [← hp1, h, hb2]) hab
  · refine ⟨((g ∘ T) ∘ S) ∘ translate y, (N16_1Fin.mob_translate y).pre hg2, ?_, ?_⟩
    · rw [Function.comp_apply, N16_1Fin.translate_pt, zero_add, ← hp1, h]
      rfl
    · rw [Function.comp_apply, N16_1Fin.translate_pole, hb2]

variable {f : SphereMap} {U : Region} {a b : Sph}

/-- Boundary points do not go into the domain. -/
theorem chart_out (hU : pole ∉ U) (hf : ChordChart f U a b) (hb : b ∉ U) {p : Sph} (hp : p ∈ closure half)
    (h : p ∉ half) : f p ∉ U := by
  have hr : ∀ x : ℝ, f (realPt x) ∉ U := fun x hx =>
    N14_2Fin.boundary_notMem hU hf.1 (fun e => hU (e ▸ hx)) hx
  rcases N13_1Fin.shut_cases hp with h1 | h1 | h1 | ⟨s, x, -, h1⟩
  · rw [h1, hf.2.2]; exact hb
  · exact absurd h1 h
  · rw [h1]; simpa [realPt] using hr 0
  · rw [h1]; exact hr _

theorem isOpen_image (hU : pole ∉ U) (hf : ChordChart f U a b) {O : Set ℂ} (hO : IsOpen O) (hs : O ⊆ H) :
    IsOpen (f '' (pt '' O)) := by
  have hc := N13_1Fin.cc_conformal hU hf
  have e : f '' (pt '' O) = pt '' (localCoord f '' O) := by
    rw [image_image, image_image]
    exact image_congr fun z hz => N13_1Fin.cc_pt hU hf (hs hz)
  rw [e]
  exact OnePoint.isOpenMap_coe _
    (QuantumZipper.CA.isOpen_image_of_injOn QuantumZipper.isOpen_H hc.1 hc.2.2.1 hO hs)

/-- An open connected set whose frontier lies in `F` and which misses `F` is a component of the complement. -/
theorem isComp_of_frontier {F V : Region} (hV : IsOpen V) (hc : IsConnected V) (hF : Disjoint V F)
    (hcl : closure V ⊆ V ∪ F) : IsComp Fᶜ V := by
  obtain ⟨z, hz⟩ := hc.1
  have hzF : z ∈ Fᶜ := disjoint_left.1 hF hz
  refine ⟨z, hzF, Subset.antisymm ?_ ?_⟩
  · exact hc.2.subset_connectedComponentIn hz fun w hw => disjoint_left.1 hF hw
  · refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hV
      ⟨z, mem_connectedComponentIn hzF, hz⟩ ?_
    rintro w ⟨h1, h2⟩
    exact (hcl h1).resolve_right (connectedComponentIn_subset _ _ h2)

theorem locConn_range {X Y : Type} [TopologicalSpace X] [CompactSpace X] [LocallyConnectedSpace X]
    [TopologicalSpace Y] [T2Space Y] {f : X → Y} (hf : Continuous f) : LocConn (range f) := by
  have hF : Continuous (rangeFactorization f) := hf.subtype_mk _
  have : LocallyConnectedSpace (range f) :=
    (IsQuotientMap.of_surjective_continuous rangeFactorization_surjective hF).isCoinducing.locallyConnectedSpace
  exact locConn_of_locallyConnectedSpace _

theorem trace_range (c : Curve) : c.trace = range c.rep := by
  ext p
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨⟨t, ht⟩, (N17_2Chart.run_coe c ⟨t, ht⟩).symm⟩
  · rintro ⟨u, rfl⟩
    exact N17_2Chart.rep_mem_trace c u

theorem locConn_trace (c : Curve) : LocConn c.trace := by
  have := N74_1Full.locallyConnectedSpace_unitInterval
  rw [trace_range]
  exact locConn_range c.rep.continuous

end IGBlueprint.Lib.N77_3Fin

import IGBlueprint.Lib.N11_4BorelChart
import IGBlueprint.Lib.S2_N11_4MiddleCut
import IGBlueprint.Lib.N15_3Access
import IGBlueprint.Lib.N23_1PrefixCharts
import IGBlueprint.Lib.N34_5FinFra

/-!
# Node 11.4: charts of the regions cut out by pieces which hang from the boundary

A component of the complement of the closed lower half plane together with finitely many compact,
connected and locally connected pieces, each of which meets it, is uniformised by the half plane
with continuity up to the boundary.  The region of the alternative chord of the middle comparison
is of this form.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped ComplexConjugate

namespace IGBlueprint
namespace Lib.N11_4F

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4BorelChart

/-- A compact, connected and locally connected set which meets the wall. -/
structure Hangs (T : Set Sph) : Prop where
  compact : IsCompact T
  connected : IsConnected T
  locConn : SphereRiemann.LocConn T
  wall : (T ∩ halfᶜ).Nonempty

theorem locConn_range {f : unitInterval → Sph} (hf : Continuous f) :
    SphereRiemann.LocConn (range f) :=
  @SphereRiemann.locConn_of_locallyConnectedSpace _ _ (range f)
    (N23_1.locallyConnected_range_interval hf)

theorem extended_half_of_disc {g : SphereMap} {U : Set Sph} (hg : Extended g disc U) :
    ∃ f : SphereMap, Extended f half U := by
  have hI : Complex.I ∈ H := by
    show 0 < Complex.I.im
    simp
  have h1 : ‖(1 : ℂ)‖ = 1 := norm_one
  set T := N34_5Fin.rmob Complex.I 1 hI one_ne_zero with hT
  refine ⟨g ∘ T, HydroBdry.extended_comp hg (N34_5Fin.rmob_half hI h1 one_ne_zero)
    HydroBdry.isRegion_half' ?_⟩
  intro w hw
  have hw' : w ∈ H := N6_6.mem_of_pt_mem_half hw
  refine ⟨_, N34_5Fin.rmob_pt hI one_ne_zero (le_of_lt hw'), ?_⟩
  refine ((N34_5FinDsk.hasDeriv_mob hI (le_of_lt hw')).differentiableAt.const_mul
    (1 : ℂ)).congr_of_eventuallyEq ?_
  filter_upwards [QuantumZipper.isOpen_H.mem_nhds hw'] with v hv
  show value (N34_5Fin.rmob Complex.I 1 hI one_ne_zero (pt v)) = _
  rw [N34_5Fin.rmob_pt hI one_ne_zero (le_of_lt hv)]
  rfl

theorem hanging_cut {ι : Type*} (s : Finset ι) (T : ι → Set Sph) (h : ∀ i ∈ s, Hangs (T i)) :
    IsCompact (halfᶜ ∪ ⋃ i ∈ s, T i) ∧ IsConnected (halfᶜ ∪ ⋃ i ∈ s, T i) ∧
      SphereRiemann.LocConn (halfᶜ ∪ ⋃ i ∈ s, T i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, union_empty]
    exact ⟨N15_3Acc.isClosed_compl_half.isCompact, N15_3Acc.isConnected_compl_half,
      N15_3Acc.locConn_compl_half⟩
  | insert a s _ ih =>
    obtain ⟨hc, hn, hl⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have ha := h a (Finset.mem_insert_self a s)
    have e : (halfᶜ ∪ ⋃ i ∈ insert a s, T i) = (halfᶜ ∪ ⋃ i ∈ s, T i) ∪ T a := by
      rw [Finset.set_biUnion_insert, union_comm (T a), union_assoc]
    rw [e]
    obtain ⟨p, hp, hph⟩ := ha.wall
    exact ⟨hc.union ha.compact, hn.union ⟨p, Or.inl hph, hp⟩ ha.connected,
      HydroTrack.locConn_union hc.isClosed ha.compact.isClosed hl ha.locConn⟩

/-- **The chart.** -/
theorem exists_hanging_chart {ι : Type*} [Finite ι] (T : ι → Set Sph) (h : ∀ i, Hangs (T i))
    {u : ℂ} (hu : pt u ∉ halfᶜ ∪ ⋃ i, T i) :
    ∃ f : SphereMap, Extended f half (region (halfᶜ ∪ ⋃ i, T i) u) := by
  have := Fintype.ofFinite ι
  obtain ⟨hc, hn, hl⟩ := hanging_cut Finset.univ T fun i _ => h i
  simp only [Finset.mem_univ, iUnion_true] at hc hn hl
  have hF : (halfᶜ ∪ ⋃ i, T i).Nontrivial :=
    ⟨pole, Or.inl N15_3Acc.pole_mem_compl_half, pt (-Complex.I),
      Or.inl (N15_3Acc.mem_compl_half.2 (by simp)), fun e => OnePoint.infty_ne_coe _ e⟩
  obtain ⟨g, hg⟩ := SphereRiemann.exists_extended hc hn hF
    (SphereRiemann.locallyConnectedSpace_of_locConn hl)
    (U := region (halfᶜ ∪ ⋃ i, T i) u) ⟨pt u, hu, rfl⟩
  exact extended_half_of_disc hg

end Lib.N11_4F
end IGBlueprint

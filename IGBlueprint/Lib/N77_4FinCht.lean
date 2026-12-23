import IGBlueprint.Lib.N77_4FinChtExt
import IGBlueprint.Lib.N74_1Acc
import IGBlueprint.Lib.N74_1Circle

/-!
# Node 77.4: the conformal chart of the annulus between two filled stubs

`exists_stripChart`: the chart of the annulus (see `N77_4FinChtDefs`).

Route. The complements of the two fills have extended disc charts (`SphereRiemann.exists_extended`: Riemann map and
Caratheodory's extension on the sphere, with Torhorst's theorem inside), centred at `pole` and at `pt 0`. In the chart of the inner
one the outer fill is a full continuum `M ∋ 0`. The logarithmic cover of the disc without `M` is simply connected; its Riemann map turns
the translation by `period` into an automorphism of the half-plane without fixed points, so it is a strip or a half-plane with
the same translation; half-planes are excluded. The mean of the real part over a period orders the two sides. At each side
the map is a disc chart after a map which goes to the circle, and Schwarz reflection gives its limit.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N77_4Cht

theorem trace_range (A : Curve) : A.trace = range fun t : unitInterval => A.run t := by
  rw [Curve.trace, image_eq_range]

theorem cont_trace (A : Curve) : Continuous fun t : unitInterval => A.run t :=
  (N17_2Window.continuous_run A).comp continuous_subtype_val

theorem trace_locally (A : Curve) : LocallyConnectedSpace A.trace := by
  have := IGBlueprint.Lib.N74_1Full.locallyConnectedSpace_unitInterval
  have hc := (cont_trace A).rangeFactorization
  rw [trace_range]
  exact (hc.isClosedMap.isQuotientMap hc rangeFactorization_surjective).isCoinducing.locallyConnectedSpace

theorem trace_compact (A : Curve) : IsCompact A.trace := by rw [trace_range]; exact isCompact_range (cont_trace A)

theorem trace_connected (A : Curve) : IsConnected A.trace := by rw [trace_range]; exact isConnected_range (cont_trace A)

theorem start_mem (A : Curve) : A.start ∈ A.trace := ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
theorem finish_mem (A : Curve) : A.finish ∈ A.trace := ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩

theorem trace_sub (A : Curve) (p : Sph) : A.trace ⊆ (connectedComponentIn A.traceᶜ p)ᶜ :=
  fun _ hx h => connectedComponentIn_subset _ _ h hx

/-- The centred chart of a complementary component of a curve. -/
theorem centred_chart (A : Curve) (hn : A.trace.Nontrivial) {p : Sph} (hp : p ∉ A.trace) :
    ∃ χ : SphereMap, Extended χ disc (connectedComponentIn A.traceᶜ p) ∧ χ (pt 0) = p := by
  have := trace_locally A
  obtain ⟨f, hf⟩ := SphereRiemann.exists_extended (trace_compact A) (trace_connected A) hn (trace_locally A) ⟨p, hp, rfl⟩
  obtain ⟨_, ⟨z, hz, rfl⟩, hzp⟩ := hf.1.2.2.1.surjOn (mem_connectedComponentIn (show p ∈ A.traceᶜ from hp))
  obtain ⟨F, hF, hF0⟩ := N74_1Acc.recentre hf hz
  exact ⟨F, hF, hF0.trans hzp⟩

theorem exists_stripChart (A D : Curve) (hdis : Disjoint (innerFill A) (outerFill D))
    (hA : A.start = pt 0) (hA' : A.finish ≠ pt 0) (hD : D.finish = pole) (hD' : D.start ≠ pole)
    : ∃ (m : ℝ) (φ : ℂ → Sph), StubChart A D m φ := by
  have hAK : A.trace ⊆ innerFill A := trace_sub A pole
  have hDL : D.trace ⊆ outerFill D := trace_sub D (pt 0)
  have h0 : pt 0 ∈ innerFill A := hAK (hA ▸ start_mem A)
  have hp : pole ∈ outerFill D := hDL (hD ▸ finish_mem D)
  have hpA : pole ∉ A.trace := fun h => hdis.le_bot ⟨hAK h, hp⟩
  have h0D : pt 0 ∉ D.trace := fun h => hdis.le_bot ⟨h0, hDL h⟩
  have hAn : A.trace.Nontrivial := ⟨_, start_mem A, _, finish_mem A, by rw [hA]; exact hA'.symm⟩
  have hDn : D.trace.Nontrivial := ⟨_, start_mem D, _, finish_mem D, by rw [hD]; exact hD'⟩
  obtain ⟨χ, hχ, hχ0⟩ := centred_chart A hAn hpA
  obtain ⟨ψ, hψ, hψ0⟩ := centred_chart D hDn h0D
  have hF : Fills (innerFill A) (outerFill D) :=
    ⟨hχ.1.2.1.1.isClosed_compl, hψ.1.2.1.1.isClosed_compl, hdis, h0, hp,
      (SphereTopology.isConnected_compl_of_isComp (trace_compact D).isClosed (trace_connected D) ⟨pt 0, h0D, rfl⟩).isPreconnected,
      hDn.mono hDL⟩
  have hC : Charts (innerFill A) (outerFill D) χ ψ :=
    ⟨by rw [innerFill, compl_compl]; exact hχ, by rw [outerFill, compl_compl]; exact hψ, hχ0, hψ0⟩
  obtain ⟨m, Φ, R⟩ := exists_raw hF hC
  obtain ⟨φ, h⟩ := stub_of_raw hF R
  exact ⟨m, φ, h⟩

theorem goal : Goal := exists_stripChart

end IGBlueprint.Lib.N77_4Cht

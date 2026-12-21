import IGBlueprint.Lib.N4_7Dim
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N1_2Restart

/-! Mapping the exact directed finite record agrees with mapping
any of its continuous unit-interval representatives. -/
set_option autoImplicit false
noncomputable section
open Set Topology
namespace IGBlueprint.Lib.N4_1
open IGBlueprint

theorem map_ofFun_closed {K : Set Sph} (hK : IsCompact K) {f : Sph → Sph}
    (hf : ContinuousOn f K) {γ : ℝ → Sph}
    (hγ : ContinuousOn γ unitInterval) (hγK : MapsTo γ unitInterval K) :
    (Curve.ofFun γ).map f=Curve.ofFun (f ∘ γ) := by
  let p : RawCurve := ⟨fun u => γ u,continuousOn_iff_continuous_restrict.1 hγ⟩
  have hp : Curve.ofFun γ=Curve.ofRaw p := N1_2.ofFun_eq_ofRaw (fun u => rfl)
  rw [hp,N17_2Chart.map_ofRaw hK (p := p) (fun u => hγK u.2) hf]
  exact (N1_2.ofFun_eq_ofRaw (fun u => rfl)).symm

theorem trace_ofFun_closed {γ : ℝ → Sph} (hγ : ContinuousOn γ unitInterval) :
    (Curve.ofFun γ).trace=γ '' unitInterval := by
  let p : RawCurve := ⟨fun u => γ u,continuousOn_iff_continuous_restrict.1 hγ⟩
  rw [N1_2.ofFun_eq_ofRaw (q := p) (fun u => rfl),N4_7Dim.trace_ofRaw]
  ext z
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨u,u.2,rfl⟩
  · rintro ⟨u,hu,rfl⟩
    exact ⟨⟨u,hu⟩,rfl⟩

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.map_ofFun_closed

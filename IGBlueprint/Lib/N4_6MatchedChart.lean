import IGBlueprint.Lib.N4_6MatchedAccess
import IGBlueprint.Lib.N4_6CommonReceiver
import IGBlueprint.Lib.N4_6ReceiverSample

/-! The two measurable normalized chart readers give the same actual
physical inverse and normalized argument when their stopped prefixes
describe the shared component. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Classical NNReal ENNReal

namespace IGBlueprint.Lib.N4_6MatchedChart

open IGBlueprint InteractingSLE InteractingSLE.LocalExt SupercriticalConformalCovariance
open IGBlueprint.Lib.N4_6ReceiverIndex IGBlueprint.Lib.N4_6ReceiverCharts
open IGBlueprint.Lib.N4_6HistoryRead IGBlueprint.Lib.N4_6HistoryRotation
open IGBlueprint.Lib.N4_6ReceiveInverse IGBlueprint.Lib.N4_6CommonReceiver
open IGBlueprint.Lib.N4_6PoleSelection IGBlueprint.Lib.N4_6PostForward
open QuantumZipper (fwdHull)

/-- The reference launch coordinates and argument lifts read from both
histories agree on the shared physical inverse, with the genuine continued
Loewner arguments on each original bank. -/
theorem matched_chart_codes {C : Cap} {A B : BankView} {v : ℝ} {s : Side}
    (hA : A.good C v s) (hB : B.good C v s)
    {i : ChartIndex C} {D : DiskCharts C A i.1} {D' : DiskCharts C B i.1}
    (R : ReceiverCharts C A A.w i D) (S : ReceiverCharts C B B.w i D')
    {a b : Stage} {t q : ℝ≥0}
    (hWa : Continuous a.W) (hWb : Continuous b.W) (ha0 : a.W 0 = 0) (hb0 : b.W 0 = 0)
    {K : IGBlueprint.Lib.N4_6ReceiverCharts.History A.w}
    {J : IGBlueprint.Lib.N4_6ReceiverCharts.History B.w}
    (hKa : histPrefix K = a.segment t) (hJb : histPrefix J = b.segment q)
    (hKc : histChart K = N37_3.lchart a.toDrive.realDriver t)
    (hJc : histChart J = N37_3.lchart b.toDrive.realDriver q)
    {β : ℂ} (hβ : ‖β‖ = 1)
    (hβA : - (histOpening C A D.Φ K)⁻¹ = β)
    (hβB : - (histOpening C B D'.Φ J)⁻¹ = β)
    {U : Set ℂ} (hUC : U ⊆ points C.inside)
    (hΨ : IsConformalBijection (D.Ψ (a.segment t)) (ball 0 1) U)
    (hΨeq : EqOn (D.Ψ (a.segment t)) (D'.Ψ (b.segment q)) (ball 0 1))
    (hLiveA : MapsTo (localCoord A.f) U (QuantumZipper.H \ fwdHull a.toDrive.realDriver t))
    (hLiveB : MapsTo (localCoord B.f) U (QuantumZipper.H \ fwdHull b.toDrive.realDriver q)) :
    let P := receiveInverse β (poleRotation i.2) (D.Ψ (a.segment t))
    let θ := R.θ K
    let E := postForward A a t ∘ P
    let E' := postForward B b q ∘ P
    let α := fun z => θ z + A.a (P z) + N37_3.logTerm a.toDrive.realDriver t (E z)
    let α' := fun z => θ z + B.a (P z) + N37_3.logTerm b.toDrive.realDriver q (E' z)
    IsConformalBijection P QuantumZipper.H U ∧ Lift QuantumZipper.H P θ ∧
      EqOn (R.F K) E QuantumZipper.H ∧ EqOn (S.F J) E' QuantumZipper.H ∧
      EqOn (R.arg K) α QuantumZipper.H ∧ EqOn (S.arg J) α' QuantumZipper.H := by
  let P := receiveInverse β (poleRotation i.2) (D.Ψ (a.segment t))
  let P' := receiveInverse β (poleRotation i.2) (D'.Ψ (b.segment q))
  have hpc : IsConformalBijection P QuantumZipper.H U := receiveInverse_conformal hΨ hβ (poleRotation_norm _)
  have hPe : EqOn P P' QuantumZipper.H := receiveInverse_eq hΨeq hβ (poleRotation_norm _)
  have hRA : R.P K = P := by rw [R.inverse,hβA,hKa]
  have hSB : S.P J = P' := by rw [S.inverse,hβB,hJb]
  have hPA : DifferentiableOn ℂ (R.P K) QuantumZipper.H := hRA.symm ▸ hpc.1
  have hPiA : InjOn (R.P K) QuantumZipper.H := hRA.symm ▸ hpc.2.injOn
  have hPB : DifferentiableOn ℂ (S.P J) QuantumZipper.H := by rw [hSB]; exact hpc.1.congr hPe.symm
  have hPiB : InjOn (S.P J) QuantumZipper.H := by rw [hSB]; exact hpc.2.injOn.congr hPe
  obtain ⟨hθ,hθ0⟩ := R.lift K hPA hPiA
  obtain ⟨hθ',hθ'0⟩ := S.lift J hPB hPiB
  have hP' : EqOn (R.P K) (S.P J) QuantumZipper.H := by rw [hRA,hSB]; exact hPe
  have hθeq := normalized_lifts_eq hP' hθ hθ' hθ0 hθ'0
  have hθP : Lift QuantumZipper.H P (R.θ K) := by rw [← hRA]; exact hθ
  refine ⟨hpc,hθP,?_,?_,?_,?_⟩
  · intro z hz
    have hm := hpc.2.mapsTo hz
    have h := R.launch K a t hKc hWa ha0 z (by rw [hRA]; exact hUC hm) (by rw [hRA]; exact hLiveA hm)
    rw [hRA] at h
    exact h.1
  · intro z hz
    have hm := hpc.2.mapsTo hz
    have hh : S.P J z = P z := by rw [hSB]; exact (hPe hz).symm
    have h := S.launch J b q hJc hWb hb0 z (by rw [hh]; exact hUC hm) (by rw [hh]; exact hLiveB hm)
    rw [hh] at h
    exact h.1
  · intro z hz
    have hm := hpc.2.mapsTo hz
    have h := R.launch K a t hKc hWa ha0 z (by rw [hRA]; exact hUC hm) (by rw [hRA]; exact hLiveA hm)
    rw [hRA] at h
    exact h.2
  · intro z hz
    have hm := hpc.2.mapsTo hz
    have hh : S.P J z = P z := by rw [hSB]; exact (hPe hz).symm
    have h := S.launch J b q hJc hWb hb0 z (by rw [hh]; exact hUC hm) (by rw [hh]; exact hLiveB hm)
    rw [hh,← hθeq hz] at h
    exact h.2

end IGBlueprint.Lib.N4_6MatchedChart

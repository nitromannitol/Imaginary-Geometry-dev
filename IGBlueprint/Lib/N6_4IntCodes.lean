import IGBlueprint.Lib.N6_4IntWindow
import IGBlueprint.Lib.N4_6MatchedChart
import IGBlueprint.Lib.N4_6BankGeometry

/-! Node 6.4, interior tips. Two interior receiving chart families evaluated on
histories that share the physical inverse agree on the receiving inverse and lift
code. Every reflected access at an interior opening supplies the opening and
normalized analytic data of a receiving launch, without any forward bank. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Classical NNReal ENNReal

namespace IGBlueprint.Lib.N6_4

open IGBlueprint InteractingSLE InteractingSLE.LocalExt SupercriticalConformalCovariance
open IGBlueprint.Lib.N4_6HistoryRead IGBlueprint.Lib.N4_6HistoryRotation
open IGBlueprint.Lib.N4_6ReceiveInverse IGBlueprint.Lib.N4_6CommonReceiver
open IGBlueprint.Lib.N4_6PoleSelection IGBlueprint.Lib.N4_6PostForward
open IGBlueprint.Lib.N4_6MatchedAccess IGBlueprint.Lib.N4_6RegularBase
open IGBlueprint.Lib.N4_6OpeningExtension IGBlueprint.Lib.N4_6ForwardLaunchExt
open IGBlueprint.Lib.N4_6ForwardMarks IGBlueprint.Lib.N4_6ForwardCoord
open IGBlueprint.Lib.N4_6ForwardLimit IGBlueprint.Lib.N4_6LaunchGeometry
open IGBlueprint.Lib.N4_6PhysicalClosed IGBlueprint.Lib.N4_6AdjustedAccess
open IGBlueprint.Lib.N4_6PostPhys
open IGBlueprint.Lib.N4_6ReceiveCoord
open IGBlueprint.Lib.N4_6BankAccess IGBlueprint.Lib.N4_6PhysicalConformal
open IGBlueprint.Lib.N4_6ComponentLive IGBlueprint.Lib.N4_6ObservedArc
open IGBlueprint.Lib.N4_6BankGeometry
open QuantumZipper (Hbar fwdHull)

/-- **Matched interior chart codes.** -/
theorem int_matched_chart_codes {C : Cap} {A B : BankView} {v : ℝ} {s : Side}
    (hA : A.good C v s) (hB : B.good C v s)
    {i : IntChartIndex C} {D : IntDiskCharts C A i.1} {D' : IntDiskCharts C B i.1}
    (R : IntReceiverCharts C A A.w i D) (S : IntReceiverCharts C B B.w i D')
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
  have hpc : IsConformalBijection P QuantumZipper.H U :=
    receiveInverse_conformal hΨ hβ (poleRotation_norm _)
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

/-- **Interior bank geometry.** A reflected access at an interior opening
gives the opening launch extension and the normalized opening of the actual
receiving launch; there is no forward bank. -/
theorem int_bank_geometry {C : Cap} {A : BankView} {v : ℝ} {s : Side}
    (hA : A.good C v s)
    {a : Stage} (ha : a.generated) (hW : Continuous a.W) (h0 : a.W 0 = 0)
    {t : ℝ≥0} (ht0 : 0 < t) (ht : (t : ℝ≥0∞) < a.life)
    {U : Set ℂ} (hUC : U ⊆ points C.inside)
    (hLive : MapsTo (localCoord A.f) U (QuantumZipper.H \ fwdHull a.toDrive.realDriver t))
    {ψ Ψ : ℂ → ℂ} (hψ : IsConformalBijection ψ U (ball 0 1))
    (hΨ : IsConformalBijection Ψ (ball 0 1) U) (hI : ∀ z ∈ U, Ψ (ψ z) = z)
    (A₀ : ReflectedAccess C A a t U ψ)
    {β γ : ℂ} (hβ : ‖β‖ = 1) (hγ : ‖γ‖ = 1) (hβ0 : β*A₀.G 0 = -1) (hγ0 : -γ ≠ 1) :
    Nonempty (BankGeometry C A a t U ∅ (receiveInverse β γ Ψ) (receiveCoord β γ ψ)) := by
  let Q := receiveCoord β γ ψ
  have hPzip (z : ℂ) (hz : z ∈ ball (0 : ℂ) A₀.r ∩ QuantumZipper.H) :
      A.f (pt (postPhys C A a t z)) = a.zipChart t (pt z) :=
    (A₀.zip z ⟨hz.1,le_of_lt (show 0 < z.im from hz.2)⟩).2
  obtain ⟨δ,hδ,E₀,P₀,hE₀d,hE₀0,hE₀e,hE₀real,hP₀c,hP₀e,-⟩ :=
    opening_extension hA ha hW h0 ht0 ht hUC hLive hψ hΨ hI A₀.rpos A₀.physicalContinuous
      A₀.physicalMaps hPzip A₀.Gd A₀.Ge A₀.Greal hβ hγ hβ0 hγ0
  obtain ⟨hPd,hPi⟩ := postPhys_conformal hA ha hW h0 ht0 ht inter_subset_right
    (A₀.physicalMaps.mono subset_rfl hUC) hPzip
  have hGm := (hψ.2.mapsTo.comp A₀.physicalMaps).congr A₀.Ge.symm
  have hGi := (hψ.2.injOn.comp hPi A₀.physicalMaps).congr A₀.Ge.symm
  have hn : γ*(β*A₀.G 0) ≠ 1 := by rw [hβ0,mul_neg_one]; exact hγ0
  obtain ⟨ρ,hρ,hρr,hQ₀d,-,-,-⟩ := adjusted_access A₀.rpos A₀.Gd A₀.Greal hGm hGi hβ hγ hn
  let G := receiveCoord β γ A₀.G
  have hsub := inter_subset_inter (ball_subset_ball hρr : ball (0 : ℂ) ρ ⊆ ball 0 A₀.r)
    (subset_rfl : QuantumZipper.H ⊆ QuantumZipper.H)
  have hGe : EqOn G (Q ∘ postPhys C A a t) (ball 0 ρ ∩ QuantumZipper.H) := by
    intro z hz
    unfold G Q receiveCoord
    rw [A₀.Ge (hsub hz)]
    rfl
  have hG0 : G 0 = 0 := by simp [G,receiveCoord,hβ0]
  have hPb (p : ℝ) (hp' : (p : ℂ) ∈ ball (0 : ℂ) ρ) : postPhys C A a t p ∉ U := by
    have hh := A₀.zip p ⟨ball_subset_ball hρr hp',by simp [Hbar]⟩
    exact postPhys_real_outside (v := v) (s := s) ha hW h0 ht0 ht hLive hh.2
      (fun h => hA.2.2.2.2.1 ⟨_,hh.1,h⟩)
  exact ⟨⟨δ,hδ,E₀,P₀,hE₀d,hE₀0,hE₀e,hE₀real,hP₀c,hP₀e,
    ρ,hρ,G,hQ₀d.continuousOn,hG0,hGe,
    A₀.physicalContinuous.mono (inter_subset_inter (ball_subset_ball hρr) subset_rfl),
    A₀.physicalMaps.mono hsub subset_rfl,hPb,fun y hy => absurd hy (notMem_empty y)⟩⟩

end IGBlueprint.Lib.N6_4

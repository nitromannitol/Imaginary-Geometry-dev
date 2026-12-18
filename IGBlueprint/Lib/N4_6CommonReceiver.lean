import IGBlueprint.Lib.N4_6ReceiverCharts
import IGBlueprint.Lib.N4_6LaunchLift
import IGBlueprint.Lib.N4_6ActualRotation

/-! Uniqueness of the normalized disk, the inverse half-plane coordinate,
and the actual lifted argument on the common physical component. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Classical ComplexOrder NNReal ENNReal

namespace IGBlueprint.Lib.N4_6CommonReceiver

open IGBlueprint InteractingSLE SupercriticalConformalCovariance
open IGBlueprint.Lib.N4_6ChartMeas IGBlueprint.Lib.N4_6ReceiveInverse
open IGBlueprint.Lib.N4_6ReceiveCoord IGBlueprint.Lib.N5_3LiftBase
open QuantumZipper (Hbar)
open QuantumZipper.CA

/-- Two inverses of the same normalized disk coordinate agree on its disk. -/
theorem inverse_chart_eq {U : Set ℂ} {Φ Ψ Ψ' : ℂ → ℂ}
    (hΦ : IsConformalBijection Φ U (ball 0 1))
    (hI : ∀ z ∈ U, Ψ (Φ z) = z) (hI' : ∀ z ∈ U, Ψ' (Φ z) = z) :
    EqOn Ψ Ψ' (ball 0 1) := by
  intro z hz
  obtain ⟨u,hu,rfl⟩ := hΦ.2.surjOn hz
  rw [hI u hu,hI' u hu]

/-- The explicit normalized inverses of a common disk chart coincide on
the whole upper half-plane, since their arguments remain in the disk. -/
theorem receiveInverse_eq {Ψ Ψ' : ℂ → ℂ} (he : EqOn Ψ Ψ' (ball 0 1))
    {β γ : ℂ} (hβ : ‖β‖ = 1) (hγ : ‖γ‖ = 1) :
    EqOn (receiveInverse β γ Ψ) (receiveInverse β γ Ψ') QuantumZipper.H := by
  intro z hz
  unfold receiveInverse
  apply he
  have hd : (cayleyInv (-γ)).im = 0 := by rw [im_cayleyInv,norm_neg,hγ]; norm_num
  have hz' : z+cayleyInv (-γ) ∈ QuantumZipper.H := by
    change 0 < (z+cayleyInv (-γ)).im
    rw [add_im,hd,add_zero]
    exact hz
  have hc := bijOn_cayley_H.1 hz'
  rw [mem_ball_zero_iff] at hc ⊢
  rw [norm_mul,norm_inv,hβ,inv_one,one_mul,norm_mul,norm_inv,hγ,inv_one,one_mul]
  exact hc

/-- Independently Borel-selected argument lifts with the same principal
normalization at i give the same physical field correction. -/
theorem normalized_lifts_eq {P P' : ℂ → ℂ} (he : EqOn P P' QuantumZipper.H)
    {θ θ' : ℂ → ℝ} (hθ : Lift QuantumZipper.H P θ) (hθ' : Lift QuantumZipper.H P' θ')
    (h0 : θ I = Complex.arg (deriv P I)) (h0' : θ' I = Complex.arg (deriv P' I)) :
    EqOn θ θ' QuantumZipper.H := by
  have hI : I ∈ QuantumZipper.H := by change 0 < I.im; simp
  have hd : EqOn (deriv P) (deriv P') QuantumZipper.H :=
    fun z hz => he.deriv QuantumZipper.isOpen_H hz
  have h0eq : θ I = θ' I := by rw [h0,h0',hd hI]
  refine arg_lifts_eqOn (convex_halfSpace_im_gt 0).isPreconnected hθ.1 hθ'.1 hθ.2 ?_ hI h0eq
  intro z hz
  rw [hd hz]
  exact hθ'.2 z hz

end IGBlueprint.Lib.N4_6CommonReceiver

import IGBlueprint.Lib.N28_2ReceivingSlit
import IGBlueprint.Lib.N62_4DiskLiftMatch
import IGBlueprint.Lib.N62_4NormalizedLog
import IGBlueprint.Lib.N62_4TransitionLift
import IGBlueprint.Lib.N29_1Deck

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped ComplexConjugate ComplexOrder

namespace IGBlueprint.Lib.N28_2
open IGBlueprint N62_4

/-- The normalized holomorphic disk derivative lift equals the
continued receiving lift plus the disk chart lift, with exactly
the one common integer turn subtracted. -/
theorem calibrated_disk_lift {U : Set ℂ} (ho : IsOpen U) (hUH : U∩QuantumZipper.H=QuantumZipper.H)
    {P F : ℂ→ℂ} {α : ℂ→ℝ}
    (hPd : DifferentiableOn ℂ P (ball 0 1)) (hPi : InjOn P (ball 0 1))
    (hP0 : P 0=0) (hPp : 0<deriv P 0)
    (hPs : ∀ z∈ball (0:ℂ) 1,P (conj z)=conj (P z))
    (hPm : MapsTo P (ball 0 1) U) {θ : ℂ→ℂ}
    (hθd : DifferentiableOn ℂ θ (ball 0 1))
    (hθexp : ∀ z∈ball (0:ℂ) 1,exp (θ z)=deriv P z)
    (hθs : ∀ z∈ball (0:ℂ) 1,θ (conj z)=conj (θ z))
    (hFd : DifferentiableOn ℂ F U) (hFi : InjOn F U) (hFp : 0<deriv F 0)
    (hFs : ∀ z∈U,F (conj z)=conj (F z))
    (hα : Lift QuantumZipper.H F α) {n : ℤ}
    (hlim : Tendsto α (𝓝[QuantumZipper.H] 0) (𝓝 ((n:ℝ)*fullTurn))) :
    ∃ η : ℂ→ℂ, DifferentiableOn ℂ η (ball 0 1) ∧
      (∀ z∈ball (0:ℂ) 1,exp (η z)=deriv (F∘P) z) ∧
      (∀ m : ℕ,(iteratedDeriv m η 0).im=0) ∧
      ∀ z∈halfDisk 1,(η z).im=(θ z).im+α (P z)-(n:ℝ)*fullTurn := by
  have hFPd := hFd.comp hPd hPm
  have hFPi := hFi.comp hPi hPm
  have hFPp : 0<deriv (F∘P) 0 := by
    have hP := (hPd.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasDerivAt
    have hF := (hFd.differentiableAt (ho.mem_nhds (hPm (mem_ball_self one_pos)))).hasDerivAt
    have h := hF.comp 0 hP
    rw [h.deriv,hP0]
    exact mul_pos hFp hPp
  have hFPs : ∀ z∈ball (0:ℂ) 1,(F∘P) (conj z)=conj ((F∘P) z) := by
    intro z hz
    exact (congrArg F (hPs z hz)).trans (hFs _ (hPm hz))
  obtain ⟨η,hηd,hηexp,hηs,hηjets⟩ := exists_normalized_log hFPd hFPi hFPp hFPs
  let a := fun z=>(θ z).im
  let b := fun z=>(η z).im
  let μ := fun z=>α z-(n:ℝ)*fullTurn
  have hμ : Lift (U∩QuantumZipper.H) F μ := by
    rw [hUH]
    refine ⟨hα.1.sub_const _,?_⟩
    intro z hz
    have he : μ z=α z+((-n:ℤ):ℝ)*fullTurn := by dsimp [μ];push_cast;ring
    rw [he]
    exact (N29_1.argOf_add_int_mul (-n)).2 (hα.2 z hz)
  have hPUpper : MapsTo P (halfDisk 1) (U∩QuantumZipper.H) :=
    fun z hz=>⟨hPm hz.2,symmetric_disk_upper hPd hPi hPp hPs ⟨hz.2,hz.1⟩⟩
  have hlim' : Tendsto μ (𝓝[U∩QuantumZipper.H] 0) (𝓝 0) := by
    rw [hUH]
    simpa only [μ,sub_self] using hlim.sub tendsto_const_nhds
  have h := disk_lift_match ho hFd hμ hPd hFPd hθd hηd hθexp hηexp hθs hηs
    (fun _ _=>rfl) hPUpper (q:=0) (by simp) (by simpa using hP0)
    (by simpa only [ofReal_zero] using hlim')
  refine ⟨η,hηd,hηexp,hηjets,?_⟩
  intro z hz
  have he := h hz
  change (η z).im-(θ z).im=α (P z)-(n:ℝ)*fullTurn at he
  linarith

end IGBlueprint.Lib.N28_2

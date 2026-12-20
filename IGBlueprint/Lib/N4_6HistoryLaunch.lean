import IGBlueprint.Lib.N4_6HistoryForward
import IGBlueprint.Lib.N4_6ReceiveInverse
import IGBlueprint.Lib.N4_6HistoryRotation
import IGBlueprint.Lib.N4_6LiftCode
import IGBlueprint.Lib.N4_6PoleSelection

/-! The normalized physical receiving inverse, its normalized derivative
lift, and the corresponding forward launch data are Borel functions of
the stopped history. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric
open scoped Classical NNReal ENNReal ComplexOrder

namespace IGBlueprint.Lib.N4_6HistoryLaunch

open IGBlueprint InteractingSLE InteractingSLE.LocalExt SupercriticalConformalCovariance
open IGBlueprint.Lib.N4_6HistoryRead IGBlueprint.Lib.N4_6HistoryRotation
open IGBlueprint.Lib.N4_6HistoryForward IGBlueprint.Lib.N4_6ReceiveInverse
open IGBlueprint.Lib.N4_6PrefixInverse IGBlueprint.Lib.N4_6LiftCode
open IGBlueprint.Lib.N4_6Component IGBlueprint.Lib.N4_6PoleSelection
open IGBlueprint.Lib.N4_6PostForward
open QuantumZipper (Hbar fwdHull)

/-- Normalized inverse and its lift read from a single stopped prefix, with
a prescribed countable pole parameter. -/
theorem exists_history_normalization_with_lift {C : Cap} (hC : C.valid) {A : BankView} {v : ℝ} {s : Side}
    (hA : A.good C v s) {V : Set ℂ} (hV : IsOpen V) (hVsc : IsSimplyConnected V)
    (hsub : V ⊆ points C.inside) (hproper : V ≠ univ) (probe : ℂ) (q : ℚ) (nL nR : ℕ) :
    let Ω := DrivingHist nL nR
    ∃ Φ Ψ : Curve → ℂ → ℂ, ∃ P : Ω → ℂ → ℂ, ∃ θ : Ω → ℂ → ℝ,
      Measurable (fun p : Curve × ℂ => Φ p.1 p.2) ∧
      Measurable (fun p : Curve × ℂ => Ψ p.1 p.2) ∧
      Measurable (fun p : Ω × ℂ => P p.1 p.2) ∧
      Measurable (fun p : Ω × ℂ => θ p.1 p.2) ∧
      (∀ c, c.start = pt 0 → pole ∉ c.trace → probe ∈ localOff V A c →
        let U := connectedComponentIn (localOff V A c) probe
        IsConformalBijection (Φ c) U (ball 0 1) ∧ Φ c probe = 0 ∧ 0 < deriv (Φ c) probe ∧
          (∀ z ∉ U, Φ c z = 0) ∧ IsConformalBijection (Ψ c) (ball 0 1) U ∧
          (∀ z ∈ U, Ψ c (Φ c z) = z)) ∧
      (∀ y, P y = receiveInverse (- (histOpening C A Φ y)⁻¹) (poleRotation q) (Ψ (histPrefix y))) ∧
      (∀ y, DifferentiableOn ℂ (P y) QuantumZipper.H → InjOn (P y) QuantumZipper.H → Lift QuantumZipper.H (P y) (θ y) ∧ θ y Complex.I = Complex.arg (deriv (P y) Complex.I)) := by
  let Ω := DrivingHist nL nR
  obtain ⟨Φ,Ψ,hΦm,hΨm,hΦ⟩ := exists_prefix_inverse hC hA hV hVsc hsub hproper probe
  let β (y : Ω) := - (histOpening C A Φ y)⁻¹
  have hβm : Measurable β := (measurable_histOpening hC hA hΦm).inv.neg
  let Ξ (y : Ω) := Ψ (histPrefix y)
  have hΞm : Measurable fun p : Ω × ℂ => Ξ p.1 p.2 :=
    hΨm.comp (((measurable_histPrefix nL nR).comp measurable_fst).prodMk measurable_snd)
  let P (y : Ω) := receiveInverse (β y) (poleRotation q) (Ξ y)
  have hPm : Measurable fun p : Ω × ℂ => P p.1 p.2 :=
    measurable_receiveInverse (Ω := Ω) (Ψ := Ξ) (β := β) (γ := fun _ : Ω => poleRotation q) hΞm hβm measurable_const
  obtain ⟨θ,hθm,hθ⟩ := exists_normalized_physical_lift_code (Ω := Ω) (F := P) hPm
  refine ⟨Φ,Ψ,P,fun y z => θ (y,z),hΦm,hΨm,hPm,hθm,?_,fun y => rfl,fun y hd hi => hθ y hd hi⟩
  intro c hc hf hp
  obtain ⟨hF,h0,hd,hz,hG,hI,-⟩ := hΦ c hc hf hp
  exact ⟨hF,h0,hd,hz,hG,hI⟩

/-- Normalized inverse and its lift read from a single stopped prefix, with
a prescribed countable pole parameter. -/
theorem exists_history_normalization {C : Cap} (hC : C.valid) {A : BankView} {v : ℝ} {s : Side}
    (hA : A.good C v s) {V : Set ℂ} (hV : IsOpen V) (hVsc : IsSimplyConnected V)
    (hsub : V ⊆ points C.inside) (hproper : V ≠ univ) (probe : ℂ) (q : ℚ) (nL nR : ℕ) :
    let Ω := DrivingHist nL nR
    ∃ Φ Ψ : Curve → ℂ → ℂ, ∃ P : Ω → ℂ → ℂ, ∃ θ : Ω → ℂ → ℝ,
      Measurable (fun p : Curve × ℂ => Φ p.1 p.2) ∧
      Measurable (fun p : Curve × ℂ => Ψ p.1 p.2) ∧
      Measurable (fun p : Ω × ℂ => P p.1 p.2) ∧
      Measurable (fun p : Ω × ℂ => θ p.1 p.2) ∧
      (∀ c, c.start = pt 0 → pole ∉ c.trace → probe ∈ localOff V A c →
        let U := connectedComponentIn (localOff V A c) probe
        IsConformalBijection (Φ c) U (ball 0 1) ∧ Φ c probe = 0 ∧ 0 < deriv (Φ c) probe ∧
          (∀ z ∉ U, Φ c z = 0) ∧ IsConformalBijection (Ψ c) (ball 0 1) U ∧
          (∀ z ∈ U, Ψ c (Φ c z) = z)) ∧
      (∀ y, P y = receiveInverse (- (histOpening C A Φ y)⁻¹) (poleRotation q) (Ψ (histPrefix y))) ∧
      (∀ y, DifferentiableOn ℂ (P y) QuantumZipper.H → InjOn (P y) QuantumZipper.H → Lift QuantumZipper.H (P y) (θ y)) := by
  obtain ⟨Φ,Ψ,P,θ,hΦ,hΨ,hP,hθ,hC₀,hP₀,hL⟩ :=
    exists_history_normalization_with_lift hC hA hV hVsc hsub hproper probe q nL nR
  exact ⟨Φ,Ψ,P,θ,hΦ,hΨ,hP,hθ,hC₀,hP₀,fun y hd hi => (hL y hd hi).1⟩

/-- The forward coordinate and its argument composed with any Borel
physical inverse can be read jointly from the history on the live domain. -/
theorem exists_history_launch {C : Cap} {A : BankView} {v : ℝ} {s : Side}
    (hA : A.good C v s) {nL nR : ℕ} {P : DrivingHist nL nR → ℂ → ℂ}
    {θ : DrivingHist nL nR → ℂ → ℝ}
    (hPm : Measurable fun p : DrivingHist nL nR × ℂ => P p.1 p.2)
    (hθm : Measurable fun p : DrivingHist nL nR × ℂ => θ p.1 p.2) :
    let Ω := DrivingHist nL nR
    ∃ F : Ω → ℂ → ℂ, ∃ L : Ω → ℂ → ℝ,
      Measurable (fun p : Ω × ℂ => F p.1 p.2) ∧
      Measurable (fun p : Ω × ℂ => L p.1 p.2) ∧
      ∀ y (a : Stage) (t : ℝ≥0), histChart y = N37_3.lchart a.toDrive.realDriver t →
        Continuous a.W → a.W 0 = 0 → ∀ z, P y z ∈ points C.inside →
        localCoord A.f (P y z) ∈ QuantumZipper.H \ fwdHull a.toDrive.realDriver t →
        F y z = postForward A a t (P y z) ∧
        L y z = θ y z + A.a (P y z) + N37_3.logTerm a.toDrive.realDriver t (postForward A a t (P y z)) := by
  let Ω := DrivingHist nL nR
  obtain ⟨G,hGm,hGe,-⟩ := exists_history_forward nL nR
  obtain ⟨B,hBm,hBe⟩ := exists_history_lift nL nR
  let C₀ (z : ℂ) := if z ∈ points C.inside then localCoord A.f z else 0
  let A₀ (z : ℂ) := if z ∈ points C.inside then A.a z else 0
  have hCm : Measurable C₀ :=
    hA.2.2.2.2.2.1.continuousOn.measurable_piecewise continuousOn_const C.inside.isOpen.measurableSet
  have hAm : Measurable A₀ :=
    hA.2.2.2.2.2.2.1.1.measurable_piecewise continuousOn_const C.inside.isOpen.measurableSet
  let F (y : Ω) (z : ℂ) := G y (C₀ (P y z))
  let L (y : Ω) (z : ℂ) := θ y z + A₀ (P y z) + B y (C₀ (P y z))
  have hFm : Measurable fun p : Ω × ℂ => F p.1 p.2 :=
    hGm.comp (measurable_fst.prodMk (hCm.comp hPm))
  have hLm : Measurable fun p : Ω × ℂ => L p.1 p.2 :=
    (hθm.add (hAm.comp hPm)).add (hBm.comp (measurable_fst.prodMk (hCm.comp hPm)))
  refine ⟨F,L,hFm,hLm,?_⟩
  intro y a t hy hW h0 z hz hlive
  let W := a.toDrive.realDriver
  have hW' : Continuous W := hW.comp continuous_real_toNNReal
  have hW0 : W 0 = 0 := by simpa [W,Drive.realDriver] using h0
  have hc := N37_3.isConformal_lchart hW' hW0 t.coe_nonneg
  have hdom : localCoord A.f (P y z) ∈ (histChart y).dom := by
    rw [hy,← SetLike.mem_coe,hc.coe_dom]
    change localCoord A.f (P y z) ∈ QuantumZipper.fwdMapInv W t '' QuantumZipper.H
    rw [QuantumZipper.RS.image_fwdMapInv_H hW' hW0 t.coe_nonneg]
    exact hlive
  refine ⟨?_,?_⟩
  · unfold F C₀
    rw [if_pos hz,hGe y _ hdom,hy]
    rfl
  · unfold L A₀ C₀
    rw [if_pos hz,if_pos hz,hBe y _ hdom,hy]
    have hcomp := unzip_postForward hW h0 hlive
    rw [← N37_3.lift_lchart (W := W) (t := t) (postForward A a t (P y z))]
    change θ y z + A.a (P y z) + (N37_3.lchart W t).2.2 (localCoord A.f (P y z)) = _
    rw [show (N37_3.lchart W t).2.1 (postForward A a t (P y z)) = localCoord A.f (P y z) from hcomp]

end IGBlueprint.Lib.N4_6HistoryLaunch

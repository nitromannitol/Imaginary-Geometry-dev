import IGBlueprint.Lib.N27_4_DiskExtension
import IGBlueprint.Lib.N27_4_DiskOrigin
import IGBlueprint.Lib.N27_4_DiskScaled

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.N27_4CapBoundary IGBlueprint.N27_4HeldCut
open QuantumZipper (Hbar)
open QuantumZipper.RS (shiftDrive)

theorem choose_scale {δ : ℝ} {g : GatePair} {p : CorridorNestSpec g δ}
    {Ψ : Fld p.obsWin → Curve × Curve} {w : Fld p.obsWin} {j : LocalRecSpec p} {Q : Stage}
    {P f : ℂ → ℂ} {S : Set ℂ} {a b : ℝ → ℂ} {X : ℝ → ℝ} {φ : ℝ → ℝ≥0} {s₀ t₀ t₁ σ : ℝ}
    {h : HeldCut σ Q P f j.D.cball S a b X φ s₀ t₀ t₁} {K' : Set ℂ} {U : ℂ → ℂ} {ε : ℝ}
    (d : DiskReading Ψ j w h K' U ε)
    (hd : DifferentiableOn ℂ P H) :
    ∃ (q : ℚ) (hq : 0 < (q : ℝ)) (J G : ℂ → ℂ),
      CapChart h K' (localRec_F Ψ (scaleSpec j q hq) w) G ∧ CapInverse J G ε q ∧
      InjOn J (ball 0 (2*ε)) ∧ MapsTo J (halfDisk (2*ε)) H ∧
      (∀ z ∈ ball (0 : ℂ) (2*ε), z.im = 0 → (J z).im = 0) ∧
      MapsTo J (ball 0 (capRatio*ε)) (ball (J 0) ((q : ℝ)/4)) := by
  obtain ⟨J, hJd, hJi, hJe, hJu, hJr, hJl⟩ := disk_extension d
  have h0b : (0:ℂ) ∈ ball (0:ℂ) (2*ε) := mem_ball_self (by linarith [d.pos])
  have h0 : J 0 = (localRec_xTip Ψ j w : ℂ) :=
    disk_origin d hd (hJd.continuousOn.continuousAt (isOpen_ball.mem_nhds h0b)) hJe (hJr 0 h0b (by simp))
  obtain ⟨q, hq, hs, hm⟩ := cap_scale d.pos hJd hJi
  obtain ⟨G, hG⟩ := cap_inverse d.pos hJd hJi hJu hJr hJl hq hs
  have eK : localRec_Kpre Ψ (scaleSpec j q hq) w = localRec_Kpre Ψ j w := rfl
  have et : localRec_tRec Ψ (scaleSpec j q hq) w = localRec_tRec Ψ j w := rfl
  have ex : localRec_xTip Ψ (scaleSpec j q hq) w = localRec_xTip Ψ j w := rfl
  have d' : DiskReading Ψ (scaleSpec j q hq) w h K' U ε := by
    refine ⟨?_, d.pos, d.compact, d.small, d.maps, d.cont, d.diff, d.eq, ?_, ?_, ?_⟩
    · rw [eK]; exact d.pre
    · rw [et]; exact d.tip
    · rw [eK]; exact d.live
    · rw [eK]; exact d.bank
  exact ⟨q, hq, J, G, disk_scaled d' hJi (by rw [eK]; exact hJe) (by rw [ex]; exact h0) hG, hG, hJi, hJu, hJr, hm⟩

end IGBlueprint.Lib.N27_4

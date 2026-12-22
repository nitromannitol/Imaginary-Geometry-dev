import IGBlueprint.Lib.N27_4_CoverDefs
import IGBlueprint.Lib.N27_4_DiskCode

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.N27_4CapBoundary IGBlueprint.N27_4HeldCut
open QuantumZipper (Hbar)
open QuantumZipper.RS (shiftDrive)

theorem DiskReading.inj {δ : ℝ} {g : GatePair} {p : CorridorNestSpec g δ}
    {Ψ : Fld p.obsWin → Curve × Curve} {w : Fld p.obsWin} {j : LocalRecSpec p} {Q : Stage}
    {P f : ℂ → ℂ} {S : Set ℂ} {a b : ℝ → ℂ} {X : ℝ → ℝ} {φ : ℝ → ℝ≥0} {s₀ t₀ t₁ σ : ℝ}
    {h : HeldCut σ Q P f j.D.cball S a b X φ s₀ t₀ t₁} {K' : Set ℂ} {U : ℂ → ℂ} {ε : ℝ}
    (d : DiskReading Ψ j w h K' U ε) :
    InjOn (diskCode j ∘ U) (shoreDisk (2*ε)) ∧
      ∀ x : ℝ, |x| < 2*ε → diskCode j (U x) ∉ H \ fillH (localRec_Kpre Ψ j w) := by
  have hc := disk_code j
  have hl : LeftInvOn (diskBack j) (diskCode j) j.D.ball := hc.2.2.2.2.1
  have hmem : ∀ z ∈ shoreDisk (2*ε), U z ∈ j.D.ball := fun z hz => d.small (d.maps hz)
  refine ⟨fun z hz z' hz' e => ?_, fun x hx hcon => ?_⟩
  · have hU : U z = U z' := by
      rw [← hl (hmem z hz), ← hl (hmem z' hz')]; exact congrArg (diskBack j) e
    have h1 : h.shore z = h.shore z' := by rw [← d.eq z hz, ← d.eq z' hz', hU]
    have hin : ∀ y ∈ shoreDisk (2*ε), y ∈ {ζ | ζ ∈ Hbar ∧ h.shore ζ ∈ f '' j.D.cball} :=
      fun y hy => ⟨hy.1, U y, Metric.ball_subset_closedBall (hmem y hy), d.eq y hy⟩
    exact h.shore_inj (hin z hz) (hin z' hz') h1
  · have hxs : (x:ℂ) ∈ shoreDisk (2*ε) :=
      ⟨by simp, by rwa [Complex.norm_real, Real.norm_eq_abs]⟩
    refine d.bank _ hcon x ?_
    rw [hl (hmem _ hxs)]
    exact d.eq _ hxs

end IGBlueprint.Lib.N27_4

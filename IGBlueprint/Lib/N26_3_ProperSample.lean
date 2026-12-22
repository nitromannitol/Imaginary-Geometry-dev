import IGBlueprint.Lib.N26_3_Types
import IGBlueprint.Lib.N30_2AroundBase
import IGBlueprint.S22

/-! 26.3: the sampled ray of a proper domain is stopped and geometric at every exhaustion level. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real NNReal ENNReal Classical
namespace IGBlueprint.Lib.N26_3
open IGBlueprint IGBlueprint.Lib

theorem proper_sample {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {b : Background} {k θ : ℝ} {z : ℂ} {h : Ω → Fld b.U} {γ : Ω → Ray}
    (hk : flowing k) (hf : b.fits (.flow k 0 0)) (hu : b.U ≠ ⊤)
    (hs : RaySample b (.flow k 0 0) P z θ h γ) :
    let V := around b.U z
    let m := fun w => b.m (w + z) + θ * (Seed.flow k 0 0).σ
    properData V m ∧ Exhausts V (exhauster V) ∧
      Maximal (.flow k 0 0) V m (exhauster V) (maximal (.flow k 0 0) V m) ∧
      ∀ᵐ x ∂P, ∀ n, (γ x n).stoppedAt (exhauster V n) ∧
        (γ x n).geometricTo (Ray.endTime V (γ x) n) := by
  intro V m
  have hproper : properData V m := by
    rcases hf.1 with ⟨hG, _, hharm, _⟩ | ⟨hU, _, _⟩
    · exact N30_2Around.properData_around _ hG hu hf.2.1 hharm hs.1
    · exact absurd hU hu
  have hp : (Seed.flow k 0 0).good := N26_1.flow_seed_good hk
  have h22 := n22_1 (Seed.flow k 0 0) V m hp hproper
  have hE : Exhausts V (exhauster V) := Classical.epsilon_spec h22.2.1
  have hJ : Maximal (.flow k 0 0) V m (exhauster V) (maximal (.flow k 0 0) V m) :=
    Classical.epsilon_spec (h22.2.2.1 (exhauster V) hE).exists
  refine ⟨hproper, hE, hJ, ?_⟩
  have hlevel : ∀ n, ∀ᵐ y ∂maximal (.flow k 0 0) V m, (y.1 n).stoppedAt (exhauster V n) ∧
      (y.1 n).geometricTo (Ray.endTime V y.1 n) := by
    intro n
    have hX : ExitPrescription (.flow k 0 0) m (exhauster V n)
        (exitJoint (.flow k 0 0) m (exhauster V n) V) :=
      Classical.epsilon_spec (h22.1 _ (hE.1 n).1).1.exists
    have h2 : ∀ᵐ x ∂exitJoint (.flow k 0 0) m (exhauster V n) V,
        x.1.stoppedAt (exhauster V n) ∧ x.1.geometricTo (x.1.exitTime (exhauster V n)) := by
      filter_upwards [hX.2.1] with x hx
      exact ⟨hx.1, hx.2.1.1⟩
    have hlaw := hJ.2.2 n
    rw [← hlaw.2] at h2
    exact ae_of_ae_map hlaw.1 h2
  have hall := ae_all_iff.2 hlevel
  have hs2 := hs.2.2
  dsimp only at hs2
  rw [if_neg hu] at hs2
  rw [← hs2.2] at hall
  filter_upwards [ae_of_ae_map hs2.1 hall] with x hx using hx

end IGBlueprint.Lib.N26_3

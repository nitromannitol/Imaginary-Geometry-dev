import IGBlueprint.Lib.N27_4PocketCut
import IGBlueprint.Lib.N27_4CapFacts
import IGBlueprint.Lib.N27_4_DiskAtlas
import InteractingSLE.Foundations.Loewner.CapacityEstimates
import IGBlueprint.Lib.N27_4_ShoreReader

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.N27_4CapBoundary IGBlueprint.N27_4HeldCut
open QuantumZipper (Hbar)

theorem shore_tip {Q : Stage} {P f : ℂ → ℂ} {K S : Set ℂ}
    {a b : ℝ → ℂ} {X : ℝ → ℝ} {φ : ℝ → ℝ≥0} {s₀ t₀ t₁ σ : ℝ}
    (h : HeldCut σ Q P f K S a b X φ s₀ t₀ t₁)
    (hd : DifferentiableOn ℂ P H) {E : Set ℂ} {B M J g : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hc : IsPreconnected E) (hB : ContinuousOn B E) (hk : MapsTo B E (f '' K))
    (hi : InjOn B E) (hf : ∀ z ∈ E, ∀ x : ℝ, B z ≠ h.shore x)
    (hM : ContinuousOn M (shoreDisk r)) (hm : MapsTo M (halfDisk r) E)
    (hb : ∀ z ∈ shoreDisk r, B (M z) = h.shore z)
    (ht : Tendsto B (𝓝[E] (M 0)) (𝓝 (h.shore 0)))
    (hj : ContinuousAt J 0) (he : EqOn J (fun z => g (M z)) (halfDisk r)) :
    M 0 ∈ closure E ∧ Tendsto g (𝓝[E] (M 0)) (𝓝 (J 0)) := by
  haveI : (𝓝[H] (0:ℂ)).NeBot := neBot_nhdsWithin_H (by simp)
  have h0 : (0:ℂ) ∈ shoreDisk r := ⟨by simp, by simpa using hr⟩
  have hS : ∀ z ∈ halfDisk r, z ∈ shoreDisk r := fun z hz =>
    ⟨le_of_lt hz.1, mem_ball_zero_iff.1 hz.2⟩
  have hev : ∀ᶠ z in 𝓝[H] (0:ℂ), z ∈ halfDisk r := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (ball_mem_nhds (0:ℂ) hr)] with z hz hzb
    exact ⟨hz, hzb⟩
  have hMt : Tendsto M (𝓝[H] (0:ℂ)) (𝓝 (M 0)) :=
    (hM 0 h0).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨tendsto_id.mono_left nhdsWithin_le_nhds, hev.mono fun z hz => hS z hz⟩)
  have hcl : M 0 ∈ closure E := mem_closure_of_tendsto hMt (hev.mono fun z hz => hm hz)
  obtain ⟨z, hz⟩ := hev.exists
  have hne : (B '' E ∩ h.shore '' H).Nonempty :=
    ⟨B (M z), ⟨M z, hm hz, rfl⟩, ⟨z, hz.1, (hb z (hS z hz)).symm⟩⟩
  obtain ⟨L, hL, hLe, hLt⟩ := shore_reader h hd hc hB hk hf hne ht
  refine ⟨hcl, ?_⟩
  have hLH : Tendsto L (𝓝[E] (M 0)) (𝓝[H] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hLt, eventually_mem_nhdsWithin.mono fun w hw => hL hw⟩
  have hkey : ∀ᶠ w in 𝓝[E] (M 0), J (L w) = g w := by
    filter_upwards [hLH.eventually hev, self_mem_nhdsWithin] with w hw hwE
    have h1 : B (M (L w)) = B w := by rw [hb _ (hS _ hw), hLe w hwE]
    have h2 : M (L w) = w := hi (hm hw) hwE h1
    have h3 : J (L w) = g (M (L w)) := he hw
    rw [h3, h2]
  exact (hj.tendsto.comp hLt).congr' hkey

end IGBlueprint.Lib.N27_4

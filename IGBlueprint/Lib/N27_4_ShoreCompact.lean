import IGBlueprint.Lib.N27_4PocketCut
import IGBlueprint.Lib.N27_4CapFacts
import IGBlueprint.Lib.N27_4_DiskAtlas
import InteractingSLE.Foundations.Loewner.CapacityEstimates

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.N27_4CapBoundary IGBlueprint.N27_4HeldCut
open QuantumZipper (Hbar fwdMap fwdMapInv fwdHull)

theorem shore_compact {Q : Stage} {P f : ℂ → ℂ} {K S : Set ℂ}
    {a b : ℝ → ℂ} {X : ℝ → ℝ} {φ : ℝ → ℝ≥0} {s₀ t₀ t₁ σ : ℝ}
    (h : HeldCut σ Q P f K S a b X φ s₀ t₀ t₁) :
    IsCompact {z | z ∈ Hbar ∧ h.shore z ∈ f '' K} := by
  have hfK : IsCompact (f '' K) := h.K_cpt.image_of_continuousOn (h.f_cont.mono h.K_sub)
  have hHc : IsClosed Hbar := isClosed_le continuous_const Complex.continuous_im
  have hcl : IsClosed {z | z ∈ Hbar ∧ h.shore z ∈ f '' K} :=
    h.shore_cont.preimage_isClosed_of_isClosed hHc hfK.isClosed
  have hbdd : Bornology.IsBounded (Hbar ∩ P ⁻¹' (f '' K)) := by
    obtain ⟨B, hB, C, hC, hBC⟩ := mem_inf_iff_superset.1 (h.P_proper hfK.compl_mem_cocompact)
    obtain ⟨D, hD, hDB⟩ := mem_cocompact.1 hB
    refine hD.isBounded.subset fun z hz => ?_
    by_contra hn
    exact hBC ⟨hDB hn, mem_principal.1 hC hz.1⟩ hz.2
  obtain ⟨M, hM⟩ := hbdd.exists_norm_le
  obtain ⟨C, -, hC⟩ := WangWu.exists_norm_extendFrom_sub_le h.trace h.driver_cont h.driver_zero
    (φ t₁).coe_nonneg
  refine (isCompact_closedBall (0:ℂ) (M + C)).of_isClosed_subset hcl fun z hz => ?_
  have h1 := hM _ ⟨h.bdry_mem hz.1, show P _ ∈ f '' K from hz.2⟩
  have h2 := hC z hz.1
  have h3 := norm_le_norm_add_norm_sub
    (extendFrom QuantumZipper.H (fwdMapInv Q.toDrive.realDriver (φ t₁)) z) z
  rw [mem_closedBall_zero_iff]
  linarith

end IGBlueprint.Lib.N27_4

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

theorem shore_open {Q : Stage} {P f : ℂ → ℂ} {K S : Set ℂ}
    {a b : ℝ → ℂ} {X : ℝ → ℝ} {φ : ℝ → ℝ≥0} {s₀ t₀ t₁ σ : ℝ}
    (h : HeldCut σ Q P f K S a b X φ s₀ t₀ t₁)
    (hd : DifferentiableOn ℂ P H) : IsOpen (h.shore '' H) := by
  set V := Q.toDrive.realDriver with hV
  set g : ℂ → ℂ := fun z => P (fwdMapInv V (φ t₁) z) with hg
  have heq : EqOn h.shore g H := fun z hz => by
    change P (extendFrom QuantumZipper.H (fwdMapInv V (φ t₁)) z) = P (fwdMapInv V (φ t₁) z)
    rw [hV, h.bdry_of_mem hz]
  have hmap : MapsTo (fwdMapInv V (φ t₁)) H H := fun z hz =>
    (QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull h.driver_cont h.driver_zero
      (φ t₁).coe_nonneg hz).1
  have hdg : DifferentiableOn ℂ g H := hd.comp
    (QuantumZipper.RS.differentiableOn_fwdMapInv h.driver_cont h.driver_zero (φ t₁).coe_nonneg) hmap
  have hinj : InjOn g H := by
    intro z hz u hu he
    have h1 : fwdMapInv V (φ t₁) z = fwdMapInv V (φ t₁) u :=
      h.P_inj (Or.inl (hmap hz)) (Or.inl (hmap hu)) he
    have h2 := QuantumZipper.RS.fwdMap_fwdMapInv h.driver_cont h.driver_zero (φ t₁).coe_nonneg hz
    have h3 := QuantumZipper.RS.fwdMap_fwdMapInv h.driver_cont h.driver_zero (φ t₁).coe_nonneg hu
    rw [← hV] at h2 h3
    rw [← h2, ← h3, h1]
  have hpre : IsPreconnected H := (convex_halfSpace_im_gt 0).isPreconnected
  rw [heq.image_eq]
  rcases (hdg.analyticOnNhd N1_1.isOpen_H).is_constant_or_isOpen hpre with ⟨c, hc⟩ | hop
  · exfalso
    have h1 : Complex.I ∈ H := show 0 < Complex.I.im by simp
    have h2 : (2 * Complex.I) ∈ H := show 0 < (2 * Complex.I).im by simp
    have h3 := hinj h1 h2 (by rw [hc _ h1, hc _ h2])
    have h4 := congrArg Complex.im h3
    norm_num at h4
  · exact hop H Subset.rfl N1_1.isOpen_H

end IGBlueprint.Lib.N27_4

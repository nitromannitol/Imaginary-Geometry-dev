import IGBlueprint.Lib.N3_2GapCandidate
import InteractingSLE.Spec.Supplement.Q3ChainWord

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace IGBlueprint.Lib.N3_2
open IGBlueprint InteractingSLE QuantumZipper
open InteractingSLE.Supp8.BHMean

/-- On an unhit relative-chart bank the physical holder mean has
exactly the current flowed-word boundary value, including the relative
Loewner winding. The physical holder is allowed to have boundary
contacts with the completed neighbor. -/
theorem retained_bank_mean_limit {W : ℝ→ℝ} {η : ℝ→ℂ}
    (htr : IsLoewnerTrace W η) (hW : Continuous W) (hW0 : W 0=0)
    {t : ℝ} (ht : 0≤t) {G₀ G : ℂ→ℝ} {β₀ β : ℝ→ℝ} {J₀ J : Finset ℝ}
    (hG₀ : IsBoundedHarmonicExtension β₀ J₀ G₀)
    (hG : IsBoundedHarmonicExtension β J G)
    (hflow : IsFlowedWord β β₀ J J₀ (fwdMapInv W t) (fwdHull W t))
    {x : ℝ} (hx : x∉J)
    (hy : extendFrom H (fwdMapInv W t) (x:ℂ)∉closure (fwdHull W t))
    (hyJ : (extendFrom H (fwdMapInv W t) (x:ℂ)).re∉J₀) (χ : ℝ) :
    Tendsto (fun z=>G₀ (fwdMapInv W t z)-G z+
      χ*(logDerivFwd W t (fwdMapInv W t z)).im) (𝓝[H] (x:ℂ)) (𝓝 0) := by
  let y := extendFrom H (fwdMapInv W t) (x:ℂ)
  have hyim : y.im=0 := im_extendFrom_eq_zero_of_notMem_closure htr hW hW0 ht hy
  have hyr : y=(y.re:ℂ) := by apply Complex.ext <;> simp [hyim]
  have hlim : Tendsto (fwdMapInv W t) (𝓝[H] (x:ℂ)) (𝓝[H] y) :=
    tendsto_nhdsWithin_iff.2 ⟨(htr.hasBdryLimits hW hW0 ht).tendsto (show (x:ℂ)∈Hbar by simp [Hbar]),
      eventually_nhdsWithin_of_forall fun z hz=>QuantumZipper.RS.fwdMapInv_mem_H hW hW0 ht hz⟩
  have hyK : (y.re:ℂ)∉closure (fwdHull W t) := hyr ▸ hy
  have h₀ := hG₀.2.2 y.re hyJ
  have hL := tendsto_im_logDerivFwd_of_notMem_closure hW hW0 ht hyK
  rw [←hyr] at h₀ hL
  have h := ((h₀.comp hlim).sub (hG.2.2 x hx)).add ((hL.comp hlim).const_mul χ)
  have e : β x=β₀ y.re := hflow x hx hy hyJ
  rw [e,sub_self,mul_zero,add_zero] at h
  exact h

end IGBlueprint.Lib.N3_2

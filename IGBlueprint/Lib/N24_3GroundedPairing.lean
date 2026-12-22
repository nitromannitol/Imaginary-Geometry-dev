import IGBlueprint.Lib.N24_3LocalLaplacian
import IGBlueprint.Lib.N24_3Gaussian
import IGBlueprint.Lib.N24_3Chart
import IGBlueprint.Lib.N4_1NoiseTransport
import SupercriticalConformalCovariance.Reversal.Inverse

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory InnerProductSpace Laplacian
open scoped RealInnerProductSpace
namespace IGBlueprint.Lib.N24_3
open LQGMetric.MarkovZB LQGMetric.MarkovHarm
open IGBlueprint SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal
open SupercriticalConformalCovariance.Reversal LQGMetric N30_2EnergyTesting N30_2MultiplierRiesz
open InteractingSLE.GFF QuantumZipper.K3

/-- On the target survival window, the pushed source cutoff and the
target cutoff have normalized Laplacian difference equal to the
difference of their actual smooth source charges. -/
theorem grounded_difference_laplacian {c : InteriorChart} (hc : c.good)
    {e e' : PlaneRay} {s t k : ℝ} {m ψ ψ' : ℂ→ℝ}
    (hm : Harmonic (points c.U) m)
    (hb : e.hasBanks (Seed.flow k 0 0) s) (hb' : e'.hasBanks (Seed.flow k 0 0) t)
    (hψ : smooth ψ) (hψ' : smooth ψ')
    {D : Window} (hD : points D=points c.V\e'.trace t)
    (hMaps : MapsTo c.g (points D) (points c.U\e.trace s))
    {S T : Test c.V}
    (hS : ∀ z∈points D,S z=‖deriv c.g z‖^2*e.sourceTerm (Seed.flow k 0 0) s m ψ (c.g z))
    (hT : ∀ z∈points D,T z=e'.sourceTerm (Seed.flow k 0 0) t (c.imageMean k m) ψ' z)
    (hOpen : IsOpen (points c.U\e.trace s)) :
    let f := fun z=>ψ z*(e.mean (Seed.flow k 0 0) s z-m z)
    let f' := fun z=>ψ' z*(e'.mean (Seed.flow k 0 0) t z-c.imageMean k m z)
    let δ := fun z=>f (c.g z)-f' z
    ContDiffOn ℝ 2 δ (points D) ∧
      ∀ v : zsSub D,(∫ z,δ z*cmTestOn v z)=∫ z,v.1 z*(T z-S z) := by
  intro f f' δ
  have hg := (chart_bijections hc).2
  have hDV : points D⊆points c.V := by rw [hD];exact diff_subset
  have hgd := hg.1.mono hDV
  have hf : ContDiffOn ℝ 2 f (points c.U\e.trace s) := by
    intro z hz
    exact ((hψ.contDiffAt.mul ((_root_.HarmonicAt.analyticAt (hb.1 z hz.2)).contDiffAt.sub
      (_root_.HarmonicAt.analyticAt (hm z hz.1)).contDiffAt)).of_le (by norm_num)).contDiffWithinAt
  have hm' := image_mean_harmonic hc hm k
  have hf' : ContDiffOn ℝ 2 f' (points D) := by
    intro z hz
    have hz' : z∈points c.V\e'.trace t := hD ▸ hz
    exact ((hψ'.contDiffAt.mul ((_root_.HarmonicAt.analyticAt (hb'.1 z hz'.2)).contDiffAt.sub
      (_root_.HarmonicAt.analyticAt (hm' z hz'.1)).contDiffAt)).of_le (by norm_num)).contDiffWithinAt
  have hfc := hf.comp ((hgd.contDiffOn D.isOpen).restrict_scalars ℝ) hMaps
  have hδ : ContDiffOn ℝ 2 δ (points D) := hfc.sub hf'
  refine ⟨hδ,fun v=>?_⟩
  rw [local_negLap_pairing hδ v]
  apply integral_congr_ae
  exact ae_of_all _ fun z=>by
    show v.1 z*negLap δ z=v.1 z*(T z-S z)
    by_cases hz : z∈points D
    · have hgz := hMaps hz
      have hz' : z∈points c.V\e'.trace t := hD ▸ hz
      have hLap := negLap_comp_local hOpen D.isOpen hf hgd hMaps hz
      have he : negLap δ z=negLap (f∘c.g) z-negLap f' z := by
        have h1 := hfc.contDiffAt (D.isOpen.mem_nhds hz)
        have h2 := hf'.contDiffAt (D.isOpen.mem_nhds hz)
        rw [N22_1.negLap_eq_at (hδ.contDiffAt (D.isOpen.mem_nhds hz)),
          N22_1.negLap_eq_at h1,N22_1.negLap_eq_at h2,show Δ δ z=Δ (f∘c.g) z-Δ f' z from h1.laplacian_sub h2]
        ring
      rw [he,hLap,hS z hz,hT z hz,PlaneRay.sourceTerm,indicator_of_mem hz'.2,
        PlaneRay.sourceTerm,indicator_of_mem hgz.2]
      change _=v.1 z*(-negLap f' z-‖deriv c.g z‖^2*(-negLap f (c.g z)))
      ring
    · have hz0 : v.1 z=0 := image_eq_zero_of_notMem_tsupport (fun h=>hz (v.2.2.2 h))
      rw [hz0,zero_mul,zero_mul]

end IGBlueprint.Lib.N24_3

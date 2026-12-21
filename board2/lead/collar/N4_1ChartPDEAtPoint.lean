import IGBlueprint.Lib.N4_1ActualChartPDE
import InteractingSLE.Spec.Ito.Loewner
import QuantumZipper.Proofs.RS.GenerationBasic

/-! A single live upper point supplies the moving trajectory used in
the differential identity in a neighborhood of the given time. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
open InteractingSLE QuantumZipper ConformalImage
namespace IGBlueprint.Lib.N4_1

theorem chart_pde_of_live_point {W V : ℝ → ℝ} (hW : Continuous W) (hV : Continuous V)
    {J : Set ℝ} (hJ : IsOpen J) {O : Set ℂ} (hO : IsOpen O) (hconv : Convex ℝ O)
    {f : ℝ → ℂ → ℂ} (hf : ∀ t ∈ J, DifferentiableOn ℂ (f t) O)
    (hdf : ContinuousOn (fun p : ℝ × ℂ => deriv (f p.1) p.2) (J ×ˢ O))
    {φ : ℂ → ℂ} {s : ℝ → ℝ} (hs : ContinuousOn s J)
    (heq : ∀ t ∈ J, ∀ p ∈ H \ fwdHull W t, gmap W t p ∈ O →
      gmap V (s t) (φ p) = f t (gmap W t p))
    {t : ℝ} (ht : t ∈ J) (ht0 : 0 < t) (hst : 0 < s t)
    {p z : ℂ} (hp : p ∈ H \ fwdHull W t) (hp' : φ p ∈ H \ fwdHull V (s t))
    (hz : z ∈ O) (hpg : gmap W t p = z)
    (hdriver : f t (W t : ℂ) = (V (s t) : ℂ))
    (hclock : HasDerivAt s ((deriv (f t) (W t)).re ^ 2) t)
    (hreal : (deriv (f t) (W t)).im = 0) :
    HasDerivAt (fun r => f r z)
      (2 * deriv (f t) (W t) ^ 2 / (f t z - f t (W t)) - 2 * deriv (f t) z / (z-W t)) t := by
  obtain ⟨hpH,T₁,hT₁,u,hu⟩ := (FwdHolo.mem_compl_fwdHull_iff ht0.le).1 hp
  obtain ⟨hqH,S₁,hS₁,v,hv⟩ := (FwdHolo.mem_compl_fwdHull_iff hst.le).1 hp'
  let T := (t+T₁)/2
  let S := (s t+S₁)/2
  have hT : t < T := by dsimp [T]; linarith
  have hS : s t < S := by dsimp [S]; linarith
  have hpT : p ∈ H \ fwdHull W T := (FwdHolo.mem_compl_fwdHull_iff (ht0.le.trans hT.le)).2 ⟨hpH,T₁,by dsimp [T]; linarith,u,hu⟩
  have hqS : φ p ∈ H \ fwdHull V S := (FwdHolo.mem_compl_fwdHull_iff (hst.le.trans hS.le)).2 ⟨hqH,S₁,by dsimp [S]; linarith,v,hv⟩
  have hpc : ContinuousOn (fun r => gmap W r p) (Ioo 0 T) :=
    ((Ito.continuousOn_fwdMap_time' hW (ht0.le.trans hT.le) hpT).add (continuous_ofReal.comp hW).continuousOn).mono Ioo_subset_Icc_self
  let J₁ := Ioo (0 : ℝ) T ∩ (fun r => gmap W r p) ⁻¹' O
  let J₂ := J ∩ s ⁻¹' Ioo 0 S
  let J' := J₁ ∩ J₂
  have hJ₁ : IsOpen J₁ := hpc.isOpen_inter_preimage isOpen_Ioo hO
  have hJ₂ : IsOpen J₂ := hs.isOpen_inter_preimage hJ isOpen_Ioo
  have hJ' : IsOpen J' := hJ₁.inter hJ₂
  have htm : t ∈ J' := ⟨⟨⟨ht0,hT⟩,by simpa [hpg] using hz⟩,⟨ht,hst,hS⟩⟩
  have hsJ : J' ⊆ J := fun r hr => hr.2.1
  have hJT : J' ⊆ Ioo 0 T := fun r hr => hr.1.1
  have hm : MapsTo (fun r => gmap W r p) J' O := fun r hr => hr.1.2
  have hsm : MapsTo s J' (Ioo 0 S) := fun r hr => hr.2.2
  have he : ∀ r ∈ J', gmap V (s r) (φ p) = f r (gmap W r p) := fun r hr =>
    heq r (hsJ hr) p ⟨hpH,fun h => hpT.2 (fwdHull_mono.1 (hJT hr).2.le h)⟩ (hm hr)
  have h := actual_chart_pde hW hV hJ' hO hconv (fun r hr => hf r (hsJ hr))
    (hdf.mono (prod_mono hsJ subset_rfl)) hpT hqS hJT hsm hm he htm hdriver hclock hreal
  simpa only [hpg] using h

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.chart_pde_of_live_point

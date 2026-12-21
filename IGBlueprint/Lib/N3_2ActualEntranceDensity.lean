import IGBlueprint.Lib.N3_2FrozenExtendedContinuity
import InteractingSLE.Spec.ZhanGT4.DualSeedRowIdAxis

set_option autoImplicit false
noncomputable section
open Complex Set Filter Topology
namespace IGBlueprint.Lib.N3_2
open InteractingSLE.ZhanGT4 QuantumZipper

/-- The exact first-axis normalization of the small-kappa density.
The native entrance factors identify the initial own map with the
actual frozen chart, so the regularized density is literally one. -/
theorem actual_entrance_extended_density {k ρ p S T y : ℝ}
    (hk : 0<k) (hk4 : k<4) (hρ : 0≤ρ) (hp : 0<p)
    {W₁ W₂ a U V₁ V₂ : ℝ→ℝ}
    (h : OwnData W₁ (fwdHull W₂ y) (frzChart W₂ y) S a U)
    (hW₂ : Continuous W₂) {u : ℝ→ℂ} (hu : IsForwardSol W₂ (0:ℂ) T u)
    (hy : y∈Icc 0 T) (hV₁ : V₁ 0=0) (hgap : V₂ y<W₂ y)
    (hremote : originalTargetRead W₂ 0 y<V₂ y)
    (hJ : 0<(deriv (fwdMap W₂ y) 0).re) {r : ℝ} (hr : 0<r)
    (hclear : Disjoint (ball (W₁ 0:ℂ) r) ((fun z=>fwdMap W₁ 0 z+W₁ 0) '' fwdHull W₂ y)) :
    let d := intermediateCornerAt W₁ U a V₁ (frzChart W₂ y) (V₂ y) (W₂ y) 0
    let L₁ := dslope (fun z : ℝ=>(ownExt W₁ U a (frzChart W₂ y) 0 z).re) (W₁ 0) (V₁ 0)
    let L₂ := (d.O-d.C)/(W₂ y-V₂ y)
    let r₁ := intermediateOneFactorExt k ρ |W₁ 0-originalTargetRead W₁ p 0|
      |V₁ 0-originalTargetRead W₁ p 0| (deriv (fwdMap W₁ 0) p).re
    let r₂ := intermediateOneFactorExt k ρ |W₂ y-originalTargetRead W₂ 0 y|
      |V₂ y-originalTargetRead W₂ 0 y| (deriv (fwdMap W₂ y) 0).re
    cornerDensityExt k ρ p r₁ r₂ L₁ L₂ d=1 := by
  intro d L₁ L₂ r₁ r₂
  let z := originalTargetRead W₂ 0 y
  let J := (deriv (fwdMap W₂ y) 0).re
  let g := W₂ y-z
  let w := V₂ y-z
  have hg : 0<g := by dsimp [g,z];linarith
  have hw : 0<w := by dsimp [w,z];linarith
  obtain ⟨hA,hA1⟩ := h.entrance_factors hW₂ hu hy
  have hA' : d.A=z := by
    rw [show d.A=frzA W₁ U a (frzChart W₂ y) 0 0 from rfl,hA]
    simp [z,originalTargetRead,frzChart]
  have hA1' : d.A1=J := hA1
  have hB' : d.B=z := by
    change (ownExt W₁ U a (frzChart W₂ y) 0 (V₁ 0)).re=z
    rw [hV₁,←h.zero]
    exact hA'
  have hB1' : d.B1=J := by
    change (deriv (ownExt W₁ U a (frzChart W₂ y) 0) (V₁ 0)).re=J
    rw [hV₁,←h.zero]
    exact hA1'
  have hO : d.O=z+g := by
    change frzImg U a (W₂ y) 0=_
    rw [frzImg,h.a0,source_value_zero]
    dsimp [g]
    ring
  have hC : d.C=z+w := by
    change frzImg U a (V₂ y) 0=_
    rw [frzImg,h.a0,source_value_zero]
    dsimp [w]
    ring
  have hO1 : d.O1=1 := by change frzImgD U a (W₂ y) 0=1;rw [frzImgD,h.a0,source_deriv_zero]
  have hC1 : d.C1=1 := by change frzImgD U a (V₂ y) 0=1;rw [frzImgD,h.a0,source_deriv_zero]
  have hF : d.logF=0 := by simp [d,intermediateCornerAt,frzLogF]
  have hd : d=⟨z,z+g,z,z+w,J,1,J,1,0⟩ := by
    apply IntermediateCorner.ext <;> assumption
  have hL₁ : L₁=J := by
    dsimp [L₁]
    rw [hV₁,←h.zero,dslope_same, (own_interval_real_derivative h ⟨le_rfl,h.pos.le⟩ hr hclear).2]
    exact hA1'
  have hL₂ : L₂=1 := by
    dsimp [L₂]
    rw [hO,hC]
    have he : z+g-(z+w)=W₂ y-V₂ y := by dsimp [g,w];ring
    rw [he,div_self (sub_ne_zero.2 hgap.ne')]
  have hr₁ : r₁=p^(-((ρ+2)*(k-6-ρ)/(2*k))) := by
    simp only [r₁,originalTargetRead,source_value_zero,source_deriv_zero,h.zero,hV₁,zero_sub,abs_neg,
      abs_of_pos hp,intermediateOneFactorExt,Real.one_rpow,mul_one]
    rw [←Real.rpow_add hp]
    congr 1
    field_simp [hk.ne']
    ring
  have hr₂ : r₂=g^(-(k-6-ρ)/k)*w^(-ρ*(k-6-ρ)/(2*k))*J^((ρ+2)*(k-6-ρ)/(4*k)) := by
    dsimp [r₂,intermediateOneFactorExt,g,w,z,J]
    rw [abs_of_pos hg,abs_of_pos hw]
  rw [hd,hL₁,hL₂,hr₁,hr₂]
  exact cornerDensityExt_first_axis hk hk4 hρ hp hg hw hJ

end IGBlueprint.Lib.N3_2

import IGBlueprint.Lib.N3_2ProtectedColumnGenerator
import IGBlueprint.Lib.N3_2ProtectedDensityBounds

set_option autoImplicit false
noncomputable section
open Complex Set Filter Topology Metric
namespace IGBlueprint.Lib.N3_2
open InteractingSLE.ZhanGT4 QuantumZipper

/-- The exact frozen multiplicative normalization, independent of
own time. -/
def frozenColumnNormalization (k ρ p : ℝ) (W V : ℝ→ℝ) (y : ℝ) : ℝ :=
  p^((ρ+2)*(k-6-ρ)/(2*k)) *
    intermediateOneFactor k ρ |W y-V y| |W y-originalTargetRead W 0 y|
      |V y-originalTargetRead W 0 y| (deriv (fwdMap W y) 0).re

/-- The positive actual log field exponentiates to the genuine
prefix density divided by the fixed positive normalization. Its
continuous entrance value is therefore read from the exact axis
density, and the exponential of its increment is precisely the
canonical prefix density. -/
theorem protected_column_log_read {H₁ H₂ : Set ℂ} {δ p q dd Tm S T k ρ : ℝ}
    (hk : 0<k) (hk4 : k<4) (hρ : 0≤ρ)
    {W₁ W₂ V₁ V₂ : ℝ→ℝ} (h : OneSeedViewSetup H₁ H₂ δ p q dd Tm W₁ W₂ S T)
    (h0 : ((0:ℝ):ℂ)∈closure H₁)
    (hV₁ : IsSeedCoordinate W₁ V₁ S) (hV₂ : IsSeedCoordinate W₂ V₂ T)
    (hord₁ : ∀ x∈Icc 0 S,W₁ x≤V₁ x) (hord₂ : ∀ y∈Icc 0 T,V₂ y≤W₂ y)
    (hsep₁ : ∀ x∈Ioc 0 S,W₁ x<V₁ x) (hsep₂ : ∀ y∈Ioc 0 T,V₂ y<W₂ y)
    {y : ℝ} (hy : y∈Ioc 0 T) :
    let U := sSelW W₁ W₂ (fun _ : Unit=>S) (fun _ : Unit=>T) y
    let a := sSelA W₁ W₂ (fun _ : Unit=>S) (fun _ : Unit=>T) y
    let Q := originalTargetRead W₁ p
    let J := fun t=>(deriv (fwdMap W₁ t) p).re
    let L := actualFrozenLogField k ρ W₁ U a V₁ Q J (frzChart W₂ y) (V₂ y) (W₂ y)
    let Z := frozenColumnNormalization k ρ p W₂ V₂ y
    let M := fun t=>canonicalPrefixDensity k ρ p W₁ W₂ V₁ V₂ Q (originalTargetRead W₂ 0) t y
    let ℓ := fun t=>Real.log (M t)-Real.log Z
    0<Z ∧ ContinuousOn ℓ (Icc 0 S) ∧
      (∀ t∈Ioc 0 S,ℓ t=L.val t (W₁ t)) ∧
      (∀ t,Real.exp (ℓ t-ℓ 0)=M t) := by
  intro U a Q J L Z M ℓ
  have hp := h.pp.prot_pos.trans h.pp.prot_lt
  have hpH := disjoint_ball_of_enclosure_source h.pp.sep_pos h.pp.sep h.pp.src
  have h0H := disjoint_ball_of_enclosure_source h.pp.sep_pos
    (fun a ha z hz=>by rw [norm_sub_rev];exact h.pp.sep z hz a ha) h0
  obtain ⟨l₁,L₁,hl₁,-,hP₁⟩ := exists_original_factor_parameters h.pp.hull₁ h.pp.sep_pos
    (show 0<2*dd by positivity) hpH (h.pp.prot.mono_right subset_union_left) h.pp.prot_lt.ne' Tm
  obtain ⟨l₂,L₂,hl₂,-,hP₂⟩ := exists_original_factor_parameters h.pp.hull₂ h.pp.sep_pos
    (show 0<2*dd by positivity) h0H (h.pp.prot.mono_right subset_union_right) h.pp.prot_pos.ne' Tm
  obtain ⟨u₁,hu₁,hPar₁⟩ := hP₁ h.cont₁ h.pos₁.le h.le₁
    (by rw [h.zero₁];exact h0) h.K₁ hV₁ (Or.inl ⟨by rw [h.zero₁];exact h.pp.prot_pos,h.pp.prot_lt⟩)
  obtain ⟨u₂,hu₂,hPar₂⟩ := hP₂ h.cont₂ h.pos₂.le h.le₂
    (by rw [h.zero₂];exact h.pp.src) h.K₂ hV₂ (Or.inr ⟨h.pp.prot_pos,by rw [h.zero₂];exact h.pp.prot_lt⟩)
  have hPr₂ := hPar₂ y (Ioc_subset_Icc_self hy)
  rw [←fwdMap_eq_of_isForwardSol h.cont₂ hu₂ (Ioc_subset_Icc_self hy)] at hPr₂
  let r₂ := intermediateOneFactor k ρ |W₂ y-V₂ y| |W₂ y-originalTargetRead W₂ 0 y|
    |V₂ y-originalTargetRead W₂ 0 y| (deriv (fwdMap W₂ y) 0).re
  have hgap₂ : 0<|W₂ y-V₂ y| := abs_pos.2 (sub_ne_zero.2 (hsep₂ y hy).ne')
  have hr₂ : 0<r₂ := by
    unfold r₂ intermediateOneFactor
    have h₁ := hl₂.trans_le hPr₂.1.1
    have h₂ := hl₂.trans_le hPr₂.2.1.1
    have h₃ := hl₂.trans_le hPr₂.2.2.1
    positivity
  have hZ : 0<Z := mul_pos (Real.rpow_pos_of_pos hp _) hr₂
  have hM (t : ℝ) : 0<M t := canonicalPrefixDensity_pos k ρ p W₁ W₂ V₁ V₂ Q (originalTargetRead W₂ 0) t y
  have hM0 : M 0=1 := (canonicalPrefixDensity_axes k ρ p W₁ W₂ V₁ V₂ Q (originalTargetRead W₂ 0)).1 y
  have hc := protected_prefix_column_continuous hk hk4 hρ h h0 hV₁ hV₂ hord₁ hord₂ hsep₁ hsep₂
    (Ioc_subset_Icc_self hy)
  refine ⟨hZ,(hc.log (fun t _=>(hM t).ne')).sub_const _,?_,?_⟩
  · intro t ht
    obtain ⟨γ,hγ,hG⟩ := exists_actual_corner_gap (Tm:=Tm) h.pp
    obtain ⟨m,M₀,hm,-,hD⟩ := exists_corner_derivative_bounds (Tm:=Tm) h.pp
    obtain ⟨-,hBC,-,hAB,hCO⟩ := hG h hV₁ hV₂ hord₁ hord₂ t (Ioc_subset_Icc_self ht) y (Ioc_subset_Icc_self hy)
    obtain ⟨hA1,hB1,hC1,hO1,-,-⟩ := hD h hV₁ hV₂ t (Ioc_subset_Icc_self ht) y (Ioc_subset_Icc_self hy)
    let d := intermediateCornerAt W₁ U a V₁ (frzChart W₂ y) (V₂ y) (W₂ y) t
    have hAB' : d.A<d.B := hAB (hsep₁ t ht)
    have hBC' : d.B<d.C := by linarith
    have hCO' : d.C<d.O := hCO (hsep₂ y hy)
    have hPr₁ := hPar₁ t (Ioc_subset_Icc_self ht)
    rw [←fwdMap_eq_of_isForwardSol h.cont₁ hu₁ (Ioc_subset_Icc_self ht)] at hPr₁
    have hg₁ := abs_pos.2 (sub_ne_zero.2 (hsep₁ t ht).ne)
    have hWQ := hl₁.trans_le hPr₁.1.1
    have hVQ := hl₁.trans_le hPr₁.2.1.1
    have hJ := hl₁.trans_le hPr₁.2.2.1
    let r₁ := intermediateOneFactor k ρ |W₁ t-V₁ t| |W₁ t-Q t| |V₁ t-Q t| (J t)
    have hr₁ : 0<r₁ := by unfold r₁ intermediateOneFactor;positivity
    have hdet : 0<d.det := by
      unfold IntermediateCorner.det
      exact div_pos (mul_pos (hm.trans_le hB1.1) (hm.trans_le hC1.1))
        (sq_pos_of_ne_zero (sub_ne_zero.2 hBC'.ne))
    have hread := canonicalPrefixDensity_eq_corner h ht hy (fun _ _=>rfl) (fun _ _=>rfl)
      (corner_density_pos hk hk4 hρ hp hr₁ hr₂ hAB' hBC' hCO'
        (hm.trans_le hA1.1) (hm.trans_le hB1.1) (hm.trans_le hC1.1) (hm.trans_le hO1.1))
    have heq := cornerDensity_eq_exp hk hk4 hρ (hsep₁ t ht).ne
      (sub_ne_zero.1 (abs_pos.1 hWQ)) (abs_pos.1 hVQ) hJ hdet
      (hm.trans_le hA1.1) (hm.trans_le hO1.1) (hAB'.trans (hBC'.trans hCO')).ne
      (corner_cross_pos hAB' hBC' hCO')
    have hExp : M t=Z*Real.exp (L.val t (W₁ t)) := by
      rw [hread,heq]
      rfl
    rw [show ℓ t=Real.log (M t)-Real.log Z from rfl,hExp,Real.log_mul hZ.ne' (Real.exp_ne_zero _),Real.log_exp]
    ring
  · intro t
    have heq : ℓ t-ℓ 0=Real.log (M t) := by dsimp [ℓ];rw [hM0,Real.log_one];ring
    rw [heq,Real.exp_log (hM t)]

end IGBlueprint.Lib.N3_2

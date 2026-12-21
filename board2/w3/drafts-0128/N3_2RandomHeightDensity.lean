import IGBlueprint.Lib.N3_2RandomCornerMeasurable
import IGBlueprint.Lib.N3_2ProtectedColumnContinuity

set_option autoImplicit false
noncomputable section
open Complex Set Filter Topology Metric MeasureTheory
namespace IGBlueprint.Lib.N3_2
open InteractingSLE.ZhanGT4 QuantumZipper A1RectMeas

/-- Measurability of the genuine positive-time density at any
measurable random frozen height. Both original one-factor reads
are measurable from the original forces and target variational
equations; the six remaining corner reads come from the actual
random frozen hull. -/
theorem measurable_positive_random_height_density {Ω : Type*} [MeasurableSpace Ω]
    {D F V₁ V₂ : Ω→ℝ→ℝ} {S τ : Ω→ℝ} {G : Set Ω}
    {H₁ H₂ : Set ℂ} {δ p q dd Tm k ρ s : ℝ}
    (hk : 0<k) (hk4 : k<4) (hρ : 0≤ρ) (hs : 0<s)
    (hG : MeasurableSet G)
    (hDc : ∀ ω,Continuous (D ω)) (hDm : ∀ t,Measurable fun ω=>D ω t)
    (hFc : ∀ ω,Continuous (F ω)) (hFm : ∀ t,Measurable fun ω=>F ω t)
    (hF0 : ∀ ω,F ω 0=0) (hτ : Measurable τ) (hτ0 : ∀ ω,0≤τ ω)
    (hSetup : ∀ ω∈G,OneSeedViewSetup H₁ H₂ δ p q dd Tm (D ω) (frzDrv F p τ ω) (S ω) (τ ω))
    (hV₁ : ∀ ω∈G,IsSeedCoordinate (D ω) (V₁ ω) (S ω))
    (hV₂ : ∀ ω∈G,IsSeedCoordinate (frzDrv F p τ ω) (V₂ ω) (τ ω))
    (hS : ∀ ω∈G,s≤S ω) (hτp : ∀ ω∈G,0<τ ω)
    (hord₁ : ∀ ω∈G,∀ x∈Icc 0 (S ω),D ω x≤V₁ ω x)
    (hord₂ : ∀ ω∈G,∀ y∈Icc 0 (τ ω),V₂ ω y≤frzDrv F p τ ω y)
    (hsep₁ : ∀ ω∈G,D ω s<V₁ ω s)
    (hsep₂ : ∀ ω∈G,V₂ ω (τ ω)<frzDrv F p τ ω (τ ω))
    (hV₁m : Measurable (G.indicator fun ω=>V₁ ω s))
    (hV₂m : Measurable (fun ω=>V₂ ω (τ ω)))
    {P₁ P₂ : Ω→ℝ→ℝ}
    (hP₁m : Measurable (G.indicator fun ω=>P₁ ω s))
    (hP₂m : Measurable (G.indicator fun ω=>P₂ ω (τ ω)))
    (hJ₁m : Measurable (G.indicator fun ω=>(deriv (fwdMap (D ω) s) p).re))
    (hJ₂m : Measurable (G.indicator fun ω=>(deriv (fwdMap (frzDrv F p τ ω) (τ ω)) 0).re))
    (hP₁neq : ∀ ω∈G,D ω s≠P₁ ω s ∧ V₁ ω s≠P₁ ω s ∧ 0<(deriv (fwdMap (D ω) s) p).re)
    (hP₂neq : ∀ ω∈G,frzDrv F p τ ω (τ ω)≠P₂ ω (τ ω) ∧ V₂ ω (τ ω)≠P₂ ω (τ ω) ∧
      0<(deriv (fwdMap (frzDrv F p τ ω) (τ ω)) 0).re) :
    Measurable (G.indicator fun ω=>canonicalPrefixDensity k ρ p (D ω) (frzDrv F p τ ω)
      (V₁ ω) (V₂ ω) (P₁ ω) (P₂ ω) s (τ ω)) := by
  let W (ω : Ω) := frzDrv F p τ ω
  let a (ω : Ω) := sSelA (D ω) (W ω) (fun _ : Unit=>S ω) (fun _ : Unit=>τ ω) (τ ω)
  let U (ω : Ω) := sSelW (D ω) (W ω) (fun _ : Unit=>S ω) (fun _ : Unit=>τ ω) (τ ω)
  let A (ω : Ω) := fwdHull (W ω) (τ ω)
  let φ (ω : Ω) := frzChart (W ω) (τ ω)
  let ζ (ω : Ω) := V₂ ω (τ ω)
  let ζ₀ (ω : Ω) := W ω (τ ω)
  have hown (ω : Ω) (hω : ω∈G) := (hSetup ω hω).sOwn ⟨hτ0 ω,le_rfl⟩
  have hM (t : ℝ) (ht : t∈Icc 0 s) : FrzMeasR D U a A φ S G t :=
    frzMeasR_frzDrv hDc hDm hFc hFm hτ hτ0 hG ht.1
      (fun ω hω=>(hown ω hω).1) (fun ω hω=>⟨ht.1,ht.2.trans (hS ω hω)⟩)
  have hWc := continuous_frzDrv (p:=p) hFc hτ0
  have hφm := measurable_frzChart_frzDrv (p:=p) hFc hFm hF0 hτ hτ0
  have hmark₀ := markSeq_frzDrv (p:=p) hFc hFm hF0 hτ hτ0 G hG
  obtain ⟨q',hq'⟩ := exists_random_frozen_markSeq hG hV₂m
    (fun z hz=>measurableSet_mem_frzDrv (p:=p) hFc hFm hτ hτ0 hz) hφm
    (fun ω=>isMapOut_fwdMap_gen (hWc ω) (hτ0 ω))
    (fun ω=>QuantumZipper.FwdHolo.isOpen_compl_fwdHull (hWc ω) (hτ0 ω))
  have hζ (ω : Ω) (hω : ω∈G) : ∃ v,IsForwardSol (U ω) (ζ ω:ℂ) (a ω (S ω)) v := by
    have h := hSetup ω hω
    obtain ⟨r,r',hr,hr',hcl,hcl'⟩ := h.both_seed_clearances (hV₁ ω hω) (hV₂ ω hω)
    obtain ⟨v,hv,-⟩ := second_seed_access_value_deriv (hown ω hω).1 (fun t ht=>(h.tOwn ht).1)
      (show τ ω∈Icc 0 (τ ω) from ⟨hτ0 ω,le_rfl⟩) hr'
      (fun x hx=>hcl' x hx (τ ω) ⟨hτ0 ω,le_rfl⟩ (V₂ ω (τ ω)-W ω 0) right_mem_uIcc)
    exact ⟨v,hv⟩
  have hclear (ω : Ω) (hω : ω∈G) :
      ∃ r>0,Disjoint (ball (V₁ ω s:ℂ) r) (imgHull (D ω) (A ω) s) := by
    obtain ⟨r,r',hr,hr',hcl,hcl'⟩ := (hSetup ω hω).both_seed_clearances (hV₁ ω hω) (hV₂ ω hω)
    exact ⟨r,hr,hcl s ⟨hs.le,hS ω hω⟩ (τ ω) ⟨hτ0 ω,le_rfl⟩ (V₁ ω s) right_mem_uIcc⟩
  let d (ω : Ω) := intermediateCornerAt (D ω) (U ω) (a ω) (V₁ ω) (φ ω) (ζ ω) (ζ₀ ω) s
  obtain ⟨hDet,hCross,hNoise,hLog⟩ := random_corner_scalar_measurable hs.le hM hq' hmark₀ hζ
    (fun ω hω=>(hown ω hω).2) hV₁m hclear
  have hDread := (hDm s).indicator hG
  have hWread := (measurable_frzDrv_tip (p:=p) hFc hFm hτ hτ0).indicator hG
  let one (w v z J : ℝ) := intermediateOneFactor k ρ |w-v| |w-z| |v-z| J
  have hone {w v z J : Ω→ℝ} (hw : Measurable w) (hv : Measurable v) (hz : Measurable z) (hJ : Measurable J) :
      Measurable (fun ω=>one (w ω) (v ω) (z ω) (J ω)) := by
    unfold one intermediateOneFactor
    exact ((((measurable_real_power _).comp ((hw.sub hv).abs)).mul
      ((measurable_real_power _).comp ((hw.sub hz).abs))).mul
      ((measurable_real_power _).comp ((hv.sub hz).abs))).mul ((measurable_real_power _).comp hJ)
  let r₁ (ω : Ω) := one (G.indicator (fun ω=>D ω s) ω) (G.indicator (fun ω=>V₁ ω s) ω)
    (G.indicator (fun ω=>P₁ ω s) ω) (G.indicator (fun ω=>(deriv (fwdMap (D ω) s) p).re) ω)
  let r₂ (ω : Ω) := one (G.indicator ζ₀ ω) (G.indicator ζ ω)
    (G.indicator (fun ω=>P₂ ω (τ ω)) ω) (G.indicator (fun ω=>(deriv (fwdMap (W ω) (τ ω)) 0).re) ω)
  have hread := measurable_intermediate_density k ρ p (hone hDread hV₁m hP₁m hJ₁m)
    (hone hWread (hV₂m.indicator hG) hP₂m hJ₂m) hDet hCross hNoise hLog
  apply (hread.indicator hG).congr
  intro ω
  by_cases hω : ω∈G
  · simp only [indicator_of_mem hω,r₁,r₂,one]
    have h := hSetup ω hω
    obtain ⟨γ,hγ,hGap⟩ := exists_actual_corner_gap (Tm:=Tm) h.pp
    obtain ⟨m,M,hm,hM,hD⟩ := exists_corner_derivative_bounds (Tm:=Tm) h.pp
    have hx : s∈Ioc 0 (S ω) := ⟨hs,hS ω hω⟩
    have hy : τ ω∈Ioc 0 (τ ω) := ⟨hτp ω hω,le_rfl⟩
    obtain ⟨-,hBC,-,hAB,hCO⟩ := hGap h (hV₁ ω hω) (hV₂ ω hω) (hord₁ ω hω) (hord₂ ω hω)
      s (Ioc_subset_Icc_self hx) (τ ω) (Ioc_subset_Icc_self hy)
    obtain ⟨hA,hB,hC,hO,-,-⟩ := hD h (hV₁ ω hω) (hV₂ ω hω)
      s (Ioc_subset_Icc_self hx) (τ ω) (Ioc_subset_Icc_self hy)
    have hP := hP₁neq ω hω
    have hQ := hP₂neq ω hω
    have hp : 0<p := h.pp.prot_pos.trans h.pp.prot_lt
    have hpos : 0<cornerDensity k ρ p
      (intermediateOneFactor k ρ |D ω s-V₁ ω s| |D ω s-P₁ ω s| |V₁ ω s-P₁ ω s| (deriv (fwdMap (D ω) s) p).re)
      (intermediateOneFactor k ρ |W ω (τ ω)-V₂ ω (τ ω)| |W ω (τ ω)-P₂ ω (τ ω)|
        |V₂ ω (τ ω)-P₂ ω (τ ω)| (deriv (fwdMap (W ω) (τ ω)) 0).re) (d ω) := by
      apply corner_density_pos hk hk4 hρ hp
      · unfold intermediateOneFactor; exact mul_pos (mul_pos (mul_pos
          (Real.rpow_pos_of_pos (abs_pos.2 (sub_ne_zero.2 (hsep₁ ω hω).ne)) _)
          (Real.rpow_pos_of_pos (abs_pos.2 (sub_ne_zero.2 hP.1)) _))
          (Real.rpow_pos_of_pos (abs_pos.2 (sub_ne_zero.2 hP.2.1)) _)) (Real.rpow_pos_of_pos hP.2.2 _)
      · unfold intermediateOneFactor; exact mul_pos (mul_pos (mul_pos
          (Real.rpow_pos_of_pos (abs_pos.2 (sub_ne_zero.2 (hsep₂ ω hω).ne')) _)
          (Real.rpow_pos_of_pos (abs_pos.2 (sub_ne_zero.2 hQ.1)) _))
          (Real.rpow_pos_of_pos (abs_pos.2 (sub_ne_zero.2 hQ.2.1)) _)) (Real.rpow_pos_of_pos hQ.2.2 _)
      · exact hAB (hsep₁ ω hω)
      · dsimp [d];linarith
      · exact hCO (hsep₂ ω hω)
      · exact hm.trans_le hA.1
      · exact hm.trans_le hB.1
      · exact hm.trans_le hC.1
      · exact hm.trans_le hO.1
    exact (canonicalPrefixDensity_eq_corner h hx hy (fun _ _=>rfl) (fun _ _=>rfl) hpos).symm
  · simp [hω]

end IGBlueprint.Lib.N3_2

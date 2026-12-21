import InteractingSLE.Spec.Sec2.Assembly2Exist
import InteractingSLE.Spec.Sec2.Assembly2UpTo
import InteractingSLE.Spec.Sec4.RepulsionNoncollision

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N3_2
open InteractingSLE InteractingSLE.Sec2

/-- A separated ordered admissible local evolution agrees with a continuous
global same-noise integrated evolution whose gaps are strictly positive at
every positive time. -/
theorem local_axis_global_extension {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ} {k : ℝ} (hk : 0<k)
    {nL nR : ℕ} {xL : Fin nL  →  ℝ} {xR : Fin nR  →  ℝ}
    {ρL : Fin nL  →  ℝ} {ρR : Fin nR  →  ℝ}
    (hsep : ∀ i j,xL i<xR j) (hord : IsOrderedForceWord xL xR)
    (hthr : ¬ ForceWord.ThresholdCondition ρL ρR 0 xL xR)
    (hadm : Sec4.HasAdmissiblePartialSums k ρL ρR xL xR)
    {W B : ℝ≥0  →  Ω  →  ℝ} {VL : Fin nL  →  ℝ≥0  →  Ω  →  ℝ}
    {VR : Fin nR  →  ℝ≥0  →  Ω  →  ℝ} {τ : Ω  →  ℝ≥0∞}
    (h : IsSLEEvolutionUpTo k xL xR ρL ρR P 𝓕 W VL VR B τ)
    (hBc : ∀ ω,Continuous (B · ω)) :
    ∀ᵐ ω ∂P,∃ (w : ℝ≥0  →  ℝ) (l : Fin nL  →  ℝ≥0  →  ℝ) (r : Fin nR  →  ℝ≥0  →  ℝ),
      Continuous w ∧ (∀ i,Continuous (l i)) ∧ (∀ j,Continuous (r j)) ∧
      (∀ t : ℝ≥0,0<t  →  (∀ i,l i t<w t) ∧ ∀ j,w t<r j t) ∧
      w 0=0 ∧ (∀ i,l i 0=xL i) ∧ (∀ j,r j 0=xR j) ∧
      ∀ t : ℝ≥0,(t:ℝ≥0∞)<τ ω  →
        W t ω=w t ∧ (∀ i,VL i t ω=l i t) ∧ ∀ j,VR j t ω=r j t := by
  let s : Assembly2.MWord nL nR := (xL,xR)
  have hs : Assembly2.GoodWord ρL ρR s := ⟨hsep,hord,hthr⟩
  have hBU := Ito.isFilteredBrownianReal_usualAugmentation h.brownian
  have hBm (t : ℝ≥0) : Measurable (B t) := (h.brownian.2.1 t).mono (𝓕.le t) le_rfl
  have hpos : Assembly2.HasPosLife k ρL ρR P B :=
    Assembly2.hasPosLife hk h.brownian.1.toIsPreBrownianReal (measurable_pi_iff.2 hBm)
  let W' := fun t ω => Assembly.cw (Assembly2.codeProc k ρL ρR s B ω) t
  let VL' := fun i t ω => Assembly.cvL (Assembly2.codeProc k ρL ρR s B ω) i t
  let VR' := fun j t ω => Assembly.cvR (Assembly2.codeProc k ρL ρR s B ω) j t
  let ζ := Assembly2.lifeProc k ρL ρR s B
  have he : IsIntegratedSLEEvolution k xL xR ρL ρR P (usualAugmentation 𝓕 P) W' VL' VR' B ζ :=
    Assembly2.isIntegratedSLEEvolution_codeProc hpos hs hBU hBc
  have h6 := Sec4.aux6Statement hk xL xR ρL ρR P (usualAugmentation 𝓕 P) W' VL' VR' B ζ hord hadm he
  filter_upwards [h.ae_path,he.ae_isIntegratedSLEPath,h6] with ω hp hp' ⟨htop,hstrict⟩
  have hlocal := hp'.isSLEPathUpTo (show τ ω≤ζ ω by rw [htop]; exact le_top)
  have hag (t : ℝ≥0) (ht : (t:ℝ≥0∞)<τ ω) :=
    UpTo.agree_of_lt_min hsep hp hp.driverEq hlocal hlocal.driverEq (lt_min ht ht)
  have hfull := hp'.isSLEPathUpTo (le_refl (ζ ω))
  have hW' : Continuous (W' · ω) := by
    have H := hfull.continuousOn_w
    rw [htop] at H
    simpa using H
  have hVL' (i : Fin nL) : Continuous (VL' i · ω) := by
    have H := hfull.continuousOn_vL i
    rw [htop] at H
    simpa using H
  have hVR' (j : Fin nR) : Continuous (VR' j · ω) := by
    have H := hfull.continuousOn_vR j
    rw [htop] at H
    simpa using H
  exact ⟨(W' · ω),(fun i t=>VL' i t ω),(fun j t=>VR' j t ω),
    hW',hVL',hVR',hstrict,hfull.w_zero,hfull.vL_zero,hfull.vR_zero,hag⟩

end IGBlueprint.Lib.N3_2

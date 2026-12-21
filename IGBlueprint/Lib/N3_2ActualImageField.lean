import IGBlueprint.Lib.N3_2ZhanOwnParameter
import IGBlueprint.Lib.N3_2ImageDriftAlgebra

set_option autoImplicit false
noncomputable section
open Set Topology Complex Metric
open InteractingSLE.ZhanGT4
open QuantumZipper (fwdMap)
namespace IGBlueprint.Lib.N3_2

/-- The image driver is the actual own-map real restriction, with the
removable time derivative at the driving point. Its field regularity
uses the same reflected chart as the density, without a generator-zero
condition. -/
theorem actual_image_field_box {W U a : ℝ→ℝ} {K : Set ℂ} {φ : ℂ→ℂ} {T : ℝ}
    (h : OwnData W K φ T a U) {b c y r ρ : ℝ} (hJ : Icc b c⊆Icc 0 T)
    (hdisj : ∀ t∈Icc b c,Disjoint (ball (y:ℂ) (2*r)) ((fun z=>fwdMap W t z+W t) '' K))
    (hWm : ∀ t∈Icc b c,(W t:ℂ)∈ball (y:ℂ) r)
    (hq0 : ∀ t∈Icc b c,∀ z∈ball (y:ℂ) r,dslope (ownExt W U a φ t) (W t) z≠0)
    (hρ : 0<ρ) (hr : 3*ρ<r) :
    let F (j : ℕ) (t x : ℝ) := (deriv^[j] (ownExt W U a φ t) x).re
    let Ft (t x : ℝ) := (dHat (ownExt W U a φ t) (W t) x).re
    (∃ C : ℝ, IsLogField (F 0) (F 1) (F 2) (F 3) Ft b c y ρ C) ∧
      ∀ t∈Icc b c,Ft t (W t)= -3*F 2 t (W t) := by
  intro F Ft
  let V := Icc b c ×ˢ Icc (y-3*ρ) (y+3*ρ)
  have hReal (x : ℝ) (hx : x∈Icc (y-3*ρ) (y+3*ρ)) : (x:ℂ)∈ball (y:ℂ) r := by
    rw [mem_ball_ofReal_iff,Real.dist_eq]
    exact (abs_le.2 ⟨by linarith [hx.1],by linarith [hx.2]⟩).trans_lt hr
  have hNear (x : ℝ) (hx : |x-y|<3*ρ) : x∈Icc (y-3*ρ) (y+3*ρ) := by
    obtain ⟨hl,hu⟩:=abs_lt.1 hx
    constructor <;> linarith
  have hF (j : ℕ) : ContinuousOn (fun p : ℝ×ℝ=>F j p.1 p.2) V :=
    Complex.continuous_re.comp_continuousOn ((own_parameter_joint_iterDeriv h hJ hdisj j).2.comp
      (continuous_fst.prodMk (Complex.continuous_ofReal.comp continuous_snd)).continuousOn
      (fun p hp=>⟨hp.1,hReal p.2 hp.2⟩))
  have hFt : ContinuousOn (fun p : ℝ×ℝ=>Ft p.1 p.2) V :=
    Complex.continuous_re.comp_continuousOn ((h.continuousOn_dHat_box hJ hdisj hWm hq0).comp
      (continuous_fst.prodMk (Complex.continuous_ofReal.comp continuous_snd)).continuousOn
      (fun p hp=>⟨hp.1,hReal p.2 hp.2⟩))
  have hd (j : ℕ) (t : ℝ) (ht : t∈Icc b c) (x : ℝ) (hx : |x-y|<3*ρ) :
      HasDerivAt (F j t) (F (j+1) t x) x :=
    h.hasDerivAt_re_iterDeriv_box hJ hdisj ht (hReal x (hNear x hx)) j
  have hCompact : IsCompact V := isCompact_Icc.prod isCompact_Icc
  have hBound (g : ℝ×ℝ→ℝ) (hg : ContinuousOn g V) : ∃ C : ℝ,0≤C ∧ ∀ p∈V,|g p|≤C := by
    obtain ⟨C,hC⟩ := (hCompact.image_of_continuousOn hg).isBounded.subset_closedBall (0:ℝ)
    refine ⟨max C 0,le_max_right _ _,fun p hp=>?_⟩
    have hc := hC (mem_image_of_mem g hp)
    rw [mem_closedBall,Real.dist_eq,sub_zero] at hc
    exact hc.trans (le_max_left _ _)
  obtain ⟨C₀,hC₀,h₀⟩:=hBound _ (hF 0)
  obtain ⟨C₁,hC₁,h₁⟩:=hBound _ (hF 1)
  obtain ⟨C₂,hC₂,h₂⟩:=hBound _ (hF 2)
  obtain ⟨C₃,hC₃,h₃⟩:=hBound _ (hF 3)
  obtain ⟨Ct,hCt,ht⟩:=hBound _ hFt
  let C := C₀+C₁+C₂+C₃+Ct
  have hsub : Icc b c×ˢ{x : ℝ| |x-y|<3*ρ}⊆V := fun p hp=>⟨hp.1,hNear p.2 hp.2⟩
  refine ⟨⟨C,⟨hρ,by dsimp [C];positivity,hd 0,hd 1,hd 2,?_,
    (hF 0).mono hsub,(hF 1).mono hsub,(hF 2).mono hsub,hFt.mono hsub,?_⟩⟩,?_⟩
  · intro t ht' x hx
    exact h.hasDerivWithinAt_re_ownExt_box hJ hdisj hWm hq0 ht' (hReal x (hNear x hx))
  · intro t ht' x hx
    have hp : (t,x)∈V := ⟨ht',hNear x hx⟩
    dsimp [C]
    exact ⟨(h₀ _ hp).trans (by linarith),(h₁ _ hp).trans (by linarith),
      (h₂ _ hp).trans (by linarith),(h₃ _ hp).trans (by linarith),(ht _ hp).trans (by linarith)⟩
  · intro t ht'
    have hh := congrArg Complex.re (h.dHat_drive hJ hdisj hWm hq0 ht')
    simpa [Ft,F,Function.iterate_succ_apply',Complex.mul_re] using hh

end IGBlueprint.Lib.N3_2

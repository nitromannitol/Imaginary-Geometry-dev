import IGBlueprint.Lib.N3_2ZhanSmooth
import IGBlueprint.Lib.N3_2ZhanODEVector
import Mathlib.Analysis.Calculus.ContDiff.RCLike

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff NNReal

namespace IGBlueprint.Lib.N3_2

/-- In the coordinates X = p₁−ξ and D = p₂−p₁, the stochastic
intermediate evolution has all its noise in X and this ordinary drift. -/
def intermediateGapDrift (k ρ : ℝ) (z : ℝ×ℝ) : ℝ×ℝ :=
  (2/z.1-intermediateJ k ρ z.1 (z.1+z.2),-2*z.2/(z.1*(z.1+z.2)))

/-- The drift is continuously differentiable in every compact positive
rectangle, by the actual smooth Euler factor. -/
theorem intermediateGapDrift_contDiffOn {k ρ ε M N : ℝ} (hk : 0<k) (hk4 : k<4) (hρ : 0≤ρ) (hε : 0<ε) :
    ContDiffOn ℝ 1 (intermediateGapDrift k ρ) (Icc ε M×ˢIcc ε N) := by
  let S : Set (ℝ×ℝ) := Icc ε M×ˢIcc ε N
  have hX : ContDiffOn ℝ 1 (fun z : ℝ×ℝ=>z.1) S := contDiff_fst.contDiffOn
  have hD : ContDiffOn ℝ 1 (fun z : ℝ×ℝ=>z.2) S := contDiff_snd.contDiffOn
  have hY := hX.add hD
  have hpos (z : ℝ×ℝ) (hz : z∈S) : 0<z.1 ∧ 0<z.1+z.2 := ⟨hε.trans_le hz.1.1,by linarith [hz.1.1,hz.2.1]⟩
  have hQ : ContDiffOn ℝ 1 (fun z : ℝ×ℝ=>z.1/(z.1+z.2)) S := hX.div hY (fun z hz=>(hpos z hz).2.ne')
  have hR : MapsTo (fun z : ℝ×ℝ=>z.1/(z.1+z.2)) S (Ioo (-1:ℝ) 1) := by
    intro z hz
    exact ⟨by linarith [div_nonneg (hpos z hz).1.le (hpos z hz).2.le],(div_lt_one (hpos z hz).2).2 (by linarith [hz.2.1])⟩
  obtain ⟨hU,hUp⟩ := intermediateU_smooth_positive hk hk4 hρ
  have hU₁ : ContDiffOn ℝ 1 (intermediateU k ρ) (Ioo (-1:ℝ) 1) := hU.of_le (by simp)
  have hU₂ : ContDiffOn ℝ 1 (deriv (intermediateU k ρ)) (Ioo (-1:ℝ) 1) := hU.deriv_of_isOpen isOpen_Ioo (by simp)
  have hUf := hU₁.comp hQ hR
  have hUdf := hU₂.comp hQ hR
  have hU0 (z : ℝ×ℝ) (hz : z∈S) : intermediateU k ρ (z.1/(z.1+z.2))≠0 := (hUp _ (hR hz)).ne'
  have hG : ContDiffOn ℝ 1 (fun z : ℝ×ℝ=>intermediateG k ρ (z.1/(z.1+z.2))) S := by
    have hρc : ContDiffOn ℝ 1 (fun _ : ℝ×ℝ=>ρ) S := contDiffOn_const
    have hkc : ContDiffOn ℝ 1 (fun _ : ℝ×ℝ=>k) S := contDiffOn_const
    have hform := (hρc.add (((hkc.mul hQ).mul hUdf).div hUf hU0))
    exact hform.congr fun z hz=>intermediateG_eq_U
  have h1 : ContDiffOn ℝ 1 (fun z : ℝ×ℝ=>1/z.1) S := contDiffOn_const.div hX (fun z hz=>(hpos z hz).1.ne')
  have h2 : ContDiffOn ℝ 1 (fun z : ℝ×ℝ=>1/(z.1+z.2)) S := contDiffOn_const.div hY (fun z hz=>(hpos z hz).2.ne')
  have hJ := (h1.sub h2).neg.mul hG
  have htwo : ContDiffOn ℝ 1 (fun _ : ℝ×ℝ=>(2:ℝ)) S := contDiffOn_const
  have hF := (htwo.div hX (fun z hz=>(hpos z hz).1.ne')).sub hJ
  have hneg : ContDiffOn ℝ 1 (fun _ : ℝ×ℝ=>(-2:ℝ)) S := contDiffOn_const
  have hF' := (hneg.mul hD).div (hX.mul hY) (fun z hz=>mul_ne_zero (hpos z hz).1.ne' (hpos z hz).2.ne')
  exact hF.prodMk hF'

/-- The coordinatewise projection to the positive rectangle. -/
def intermediateClip (ε M N : ℝ) (z : ℝ×ℝ) : ℝ×ℝ :=
  (max ε (min M z.1),max ε (min N z.2))

/-- Projection is 1-Lipschitz for the product norm. -/
theorem intermediateClip_lipschitz (ε M N : ℝ) : LipschitzWith 1 (intermediateClip ε M N) := by
  have h₁ := (LipschitzWith.prod_fst (α:=ℝ) (β:=ℝ)).const_min M |>.const_max ε
  have h₂ := (LipschitzWith.prod_snd (α:=ℝ) (β:=ℝ)).const_min N |>.const_max ε
  change LipschitzWith 1 (fun z : ℝ×ℝ=>(max ε (min M z.1),max ε (min N z.2)))
  simpa only [max_self] using h₁.prodMk h₂

/-- On every positive compact rectangle the intermediate drift admits a
bounded globally Lipschitz extension by coordinatewise clipping. -/
theorem intermediateClippedDrift_lipschitz_bounded {k ρ ε M N : ℝ} (hk : 0<k) (hk4 : k<4) (hρ : 0≤ρ)
    (hε : 0<ε) (hM : ε≤M) (hN : ε≤N) :
    (∃ C, LipschitzWith C (intermediateGapDrift k ρ ∘ intermediateClip ε M N)) ∧
      ∃ B : ℝ,∀ z,‖intermediateGapDrift k ρ (intermediateClip ε M N z)‖≤B := by
  let S : Set (ℝ×ℝ) := Icc ε M×ˢIcc ε N
  have hS : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hSc : Convex ℝ S := (convex_Icc _ _).prod (convex_Icc _ _)
  have hclip : MapsTo (intermediateClip ε M N) univ S := by
    intro z hz
    exact ⟨⟨le_max_left _ _,max_le hM (min_le_left _ _)⟩,⟨le_max_left _ _,max_le hN (min_le_left _ _)⟩⟩
  have hf := intermediateGapDrift_contDiffOn hk hk4 hρ (M:=M) (N:=N) hε
  obtain ⟨C,hC⟩ := hf.exists_lipschitzOnWith (by norm_num) hSc hS
  have hLip := hC.comp (intermediateClip_lipschitz ε M N).lipschitzOnWith hclip
  refine ⟨⟨C,?_⟩,?_⟩
  · simpa only [mul_one,lipschitzOnWith_univ] using hLip
  · obtain ⟨v,hv,hmax⟩ := hS.exists_isMaxOn ⟨(ε,ε),⟨le_rfl,hM⟩,⟨le_rfl,hN⟩⟩
      (continuous_norm.comp_continuousOn hf.continuousOn)
    exact ⟨‖intermediateGapDrift k ρ v‖,fun z=>hmax (hclip (mem_univ z))⟩

end IGBlueprint.Lib.N3_2

import IGBlueprint.Lib.N3_2ZhanClip

set_option autoImplicit false
noncomputable section
open Set Topology
open scoped ContDiff NNReal
namespace IGBlueprint.Lib.N3_2

/-- The regular part of the intermediate first-gap drift, extending
smoothly to the zero seed while the second mark stays separated. -/
def intermediateSeedRegular (k ρ : ℝ) (z : ℝ×ℝ) : ℝ :=
  -ρ/(z.1+z.2)+k*z.2/(z.1+z.2)^2*
    (deriv (intermediateU k ρ) (z.1/(z.1+z.2))/intermediateU k ρ (z.1/(z.1+z.2)))

/-- In the coordinates X and D+2X/(ρ+2), only the first
equation has a singular drift, with positive coefficient ρ+2. -/
theorem intermediate_seed_drift_decompose {k ρ x d : ℝ} (hρ : 0≤ρ) (hx : 0<x) (hd : 0<d) :
    2/x-intermediateJ k ρ x (x+d)=(ρ+2)/x+intermediateSeedRegular k ρ (x,d) ∧
    -2*d/(x*(x+d))+(2/(ρ+2))*(2/x-intermediateJ k ρ x (x+d))=
      2/(x+d)+(2/(ρ+2))*intermediateSeedRegular k ρ (x,d) := by
  have hY := add_pos hx hd
  have ha : ρ+2≠0 := by linarith
  have he : 2/x-intermediateJ k ρ x (x+d)=(ρ+2)/x+intermediateSeedRegular k ρ (x,d) := by
    unfold intermediateJ intermediateSeedRegular
    rw [intermediateG_eq_U]
    simp only [Prod.fst,Prod.snd]
    field_simp [hx.ne',hY.ne']
    ring
  refine ⟨he,?_⟩
  rw [he]
  field_simp [ha,hx.ne',hY.ne']
  ring

/-- The regular part and the transformed second drift are jointly
Lipschitz on boxes including X=0 and separated D. -/
theorem intermediate_seed_regular_lipschitz {k ρ ε M N : ℝ}
    (hk : 0<k) (hk4 : k<4) (hρ : 0≤ρ) (hε : 0<ε) :
    ∃ C : ℝ≥0,LipschitzOnWith C (fun z : ℝ×ℝ=>
      (intermediateSeedRegular k ρ z,2/(z.1+z.2)+(2/(ρ+2))*intermediateSeedRegular k ρ z))
      (Icc 0 M×ˢIcc ε N) := by
  let S : Set (ℝ×ℝ) := Icc 0 M×ˢIcc ε N
  have hX : ContDiffOn ℝ 1 (fun z : ℝ×ℝ=>z.1) S := contDiff_fst.contDiffOn
  have hD : ContDiffOn ℝ 1 (fun z : ℝ×ℝ=>z.2) S := contDiff_snd.contDiffOn
  have hY := hX.add hD
  have hp (z : ℝ×ℝ) (hz : z∈S) : 0<z.1+z.2 := by linarith [hz.1.1,hε.trans_le hz.2.1]
  have hQ := hX.div hY (fun z hz=>(hp z hz).ne')
  have hMaps : MapsTo (fun z : ℝ×ℝ=>z.1/(z.1+z.2)) S (Ioo (-1:ℝ) 1) := by
    intro z hz
    exact ⟨by linarith [div_nonneg hz.1.1 (hp z hz).le],(div_lt_one (hp z hz)).2 (by linarith [hε.trans_le hz.2.1])⟩
  obtain ⟨hU,hUp⟩ := intermediateU_smooth_positive hk hk4 hρ
  have hU₁ : ContDiffOn ℝ 1 (intermediateU k ρ) (Ioo (-1:ℝ) 1) := hU.of_le (by simp)
  have hUf := hU₁.comp hQ hMaps
  have hU₂ : ContDiffOn ℝ 1 (deriv (intermediateU k ρ)) (Ioo (-1:ℝ) 1) := hU.deriv_of_isOpen isOpen_Ioo (by simp)
  have hUdf := hU₂.comp hQ hMaps
  have hL := hUdf.div hUf (fun z hz=>(hUp _ (hMaps hz)).ne')
  have hR : ContDiffOn ℝ 1 (intermediateSeedRegular k ρ) S :=
    (contDiffOn_const.div hY (fun z hz=>(hp z hz).ne')).add
      (((contDiffOn_const.mul hD).div (hY.pow 2) (fun z hz=>pow_ne_zero _ (hp z hz).ne')).mul hL)
  have hG : ContDiffOn ℝ 1 (fun z : ℝ×ℝ=>2/(z.1+z.2)+(2/(ρ+2))*intermediateSeedRegular k ρ z) S :=
    (contDiffOn_const.div hY (fun z hz=>(hp z hz).ne')).add (contDiffOn_const.mul hR)
  exact (hR.prodMk hG).exists_lipschitzOnWith (by norm_num)
    ((convex_Icc _ _).prod (convex_Icc _ _)) (isCompact_Icc.prod isCompact_Icc)

end IGBlueprint.Lib.N3_2

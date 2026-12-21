import IGBlueprint.Lib.N4_1SlabBounds
import IGBlueprint.Lib.N4_1SlabRegular

/-! Compact localization of the quantitative hypotheses used by the
stopped chart representation. All bounds here concern one actual slab;
the probabilistic localization will choose a common bound at a stop. -/
set_option autoImplicit false
noncomputable section

open Set Topology MeasureTheory
open scoped NNReal

namespace IGBlueprint.Lib.N4_1.SharedSlab

variable {ι : Type} [Fintype ι] {T : ℝ≥0} (p : SharedSlab ι T)

theorem exists_compact_bounds (q : ℝ) (b : ι → ℝ) {R : ℝ → ℝ}
    (hR : ContinuousOn R (Icc 0 (T : ℝ)))
    (hthird : ContinuousOn (fun u : ℝ × ℝ =>
      (deriv (deriv (deriv (p.f u.1))) (u.2 : ℂ)).re)
      (Icc 0 (T : ℝ) ×ˢ Icc p.left p.right)) :
    ∃ K C c : ℝ, 1 ≤ K ∧ 0 ≤ C ∧ 0 < c ∧ c ≤ 1 ∧
      IntervalIntegrable (p.drift q b R) volume 0 T ∧ p.Bounds q b R K C c := by
  let I : Set ℝ≥0 := Icc 0 T
  have hI : IsCompact I := isCompact_Icc
  have hI0 : (0 : ℝ≥0) ∈ I := ⟨le_rfl,bot_le⟩
  obtain ⟨A,hA⟩ := hI.exists_bound_of_continuousOn
    ((p.cont_driver.div_const (Real.sqrt q)).continuousOn)
  obtain ⟨B,hB⟩ := (hI.prod hI).exists_bound_of_continuousOn (p.cont_slice q).continuousOn
  obtain ⟨D,hD⟩ := hI.exists_bound_of_continuousOn ((p.cont_slope.pow 2).continuousOn)
  obtain ⟨E,hE⟩ := hI.exists_bound_of_continuousOn (p.cont_curvature q).continuousOn
  obtain ⟨F,hF⟩ := hI.exists_bound_of_continuousOn (p.cont_innovation q b p.image_cont).continuousOn
  have hc3 : ContinuousOn (fun u : ℝ × ℝ =>
      q * (deriv (deriv (deriv (p.f u.1))) (u.2 : ℂ)).re / 2)
      (Icc 0 (T : ℝ) ×ˢ Icc p.left p.right) :=
    (continuousOn_const.mul hthird).div_const 2
  obtain ⟨G,hG⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hc3
  obtain ⟨r,hr,hmin⟩ := hI.exists_isMinOn ⟨0,hI0⟩ (p.cont_slope.pow 2).continuousOn
  let c := min 1 (p.a (cut T r)^2)
  have hc : 0 < c := lt_min zero_lt_one (sq_pos_of_pos (p.positive _ (cut_mem T r)))
  let V := ∫ u in (0 : ℝ)..T, 2 + |p.drift q b R u|
  let K := 1 + (T : ℝ) + |A| + |B| + |D| + |E| + |F| + |V| + |p.s T|
  have hK₀ : 1 ≤ K := by
    dsimp [K]
    linarith [T.coe_nonneg,abs_nonneg A,abs_nonneg B,abs_nonneg D,abs_nonneg E,
      abs_nonneg F,abs_nonneg V,abs_nonneg (p.s T)]
  have hAK : A ≤ K := by
    dsimp [K]
    linarith [le_abs_self A,T.coe_nonneg,abs_nonneg B,
      abs_nonneg D,abs_nonneg E,abs_nonneg F,abs_nonneg V,abs_nonneg (p.s T)]
  have hBK : B ≤ K := by
    dsimp [K]
    linarith [le_abs_self B,T.coe_nonneg,abs_nonneg A,
      abs_nonneg D,abs_nonneg E,abs_nonneg F,abs_nonneg V,abs_nonneg (p.s T)]
  have hDK : D ≤ K := by
    dsimp [K]
    linarith [le_abs_self D,T.coe_nonneg,abs_nonneg A,
      abs_nonneg B,abs_nonneg E,abs_nonneg F,abs_nonneg V,abs_nonneg (p.s T)]
  have hEK : E ≤ K := by
    dsimp [K]
    linarith [le_abs_self E,T.coe_nonneg,abs_nonneg A,
      abs_nonneg B,abs_nonneg D,abs_nonneg F,abs_nonneg V,abs_nonneg (p.s T)]
  have hFK : F ≤ K := by
    dsimp [K]
    linarith [le_abs_self F,T.coe_nonneg,abs_nonneg A,
      abs_nonneg B,abs_nonneg D,abs_nonneg E,abs_nonneg V,abs_nonneg (p.s T)]
  have ht (u : ℝ) (hu : u ∈ Icc 0 (T : ℝ)) : u.toNNReal ∈ I :=
    ⟨bot_le,by simpa only [Real.toNNReal_coe] using Real.toNNReal_le_toNNReal hu.2⟩
  have hi := p.original_integrable b (hR.intervalIntegrable_of_Icc T.coe_nonneg)
  have hDint : IntervalIntegrable (p.drift q b R) volume 0 T :=
    (hi.div_const _).sub ((p.correction_cont q b hR).intervalIntegrable_of_Icc T.coe_nonneg)
  refine ⟨K,|G|,c,hK₀,abs_nonneg _,hc,min_le_left _ _,hDint,⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · dsimp [K]
    linarith [abs_nonneg A,abs_nonneg B,abs_nonneg D,abs_nonneg E,abs_nonneg F,
      abs_nonneg V,abs_nonneg (p.s T)]
  · intro u hu
    have h := hA _ (ht u hu)
    rw [Real.norm_eq_abs,cut_real le_rfl hu] at h
    exact h.trans hAK
  · intro u hu v hv
    have h := hB (u.toNNReal,v.toNNReal) ⟨ht u hu,ht v hv⟩
    rw [Real.norm_eq_abs,cut_real le_rfl hu,cut_real le_rfl hv] at h
    exact h.trans hBK
  · intro u hu x hx
    have h : |q * (deriv (deriv (deriv (p.f u))) (x : ℂ)).re / 2| ≤ G := by
      simpa only [Real.norm_eq_abs] using hG (u,x) ⟨hu,hx⟩
    exact h.trans (le_abs_self G)
  · dsimp [K]
    linarith [le_abs_self V,T.coe_nonneg,abs_nonneg A,abs_nonneg B,abs_nonneg D,abs_nonneg E,
      abs_nonneg F,abs_nonneg (p.s T)]
  · intro u hu
    have h₀ := hmin (ht u hu)
    have h₁ : ‖p.a (cut T u.toNNReal)^2‖ ≤ D := hD _ (ht u hu)
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),cut_real le_rfl hu] at h₁
    change p.a (cut T r)^2 ≤ p.a (cut T u.toNNReal)^2 at h₀
    rw [cut_real le_rfl hu] at h₀
    exact ⟨(min_le_right _ _).trans h₀,h₁.trans hDK⟩
  · intro u hu
    have h := hE _ (ht u hu)
    rw [Real.norm_eq_abs,cut_real le_rfl hu] at h
    exact h.trans hEK
  · intro t ht'
    have h := hF t ⟨bot_le,ht'⟩
    rw [Real.norm_eq_abs] at h
    exact h.trans hFK
  · dsimp [K]
    linarith [le_abs_self (p.s T),T.coe_nonneg,abs_nonneg A,abs_nonneg B,abs_nonneg D,
      abs_nonneg E,abs_nonneg F,abs_nonneg V]

end IGBlueprint.Lib.N4_1.SharedSlab

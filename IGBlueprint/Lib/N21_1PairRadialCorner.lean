import IGBlueprint.Lib.N21_1PairCornerUnique
import IGBlueprint.Lib.N21_1PairLifetime
import IGBlueprint.Lib.N21_1PairExtend
import IGBlueprint.Lib.SemimartExit

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N21_1Pair

/-- A frozen radial solution can be read as continuous adapted state
paths, after patching only an initial null event. -/
theorem exists_twoWord_state_paths {Ω : Type} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {F : Filtration ℝ≥0 mΩ} {q μ w l r : ℝ} {X : Ω → Radial}
    {B : ℝ≥0 → Ω → ℝ} (hB₀ : ∀ ω, B 0 ω = 0)
    (hX : Adapted F (fun t ω => (X ω).past t))
    (hsol : ∀ᵐ ω ∂P, (X ω).solves q μ (twoWord w l r) (B · ω))
    (hnull : ∀ S : Set Ω, MeasurableSet S → P S = 0 → MeasurableSet[F 0] S) :
    ∃ U : IterPaths F (fun _ => (0,(0,w))), ∀ᵐ ω ∂P, ∀ t,
      U.1 t ω = (gx (X ω) t,(gy (X ω) t,(X ω).W t)) := by
  classical
  let G := (toMeasurable P {ω | ¬(X ω).solves q μ (twoWord w l r) (B · ω)})ᶜ
  have hGm : MeasurableSet G := (measurableSet_toMeasurable _ _).compl
  have hGa : ∀ᵐ ω ∂P, ω ∈ G := by
    rw [ae_iff,show {ω | ω ∉ G} = toMeasurable P {ω | ¬(X ω).solves q μ (twoWord w l r) (B · ω)} by ext ω; simp [G],measure_toMeasurable]
    exact ae_iff.1 hsol
  have hG0 : MeasurableSet[F 0] G := by
    simpa only [compl_compl] using (hnull Gᶜ hGm.compl (ae_iff.1 hGa)).compl
  have hgood (ω : Ω) (hw : ω ∈ G) : (X ω).solves q μ (twoWord w l r) (B · ω) := by
    by_contra he
    exact hw (subset_toMeasurable P _ he)
  let U (t : ℝ≥0) (ω : Ω) := if ω ∈ G then (gx (X ω) t,(gy (X ω) t,(X ω).W t)) else (0,(0,w))
  have hUm (t : ℝ≥0) : Measurable[F t] (U t) :=
    Measurable.ite (F.mono zero_le _ hG0) (adapted_twoWord_state hX t) measurable_const
  have hUc (ω : Ω) : Continuous (U · ω) := by
    by_cases hω : ω ∈ G
    · have h := hgood ω hω
      simp only [U,hω,if_true]
      exact (h.1.1.sub (h.1.2.1 1)).prodMk (((h.1.2.1 0).sub h.1.1).prodMk h.1.1)
    · simp only [U,hω,if_false]
      exact continuous_const
  have hU0 (ω : Ω) : U 0 ω = (0,(0,w)) := by
    by_cases hω : ω ∈ G
    · have h := hgood ω hω
      have hx := gapX_eq h (show (0:ℝ≥0∞) ≤ (X ω).life from zero_le)
      have hy := gapY_eq h (show (0:ℝ≥0∞) ≤ (X ω).life from zero_le)
      have hw := drive_value_eq h (show (0:ℝ≥0∞) ≤ (X ω).life from zero_le)
      simp [hB₀,Cx,Cy] at hx hy hw
      simp [U,hω,hx,hy,hw]
    · simp [U,hω]
  exact ⟨⟨U,hUm,hUc,hU0⟩,hGa.mono fun ω hw t => by simp [U,hw]⟩

/-- The capped first exit of a continuous adapted process initially at
zero is strictly positive and bounds the process through the exit. -/
theorem pair_hitTime_bounds {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {Y : ℝ≥0 → Ω → ℝ} (hY : ∀ ω, Continuous (Y · ω)) (hY₀ : ∀ ω, Y 0 ω = 0)
    {T : ℝ≥0} (hT : 0 < T) (ω : Ω) :
    0 < Semimart.hitTime Y T ω ∧ ∀ t ≤ Semimart.hitTime Y T ω, |Y t ω| ≤ 1 := by
  have hpos : (0:WithTop ℝ≥0) < MathFin.exitTime Y 1 ω := by
    by_contra h
    obtain ⟨s,hs,he⟩ := (MathFin.exitTime_le_iff hY 1 0 ω).1 (not_lt.1 h)
    have hs' : s = 0 := le_antisymm hs.2 zero_le
    simp [hs',hY₀] at he
    norm_num at he
  have hcoe := Semimart.coe_hitTime Y T ω
  refine ⟨?_,?_⟩
  · apply WithTop.coe_lt_coe.1
    rw [hcoe]
    exact lt_min hpos (WithTop.coe_lt_coe.2 hT)
  · intro t ht
    simpa only [Nat.cast_one] using MathFin.abs_le_of_le_exitTime hY hpos ((WithTop.coe_le_coe.2 ht).trans (hcoe.symm ▸ min_le_left _ _))

/-- Two frozen radial solutions at the double corner, driven by the same
Brownian motion, agree almost surely throughout a positive common
localization interval in the original clock. -/
theorem twoWord_local_pathwise {Ω : Type} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ}
    {q μ w l r : ℝ} (hq : 0 < q) (hl : -2 < l) (hr : -2 < r)
    {X₁ X₂ : Ω → Radial} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredBrownianReal F B P) (hBc : ∀ ω, Continuous (B · ω)) (hB₀ : ∀ ω, B 0 ω = 0)
    (hX₁ : Adapted F (fun t ω => (X₁ ω).past t)) (hX₂ : Adapted F (fun t ω => (X₂ ω).past t))
    (hs₁ : ∀ᵐ ω ∂P, (X₁ ω).solves q μ (twoWord w l r) (B · ω))
    (hs₂ : ∀ᵐ ω ∂P, (X₂ ω).solves q μ (twoWord w l r) (B · ω))
    (hnull : ∀ S : Set Ω, MeasurableSet S → P S = 0 → MeasurableSet[F 0] S) :
    ∃ τ : Ω → ℝ≥0, IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)) ∧
      ∀ᵐ ω ∂P, 0 < τ ω ∧ (τ ω:ℝ≥0∞) ≤ (X₁ ω).life ∧ (τ ω:ℝ≥0∞) ≤ (X₂ ω).life ∧
        ∀ t ≤ τ ω, (X₁ ω).W t = (X₂ ω).W t ∧ ∀ i, (X₁ ω).V i t = (X₂ ω).V i t := by
  obtain ⟨rem,hrem,hremb,hremEq,hremp⟩ := exists_extended_cot_remainder
  obtain ⟨U₁,hU₁⟩ := exists_twoWord_state_paths hB₀ hX₁ hs₁ hnull
  obtain ⟨U₂,hU₂⟩ := exists_twoWord_state_paths hB₀ hX₂ hs₂ hnull
  let z : ℝ × (ℝ × ℝ) := (0,(0,w))
  let Y (t : ℝ≥0) (ω : Ω) := 10*max ‖U₁.1 t ω-z‖ ‖U₂.1 t ω-z‖
  have hYm (t : ℝ≥0) : Measurable[F t] (Y t) := by
    have h₁ : Measurable[F t] (fun ω => U₁.1 t ω-z) := (U₁.2.1 t).sub_const z
    have h₂ : Measurable[F t] (fun ω => U₂.1 t ω-z) := (U₂.2.1 t).sub_const z
    have hn₁ : Measurable[F t] (fun ω => ‖U₁.1 t ω-z‖) := continuous_norm.measurable.comp h₁
    have hn₂ : Measurable[F t] (fun ω => ‖U₂.1 t ω-z‖) := continuous_norm.measurable.comp h₂
    exact measurable_const.mul (hn₁.max hn₂)
  have hYc (ω : Ω) : Continuous (Y · ω) := continuous_const.mul
    ((((U₁.2.2.1 ω).sub continuous_const).norm).max (((U₂.2.2.1 ω).sub continuous_const).norm))
  have hY₀ (ω : Ω) : Y 0 ω = 0 := by simp [Y,z,U₁.2.2.2,U₂.2.2.2]
  let ζ₁ (ω : Ω) := (min 1 (X₁ ω).life).toNNReal
  let ζ₂ (ω : Ω) := (min 1 (X₂ ω).life).toNNReal
  let τ (ω : Ω) := min (Semimart.hitTime Y 1 ω) (min (ζ₁ ω) (ζ₂ ω))
  have hζ₁ := isStoppingTime_capped_radialLife hX₁ 1
  have hζ₂ := isStoppingTime_capped_radialLife hX₂ 1
  have hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)) := by
    simpa only [τ,ζ₁,ζ₂,WithTop.coe_min,ENNReal.coe_one] using (Semimart.isStoppingTime_hitTime hYm hYc 1).min (hζ₁.min hζ₂)
  have hτT (ω : Ω) : τ ω ≤ 1 := (min_le_left _ _).trans (Semimart.hitTime_le Y 1 ω)
  have hτ₁ (ω : Ω) : (τ ω:ℝ≥0∞) ≤ (X₁ ω).life := by
    have he : (ζ₁ ω:ℝ≥0∞) = min 1 (X₁ ω).life := ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_left _ _))
    exact (ENNReal.coe_le_coe.2 ((min_le_right _ _).trans (min_le_left _ _))).trans (he.symm ▸ min_le_right _ _)
  have hτ₂ (ω : Ω) : (τ ω:ℝ≥0∞) ≤ (X₂ ω).life := by
    have he : (ζ₂ ω:ℝ≥0∞) = min 1 (X₂ ω).life := ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_left _ _))
    exact (ENNReal.coe_le_coe.2 ((min_le_right _ _).trans (min_le_right _ _))).trans (he.symm ▸ min_le_right _ _)
  have hnorm (ω : Ω) (t : ℝ≥0) (ht : t ≤ τ ω) : ‖U₁.1 t ω-z‖ ≤ 1/10 ∧ ‖U₂.1 t ω-z‖ ≤ 1/10 := by
    have hh := (pair_hitTime_bounds (mΩ := mΩ) hYc hY₀ (show (0:ℝ≥0) < 1 from one_pos) ω).2 t (ht.trans (min_le_left _ _))
    rw [abs_of_nonneg (by dsimp [Y]; positivity)] at hh
    have he₁ := le_max_left ‖U₁.1 t ω-z‖ ‖U₂.1 t ω-z‖
    have he₂ := le_max_right ‖U₁.1 t ω-z‖ ‖U₂.1 t ω-z‖
    dsimp [Y] at hh
    exact ⟨by linarith,by linarith⟩
  have hpath : ∀ᵐ ω ∂P, 0 < τ ω ∧
      ExtendedPairPath q μ l r rem (B · ω) (fun t => (U₁.1 t ω).1)
        (fun t => (U₁.1 t ω).2.1) (fun t => (U₁.1 t ω).2.2) (τ ω) ∧
      ExtendedPairPath q μ l r rem (B · ω) (fun t => (U₂.1 t ω).1)
        (fun t => (U₂.1 t ω).2.1) (fun t => (U₂.1 t ω).2.2) (τ ω) ∧
      ∀ t ≤ τ ω, ‖U₁.1 t ω‖ ≤ |w|+1 ∧ ‖U₂.1 t ω‖ ≤ |w|+1 := by
    filter_upwards [hs₁,hs₂,hU₁,hU₂] with ω hs₁' hs₂' hU₁' hU₂'
    have hζ₁p : 0 < ζ₁ ω := ENNReal.toNNReal_pos (ne_of_gt (lt_min one_pos (twoWord_life_pos hs₁' (hB₀ ω) hl hr)))
      (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_left _ _))
    have hζ₂p : 0 < ζ₂ ω := ENNReal.toNNReal_pos (ne_of_gt (lt_min one_pos (twoWord_life_pos hs₂' (hB₀ ω) hl hr)))
      (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_left _ _))
    have hsmall (U : ℝ≥0 → ℝ × (ℝ × ℝ)) (R : Radial)
        (hU : ∀ t, U t = (gx R t,(gy R t,R.W t)))
        (hb : ∀ t ≤ τ ω, ‖U t-z‖ ≤ 1/10) : ∀ t ≤ τ ω, gx R t ≤ 1/10 ∧ gy R t ≤ 1/10 := by
      intro t ht
      have hh := hb t ht
      rw [hU t] at hh
      simp only [z,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_zero,max_le_iff,Real.norm_eq_abs] at hh
      exact ⟨(le_abs_self _).trans hh.1,(le_abs_self _).trans hh.2.1⟩
    have hh₁ := extendedPairPath_of_twoWord hs₁' (hB₀ ω) (hτ₁ ω) hremEq
      (hsmall (fun t => U₁.1 t ω) (X₁ ω) hU₁' (fun t ht => (hnorm ω t ht).1))
    have hh₂ := extendedPairPath_of_twoWord hs₂' (hB₀ ω) (hτ₂ ω) hremEq
      (hsmall (fun t => U₂.1 t ω) (X₂ ω) hU₂' (fun t ht => (hnorm ω t ht).2))
    refine ⟨lt_min (pair_hitTime_bounds (mΩ := mΩ) hYc hY₀ one_pos ω).1 (lt_min hζ₁p hζ₂p),
      hh₁.congr (fun t _ => (congrArg Prod.fst (hU₁' t)).symm) (fun t _ => (congrArg (fun v => v.2.1) (hU₁' t)).symm)
        (fun t _ => (congrArg (fun v => v.2.2) (hU₁' t)).symm),
      hh₂.congr (fun t _ => (congrArg Prod.fst (hU₂' t)).symm) (fun t _ => (congrArg (fun v => v.2.1) (hU₂' t)).symm)
        (fun t _ => (congrArg (fun v => v.2.2) (hU₂' t)).symm),?_⟩
    have hz : ‖z‖ = |w| := by simp [z,Prod.norm_def,Real.norm_eq_abs,abs_nonneg]
    intro t ht
    have hb (v : ℝ × (ℝ × ℝ)) (hv : ‖v-z‖ ≤ 1/10) : ‖v‖ ≤ |w|+1 := by
      calc
        ‖v‖ = ‖(v-z)+z‖ := by rw [sub_add_cancel]
        _ ≤ ‖v-z‖+‖z‖ := norm_add_le _ _
        _ ≤ _ := by rw [hz]; linarith
    exact ⟨hb _ (hnorm ω t ht).1,hb _ (hnorm ω t ht).2⟩
  have he := extended_corner_indistinguishable hq hl hr hrem hremb hremp
    (show 0 ≤ |w|+1 by positivity) (fun _ => ⟨rfl,rfl⟩) U₁ U₂ hnull hB hBc hB₀ one_pos hτ hτT hpath
  refine ⟨τ,hτ,?_⟩
  filter_upwards [he,hpath,hs₁,hs₂,hU₁,hU₂] with ω he' hp hs₁' hs₂' hU₁' hU₂'
  have hW (t : ℝ≥0) (ht : t ≤ τ ω) : (X₁ ω).W t = (X₂ ω).W t := by
    have hw := he' t ht
    rw [hU₁' t,hU₂' t] at hw
    exact congrArg (fun v => v.2.2) hw
  exact ⟨hp.1,hτ₁ ω,hτ₂ ω,fun t ht => ⟨hW t ht,radial_force_eq_of_driver_eq hs₁' hs₂' (hτ₁ ω) (hτ₂ ω) hW t ht⟩⟩

end IGBlueprint.Lib.N21_1Pair

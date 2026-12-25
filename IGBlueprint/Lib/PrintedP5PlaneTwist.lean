import IGBlueprint.Lib.N21_2Unique
import IGBlueprint.Lib.N46_2FinCam
import IGBlueprint.Lib.N28_4FinCanon
import IGBlueprint.Lib.N28_2FinMove

/-! # Moving and tilting the field modulo the period

The character of the field modulo the period, after the window is moved and a
test function is added, is the character of the tilted field. -/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real ENNReal

namespace IGBlueprint.PrintedP5

open IGBlueprint IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N46_2Fin

/-- Adding a constant before or after moving the field is the same. -/
theorem moveField_const (w : ℂ) (v c : ℝ) (H : Fld ⊤) :
    moveField ⊤ w (v + c) H = shift (moveField ⊤ w v H) c ∧
      moveField ⊤ w v (shift H c) = shift (moveField ⊤ w v H) c := by
  have hm : ∀ y ∈ points (⊤ : Window), y + w ∈ points (⊤ : Window) := fun _ _ => trivial
  constructor
  · refine IGBlueprint.Lib.N25_2.fld_ext fun φ => ?_
    rw [IGBlueprint.Lib.N21_2.shift_apply, IGBlueprint.Lib.N28_2Fin.moveField_apply hm,
      IGBlueprint.Lib.N28_2Fin.moveField_apply hm]
    ring
  · refine IGBlueprint.Lib.N25_2.fld_ext fun φ => ?_
    rw [IGBlueprint.Lib.N21_2.shift_apply, IGBlueprint.Lib.N28_2Fin.moveField_apply hm,
      IGBlueprint.Lib.N28_2Fin.moveField_apply hm, IGBlueprint.Lib.N21_2.shift_apply,
      IGBlueprint.Lib.N28_2Fin.mass_bk]
    ring

/-- Moving the field with a random additive constant only sees the constant
modulo the period. -/
theorem add_move {P0 : ℝ} (θ : PlaneTest) (w : ℂ) (v z : ℝ) (H : Fld ⊤) (hP0 : 0 < P0) :
    reduceField P0 (moveField ⊤ w (v + z) H + regular ⊤ (θ : ℂ → ℝ))
      = add θ (nf P0 w v (reduceField P0 (shift H z)).rep) := by
  obtain ⟨X, hX⟩ : ∃ X, X = reduceField P0 (shift H z) := ⟨_, rfl⟩
  rw [← hX]
  have h1 : reduceField P0 X.rep = reduceField P0 (shift H z) := by
    rw [IGBlueprint.Lib.N21_2.reduce_rep hP0, hX]
  obtain ⟨m, hm⟩ := IGBlueprint.Lib.N21_2.reduce_eq_iff.1 h1
  have h2 : moveField ⊤ w (v + z) H = shift (moveField ⊤ w v X.rep) (m * P0) := by
    rw [(moveField_const w v z H).1, ← (moveField_const w v z H).2, hm,
      (moveField_const w v _ X.rep).2]
  have h3 : add θ (nf P0 w v X.rep)
      = reduceField P0 (moveField ⊤ w v X.rep + regular ⊤ (θ : ℂ → ℝ)) := by
    unfold add nf
    exact IGBlueprint.Lib.N22_1Fin.slide_reduce hP0 _ _
  rw [h3, h2, ← IGBlueprint.Lib.N22_1Fin.shift_add]
  exact (IGBlueprint.Lib.N21_2.reduce_eq_iff.2 ⟨m, rfl⟩).symm

theorem cis_rep_reduce {P0 : ℝ} (hP0 : 0 < P0) (M : Fld ⊤) (φ : Test ⊤)
    (hφ : resonant P0 φ) : (reduceField P0 M).character φ = cis (M φ) := by
  obtain ⟨m, hm⟩ := IGBlueprint.Lib.N21_2.reduce_eq_iff.1
    (IGBlueprint.Lib.N21_2.reduce_rep hP0 (reduceField P0 M))
  obtain ⟨n, hn⟩ := hφ
  have h1 : M φ = (reduceField P0 M).rep φ + 2 * π * ((m * n : ℤ) : ℝ) := by
    conv_lhs => rw [hm]
    rw [IGBlueprint.Lib.N21_2.shift_apply, mul_assoc, hn]
    push_cast
    ring
  unfold ModField.character
  rw [h1, IGBlueprint.Lib.N21_2.cis_add, IGBlueprint.Lib.N21_2.cis_int, mul_one]

theorem measurable_character {P0 : ℝ} (hP0 : 0 < P0) (φ : Test ⊤) :
    Measurable fun y : WPField P0 => y.character φ := by
  have h : Measurable fun y : WPField P0 => y.rep φ :=
    (LQGMetric.GFFInv.measurable_pair φ).comp (IGBlueprint.Lib.N21_2.measurable_rep hP0)
  exact Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp h).mul_const _)

variable {P0 : ℝ}

theorem measurable_nfrep (hP0 : 0 < P0) (w : ℂ) (v : ℝ) :
    Measurable fun y : WPField P0 => nf P0 w v y.rep :=
  (measurable_nf P0 w v).comp (IGBlueprint.Lib.N21_2.measurable_rep hP0)

/-- **The twisted character.** -/
theorem twist {β : Type} [MeasurableSpace β] (hP0 : 0 < P0) (w : ℂ) (v : ℝ) (θ : PlaneTest)
    (J : Measure (β × WPField P0)) (hJ : J.map Prod.snd = wpField P0) (φ φ' : Test ⊤)
    (hφ' : ∀ t, φ' t = φ (t + w)) (hφ : resonant P0 φ) (S : Set (WPField P0))
    (hS : MeasurableSet S) :
    ∫ y in (fun y => add θ (nf P0 w v y.rep)) ⁻¹' S, y.character φ ∂(wpField P0)
      = cis (-(v * mass φ + ∫ t, θ t * φ' t))
        * ∫ x in Prod.snd ⁻¹' S, x.2.character φ'
            ∂(J.withDensity fun x => ENNReal.ofReal (Real.exp (crd θ x.2 - enr θ / 2))) := by
  have hm : ∀ y ∈ points (⊤ : Window), y + w ∈ points (⊤ : Window) := fun _ _ => trivial
  have hbk : IGBlueprint.Lib.N28_2Fin.bk (V := ⊤) (U := ⊤) w hm φ' = φ := by
    refine TestFunction.ext fun t => ?_
    rw [IGBlueprint.Lib.N28_2Fin.bk_apply, hφ', sub_add_cancel]
  have hmass : mass φ' = mass φ := by
    conv_rhs => rw [← hbk]
    rw [IGBlueprint.Lib.N28_2Fin.mass_bk]
  have hφ'r : resonant P0 φ' := by
    unfold resonant
    rw [hmass]
    exact hφ
  have hM : Measurable fun y : WPField P0 => nf P0 w v y.rep := measurable_nfrep hP0 w v
  have hA : Measurable (add (r := P0) θ) := measurable_add hP0 θ
  have hchar := measurable_character hP0 φ'
  -- the move
  have h1 : ∀ y : WPField P0, y.character φ
      = cis (-(v * mass φ)) * (nf P0 w v y.rep).character φ' := by
    intro y
    have h : (nf P0 w v y.rep).character φ' = y.character φ * cis (v * mass φ) := by
      unfold nf
      rw [cis_rep_reduce hP0 _ _ hφ'r, IGBlueprint.Lib.N28_2Fin.moveField_apply hm, hbk, hmass,
        IGBlueprint.Lib.N21_2.cis_add]
      rfl
    have h0 : cis (v * mass φ) * cis (-(v * mass φ)) = 1 := by
      rw [← IGBlueprint.Lib.N21_2.cis_add, add_neg_cancel]
      simp [cis]
    rw [h, mul_comm (y.character φ), ← mul_assoc, mul_comm (cis (-(v * mass φ))), h0, one_mul]
  -- the added function
  have h2 : ∀ z : WPField P0, z.character φ'
      = cis (-(∫ t, θ t * φ' t)) * (add θ z).character φ' := by
    intro z
    have h : (add θ z).character φ' = z.character φ' * cis (∫ t, θ t * φ' t) := by
      unfold add IGBlueprint.Lib.N22_1Fin.slide
      rw [cis_rep_reduce hP0 _ _ hφ'r]
      show cis (z.rep φ' + regular ⊤ (θ : ℂ → ℝ) φ') = _
      rw [IGBlueprint.Lib.N34_5FinPrj.reg_test, IGBlueprint.Lib.N21_2.cis_add]
      rfl
    have h0 : cis (∫ t, θ t * φ' t) * cis (-(∫ t, θ t * φ' t)) = 1 := by
      rw [← IGBlueprint.Lib.N21_2.cis_add, add_neg_cancel]
      simp [cis]
    rw [h, mul_comm (z.character φ'), ← mul_assoc, mul_comm (cis (-_)), h0, one_mul]
  have hlaw : (J.withDensity fun x => ENNReal.ofReal (Real.exp (crd θ x.2 - enr θ / 2))).map
      Prod.snd = (wpField P0).map (add θ) := by
    refine Measure.ext fun A hAm => ?_
    have h3 := add_law (r := P0) hP0 θ 1 hAm
    rw [one_smul] at h3
    simp only [one_mul, one_pow] at h3
    have hf : Measurable fun g : WPField P0 =>
        ENNReal.ofReal (Real.exp (crd θ g - enr θ / 2)) := by
      have hc : Measurable fun g : WPField P0 => crd θ g :=
        (LQGMetric.GFFInv.measurable_pair _).comp (IGBlueprint.Lib.N21_2.measurable_rep hP0)
      exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (hc.sub_const _))
    rw [Measure.map_apply measurable_snd hAm, withDensity_apply _ (measurable_snd hAm),
      Measure.map_apply hA hAm, h3, ← hJ, setLIntegral_map hAm hf measurable_snd]
  set Q := J.withDensity fun x => ENNReal.ofReal (Real.exp (crd θ x.2 - enr θ / 2)) with hQ
  have hmap : (wpField P0).map (fun y => nf P0 w v y.rep) = wpField P0 := map_nf hP0 w v
  have hpre : (fun y => add θ (nf P0 w v y.rep)) ⁻¹' S
      = (fun y : WPField P0 => nf P0 w v y.rep) ⁻¹' (add θ ⁻¹' S) := rfl
  calc ∫ y in (fun y => add θ (nf P0 w v y.rep)) ⁻¹' S, y.character φ ∂(wpField P0)
      = cis (-(v * mass φ)) * ∫ y in (fun y : WPField P0 => nf P0 w v y.rep) ⁻¹' (add θ ⁻¹' S),
          (nf P0 w v y.rep).character φ' ∂(wpField P0) := by
        rw [hpre, ← integral_const_mul]
        exact setIntegral_congr_fun (hM (hA hS)) fun y _ => h1 y
    _ = cis (-(v * mass φ)) * ∫ z in add θ ⁻¹' S, z.character φ' ∂(wpField P0) := by
        conv_rhs => rw [← hmap]
        rw [setIntegral_map (hA hS) hchar.aestronglyMeasurable hM.aemeasurable]
    _ = cis (-(v * mass φ)) * (cis (-(∫ t, θ t * φ' t))
          * ∫ z in add θ ⁻¹' S, (add θ z).character φ' ∂(wpField P0)) := by
        rw [← integral_const_mul (cis (-(∫ t, θ t * φ' t)))]
        congr 1
        exact setIntegral_congr_fun (hA hS) fun z _ => h2 z
    _ = cis (-(v * mass φ)) * (cis (-(∫ t, θ t * φ' t))
          * ∫ g in S, g.character φ' ∂(Q.map Prod.snd)) := by
        rw [hlaw, setIntegral_map hS hchar.aestronglyMeasurable hA.aemeasurable]
    _ = _ := by
        rw [setIntegral_map hS hchar.aestronglyMeasurable measurable_snd.aemeasurable,
          ← mul_assoc, ← IGBlueprint.Lib.N21_2.cis_add]
        congr 2
        ring

end IGBlueprint.PrintedP5

import IGBlueprint.Lib.N4_6FieldCompose
import IGBlueprint.Lib.N4_6TestCode

/-! Joint measurability of the frozen field pullback under a varying conformal
embedding of an arbitrary fixed observation window. The test push uses the
measurable inverse and its difference quotients on the actual image. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Complex
open scoped Classical

namespace IGBlueprint.Lib.N4_6FieldRandom

open IGBlueprint IGBlueprint.Lib.N4_6FieldCompose

/-- A Borel version of the derivative at a fixed coordinate, agreeing with the
actual complex derivative wherever that derivative exists. -/
theorem exists_measurable_deriv_at {Ω : Type*} [MeasurableSpace Ω] {G : Ω → ℂ → ℂ}
    (hm : ∀ z, Measurable fun ω => G ω z) (z : ℂ) :
    ∃ d : Ω → ℂ, Measurable d ∧ ∀ ω, DifferentiableAt ℂ (G ω) z → d ω = deriv (G ω) z := by
  let f (n : ℕ) (ω : Ω) := ((n : ℂ)+1) • (G ω (z+((n : ℂ)+1)⁻¹ • (1 : ℂ))-G ω z)
  let d (ω : Ω) := limUnder atTop fun n => f n ω
  have hfm (n : ℕ) : Measurable (f n) := by
    change Measurable fun ω => ((n : ℂ)+1) • (G ω (z+((n : ℂ)+1)⁻¹ • (1 : ℂ))-G ω z)
    exact ((hm (z+((n : ℂ)+1)⁻¹ • (1 : ℂ))).sub (hm z)).const_smul ((n : ℂ)+1)
  refine ⟨d,(StronglyMeasurable.limUnder fun n => (hfm n).stronglyMeasurable).measurable,?_⟩
  intro ω hdiff
  apply Tendsto.limUnder_eq
  have hlim := hdiff.hasFDerivAt.lim (1 : ℂ) (c := fun n : ℕ => (n : ℂ)+1) (l := atTop) (by
    refine tendsto_atTop_mono (fun n => ?_) (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    rw [show ((n : ℂ)+1) = ((n+1 : ℝ) : ℂ) by push_cast; ring,norm_real,Real.norm_eq_abs]
    exact le_abs_self _)
  exact hlim

/-- Arbitrary fixed source and target windows admit jointly Borel transport of
fields, if the random conformal embedding has pointwise measurable inverse on
its Borel-observed image and a jointly measurable continuous correction. -/
theorem measurable_pullAdd_family {Ω : Type*} [MeasurableSpace Ω] {U V : Window}
    {F G : Ω → ℂ → ℂ} {b : Ω → ℂ → ℝ}
    (hd : ∀ ω, DifferentiableOn ℂ (F ω) (points V)) (hi : ∀ ω, InjOn (F ω) (points V))
    (hm : ∀ ω, MapsTo (F ω) (points V) (points U)) (hb : ∀ ω, ContinuousOn (b ω) (points V))
    (hg : ∀ ω z, z ∈ points V → G ω (F ω z) = z)
    (hdom : ∀ z, MeasurableSet {ω | z ∈ F ω '' points V})
    (hGm : ∀ z, Measurable fun ω => G ω z) (hbm : Measurable fun p : Ω × ℂ => b p.1 p.2) :
    Measurable fun p : Ω × Fld U => pullAdd V (F p.1) (b p.1) p.2 := by
  choose P hPs hPe hPi hPj using fun ω => pullAdd_rule (hd ω) (hi ω) (hm ω) (hb ω)
  refine LQGMetric.measurable_distOn_iff.2 fun φ => ?_
  have hP (z : ℂ) : Measurable fun ω => P ω φ z := by
    obtain ⟨d,hdm,hdval⟩ := exists_measurable_deriv_at hGm z
    have he : (fun ω => P ω φ z) = fun ω =>
        if z ∈ F ω '' points V then ‖d ω‖^2 * φ (G ω z) else 0 := by
      funext ω
      by_cases hz : z ∈ F ω '' points V
      · rw [if_pos hz]
        obtain ⟨w,hw,rfl⟩ := hz
        have hGd := SmallGammaGeodesics.CC.hasDerivAt_leftInv V.isOpen (hd ω) (hi ω) (hg ω) (show F ω w ∈ F ω '' points V from ⟨w,hw,rfl⟩)
        have he' := hdval ω hGd.differentiableAt
        have hg' := hg ω w hw
        rw [he',hGd.deriv,hg',norm_inv]
        have hn : ‖deriv (F ω) w‖ ≠ 0 := norm_ne_zero_iff.2 (QuantumZipper.CA.deriv_ne_zero_of_injOn V.isOpen (hd ω) (hi ω) hw)
        have hJ := hPj ω φ w hw
        field_simp [hn] at ⊢
        linarith
      · rw [if_neg hz]
        exact image_eq_zero_of_notMem_tsupport fun ht => hz (hPs ω φ ht)
    rw [he]
    exact Measurable.ite (hdom z) ((hdm.norm.pow_const 2).mul (φ.continuous.measurable.comp (hGm z))) measurable_const
  obtain ⟨E,hEm,hE⟩ := N4_6TestCode.exists_test_pairing_version hP
  have hEval : Measurable fun p : Ω × Fld U => p.2 (P p.1 φ) := by
    have he : (fun p : Ω × Fld U => p.2 (P p.1 φ)) = E := by
      funext p
      exact (hE p.1 p.2 (P p.1 φ) (fun _ => rfl)).symm
    rw [he]
    exact hEm
  have hIntegrand : Measurable fun p : Ω × ℂ => b p.1 p.2 * φ p.2 := hbm.mul (φ.continuous.measurable.comp measurable_snd)
  have hInt : Measurable fun ω => ∫ z, b ω z * φ z :=
    hIntegrand.stronglyMeasurable.integral_prod_right'.measurable
  have he : (fun p : Ω × Fld U => pullAdd V (F p.1) (b p.1) p.2 φ) =
      fun p => p.2 (P p.1 φ) + ∫ z, b p.1 z * φ z := funext fun p => hPe p.1 p.2 φ
  rw [he]
  exact hEval.add (hInt.comp measurable_fst)

end IGBlueprint.Lib.N4_6FieldRandom

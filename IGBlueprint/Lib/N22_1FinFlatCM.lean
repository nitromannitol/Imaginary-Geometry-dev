import IGBlueprint.Lib.N22_1FinFlat
import IGBlueprint.Lib.N22_1FinInv
import IGBlueprint.Lib.N22_1FinIdx

/-!
# Node 22.1, uniqueness: Cameron--Martin for the flat plane field

`lintegral_flat_add`: the flat field shifted by a smooth compactly supported function `θ` has the
density `exp(⟨x, Lθ⟩ - E(θ)/2)`. `flat_dir`: characters of the flat field weighted by an integrable
function `b` which is unchanged by the shifts `s θ` transform under `Lθ` as Gaussian ones.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N22_1Fin

open IGBlueprint LQGMetric LQGMetric.MarkovZB

/-- a fixed test of mass one -/
def unitT : TestC := unitTest ⊤

theorem mass_unitT : mass unitT = 1 := N25_2Pin.mass_unitTest (V := ⊤) ⟨0, trivial⟩

/-- the mass-zero part of a test -/
def part0 (φ : TestC) : TestC0 := ⟨φ - mass φ • unitT, by
  show mass (φ - mass φ • unitT) = 0
  rw [mass_sub', mass_smul', mass_unitT, mul_one, sub_self]⟩

/-- the mass-zero pairings and the pairing with the unit test -/
def coords (x : Fld ⊤) : (TestC0 → ℝ) × ℝ := (pair0 x, x unitT)

theorem coords_apply (x : Fld ⊤) (φ : TestC) :
    x φ = (coords x).1 (part0 φ) + mass φ * (coords x).2 := by
  show x φ = x (φ - mass φ • unitT) + mass φ * x unitT
  rw [map_sub, map_smul, smul_eq_mul, sub_add_cancel]

theorem measurable_coords : Measurable coords :=
  measurable_pair0.prodMk (measurable_distOn_apply _)

theorem comap_coords : (inferInstance : MeasurableSpace (Fld ⊤)) ≤
    MeasurableSpace.comap coords inferInstance := by
  have h : @Measurable _ _ (MeasurableSpace.comap coords inferInstance) _ (id : Fld ⊤ → Fld ⊤) := by
    refine (@measurable_distOn_iff ⊤ _ (MeasurableSpace.comap coords inferInstance) id).2
      fun φ => ?_
    have e : (fun x : Fld ⊤ => id x φ) =
        (fun y : (TestC0 → ℝ) × ℝ => y.1 (part0 φ) + mass φ * y.2) ∘ coords :=
      funext fun x => coords_apply x φ
    rw [e]
    exact (((measurable_pi_apply _).comp measurable_fst).add
      (measurable_snd.const_mul _)).comp (comap_measurable coords)
  intro s hs
  exact h hs

theorem exists_coords {F : Fld ⊤ → ℝ≥0∞} (hF : Measurable F) :
    ∃ G : (TestC0 → ℝ) × ℝ → ℝ≥0∞, Measurable G ∧ ∀ x, F x = G (coords x) := by
  have h : Measurable[MeasurableSpace.comap coords inferInstance] F := hF.mono comap_coords le_rfl
  obtain ⟨G, hG, e⟩ := h.exists_eq_measurable_comp
  exact ⟨G, hG, fun x => congrFun e x⟩

theorem coords_shift (x : Fld ⊤) (c : ℝ) : coords (shift x c) = (pair0 x, x unitT + c) := by
  refine Prod.ext (funext fun ψ => ?_) ?_
  · show shift x c ψ.1 = x ψ.1
    rw [N21_2.shift_apply, show mass ψ.1 = 0 from ψ.2, mul_zero, add_zero]
  · show shift x c unitT = _
    rw [N21_2.shift_apply, mass_unitT, mul_one]

theorem measurable_shift2 : Measurable fun x : Fld ⊤ × ℝ => shift x.1 x.2 :=
  N25_2.measurable_shiftMap

theorem lintegral_flat {F : Fld ⊤ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, F x ∂flat = ∫⁻ x, ∫⁻ c, F (shift x c) ∂(volume : Measure ℝ) ∂wpLaw := by
  unfold flat
  rw [lintegral_map hF measurable_shift2]
  exact lintegral_prod (fun x : Fld ⊤ × ℝ => F (shift x.1 x.2))
    (hF.comp measurable_shift2).aemeasurable

theorem lintegral_flat_coords {G : (TestC0 → ℝ) × ℝ → ℝ≥0∞} (hG : Measurable G) (k : Fld ⊤) :
    ∫⁻ x, G (coords (x + k)) ∂flat = ∫⁻ x, ∫⁻ c, G (pair0 (x + k), c) ∂(volume : Measure ℝ) ∂wpLaw := by
  have hm : Measurable fun x : Fld ⊤ => G (coords (x + k)) :=
    hG.comp (measurable_coords.comp (N25_2.measurable_add_fld k))
  rw [lintegral_flat hm]
  refine lintegral_congr fun x => ?_
  have e : ∀ c, coords (shift x c + k) = (pair0 (x + k), (x + k) unitT + c) := fun c => by
    rw [← shift_add, coords_shift]
  simp only [e]
  exact lintegral_add_left_eq_self (fun c => G (pair0 (x + k), c)) _

variable {U : Opens ℂ}

/-- **Cameron--Martin for the flat field.** -/
theorem lintegral_flat_add (θ : zsSub (U : Set ℂ)) {F : Fld ⊤ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, F (x + regular ⊤ θ.1) ∂flat =
      ∫⁻ x, F x * ENNReal.ofReal (Real.exp (x (lapT θ) - gradEnergy θ.1 / 2)) ∂flat := by
  obtain ⟨G, hG, hFG⟩ := exists_coords hF
  have hGm : Measurable fun ξ : TestC0 → ℝ => ∫⁻ c, G (ξ, c) := hG.lintegral_prod_right'
  have hd := (measurable_cmDensity (zsTest θ.2)).ennreal_ofReal
  have h1 := lawPair0_addFun_eq_withDensity wpLaw_spec.2 (zsTest θ.2)
  have h2 : Measurable fun x : Fld ⊤ => pair0 (addFun (id x) (testCont (zsTest θ.2))) :=
    measurable_pair0_addFun wpLaw_spec.2 _
  have e0 : ∀ x : Fld ⊤, x + regular ⊤ θ.1 = addFun (id x) (testCont (zsTest θ.2)) := fun x =>
    N21_2.field_ext fun φ => by
      show x φ + regular ⊤ θ.1 φ = x φ + ofCont (testCont (zsTest θ.2)) φ
      rw [N25_2.regular_apply (θ.2.1.continuous.locallyIntegrable.locallyIntegrableOn _)]
      congr 1
      unfold ofCont
      rw [Distribution.ofFun_apply
        ((testCont (zsTest θ.2)).continuous.locallyIntegrable.locallyIntegrableOn _)]
      exact integral_congr_ae (Eventually.of_forall fun z => mul_comm _ _)
  have e1 : ∫⁻ x, F (x + regular ⊤ θ.1) ∂flat =
      ∫⁻ ξ, (∫⁻ c, G (ξ, c)) ∂lawPair0 (fun x => addFun (id x) (testCont (zsTest θ.2))) wpLaw := by
    simp only [hFG]
    rw [lintegral_flat_coords hG]
    unfold lawPair0
    rw [lintegral_map hGm h2]
    exact lintegral_congr fun x => by rw [e0]
  have e2 : ∫⁻ x, F x * ENNReal.ofReal (Real.exp (x (lapT θ) - gradEnergy θ.1 / 2)) ∂flat =
      ∫⁻ ξ, (∫⁻ c, G (ξ, c)) * ENNReal.ofReal (cmDensity (zsTest θ.2) ξ)
        ∂lawPair0 (id : Fld ⊤ → Fld ⊤) wpLaw := by
    have hG' : Measurable fun y : (TestC0 → ℝ) × ℝ =>
        G y * ENNReal.ofReal (cmDensity (zsTest θ.2) y.1) := hG.mul (hd.comp measurable_fst)
    have h3 := lintegral_flat_coords hG' 0
    simp only [add_zero] at h3
    have e3 : ∀ x : Fld ⊤, F x * ENNReal.ofReal (Real.exp (x (lapT θ) - gradEnergy θ.1 / 2)) =
        G (coords x) * ENNReal.ofReal (cmDensity (zsTest θ.2) (coords x).1) := fun x => by
      rw [hFG]; rfl
    simp only [e3]
    rw [h3]
    unfold lawPair0
    refine Eq.trans ?_ (lintegral_map (hGm.mul hd) (measurable_pair0.comp measurable_id)).symm
    refine lintegral_congr fun x => ?_
    exact lintegral_mul_const _ (hG.comp measurable_prodMk_left)
  rw [e1, h1, lintegral_withDensity_eq_lintegral_mul _ hd hGm, e2]
  refine lintegral_congr fun ξ => ?_
  exact mul_comm _ _

theorem map_flat_add (θ : zsSub (U : Set ℂ)) : flat.map (fun x => x + regular ⊤ θ.1) =
    flat.withDensity fun x => ENNReal.ofReal (Real.exp (x (lapT θ) - gradEnergy θ.1 / 2)) := by
  have hd : Measurable fun x : Fld ⊤ =>
      ENNReal.ofReal (Real.exp (x (lapT θ) - gradEnergy θ.1 / 2)) :=
    (Real.measurable_exp.comp ((measurable_distOn_apply _).sub_const _)).ennreal_ofReal
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  rw [lintegral_map hF (N25_2.measurable_add_fld _), lintegral_flat_add θ hF,
    lintegral_withDensity_eq_lintegral_mul _ hd hF]
  exact lintegral_congr fun x => mul_comm _ _

theorem integral_flat_add (θ : zsSub (U : Set ℂ)) {F : Fld ⊤ → ℂ} (hF : Measurable F) :
    ∫ x, F (x + regular ⊤ θ.1) ∂flat =
      ∫ x, (Real.exp (x (lapT θ) - gradEnergy θ.1 / 2) : ℂ) * F x ∂flat := by
  have hd : Measurable fun x : Fld ⊤ =>
      ENNReal.ofReal (Real.exp (x (lapT θ) - gradEnergy θ.1 / 2)) :=
    (Real.measurable_exp.comp ((measurable_distOn_apply _).sub_const _)).ennreal_ofReal
  have h := integral_map (μ := flat) (N25_2.measurable_add_fld (regular ⊤ θ.1)).aemeasurable
    (f := F) hF.aestronglyMeasurable
  rw [map_flat_add θ, integral_withDensity_eq_integral_toReal_smul hd
    (ae_of_all _ fun x => ENNReal.ofReal_lt_top)] at h
  refine h.symm.trans (integral_congr_ae (Eventually.of_forall fun x => ?_))
  show (ENNReal.ofReal _).toReal • F x = _
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, Complex.real_smul]

/-- `b` is unchanged by the shifts along `θ` -/
def FlatInv (b : Fld ⊤ → ℂ) (θ : zsSub (U : Set ℂ)) : Prop :=
  ∀ s : ℝ, ∀ᵐ x ∂flat, b (x + regular ⊤ (s • θ).1) = b x

/-- the phase of a complex number -/
def phase (z : ℂ) : ℂ := z / ‖z‖

theorem norm_phase_le (z : ℂ) : ‖phase z‖ ≤ 1 := by
  unfold phase
  rw [norm_div, Complex.norm_real, norm_norm]
  exact div_self_le_one _

theorem norm_mul_phase (z : ℂ) : (‖z‖ : ℂ) * phase z = z := by
  unfold phase
  by_cases h : z = 0
  · simp [h]
  · field_simp [norm_ne_zero_iff.2 h]

theorem regular_smul_apply (θ : zsSub (U : Set ℂ)) (s : ℝ) (φ : TestC) :
    regular ⊤ (s • θ).1 φ = s * ∫ z, φ z * θ.1 z := by
  rw [N25_2.regular_apply ((s • θ).2.1.continuous.locallyIntegrable.locallyIntegrableOn _),
    ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun z => by
    show s * θ.1 z * φ z = _
    ring)

/-- **Characters of the flat field under a direction.** -/
theorem flat_dir (θ : zsSub (U : Set ℂ)) {b : Fld ⊤ → ℂ} (hb : Measurable b)
    (hi : Integrable b flat) (h : FlatInv b θ) (φ : TestC) :
    ∫ x, cis (x (φ + lapT θ)) * b x ∂flat =
      (Real.exp (-(gradEnergy θ.1 / 2) - ∫ z, φ z * θ.1 z) : ℂ) * ∫ x, cis (x φ) * b x ∂flat := by
  have hev : ∀ ψ : TestC, Measurable fun x : Fld ⊤ => x ψ := fun ψ => measurable_distOn_apply _
  have hcis : ∀ ψ : TestC, Measurable fun x : Fld ⊤ => cis (x ψ) := fun ψ =>
    continuous_cis.measurable.comp (hev ψ)
  have hbn : Measurable fun x => ‖b x‖ₑ := hb.enorm
  let μ : Measure (Fld ⊤) := flat.withDensity fun x => ‖b x‖ₑ
  have hfin : ∫⁻ x, ‖b x‖ₑ ∂flat < ⊤ := hi.2
  have hμ : IsFiniteMeasure μ := isFiniteMeasure_withDensity hfin.ne
  have hE : ∀ s : ℝ, gradEnergy (s • θ).1 = s ^ 2 * gradEnergy θ.1 := fun s =>
    gradEnergy_smul' s θ
  have hL : ∀ (s : ℝ) (x : Fld ⊤), x (lapT (s • θ)) = s * x (lapT θ) := fun s x => by
    rw [lapT_smul, map_smul, smul_eq_mul]
  have hto : ∀ g : Fld ⊤ → ℂ, ∫ x, g x ∂μ = ∫ x, (‖b x‖ : ℂ) * g x ∂flat := fun g => by
    have h1 := integral_withDensity_eq_integral_toReal_smul (μ := flat) hbn
      (ae_of_all _ fun x => enorm_lt_top) g
    refine h1.trans (integral_congr_ae (Eventually.of_forall fun x => ?_))
    show (‖b x‖ₑ).toReal • g x = _
    rw [toReal_enorm, Complex.real_smul]
  have hX : ∀ a : ℝ, Integrable (fun x : Fld ⊤ => Real.exp (a * x (lapT θ))) μ := fun a => by
    refine ⟨(Real.measurable_exp.comp ((hev _).const_mul a)).aestronglyMeasurable, ?_⟩
    have h1 := lintegral_flat_add (a • θ) hbn
    have h2 : ∫⁻ x, ‖b (x + regular ⊤ (a • θ).1)‖ₑ ∂flat = ∫⁻ x, ‖b x‖ₑ ∂flat :=
      lintegral_congr_ae ((h a).mono fun x hx => by simp only [hx])
    rw [h2] at h1
    have hm : Measurable fun x : Fld ⊤ => ENNReal.ofReal (Real.exp (a * x (lapT θ))) :=
      (Real.measurable_exp.comp ((hev _).const_mul a)).ennreal_ofReal
    unfold HasFiniteIntegral
    have e : ∀ x : Fld ⊤, ‖Real.exp (a * x (lapT θ))‖ₑ =
        ENNReal.ofReal (Real.exp (a * x (lapT θ))) := fun x => by
      rw [Real.enorm_eq_ofReal (Real.exp_pos _).le]
    simp only [e]
    rw [lintegral_withDensity_eq_lintegral_mul _ hbn hm]
    have e2 : ∀ x : Fld ⊤, ((fun x => ‖b x‖ₑ) * fun x : Fld ⊤ => ENNReal.ofReal (Real.exp (a * x (lapT θ)))) x =
        ENNReal.ofReal (Real.exp (a ^ 2 * gradEnergy θ.1 / 2)) * (‖b x‖ₑ *
          ENNReal.ofReal (Real.exp (x (lapT (a • θ)) - gradEnergy (a • θ).1 / 2))) := fun x => by
      show ‖b x‖ₑ * _ = _
      rw [mul_left_comm, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, hL, hE]
      congr 3; ring
    have hm2 : Measurable fun x : Fld ⊤ => ‖b x‖ₑ *
        ENNReal.ofReal (Real.exp (x (lapT (a • θ)) - gradEnergy (a • θ).1 / 2)) :=
      hbn.mul (Real.measurable_exp.comp ((hev _).sub_const _)).ennreal_ofReal
    rw [lintegral_congr e2, lintegral_const_mul _ hm2, ← h1]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin
  have key : ∀ t : ℝ, ∫ x : Fld ⊤, (cis (x φ) * phase (b x)) * Complex.exp (t * x (lapT θ)) ∂μ =
      (∫ x, cis (x φ) * b x ∂flat) * Complex.exp ((gradEnergy θ.1 / 2 : ℝ) * (t : ℂ) ^ 2 +
        (Complex.I * (∫ z, φ z * θ.1 z : ℝ)) * t) := fun t => by
    rw [hto]
    have h1 := integral_flat_add (t • θ) (F := fun x => cis (x φ) * b x) ((hcis φ).mul hb)
    have h2 : ∫ x, cis ((x + regular ⊤ (t • θ).1) φ) * b (x + regular ⊤ (t • θ).1) ∂flat =
        cis (t * ∫ z, φ z * θ.1 z) * ∫ x, cis (x φ) * b x ∂flat := by
      rw [← integral_const_mul]
      refine integral_congr_ae ((h t).mono fun x hx => ?_)
      show cis (x φ + regular ⊤ (t • θ).1 φ) * _ = _
      rw [hx, regular_smul_apply, cis_add']; ring
    have e : ∀ x : Fld ⊤, (‖b x‖ : ℂ) * ((cis (x φ) * phase (b x)) * Complex.exp (t * x (lapT θ))) =
        (Real.exp (t ^ 2 * gradEnergy θ.1 / 2) : ℂ) *
          ((Real.exp (x (lapT (t • θ)) - gradEnergy (t • θ).1 / 2) : ℂ) * (cis (x φ) * b x)) :=
      fun x => by
        rw [hL, hE]
        have e1 : (Real.exp (t ^ 2 * gradEnergy θ.1 / 2) : ℂ) *
            (Real.exp (t * x (lapT θ) - t ^ 2 * gradEnergy θ.1 / 2) : ℂ) =
            Complex.exp (t * x (lapT θ)) := by
          rw [← Complex.ofReal_mul, ← Real.exp_add, Complex.ofReal_exp]
          congr 1; push_cast; ring
        rw [← mul_assoc (Real.exp (t ^ 2 * gradEnergy θ.1 / 2) : ℂ), e1]
        calc _ = Complex.exp (t * x (lapT θ)) * (cis (x φ) * ((‖b x‖ : ℂ) * phase (b x))) := by ring
          _ = _ := by rw [norm_mul_phase]
    simp only [e]
    rw [integral_const_mul, ← h1, h2]
    have e2 : Complex.exp ((gradEnergy θ.1 / 2 : ℝ) * (t : ℂ) ^ 2 +
        (Complex.I * (∫ z, φ z * θ.1 z : ℝ)) * t) =
        (Real.exp (t ^ 2 * gradEnergy θ.1 / 2) : ℂ) * cis (t * ∫ z, φ z * θ.1 z) := by
      unfold cis
      rw [Complex.ofReal_exp, ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [e2]; ring
  have hfm : Measurable fun x : Fld ⊤ => cis (x φ) * phase (b x) :=
    (hcis φ).mul (hb.div (Complex.measurable_ofReal.comp hb.norm))
  have h1 := exp_of_real (μ := μ) (X := fun x : Fld ⊤ => x (lapT θ))
    (f := fun x => cis (x φ) * phase (b x)) (hev _).aemeasurable hX
    hfm.aestronglyMeasurable (C := 1) (Eventually.of_forall fun x => by
      rw [norm_mul, norm_cis1, one_mul]; exact norm_phase_le _) key Complex.I
  rw [hto] at h1
  have e3 : ∀ x : Fld ⊤, (‖b x‖ : ℂ) * ((cis (x φ) * phase (b x)) *
      Complex.exp (Complex.I * x (lapT θ))) = cis (x (φ + lapT θ)) * b x := fun x => by
    rw [map_add, cis_add']
    have : Complex.exp (Complex.I * x (lapT θ)) = cis (x (lapT θ)) := by
      unfold cis; rw [mul_comm]
    rw [this]
    calc _ = cis (x φ) * cis (x (lapT θ)) * ((‖b x‖ : ℂ) * phase (b x)) := by ring
      _ = _ := by rw [norm_mul_phase]
  simp only [e3] at h1
  rw [h1, mul_comm]
  congr 1
  rw [Complex.ofReal_exp]
  congr 1
  push_cast
  ring_nf
  rw [Complex.I_sq]; ring

end IGBlueprint.Lib.N22_1Fin

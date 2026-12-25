import MoT.S03S2A

/-!
# 4.C3, part A: the law with a prescribed size (abstract)

`P₀` is a law on fields and `D > 0` a size with `D (h + b) = e^{λ b} D h`. If the maximum `m` has the density `κ e^{-κ m}` then the field `h + m` has the
size `l = e^{λ m} D h`; the change of variable from `m` to `l` gives `disint`: the density of the size is `a E D^a l^{-a-1}`, `a = κ/λ`, and given the size
`l` the law is `withSize P₀ D a λ l`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S04C3

variable {U : Window}

theorem shift_shift (h : Fld U) (a b : ℝ) : shift (shift h a) b = shift h (a + b) := by
  refine S03S2.fext fun φ => ?_
  simp only [S03F1.shift_eval]; ring

theorem meas_shift {S : Type} [MeasurableSpace S] {f : S → Fld U} {t : S → ℝ} (hf : Measurable f) (ht : Measurable t) :
    Measurable fun s => shift (f s) (t s) :=
  S03S2.meas_add hf (S03S2.meas_reg (u := fun s _ => t s) (ht.comp measurable_fst) fun _ => (continuous_const.locallyIntegrable).locallyIntegrableOn _)

variable {P₀ : Measure (Fld U)} {D : Fld U → ℝ} {a lam : ℝ}

/-- The map which gives the field the size `l`. -/
def give (D : Fld U → ℝ) (lam : ℝ) (p : ℝ × Fld U) : Fld U := shift p.2 (lam⁻¹ * Real.log (p.1 / D p.2))

theorem meas_give (hD : Measurable D) (lam : ℝ) : Measurable (give D lam) :=
  meas_shift measurable_snd (((measurable_fst.div (hD.comp measurable_snd)).log).const_mul _)

theorem withSize_eq (l : ℝ) : withSize P₀ D a lam l = (IGBlueprint.normalize (weight P₀ fun h => D h ^ a)).map fun h => give D lam (l, h) := rfl

theorem mass_weight (h1 : ∀ᵐ h ∂P₀, 0 < D h) (a : ℝ) :
    weight P₀ (fun h => D h ^ a) = P₀.withDensity fun h => ENNReal.ofReal (D h) ^ a := by
  unfold weight
  refine withDensity_congr_ae ?_
  filter_upwards [h1] with h hh
  exact (ENNReal.ofReal_rpow_of_pos hh).symm

theorem mass_univ (h1 : ∀ᵐ h ∂P₀, 0 < D h) (a : ℝ) :
    weight P₀ (fun h => D h ^ a) univ = ∫⁻ h, ENNReal.ofReal (D h) ^ a ∂P₀ := by
  rw [mass_weight h1, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]

theorem mass_pos [NeZero P₀] (hD : Measurable D) (h1 : ∀ᵐ h ∂P₀, 0 < D h) (a : ℝ) : 0 < ∫⁻ h, ENNReal.ofReal (D h) ^ a ∂P₀ := by
  rw [pos_iff_ne_zero]
  intro h0
  rw [lintegral_eq_zero_iff (hD.ennreal_ofReal.pow_const a)] at h0
  have : ∀ᵐ _ ∂P₀, False := by
    filter_upwards [h0, h1] with h e hh
    have h3 : 0 < ENNReal.ofReal (D h) ^ a := ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hh) ENNReal.ofReal_ne_top
    exact h3.ne' e
  exact NeZero.ne P₀ (by simpa [ae_iff] using this)

theorem prob_norm [NeZero P₀] (hD : Measurable D) (h1 : ∀ᵐ h ∂P₀, 0 < D h) (hE : ∫⁻ h, ENNReal.ofReal (D h) ^ a ∂P₀ < ⊤) :
    IsProbabilityMeasure (IGBlueprint.normalize (weight P₀ fun h => D h ^ a)) := by
  constructor
  unfold IGBlueprint.normalize
  rw [Measure.smul_apply, smul_eq_mul, mass_univ h1]
  exact ENNReal.inv_mul_cancel (mass_pos hD h1 a).ne' hE.ne

theorem norm_ac : IGBlueprint.normalize (weight P₀ fun h => D h ^ a) ≪ P₀ :=
  Measure.smul_absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _)

/-- **The law with size `l`** is a probability measure and has size `l`. -/
theorem size_spec [NeZero P₀] (hD : Measurable D) (hl : 0 < lam) (h1 : ∀ᵐ h ∂P₀, 0 < D h) (h2 : ∀ᵐ h ∂P₀, ∀ b, D (shift h b) = Real.exp (lam * b) * D h)
    (hE : ∫⁻ h, ENNReal.ofReal (D h) ^ a ∂P₀ < ⊤) {l : ℝ} (hl0 : 0 < l) :
    IsProbabilityMeasure (withSize P₀ D a lam l) ∧ ∀ᵐ h ∂withSize P₀ D a lam l, D h = l := by
  have hp := prob_norm (a := a) hD h1 hE
  have hm : Measurable fun h => give D lam (l, h) := (meas_give hD lam).comp measurable_prodMk_left
  rw [withSize_eq]
  refine ⟨(Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 hp, ?_⟩
  rw [ae_map_iff hm.aemeasurable (measurableSet_eq_fun hD measurable_const)]
  refine norm_ac.ae_le ?_
  filter_upwards [h1, h2] with h p1 p2
  show D (shift h _) = l
  rw [p2, ← mul_assoc, mul_inv_cancel₀ hl.ne', one_mul, Real.exp_log (div_pos hl0 p1), div_mul_cancel₀ _ p1.ne']

/-- The law is a measurable function of the size. -/
theorem size_meas [NeZero P₀] (hD : Measurable D) (h1 : ∀ᵐ h ∂P₀, 0 < D h) (hE : ∫⁻ h, ENNReal.ofReal (D h) ^ a ∂P₀ < ⊤) :
    Measurable (withSize P₀ D a lam) := by
  have hp := prob_norm (a := a) hD h1 hE
  have hm := meas_give hD lam
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  have e : (fun l => withSize P₀ D a lam l s) = fun l => IGBlueprint.normalize (weight P₀ fun h => D h ^ a) (Prod.mk l ⁻¹' (give D lam ⁻¹' s)) := by
    funext l
    have hgl : Measurable fun h => give D lam (l, h) := hm.comp measurable_prodMk_left
    rw [withSize_eq, Measure.map_apply hgl hs]
    rfl
  rw [e]
  exact measurable_measure_prodMk_left (hm hs)

/-- **Scaling**, without a condition on the moment. -/
theorem size_scale (hD : Measurable D) (h1 : ∀ᵐ h ∂P₀, 0 < D h) {l : ℝ} (hl0 : 0 < l) :
    withSize P₀ D a lam l = (withSize P₀ D a lam 1).map fun h => shift h (lam⁻¹ * Real.log l) := by
  have hm : Measurable fun h => give D lam (1, h) := (meas_give hD lam).comp measurable_prodMk_left
  have hs : Measurable fun h : Fld U => shift h (lam⁻¹ * Real.log l) := meas_shift measurable_id measurable_const
  rw [withSize_eq, withSize_eq, Measure.map_map hs hm]
  refine Measure.map_congr (norm_ac.ae_le ?_)
  filter_upwards [h1] with h p1
  show shift h _ = shift (shift h _) _
  rw [shift_shift, ← mul_add, ← Real.log_mul (div_pos one_pos p1).ne' hl0.ne']
  congr 3; ring

/-- The change of variable `l = d e^{λ m}`. -/
theorem change {d : ℝ} (hd : 0 < d) (hl : 0 < lam) (F : ℝ → ℝ≥0∞) :
    ∫⁻ l in Ioi (0 : ℝ), F l = ∫⁻ m, ENNReal.ofReal (d * (lam * Real.exp (lam * m))) * F (d * Real.exp (lam * m)) := by
  have hi : Function.Injective fun m : ℝ => d * Real.exp (lam * m) := fun x y h => by
    have := Real.exp_injective (mul_left_cancel₀ hd.ne' h)
    exact mul_left_cancel₀ hl.ne' this
  have hr : (fun m : ℝ => d * Real.exp (lam * m)) '' univ = Ioi 0 := by
    ext l
    refine ⟨?_, fun h => ⟨lam⁻¹ * Real.log (l / d), trivial, ?_⟩⟩
    · rintro ⟨m, -, rfl⟩; exact mul_pos hd (Real.exp_pos _)
    · have h : 0 < l := h
      show d * Real.exp (lam * (lam⁻¹ * Real.log (l / d))) = l
      rw [← mul_assoc, mul_inv_cancel₀ hl.ne', one_mul, Real.exp_log (div_pos h hd), mul_div_cancel₀ _ hd.ne']
  have hd' : ∀ m ∈ (univ : Set ℝ), HasDerivWithinAt (fun m : ℝ => d * Real.exp (lam * m)) (d * (lam * Real.exp (lam * m))) univ m := fun m _ => by
    have h : HasDerivAt (fun m : ℝ => d * Real.exp (lam * m)) (d * (Real.exp (lam * m) * (lam * 1))) m :=
      (((hasDerivAt_id m).const_mul lam).exp).const_mul d
    rw [mul_one, mul_comm (Real.exp _)] at h
    exact h.hasDerivWithinAt
  rw [← hr, lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ hd' hi.injOn, Measure.restrict_univ]
  refine lintegral_congr fun m => ?_
  rw [abs_of_pos (by positivity)]

/-- **The disintegration by the size.** -/
theorem disint [IsProbabilityMeasure P₀] (hD : Measurable D) (hl : 0 < lam) (ha : 0 < a) (h1 : ∀ᵐ h ∂P₀, 0 < D h)
    (hE : ∫⁻ h, ENNReal.ofReal (D h) ^ a ∂P₀ < ⊤) {v c : ℝ} (hac : 2 * c / v = lam * a) :
    (P₀.prod (maxInt v c)).map (fun p => shift p.1 p.2) = ((volume.restrict (Ioi 0)).withDensity fun l =>
      (∫⁻ h, ENNReal.ofReal (D h) ^ a ∂P₀) * ENNReal.ofReal (a * l ^ (-a - 1))).bind (withSize P₀ D a lam) := by
  have hms : Measurable fun p : Fld U × ℝ => shift p.1 p.2 := meas_shift measurable_fst measurable_snd
  have hg := meas_give hD lam
  have hw : Measurable (withSize P₀ D a lam) := size_meas hD h1 hE
  have h0 := (mass_pos hD h1 a).ne'
  have hda : Measurable fun h => ENNReal.ofReal (D h) ^ a := hD.ennreal_ofReal.pow_const a
  have mdl : Measurable fun l : ℝ => ENNReal.ofReal (a * l ^ (-a - 1)) := ((measurable_id.pow_const _).const_mul a).ennreal_ofReal
  set E := ∫⁻ h, ENNReal.ofReal (D h) ^ a ∂P₀ with hEd
  refine Measure.ext fun s hs => ?_
  have hi : Measurable (s.indicator (1 : Fld U → ℝ≥0∞)) := measurable_one.indicator hs
  -- the right side
  have R : ((volume.restrict (Ioi 0)).withDensity fun l => E * ENNReal.ofReal (a * l ^ (-a - 1))).bind (withSize P₀ D a lam) s =
      ∫⁻ h, (∫⁻ l in Ioi (0 : ℝ), ENNReal.ofReal (a * l ^ (-a - 1)) * (ENNReal.ofReal (D h) ^ a * s.indicator 1 (give D lam (l, h)))) ∂P₀ := by
    have mw : Measurable fun l => withSize P₀ D a lam l s := (Measure.measurable_coe hs).comp hw
    rw [Measure.bind_apply hs hw.aemeasurable, lintegral_withDensity_eq_lintegral_mul _ (mdl.const_mul E) mw]
    have e : ∀ l, E * withSize P₀ D a lam l s = ∫⁻ h, ENNReal.ofReal (D h) ^ a * s.indicator 1 (give D lam (l, h)) ∂P₀ := fun l => by
      have hgl : Measurable fun h => give D lam (l, h) := hg.comp measurable_prodMk_left
      have mg : Measurable fun h => s.indicator (1 : Fld U → ℝ≥0∞) (give D lam (l, h)) := hi.comp hgl
      rw [withSize_eq, ← lintegral_indicator_one hs, lintegral_map hi hgl]
      unfold IGBlueprint.normalize
      rw [lintegral_smul_measure, mass_univ h1, smul_eq_mul, ← mul_assoc, ENNReal.mul_inv_cancel h0 hE.ne, one_mul, mass_weight h1,
        lintegral_withDensity_eq_lintegral_mul _ hda mg]
      rfl
    have m2 : Measurable fun p : ℝ × Fld U => ENNReal.ofReal (D p.2) ^ a * s.indicator (1 : Fld U → ℝ≥0∞) (give D lam p) :=
      (hda.comp measurable_snd).mul (hi.comp hg)
    calc _ = ∫⁻ l in Ioi (0 : ℝ), (∫⁻ h, ENNReal.ofReal (a * l ^ (-a - 1)) * (ENNReal.ofReal (D h) ^ a * s.indicator 1 (give D lam (l, h))) ∂P₀) := by
          refine lintegral_congr fun l => ?_
          have m3 : Measurable fun h => ENNReal.ofReal (D h) ^ a * s.indicator (1 : Fld U → ℝ≥0∞) (give D lam (l, h)) :=
            m2.comp measurable_prodMk_left
          rw [lintegral_const_mul _ m3, ← e l, Pi.mul_apply]
          ring
      _ = _ := lintegral_lintegral_swap ((mdl.comp measurable_fst).mul m2).aemeasurable
  have mi : Measurable fun p : Fld U × ℝ => s.indicator (1 : Fld U → ℝ≥0∞) (shift p.1 p.2) := hi.comp hms
  rw [R, ← lintegral_indicator_one hs, lintegral_map hi hms, lintegral_prod _ mi.aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [h1] with h hh
  rw [change hh hl]
  unfold maxInt
  have hk : Measurable fun m : ℝ => ENNReal.ofReal (2 * c / v * Real.exp (-(2 * c / v) * m)) :=
    (((measurable_id.const_mul _).exp).const_mul _).ennreal_ofReal
  have mm : Measurable fun m : ℝ => s.indicator (1 : Fld U → ℝ≥0∞) (shift h m) := mi.comp measurable_prodMk_left
  rw [lintegral_withDensity_eq_lintegral_mul _ hk mm]
  refine lintegral_congr fun m => ?_
  have e1 : give D lam (D h * Real.exp (lam * m), h) = shift h m := by
    unfold give
    simp only
    rw [mul_div_cancel_left₀ _ hh.ne', Real.log_exp, ← mul_assoc, inv_mul_cancel₀ hl.ne', one_mul]
  have e2 : 2 * c / v * Real.exp (-(2 * c / v) * m) =
      D h * (lam * Real.exp (lam * m)) * (a * (D h * Real.exp (lam * m)) ^ (-a - 1) * D h ^ a) := by
    rw [hac, Real.mul_rpow hh.le (Real.exp_pos _).le, ← Real.exp_mul]
    have e3 : D h * (D h ^ (-a - 1) * D h ^ a) = 1 := by
      rw [← Real.rpow_add hh, show -a - 1 + a = -1 by ring, Real.rpow_neg_one, mul_inv_cancel₀ hh.ne']
    have e4 : Real.exp (lam * m) * Real.exp (lam * m * (-a - 1)) = Real.exp (-(lam * a) * m) := by
      rw [← Real.exp_add]; congr 1; ring
    calc lam * a * Real.exp (-(lam * a) * m) = lam * a * (Real.exp (lam * m) * Real.exp (lam * m * (-a - 1))) * (D h * (D h ^ (-a - 1) * D h ^ a)) := by
          rw [e3, e4, mul_one]
      _ = _ := by ring
  rw [Pi.mul_apply]
  show _ * s.indicator 1 (shift h m) = _
  rw [e1, e2, ENNReal.ofReal_rpow_of_pos hh, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (p := a * _) (by positivity)]
  ring

end MoT.S04C3

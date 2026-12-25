import MoT.S03F3I
import MoT.S03F3G

/-!
# F3, part J: the laws

`Sys.modes`: the lateral field and its modes. `Sys.pinned`: lateral field plus radial field is the pinned
field. `char_shift`: the characters of `∫ X(log |z|) f - X(x)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical ContDiff

namespace MoT.S03F3
open S03F1

theorem charGaussian_mul (a b : ℝ) : charGaussian 0 a * charGaussian 0 b = charGaussian 0 (a + b) := by
  rw [charGaussian_zero, charGaussian_zero, charGaussian_zero, ← Complex.exp_add]
  congr 1; push_cast; ring

theorem cis_add (a b : ℝ) : cis (a + b) = cis a * cis b := by
  rw [cis_eq, cis_eq, cis_eq, ← Complex.exp_add]; congr 1; push_cast; ring

theorem radLaw_dirac : ∀ᵐ X ∂radLaw 0, X = 0 := by
  refine (ae_map_iff (measurable_radPath 0).aemeasurable (measurableSet_singleton _)).2
    (Eventually.of_forall fun b => ?_)
  refine ContinuousMap.ext fun x => ?_
  show √0 * _ = (0 : ℝ)
  rw [Real.sqrt_zero, zero_mul]

theorem logmax {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : Real.log (max a b) = max (Real.log a) (Real.log b) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (Real.log_le_log ha h)]
  · rw [max_eq_left h, max_eq_left (Real.log_le_log hb h)]

theorem covB_max (v s t : ℝ) : covB v s t = v * (max 0 s + max 0 t - max s t) := by
  unfold covB
  rcases le_total 0 s with hs | hs <;> rcases le_total 0 t with ht | ht <;> rcases le_total s t with h | h <;>
    simp only [abs_of_nonneg, abs_of_nonpos, hs, ht, max_eq_left, max_eq_right, h, sub_nonneg, sub_nonpos] <;> ring

theorem covB_log (v : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    covB v (Real.log a) (Real.log b) = v * (Real.posLog a + Real.posLog b - Real.log (max a b)) := by
  rw [covB_max, logmax ha hb]; rfl

theorem ae_nz : ∀ᵐ z : ℂ, z ≠ 0 := Measure.ae_ne volume (0 : ℂ)

/-! ## Characters of increments -/

/-- `q = f` off `p`, `q p = -1`: integration against `f - δ_p`. -/
theorem dirac_int {f g : ℂ → ℝ} (p : ℂ) (h : Integrable fun z => g z * f z) :
    Integrable (fun z => g z * if z = p then -1 else f z) (volume + Measure.dirac p) ∧
    ∫ z, g z * (if z = p then -1 else f z) ∂(volume + Measure.dirac p) = (∫ z, g z * f z) - g p := by
  have e : (fun z => g z * f z) =ᵐ[volume] fun z => g z * if z = p then -1 else f z := by
    filter_upwards [Measure.ae_ne volume p] with z hz
    rw [ite_eq_right hz]
  have h1 := h.congr e
  have h2 : Integrable (fun z => g z * if z = p then -1 else f z) (Measure.dirac p) :=
    integrable_dirac (by finiteness)
  refine ⟨h1.add_measure h2, ?_⟩
  rw [integral_add_measure h1 h2, integral_dirac, ← integral_congr_ae e]
  simp; ring

theorem char_shift {μ : Measure C(ℝ, ℝ)} {c : ℝ → ℝ → ℝ} (H : GPath μ c) {U : Window} {M R : ℝ} {f : ℂ → ℝ}
    (hf : Bdf U M R f) (x t : ℝ)
    (hint : ∀ᵐ X ∂μ, Integrable fun z : ℂ => X (Real.log ‖z‖) * f z) :
    ∫ X, cis (t * ((∫ z, X (Real.log ‖z‖) * f z) - X x)) ∂μ = charGaussian 0 (t ^ 2 *
      ((∫ z, ∫ w, c (Real.log ‖z‖) (Real.log ‖w‖) * f z * f w) -
        2 * (∫ z, c (Real.log ‖z‖) x * f z) + c x x)) := by
  set p : ℂ := ((Real.exp x : ℝ) : ℂ) with hp
  have hpx : Real.log ‖p‖ = x := by
    rw [hp, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos x), Real.log_exp]
  set q : ℂ → ℝ := fun z => if z = p then -1 else f z with hq
  have mq : Measurable q := Measurable.ite (measurableSet_singleton p) measurable_const hf.meas
  set ν : Measure ℂ := volume + Measure.dirac p with hν
  obtain ⟨C, hC0, hC⟩ := H.grow
  have mc : Measurable fun s : ℝ × ℝ => c s.1 s.2 := H.cont.measurable
  have ic : ∀ s, Integrable fun w : ℂ => c s (Real.log ‖w‖) * f w := fun s => by
    refine (hf.log_int.const_mul (C ^ 2 * (1 + |s|))).mono'
      ((mc.comp (measurable_const.prodMk measurable_logn)).mul hf.meas).aestronglyMeasurable
      (Eventually.of_forall fun w => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    calc _ ≤ C ^ 2 * ((1 + |s|) * (1 + |Real.log ‖w‖|)) * |f w| :=
          mul_le_mul_of_nonneg_right (H.cov_le hC s _) (abs_nonneg _)
      _ = _ := by ring
  have hqi : Integrable (fun z => (1 + |Real.log ‖z‖|) * |t * q z|) ν := by
    have h1 := (dirac_int (g := fun z => (1 + |Real.log ‖z‖|) * |t|) (f := fun z => |f z|) p
      ((hf.log_int.const_mul |t|).congr (Eventually.of_forall fun z => by ring))).1.abs
    refine h1.congr (Eventually.of_forall fun z => ?_)
    simp only [hq]
    have h0 : 0 ≤ 1 + |Real.log ‖z‖| := by positivity
    split_ifs
    · rw [abs_mul, abs_mul, abs_mul, abs_abs, abs_of_nonneg h0, mul_assoc]
    · rw [abs_mul, abs_mul, abs_mul, abs_abs, abs_abs, abs_of_nonneg h0, mul_assoc]
  have h := H.char_int (ν := ν) measurable_logn (mq.const_mul t) hqi
  have e1 : ∀ᵐ X ∂μ, ∫ z, X (Real.log ‖z‖) * (t * q z) ∂ν = t * ((∫ z, X (Real.log ‖z‖) * f z) - X x) := by
    filter_upwards [hint] with X hX
    have h1 := (dirac_int (g := fun z => X (Real.log ‖z‖)) p hX).2
    rw [hpx] at h1
    rw [← h1, ← integral_const_mul]
    congr 1; funext z; ring
  have e1' : ∫ X, cis (t * ((∫ z, X (Real.log ‖z‖) * f z) - X x)) ∂μ =
      ∫ X : C(ℝ, ℝ), cis (∫ z, X (Real.log ‖z‖) * (t * q z) ∂ν) ∂μ :=
    integral_congr_ae (e1.mono fun X hX => by dsimp only; rw [hX])
  rw [e1', h]
  congr 1
  set I : ℝ → ℝ := fun s => (∫ w, c s (Real.log ‖w‖) * f w) - c s x with hI
  have e2 : ∀ z, ∫ w, c (Real.log ‖z‖) (Real.log ‖w‖) * (t * q z) * (t * q w) ∂ν =
      t ^ 2 * (I (Real.log ‖z‖) * q z) := fun z => by
    have h1 := (dirac_int (g := fun w => c (Real.log ‖z‖) (Real.log ‖w‖)) p (ic (Real.log ‖z‖))).2
    rw [hpx] at h1
    rw [hI]; dsimp only
    rw [← h1, ← integral_mul_const, ← integral_const_mul]
    congr 1; funext w; ring
  simp only [e2]
  rw [integral_const_mul]
  congr 1
  have i1 : Integrable fun z : ℂ => ∫ w, c (Real.log ‖z‖) (Real.log ‖w‖) * f z * f w :=
    (H.int_cov (ν := (volume : Measure ℂ)) measurable_logn hf.meas hf.log_int).integral_prod_left
  have i2 : Integrable fun z : ℂ => c (Real.log ‖z‖) x * f z :=
    (ic x).congr (Eventually.of_forall fun z => by dsimp only; rw [H.symm])
  have e3 : (fun z => I (Real.log ‖z‖) * f z) = fun z =>
      (∫ w, c (Real.log ‖z‖) (Real.log ‖w‖) * f z * f w) - c (Real.log ‖z‖) x * f z := by
    funext z
    rw [hI]; dsimp only
    rw [sub_mul, ← integral_mul_const]
    congr 2; funext w; ring
  have h3 := (dirac_int (g := fun z => I (Real.log ‖z‖)) (f := f) p (by rw [e3]; exact i1.sub i2)).2
  rw [h3, hpx, e3, integral_sub i1 i2, hI]
  dsimp only
  have e4 : ∫ w : ℂ, c x (Real.log ‖w‖) * f w = ∫ z : ℂ, c (Real.log ‖z‖) x * f z := by
    congr 1; funext w; rw [H.symm]
  rw [e4]; ring

section Series
variable {ι : Type} [Countable ι] {e : ι → ℕ × Bool} {v : ℝ} {U : Window} {K : ℂ → ℂ → ℝ}

/-- What is known of the map which builds the lateral field. -/
def IsSyn (e : ι → ℕ × Bool) (v : ℝ) (T : (ι → C(ℝ, ℝ)) → Fld U) : Prop := Measurable T ∧
  ∀ᵐ a ∂mlaw e v, Fine (fun i => (e i).1) a ∧ Tame (fun i => (e i).1) a ∧
    ∀ φ : Test U, HasSum (fun i => cf e φ i (a i)) (T a φ)

/-- What is known of the map which builds the radial field. -/
def IsRad (v : ℝ) (r : C(ℝ, ℝ) → Fld U) : Prop := Measurable r ∧
  ∀ᵐ X ∂radLaw v, (∀ R : ℕ, IntegrableOn (fun z : ℂ => X (Real.log ‖z‖)) (Metric.ball 0 R)) ∧
    r X = radFld U X ∧ ∀ φ : Test U, r X φ = ∫ z, X (Real.log ‖z‖) * φ z

theorem Sys.modes (S : Sys e v U K) : ∃ Ψ : Fld U → ι → C(ℝ, ℝ), Measurable Ψ ∧
    (gaussField U K).map Ψ = mlaw e v ∧ ∀ᵐ Y ∂gaussField U K,
      (∀ φ : Test U, HasSum (fun i => cf e φ i (Ψ Y i)) (Y φ)) ∧ Tame (fun i => (e i).1) (Ψ Y) := by
  obtain ⟨T, mT, hT⟩ := S.exists_syn
  obtain ⟨r, mr, hr⟩ := exists_rad le_rfl U
  have hP : IsProbabilityMeasure (radLaw 0) := (gpath_rad le_rfl).prob
  obtain ⟨Z, mZ, hZ⟩ := S.recover mT hT mr hr
  obtain ⟨X, hX1, hX2, hX3⟩ := ((Measure.ae_ae_of_ae_prod hZ).and (radLaw_dirac.and hr)).exists
  have hr0 : r X = 0 := ContinuousLinearMap.ext fun φ => by
    refine (hX3.2.2 φ).trans ?_
    rw [hX2]; simp; rfl
  have hZ' : ∀ᵐ a ∂mlaw e v, (Z (T a)).2 = a := hX1.mono fun a ha => by
    have ha' : Z (T a + r X) = (X, a) := ha
    rw [hr0, add_zero] at ha'; rw [ha']
  have hlaw := (S.gauss_syn mT (hT.mono fun a h => h.2.2)).map_eq
  refine ⟨fun Y => (Z Y).2, measurable_snd.comp mZ, ?_, ?_⟩
  · rw [← hlaw]
    refine (Measure.map_map (measurable_snd.comp mZ) mT).trans ?_
    refine (Measure.map_congr (hZ'.mono fun a ha => ?_)).trans Measure.map_id
    exact ha
  · obtain ⟨B, hB, mB, hBF⟩ := (hT.and hZ').exists_measurable_mem
    have mI : MeasurableSet (T '' B) := by
      refine mB.image_of_measurable_injOn mT fun a ha a' ha' h => ?_
      rw [← (hBF a ha).2, ← (hBF a' ha').2, h]
    have h1 : ∀ᵐ Y ∂gaussField U K, Y ∈ T '' B := by
      rw [← hlaw]
      refine (ae_map_iff mT.aemeasurable mI).2 ?_
      filter_upwards [hB] with a ha
      exact ⟨a, ha, rfl⟩
    filter_upwards [h1] with Y hY
    obtain ⟨a, ha, rfl⟩ := hY
    have h2 := hBF a ha
    simp only [h2.2]
    exact ⟨h2.1.2.2, h2.1.2.1⟩

theorem Sys.pinned (S : Sys e v U K) {v' : ℝ} (hv' : 0 ≤ v') {K' : ℂ → ℂ → ℝ}
    (hK : ∀ z w, z ≠ 0 → w ≠ 0 → K' z w = K z w + covB v' (Real.log ‖z‖) (Real.log ‖w‖))
    {T : (ι → C(ℝ, ℝ)) → Fld U} (hT : IsSyn e v T) {r : C(ℝ, ℝ) → Fld U} (hr : IsRad v' r) :
    IsGauss U K' ((radLaw v').prod (mlaw e v)) (fun p => T p.2 + r p.1) := by
  have H := gpath_rad hv'
  have := H.prob
  have mF : Measurable fun p : C(ℝ, ℝ) × (ι → C(ℝ, ℝ)) => T p.2 + r p.1 :=
    Lib.N2_3R.measurable_fld_iff.2 fun ψ =>
      (((measurable_eval ψ).comp hT.1).comp measurable_snd).add (((measurable_eval ψ).comp hr.1).comp measurable_fst)
  refine ⟨inferInstance, mF.aemeasurable, fun φ => ?_⟩
  obtain ⟨M, R, hR⟩ := test_bdf φ
  have e1 : ∀ p : C(ℝ, ℝ) × (ι → C(ℝ, ℝ)), cis ((T p.2 + r p.1) φ) = cis (r p.1 φ) * cis (T p.2 φ) := fun p => by
    rw [← cis_add, add_comm]; rfl
  have e3 : ∫ X, cis (r X φ) ∂radLaw v' = ∫ X : C(ℝ, ℝ), cis (∫ z, X (Real.log ‖z‖) * φ z) ∂radLaw v' :=
    integral_congr_ae (hr.2.mono fun X hX => by dsimp only; rw [hX.2.2 φ])
  simp only [e1]
  rw [integral_prod_mul (fun X => cis (r X φ)) (fun a => cis (T a φ)),
    (S.gauss_syn hT.1 (hT.2.mono fun a h => h.2.2)).char φ,
    e3, H.char_int measurable_logn hR.meas hR.log_int, charGaussian_mul]
  congr 1
  have i1 := H.int_cov (ν := (volume : Measure ℂ)) measurable_logn hR.meas hR.log_int
  have i2 := (S.ser_int hR).2.2
  have e2 : (fun p : ℂ × ℂ => covB v' (Real.log ‖p.1‖) (Real.log ‖p.2‖) * φ p.1 * φ p.2 + K p.1 p.2 * φ p.1 * φ p.2)
      =ᵐ[volume.prod volume] fun p => K' p.1 p.2 * φ p.1 * φ p.2 := by
    filter_upwards [ae_off] with p hp
    rw [hK _ _ hp.1 hp.2.1]; ring
  have i3 := (i1.add i2).congr e2
  unfold pair
  rw [← integral_prod _ i1, ← integral_prod _ i2, ← integral_prod _ i3, ← integral_add i1 i2]
  exact integral_congr_ae e2

end Series

end MoT.S03F3

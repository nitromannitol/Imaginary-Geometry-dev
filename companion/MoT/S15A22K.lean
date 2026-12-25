import MoT.S15A22J

/-!
# 15.A22, part K: the bound from above and the totals

`rev_fatou`: the reverse lemma of Fatou, without measurability of the sequence. `upper`: the limit of the bounds of part I is at most the integral over
`x ∈ A` of `C x^{-p}` times the mean of `g` under the law of the path to `x`. `total`: for `g = 1` there is equality, from 15.A1 at the label `0`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S15A22

open InteractingSLE InteractingSLE.MartChar InteractingSLE.MartChar.RealFlow
open MoT.Anc MoT.Anc8 MoT.S08A MoT.Sk15

attribute [-instance] IGBlueprint.curveTopology

variable {a b : Stage} {t : ℝ≥0} {q x β k r C γ w R : ℝ} {ℓ : Stage → ℝ≥0 → ℝ≥0} {v s : ℝ≥0} {n M j : ℕ} {g : Curve → ℝ≥0∞} {A : Set ℝ}

/-- The reverse lemma of Fatou, without measurability of the sequence. -/
theorem rev_fatou {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : ℕ → α → ℝ≥0∞} (h : α → ℝ≥0∞) (hle : ∀ n, f n ≤ᵐ[μ] h) (hfin : ∫⁻ x, h x ∂μ ≠ ⊤) :
    limsup (fun n => ∫⁻ x, f n x ∂μ) atTop ≤ ∫⁻ x, limsup (fun n => f n x) atTop ∂μ := by
  choose G hG hGf hGe using fun n => exists_measurable_le_lintegral_eq (μ := μ) (f n)
  simp only [hGe]
  refine (limsup_lintegral_le h hG (fun n => (hle n).mono fun x hx => (hGf n x).trans hx) hfin).trans (lintegral_mono fun x => ?_)
  exact limsup_le_limsup (Eventually.of_forall fun n => hGf n x) (by isBoundedDefault) (by isBoundedDefault)

/-- The density of `x_s`. -/
def wt (k r C x : ℝ) : ℝ≥0∞ := ENNReal.ofReal C * ENNReal.ofReal (x ^ (-(4 / k) - 2 * r / k))

theorem measurable_wt (k r C : ℝ) : Measurable (wt k r C) := (measurable_id.pow_const _).ennreal_ofReal.const_mul _

theorem wt_eq (hk : 0 < k) (hC : 0 ≤ C) (w x : ℝ) : wt k (w - 2) C x = ENNReal.ofReal (C * x ^ (-(2 * w / k))) := by
  unfold wt
  rw [← ENNReal.ofReal_mul hC, show -(4 / k) - 2 * (w - 2) / k = -(2 * w / k) by field_simp; ring]

theorem wt_ne_top : wt k r C x ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

theorem wt_fin (hp : -1 < -(4 / k) - 2 * r / k) (hR : 0 < R) : ∫⁻ x in Ioo 0 R, wt k r C x ≠ ⊤ := by
  have h1 : IntegrableOn (fun x : ℝ => x ^ (-(4 / k) - 2 * r / k)) (Ioo 0 R) := (intervalIntegral.integrableOn_Ioo_rpow_iff hR).2 hp
  unfold wt
  have hm : Measurable fun x : ℝ => ENNReal.ofReal (x ^ (-(4 / k) - 2 * r / k)) := (measurable_id.pow_const _).ennreal_ofReal
  rw [lintegral_const_mul _ hm]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Integrable.lintegral_lt_top h1).ne

/-- The mean of `g` under the law of the path to `x`. -/
def Qx (γ w : ℝ) (g : Curve → ℝ≥0∞) (x : ℝ) : ℝ≥0∞ := ∫⁻ c, g c ∂chordal (γ ^ 2) (pointWord w x)

theorem Qx_eq (hγ : γ ∈ Ioo 0 2) (hgm : Measurable g) (hx : 0 < x) : Qx γ w g x = ∫⁻ b, g b.path ∂stageLaw (γ ^ 2) (pw (w - 2) x) := by
  have hk : 0 < γ ^ 2 := by have := hγ.1; positivity
  exact lintegral_map' hgm.aemeasurable (Lib.PathMeasurable.aemeasurable_path hk (pw_ordered (w - 2) hx))

theorem Fq_le {c : ℝ≥0∞} (hc : ∀ y, g y ≤ c) (q : ℝ) (b : Stage) : Fq g q b ≤ c := by
  unfold Fq; split_ifs
  · exact hc _
  · exact zero_le

theorem Kx_le (hk : 0 < k) (hx : 0 < x) {c : ℝ≥0∞} (hc : ∀ y, g y ≤ c) (n : ℕ) : Kx g k r C n x ≤ wt k r C x * c := by
  have := Lib.StageLaw.isProbabilityMeasure_stageLaw hk (pw_ordered r hx)
  unfold Kx wt
  rw [← mul_assoc]
  refine mul_le_mul_right ((lintegral_mono fun b => Fq_le hc _ b).trans ?_) _
  rw [lintegral_const, measure_univ, mul_one]

theorem Kx_limsup (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) (hx : 0 < x) (hg : Continuous g) (hgm : Measurable g) {c : ℝ≥0∞}
    (hc : ∀ y, g y ≤ c) (hct : c ≠ ⊤) : limsup (fun n => Kx g (γ ^ 2) (w - 2) C n x) atTop ≤ wt (γ ^ 2) (w - 2) C x * Qx γ w g x := by
  have hk : 0 < γ ^ 2 := by have := hγ.1; positivity
  have := Lib.StageLaw.isProbabilityMeasure_stageLaw hk (pw_ordered (w - 2) hx)
  have e : (fun n => Kx g (γ ^ 2) (w - 2) C n x) = fun n => wt (γ ^ 2) (w - 2) C x * ∫⁻ b, Fq g (pl n x) b ∂stageLaw (γ ^ 2) (pw (w - 2) x) := by
    funext n; unfold Kx wt; rw [← mul_assoc]
  rw [e, ENNReal.limsup_const_mul_of_ne_top wt_ne_top, Qx_eq hγ hgm hx]
  refine mul_le_mul_right ((rev_fatou (fun _ => c) (fun n => Eventually.of_forall fun b => Fq_le hc _ b) ?_).trans (lintegral_mono_ae ?_)) _
  · rw [lintegral_const, measure_univ, mul_one]; exact hct
  · filter_upwards [ae_pd hγ hw hw' hx] with b hb using limsup_Fq hx hb hg (tendsto_pl hx)

theorem upper (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) (hR : 0 < R) (hA : MeasurableSet A) (hAR : A ⊆ Ioo 0 R) (hg : Continuous g)
    (hgm : Measurable g) {c : ℝ≥0∞} (hc : ∀ y, g y ≤ c) (hct : c ≠ ⊤) :
    limsup (fun n => ∫⁻ x in A, Kx g (γ ^ 2) (w - 2) C n x) atTop ≤ ∫⁻ x in A, wt (γ ^ 2) (w - 2) C x * Qx γ w g x := by
  have hk : 0 < γ ^ 2 := by have := hγ.1; positivity
  have hp : -1 < -(4 / γ ^ 2) - 2 * (w - 2) / γ ^ 2 := by
    rw [show -(4 / γ ^ 2) - 2 * (w - 2) / γ ^ 2 = -(2 * w / γ ^ 2) by field_simp; ring, neg_lt_neg_iff, div_lt_one hk]; linarith
  have h0 : ∀ᵐ x ∂volume.restrict A, 0 < x := (ae_restrict_mem hA).mono fun x hx => (hAR hx).1
  refine (rev_fatou (fun x => wt (γ ^ 2) (w - 2) C x * c) (fun n => h0.mono fun x hx => Kx_le hk hx hc n) ?_).trans
    (lintegral_mono_ae (h0.mono fun x hx => Kx_limsup hγ hw hw' hx hg hgm hc hct))
  rw [lintegral_mul_const _ (measurable_wt _ _ _)]
  exact ENNReal.mul_ne_top (ne_top_of_le_ne_top (wt_fin hp hR) (lintegral_mono_set hAR)) hct

/-! ## The totals -/

theorem cT_zero (h : Gd β ℓ a) (h0 : cX ℓ a 0 = 0) : cT ℓ a 0 = 0 := by
  refine h.chord.inj ?_
  rw [eta_cT h, h0, h.chord.start, Complex.ofReal_zero]

theorem martE_start (h : Gd β ℓ a) (hx : 0 < x) : martE k r x (drv a) 0 = ENNReal.ofReal (x ^ (-(4 / k) - 2 * r / k)) := by
  have hz : drv a 0 = 0 := by rw [drv_eq h.chord.shore.cont, h.chord.shore.zero]
  have hg : gp x (drv a) 0 ≠ 0 := by rw [gp_zero hz hx.le]; exact hx.ne'
  rw [martE_eq hx hg, mart, gp_zero hz hx.le, im_zero hz hx.le, hz, sub_zero, NNReal.coe_zero, Lib.N6_1.dflow_zero, one_mul, ← Real.rpow_add hx, sub_eq_add_neg]

/-- 15.A1 at the label `0`: the density of `x_s`. -/
theorem total (hk : 0 < k) (hC : 0 ≤ C) {μ : Measure Stage} [IsProbabilityMeasure μ] (hO : Occ k r C ℓ μ) (hae : ∀ᵐ a ∂μ, Gd β ℓ a)
    (h0 : ∀ᵐ a ∂μ, cX ℓ a 0 = 0) {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ a, ∫⁻ s, φ (xi β a s) ∂Lev.leb ∂μ = ∫⁻ x in Ioi (0 : ℝ), φ x * wt k r C x := by
  have h1 := hO 0 (fun _ => 1) φ measurable_const hφ
  simp only [one_mul] at h1
  have hL : Lev.leb.restrict (Ioi 0) = Lev.leb := Measure.restrict_eq_self_of_ae_mem
    ((leb_countable (countable_singleton 0)).mono fun s hs => pos_iff_ne_zero.2 hs)
  rw [hL] at h1
  have e1 : ∫⁻ a, ∫⁻ s, φ (xi β a s) ∂Lev.leb ∂μ = ∫⁻ a, ∫⁻ s, φ (cX ℓ a s) ∂Lev.leb ∂μ :=
    lintegral_congr_ae (hae.mono fun a h => lintegral_congr fun s => by rw [xi_eq h])
  rw [e1, h1]
  have e2 : ∀ᵐ a ∂μ, ∫⁻ x in Ioi (cX ℓ a 0), φ x * ENNReal.ofReal (C * deriv (contactChart ℓ a 0) x * contactChart ℓ a 0 x ^ (-(2 * (r + 2) / k))) =
      ∫⁻ x in Ioi (0 : ℝ), φ x * wt k r C x := by
    filter_upwards [hae, h0] with a h h0
    rw [h0]
    refine setLIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx' : cX ℓ a 0 < x := by rw [h0]; exact hx
    show φ x * _ = φ x * _
    rw [density_eq hk hC h hx', cT_zero h h0, martE_start h hx]; rfl
  rw [lintegral_congr_ae e2, lintegral_const, measure_univ, mul_one]

end MoT.S15A22

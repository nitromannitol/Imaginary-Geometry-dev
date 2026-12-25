import MoT.S04B2E
import MoT.S04B2G

/-!
# B2, part H: the excursion seen from its first hit of `r`: the law
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace MoT.S04B2

open S04L1 S04L2 QuantumZipper.Williams MoT.Anc

/-! ## The laws of the halves -/

theorem mp_cp (v d : ℝ) : MeasurePreserving (cp v d) (Measure.pi fun _ : Fin 3 => MoT.wiener) (Lev.condPosLaw v d) :=
  ⟨measurable_cp v d, map_condPos v d⟩

/-- The two halves. -/
def hv (v c : ℝ) (b : TwoSided) : HalfPath × HalfPath := (cp v c b.2.1, cp v c b.2.2)

theorem mp_hv (v c : ℝ) : MeasurePreserving (hv v c) twoSided ((Lev.condPosLaw v c).prod (Lev.condPosLaw v c)) :=
  ((mp_cp v c).prod (mp_cp v c)).comp measurePreserving_snd

theorem mp_neg : MeasurePreserving (fun w : HalfPath => -w) MoT.wiener Lev.wiener := by
  have hm : Measurable fun w : HalfPath => -w := ContinuousMap.measurable_iff_eval.2 fun t => (measurable_eval t).neg
  refine ⟨hm, ?_⟩
  rw [wiener_eq]
  refine ext_of_preBrownian ⟨fun I => ⟨(measurable_pi_iff.2 fun i => measurable_eval _).aemeasurable, ?_⟩⟩ isPreBrownianReal_wiener
  have hr : Measurable fun b : HalfPath => I.restrict fun t => b t := measurable_pi_iff.2 fun i => measurable_eval _
  rw [Measure.map_map hr hm]
  exact (isPreBrownianReal_wiener.neg.hasLaw I).map_eq

/-- The data of the chart at the first hit: the path after it (turned over) and the left half. -/
def fd (v c : ℝ) (b : TwoSided) : HalfPath × HalfPath := (lin v c 0 (-b.1), cp v c b.2.1)

theorem mp_fd (v c : ℝ) : MeasurePreserving (fd v c) twoSided ((Lev.driftLaw v c 0).prod (Lev.condPosLaw v c)) := by
  have h1 : MeasurePreserving (fun w : HalfPath => lin v c 0 (-w)) MoT.wiener (Lev.driftLaw v c 0) :=
    MeasurePreserving.comp ⟨measurable_lin_right v c 0, (S04L1.driftLaw_eq v c 0).symm⟩ mp_neg
  exact h1.prod ((mp_cp v c).comp measurePreserving_fst)

theorem ae_twoSided {v c : ℝ} (hv : 0 < v) (hc : 0 < c) : ∀ᵐ b ∂twoSided,
    b.1 0 = 0 ∧ (∀ a : ℝ, 0 < a → GoodHalf a (cp v c b.2.1)) ∧ cp v c b.2.1 0 = 0 ∧ cp v c b.2.2 0 = 0 := by
  have hw : ∀ᵐ w ∂MoT.wiener, (w : HalfPath) 0 = 0 := by rw [wiener_eq]; exact ae_wiener_zero
  have h0 : ∀ᵐ b ∂twoSided, b.1 0 = 0 := (measurePreserving_fst (μ := MoT.wiener)).quasiMeasurePreserving.ae hw
  have h1 := (measurePreserving_fst.comp (mp_hv v c)).quasiMeasurePreserving.ae (ae_goodHalf hv hc)
  have h2 := (measurePreserving_fst.comp (mp_hv v c)).quasiMeasurePreserving.ae (ae_condPosLaw hv hc.le)
  have h3 := (measurePreserving_snd.comp (mp_hv v c)).quasiMeasurePreserving.ae (ae_condPosLaw hv hc.le)
  filter_upwards [h0, h1, h2, h3] with b a0 a1 a2 a3 using ⟨a0, a1, a2.1, a3.1⟩

theorem toR_firstDown {v c : ℝ} (r : ℝ) {b : TwoSided} (h0 : b.1 0 = 0) (h1 : cp v c b.2.1 0 = 0) :
    toR (firstDown v c r b) = two r (fd v c b) := by
  have h0' : (fd v c b).1 0 = 0 := by
    show 0 + √v * -b.1 0 + c * ((0 : ℝ≥0) : ℝ) = 0
    simp [h0]
  have h : firstDown v c r b = two r (fd v c b) := by
    funext x
    rcases le_or_gt 0 x with hx | hx
    · rw [two_right h1 hx, firstDown, ite_eq_left hx]
      show r + √v * b.1 x.toNNReal - c * x = r - (0 + √v * -b.1 x.toNNReal + c * (x.toNNReal : ℝ))
      rw [Real.coe_toNNReal x hx]; ring
    · rw [two_left h0' hx.le, firstDown, ite_eq_right (not_le.2 hx)]; rfl
  ext x
  rw [toR_apply (by rw [h]; exact (two r _).continuous), h]

/-! ## The excursions with maximum at least `r` -/

/-- The law of the excursions with `H ≥ r`. -/
theorem excM_restrict (v c r : ℝ) :
    (excM v c).restrict {q | r ≤ q.2} = twoSided.prod ((maxInt v c).restrict (Ici r)) := by
  have h : {q : TwoSided × ℝ | r ≤ q.2} = univ ×ˢ Ici r := by ext q; simp
  rw [excM, h, ← Measure.prod_restrict, Measure.restrict_univ]

/-- The measurable version of the chart at the first hit. -/
def ch (v c r : ℝ) (q : TwoSided × ℝ) : C(ℝ, ℝ) := two r (pt (q.2 - r, hv v c q.1))

theorem measurable_pr (v c r : ℝ) : Measurable fun q : TwoSided × ℝ => (q.2 - r, hv v c q.1) :=
  (measurable_snd.sub_const r).prodMk ((mp_hv v c).measurable.comp measurable_fst)

theorem measurable_ch (v c r : ℝ) : Measurable (ch v c r) :=
  (continuous_two r).measurable.comp (measurable_pt.comp (measurable_pr v c r))

/-- Almost every excursion has a first hit of `r`; there it is the chart `ch`; and the first hit is minus the last visit of the left half. -/
theorem ae_first_hit {v c : ℝ} (hv : 0 < v) (hc : 0 < c) (r : ℝ) : ∀ᵐ q ∂(excM v c).restrict {q | r ≤ q.2},
    Continuous (exc v c q) ∧ IsLeast {x | exc v c q x = r} (firstTime (exc v c q) r) ∧
      toR (fun x => exc v c q (firstTime (exc v c q) r + x)) = ch v c r q ∧
        firstTime (exc v c q) r = -(Lev.lastVisit (cp v c q.1.2.1) (q.2 - r) : ℝ) := by
  rw [excM_restrict]
  have h1 : ∀ᵐ m ∂(maxInt v c).restrict (Ici r), r < m := by
    have h2 : ∀ᵐ m ∂maxInt v c, m ≠ r := withDensity_absolutelyContinuous _ _ (Measure.ae_ne volume r)
    filter_upwards [ae_restrict_mem measurableSet_Ici, ae_restrict_of_ae h2] with m hm hne
    exact lt_of_le_of_ne hm (Ne.symm hne)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_twoSided hv hc), Measure.quasiMeasurePreserving_snd.ae h1] with
    ⟨b, m⟩ ⟨_, hg, h01, h02⟩ hm
  have hm : r < m := hm
  have he : exc v c (b, m) = two m (cp v c b.2.2, cp v c b.2.1) := exc_eq h01 h02
  obtain ⟨p0, p1, p2⟩ := first_hit_path (hg (m - r) (by linarith)) h02
  rw [he]
  refine ⟨(two m _).continuous, p1, ?_, p0⟩
  · have h : (fun x => two m (cp v c b.2.2, cp v c b.2.1) (firstTime (two m (cp v c b.2.2, cp v c b.2.1)) r + x)) = ch v c r (b, m) :=
      funext p2
    ext x
    exact (toR_apply (by rw [h]; exact (ch v c r _).continuous) x).trans (congrFun h x)

/-- **The law of the chart.** -/
theorem map_ch {v c : ℝ} (hv0 : 0 < v) (hc : 0 < c) (r : ℝ) :
    ((excM v c).restrict {q | r ≤ q.2}).map (ch v c r) =
      ENNReal.ofReal (Real.exp (-(2 * c * r / v))) • twoSided.map fun b => toR (firstDown v c r b) := by
  set C := Lev.condPosLaw v c
  have hR : (twoSided.map fun b => toR (firstDown v c r b)) = ((Lev.driftLaw v c 0).prod C).map (two r) := by
    rw [← (mp_fd v c).map_eq, Measure.map_map (continuous_two r).measurable (mp_fd v c).measurable]
    refine Measure.map_congr ?_
    filter_upwards [ae_twoSided hv0 hc] with b hb using toR_firstDown r hb.1 hb.2.2.1
  rw [hR, excM_restrict]
  refine Measure.ext_of_lintegral _ fun Φ hΦ => ?_
  let Ψ : HalfPath × HalfPath → ℝ≥0∞ := fun p => Φ (two r p)
  have hΨ : Measurable Ψ := hΦ.comp (continuous_two r).measurable
  have hΨ1 : Measurable fun y => ∫⁻ z, Ψ (y, z) ∂C := hΨ.lintegral_prod_right'
  have hpt : Measurable fun q : ℝ × HalfPath × HalfPath => Ψ (pt q) := hΨ.comp measurable_pt
  have hI : Measurable fun a => ∫⁻ R, Ψ (pt (a, R)) ∂C.prod C := hpt.lintegral_prod_right'
  have hch : Measurable fun q : TwoSided × ℝ => Φ (ch v c r q) := hΦ.comp (measurable_ch v c r)
  rw [lintegral_map hΦ (measurable_ch v c r), lintegral_smul_measure, lintegral_map hΦ (continuous_two r).measurable,
    lintegral_prod_symm _ hch.aemeasurable, lintegral_prod _ hΨ.aemeasurable, smul_eq_mul]
  have e1 : ∀ m, ∫⁻ b, Φ (ch v c r (b, m)) ∂twoSided = ∫⁻ R, Ψ (pt (m - r, R)) ∂C.prod C := by
    intro m
    have h5 : Measurable fun R => Ψ (pt (m - r, R)) := hpt.comp measurable_prodMk_left
    rw [← (mp_hv v c).map_eq, lintegral_map h5 (mp_hv v c).measurable]
    rfl
  simp only [e1]
  rw [lintegral_maxInt_Ici v c r hI]
  congr 1
  have hG : Measurable fun p : ℝ × HalfPath × HalfPath => ∫⁻ z, Ψ (gl (hit p.1 p.2.1, p.2.1, p.2.2), z) ∂C :=
    hΨ1.comp measurable_glue3
  rw [split_min hv0 hc, lintegral_map hΨ1 measurable_glue3, lintegral_prod _ hG.aemeasurable]
  have h2 : ∀ᵐ m ∂(maxInt v c).restrict (Ici 0), 0 < m := by
    have h2 : ∀ᵐ m ∂maxInt v c, m ≠ 0 := withDensity_absolutelyContinuous _ _ (Measure.ae_ne volume 0)
    filter_upwards [ae_restrict_mem measurableSet_Ici, ae_restrict_of_ae h2] with m hm hne
    exact lt_of_le_of_ne hm (Ne.symm hne)
  refine lintegral_congr_ae ?_
  filter_upwards [h2] with a ha using lintegral_pt hv0 hc ha hΨ

end MoT.S04B2

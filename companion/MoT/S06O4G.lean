import MoT.S06O4F
import MoT.S06O4C

/-!
# 6.O4, part G: the limits of means and covariances of the tests `diffT`, for an abstract kernel
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S06O4

open S06O2 (Rough MeanOK Sq uu dep wv dep_pos dep_le_one pt2 uu_nonneg uu_pos LogB vert)
open Anc6 (rightStrip mixKer)
open S03F1 (potT Ker pair)

/-- The filter: number of modes, width, cutoff. -/
def D3 : Filter (ℕ × ℕ × ℕ) := atTop ×ˢ (atTop ×ˢ atTop)

instance : D3.IsCountablyGenerated := by unfold D3; infer_instance
instance : D3.NeBot := by unfold D3; infer_instance

theorem d3_k : Tendsto (fun j : ℕ × ℕ × ℕ => j.2.1) D3 atTop := tendsto_fst.comp tendsto_snd
theorem d3_nl : Tendsto (fun j : ℕ × ℕ × ℕ => (j.1, j.2.2)) D3 (atTop ×ˢ atTop) :=
  tendsto_fst.prodMk (tendsto_snd.comp tendsto_snd)

/-- The test as a function of the three parameters. -/
def tst (φ : Test rightStrip) (j : ℕ × ℕ × ℕ) : Test quantumStrip := diffT φ j.1 j.2.1 j.2.2

theorem tst_apply (φ : Test rightStrip) (j : ℕ × ℕ × ℕ) (z : ℂ) :
    tst φ j z = φ z - back φ j.1 j.2.1 j.2.2 z := diffT_apply φ _ _ _ z

theorem tst_int (φ : Test rightStrip) (j : ℕ × ℕ × ℕ) : ∫ z, tst φ j z = 0 := diffT_int φ _ _ _

theorem back_eq (φ : Test rightStrip) (j : ℕ × ℕ × ℕ) :
    back φ j.1 j.2.1 j.2.2 = S06O2.prodTest (hat j.2.1) (prof φ j.1 j.2.2) := rfl

theorem prof_lim3 (φ : Test rightStrip) (y : ℝ) (hy : y ∈ Ioo 0 π) :
    Tendsto (fun j : ℕ × ℕ × ℕ => prof φ j.1 j.2.2 y) D3 (𝓝 (swept φ y)) := by
  have := (prof_lim φ hy).comp d3_nl
  exact this

theorem prof_bdd3 (φ : Test rightStrip) : ∃ B : ℝ, 0 < B ∧ ∀ᶠ j : ℕ × ℕ × ℕ in D3, ∀ y, |prof φ j.1 j.2.2 y| ≤ B := by
  obtain ⟨B, hB, hb⟩ := prof_bdd φ
  have := d3_nl.eventually hb
  exact ⟨B, hB, this⟩

theorem back_lim (φ : Test rightStrip) {m : ℂ → ℝ} {C : ℝ} (hm : MeanOK m C) :
    Tendsto (fun j : ℕ × ℕ × ℕ => ∫ z, m z * back φ j.1 j.2.1 j.2.2 z) D3
      (𝓝 (∫ y in Ioo 0 π, m (pt2 0 y) * swept φ y)) := by
  obtain ⟨B, hB, hb⟩ := prof_bdd3 φ
  have h := lim_one (κ := fun j : ℕ × ℕ × ℕ => j.2.1) (q := fun j : ℕ × ℕ × ℕ => prof φ j.1 j.2.2) hm d3_k
    (fun j => prof_ver φ j.1 j.2.2) hB hb (prof_lim3 φ)
  simp only [back_eq]
  exact h

theorem int_mul_test {m : ℂ → ℝ} (hm : ContinuousOn m (points quantumStrip)) (φ : Test rightStrip) :
    Integrable fun z => m z * φ z := by
  have := S06O2.int_cont_mul hm (asTest quantumStrip φ)
  simpa only [ext_apply] using this

/-- **Means**: a function whose pairing with `φ` is given by its values on the cut has limit zero. -/
theorem one_lim (φ : Test rightStrip) {m : ℂ → ℝ} {C : ℝ} (hm : MeanOK m C) :
    Tendsto (fun j => ∫ z, m z * tst φ j z) D3
      (𝓝 ((∫ z, m z * φ z) - ∫ y in Ioo 0 π, m (pt2 0 y) * swept φ y)) := by
  refine ((tendsto_const_nhds (x := ∫ z, m z * φ z)).sub (back_lim φ hm)).congr fun j => ?_
  rw [← integral_sub (int_mul_test hm.cont φ) (S06O2.int_cont_mul hm.cont _)]
  exact integral_congr_ae (Eventually.of_forall fun z => by simp only [tst_apply]; ring)

theorem _root_.MoT.S06O2.MeanOK.edge {m : ℂ → ℝ} {C : ℝ} (hm : MeanOK m C) : EdgeOK m := by
  refine ⟨hm.cont.mono fun z hz => S06O2.points_strip ▸ hz.1, C * 8, 1, one_pos, fun t ht y hy => (hm.bdd t y hy).trans ?_⟩
  have h1 : (1 + |t|) ^ 3 ≤ 8 := by
    rw [abs_of_nonneg ht.1]
    calc (1 + t) ^ 3 ≤ 2 ^ 3 := pow_le_pow_left₀ (by linarith [ht.1]) (by linarith [ht.2]) 3
      _ = 8 := by norm_num
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hm.pos) (Real.rpow_nonneg (dep_pos hy).le _)

theorem EdgeOK.congr' {u v : ℂ → ℝ} (hu : EdgeOK u) (h : ∀ z, v z = u z) : EdgeOK v := by
  rwa [funext h]

/-- The mean: a multiple of `x` plus an even harmonic function. -/
theorem mean_lim (φ : Test rightStrip) {m : ℂ → ℝ} (hm : LogB m) (d : ℝ) (hr : Reflects fun z => m z - d * z.re) :
    Tendsto (fun j => ∫ z, m z * tst φ j z) D3 (𝓝 (d * ∫ z : ℂ, z.re * φ z)) := by
  obtain ⟨C, hC⟩ := hm.meanOK
  have hx : LogB fun z : ℂ => z.re := ⟨Complex.continuous_re.continuousOn, 1, zero_le_one, fun t y _ => by
    show |t| ≤ _; linarith [abs_nonneg (Real.log (dep y))]⟩
  obtain ⟨C', hC'⟩ := (hm.add (hx.mul (-d))).meanOK
  have h1 := sweep hr (hC'.edge.congr' fun z => by ring) φ
  have h2 : ∫ y in Ioo 0 π, m (pt2 0 y) * swept φ y = ∫ z, (m z - d * z.re) * φ z := by
    rw [h1]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp [S06O2.pt2]
  have h3 : ∫ z, (m z - d * z.re) * φ z = (∫ z, m z * φ z) - d * ∫ z : ℂ, z.re * φ z := by
    rw [← integral_const_mul, ← integral_sub (int_mul_test hC.cont φ) ((int_mul_test hx.1 φ).const_mul d)]
    exact integral_congr_ae (Eventually.of_forall fun z => by simp only; ring)
  have h4 := one_lim φ hC
  rw [h2, h3, sub_sub_cancel] at h4
  exact h4

/-- A kernel on the strip which, up to a function of one variable, is even and harmonic in `e^{-z}` when the other
point is left of the cut, and is `mixKer` up to such a function when it is right of the cut. -/
structure CutKer (L : ℂ → ℂ → ℝ) (a : ℂ → ℝ) : Prop where
  symm : ∀ z w, L z w = L w z
  rough : ∃ C θ, Rough L C θ
  off : OffCont L
  one : LogB a
  left : ∀ w ∈ points quantumStrip, w.re < 0 → Reflects (fun z => L z w + a z) ∧ EdgeOK fun z => L z w + a z
  right : ∀ w ∈ points rightStrip, ∃ c : ℝ, Reflects (Function.update (fun z => L z w + a z - mixKer z w) w c) ∧
    EdgeOK (Function.update (fun z => L z w + a z - mixKer z w) w c)

section
variable {L : ℂ → ℂ → ℝ} {a : ℂ → ℝ} (φ : Test rightStrip)

/-- The correction from the function of one variable. -/
def corA (a : ℂ → ℝ) (φ : Test rightStrip) : ℝ := (∫ y in Ioo 0 π, a (pt2 0 y) * swept φ y) - ∫ z, a z * φ z

/-- The kernel swept to the cut. -/
def sw (L : ℂ → ℂ → ℝ) (φ : ℂ → ℝ) (w : ℂ) : ℝ := ∫ y in Ioo 0 π, L (pt2 0 y) w * swept φ y

theorem cut_mul {f : ℝ → ℝ} (hf : IntegrableOn f (Ioo 0 π)) : IntegrableOn (fun y => f y * swept φ y) (Ioo 0 π) := by
  obtain ⟨B, hB, hb, -⟩ := swept_bdd φ
  exact hf.mul_bdd (c := B) (swept_cont φ).aestronglyMeasurable (Eventually.of_forall fun y => hb y)

theorem right_sub_strip {w : ℂ} (hw : w ∈ points rightStrip) : w ∈ points quantumStrip := by
  rw [S03F5.points_right] at hw; exact S06O2.mem_strip.2 hw.1

theorem CutKer.pot_left (h : CutKer L a) {w : ℂ} (hw : w ∈ points quantumStrip) (h0 : w.re < 0) :
    potT L φ w = sw L φ w + corA a φ := by
  obtain ⟨C, θ, hK⟩ := h.rough
  obtain ⟨hr, he⟩ := h.left w hw h0
  obtain ⟨Ca, hCa⟩ := h.one.meanOK
  have h1 := sweep hr he φ
  have ia := cut_mul φ hCa.edge.int_cut
  have i1 := cut_mul φ he.int_cut
  have iL : IntegrableOn (fun y => L (pt2 0 y) w * swept φ y) (Ioo 0 π) :=
    (i1.sub ia).congr (Eventually.of_forall fun y => by simp only [Pi.sub_apply]; ring)
  have iφ : Integrable fun z => L w z * φ z := by
    simpa only [ext_apply] using int_ker hK (asTest quantumStrip φ) hw
  have e1 : ∫ z, (L z w + a z) * φ z = potT L φ w + ∫ z, a z * φ z := by
    unfold potT
    rw [← integral_add iφ (int_mul_test hCa.cont φ)]
    exact integral_congr_ae (Eventually.of_forall fun z => by simp only [h.symm z w]; ring)
  have e2 : ∫ y in Ioo 0 π, (L (pt2 0 y) w + a (pt2 0 y)) * swept φ y =
      sw L φ w + ∫ y in Ioo 0 π, a (pt2 0 y) * swept φ y := by
    unfold sw
    rw [← integral_add iL ia]
    exact integral_congr_ae (Eventually.of_forall fun z => by simp only; ring)
  rw [e1, e2] at h1
  unfold corA; linarith

theorem Reflects.cont {u : ℂ → ℝ} (hu : Reflects u) : ContinuousOn u (points rightStrip) := by
  obtain ⟨g, hg, -, h⟩ := hu
  refine ContinuousOn.congr (f := fun z => g (Complex.exp (-z))) ?_ h
  exact ContinuousOn.comp (g := g) (t := Metric.ball 0 1)
    (fun ζ hζ => (hg ζ hζ).1.continuousAt.continuousWithinAt) (by fun_prop) fun z hz => exp_right hz

theorem CutKer.pot_right (h : CutKer L a) {w : ℂ} (hw : w ∈ points rightStrip) :
    potT mixKer φ w = potT L φ w - sw L φ w - corA a φ := by
  obtain ⟨C, θ, hK⟩ := h.rough
  obtain ⟨c, hr, he⟩ := h.right w hw
  obtain ⟨Ca, hCa⟩ := h.one.meanOK
  have hwS := right_sub_strip hw
  have h1 := sweep hr he φ
  set u := Function.update (fun z => L z w + a z - mixKer z w) w c with hu
  have hne : ∀ᵐ z : ℂ, z ≠ w := by rw [ae_iff]; simp
  have ia := cut_mul φ hCa.edge.int_cut
  have hw0 : 0 < w.re := (right_iff.1 hw).2
  have hu0 : ∀ y, u (pt2 0 y) = L (pt2 0 y) w + a (pt2 0 y) := fun y => by
    have h2 : pt2 0 y ≠ w := fun h => by rw [← h] at hw0; exact lt_irrefl _ hw0
    rw [hu, Function.update_of_ne h2]
    have h3 : mixKer (pt2 0 y) w = 0 := by
      have e : ∀ v : ℂ, Complex.exp (-pt2 0 y) = Complex.exp (-(y * Complex.I)) := fun _ => by
        congr 2; apply Complex.ext <;> simp [S06O2.pt2]
      have hn : ‖Complex.exp (-pt2 0 y)‖ = 1 := by rw [Complex.norm_exp]; simp [S06O2.pt2]
      set x := Complex.exp (-pt2 0 y)
      have hx : x * star x = 1 := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]; norm_num
      have h5 : ∀ v : ℂ, ‖1 - x * star v‖ = ‖x - v‖ := fun v => by
        have : 1 - x * star v = x * star (x - v) := by rw [star_sub, mul_sub, hx]
        rw [this, norm_mul, hn, one_mul, norm_star]
      have h6 := h5 (star (Complex.exp (-w)))
      rw [star_star] at h6
      show Real.log ‖1 - x * star (Complex.exp (-w))‖ + Real.log ‖1 - x * Complex.exp (-w)‖ -
        Real.log ‖x - Complex.exp (-w)‖ - Real.log ‖x - star (Complex.exp (-w))‖ = 0
      rw [h5, h6]; ring
    rw [h3, sub_zero]
  have i1 := cut_mul φ he.int_cut
  have iL : IntegrableOn (fun y => L (pt2 0 y) w * swept φ y) (Ioo 0 π) :=
    (i1.sub ia).congr (Eventually.of_forall fun y => by simp only [Pi.sub_apply, hu0]; ring)
  have iφ : Integrable fun z => L w z * φ z := by
    simpa only [ext_apply] using int_ker hK (asTest quantumStrip φ) hwS
  have iu : Integrable fun z => u z * φ z := by
    refine (integrableOn_iff_integrable_of_support_subset fun z hz => ?_).1
      (((hr.cont.mono φ.tsupport_subset).mul φ.contDiff.continuous.continuousOn).integrableOn_compact
        φ.hasCompactSupport.isCompact)
    exact subset_tsupport _ (right_ne_zero_of_mul (a := u z) hz)
  have iaφ := int_mul_test hCa.cont φ
  have e1 : potT mixKer φ w = (potT L φ w + ∫ z, a z * φ z) - ∫ z, u z * φ z := by
    unfold potT
    have iL' : Integrable fun z => L w z * φ z + a z * φ z := iφ.add iaφ
    rw [← integral_add iφ iaφ, ← integral_sub iL' iu]
    refine integral_congr_ae (hne.mono fun z hz => ?_)
    simp only [hu, Function.update_of_ne hz, h.symm z w, S03F5.mixKer_symm z w]; ring
  have e2 : ∫ y in Ioo 0 π, u (pt2 0 y) * swept φ y = sw L φ w + ∫ y in Ioo 0 π, a (pt2 0 y) * swept φ y := by
    unfold sw
    rw [← integral_add iL ia]
    exact integral_congr_ae (Eventually.of_forall fun z => by simp only [hu0]; ring)
  rw [e1, h1, e2]
  unfold corA; ring

theorem swept_mass : ∫ y in Ioo 0 π, swept φ y = ∫ z, φ z := by
  obtain ⟨C, hC⟩ := (S06O2.logB_const 1).meanOK
  have := sweep (reflects_const 1) hC.edge φ
  simpa using this.symm

/-- The double integral on the cut. -/
def cutE (L : ℂ → ℂ → ℝ) (φ : ℂ → ℝ) : ℝ := ∫ p in Sq, swept φ p.1 * swept φ p.2 * L (pt2 0 p.1) (pt2 0 p.2)

theorem CutKer.on_cut (h : CutKer L a) :
    ∫ y in Ioo 0 π, potT L φ (pt2 0 y) * swept φ y = cutE L φ + corA a φ * ∫ z, φ z := by
  obtain ⟨C, θ, hK⟩ := h.rough
  obtain ⟨C', hU⟩ := pot_ok hK h.off φ
  obtain ⟨B, hB, hb, -⟩ := swept_bdd φ
  have hC := hK.one_le
  -- the heights
  set t : ℕ → ℝ := fun n => -(1 / ((n : ℝ) + 1))
  have ht : Tendsto t atTop (𝓝 0) := by simpa [t] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
  have ht1 : ∀ n, -1 ≤ t n ∧ t n < 0 := fun n => by
    have h1 : 0 < 1 / ((n : ℝ) + 1) := by positivity
    have h2 : 1 / ((n : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    exact ⟨neg_le_neg h2, neg_lt_zero.2 h1⟩
  -- the left side
  have h1 : Tendsto (fun n => ∫ y in Ioo 0 π, clamp (potT L φ) (pt2 (t n) y) * swept φ y) atTop
      (𝓝 (∫ y in Ioo 0 π, clamp (potT L φ) (pt2 0 y) * swept φ y)) := by
    have hB1 : 0 < B + 1 := by linarith
    have h2 := ((hU.continuous_vert (q := fun y => (B + 1)⁻¹ * swept φ y) (continuous_const.mul (swept_cont φ))
      (fun y => by rw [abs_mul, abs_of_pos (inv_pos.2 hB1), inv_mul_le_iff₀ hB1]; linarith [hb y])).tendsto 0).comp ht
    have h3 : ∀ s, (B + 1) * vert (clamp (potT L φ)) (fun y => (B + 1)⁻¹ * swept φ y) s =
        ∫ y in Ioo 0 π, clamp (potT L φ) (pt2 s y) * swept φ y := fun s => by
      unfold S06O2.vert
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun y => by simp only; field_simp)
    have h4 := h2.const_mul (B + 1)
    simp only [Function.comp_def, h3] at h4
    exact h4
  -- the right side
  have hdb : ∀ s, |s| ≤ 1 → ∀ᵐ p ∂(volume.restrict Sq), ‖swept φ p.1 * swept φ p.2 * L (pt2 0 p.1) (pt2 s p.2)‖ ≤
      B * B * (C * uu p.1 p.2 ^ (-(1 / 4) : ℝ)) := fun s hs => by
    filter_upwards [ae_restrict_mem S06O2.measurableSet_Sq, ae_restrict_of_ae S06O2.ae_offdiag] with p hp hne
    have h5 := hK.size 1 le_rfl 0 s (by simp) hs p hp hne
    have h6 : uu p.1 p.2 ^ (-(1 / 8) : ℝ) ≤ uu p.1 p.2 ^ (-(1 / 4) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge (uu_pos hp.1 hp.2 hne) (S06O2.uu_le_one hp) (by norm_num)
    rw [norm_mul, norm_mul]
    refine mul_le_mul (mul_le_mul (hb _) (hb _) (norm_nonneg _) hB) (h5.trans ?_) (norm_nonneg _) (mul_nonneg hB hB)
    rw [mul_one]; exact mul_le_mul_of_nonneg_left h6 (by linarith)
  have hms : ∀ s, AEStronglyMeasurable (fun p : ℝ × ℝ => swept φ p.1 * swept φ p.2 * L (pt2 0 p.1) (pt2 s p.2))
      (volume.restrict Sq) := fun s => by
    have m1 : Measurable fun p : ℝ × ℝ => L (pt2 0 p.1) (pt2 s p.2) :=
      hK.meas.comp ((S06O2.continuous_pt2.measurable.comp (measurable_const.prodMk measurable_fst)).prodMk
        (S06O2.continuous_pt2.measurable.comp (measurable_const.prodMk measurable_snd)))
    exact (((swept_cont φ).measurable.comp measurable_fst).mul ((swept_cont φ).measurable.comp measurable_snd)).mul m1
      |>.aestronglyMeasurable
  have hdi : IntegrableOn (fun p : ℝ × ℝ => B * B * (C * uu p.1 p.2 ^ (-(1 / 4) : ℝ))) Sq :=
    (S06O2.integrableOn_uu.const_mul C).const_mul _
  have h2 : Tendsto (fun n => ∫ p in Sq, swept φ p.1 * swept φ p.2 * L (pt2 0 p.1) (pt2 (t n) p.2)) atTop
      (𝓝 (cutE L φ)) := by
    refine tendsto_integral_of_dominated_convergence _ (fun n => hms _) hdi
      (fun n => hdb _ (abs_le.2 ⟨(ht1 n).1, (ht1 n).2.le.trans zero_le_one⟩)) ?_
    filter_upwards [ae_restrict_mem S06O2.measurableSet_Sq, ae_restrict_of_ae S06O2.ae_offdiag] with p hp hne
    refine tendsto_const_nhds.mul ?_
    have h5 : pt2 0 p.1 ≠ pt2 0 p.2 := fun h => hne (congrArg Complex.im h)
    have h6 := h.off _ (S06O2.pt2_mem hp.1) _ (S06O2.pt2_mem hp.2) h5
    have h7 : Tendsto (fun n => (pt2 0 p.1, pt2 (t n) p.2)) atTop (𝓝 (pt2 0 p.1, pt2 0 p.2)) :=
      tendsto_const_nhds.prodMk_nhds
        ((S06O2.continuous_pt2.tendsto (0, p.2)).comp (ht.prodMk_nhds tendsto_const_nhds))
    exact h6.tendsto.comp h7
  -- they agree
  have h3 : ∀ n, ∫ y in Ioo 0 π, clamp (potT L φ) (pt2 (t n) y) * swept φ y =
      (∫ p in Sq, swept φ p.1 * swept φ p.2 * L (pt2 0 p.1) (pt2 (t n) p.2)) + corA a φ * ∫ z, φ z := fun n => by
    have hi : Integrable (fun p : ℝ × ℝ => swept φ p.1 * swept φ p.2 * L (pt2 0 p.1) (pt2 (t n) p.2))
        ((volume.restrict (Ioo 0 π)).prod (volume.restrict (Ioo 0 π))) := by
      rw [← S06O2.volume_Sq]
      exact hdi.mono' (hms _) (hdb _ (abs_le.2 ⟨(ht1 n).1, (ht1 n).2.le.trans zero_le_one⟩))
    have i2 : IntegrableOn (fun y => sw L φ (pt2 (t n) y) * swept φ y) (Ioo 0 π) := by
      refine hi.integral_prod_right.congr (Eventually.of_forall fun y => ?_)
      simp only [sw]
      rw [← integral_mul_const]
      exact integral_congr_ae (Eventually.of_forall fun x => by simp only; ring)
    have i3 : IntegrableOn (fun y => corA a φ * swept φ y) (Ioo 0 π) :=
      (((swept_cont φ).continuousOn (s := Icc 0 π)).integrableOn_Icc.mono_set Ioo_subset_Icc_self).const_mul _
    rw [S06O2.volume_Sq, integral_prod_symm _ hi, ← swept_mass φ, ← integral_const_mul]
    have e4 : ∀ y ∈ Ioo 0 π, clamp (potT L φ) (pt2 (t n) y) * swept φ y =
        sw L φ (pt2 (t n) y) * swept φ y + corA a φ * swept φ y := fun y hy => by
      rw [clamp_eq _ (ht1 n).1 (ht1 n).2.le, h.pot_left φ (S06O2.pt2_mem hy) (ht1 n).2]; ring
    rw [setIntegral_congr_fun measurableSet_Ioo e4, integral_add i2 i3]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [sw]
    rw [← integral_mul_const]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp only; ring)
  simp only [h3] at h1
  have h5 := tendsto_nhds_unique h1 (h2.add_const _)
  rw [← h5]
  exact integral_congr_ae (Eventually.of_forall fun y => by simp only [clamp_eq (potT L φ) (by norm_num : (-1 : ℝ) ≤ 0) le_rfl])

/-- **Variances**: the covariance of the tests tends to that of the mixed field. -/
theorem CutKer.var_lim (h : CutKer L a) : Tendsto (fun j => pair L (tst φ j) (tst φ j)) D3 (𝓝 (pair mixKer φ φ)) := by
  obtain ⟨C, θ, hK⟩ := h.rough
  obtain ⟨C', hU⟩ := pot_ok hK h.off φ
  obtain ⟨B, hB, hb⟩ := prof_bdd3 φ
  have hker := rough_ker hK h.symm
  set Φ := asTest quantumStrip φ
  have hΦ : (Φ : ℂ → ℝ) = φ := funext (ext_apply φ)
  have h1 := back_lim φ hU
  have h2 : Tendsto (fun j : ℕ × ℕ × ℕ => pair L (back φ j.1 j.2.1 j.2.2) (back φ j.1 j.2.1 j.2.2)) D3 (𝓝 (cutE L φ)) := by
    have h' := lim_two (κ := fun j : ℕ × ℕ × ℕ => j.2.1) (q := fun j : ℕ × ℕ × ℕ => prof φ j.1 j.2.2) hK d3_k
      (fun j => prof_ver φ j.1 j.2.2) hB hb (prof_lim3 φ) fun p hp hne =>
      h.off _ (S06O2.pt2_mem hp.1) _ (S06O2.pt2_mem hp.2) fun h => hne (congrArg Complex.im h)
    simp only [back_eq]
    exact h'
  have h3 : ∀ j : ℕ × ℕ × ℕ, ∫ z, clamp (potT L φ) z * back φ j.1 j.2.1 j.2.2 z = pair L (back φ j.1 j.2.1 j.2.2) Φ := fun j => by
    rw [← S03F1.integral_potT, hΦ]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only
    by_cases hz : back φ j.1 j.2.1 j.2.2 z = 0
    · rw [hz]; ring
    · rw [back_apply] at hz
      obtain ⟨h4, h5⟩ := hat_supp (left_ne_zero_of_mul hz)
      rw [← pt2_eta z, clamp_eq _ (abs_le.1 h5).1 h4.le]; ring
  simp only [h3] at h1
  have h4 := ((tendsto_const_nhds (x := pair L Φ Φ)).sub (h1.const_mul 2)).add h2
  have e : pair L Φ Φ - 2 * (∫ y in Ioo 0 π, clamp (potT L φ) (pt2 0 y) * swept φ y) + cutE L φ = pair mixKer φ φ := by
    have e1 : ∫ y in Ioo 0 π, clamp (potT L φ) (pt2 0 y) * swept φ y = ∫ y in Ioo 0 π, potT L φ (pt2 0 y) * swept φ y :=
      integral_congr_ae (Eventually.of_forall fun y => by simp only [clamp_eq (potT L φ) (by norm_num : (-1 : ℝ) ≤ 0) le_rfl])
    obtain ⟨i1, e2⟩ := fub_cut hK φ
    have i0 : Integrable fun z => φ z * potT L φ z := by
      have := S03F1.integrable_potT hker Φ Φ; rwa [hΦ] at this
    have e3 : pair mixKer φ φ = (pair L Φ Φ - ∫ w, φ w * sw L φ w) - corA a φ * ∫ z, φ z := by
      have i1' : Integrable fun w => φ w * sw L φ w := i1
      have i2 : Integrable fun w => φ w * potT L φ w - φ w * sw L φ w := i0.sub i1'
      rw [← S03F1.integral_potT, ← S03F1.integral_potT, hΦ, ← integral_const_mul, ← integral_sub i0 i1',
        ← integral_sub i2 ((test_int φ).const_mul _)]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only [Pi.sub_apply]
      by_cases hz : φ z = 0
      · rw [hz]; ring
      · rw [h.pot_right φ (φ.tsupport_subset (subset_tsupport _ hz))]; unfold sw; ring
    have e4 := h.on_cut φ
    have e5 : ∫ w, φ w * sw L φ w = ∫ y in Ioo 0 π, potT L φ (pt2 0 y) * swept φ y := e2
    rw [e1, e3, e5]; linarith
  rw [e] at h4
  refine h4.congr fun j => ?_
  show _ = pair L (Φ - back φ j.1 j.2.1 j.2.2 : Test quantumStrip) (Φ - back φ j.1 j.2.1 j.2.2 : Test quantumStrip)
  rw [S03F1.pair_sub_sub hker, S03F1.pair_symm hker Φ (back φ j.1 j.2.1 j.2.2)]

end

end MoT.S06O4

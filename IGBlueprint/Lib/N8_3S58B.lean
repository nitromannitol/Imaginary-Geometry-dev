import IGBlueprint.Lib.N8_3S58Prefix
import InteractingSLE.Spec.Sec7.Lemma71PTrace
import Mathlib.Analysis.Complex.AbsMax

/-!
# Node 8.3, S58 part B: the maximum principle for the inverse chart

If the real points which the chart sends within `4 B` lie in two bands of radius `a`, then every
point of the closed half plane which the chart sends within `2 B` lies in the bands of radius
`72 a`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N8_3

open IGBlueprint InteractingSLE InteractingSLE.MartChar.RealFlow
open QuantumZipper (Hbar fwdMapInv)

theorem poly58 {B : ℝ} (hB : 0 < B) {z : ℂ} (hy : 0 ≤ z.im) :
    (‖z‖ ≤ 3 * B → (hPoly B z).re ≤ 9 * B ^ 2) ∧ (‖z‖ = 3 * B → (hPoly B z).re ≤ 0) ∧
      (‖z‖ ≤ 2 * B → B ^ 2 / 2 ≤ (hPoly B z).re) := by
  have hn : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hre : (hPoly B z).re = 9 * B ^ 2 - ‖z‖ ^ 2 - 2 * z.im * (3 * B - z.im) := by
    have h1 : (hPoly B z).re = 9 * B ^ 2 - (z.re ^ 2 - z.im ^ 2) - 6 * B * z.im := by
      simp [hPoly, pow_two, Complex.mul_re, Complex.mul_im]
      ring
    rw [h1, hn]; ring
  have him : z.im ≤ ‖z‖ := (le_abs_self _).trans (Complex.abs_im_le_norm z)
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have h3 : 0 ≤ 3 * B - z.im := by linarith
    have := mul_nonneg hy h3
    rw [hre]; nlinarith only [this, sq_nonneg ‖z‖]
  · have h3 : 0 ≤ 3 * B - z.im := by linarith
    have := mul_nonneg hy h3
    rw [hre, h]; nlinarith only [this]
  · have h2 : ‖z‖ ^ 2 ≤ (2 * B) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [hre]; nlinarith only [h2, sq_nonneg (z.im - 3 * B / 2)]

theorem bump58 {a : ℝ} (ha : 0 < a) (p : ℝ) {w : ℂ} (hy : 0 ≤ w.im) :
    w - (p : ℂ) + (a : ℂ) * Complex.I ≠ 0 ∧ 0 ≤ (bump a p w).re ∧
      (w.im = 0 → ‖w - (p : ℂ)‖ ≤ a → 1 / 2 ≤ (bump a p w).re) ∧
      (72 * a < ‖w - (p : ℂ)‖ → (bump a p w).re < 1 / 72) := by
  set d : ℂ := w - (p : ℂ) + (a : ℂ) * Complex.I with hd
  have hdre : d.re = w.re - p := by simp [hd]
  have hdim : d.im = w.im + a := by simp [hd]
  have hdim0 : 0 < d.im := by rw [hdim]; linarith
  have hd0 : d ≠ 0 := fun h => by rw [h] at hdim0; simp at hdim0
  have hsq : Complex.normSq d = (w.re - p) ^ 2 + (w.im + a) ^ 2 := by
    rw [Complex.normSq_apply, hdre, hdim]; ring
  have hpos : 0 < Complex.normSq d := Complex.normSq_pos.2 hd0
  have hre : (bump a p w).re = a * (w.im + a) / Complex.normSq d := by
    rw [bump, ← hd, Complex.div_re]
    simp [hdim]
  refine ⟨hd0, ?_, fun h0 hle => ?_, fun hlt => ?_⟩
  · rw [hre]; exact div_nonneg (mul_nonneg ha.le (by linarith)) hpos.le
  · have hw : ‖w - (p : ℂ)‖ ^ 2 = (w.re - p) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [h0]; ring
    have h2 : (w.re - p) ^ 2 ≤ a ^ 2 := hw ▸ pow_le_pow_left₀ (norm_nonneg _) hle 2
    rw [hre, le_div_iff₀ hpos, hsq, h0]; nlinarith only [h2]
  · have hle : ‖w - (p : ℂ)‖ ≤ ‖d‖ := by
      refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
      rw [Complex.sq_norm, Complex.sq_norm, hsq, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
      nlinarith only [hy, ha.le, mul_nonneg hy ha.le, sq_nonneg a]
    have hn : ‖bump a p w‖ = a / ‖d‖ := by
      rw [bump, ← hd, norm_div, norm_mul, Complex.norm_I, Complex.norm_real,
        Real.norm_of_nonneg ha.le, mul_one]
    have hdn : 72 * a < ‖d‖ := hlt.trans_le hle
    refine (Complex.re_le_norm _).trans_lt ?_
    rw [hn, div_lt_iff₀ (by linarith)]; linarith

theorem region58 {F : ℂ → ℂ} {B K : ℝ} (hc : ContinuousOn F Hbar)
    (hk : ∀ w ∈ Hbar, ‖F w - w‖ ≤ K) :
    IsOpen (inner58 F B) ∧ Bornology.IsBounded (inner58 F B) ∧
      (∀ w ∈ closure (inner58 F B), w ∈ Hbar ∧ ‖F w‖ ≤ 3 * B) ∧
      ∀ w ∈ frontier (inner58 F B), w.im = 0 ∨ ‖F w‖ = 3 * B := by
  have hHo : IsOpen QuantumZipper.H := isOpen_lt continuous_const Complex.continuous_im
  have hHb : IsClosed Hbar := isClosed_le continuous_const Complex.continuous_im
  have hsub : QuantumZipper.H ⊆ Hbar := fun w (hw : 0 < w.im) => show 0 ≤ w.im from hw.le
  have hU : inner58 F B = QuantumZipper.H ∩ (fun w => ‖F w‖) ⁻¹' Iio (3 * B) := rfl
  have ho : IsOpen (inner58 F B) :=
    hU ▸ (hc.norm.mono hsub).isOpen_inter_preimage hHo isOpen_Iio
  have hUH : inner58 F B ⊆ Hbar := fun w hw => hsub hw.1
  have hcl : ∀ w ∈ closure (inner58 F B), w ∈ Hbar ∧ ‖F w‖ ≤ 3 * B := by
    intro w hw
    have hwH : w ∈ Hbar := closure_minimal hUH hHb hw
    have := mem_closure_iff_nhdsWithin_neBot.1 hw
    have ht : Tendsto (fun w => ‖F w‖) (𝓝[inner58 F B] w) (𝓝 ‖F w‖) :=
      ((hc.norm w hwH).mono hUH).tendsto
    exact ⟨hwH, le_of_tendsto ht (eventually_nhdsWithin_of_forall fun y hy => hy.2.le)⟩
  refine ⟨ho, ?_, hcl, fun w hw => ?_⟩
  · refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 3 * B + K)).subset fun w hw => ?_
    rw [mem_closedBall_zero_iff]
    have h1 := hk w (hsub hw.1)
    have h2 : ‖w‖ ≤ ‖F w‖ + ‖F w - w‖ := norm_le_norm_add_norm_sub _ _
    have h3 : ‖F w‖ < 3 * B := hw.2
    linarith
  · rw [ho.frontier_eq] at hw
    obtain ⟨hwH, hle⟩ := hcl w hw.1
    rcases eq_or_lt_of_le (show 0 ≤ w.im from hwH) with h | h
    · exact Or.inl h.symm
    · refine Or.inr (hle.eq_or_lt.resolve_right fun hlt => hw.2 ⟨h, hlt⟩)

theorem analytic58 {F : ℂ → ℂ} {B a p m : ℝ} (ha : 0 < a) (hc : ContinuousOn F Hbar)
    (hd : DifferentiableOn ℂ F QuantumZipper.H) (hcl : closure (inner58 F B) ⊆ Hbar) :
    DiffContOnCl ℂ (fun w => Complex.exp (diff58 F B a p m w)) (inner58 F B) := by
  have hU : inner58 F B ⊆ QuantumZipper.H := fun w hw => hw.1
  refine ⟨DifferentiableOn.cexp ?_, ContinuousOn.cexp ?_⟩
  · have hF := hd.mono hU
    have hb : ∀ r : ℝ, DifferentiableOn ℂ (bump a r) (inner58 F B) := fun r => by
      refine DifferentiableOn.div (differentiableOn_const _)
        ((differentiableOn_id.sub_const _).add_const _) fun w hw => ?_
      exact (bump58 ha r (show 0 ≤ w.im from (show 0 < w.im from hU hw).le)).1
    unfold diff58 hPoly
    exact ((((differentiableOn_const _).sub (hF.pow 2)).add ((differentiableOn_const _).mul hF)).sub
      ((differentiableOn_const _).mul ((hb p).add (hb m))))
  · have hF := hc.mono hcl
    have hb : ∀ r : ℝ, ContinuousOn (bump a r) (closure (inner58 F B)) := fun r => by
      refine ContinuousOn.div continuousOn_const
        ((continuousOn_id.sub continuousOn_const).add continuousOn_const) fun w hw => ?_
      exact (bump58 ha r (show 0 ≤ w.im from hcl hw)).1
    unfold diff58 hPoly
    exact (((continuousOn_const.sub (hF.pow 2)).add (continuousOn_const.mul hF)).sub
      (continuousOn_const.mul ((hb p).add (hb m))))

theorem maximum58 {F : ℂ → ℂ} {B a p m K : ℝ} (hB : 0 < B) (ha : 0 < a)
    (hc : ContinuousOn F Hbar) (hd : DifferentiableOn ℂ F QuantumZipper.H)
    (hmap : Set.MapsTo F Hbar Hbar) (hk : ∀ w ∈ Hbar, ‖F w - w‖ ≤ K) (he : exitBands F B a p m)
    {w : ℂ} (hw : w ∈ Hbar) (hz : ‖F w‖ ≤ 2 * B) : bands (72 * a) p m w := by
  have hgrow : ∀ z : ℂ, bands a p m z → bands (72 * a) p m z := fun z h =>
    h.imp (fun h => h.trans (by linarith)) (fun h => h.trans (by linarith))
  rcases eq_or_lt_of_le (show 0 ≤ w.im from hw) with h0 | h0
  · have hwr : ((w.re : ℝ) : ℂ) = w := Complex.ext (by simp) (by simp [← h0])
    refine hgrow w (hwr ▸ he w.re ?_)
    rw [hwr]; linarith
  obtain ⟨-, hbdd, hcl, hfr⟩ := region58 (B := B) hc hk
  have hwU : w ∈ inner58 F B := ⟨h0, hz.trans_lt (by linarith)⟩
  have h18 : ∀ z : ℂ, (diff58 F B a p m z).re
      = (hPoly B (F z)).re - 18 * B ^ 2 * ((bump a p z).re + (bump a m z).re) := by
    intro z
    have : (18 * (B : ℂ) ^ 2) = ((18 * B ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [diff58, this, Complex.sub_re, Complex.re_ofReal_mul, Complex.add_re]
  have hB2 : (0 : ℝ) < B ^ 2 := pow_pos hB 2
  have hfront : ∀ z ∈ frontier (inner58 F B), ‖Complex.exp (diff58 F B a p m z)‖ ≤ 1 := by
    intro z hzf
    have hzc := hcl z (frontier_subset_closure hzf)
    have hzim : 0 ≤ z.im := hzc.1
    have hFim : 0 ≤ (F z).im := hmap hzc.1
    have hp0 := (bump58 ha p hzim).2.1
    have hm0 := (bump58 ha m hzim).2.1
    rw [Complex.norm_exp, Real.exp_le_one_iff, h18]
    rcases hfr z hzf with h | h
    · have hzr : ((z.re : ℝ) : ℂ) = z := Complex.ext (by simp) (by simp [h])
      have hb : bands a p m z := hzr ▸ he z.re (by rw [hzr]; linarith [hzc.2])
      have hP := (poly58 hB hFim).1 hzc.2
      have hsum : 1 / 2 ≤ (bump a p z).re + (bump a m z).re := by
        rcases hb with hb | hb
        · linarith [(bump58 ha p hzim).2.2.1 h hb]
        · linarith [(bump58 ha m hzim).2.2.1 h hb]
      have := mul_le_mul_of_nonneg_left hsum (show 0 ≤ 18 * B ^ 2 by positivity)
      linarith
    · have hP := (poly58 hB hFim).2.1 h
      have := mul_nonneg (show 0 ≤ 18 * B ^ 2 by positivity) (add_nonneg hp0 hm0)
      linarith
  have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le hbdd
    (analytic58 ha hc hd fun z hz => (hcl z hz).1) hfront (subset_closure hwU)
  rw [Complex.norm_exp, Real.exp_le_one_iff, h18] at hmax
  by_contra hcon
  rw [bands, not_or, not_le, not_le] at hcon
  have h1 := (bump58 ha p h0.le).2.2.2 hcon.1
  have h2 := (bump58 ha m h0.le).2.2.2 hcon.2
  have hP := (poly58 hB (show 0 ≤ (F w).im from hmap hw)).2.2 hz
  have hsum : (bump a p w).re + (bump a m w).re < 1 / 36 := by linarith
  have := mul_lt_mul_of_pos_left hsum (show 0 < 18 * B ^ 2 by positivity)
  linarith

theorem chart58 {c : Stage} (hc : c ∈ IGBlueprint.Lib.N4_6Gen.Gen) {q : ℝ≥0}
    (hq : (q : ℝ≥0∞) < c.life) {B a p m : ℝ} (hB : 0 < B) (ha : 0 < a)
    (he : exitBands (extendFrom QuantumZipper.H (c.unzip q)) B a p m) {w : ℂ} (hw : w ∈ Hbar)
    (hz : ‖extendFrom QuantumZipper.H (c.unzip q) w‖ ≤ 2 * B) : bands (72 * a) p m w := by
  obtain ⟨r, V, γ, hr, hV, hV0, hg, heq, -, hun⟩ := stage_prefix hc hq
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := q.coe_nonneg
  rw [hun] at he hz
  obtain ⟨K, hK⟩ := InteractingSLE.Sec7.Lemma71P.exists_norm_extendFrom_sub_le' hg hV hV0 hq0
  refine maximum58 hB ha ?_ ?_ (fun x hx =>
    InteractingSLE.Sec7.Lemma71P.extendFrom_mem_Hbar hg hV hV0 hq0 hx) hK he hw hz
  · rw [← hun]
    exact N5_4.continuousOn_Fb (N4_6Gen.generated_of_mem hc) hc.1.1.1 hc.1.2.1 hq
  · exact (QuantumZipper.RS.differentiableOn_fwdMapInv hV hV0 hq0).congr fun v hv =>
      InteractingSLE.ZhanGT4.extendFrom_eq_fwdMapInv hV hV0 hq0 hv

end IGBlueprint.Lib.N8_3

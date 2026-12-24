import IGBlueprint.Lib.G19Half
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# G19: the exceptional boundary set may be countable

`bdd_of_boundary_countable`: a harmonic function on the upper half plane with
`|u w| ≤ C (im w / (1 + |w|^2))^(-p)`, `p < 1`, and with upper limit at most `K` at every real point outside a
countable set, is bounded. Small discs round the exceptional points are removed, and the sum of their barriers is
as small as we like at a given point.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.G19
open IGBlueprint InnerProductSpace

local notation "𝕌" => IGBlueprint.H

/-- **The local bound** at a real point, with a countable exceptional set. -/
theorem bdd_near_countable {v : ℂ → ℝ} (hv : HarmonicOnNhd v 𝕌) {a r C p K : ℝ} (hr : 0 < r) (hp : p < 1)
    (hC : 0 ≤ C) (hp0 : 0 ≤ p) (hg : ∀ w ∈ 𝕌, ‖w - a‖ < r → |v w| ≤ C * w.im ^ (-p)) {E : Set ℝ}
    (hE : E.Countable)
    (hb : ∀ x : ℝ, x ∉ E → |x - a| < r → ∀ η > 0, ∀ᶠ w in 𝓝[𝕌] (x : ℂ), |v w| ≤ K + η) :
    ∃ ρ > 0, ∃ B : ℝ, ∀ w ∈ 𝕌, ‖w - a‖ < ρ → |v w| ≤ B := by
  -- a radius whose two real end points are not exceptional
  obtain ⟨ρ, hρE, hρ1, hρ2⟩ : ∃ ρ : ℝ, ρ ∉ (fun t => a + t) ⁻¹' E ∪ (fun t => a - t) ⁻¹' E ∧
      r / 4 < ρ ∧ ρ < r / 2 := by
    have hcount : ((fun t => a + t) ⁻¹' E ∪ (fun t => a - t) ⁻¹' E).Countable :=
      (hE.preimage (add_right_injective a)).union (hE.preimage fun x y h => sub_right_inj.1 h)
    obtain ⟨ρ, h1, h2⟩ := (hcount.dense_compl ℝ).inter_open_nonempty (Ioo (r/4) (r/2)) isOpen_Ioo
      (nonempty_Ioo.2 (by linarith))
    exact ⟨ρ, h2, h1.1, h1.2⟩
  have hρ0 : 0 < ρ := by linarith
  have hρr : ρ < r := by linarith
  -- the outer half circle
  obtain ⟨B₀, hB₀⟩ : ∃ B : ℝ, ∀ w ∈ sphere (a : ℂ) ρ ∩ {w : ℂ | 0 ≤ w.im}, ∀ᶠ z in 𝓝[𝕌] w, |v z| ≤ B := by
    have hS : IsCompact (sphere (a : ℂ) ρ ∩ {w : ℂ | 0 ≤ w.im}) :=
      (isCompact_sphere _ _).inter_right (isClosed_le continuous_const Complex.continuous_im)
    refine hS.induction_on (p := fun S => ∃ B : ℝ, ∀ w ∈ S, ∀ᶠ z in 𝓝[𝕌] w, |v z| ≤ B) ⟨0, by simp⟩
      (fun s t hst ⟨B, hB⟩ => ⟨B, fun w hw => hB w (hst hw)⟩) ?_ ?_
    · rintro s t ⟨B, hB⟩ ⟨B', hB'⟩
      refine ⟨max B B', fun w hw => ?_⟩
      rcases hw with hw | hw
      · exact (hB w hw).mono fun z hz => hz.trans (le_max_left _ _)
      · exact (hB' w hw).mono fun z hz => hz.trans (le_max_right _ _)
    · rintro w ⟨hw, hwim⟩
      have key : ∃ B : ℝ, ∀ᶠ z in 𝓝[𝕌] w, |v z| ≤ B := by
        rcases (show 0 ≤ w.im from hwim).lt_or_eq with h | h
        · have h1 := ((hv w h).1.continuousAt.abs).eventually (gt_mem_nhds (lt_add_one |v w|))
          exact ⟨_, (h1.mono fun z hz => le_of_lt hz).filter_mono nhdsWithin_le_nhds⟩
        · have e : w = (w.re : ℂ) := Complex.ext rfl (by simp [← h])
          have hd : |w.re - a| = ρ := by
            have h1 := mem_sphere_iff_norm.1 hw
            rw [e, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h1
            simpa using h1
          have hE' : w.re ∉ E := by
            intro hmem
            apply hρE
            rcases le_total 0 (w.re - a) with h0 | h0
            · rw [abs_of_nonneg h0] at hd
              left; show a + ρ ∈ E
              rwa [show a + ρ = w.re by linarith]
            · rw [abs_of_nonpos h0] at hd
              right; show a - ρ ∈ E
              rwa [show a - ρ = w.re by linarith]
          have h1 := hb w.re hE' (by rw [hd]; exact hρr) 1 one_pos
          rw [← e] at h1
          exact ⟨K + 1, h1⟩
      obtain ⟨B, hB⟩ := key
      obtain ⟨O, hO, hwO, hOB⟩ := mem_nhdsWithin.1 hB
      refine ⟨O, mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hwO), B, fun y hy => ?_⟩
      exact mem_nhdsWithin.2 ⟨O, hO, hy, hOB⟩
  set M := max B₀ K with hM
  refine ⟨ρ, hρ0, max M 0, fun w hw hwa => ?_⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hwim : 0 < w.im := hw
  -- the exceptional points and the radii of the discs
  obtain ⟨e, he⟩ := (hE.insert a).exists_eq_range (insert_nonempty a E)
  set c : ℕ → ℝ := fun n => ε * w.im * (1/2) ^ (n+1) with hc
  have hc0 : ∀ n, 0 < c n := fun n => mul_pos (mul_pos hε hwim) (by positivity)
  have hcs : HasSum c (ε * w.im) := by
    have h := (hasSum_geometric_two.mul_left (ε * w.im / 2))
    rw [show ε * w.im / 2 * 2 = ε * w.im by ring] at h
    refine h.congr_fun (fun n => ?_)
    simp only [hc, pow_succ]; ring
  have h1p : 0 < 1 - p := by linarith
  set δ : ℕ → ℝ := fun n => min (w.im / 2 * (1/2) ^ n) ((c n / (2 * C + 1)) ^ (1 - p)⁻¹) with hδ
  have hδ0 : ∀ n, 0 < δ n := fun n => by
    refine lt_min (by positivity) (Real.rpow_pos_of_pos (div_pos (hc0 n) (by linarith)) _)
  have hδw : ∀ n, δ n ≤ w.im / 2 := fun n => by
    refine (min_le_left _ _).trans (mul_le_of_le_one_right (by positivity) ?_)
    exact pow_le_one₀ (by norm_num) (by norm_num)
  have hδfin : ∀ η > 0, {n | η ≤ δ n}.Finite := by
    intro η hη
    have h : Tendsto (fun n : ℕ => w.im / 2 * (1/2 : ℝ) ^ n) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul
        (w.im / 2)
      rwa [mul_zero] at this
    have h2 := h.eventually_lt_const hη
    rw [← Nat.cofinite_eq_atTop, eventually_cofinite] at h2
    exact h2.subset fun n hn => not_lt.2 (le_trans hn (min_le_left _ _))
  set β : ℕ → ℝ := fun n => 2 * C * δ n ^ (1 - p) with hβ
  have hβ0 : ∀ n, 0 ≤ β n := fun n => mul_nonneg (by positivity) (Real.rpow_nonneg (hδ0 n).le _)
  have hβc : ∀ n, β n ≤ c n := fun n => by
    have h1 : δ n ^ (1 - p) ≤ c n / (2 * C + 1) := by
      have h2 := Real.rpow_le_rpow (hδ0 n).le (min_le_right _ _ : δ n ≤ _) h1p.le
      rwa [Real.rpow_inv_rpow (div_pos (hc0 n) (by linarith)).le h1p.ne'] at h2
    calc β n ≤ 2 * C * (c n / (2 * C + 1)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ (2 * C + 1) * (c n / (2 * C + 1)) :=
          mul_le_mul_of_nonneg_right (by linarith) (div_pos (hc0 n) (by linarith)).le
      _ = c n := by field_simp
  have hβs : Summable β := Summable.of_nonneg_of_le hβ0 hβc hcs.summable
  have hβsum : ∑' n, β n ≤ ε * w.im := hcs.tsum_eq ▸ hβs.tsum_le_tsum hβc hcs.summable
  -- the barriers
  set ζ : ℕ → ℂ → ℂ := fun n z => (z - e n) - (δ n : ℂ) ^ 2 / (z - e n) with hζ
  set f : ℕ → ℂ → ℂ := fun n z => (β n : ℂ) * (-(ζ n z)⁻¹) with hf
  have hne : ∀ (n : ℕ) (z : ℂ), 0 < z.im → z - e n ≠ 0 := by
    intro n z hz h
    rw [sub_eq_zero.1 h] at hz; simp at hz
  have hζim : ∀ (n : ℕ) (z : ℂ), 0 < z.im → (ζ n z).im = z.im * (1 + δ n ^ 2 / ‖z - e n‖ ^ 2) := by
    intro n z hz
    have hn : Complex.normSq (z - e n) = ‖z - e n‖ ^ 2 := Complex.normSq_eq_norm_sq _
    have h0 : ‖z - e n‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 (hne n z hz))
    simp only [hζ, Complex.sub_im, Complex.div_im, hn, ← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im,
      Complex.sub_re]
    field_simp
    ring
  have hζle : ∀ (n : ℕ) (z : ℂ), 0 < z.im → z.im ≤ (ζ n z).im := by
    intro n z hz
    rw [hζim n z hz]
    exact le_mul_of_one_le_right hz.le (le_add_of_nonneg_right (by positivity))
  have hζ0 : ∀ (n : ℕ) (z : ℂ), 0 < z.im → ζ n z ≠ 0 := by
    intro n z hz h
    have := hζle n z hz
    rw [h] at this; simp at this
    linarith
  have hfn : ∀ (n : ℕ) (z : ℂ), 0 < z.im → ‖f n z‖ ≤ β n / z.im := by
    intro n z hz
    rw [hf]
    simp only [norm_mul, norm_neg, norm_inv, Complex.norm_real, Real.norm_of_nonneg (hβ0 n)]
    rw [div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ (hβ0 n)
    exact inv_anti₀ hz ((hζle n z hz).trans (Complex.im_le_norm _))
  have hfim : ∀ (n : ℕ) (z : ℂ), 0 < z.im → 0 ≤ (f n z).im := by
    intro n z hz
    have h1 : (f n z).im = β n * ((ζ n z).im / Complex.normSq (ζ n z)) := by
      simp only [hf, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.neg_im,
        Complex.inv_im]
      ring
    rw [h1]
    exact mul_nonneg (hβ0 n) (div_nonneg (hz.le.trans (hζle n z hz)) (Complex.normSq_nonneg _))
  set Φ : ℂ → ℂ := fun z => ∑' n, f n z with hΦ
  have hfd : ∀ (n : ℕ) (z : ℂ), 0 < z.im → DifferentiableAt ℂ (f n) z := by
    intro n z hz
    have h1 : DifferentiableAt ℂ (ζ n) z :=
      (differentiableAt_id.sub_const _).sub
        ((differentiableAt_const _).div (differentiableAt_id.sub_const _) (hne n z hz))
    exact (h1.inv (hζ0 n z hz)).neg.const_mul _
  have hΦd : DifferentiableOn ℂ Φ 𝕌 := by
    intro z hz
    have hz0 : 0 < z.im := hz
    set V : Set ℂ := {y | z.im / 2 < y.im} with hV
    have hVo : IsOpen V := isOpen_lt continuous_const Complex.continuous_im
    have hzV : z ∈ V := by show z.im / 2 < z.im; linarith
    have h1 : DifferentiableOn ℂ Φ V := by
      refine Complex.differentiableOn_tsum_of_summable_norm (u := fun n => β n / (z.im / 2)) (hβs.div_const _)
        (fun n y hy => ?_) hVo (fun n y hy => ?_)
      · have hy0 : 0 < y.im := lt_trans (by positivity) hy
        exact (hfd n y hy0).differentiableWithinAt
      · have hy0 : 0 < y.im := lt_trans (by positivity) hy
        refine (hfn n y hy0).trans ?_
        exact div_le_div_of_nonneg_left (hβ0 n) (by positivity) (le_of_lt hy)
    exact (h1.differentiableAt (hVo.mem_nhds hzV)).differentiableWithinAt
  have hfs : ∀ z : ℂ, 0 < z.im → Summable (fun n => f n z) := fun z hz =>
    Summable.of_norm_bounded (hβs.div_const z.im) (fun n => hfn n z hz)
  have hΦim : ∀ z : ℂ, 0 < z.im → (Φ z).im = ∑' n, (f n z).im := fun z hz => Complex.im_tsum (hfs z hz)
  have hΦ0 : ∀ z : ℂ, 0 < z.im → 0 ≤ (Φ z).im := fun z hz => by
    rw [hΦim z hz]; exact tsum_nonneg fun n => hfim n z hz
  have hterm : ∀ (n : ℕ) (z : ℂ), 0 < z.im → (f n z).im ≤ (Φ z).im := fun n z hz => by
    rw [hΦim z hz]
    exact ((Complex.hasSum_im (hfs z hz).hasSum).summable).le_tsum n fun m _ => hfim m z hz
  have hΦa : ∀ z : ℂ, 0 < z.im → AnalyticAt ℂ Φ z := fun z hz =>
    hΦd.analyticAt (isOpen_U.mem_nhds hz)
  -- the domain without the discs
  set D : Set ℂ := ⋃ n, closedBall (e n : ℂ) (δ n) with hD
  set O : Set ℂ := 𝕌 ∩ ball (a : ℂ) ρ ∩ Dᶜ with hOdef
  have hO : IsOpen O := by
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨⟨hz, hza⟩, hzD⟩
    have hz0 : 0 < z.im := hz
    have h1 : ∀ᶠ y in 𝓝 z, ∀ n ∈ {n | z.im / 2 ≤ δ n}, y ∉ closedBall (e n : ℂ) (δ n) := by
      rw [eventually_all_finite (hδfin _ (by positivity))]
      intro n _
      exact isClosed_closedBall.isOpen_compl.mem_nhds fun h => hzD (mem_iUnion.2 ⟨n, h⟩)
    have h2 : ∀ᶠ y in 𝓝 z, z.im / 2 < y.im :=
      Complex.continuous_im.continuousAt.eventually_const_lt (by linarith)
    filter_upwards [h1, h2, (isOpen_U.inter isOpen_ball).mem_nhds ⟨hz, hza⟩] with y y1 y2 y3
    refine ⟨y3, fun hy => ?_⟩
    obtain ⟨n, hn⟩ := mem_iUnion.1 hy
    by_cases h : z.im / 2 ≤ δ n
    · exact y1 n h hn
    · have h3 : y.im ≤ δ n := by
        have h4 := Complex.abs_im_le_norm (y - e n)
        have h5 : |y.im| ≤ ‖y - e n‖ := by simpa using h4
        exact (le_abs_self _).trans (h5.trans (mem_closedBall_iff_norm.1 hn))
      linarith [not_le.1 h]
  have hOb : Bornology.IsBounded O := isBounded_ball.subset fun z hz => hz.1.2
  have hOmem : ∀ z ∈ O, 0 < z.im ∧ ‖z - a‖ < ρ ∧ ∀ n, δ n < ‖z - e n‖ := fun z hz =>
    ⟨hz.1.1, mem_ball_iff_norm.1 hz.1.2, fun n => lt_of_not_ge fun h =>
      hz.2 (mem_iUnion.2 ⟨n, mem_closedBall_iff_norm.2 h⟩)⟩
  have main : ∀ s : ℝ, |s| ≤ 1 → ∀ z ∈ O, s * v z - max M 0 - (Φ z).im ≤ 0 := by
    intro s hs
    have hsv : ∀ z, s * v z ≤ |v z| := fun z =>
      (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hs)
    refine N11_1FinMax.harm_max hO hOb (w := fun z => s * v z - max M 0 - (Φ z).im)
      (fun z hz => ?_) (fun q hq η hη => ?_)
    · have hz0 := (hOmem z hz).1
      exact (((hv z hz0).const_smul (c := s)).sub (harmonicAt_const _)).sub (hΦa z hz0).harmonicAt_im
    · rw [frontier, hO.interior_eq] at hq
      have hqc : q ∈ closure O := hq.1
      have hq0 : 0 ≤ q.im := by
        have h1 : closure O ⊆ {z : ℂ | 0 ≤ z.im} :=
          closure_minimal (fun z hz => (hOmem z hz).1.le) (isClosed_le continuous_const Complex.continuous_im)
        exact h1 hqc
      have hqρ : ‖q - a‖ ≤ ρ := by
        have h1 : closure O ⊆ closedBall (a : ℂ) ρ :=
          closure_minimal (fun z hz => ball_subset_closedBall hz.1.2) isClosed_closedBall
        exact mem_closedBall_iff_norm.1 (h1 hqc)
      have hqn : ∀ n, δ n ≤ ‖q - e n‖ := by
        intro n
        have h1 : closure O ⊆ {z : ℂ | δ n ≤ ‖z - e n‖} :=
          closure_minimal (fun z hz => ((hOmem z hz).2.2 n).le)
            (isClosed_le continuous_const (continuous_id.sub continuous_const).norm)
        exact h1 hqc
      have small : ∀ B : ℝ, B ≤ max M 0 → (∀ᶠ z in 𝓝[𝕌] q, |v z| ≤ B + η) →
          ∀ᶠ z in 𝓝[O] q, s * v z - max M 0 - (Φ z).im ≤ η := by
        intro B hB h1
        have h2 := nhdsWithin_mono q (fun z hz => hz.1.1 : O ⊆ 𝕌) h1
        filter_upwards [h2, self_mem_nhdsWithin] with z hz hzO
        have h3 := hΦ0 z (hOmem z hzO).1
        linarith [hsv z]
      rcases hq0.eq_or_lt with h0 | h0
      · have e' : q = (q.re : ℂ) := Complex.ext rfl (by simp [← h0])
        by_cases hx : q.re ∈ range e
        · obtain ⟨n, hn⟩ := hx
          have h1 := hqn n
          rw [e', ← hn, sub_self, norm_zero] at h1
          exact absurd h1 (not_le.2 (hδ0 n))
        · have hxE : q.re ∉ E := fun h => hx (he ▸ mem_insert_of_mem _ h)
          have hd : ‖q - a‖ = |q.re - a| := by
            conv_lhs => rw [e', ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
          have h1 := hb q.re hxE (by rw [← hd]; linarith) η hη
          rw [← e'] at h1
          exact small K ((le_max_right _ _).trans (le_max_left _ _)) h1
      · rcases hqρ.lt_or_eq with hlt | heq
        · have hqD : q ∈ D := by
            by_contra h
            exact hq.2 ⟨⟨h0, mem_ball_iff_norm.2 hlt⟩, h⟩
          obtain ⟨n, hn⟩ := mem_iUnion.1 hqD
          have heqδ : ‖q - e n‖ = δ n := le_antisymm (mem_closedBall_iff_norm.1 hn) (hqn n)
          have hζq : ζ n q = ((2 * q.im : ℝ) : ℂ) * Complex.I := by
            have h1 : (δ n : ℂ) ^ 2 = (q - e n) * (starRingEnd ℂ) (q - e n) := by
              rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, heqδ]; push_cast; ring
            simp only [hζ]
            rw [h1, mul_div_cancel_left₀ _ (hne n q h0), Complex.sub_conj]
            simp
          have hfq : (f n q).im = β n / (2 * q.im) := by
            have h1 : (-(((2 * q.im : ℝ) : ℂ) * Complex.I)⁻¹) = (((2 * q.im)⁻¹ : ℝ) : ℂ) * Complex.I := by
              rw [mul_inv, Complex.inv_I, Complex.ofReal_inv]; ring
            simp only [hf, hζq, h1]
            rw [← mul_assoc, ← Complex.ofReal_mul, Complex.mul_I_im, Complex.ofReal_re, div_eq_mul_inv]
          have hle : s * v q - max M 0 - (Φ q).im ≤ 0 := by
            have h1 : |v q| ≤ C * q.im ^ (-p) := hg q h0 (lt_trans hlt hρr)
            have h2 : q.im ≤ δ n := by
              have h4 := Complex.im_le_norm (q - e n)
              rw [← heqδ]; simpa using h4
            have h3 : q.im ^ (1 - p) ≤ δ n ^ (1 - p) := Real.rpow_le_rpow h0.le h2 h1p.le
            have h4 : q.im ^ (-p) = q.im ^ (1 - p) / q.im := by
              rw [show -p = (1 - p) - 1 by ring, Real.rpow_sub h0, Real.rpow_one]
            have h5 : C * q.im ^ (-p) ≤ β n / (2 * q.im) := by
              rw [h4]
              have h6 : β n / (2 * q.im) = C * (δ n ^ (1 - p) / q.im) := by
                simp only [hβ]; field_simp
              rw [h6]
              exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h3 h0.le) hC
            have h7 := hterm n q h0
            rw [hfq] at h7
            linarith [hsv q, le_max_right M 0]
          have hDc : ContinuousAt (fun z => s * v z - max M 0 - (Φ z).im) q :=
            ((continuousAt_const.mul (hv q h0).1.continuousAt).sub continuousAt_const).sub
              (Complex.continuous_im.continuousAt.comp (hΦa q h0).continuousAt)
          exact (hDc.eventually (ge_mem_nhds (lt_of_le_of_lt hle hη))).filter_mono nhdsWithin_le_nhds
        · have h1 := hB₀ q ⟨mem_sphere_iff_norm.2 heq, h0.le⟩
          exact small B₀ ((le_max_left _ _).trans (le_max_left _ _))
            (h1.mono fun z hz => hz.trans (by linarith))
  have hwO : w ∈ O := by
    refine ⟨⟨hw, mem_ball_iff_norm.2 hwa⟩, fun h1 => ?_⟩
    obtain ⟨n, hn⟩ := mem_iUnion.1 h1
    have h2 : w.im ≤ δ n := by
      have h4 := Complex.abs_im_le_norm (w - e n)
      have h5 : |w.im| ≤ ‖w - e n‖ := by simpa using h4
      exact (le_abs_self _).trans (h5.trans (mem_closedBall_iff_norm.1 hn))
    linarith [hδw n]
  have hΦw : (Φ w).im ≤ ε := by
    have h1 : ‖Φ w‖ ≤ (∑' n, β n) / w.im := by
      rw [← tsum_div_const]
      exact tsum_of_norm_bounded (hβs.div_const w.im).hasSum (fun n => hfn n w hwim)
    refine (Complex.im_le_norm _).trans (h1.trans ?_)
    rw [div_le_iff₀ hwim]
    exact hβsum
  have h1 := main 1 (by simp) w hwO
  have h2 := main (-1) (by simp) w hwO
  rw [abs_le]
  constructor <;> linarith

/-- **A harmonic function bounded at all but countably many boundary points is bounded.** -/
theorem bdd_of_boundary_countable {u : ℂ → ℝ} (hu : HarmonicOnNhd u 𝕌) {C p K : ℝ} (hC : 0 ≤ C) (hp0 : 0 ≤ p) (hp : p < 1)
    (hg : ∀ w ∈ 𝕌, |u w| ≤ C * (w.im / (1 + ‖w‖ ^ 2)) ^ (-p)) {E : Set ℝ} (hE : E.Countable)
    (hb : ∀ x : ℝ, x ∉ E → ∀ η > 0, ∀ᶠ w in 𝓝[𝕌] (x : ℂ), |u w| ≤ K + η) :
    ∃ B : ℝ, ∀ w ∈ 𝕌, |u w| ≤ B := by
  have hgr : ∀ (v : ℂ → ℝ), (∀ w ∈ 𝕌, |v w| ≤ C * (w.im / (1 + ‖w‖ ^ 2)) ^ (-p)) → ∀ (a r : ℝ), 0 < r →
      ∀ w ∈ 𝕌, ‖w - a‖ < r → |v w| ≤ C * (1 + (|a| + r) ^ 2) ^ p * w.im ^ (-p) := by
    intro v hv a r hr w hw hwa
    have hwim : 0 < w.im := hw
    have hn : ‖w‖ ≤ |a| + r := by
      have h1 := norm_le_norm_add_norm_sub' w (a : ℂ)
      rw [Complex.norm_real, Real.norm_eq_abs] at h1
      linarith
    refine (hv w hw).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC
    rw [Real.div_rpow hwim.le (by positivity), Real.rpow_neg (by positivity : (0:ℝ) ≤ 1 + ‖w‖ ^ 2), div_inv_eq_mul,
      mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hwim.le _)
    exact Real.rpow_le_rpow (by positivity) (by nlinarith [norm_nonneg w, abs_nonneg a]) hp0
  -- near a real point
  have hloc : ∀ (v : ℂ → ℝ) (F : Set ℝ), HarmonicOnNhd v 𝕌 →
      (∀ w ∈ 𝕌, |v w| ≤ C * (w.im / (1 + ‖w‖ ^ 2)) ^ (-p)) → F.Countable →
      (∀ x : ℝ, x ∉ F → ∀ η > 0, ∀ᶠ w in 𝓝[𝕌] (x : ℂ), |v w| ≤ K + η) →
      ∀ a : ℝ, ∃ r > 0, ∃ B : ℝ, ∀ w ∈ 𝕌, ‖w - a‖ < r → |v w| ≤ B := by
    intro v F hv hvg hF hvb a
    obtain ⟨ρ, hρ, B, hB⟩ := bdd_near_countable (K := K) hv (a := a) one_pos hp
      (C := C * (1 + (|a| + 1) ^ 2) ^ p) (by positivity) hp0 (hgr v hvg a 1 one_pos) hF fun x hx _ => hvb x hx
    exact ⟨ρ, hρ, B, hB⟩
  -- the chart at infinity
  set v : ℂ → ℝ := fun w => u (-w⁻¹) with hv
  have hinv : ∀ w ∈ 𝕌, -w⁻¹ ∈ 𝕌 := fun w hw => by
    have hwim : 0 < w.im := hw
    have h0 : w ≠ 0 := fun h => by rw [h] at hwim; simp at hwim
    show 0 < (-w⁻¹).im
    rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
    exact div_pos hwim (Complex.normSq_pos.2 h0)
  have hvh : HarmonicOnNhd v 𝕌 := fun w hw => by
    have hwim : 0 < w.im := hw
    have h0 : w ≠ 0 := fun h => by rw [h] at hwim; simp at hwim
    have h1 : AnalyticAt ℂ (fun w : ℂ => -w⁻¹) w := (analyticAt_id.inv h0).neg
    exact N4_1.harmonicAt_comp (m := u) (f := fun w : ℂ => -w⁻¹) (hu _ (hinv w hw)) h1
  have hvg : ∀ w ∈ 𝕌, |v w| ≤ C * (w.im / (1 + ‖w‖ ^ 2)) ^ (-p) := fun w hw => by
    have hwim : 0 < w.im := hw
    have h0 : w ≠ 0 := fun h => by rw [h] at hwim; simp at hwim
    have h1 : (-w⁻¹).im / (1 + ‖-w⁻¹‖ ^ 2) = w.im / (1 + ‖w‖ ^ 2) := by
      have hn : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 h0)
      simp only [Complex.neg_im, Complex.inv_im, norm_neg, norm_inv, Complex.normSq_eq_norm_sq,
        inv_pow, neg_div, neg_neg]
      field_simp
      try ring
    have h2 := hg _ (hinv w hw)
    rwa [h1] at h2
  set F : Set ℝ := {0} ∪ (fun x : ℝ => -x⁻¹) '' E with hFdef
  have hF : F.Countable := (countable_singleton _).union (hE.image _)
  have hvb : ∀ x : ℝ, x ∉ F → ∀ η > 0, ∀ᶠ w in 𝓝[𝕌] (x : ℂ), |v w| ≤ K + η := by
    intro x hx η hη
    have hx0 : x ≠ 0 := fun h => hx (Or.inl h)
    have hxE : -x⁻¹ ∉ E := fun h => hx (Or.inr ⟨_, h, by simp⟩)
    have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx0
    have h1 : Tendsto (fun w : ℂ => -w⁻¹) (𝓝[𝕌] (x : ℂ)) (𝓝[𝕌] ((-x⁻¹ : ℝ) : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h2 : ContinuousAt (fun w : ℂ => -w⁻¹) (x : ℂ) := (continuousAt_inv₀ hxC).neg
        have h3 : -(x : ℂ)⁻¹ = ((-x⁻¹ : ℝ) : ℂ) := by push_cast; ring
        rw [← h3]
        exact h2.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with w hw using hinv w hw
    exact h1.eventually (hb _ hxE η hη)
  -- near infinity
  obtain ⟨r, hr, B₁, hB₁⟩ := hloc v F hvh hvg hF hvb 0
  have hfar : ∀ w ∈ 𝕌, r⁻¹ < ‖w‖ → |u w| ≤ B₁ := by
    intro w hw hwr
    have h1 := hB₁ _ (hinv w hw) (by
      rw [Complex.ofReal_zero, sub_zero, norm_neg, norm_inv]
      exact inv_lt_of_inv_lt₀ hr hwr)
    have h2 : -(-w⁻¹)⁻¹ = w := by rw [inv_neg, inv_inv, neg_neg]
    simpa only [hv, h2] using h1
  -- the rest is compact
  have hS : IsCompact ({w : ℂ | 0 ≤ w.im} ∩ closedBall 0 r⁻¹) :=
    (isCompact_closedBall _ _).inter_left (isClosed_le continuous_const Complex.continuous_im)
  obtain ⟨B₂, hB₂⟩ : ∃ B : ℝ, ∀ w ∈ ({w : ℂ | 0 ≤ w.im} ∩ closedBall 0 r⁻¹) ∩ 𝕌, |u w| ≤ B := by
    refine hS.induction_on (p := fun S => ∃ B : ℝ, ∀ w ∈ S ∩ 𝕌, |u w| ≤ B) ⟨0, by simp⟩
      (fun s t hst ⟨B, hB⟩ => ⟨B, fun w hw => hB w ⟨hst hw.1, hw.2⟩⟩) ?_ ?_
    · rintro s t ⟨B, hB⟩ ⟨B', hB'⟩
      refine ⟨max B B', fun w hw => ?_⟩
      rcases hw.1 with h | h
      · exact (hB w ⟨h, hw.2⟩).trans (le_max_left _ _)
      · exact (hB' w ⟨h, hw.2⟩).trans (le_max_right _ _)
    · rintro w ⟨hw1, -⟩
      have key : ∃ B : ℝ, ∀ᶠ z in 𝓝[𝕌] w, |u z| ≤ B := by
        rcases (show 0 ≤ w.im from hw1).lt_or_eq with h | h
        · have h1 := ((hu w h).1.continuousAt.abs).eventually (gt_mem_nhds (lt_add_one |u w|))
          exact ⟨_, (h1.mono fun z hz => le_of_lt hz).filter_mono nhdsWithin_le_nhds⟩
        · have e : w = (w.re : ℂ) := Complex.ext rfl (by simp [← h])
          obtain ⟨s, hs, B, hB⟩ := hloc u E hu hg hE hb w.re
          refine ⟨B, ?_⟩
          have h1 : ball w s ∈ 𝓝[𝕌] w := mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hs)
          filter_upwards [h1, self_mem_nhdsWithin] with z hz hzU
          refine hB z hzU ?_
          rw [← e]
          exact mem_ball_iff_norm.1 hz
      obtain ⟨B, hB⟩ := key
      obtain ⟨O, hO, hwO, hOB⟩ := mem_nhdsWithin.1 hB
      exact ⟨O, mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hwO), B, fun y hy => hOB hy⟩
  refine ⟨max B₁ B₂, fun w hw => ?_⟩
  rcases le_or_gt ‖w‖ r⁻¹ with h | h
  · exact (hB₂ w ⟨⟨le_of_lt (show 0 < w.im from hw), mem_closedBall_zero_iff.2 h⟩, hw⟩).trans (le_max_right _ _)
  · exact (hfar w hw h).trans (le_max_left _ _)

end IGBlueprint.Lib.G19

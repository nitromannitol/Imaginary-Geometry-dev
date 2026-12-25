import MoT.S08GA

/-!
# Piece 8g, part E: the free end

A conformal map `f` of the strip into the disk whose values on both edges beyond `x = 0` are on the circle, and which tends to the point
`V` of the circle at `+∞`, extends conformally across `+∞` in the coordinate `e^{-z}` (Schwarz reflection), and covers a relative
neighbourhood of `V` by the right half-strip.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open IGBlueprint hiding H
open scoped Real ComplexConjugate

namespace MoT.S08G
open Anc8
open QuantumZipper (H Hbar)

/-- From the upper half of the punctured disk to the strip, `w = -e^{-z}`. -/
def zz (w : ℂ) : ℂ := π * Complex.I - Complex.log w

theorem zz_im (w : ℂ) : (zz w).im = π - Complex.arg w := by simp [zz, Complex.log_im]
theorem zz_re (w : ℂ) : (zz w).re = -Real.log ‖w‖ := by simp [zz, Complex.log_re]

theorem zz_mem {w : ℂ} (hw : 0 < w.im) : zz w ∈ S := by
  have := mem_S.1 (log_mem_S hw)
  rw [Complex.log_im] at this
  rw [mem_S, zz_im]; constructor <;> linarith [this.1, this.2]

theorem exp_zz {w : ℂ} (hw : w ≠ 0) : Complex.exp (-zz w) = -w := by
  rw [zz, neg_sub, Complex.exp_sub, Complex.exp_log hw, Complex.exp_pi_mul_I, div_neg, div_one]

theorem zz_exp {z : ℂ} (hz : z ∈ S) : zz (-Complex.exp (-z)) = z ∧ 0 < (-Complex.exp (-z)).im := by
  have h1 : -Complex.exp (-z) = Complex.exp (π * Complex.I - z) := by
    rw [sub_eq_add_neg, Complex.exp_add, Complex.exp_pi_mul_I, neg_one_mul]
  have h2 : (π * Complex.I - z) ∈ S := by
    rw [mem_S]; have := mem_S.1 hz; simp; exact ⟨this.2, this.1⟩
  rw [h1]
  exact ⟨by rw [zz, log_exp_Sb (S_sub h2)]; ring, exp_mem_H h2⟩

/-- The logarithm is continuous on the closed upper half-plane without zero. -/
theorem log_cont {w : ℂ} (h0 : w ≠ 0) (_hw : 0 ≤ w.im) : ContinuousWithinAt Complex.log {z | 0 ≤ z.im} w := by
  by_cases h : w ∈ Complex.slitPlane
  · exact (continuousAt_clog h).continuousWithinAt
  · rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at h
    refine Complex.continuousWithinAt_log_of_re_neg_of_im_zero (lt_of_le_of_ne h.1 fun h1 => h0 (Complex.ext h1 h.2)) h.2

section End
variable {f : ℂ → ℂ} {V : ℂ} (hd : DifferentiableOn ℂ f S) (hi : InjOn f S) (hm : MapsTo f S D) (hV : ‖V‖ = 1)
  (h0 : ∀ x : ℝ, 0 < x → ∃ ζ ∈ circle, Tendsto f (edge x 0) (𝓝 ζ)) (h1 : ∀ x : ℝ, 0 < x → ∃ ζ ∈ circle, Tendsto f (edge x π) (𝓝 ζ))
  (hp : Tendsto f endPos (𝓝 V))

/-- The Cayley map of the disk with `V ↦ 0`, and its inverse. -/
def cay (V y : ℂ) : ℂ := Complex.I * (V - y) / (V + y)
def yac (V u : ℂ) : ℂ := V * (Complex.I - u) / (Complex.I + u)

include hV in
theorem cay_im {y : ℂ} (hy : V + y ≠ 0) : (cay V y).im = (1 - ‖y‖ ^ 2) / Complex.normSq (V + y) := by
  have hn := (Complex.normSq_pos.2 hy).ne'
  have hv : V.re * V.re + V.im * V.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hV, one_pow]
  rw [cay, Complex.div_im, Complex.sq_norm, Complex.normSq_apply y]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
  field_simp
  linear_combination hv

include hV in
theorem yac_cay {y : ℂ} (hy : V + y ≠ 0) : yac V (cay V y) = y := by
  have hV0 : V ≠ 0 := fun h => by simp [h] at hV
  have e1 : Complex.I + cay V y = 2 * Complex.I * V / (V + y) := by rw [cay]; field_simp; ring
  have e2 : Complex.I - cay V y = 2 * Complex.I * y / (V + y) := by rw [cay]; field_simp; ring
  rw [yac, e1, e2]
  have := Complex.I_ne_zero
  field_simp

include hd hi hm hV h0 h1 hp

theorem free_end : (∃ ε > 0, ball V ε ∩ D ⊆ f '' {z ∈ S | 0 < z.re}) ∧
    ∃ ε > 0, ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 ε) ∧ InjOn g (ball 0 ε) ∧ g 0 = V ∧
      ∀ z ∈ S, Complex.exp (-z) ∈ ball 0 ε → f z = g (Complex.exp (-z)) := by
  have hV0 : V ≠ 0 := fun h => by simp [h] at hV
  set A : Set ℂ := H ∩ ball 0 1 with hA
  set B : Set ℂ := Hbar ∩ ball 0 1 with hB
  set k : ℂ → ℂ := fun w => f (zz w) with hk
  have hA0 : ∀ w ∈ A, w ≠ 0 := fun w hw h => by
    have := hw.1; rw [h] at this; exact lt_irrefl _ (show (0 : ℝ) < (0 : ℂ).im from this)
  have hAo : IsOpen A := QuantumZipper.isOpen_H.inter isOpen_ball
  have hzd : ∀ w, 0 < w.im → DifferentiableAt ℂ zz w := fun w hw =>
    (differentiableAt_const _).sub (Complex.differentiableAt_log (Or.inr hw.ne'))
  have hkd : DifferentiableOn ℂ k A := fun w hw =>
    ((hd.differentiableAt (isOpen_S.mem_nhds (zz_mem hw.1))).comp w (hzd w hw.1)).differentiableWithinAt
  have hAcl : B ⊆ closure A := by
    rintro w ⟨hw, hw1⟩
    have h2 : Tendsto (fun t : ℝ => w + t * Complex.I) (𝓝[>] 0) (𝓝 w) := by
      have : Continuous fun t : ℝ => w + t * Complex.I := by fun_prop
      simpa using (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    refine mem_closure_of_tendsto h2 ?_
    filter_upwards [self_mem_nhdsWithin, h2.eventually (isOpen_ball.mem_nhds hw1)] with t ht h3
    refine ⟨show 0 < (w + t * Complex.I).im from ?_, h3⟩
    simp; exact add_pos_of_nonneg_of_pos hw ht
  -- the limits at the closed half-disk
  have hlim : ∀ w ∈ B, w.im = 0 → w ≠ 0 → ∃ y ∈ circle, Tendsto k (𝓝[A] w) (𝓝 y) := by
    intro w hw him hw0
    have hn : 0 < -Real.log ‖w‖ := neg_pos.2 (Real.log_neg (norm_pos_iff.2 hw0) (mem_ball_zero_iff.1 hw.2))
    have h2 : Tendsto zz (𝓝[A] w) (𝓝[S] zz w) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, by filter_upwards [self_mem_nhdsWithin] with v hv using zz_mem hv.1⟩
      exact (((log_cont hw0 hw.1).mono fun v hv => (show 0 ≤ v.im from le_of_lt hv.1)).tendsto.const_sub _)
    have h3 : zz w = ((-Real.log ‖w‖ : ℝ) : ℂ) + ((zz w).im : ℝ) * Complex.I := by rw [← zz_re]; exact (Complex.re_add_im _).symm
    have h4 : w = (w.re : ℂ) := Complex.ext rfl (by simpa using him)
    rcases lt_or_gt_of_ne (show w.re ≠ 0 from fun h => hw0 (Complex.ext h him)) with h5 | h5
    · have h6 : (zz w).im = 0 := by rw [zz_im, h4, Complex.arg_ofReal_of_neg h5, sub_self]
      obtain ⟨y, hy, h7⟩ := h0 _ hn
      rw [h3, h6] at h2
      exact ⟨y, hy, h7.comp h2⟩
    · have h6 : (zz w).im = π := by rw [zz_im, h4, Complex.arg_ofReal_of_nonneg h5.le, sub_zero]
      obtain ⟨y, hy, h7⟩ := h1 _ hn
      rw [h3, h6] at h2
      exact ⟨y, hy, h7.comp h2⟩
  have hlim0 : Tendsto k (𝓝[A] 0) (𝓝 V) := by
    refine hp.comp (tendsto_endPos.2 ⟨?_, by filter_upwards [self_mem_nhdsWithin] with v hv using zz_mem hv.1⟩)
    simp only [zz_re]
    refine tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩))
    · have := (continuous_norm (E := ℂ)).tendsto 0
      rw [norm_zero] at this; exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with v hv using norm_pos_iff.2 (hA0 v hv)
  set K := extendFrom A k with hK
  have hKA : ∀ w ∈ A, K w = k w := fun w hw =>
    extendFrom_eq (subset_closure hw) (hkd.continuousOn w hw)
  have hKc : ContinuousOn K B := by
    refine continuousOn_extendFrom hAcl fun w hw => ?_
    by_cases hw0 : w = 0
    · exact ⟨V, hw0 ▸ hlim0⟩
    by_cases him : w.im = 0
    · obtain ⟨y, -, h⟩ := hlim w hw him hw0; exact ⟨y, h⟩
    · exact ⟨_, hkd.continuousOn w ⟨lt_of_le_of_ne hw.1 (Ne.symm him), hw.2⟩⟩
  have h0B : (0 : ℂ) ∈ B := ⟨le_refl (0 : ℝ), mem_ball_self one_pos⟩
  have hK0 : K 0 = V := extendFrom_eq (hAcl h0B) hlim0
  have hKr : ∀ w ∈ B, w.im = 0 → ‖K w‖ = 1 := fun w hw him => by
    by_cases hw0 : w = 0
    · rw [hw0, hK0, hV]
    · obtain ⟨y, hy, h⟩ := hlim w hw him hw0
      rw [hK, extendFrom_eq (hAcl hw) h]; exact mem_sphere_zero_iff_norm.1 hy
  -- a small radius on which the Cayley map is defined
  obtain ⟨r, hr, hr1, hrV⟩ : ∃ r > 0, r ≤ 1 ∧ ∀ w ∈ Hbar ∩ ball (0 : ℂ) r, V + K w ≠ 0 := by
    have h2 := hKc 0 h0B
    rw [ContinuousWithinAt, hK0] at h2
    obtain ⟨r, hr, h3⟩ := Metric.mem_nhdsWithin_iff.1 (h2 (ball_mem_nhds V one_pos))
    refine ⟨min r 1, lt_min hr one_pos, min_le_right _ _, fun w hw h => ?_⟩
    have h4 := h3 ⟨ball_subset_ball (min_le_left _ _) hw.2, hw.1, ball_subset_ball (min_le_right _ _) hw.2⟩
    rw [mem_preimage, mem_ball, dist_eq_norm, eq_neg_of_add_eq_zero_right h] at h4
    have h5 : ‖-V - V‖ = 2 := by rw [show -V - V = -(2 * V) by ring, norm_neg, norm_mul, hV]; simp
    linarith
  have hrA : H ∩ ball 0 r ⊆ A := inter_subset_inter_right _ (ball_subset_ball hr1)
  have hrB : Hbar ∩ ball 0 r ⊆ B := inter_subset_inter_right _ (ball_subset_ball hr1)
  have hHb : ∀ w ∈ H, w ∈ Hbar := fun w hw => (show (0:ℝ) < w.im from hw).le
  have hcd : ∀ y, V + y ≠ 0 → DifferentiableAt ℂ (cay V) y := fun y hy => by
    unfold cay
    exact ((differentiableAt_const _).mul ((differentiableAt_const _).sub differentiableAt_id)).div
      ((differentiableAt_const _).add differentiableAt_id) hy
  obtain ⟨G, hGd, hGe, hGs⟩ := QuantumZipper.CA.exists_reflection_extension (g := fun w => cay V (K w)) (x := 0) (r := r)
    (by
      intro w hw
      have hw' : w ∈ H ∩ ball (0 : ℂ) r := by simpa using hw
      have h2 : DifferentiableAt ℂ K w := by
        refine (hkd.differentiableAt (hAo.mem_nhds (hrA hw'))).congr_of_eventuallyEq ?_
        filter_upwards [hAo.mem_nhds (hrA hw')] with u hu using hKA u hu
      exact ((hcd _ (hrV w ⟨hHb w hw'.1, hw'.2⟩)).comp w h2).differentiableWithinAt)
    (by
      intro w hw
      have hw' : w ∈ Hbar ∩ ball (0 : ℂ) r := by simpa using hw
      refine (hcd _ (hrV w hw')).continuousAt.comp_continuousWithinAt ((hKc w (hrB hw')).mono ?_)
      simpa using hrB)
    (by
      intro w hw him
      have hw' : w ∈ Hbar ∩ ball (0 : ℂ) r := ⟨him.ge, by simpa using hw⟩
      show (cay V (K w)).im = 0
      rw [cay_im hV (hrV w hw'), hKr w (hrB hw') him]; simp)
  simp only [Complex.ofReal_zero] at hGd hGe hGs
  have hGA : ∀ w ∈ H ∩ ball (0 : ℂ) r, G w = cay V (f (zz w)) ∧ V + f (zz w) ≠ 0 := fun w hw => by
    have h3 : w ∈ Hbar ∩ ball (0 : ℂ) r := ⟨hHb w hw.1, hw.2⟩
    have h2 := hGe h3
    have h4 := hrV w h3
    simp only at h2
    rw [hKA w (hrA hw)] at h2 h4; exact ⟨h2, h4⟩
  have hup : ∀ w ∈ H ∩ ball (0 : ℂ) r, 0 < (G w).im := fun w hw => by
    obtain ⟨h2, h3⟩ := hGA w hw
    have h4 := mem_ball_zero_iff.1 (hm (zz_mem hw.1))
    rw [h2, cay_im hV h3]
    refine div_pos ?_ (Complex.normSq_pos.2 h3)
    have := pow_lt_one₀ (norm_nonneg _) h4 two_ne_zero
    linarith
  have hconj : ∀ w ∈ ball (0 : ℂ) r, conj w ∈ ball (0 : ℂ) r := fun w hw => by
    rw [mem_ball_zero_iff, RCLike.norm_conj]; exact mem_ball_zero_iff.1 hw
  have hre : ∀ w ∈ ball (0 : ℂ) r, w.im = 0 → (G w).im = 0 := fun w hw him => by
    have h2 := hGs w hw
    rw [Complex.conj_eq_iff_im.2 him] at h2
    exact Complex.conj_eq_iff_im.1 h2.symm
  have hdown : ∀ w ∈ ball (0 : ℂ) r, w.im < 0 → (G w).im < 0 := fun w hw him => by
    have h2 := hup (conj w) ⟨show 0 < (conj w).im by simpa using him, hconj w hw⟩
    rw [hGs w hw] at h2; simpa using h2
  have hsgn : ∀ w ∈ ball (0 : ℂ) r, 0 < (G w).im → w ∈ H ∩ ball (0 : ℂ) r := fun w hw h => by
    refine ⟨?_, hw⟩
    by_contra! h2
    rcases (show w.im ≤ 0 from not_lt.1 h2).eq_or_lt with h3 | h3
    · exact h.ne' (hre w hw h3)
    · exact absurd h (not_lt.2 (hdown w hw h3).le)
  have hinjH : InjOn G (H ∩ ball 0 r) := fun w hw w' hw' h => by
    obtain ⟨h2, h3⟩ := hGA w hw
    obtain ⟨h2', h3'⟩ := hGA w' hw'
    rw [h2, h2'] at h
    have h4 := congrArg (yac V) h
    rw [yac_cay hV h3, yac_cay hV h3'] at h4
    have h5 := congrArg (fun z => -Complex.exp (-z)) (hi (zz_mem hw.1) (zz_mem hw'.1) h4)
    simpa [exp_zz (hA0 w (hrA hw)), exp_zz (hA0 w' (hrA hw'))] using h5
  have hGan : AnalyticOnNhd ℂ G (ball 0 r) := hGd.analyticOnNhd isOpen_ball
  have hopen : ∀ s ⊆ ball (0 : ℂ) r, IsOpen s → IsOpen (G '' s) := by
    refine (hGan.is_constant_or_isOpen (convex_ball _ _).isPreconnected).resolve_left ?_
    rintro ⟨c, hc⟩
    have m1 : ((r / 2 : ℝ) : ℂ) * Complex.I ∈ H ∩ ball (0 : ℂ) r :=
      ⟨show 0 < (((r / 2 : ℝ) : ℂ) * Complex.I).im by simpa using hr, by
        rw [mem_ball_zero_iff]; simp [abs_of_pos hr]; linarith⟩
    have m2 : ((r / 3 : ℝ) : ℂ) * Complex.I ∈ H ∩ ball (0 : ℂ) r :=
      ⟨show 0 < (((r / 3 : ℝ) : ℂ) * Complex.I).im by simpa using hr, by
        rw [mem_ball_zero_iff]; simp [abs_of_pos hr]; linarith⟩
    have h2 := congrArg Complex.im (hinjH m1 m2 ((hc _ m1.2).trans (hc _ m2.2).symm))
    simp at h2; linarith
  have hinj : InjOn G (ball 0 r) := by
    intro w hw w' hw' h
    rcases lt_trichotomy (G w).im 0 with h2 | h2 | h2
    · have h3 : 0 < (G (conj w)).im := by rw [hGs w hw]; simpa using h2
      have h4 : 0 < (G (conj w')).im := by rw [hGs w' hw', ← h]; simpa using h2
      have h5 := hinjH (hsgn _ (hconj w hw) h3) (hsgn _ (hconj w' hw') h4) (by rw [hGs w hw, hGs w' hw', h])
      exact (starRingEnd ℂ).injective h5
    · by_contra hne
      obtain ⟨U, U', hU, hU', hwU, hwU', hdis⟩ := t2_separation hne
      have o1 := hopen (U ∩ ball 0 r) inter_subset_right (hU.inter isOpen_ball)
      have o2 := hopen (U' ∩ ball 0 r) inter_subset_right (hU'.inter isOpen_ball)
      have h3 : Tendsto (fun t : ℝ => G w + t * Complex.I) (𝓝[>] 0) (𝓝 (G w)) := by
        have : Continuous fun t : ℝ => G w + t * Complex.I := by fun_prop
        simpa using (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      obtain ⟨t, ⟨⟨p, hp1, hp2⟩, q, hq1, hq2⟩, ht⟩ := ((h3.eventually (o1.mem_nhds ⟨w, ⟨hwU, hw⟩, rfl⟩)).and
        (h3.eventually (o2.mem_nhds ⟨w', ⟨hwU', hw'⟩, h.symm⟩)) |>.and self_mem_nhdsWithin).exists
      have h4 : 0 < (G w + t * Complex.I).im := by simpa [h2] using ht
      have h5 := hinjH (hsgn p hp1.2 (hp2 ▸ h4)) (hsgn q hq1.2 (hq2 ▸ h4)) (hp2.trans hq2.symm)
      exact disjoint_left.1 hdis hp1.1 (h5 ▸ hq1.1)
    · exact hinjH (hsgn w hw h2) (hsgn w' hw' (h ▸ h2)) h
  have hG0 : G 0 = 0 := by
    have h2 := hGe (show (0 : ℂ) ∈ Hbar ∩ ball 0 r from ⟨le_refl (0 : ℝ), mem_ball_self hr⟩)
    simp only [hK0] at h2
    rw [h2, cay, sub_self, mul_zero, zero_div]
  -- the inverse Cayley map
  obtain ⟨δ, hδ, hδr, hδG⟩ : ∃ δ > 0, δ ≤ r ∧ ∀ w ∈ ball (0 : ℂ) δ, Complex.I + G w ≠ 0 := by
    have h2 := (hGd.continuousOn.continuousAt (ball_mem_nhds 0 hr)).tendsto
    rw [hG0] at h2
    obtain ⟨δ, hδ, h3⟩ := Metric.mem_nhds_iff.1 (h2 (ball_mem_nhds 0 one_pos))
    refine ⟨min δ r, lt_min hδ hr, min_le_right _ _, fun w hw h => ?_⟩
    have h4 := mem_ball_zero_iff.1 (h3 (ball_subset_ball (min_le_left _ _) hw))
    rw [eq_neg_of_add_eq_zero_right h, norm_neg, Complex.norm_I] at h4; exact lt_irrefl _ h4
  set g : ℂ → ℂ := fun ζ => yac V (G (-ζ)) with hg
  have hneg : ∀ {ε : ℝ} {ζ : ℂ}, ζ ∈ ball (0 : ℂ) ε → -ζ ∈ ball (0 : ℂ) ε := fun h => by simpa using h
  have hgd : DifferentiableOn ℂ g (ball 0 δ) := by
    have h2 : DifferentiableOn ℂ (fun ζ => G (-ζ)) (ball 0 δ) :=
      hGd.comp differentiable_neg.differentiableOn fun ζ hζ => ball_subset_ball hδr (hneg hζ)
    exact ((differentiableOn_const V).mul ((differentiableOn_const _).sub h2)).div ((differentiableOn_const _).add h2)
      fun ζ hζ => hδG _ (hneg hζ)
  have hyi : ∀ u u' : ℂ, Complex.I + u ≠ 0 → Complex.I + u' ≠ 0 → yac V u = yac V u' → u = u' := fun u u' hu hu' h => by
    rw [yac, yac, div_eq_div_iff hu hu'] at h
    have h2 : V * (2 * Complex.I) * (u' - u) = 0 := by linear_combination h
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact absurd h3 (mul_ne_zero hV0 (mul_ne_zero two_ne_zero Complex.I_ne_zero))
    · exact (sub_eq_zero.1 h3).symm
  have hgi : InjOn g (ball 0 δ) := fun ζ hζ ζ' hζ' h =>
    neg_injective (hinj (ball_subset_ball hδr (hneg hζ)) (ball_subset_ball hδr (hneg hζ')) (hyi _ _ (hδG _ (hneg hζ)) (hδG _ (hneg hζ')) h))
  have hg0 : g 0 = V := by simp [hg, hG0, yac]
  have hval : ∀ w ∈ H ∩ ball (0 : ℂ) r, yac V (G w) = f (zz w) := fun w hw => by
    obtain ⟨h2, h3⟩ := hGA w hw; rw [h2, yac_cay hV h3]
  refine ⟨?_, δ, hδ, g, hgd, hgi, hg0, fun z hz hzb => ?_⟩
  · have o1 : IsOpen (g '' ball 0 δ) := by
      have h2 := (hgd.analyticOnNhd isOpen_ball).is_constant_or_isOpen (convex_ball _ _).isPreconnected
      refine h2.resolve_left (fun ⟨c, hc⟩ => ?_) _ Subset.rfl isOpen_ball
      have m1 : ((δ / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) δ := by rw [mem_ball_zero_iff]; simp [abs_of_pos hδ]; linarith
      have h3 := hgi m1 (mem_ball_self hδ) ((hc _ m1).trans (hc _ (mem_ball_self hδ)).symm)
      have : δ / 2 = 0 := by exact_mod_cast h3
      linarith
    obtain ⟨ε, hε, h2⟩ := Metric.isOpen_iff.1 o1 V ⟨0, mem_ball_self hδ, hg0⟩
    refine ⟨min ε 1, lt_min hε one_pos, ?_⟩
    rintro y ⟨hy, hyD⟩
    obtain ⟨ζ, hζ, rfl⟩ := h2 (ball_subset_ball (min_le_left _ _) hy)
    have hζr := ball_subset_ball hδr (hneg hζ)
    have hne := hδG _ (hneg hζ)
    have hVy : V + g ζ ≠ 0 := by
      have e1 : V + g ζ = 2 * Complex.I * V / (Complex.I + G (-ζ)) := by simp only [hg, yac]; field_simp; ring
      rw [e1]; exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) hV0) hne
    have hcy : cay V (g ζ) = G (-ζ) := by
      have hu2 : Complex.I + cay V (g ζ) ≠ 0 := by
        have e1 : Complex.I + cay V (g ζ) = 2 * Complex.I * V / (V + g ζ) := by rw [cay]; field_simp; ring
        rw [e1]; exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) hV0) hVy
      exact hyi _ _ hu2 hne (yac_cay hV hVy)
    have h3 : 0 < (G (-ζ)).im := by
      rw [← hcy, cay_im hV hVy]
      refine div_pos ?_ (Complex.normSq_pos.2 hVy)
      have := pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.1 hyD) two_ne_zero
      linarith
    have h4 := hsgn _ hζr h3
    refine ⟨zz (-ζ), ⟨zz_mem h4.1, ?_⟩, (hval _ h4).symm⟩
    rw [zz_re]
    exact neg_pos.2 (Real.log_neg (norm_pos_iff.2 (hA0 _ (hrA h4))) ((mem_ball_zero_iff.1 hζr).trans_le hr1))
  · obtain ⟨h2, h3⟩ := zz_exp hz
    have h4 := hval (-Complex.exp (-z)) ⟨h3, ball_subset_ball hδr (hneg hzb)⟩
    rw [h2] at h4
    exact h4.symm

end End

end MoT.S08G

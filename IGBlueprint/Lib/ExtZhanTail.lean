import IGBlueprint.Lib.ExtZhanPar

/-! # The tail of the discount is small when the gap is small -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open QuantumZipper (IsForwardSol fwdMap drive)
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtZhan

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {κ l : ℝ} {W : ℝ → ℝ}
  {ι : Type} [Fintype ι] [DecidableEq ι]

theorem Vf_le {l z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) : Vf l z ≤ z ^ l := by
  unfold Vf
  split_ifs with h
  · exact le_rfl
  · have := hz.1
    refine Real.rpow_le_rpow (by positivity) (div_le_self hz.1.le ?_) (not_lt.1 h)
    nlinarith

omit [Fintype ι] [DecidableEq ι] in
theorem bar_smooth (l s : ℝ) {a b c : ι} {U : Set (ι → ℝ)}
    (hUC : ∀ y ∈ U, 0 < y a ∧ y a < y c ∧ y c < y b) {n : ℕ} [Fintype ι] :
    ContDiffOn ℝ n (bar l s a b c) U :=
  contDiffOn_lin _ _ fun z hz k => forms_pos (hUC z hz).1 (hUC z hz).2.1 (hUC z hz).2.2 k

/-- The pointwise comparison behind the tail estimate; `q, r` are the reciprocals at `a, c`. -/
theorem rate_cmp {s w K R q r : ℝ} (hκ : 0 < κ) (hs : 0 < s) (hs1 : s ≤ 1) (hw : 0 ≤ w) (hK : 0 ≤ K)
    (hr : 0 < r) (hrq : r < q) (hR0 : 0 ≤ R) (hR : R ≤ 2 * w * (q - r) ^ 2) :
    K * R ≤ K * (2 + 8 * w / (s * κ)) * ((s * (κ / 2) * (q * r) + R) * (1 - r / q) ^ s) := by
  have hq : 0 < q := hr.trans hrq
  set ζ := 1 - r / q with hζ
  have h0 : 0 < ζ := by rw [hζ, sub_pos, div_lt_one hq]; exact hrq
  have h1 : ζ ≤ 1 := by rw [hζ]; have := div_pos hr hq; linarith
  have e1 : q - r = ζ * q := by rw [hζ]; field_simp
  have e2 : r = (1 - ζ) * q := by rw [hζ]; field_simp; ring
  have hp : 0 < ζ ^ s := Real.rpow_pos_of_pos h0 s
  have hp1 : ζ ≤ ζ ^ s := by
    calc ζ = ζ ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ ζ ^ s := Real.rpow_le_rpow_of_exponent_ge h0 h1 hs1
  have hc : 0 ≤ 8 * w / (s * κ) := by positivity
  have hqr : 0 ≤ s * (κ / 2) * (q * r) := by positivity
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hK
  rcases le_or_gt (1 / 2) ζ with h | h
  · calc R ≤ 2 * (R * ζ ^ s) := by nlinarith
      _ ≤ 2 * ((s * (κ / 2) * (q * r) + R) * ζ ^ s) := by gcongr; linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · have h2 : R ≤ 2 * w * (ζ * q ^ 2) := by
      refine hR.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [e1, mul_pow]; exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    have h3 : 1 / 2 * q ^ 2 ≤ q * r := by rw [e2]; nlinarith [sq_nonneg q]
    calc R ≤ 2 * w * (ζ ^ s * q ^ 2) := h2.trans (by gcongr)
      _ = 8 * w / (s * κ) * (s * (κ / 2) * (1 / 2 * q ^ 2) * ζ ^ s) := by field_simp; ring
      _ ≤ 8 * w / (s * κ) * ((s * (κ / 2) * (q * r) + R) * ζ ^ s) := by gcongr; nlinarith [hqr, h3, mul_pos hs hκ]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- The gap factor. -/
def gapF (s : ℝ) (a c : ι) (y : ι → ℝ) : ℝ := ((y c - y a) / y c) ^ s

theorem Frame.int_dom (fr : Frame κ P 𝓕 B) (hκ : 0 < κ) (hκ4 : κ < 4) (hl : lc κ < l) {a b : ι}
    {x : ι → ℝ} (hx : x ∈ Cfg a b) {m : ι → ι → ℝ} (hm : ∀ i j, 0 ≤ m i j) {F : (ι → ℝ) → ℝ}
    (hF : ContinuousOn F (Ord x)) {K : ℝ} (hK : 0 ≤ K)
    (hFK : ∀ y ∈ Ord x, |F y| ≤ K * (y a / y b) ^ l) (T : ℝ≥0) :
    Integrable (fun ω => disc (drive κ B ω) x (lamR (wp κ l a b m)) F T) P := by
  have hP := fr.bm.isProbabilityMeasure'
  obtain ⟨δ, l', hδ, hmom⟩ := moment_pow (ι := ι) hκ hκ4 hl
  have hst : IsStoppingTime 𝓕 fun _ : Ω => ((T : ℝ≥0) : WithTop ℝ≥0) := isStoppingTime_const 𝓕 T
  have h := moment_dom hδ fr hx (T := T) (fun σ h1 h2 => hmom fr hx σ h1 h2) hm hK hFK (fun _ => T) hst
    fun _ => le_rfl
  exact (tendsto_integral_of_moment (Y := fun _ : ℕ => fun ω =>
    disc (drive κ B ω) x (lamR (wp κ l a b m)) F T) (fun _ =>
    (fr.measurable_stop (Cfg.pos hx) hF (contOn_lamR _) hst fun _ => le_rfl).aestronglyMeasurable)
    (ae_of_all _ fun ω => tendsto_const_nhds) hδ fun _ => h).1

/-- **The tail estimate.** -/
theorem TFrame.tail (tf : TFrame κ P 𝓕 B) (hκ : 0 < κ) (hκ4 : κ < 4) {K s w : ℝ} (hp : Par κ K l)
    (hK : 0 ≤ K) (hs : 0 < s) (hs1 : s ≤ 1) (hsκ : κ * s ≤ 4 - κ) (hw : 0 ≤ w) {a b c : ι} {x : ι → ℝ}
    (hx : x ∈ Cfg a b) (hac : x a < x c) (hcb : x c < x b) {m : ι → ι → ℝ} (hm : ∀ i j, 0 ≤ m i j)
    (hmw : ∀ y ∈ Ord x, lamR m y ≤ 2 * w * (1 / y a - 1 / y c) ^ 2) (T : ℝ≥0) :
    Integrable (fun ω => Real.exp (-Lam (drive κ B ω) (wp κ l a b m) x) * Fl κ l 1) P ∧
    Integrable (fun ω => disc (drive κ B ω) x (lamR (wp κ l a b m)) (fun y => hh κ l (y a / y b)) T) P ∧
    Integrable (fun ω => disc (drive κ B ω) x (lamR (wp κ l a b m))
      (fun y => hh κ l (y a / y b) * gapF s a c y) T) P ∧
    ∫ ω, disc (drive κ B ω) x (lamR (wp κ l a b m)) (fun y => hh κ l (y a / y b)) T ∂P -
      K ^ 2 * (2 + 8 * w / (s * κ)) * ∫ ω, disc (drive κ B ω) x (lamR (wp κ l a b m))
        (fun y => hh κ l (y a / y b) * gapF s a c y) T ∂P ≤
      ∫ ω, Real.exp (-Lam (drive κ B ω) (wp κ l a b m) x) * Fl κ l 1 ∂P := by
  have hl := hp.lt
  have hP := tf.bm.isProbabilityMeasure'
  obtain ⟨K1, hK1, hK1b⟩ := exists_hh_bound hκ hκ4 hl.le
  have hOC := Ord_ratio.Ord_subset_Cfg' hx
  have hOc : ∀ y ∈ Ord x, 0 < y a ∧ y a < y c ∧ y c < y b := fun y hy =>
    ⟨hy.1 a, hy.2 _ _ hac, hy.2 _ _ hcb⟩
  have hO := isOpen_Ord x
  set C := K * (2 + 8 * w / (s * κ)) with hC
  have hC0 : 0 ≤ C := by positivity
  have hsm1 : ContDiffOn ℝ (3 : ℕ) (fun y : ι → ℝ => hh κ l (y a / y b)) (Ord x) :=
    contDiffOn_ratio hOC (contDiffOn_hh (conv_cf hκ hκ4 hl.le) 3)
  have hsm2 : ContDiffOn ℝ (3 : ℕ) (bar l s a b c) (Ord x) := bar_smooth l s hOc
  have hhp : ∀ y ∈ Ord x, 0 < hh κ l (y a / y b) := fun y hy => by
    have := Ord_ratio hx hy
    exact mul_pos (Real.rpow_pos_of_pos this.1 _) (Fl_pos hκ hκ4 hl _ ⟨this.1.le, this.2.le⟩)
  have hhK : ∀ y ∈ Ord x, |hh κ l (y a / y b)| ≤ K1 * (y a / y b) ^ l := fun y hy => by
    have := Ord_ratio hx hy
    rw [hh, abs_mul, abs_of_nonneg (Real.rpow_nonneg this.1.le _), mul_comm]
    exact mul_le_mul_of_nonneg_right (hK1b _ ⟨this.1.le, this.2.le⟩) (Real.rpow_nonneg this.1.le _)
  have hg : ∀ y ∈ Ord x, 0 ≤ gapF s a c y ∧ gapF s a c y ≤ 1 := fun y hy => by
    obtain ⟨h1, h2, h3⟩ := hOc y hy
    have h4 : 0 < y c := h1.trans h2
    exact ⟨Real.rpow_nonneg (div_nonneg (by linarith) h4.le) _,
      Real.rpow_le_one (div_nonneg (by linarith) h4.le) ((div_le_one h4).2 (by linarith)) hs.le⟩
  have hbar : ∀ y ∈ Ord x, bar l s a b c y = Vf l (y a / y b) * gapF s a c y := fun y hy =>
    bar_eq l s (hOc y hy).1 (hOc y hy).2.1 (hOc y hy).2.2
  have hbar0 : ∀ y, 0 < bar l s a b c y := fun y => lin_pos _ _ _
  have hbarK : ∀ y ∈ Ord x, |bar l s a b c y| ≤ 1 * (y a / y b) ^ l := fun y hy => by
    have := Ord_ratio hx hy
    rw [abs_of_pos (hbar0 y), hbar y hy, one_mul]
    exact (mul_le_of_le_one_right (Vf_pos this.1).le (hg y hy).2).trans (Vf_le this)
  -- the subsolution
  have hmain := tf.toFrame.lim_sub hκ hκ4 hl hx hm
    (F := fun y => 1 * hh κ l (y a / y b) + (-C) * bar l s a b c y)
    ((contDiffOn_const.mul hsm1).add (contDiffOn_const.mul hsm2)) (K := K1 + C) (by positivity)
    (fun y hy => by
      refine (abs_add_le _ _).trans ?_
      rw [one_mul, abs_mul, abs_neg, abs_of_nonneg hC0, add_mul]
      have := mul_le_mul_of_nonneg_left (hbarK y hy) hC0
      have := hhK y hy
      linarith)
    (fun y hy => by
      have hU2 : ∀ {f : (ι → ℝ) → ℝ}, ContDiffOn ℝ (3 : ℕ) f (Ord x) → ContDiffOn ℝ (2 : ℕ) f (Ord x) :=
        fun h => h.of_le (by norm_num)
      have hz := Ord_ratio hx hy
      obtain ⟨h1, h2, h3⟩ := hOc y hy
      have h4 : 0 < y c := h1.trans h2
      rw [gen_comb hO (fun y hy => hy.1) 1 (-C) (hU2 hsm1) (hU2 hsm2) hy,
        gen_hh hκ hκ4 hl.le hO hOC hy, show lamR (wp κ l a b m) y = lamR m y + lamR (sg a b (pl κ l)) y from lamR_add _ _ _]
      have hb := gen_bar hO hOc hκ hl.le hs hsκ hy
      have hr := rate_cmp (q := 1 / y a) (r := 1 / y c) hκ hs hs1 hw hK (by positivity)
        (one_div_lt_one_div_of_lt h1 h2) (lamR_nonneg hm y) (hmw y hy)
      have e : 1 - 1 / y c / (1 / y a) = (y c - y a) / y c := by field_simp
      rw [e, ← hC] at hr
      have hV := Vf_pos (l := l) hz.1
      have h5 := mul_le_mul_of_nonneg_right hr hV.le
      have h6 : lamR m y * hh κ l (y a / y b) ≤ K * lamR m y * Vf l (y a / y b) := by
        have := mul_le_mul_of_nonneg_left (hp.up _ hz) (lamR_nonneg hm y)
        linarith
      have h7 := mul_le_mul_of_nonneg_left hb hC0
      rw [hbar y hy] at h7 ⊢
      rw [gapF] at h7 ⊢
      nlinarith) T (A := univ) MeasurableSet.univ
    (L := fun ω => Real.exp (-Lam (drive κ B ω) (wp κ l a b m) x) * Fl κ l 1) (by
      filter_upwards [tf.toFrame.ae_top hκ] with ω hω
      have h := tf.alive ω
      have hT := tf.tame ω
      have h1 := tendsto_disc h hT (wp κ l a b m) hx (hω _ hx.1) (hh_cont hκ hκ4 hl.le)
      have h2 := (Real.continuous_exp.tendsto _).comp (tendsto_acc h hT (wp κ l a b m) hx).neg
      have hrc := (h.ratio_tendsto hT hx.1 hac (hω _ hx.1)).const_sub 1
      rw [sub_self] at hrc
      have h3 := (hrc.rpow_const (p := s) (Or.inr hs.le))
      rw [Real.zero_rpow hs.ne'] at h3
      have h4 := h2.mul h3
      rw [mul_zero] at h4
      have h5 : Tendsto (disc (drive κ B ω) x (lamR (wp κ l a b m)) (bar l s a b c)) atTop (𝓝 0) := by
        have hrb := (h.ratio_tendsto hT hx.1 hx.2.1 (hω _ hx.1)).rpow_const (p := l) (Or.inl one_ne_zero)
        have h6 := h4.mul hrb
        rw [zero_mul] at h6
        refine squeeze_zero' ?_ ?_ h6
        · exact Eventually.of_forall fun t => mul_nonneg (Real.exp_pos _).le (hbar0 _).le
        · filter_upwards [eventually_ge_atTop 0] with t ht
          have hy := h.Xv_mem_Ord (Cfg.pos hx) ht
          have hz := Ord_ratio hx hy
          have h7 := (h.X_pos (hx.1.trans hac) ht).ne'
          have e : 1 - X (drive κ B ω) (x a) t / X (drive κ B ω) (x c) t =
              (X (drive κ B ω) (x c) t - X (drive κ B ω) (x a) t) / X (drive κ B ω) (x c) t := by
            field_simp
          rw [disc, hbar _ hy, e]
          have h8 := mul_le_mul_of_nonneg_right (Vf_le (l := l) hz) (hg _ hy).1
          calc _ ≤ Real.exp (-acc (drive κ B ω) x (lamR (wp κ l a b m)) t) *
                ((Xv (drive κ B ω) x t a / Xv (drive κ B ω) x t b) ^ l *
                  gapF s a c (Xv (drive κ B ω) x t)) := by gcongr
            _ = _ := by simp only [gapF, Xv, Function.comp]; ring
      have h6 := h1.add (h5.const_mul (-C))
      rw [mul_zero, add_zero, hh_one] at h6
      refine (h6.comp tendsto_natCast_atTop_atTop).congr fun n => ?_
      simp only [Function.comp, disc, NNReal.coe_natCast]; ring)
  have hcg : ContinuousOn (gapF s a c) (Ord x) := by
    refine ContinuousOn.rpow_const ?_ fun y hy => Or.inr hs.le
    exact ((continuous_apply c).sub (continuous_apply a)).continuousOn.div (continuous_apply c).continuousOn
      fun y hy => (hy.1 c).ne'
  have i1 := tf.toFrame.int_dom hκ hκ4 hl hx hm hsm1.continuousOn hK1 hhK T
  have i2 := tf.toFrame.int_dom hκ hκ4 hl hx hm (hsm1.continuousOn.mul hcg) hK1 (fun y hy => by
    rw [Pi.mul_apply, abs_mul, abs_of_nonneg (hg y hy).1]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hg y hy).2).trans (hhK y hy)) T
  have i3 := tf.toFrame.int_dom hκ hκ4 hl hx hm hsm2.continuousOn zero_le_one hbarK T
  refine ⟨hmain.1, i1, i2, ?_⟩
  have h1 := hmain.2.2
  simp only [Measure.restrict_univ] at h1
  have e1 : ∫ ω, disc (drive κ B ω) x (lamR (wp κ l a b m))
      (fun y => 1 * hh κ l (y a / y b) + (-C) * bar l s a b c y) T ∂P =
      ∫ ω, disc (drive κ B ω) x (lamR (wp κ l a b m)) (fun y => hh κ l (y a / y b)) T ∂P -
        C * ∫ ω, disc (drive κ B ω) x (lamR (wp κ l a b m)) (bar l s a b c) T ∂P := by
    rw [← integral_const_mul, ← integral_sub i1 (i3.const_mul C)]
    exact integral_congr_ae (ae_of_all _ fun ω => by simp only [disc]; ring)
  have e2 : ∫ ω, disc (drive κ B ω) x (lamR (wp κ l a b m)) (bar l s a b c) T ∂P ≤
      K * ∫ ω, disc (drive κ B ω) x (lamR (wp κ l a b m))
        (fun y => hh κ l (y a / y b) * gapF s a c y) T ∂P := by
    rw [← integral_const_mul]
    refine integral_mono i3 (i2.const_mul K) fun ω => ?_
    have hy := (tf.alive ω).Xv_mem_Ord (Cfg.pos hx) T.coe_nonneg
    simp only [disc]
    rw [hbar _ hy]
    have := mul_le_mul_of_nonneg_right (hp.lo _ (Ord_ratio hx hy)) (hg _ hy).1
    have := mul_le_mul_of_nonneg_left this
      (Real.exp_pos (-acc (drive κ B ω) x (lamR (wp κ l a b m)) T)).le
    linarith
  have e3 := mul_le_mul_of_nonneg_left e2 hC0
  rw [e1] at h1
  have e4 : K ^ 2 * (2 + 8 * w / (s * κ)) = C * K := by rw [hC]; ring
  rw [e4]; linarith

end IGBlueprint.Lib.ExtZhan

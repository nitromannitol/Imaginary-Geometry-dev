import Mathlib

/-!
# Node 8.3, piece D: deterministic balance of the two outer force images

`P` and `N` are the images of `A` and `-A` under the Loewner flow with driver `W`, in integrated
form. Their gap `P - N` grows like the square root of time. Either at some time between the gap
`H / 2` and the gap `H` the driver sits well inside `(N, P)`, or it stays near one end and then
the driving Brownian motion makes an increment of order `H` in a time of order `lam H²`.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Topology
open scoped NNReal

namespace IGBlueprint.Lib.N8_3

/-- The integrated equations of the two outer images. -/
structure Flow (A T : ℝ) (W P N : ℝ → ℝ) : Prop where
  cW : Continuous W
  cP : Continuous P
  cN : Continuous N
  iP : IntervalIntegrable (fun s => 2 / (P s - W s)) volume 0 T
  iN : IntervalIntegrable (fun s => 2 / (W s - N s)) volume 0 T
  eP : ∀ t ∈ Icc (0 : ℝ) T, P t = A + ∫ s in (0 : ℝ)..t, 2 / (P s - W s)
  eN : ∀ t ∈ Icc (0 : ℝ) T, N t = -A - ∫ s in (0 : ℝ)..t, 2 / (W s - N s)
  leP : ∀ t ∈ Icc (0 : ℝ) T, W t ≤ P t
  leN : ∀ t ∈ Icc (0 : ℝ) T, N t ≤ W t
  zP : volume {s | s ∈ Icc (0 : ℝ) T ∧ W s = P s} = 0
  zN : volume {s | s ∈ Icc (0 : ℝ) T ∧ W s = N s} = 0

namespace Flow

variable {A T : ℝ} {W P N : ℝ → ℝ}

/-- The mirror image of a flow. -/
theorem neg (h : Flow A T W P N) : Flow A T (fun s => -W s) (fun s => -N s) (fun s => -P s) := by
  have e1 : (fun s => 2 / (-N s - -W s)) = fun s => 2 / (W s - N s) := by
    funext s; ring_nf
  have e2 : (fun s => 2 / (-W s - -P s)) = fun s => 2 / (P s - W s) := by
    funext s; ring_nf
  refine ⟨h.cW.neg, h.cN.neg, h.cP.neg, e1 ▸ h.iN, e2 ▸ h.iP, fun t ht => ?_, fun t ht => ?_,
    fun t ht => neg_le_neg (h.leN t ht), fun t ht => neg_le_neg (h.leP t ht), ?_, ?_⟩
  · rw [e1, h.eN t ht]; ring
  · rw [e2, h.eP t ht]; ring
  · simpa only [neg_inj] using h.zN
  · simpa only [neg_inj] using h.zP

theorem sub_P (h : Flow A T W P N) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) T) (ht : t ∈ Icc (0 : ℝ) T) :
    P t - P s = ∫ u in s..t, 2 / (P u - W u) := by
  have i : ∀ r ∈ Icc (0 : ℝ) T, IntervalIntegrable (fun s => 2 / (P s - W s)) volume 0 r := by
    intro r hr
    refine h.iP.mono_set ?_
    rw [uIcc_of_le hr.1, uIcc_of_le (hr.1.trans hr.2)]
    exact Icc_subset_Icc le_rfl hr.2
  rw [h.eP s hs, h.eP t ht, add_sub_add_left_eq_sub,
    intervalIntegral.integral_interval_sub_left (i t ht) (i s hs)]

theorem int_P (h : Flow A T W P N) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) T) (ht : t ∈ Icc (0 : ℝ) T)
    (hst : s ≤ t) : IntervalIntegrable (fun s => 2 / (P s - W s)) volume s t := by
  refine h.iP.mono_set ?_
  rw [uIcc_of_le hst, uIcc_of_le (hs.1.trans hs.2)]
  exact Icc_subset_Icc hs.1 ht.2

theorem mono_P (h : Flow A T W P N) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) T) (ht : t ∈ Icc (0 : ℝ) T)
    (hst : s ≤ t) : P s ≤ P t := by
  have := h.sub_P hs ht
  have h0 : 0 ≤ ∫ u in s..t, 2 / (P u - W u) :=
    intervalIntegral.integral_nonneg hst fun u hu => div_nonneg zero_le_two
      (sub_nonneg.2 (h.leP u ⟨hs.1.trans hu.1, hu.2.trans ht.2⟩))
  linarith

theorem mono_N (h : Flow A T W P N) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) T) (ht : t ∈ Icc (0 : ℝ) T)
    (hst : s ≤ t) : N t ≤ N s :=
  neg_le_neg_iff.1 (h.neg.mono_P hs ht hst)

theorem start (h : Flow A T W P N) (hT : 0 ≤ T) : P 0 = A ∧ N 0 = -A := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, hT⟩
  refine ⟨?_, ?_⟩
  · rw [h.eP 0 h0, intervalIntegral.integral_same, add_zero]
  · rw [h.eN 0 h0, intervalIntegral.integral_same, sub_zero]

theorem le_P (h : Flow A T W P N) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) : A ≤ P t := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  rw [← (h.start hT).1]
  exact h.mono_P ⟨le_rfl, hT⟩ ht ht.1

theorem N_le (h : Flow A T W P N) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) : N t ≤ -A :=
  le_neg.1 (h.neg.le_P ht)

theorem abs_W_le (h : Flow A T W P N) (hA : 0 ≤ A) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    |W t| ≤ P t - N t := by
  have h1 := h.le_P ht
  have h2 := h.N_le ht
  have h3 := h.leP t ht
  have h4 := h.leN t ht
  rw [abs_le]
  constructor <;> linarith

/-- The gap of the two images grows at least like `√(8 t)`. -/
theorem time_le (h : Flow A T W P N) (hA : 0 < A) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    8 * t ≤ (P t - N t) ^ 2 := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, hT⟩
  set G := P t - N t with hG
  have hG0 : 0 < G := by
    have h1 := h.le_P ht
    have h2 := h.N_le ht
    rw [hG]; linarith
  have h1 := h.sub_P h0 ht
  have h2 := h.neg.sub_P h0 ht
  have e : (fun u => 2 / (-N u - -W u)) = fun u => 2 / (W u - N u) := by
    funext u; ring_nf
  rw [e] at h2
  have i1 := h.int_P h0 ht ht.1
  have i2 : IntervalIntegrable (fun u => 2 / (W u - N u)) volume 0 t := by
    have := h.neg.int_P h0 ht ht.1
    rwa [e] at this
  have hle : ∫ _ in (0 : ℝ)..t, 8 / G ≤
      ∫ u in (0 : ℝ)..t, (2 / (P u - W u) + 2 / (W u - N u)) := by
    refine intervalIntegral.integral_mono_ae_restrict ht.1 intervalIntegrable_const (i1.add i2) ?_
    have hz : ∀ᵐ u ∂volume, u ∈ Icc (0 : ℝ) t → W u ≠ P u ∧ W u ≠ N u := by
      have a : ∀ᵐ u ∂volume, u ∉ {s | s ∈ Icc (0 : ℝ) T ∧ W s = P s} :=
        measure_eq_zero_iff_ae_notMem.1 h.zP
      have b : ∀ᵐ u ∂volume, u ∉ {s | s ∈ Icc (0 : ℝ) T ∧ W s = N s} :=
        measure_eq_zero_iff_ae_notMem.1 h.zN
      filter_upwards [a, b] with u ha hb hu
      have huT : u ∈ Icc (0 : ℝ) T := ⟨hu.1, hu.2.trans ht.2⟩
      exact ⟨fun c => ha ⟨huT, c⟩, fun c => hb ⟨huT, c⟩⟩
    refine (ae_restrict_iff' measurableSet_Icc).2 ?_
    filter_upwards [hz] with u hu hmem
    have huT : u ∈ Icc (0 : ℝ) T := ⟨hmem.1, hmem.2.trans ht.2⟩
    have a : 0 < P u - W u := sub_pos.2 ((h.leP u huT).lt_of_ne (hu hmem).1)
    have b : 0 < W u - N u := sub_pos.2 ((h.leN u huT).lt_of_ne (hu hmem).2.symm)
    have hgu : P u - N u ≤ G := by
      have c := h.mono_P huT ht hmem.2
      have d := h.mono_N huT ht hmem.2
      rw [hG]; linarith
    have hsum : 8 / (P u - N u) ≤ 2 / (P u - W u) + 2 / (W u - N u) := by
      rw [show P u - N u = (P u - W u) + (W u - N u) by ring, div_add_div _ _ a.ne' b.ne',
        div_le_div_iff₀ (add_pos a b) (mul_pos a b)]
      nlinarith [sq_nonneg ((P u - W u) - (W u - N u))]
    exact (div_le_div_of_nonneg_left (by norm_num) (by linarith) hgu).trans hsum
  rw [intervalIntegral.integral_const, intervalIntegral.integral_add i1 i2, ← h1, ← h2,
    sub_zero, smul_eq_mul] at hle
  have hs := h.start hT
  have h3 : 8 * t / G ≤ G := by
    have e3 : t * (8 / G) = 8 * t / G := by ring
    rw [e3, hs.1, hs.2] at hle
    rw [hG] at hle ⊢
    linarith
  rw [div_le_iff₀ hG0] at h3
  nlinarith

/-- The right image stays within `2√t + A` of the running maximum of the driver. -/
theorem P_le (h : Flow A T W P N) (hA : 0 < A) {t M : ℝ} (ht : t ∈ Icc (0 : ℝ) T)
    (hM : ∀ s ∈ Icc (0 : ℝ) t, |W s| ≤ M) : P t ≤ M + A + 2 * √t := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 ⟨le_rfl, ht.1⟩)
  by_contra hc
  push Not at hc
  have hsq := Real.sqrt_nonneg t
  set S := Icc (0 : ℝ) t ∩ {s | P s ≤ M + A} with hS
  have hSc : IsCompact S :=
    isCompact_Icc.inter_right (isClosed_le h.cP continuous_const)
  have hS0 : (0 : ℝ) ∈ S :=
    ⟨⟨le_rfl, ht.1⟩, by show P 0 ≤ M + A; rw [(h.start hT).1]; linarith⟩
  obtain ⟨s0, hs0, hmax⟩ := hSc.exists_isGreatest ⟨0, hS0⟩
  have hs0t : s0 < t := by
    refine lt_of_le_of_ne hs0.1.2 fun e => ?_
    have := hs0.2
    rw [mem_setOf_eq, e] at this
    linarith
  have habove : ∀ u ∈ Ioc s0 t, M + A < P u := fun u hu => by
    by_contra hle
    push Not at hle
    exact absurd (hmax ⟨⟨hs0.1.1.trans hu.1.le, hu.2⟩, hle⟩) (not_le.2 hu.1)
  have hPs0 : P s0 = M + A := by
    refine le_antisymm hs0.2 ?_
    have hcl : s0 ∈ closure (Ioc s0 t) := by
      rw [closure_Ioc hs0t.ne]; exact left_mem_Icc.2 hs0t.le
    exact le_on_closure (fun u hu => (habove u hu).le) continuousOn_const h.cP.continuousOn hcl
  have hge : ∀ u ∈ Icc s0 t, M + A ≤ P u := by
    intro u hu
    rcases hu.1.eq_or_lt with e | e
    · rw [← e, hPs0]
    · exact (habove u ⟨e, hu.2⟩).le
  have hgap : ∀ u ∈ Icc s0 t, A ≤ P u - W u := by
    intro u hu
    have h1 := hge u hu
    have h2 := (abs_le.1 (hM u ⟨hs0.1.1.trans hu.1, hu.2⟩)).2
    linarith
  have hcont : ContinuousOn (fun u => 2 / (P u - W u)) (Icc s0 t) :=
    continuousOn_const.div (h.cP.sub h.cW).continuousOn fun u hu =>
      (lt_of_lt_of_le hA (hgap u hu)).ne'
  have hder : ∀ u ∈ Ioo s0 t, HasDerivAt P (2 / (P u - W u)) u := by
    intro u hu
    have hu' : u ∈ Ioo (0 : ℝ) T := ⟨hs0.1.1.trans_lt hu.1, hu.2.trans_le ht.2⟩
    have hmem : Icc s0 t ∈ 𝓝 u := Icc_mem_nhds hu.1 hu.2
    have hca : ContinuousAt (fun u => 2 / (P u - W u)) u := hcont.continuousAt hmem
    have hint : IntervalIntegrable (fun s => 2 / (P s - W s)) volume 0 u := by
      refine h.iP.mono_set ?_
      rw [uIcc_of_le hu'.1.le, uIcc_of_le hT]
      exact Icc_subset_Icc le_rfl hu'.2.le
    have hsm : StronglyMeasurableAtFilter (fun s => 2 / (P s - W s)) (𝓝 u) volume :=
      ⟨Icc s0 t, hmem, hcont.aestronglyMeasurable measurableSet_Icc⟩
    have hF := intervalIntegral.integral_hasDerivAt_right hint hsm hca
    refine (hF.const_add A).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hu'.1 hu'.2] with v hv
    exact h.eP v ⟨hv.1.le, hv.2.le⟩
  have hderQ : ∀ u ∈ Ioo s0 t,
      HasDerivAt (fun v => (P v - M) ^ 2 - 4 * v) (2 * (P u - M) * (2 / (P u - W u)) - 4) u := by
    intro u hu
    have a := ((hder u hu).sub_const M).pow 2
    have b := (hasDerivAt_id u).const_mul (4 : ℝ)
    have := a.sub b
    simpa [Pi.sub_def, Pi.pow_def] using this
  have hanti : AntitoneOn (fun v => (P v - M) ^ 2 - 4 * v) (Icc s0 t) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (((h.cP.sub continuous_const).pow 2).sub (continuous_const.mul continuous_id)).continuousOn
      ?_ ?_
    · rw [interior_Icc]
      exact fun u hu => (hderQ u hu).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro u hu
      rw [(hderQ u hu).deriv]
      have huI : u ∈ Icc s0 t := Ioo_subset_Icc_self hu
      have g := hgap u huI
      have g0 : 0 < P u - W u := lt_of_lt_of_le hA g
      have h1 := hge u huI
      have h2 := (abs_le.1 (hM u ⟨hs0.1.1.trans huI.1, huI.2⟩)).1
      have h3 := (abs_le.1 (hM u ⟨hs0.1.1.trans huI.1, huI.2⟩)).2
      have hPM : 0 ≤ P u - M := by linarith
      have hratio : (P u - M) * (2 / (P u - W u)) ≤ 2 := by
        rw [mul_div_assoc', div_le_iff₀ g0]
        linarith
      nlinarith
  have hfin := hanti (left_mem_Icc.2 hs0t.le) (right_mem_Icc.2 hs0t.le) hs0t.le
  simp only [hPs0, add_sub_cancel_left] at hfin
  have ht2 : (√t) ^ 2 = t := Real.sq_sqrt ht.1
  have hs00 : 0 ≤ s0 := hs0.1.1
  have hbig : A + 2 * √t < P t - M := by linarith
  have : (A + 2 * √t) ^ 2 < (P t - M) ^ 2 :=
    pow_lt_pow_left₀ hbig (by positivity) two_ne_zero
  nlinarith [mul_nonneg hA.le hsq]

theorem gap_le (h : Flow A T W P N) (hA : 0 < A) {t M : ℝ} (ht : t ∈ Icc (0 : ℝ) T)
    (hM : ∀ s ∈ Icc (0 : ℝ) t, |W s| ≤ M) : P t - N t ≤ 2 * M + 2 * A + 4 * √t := by
  have h1 := h.P_le hA ht hM
  have h2 := h.neg.P_le hA ht (M := M) fun s hs => by rw [abs_neg]; exact hM s hs
  linarith

/-- **One end.** If the driver stays near the right image while the gap doubles, the right image
moves by order `H`, the left one hardly, and the elapsed time is of order `lam H²`. -/
theorem low (h : Flow A T W P N) (hA : 0 < A) {H lam t1 t2 : ℝ} (hH : 0 < H) (hl : 0 < lam)
    (hl1 : lam ≤ 1 / 32) (ht1 : t1 ∈ Icc (0 : ℝ) T) (ht2 : t2 ∈ Icc (0 : ℝ) T) (h12 : t1 ≤ t2)
    (g1 : P t1 - N t1 = H / 2) (g2 : P t2 - N t2 = H)
    (hlow : ∀ u ∈ Icc t1 t2, P u - W u ≤ 2 * lam * (P u - N u)) :
    t2 - t1 ≤ lam * H ^ 2 ∧ H / 4 ≤ P t2 - P t1 ∧ N t1 - N t2 ≤ 8 * lam * H ∧
      0 ≤ N t1 - N t2 ∧ |(W t2 - W t1) - (P t2 - P t1)| ≤ 2 * lam * H := by
  have hsub : ∀ u ∈ Icc t1 t2, u ∈ Icc (0 : ℝ) T := fun u hu =>
    ⟨ht1.1.trans hu.1, hu.2.trans ht2.2⟩
  have hGu : ∀ u ∈ Icc t1 t2, H / 2 ≤ P u - N u ∧ P u - N u ≤ H := by
    intro u hu
    have a := h.mono_P ht1 (hsub u hu) hu.1
    have b := h.mono_N ht1 (hsub u hu) hu.1
    have c := h.mono_P (hsub u hu) ht2 hu.2
    have d := h.mono_N (hsub u hu) ht2 hu.2
    constructor <;> linarith
  have hz : ∀ᵐ u ∂volume, u ∈ Icc t1 t2 → W u ≠ P u := by
    have a : ∀ᵐ u ∂volume, u ∉ {s | s ∈ Icc (0 : ℝ) T ∧ W s = P s} :=
      measure_eq_zero_iff_ae_notMem.1 h.zP
    filter_upwards [a] with u ha hu c
    exact ha ⟨hsub u hu, c⟩
  have i1 := h.int_P ht1 ht2 h12
  have e : (fun u => 2 / (-N u - -W u)) = fun u => 2 / (W u - N u) := by
    funext u; ring_nf
  have i2 : IntervalIntegrable (fun u => 2 / (W u - N u)) volume t1 t2 := by
    have := h.neg.int_P ht1 ht2 h12
    rwa [e] at this
  have hP : (t2 - t1) * (1 / (lam * H)) ≤ P t2 - P t1 := by
    have : ∫ _ in t1..t2, 1 / (lam * H) ≤ ∫ u in t1..t2, 2 / (P u - W u) := by
      refine intervalIntegral.integral_mono_ae_restrict h12 intervalIntegrable_const i1
        ((ae_restrict_iff' measurableSet_Icc).2 ?_)
      filter_upwards [hz] with u hu hmem
      have a : 0 < P u - W u := sub_pos.2 ((h.leP u (hsub u hmem)).lt_of_ne (hu hmem))
      have b : P u - W u ≤ 2 * lam * H := (hlow u hmem).trans
        (mul_le_mul_of_nonneg_left (hGu u hmem).2 (by positivity))
      rw [div_le_div_iff₀ (mul_pos hl hH) a]
      linarith
    rwa [intervalIntegral.integral_const, smul_eq_mul, ← h.sub_P ht1 ht2] at this
  have hPH : P t2 - P t1 ≤ H := by
    have a := h.le_P ht1
    have b := h.N_le ht2
    linarith
  have ht : t2 - t1 ≤ lam * H ^ 2 := by
    have := hP.trans hPH
    rw [mul_one_div, div_le_iff₀ (mul_pos hl hH)] at this
    nlinarith
  have hN : N t1 - N t2 ≤ (t2 - t1) * (8 / H) := by
    have h2 := h.neg.sub_P ht1 ht2
    rw [e] at h2
    have : ∫ u in t1..t2, 2 / (W u - N u) ≤ ∫ _ in t1..t2, 8 / H := by
      refine intervalIntegral.integral_mono_on h12 i2 intervalIntegrable_const fun u hu => ?_
      have a := (hGu u hu).1
      have b : P u - W u ≤ 2 * lam * H := (hlow u hu).trans
        (mul_le_mul_of_nonneg_left (hGu u hu).2 (by positivity))
      have c : 2 * lam * H ≤ H / 4 := by nlinarith
      have d : H / 4 ≤ W u - N u := by linarith
      rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) d) hH]
      linarith
    rw [intervalIntegral.integral_const, smul_eq_mul, ← h2] at this
    linarith
  have hN8 : N t1 - N t2 ≤ 8 * lam * H := by
    refine hN.trans ((mul_le_mul_of_nonneg_right ht (by positivity)).trans (le_of_eq ?_))
    field_simp
  have hN0 : 0 ≤ N t1 - N t2 := sub_nonneg.2 (h.mono_N ht1 ht2 h12)
  refine ⟨ht, ?_, hN8, hN0, ?_⟩
  · have : 8 * lam * H ≤ H / 4 := by nlinarith
    linarith
  · have m1 : t1 ∈ Icc t1 t2 := left_mem_Icc.2 h12
    have m2 : t2 ∈ Icc t1 t2 := right_mem_Icc.2 h12
    have a1 : 0 ≤ P t1 - W t1 := sub_nonneg.2 (h.leP t1 ht1)
    have a2 : 0 ≤ P t2 - W t2 := sub_nonneg.2 (h.leP t2 ht2)
    have b1 : P t1 - W t1 ≤ 2 * lam * H := (hlow t1 m1).trans
      (mul_le_mul_of_nonneg_left (hGu t1 m1).2 (by positivity))
    have b2 : P t2 - W t2 ≤ 2 * lam * H := (hlow t2 m2).trans
      (mul_le_mul_of_nonneg_left (hGu t2 m2).2 (by positivity))
    rw [abs_le]
    constructor <;> linarith

/-- The two times at which the gap is `H / 2` and `H`. -/
theorem exists_times (h : Flow A T W P N) (hA : 0 < A) {H : ℝ} (hH : 4 * A < H)
    (hT : H ^ 2 / 8 ≤ T) :
    ∃ t1 t2 : ℝ, 0 ≤ t1 ∧ t1 ≤ t2 ∧ t2 ≤ H ^ 2 / 8 ∧ P t1 - N t1 = H / 2 ∧ P t2 - N t2 = H := by
  have hH0 : 0 < H := by linarith
  have h8 : (0 : ℝ) ≤ H ^ 2 / 8 := by positivity
  have hT0 : 0 ≤ T := h8.trans hT
  have hend : H ≤ P (H ^ 2 / 8) - N (H ^ 2 / 8) := by
    have a := h.time_le hA (t := H ^ 2 / 8) ⟨h8, hT⟩
    have b := h.le_P (t := H ^ 2 / 8) ⟨h8, hT⟩
    have c := h.N_le (t := H ^ 2 / 8) ⟨h8, hT⟩
    have d : H ^ 2 ≤ (P (H ^ 2 / 8) - N (H ^ 2 / 8)) ^ 2 := by linarith
    exact (abs_le_of_sq_le_sq' d (by linarith)).2
  have hstart : P 0 - N 0 = 2 * A := by rw [(h.start hT0).1, (h.start hT0).2]; ring
  have hc : Continuous fun t => P t - N t := h.cP.sub h.cN
  obtain ⟨t2, ht2, g2⟩ := intermediate_value_Icc h8 hc.continuousOn
    (show H ∈ Icc (P 0 - N 0) (P (H ^ 2 / 8) - N (H ^ 2 / 8)) from
      ⟨by rw [hstart]; linarith, hend⟩)
  simp only at g2
  obtain ⟨t1, ht1, g1⟩ := intermediate_value_Icc ht2.1 hc.continuousOn
    (show H / 2 ∈ Icc (P 0 - N 0) (P t2 - N t2) from
      ⟨by rw [hstart]; linarith, by rw [g2]; linarith⟩)
  exact ⟨t1, t2, ht1.1, ht1.2, ht2.2, g1, g2⟩

end Flow

/-- **The dichotomy.** Either the driver is well inside the two images at some time between the two
gaps, or the driving Brownian path makes an increment of order `H` in time `lam H²`. -/
theorem balance_or_increment {A T H lam m : ℝ} {W P N sb : ℝ → ℝ} (h : Flow A T W P N)
    (hA : 0 < A) {nL nR : ℕ} {xL ρL : Fin nL → ℝ} {xR ρR : Fin nR → ℝ}
    {VL : Fin nL → ℝ → ℝ} {VR : Fin nR → ℝ → ℝ}
    (hid : ∀ t ∈ Icc (0 : ℝ) T, sb t = W t + (∑ j, ρR j * (VR j t - xR j) / 2) +
      ∑ i, ρL i * (VL i t - xL i) / 2)
    (hVR : ∀ t ∈ Icc (0 : ℝ) T, ∀ j, VR j t - xR j - (P t - A) ∈ Icc 0 A)
    (hVL : ∀ t ∈ Icc (0 : ℝ) T, ∀ i, VL i t - xL i - (N t + A) ∈ Icc (-A) 0)
    (hm : 0 < m) (hmR : m ≤ 1 + (∑ j, ρR j) / 2) (hmL : m ≤ 1 + (∑ i, ρL i) / 2)
    (hH : 4 * A < H) (hT : H ^ 2 / 8 ≤ T) (hl : 0 < lam) (hl1 : lam ≤ 1 / 32)
    (hl2 : (2 + 4 * (|∑ j, ρR j| + |∑ i, ρL i|)) * lam ≤ m / 16)
    (hbig : A * ((∑ j, |ρR j|) + ∑ i, |ρL i|) / 2 ≤ m * H / 16) :
    ∃ t1 t2 : ℝ, 0 ≤ t1 ∧ t1 ≤ t2 ∧ t2 ≤ H ^ 2 / 8 ∧ P t1 - N t1 = H / 2 ∧ P t2 - N t2 = H ∧
      ((∃ u ∈ Icc t1 t2, 2 * lam * (P u - N u) < P u - W u ∧
          2 * lam * (P u - N u) < W u - N u) ∨
        (t2 - t1 ≤ lam * H ^ 2 ∧ m * H / 8 ≤ |sb t2 - sb t1|)) := by
  have hH0 : 0 < H := by linarith
  obtain ⟨t1, t2, h01, h12, h2T, g1, g2⟩ := h.exists_times hA hH hT
  refine ⟨t1, t2, h01, h12, h2T, g1, g2, ?_⟩
  by_cases hgood : ∃ u ∈ Icc t1 t2, 2 * lam * (P u - N u) < P u - W u ∧
      2 * lam * (P u - N u) < W u - N u
  · exact Or.inl hgood
  right
  have ht1 : t1 ∈ Icc (0 : ℝ) T := ⟨h01, h12.trans (h2T.trans hT)⟩
  have ht2 : t2 ∈ Icc (0 : ℝ) T := ⟨h01.trans h12, h2T.trans hT⟩
  have hsub : ∀ u ∈ Icc t1 t2, u ∈ Icc (0 : ℝ) T := fun u hu =>
    ⟨ht1.1.trans hu.1, hu.2.trans ht2.2⟩
  have hGu : ∀ u ∈ Icc t1 t2, H / 2 ≤ P u - N u := by
    intro u hu
    have a := h.mono_P ht1 (hsub u hu) hu.1
    have b := h.mono_N ht1 (hsub u hu) hu.1
    linarith
  have hside : ∀ u ∈ Icc t1 t2, P u - W u ≤ 2 * lam * (P u - N u) ∨
      W u - N u ≤ 2 * lam * (P u - N u) := by
    intro u hu
    by_contra hc
    push Not at hc
    exact hgood ⟨u, hu, hc.1, hc.2⟩
  have hone : (∀ u ∈ Icc t1 t2, P u - W u ≤ 2 * lam * (P u - N u)) ∨
      (∀ u ∈ Icc t1 t2, W u - N u ≤ 2 * lam * (P u - N u)) := by
    by_contra hc
    push Not at hc
    obtain ⟨⟨u, hu, hu'⟩, ⟨v, hv, hv'⟩⟩ := hc
    set f : ℝ → ℝ := fun s => (P s - W s) - (P s - N s) / 2 with hf
    have hfc : Continuous f := (h.cP.sub h.cW).sub ((h.cP.sub h.cN).div_const 2)
    have fu : 0 ≤ f u := by
      have a := (hside u hu).resolve_left (not_le.2 hu')
      have b := hGu u hu
      have c : 2 * lam * (P u - N u) ≤ (P u - N u) / 2 := by nlinarith
      simp only [hf]; linarith
    have fv : f v ≤ 0 := by
      have a := (hside v hv).resolve_right (not_le.2 hv')
      have b := hGu v hv
      have c : 2 * lam * (P v - N v) ≤ (P v - N v) / 2 := by nlinarith
      simp only [hf]; linarith
    obtain ⟨z, hz, hz0⟩ := intermediate_value_uIcc (a := v) (b := u) hfc.continuousOn
      (show (0 : ℝ) ∈ uIcc (f v) (f u) from mem_uIcc_of_le fv fu)
    have hz' : z ∈ Icc t1 t2 := (uIcc_subset_Icc hv hu) hz
    have b := hGu z hz'
    have c : 2 * lam * (P z - N z) < (P z - N z) / 2 := by nlinarith
    simp only [hf] at hz0
    rcases hside z hz' with a | a <;> linarith
  have hid1 := hid t1 ht1
  have hid2 := hid t2 ht2
  have hsum : sb t2 - sb t1 = (W t2 - W t1) + (∑ j, ρR j) * (P t2 - P t1) / 2 +
      (∑ i, ρL i) * (N t2 - N t1) / 2 +
      ((∑ j, ρR j * ((VR j t2 - xR j - (P t2 - A)) - (VR j t1 - xR j - (P t1 - A))) / 2) +
        ∑ i, ρL i * ((VL i t2 - xL i - (N t2 + A)) - (VL i t1 - xL i - (N t1 + A))) / 2) := by
    have er : (∑ j, ρR j * ((VR j t2 - xR j - (P t2 - A)) - (VR j t1 - xR j - (P t1 - A))) / 2) =
        (∑ j, ρR j * (VR j t2 - xR j) / 2) - (∑ j, ρR j * (VR j t1 - xR j) / 2) -
          (∑ j, ρR j) * (P t2 - P t1) / 2 := by
      rw [Finset.sum_mul, Finset.sum_div, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have el : (∑ i, ρL i * ((VL i t2 - xL i - (N t2 + A)) - (VL i t1 - xL i - (N t1 + A))) / 2) =
        (∑ i, ρL i * (VL i t2 - xL i) / 2) - (∑ i, ρL i * (VL i t1 - xL i) / 2) -
          (∑ i, ρL i) * (N t2 - N t1) / 2 := by
      rw [Finset.sum_mul, Finset.sum_div, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hid1, hid2, er, el]; ring
  have herr : |(∑ j, ρR j * ((VR j t2 - xR j - (P t2 - A)) - (VR j t1 - xR j - (P t1 - A))) / 2) +
      ∑ i, ρL i * ((VL i t2 - xL i - (N t2 + A)) - (VL i t1 - xL i - (N t1 + A))) / 2| ≤
      m * H / 16 := by
    have term : ∀ r d : ℝ, |d| ≤ A → |r * d / 2| ≤ A * |r| / 2 := by
      intro r d hd
      rw [abs_div, abs_mul, abs_two, mul_comm A]
      gcongr
    have a : |∑ j, ρR j * ((VR j t2 - xR j - (P t2 - A)) - (VR j t1 - xR j - (P t1 - A))) / 2|
        ≤ ∑ j, A * |ρR j| / 2 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => term _ _ ?_)
      have x := hVR t2 ht2 j
      have y := hVR t1 ht1 j
      rw [abs_le]; constructor <;> linarith [x.1, x.2, y.1, y.2]
    have b : |∑ i, ρL i * ((VL i t2 - xL i - (N t2 + A)) - (VL i t1 - xL i - (N t1 + A))) / 2|
        ≤ ∑ i, A * |ρL i| / 2 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => term _ _ ?_)
      have x := hVL t2 ht2 j
      have y := hVL t1 ht1 j
      rw [abs_le]; constructor <;> linarith [x.1, x.2, y.1, y.2]
    refine (abs_add_le _ _).trans ((add_le_add a b).trans (le_trans (le_of_eq ?_) hbig))
    rw [← Finset.sum_div, ← Finset.sum_div, ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  set RR := ∑ j, ρR j with hRR
  set TT := ∑ i, ρL i with hTT
  set E := (∑ j, ρR j * ((VR j t2 - xR j - (P t2 - A)) - (VR j t1 - xR j - (P t1 - A))) / 2) +
    ∑ i, ρL i * ((VL i t2 - xL i - (N t2 + A)) - (VL i t1 - xL i - (N t1 + A))) / 2 with hE
  have hlam : (2 + 4 * (|RR| + |TT|)) * lam * H ≤ m * H / 16 := by
    have := mul_le_mul_of_nonneg_right hl2 hH0.le
    linarith
  have hE' := abs_le.1 herr
  have hR0 := abs_nonneg RR
  have hT0' := abs_nonneg TT
  have hlH : 0 ≤ lam * H := (mul_pos hl hH0).le
  rcases hone with hlow | hhigh
  · obtain ⟨c1, c2, c3, c4, c5⟩ := h.low hA hH0 hl hl1 ht1 ht2 h12 g1 g2 hlow
    refine ⟨c1, le_trans ?_ (le_abs_self _)⟩
    have c5' := abs_le.1 c5
    have h1 : m * (H / 4) ≤ (1 + RR / 2) * (P t2 - P t1) :=
      mul_le_mul hmR c2 (by positivity) (hm.le.trans hmR)
    have h2 : |TT * (N t2 - N t1) / 2| ≤ |TT| * (4 * lam * H) := by
      rw [abs_div, abs_mul, abs_two, abs_sub_comm, abs_of_nonneg c4]
      have := mul_le_mul_of_nonneg_left c3 hT0'
      linarith
    have h3 := (abs_le.1 h2).1
    have h4 : 0 ≤ |RR| * (lam * H) := mul_nonneg hR0 hlH
    rw [hsum]
    linarith [hE'.1, c5'.1]
  · have hhigh' : ∀ u ∈ Icc t1 t2, -N u - -W u ≤ 2 * lam * (-N u - -P u) := by
      intro u hu
      have := hhigh u hu
      rw [show -N u - -W u = W u - N u by ring, show -N u - -P u = P u - N u by ring]
      exact this
    obtain ⟨c1, c2, c3, c4, c5⟩ := h.neg.low hA hH0 hl hl1 ht1 ht2 h12
      (by rw [← g1]; ring) (by rw [← g2]; ring) hhigh'
    refine ⟨c1, le_trans ?_ (neg_le_abs _)⟩
    have c5' := abs_le.1 c5
    have h1 : m * (H / 4) ≤ (1 + TT / 2) * (-N t2 - -N t1) :=
      mul_le_mul hmL c2 (by positivity) (hm.le.trans hmL)
    have h2 : |RR * (P t2 - P t1) / 2| ≤ |RR| * (4 * lam * H) := by
      have hP0 : 0 ≤ P t2 - P t1 := by linarith
      have hc3 : P t2 - P t1 ≤ 8 * lam * H := by linarith
      rw [abs_div, abs_mul, abs_two, abs_of_nonneg hP0]
      have := mul_le_mul_of_nonneg_left hc3 hR0
      linarith
    have h3 := (abs_le.1 h2).2
    have h4 : 0 ≤ |TT| * (lam * H) := mul_nonneg hT0' hlH
    rw [hsum]
    linarith [hE'.2, c5'.2]

end IGBlueprint.Lib.N8_3

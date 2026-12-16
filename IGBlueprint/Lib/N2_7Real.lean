import IGBlueprint.Lib.N2_7Conv

/-!
# Node 2.7: the convergence step in real time (IG.tex 975-990)

`N2_7Conv` works in the clock `τ`. Here the same argument is stated in the real time `s` of a
run, on `[0, t)` (`t` the swallowing time), with the clock `τ s = ∫₀ˢ Y⁻²` and the Brownian
term `Bt s = β (τ s)`. This is the form produced by a time change of the martingale part of
`log Y` (`B̂_u = M_{τ⁻¹ u}`, so `M_s = B̂_{τ s}`). No inverse clock is needed.

Data at a real time `s` (structure `RepR`): as `N2_7Conv.Rep`, with the clock value `τ s`;
the correction integral is `J s = ∫₀ˢ w_1 / Y²`.

* `gap_leR`, `w_leR`: the pointwise bounds;
* `clock_hasDerivAt`, `clock_mono`, `clock_nonneg`: the clock;
* `lower_finiteR`: bounded clock and bounded `Bt` give `Y ≥ m > 0` (lines 983-984);
* `J_bdd_infR`: `τ → ∞`, `Bt/τ → 0` and `c + 2 > 0` give `J` bounded (lines 984-986);
* `not_tendsto_real`: with `Bt = β ∘ τ`, `β` continuous, `β u / u → 0` and `β ≤ 0` at arbitrarily
  late times, `c ≥ 0` forbids `Y → 0` as `s → t⁻` (lines 989-990). Both properties of `β` hold
  almost surely for a Brownian motion (`QuantumZipper.Proofs.Probability.BMLLN.ae_tendsto_div_atTop`,
  `N2_7Calc.ae_frequently_nonpos`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N2_7Real

/-- The pathwise data of the swallowing calculation at the real time `s`, with clock `τ`. -/
structure RepR (a c ε C L : ℝ) (Y X Bt I J R w τ : ℝ → ℝ) (s : ℝ) : Prop where
  pos : 0 < Y s
  le : X s ≤ Y s
  logY : Real.log (Y s) = -a * Bt s + c * τ s + I s + R s
  remLe : |R s| ≤ C
  abel : ε * J s ≤ 2 * J s + I s
  gap : X s < Y s → Real.log (Y s - X s) = L - 2 * τ s - 2 * J s
  wNonneg : 0 ≤ w s
  wEq : 0 < X s → w s = Y s / X s - 1

variable {a c ε C L : ℝ} {Y X Bt I J R w τ : ℝ → ℝ}

theorem gap_leR {s : ℝ} (h : RepR a c ε C L Y X Bt I J R w τ s) :
    1 - X s / Y s ≤ Real.exp (L + C + a * Bt s - (c + 2) * τ s - ε * J s) := by
  rcases h.le.lt_or_eq with hlt | heq
  · have hYX : 0 < Y s - X s := sub_pos.2 hlt
    have e1 : 1 - X s / Y s = Real.exp (Real.log (Y s - X s) - Real.log (Y s)) := by
      rw [Real.exp_sub, Real.exp_log hYX, Real.exp_log h.pos, sub_div, div_self h.pos.ne']
    rw [e1, h.gap hlt, h.logY]
    apply Real.exp_le_exp.2
    have h1 := h.abel
    have h2 := (abs_le.1 h.remLe).1
    linarith
  · rw [heq, div_self h.pos.ne', sub_self]
    exact (Real.exp_pos _).le

theorem w_leR {s : ℝ} (h : RepR a c ε C L Y X Bt I J R w τ s) (hhalf : 1 - X s / Y s ≤ 1 / 2) :
    w s ≤ 2 * (1 - X s / Y s) := by
  have hY := h.pos
  have hXY : Y s ≤ 2 * X s := by
    have h1 : 1 / 2 ≤ X s / Y s := by linarith
    rw [le_div_iff₀ hY] at h1
    linarith
  have hX : 0 < X s := by linarith
  rw [h.wEq hX, div_sub_one hX.ne',
    show 1 - X s / Y s = (Y s - X s) / Y s by rw [sub_div, div_self hY.ne'],
    mul_div_assoc', div_le_div_iff₀ hX hY]
  nlinarith [mul_nonneg (sub_nonneg.2 h.le) (sub_nonneg.2 hXY)]

theorem logY_geR {s Jm : ℝ} (h : RepR a c ε C L Y X Bt I J R w τ s) (hε : 0 < ε) (hJ0 : 0 ≤ J s)
    (hJm : J s ≤ Jm) : -a * Bt s + c * τ s - 2 * Jm - C ≤ Real.log (Y s) := by
  have h1 := h.abel
  have h2 := (abs_le.1 h.remLe).1
  have h3 : 0 ≤ ε * J s := mul_nonneg hε.le hJ0
  rw [h.logY]
  linarith

/-! ## The clock -/

section Clock

variable {t : ℝ}

theorem inv_sq_contOn (hpos : ∀ s ∈ Ico 0 t, 0 < Y s) (hYc : ContinuousOn Y (Ico 0 t)) :
    ContinuousOn (fun r => 1 / Y r ^ 2) (Ico 0 t) :=
  continuousOn_const.div (hYc.pow 2) fun r hr => pow_ne_zero 2 (hpos r hr).ne'

theorem inv_sq_int (hpos : ∀ s ∈ Ico 0 t, 0 < Y s) (hYc : ContinuousOn Y (Ico 0 t)) :
    ∀ s ∈ Ico 0 t, IntervalIntegrable (fun r => 1 / Y r ^ 2) volume 0 s := fun s hs =>
  ContinuousOn.intervalIntegrable_of_Icc hs.1
    ((inv_sq_contOn hpos hYc).mono (Icc_subset_Ico_right hs.2))

theorem clock_hasDerivAt (hpos : ∀ s ∈ Ico 0 t, 0 < Y s) (hYc : ContinuousOn Y (Ico 0 t))
    (htau : ∀ s ∈ Ico 0 t, τ s = ∫ r in (0 : ℝ)..s, 1 / Y r ^ 2) {r : ℝ} (hr : r ∈ Ioo 0 t) :
    HasDerivAt τ (1 / Y r ^ 2) r := by
  have hc := (inv_sq_contOn hpos hYc).mono (Ioo_subset_Ico_self (a := (0 : ℝ)) (b := t))
  have h := intervalIntegral.integral_hasDerivAt_right (inv_sq_int hpos hYc r ⟨hr.1.le, hr.2⟩)
    (hc.stronglyMeasurableAtFilter isOpen_Ioo r hr) (hc.continuousAt (isOpen_Ioo.mem_nhds hr))
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hr] with u hu using htau u ⟨hu.1.le, hu.2⟩

theorem clock_contOn (hpos : ∀ s ∈ Ico 0 t, 0 < Y s) (hYc : ContinuousOn Y (Ico 0 t))
    (htau : ∀ s ∈ Ico 0 t, τ s = ∫ r in (0 : ℝ)..s, 1 / Y r ^ 2) : ContinuousOn τ (Ioo 0 t) :=
  fun r hr => (clock_hasDerivAt hpos hYc htau hr).continuousAt.continuousWithinAt

theorem inv_sq_nonneg' : ∀ s ∈ Ico (0 : ℝ) t, 0 ≤ 1 / Y s ^ 2 := fun s _ => by positivity

theorem clock_mono (hpos : ∀ s ∈ Ico 0 t, 0 < Y s) (hYc : ContinuousOn Y (Ico 0 t))
    (htau : ∀ s ∈ Ico 0 t, τ s = ∫ r in (0 : ℝ)..s, 1 / Y r ^ 2) {s₁ s₂ : ℝ} (h1 : s₁ ∈ Ico 0 t)
    (h2 : s₂ ∈ Ico 0 t) (h12 : s₁ ≤ s₂) : τ s₁ ≤ τ s₂ :=
  N2_7Conv.J_mono htau (inv_sq_int hpos hYc) inv_sq_nonneg' h1 h2 h12

theorem clock_nonneg (htau : ∀ s ∈ Ico 0 t, τ s = ∫ r in (0 : ℝ)..s, 1 / Y r ^ 2) (ht : 0 < t)
    {s : ℝ} (hs : s ∈ Ico 0 t) : 0 ≤ τ s :=
  N2_7Conv.J_nonneg htau inv_sq_nonneg' ⟨le_rfl, ht⟩ hs hs.1

end Clock

/-! ## Finite clock -/

theorem lower_finiteR {t T M : ℝ} (ht : 0 < t) (hε : 0 < ε)
    (hrep : ∀ s ∈ Ico 0 t, RepR a c ε C L Y X Bt I J R w τ s)
    (hYc : ContinuousOn Y (Ico 0 t))
    (htau : ∀ s ∈ Ico 0 t, τ s = ∫ r in (0 : ℝ)..s, 1 / Y r ^ 2)
    (hJ : ∀ s ∈ Ico 0 t, J s = ∫ r in (0 : ℝ)..s, w r / Y r ^ 2)
    (hint : ∀ s ∈ Ico 0 t, IntervalIntegrable (fun r => w r / Y r ^ 2) volume 0 s)
    (hτb : ∀ s ∈ Ico 0 t, τ s ≤ T) (hB : ∀ s ∈ Ico 0 t, |Bt s| ≤ M) :
    ∃ m > 0, ∀ s ∈ Ico 0 t, m ≤ Y s := by
  have hpos : ∀ s ∈ Ico 0 t, 0 < Y s := fun s hs => (hrep s hs).pos
  have hwd : ∀ s ∈ Ico 0 t, 0 ≤ w s / Y s ^ 2 := fun s hs =>
    div_nonneg (hrep s hs).wNonneg (sq_nonneg _)
  have hτ0 : ∀ s ∈ Ico 0 t, 0 ≤ τ s := fun s hs => clock_nonneg htau ht hs
  have haB : ∀ s ∈ Ico 0 t, |a * Bt s| ≤ |a| * M := fun s hs => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hB s hs) (abs_nonneg a)
  have hcτ : ∀ d : ℝ, ∀ s ∈ Ico 0 t, |d * τ s| ≤ |d| * T := fun d s hs => by
    rw [abs_mul, abs_of_nonneg (hτ0 s hs)]
    exact mul_le_mul_of_nonneg_left (hτb s hs) (abs_nonneg d)
  set K := L + C + |a| * M + |c + 2| * T with hK
  set Λ := (K + Real.log 2) / ε with hΛ
  obtain ⟨Jm, hJm⟩ : ∃ Jm, ∀ s ∈ Ico 0 t, J s ≤ Jm := by
    by_cases hall : ∀ s ∈ Ico 0 t, J s ≤ Λ
    · exact ⟨Λ, hall⟩
    push_neg at hall
    obtain ⟨s₀, hs₀, hΛs₀⟩ := hall
    refine ⟨J s₀ + T, fun s hs => ?_⟩
    have hT0 : 0 ≤ T := (hτ0 s₀ hs₀).trans (hτb s₀ hs₀)
    rcases le_total s s₀ with hle | hle
    · have := N2_7Conv.J_mono hJ hint hwd hs hs₀ hle
      linarith
    · have hb : ∀ r ∈ Icc s₀ s, w r / Y r ^ 2 ≤ 1 / Y r ^ 2 := by
        intro r hr
        have hrS : r ∈ Ico 0 t := Set.Icc_subset (Ico 0 t) hs₀ hs hr
        have hrr := hrep r hrS
        have hJr : Λ < J r := lt_of_lt_of_le hΛs₀ (N2_7Conv.J_mono hJ hint hwd hs₀ hrS hr.1)
        rw [hΛ] at hJr
        have hεJ : K + Real.log 2 ≤ ε * J r := (div_le_iff₀' hε).1 hJr.le
        have h1 := gap_leR hrr
        have h2 := (abs_le.1 (haB r hrS)).2
        have h3 := (abs_le.1 (hcτ (c + 2) r hrS)).1
        have h4 : Real.exp (L + C + a * Bt r - (c + 2) * τ r - ε * J r) ≤ 1 / 2 := by
          rw [← N2_7Conv.exp_neg_log_two]
          apply Real.exp_le_exp.2
          rw [hK] at hεJ
          linarith
        have h5 := w_leR hrr (h1.trans h4)
        have hw1 : w r ≤ 1 := by linarith
        exact (div_le_div_iff_of_pos_right (pow_pos hrr.pos 2)).2 hw1
      have h6 := N2_7Conv.J_le_add hJ hint hs₀ hs hle hb
        ((inv_sq_int hpos hYc s₀ hs₀).symm.trans (inv_sq_int hpos hYc s hs))
      have h7 := N2_7Conv.J_sub htau (inv_sq_int hpos hYc) hs₀ hs
      have h8 := hτb s hs
      have h9 := hτ0 s₀ hs₀
      linarith
  set K' := |a| * M + |c| * T + 2 * Jm + C with hK'
  refine ⟨Real.exp (-K'), Real.exp_pos _, fun s hs => ?_⟩
  have hr := hrep s hs
  have hl := logY_geR hr hε (N2_7Conv.J_nonneg hJ hwd ⟨le_rfl, ht⟩ hs hs.1) (hJm s hs)
  have h2 := (abs_le.1 (haB s hs)).2
  have h3 := (abs_le.1 (hcτ c s hs)).1
  calc Real.exp (-K') ≤ Real.exp (Real.log (Y s)) := Real.exp_le_exp.2 (by rw [hK']; linarith)
    _ = Y s := Real.exp_log hr.pos

/-! ## Infinite clock -/

theorem J_bdd_infR {t : ℝ} (ht : 0 < t) (hε : 0 < ε) (hc : 0 < c + 2)
    (hrep : ∀ s ∈ Ico 0 t, RepR a c ε C L Y X Bt I J R w τ s)
    (hYc : ContinuousOn Y (Ico 0 t))
    (htau : ∀ s ∈ Ico 0 t, τ s = ∫ r in (0 : ℝ)..s, 1 / Y r ^ 2)
    (hJ : ∀ s ∈ Ico 0 t, J s = ∫ r in (0 : ℝ)..s, w r / Y r ^ 2)
    (hint : ∀ s ∈ Ico 0 t, IntervalIntegrable (fun r => w r / Y r ^ 2) volume 0 s)
    (hτ : Tendsto τ (𝓝[<] t) atTop) (hB : Tendsto (fun s => Bt s / τ s) (𝓝[<] t) (𝓝 0)) :
    ∃ Jm, ∀ s ∈ Ico 0 t, J s ≤ Jm := by
  have hpos : ∀ s ∈ Ico 0 t, 0 < Y s := fun s hs => (hrep s hs).pos
  have hwd : ∀ s ∈ Ico 0 t, 0 ≤ w s / Y s ^ 2 := fun s hs =>
    div_nonneg (hrep s hs).wNonneg (sq_nonneg _)
  set δ := (c + 2) / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have ha1 : 0 < |a| + 1 := by positivity
  set T₂ := max 1 ((L + C + Real.log 2) / δ) with hT₂
  have hev : ∀ᶠ s in 𝓝[<] t, T₂ ≤ τ s ∧ dist (Bt s / τ s) 0 < δ / (|a| + 1) :=
    (tendsto_atTop.1 hτ T₂).and (Metric.tendsto_nhds.1 hB _ (div_pos hδ0 ha1))
  obtain ⟨l, hl, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hev
  have hlt : max l 0 < t := max_lt hl ht
  set s₁ := (max l 0 + t) / 2 with hs₁
  have hs₁l : max l 0 < s₁ := by rw [hs₁]; linarith
  have hs₁t : s₁ < t := by rw [hs₁]; linarith
  have hs₁0 : 0 < s₁ := lt_of_le_of_lt (le_max_right _ _) hs₁l
  have hs₁S : s₁ ∈ Ico 0 t := ⟨hs₁0.le, hs₁t⟩
  have hgood : ∀ s, s₁ ≤ s → s < t → T₂ ≤ τ s ∧ dist (Bt s / τ s) 0 < δ / (|a| + 1) :=
    fun s h1 h2 => hsub ⟨lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hs₁l h1), h2⟩
  set K := 2 * Real.exp (L + C) with hK
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  -- the late bound on the density
  have hwb : ∀ r, s₁ ≤ r → r < t → w r / Y r ^ 2 ≤ K * Real.exp (-δ * τ r) / Y r ^ 2 := by
    intro r h1 h2
    have hrS : r ∈ Ico 0 t := ⟨hs₁0.le.trans h1, h2⟩
    have hrr := hrep r hrS
    obtain ⟨hT, hd⟩ := hgood r h1 h2
    have hτpos : 0 < τ r := lt_of_lt_of_le one_pos (le_trans (le_max_left _ _) hT)
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hτpos, div_lt_iff₀ hτpos] at hd
    have hd1 : a * Bt r ≤ |a| * |Bt r| := by rw [← abs_mul]; exact le_abs_self _
    have hd2 : |a| * |Bt r| ≤ (|a| + 1) * |Bt r| :=
      mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    have hd3 : (|a| + 1) * |Bt r| ≤ (|a| + 1) * (δ / (|a| + 1) * τ r) :=
      mul_le_mul_of_nonneg_left hd.le ha1.le
    have hd4 : (|a| + 1) * (δ / (|a| + 1) * τ r) = δ * τ r := by
      rw [← mul_assoc, mul_div_cancel₀ δ ha1.ne']
    have hJr : 0 ≤ J r := N2_7Conv.J_nonneg hJ hwd ⟨le_rfl, ht⟩ hrS hrS.1
    have hεJ : 0 ≤ ε * J r := mul_nonneg hε.le hJr
    have h1' := gap_leR hrr
    have hexp : Real.exp (L + C + a * Bt r - (c + 2) * τ r - ε * J r) ≤
        Real.exp (L + C - δ * τ r) := by
      apply Real.exp_le_exp.2
      have : (c + 2) * τ r = 2 * (δ * τ r) := by rw [hδ]; ring
      linarith
    have hs2 : (L + C + Real.log 2) / δ ≤ τ r := le_trans (le_max_right _ _) hT
    have hhalf : Real.exp (L + C - δ * τ r) ≤ 1 / 2 := by
      rw [← N2_7Conv.exp_neg_log_two]
      apply Real.exp_le_exp.2
      have := (div_le_iff₀' hδ0).1 hs2
      linarith
    have h5 := w_leR hrr (h1'.trans (hexp.trans hhalf))
    have e : Real.exp (L + C - δ * τ r) = Real.exp (L + C) * Real.exp (-δ * τ r) := by
      rw [← Real.exp_add]; ring_nf
    rw [e] at hexp
    have hw' : w r ≤ K * Real.exp (-δ * τ r) := by rw [hK]; linarith
    exact (div_le_div_iff_of_pos_right (pow_pos hrr.pos 2)).2 hw'
  have hτc := clock_contOn hpos hYc htau
  refine ⟨J s₁ + K / δ * Real.exp (-δ * τ s₁), fun s hs => ?_⟩
  have hKδ : 0 ≤ K / δ * Real.exp (-δ * τ s₁) :=
    mul_nonneg (div_nonneg hK0 hδ0.le) (Real.exp_pos _).le
  rcases le_total s s₁ with hle | hle
  · have := N2_7Conv.J_mono hJ hint hwd hs hs₁S hle
    linarith
  · have hsub2 : Icc s₁ s ⊆ Ioo 0 t := fun r hr => ⟨lt_of_lt_of_le hs₁0 hr.1, lt_of_le_of_lt hr.2 hs.2⟩
    have hsub3 : Icc s₁ s ⊆ Ico 0 t := fun r hr => Ioo_subset_Ico_self (hsub2 hr)
    have hτc' : ContinuousOn τ (Icc s₁ s) := hτc.mono hsub2
    have hYc' : ContinuousOn Y (Icc s₁ s) := hYc.mono hsub3
    have hgc : ContinuousOn (fun r => K * Real.exp (-δ * τ r) / Y r ^ 2) (Icc s₁ s) :=
      (continuousOn_const.mul ((continuousOn_const.mul hτc').rexp)).div (hYc'.pow 2)
        fun r hr => pow_ne_zero 2 (hpos r (hsub3 hr)).ne'
    have hgi : IntervalIntegrable (fun r => K * Real.exp (-δ * τ r) / Y r ^ 2) volume s₁ s :=
      hgc.intervalIntegrable_of_Icc hle
    have hle2 := N2_7Conv.J_le_add hJ hint hs₁S hs hle (fun r hr => hwb r hr.1 (lt_of_le_of_lt hr.2 hs.2))
      hgi
    have hderiv : ∀ r ∈ Ioo s₁ s, HasDerivAt (fun r => -(K / δ) * Real.exp (-δ * τ r))
        (K * Real.exp (-δ * τ r) / Y r ^ 2) r := by
      intro r hr
      have hr' : r ∈ Ioo 0 t := hsub2 (Ioo_subset_Icc_self hr)
      have h1 : HasDerivAt (fun y => -δ * τ y) (-δ * (1 / Y r ^ 2)) r :=
        (clock_hasDerivAt hpos hYc htau hr').const_mul (-δ)
      have h2 : HasDerivAt (fun y => Real.exp (-δ * τ y))
          (Real.exp (-δ * τ r) * (-δ * (1 / Y r ^ 2))) r := h1.exp
      have h3 : HasDerivAt (fun y => -(K / δ) * Real.exp (-δ * τ y))
          (-(K / δ) * (Real.exp (-δ * τ r) * (-δ * (1 / Y r ^ 2)))) r := h2.const_mul _
      refine h3.congr_deriv ?_
      rw [show -(K / δ) * (Real.exp (-δ * τ r) * (-δ * (1 / Y r ^ 2))) =
          K * Real.exp (-δ * τ r) / Y r ^ 2 * (δ / δ) by ring, div_self hδ0.ne', mul_one]
    have hfc : ContinuousOn (fun r => -(K / δ) * Real.exp (-δ * τ r)) (Icc s₁ s) :=
      continuousOn_const.mul ((continuousOn_const.mul hτc').rexp)
    have hint2 : ∫ r in s₁..s, K * Real.exp (-δ * τ r) / Y r ^ 2 =
        -(K / δ) * Real.exp (-δ * τ s) - -(K / δ) * Real.exp (-δ * τ s₁) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle hfc hderiv hgi
    have h0 : 0 ≤ K / δ * Real.exp (-δ * τ s) :=
      mul_nonneg (div_nonneg hK0 hδ0.le) (Real.exp_pos _).le
    have hle3 : J s ≤ J s₁ + ∫ r in s₁..s, K * Real.exp (-δ * τ r) / Y r ^ 2 := hle2
    rw [hint2] at hle3
    linarith

/-! ## Conclusion -/

/-- **Steps 4-5 in real time.** If `Bt = β ∘ τ` with `β` continuous, `β u / u → 0` and `β ≤ 0`
at arbitrarily late values, and `c ≥ 0`, then `Y` does not tend to `0` at the end `t` of `[0, t)`. -/
theorem not_tendsto_real {t : ℝ} (ht : 0 < t) (hε : 0 < ε) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hrep : ∀ s ∈ Ico 0 t, RepR a c ε C L Y X Bt I J R w τ s)
    (hYc : ContinuousOn Y (Ico 0 t))
    (htau : ∀ s ∈ Ico 0 t, τ s = ∫ r in (0 : ℝ)..s, 1 / Y r ^ 2)
    (hJ : ∀ s ∈ Ico 0 t, J s = ∫ r in (0 : ℝ)..s, w r / Y r ^ 2)
    (hint : ∀ s ∈ Ico 0 t, IntervalIntegrable (fun r => w r / Y r ^ 2) volume 0 s)
    {β : ℝ → ℝ} (hβc : Continuous β) (hBt : ∀ s ∈ Ico 0 t, Bt s = β (τ s))
    (hβ : Tendsto (fun u => β u / u) atTop (𝓝 0)) (hneg : ∀ U, ∃ u, U < u ∧ β u ≤ 0) :
    ¬ Tendsto Y (𝓝[<] t) (𝓝 0) := by
  intro hY
  have hpos : ∀ s ∈ Ico 0 t, 0 < Y s := fun s hs => (hrep s hs).pos
  have hwd : ∀ s ∈ Ico 0 t, 0 ≤ w s / Y s ^ 2 := fun s hs =>
    div_nonneg (hrep s hs).wNonneg (sq_nonneg _)
  have hτ0 : ∀ s ∈ Ico 0 t, 0 ≤ τ s := fun s hs => clock_nonneg htau ht hs
  by_cases hbd : ∃ T, ∀ s ∈ Ico 0 t, τ s ≤ T
  · -- bounded clock
    obtain ⟨T, hT⟩ := hbd
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
      hβc.continuousOn
    have hB : ∀ s ∈ Ico 0 t, |Bt s| ≤ M := fun s hs => by
      rw [hBt s hs, ← Real.norm_eq_abs]
      exact hM _ ⟨hτ0 s hs, hT s hs⟩
    obtain ⟨m, hm, hmY⟩ := lower_finiteR ht hε hrep hYc htau hJ hint hT hB
    have h1 : ∀ᶠ s in 𝓝[<] t, Y s < m := hY.eventually (Iio_mem_nhds hm)
    have h2 : ∀ᶠ s in 𝓝[<] t, s ∈ Ioo 0 t := Ioo_mem_nhdsLT ht
    obtain ⟨s, hs1, hs2⟩ := (h1.and h2).exists
    exact absurd (hmY s ⟨hs2.1.le, hs2.2⟩) (not_le.2 hs1)
  · -- unbounded clock
    push_neg at hbd
    have hτ : Tendsto τ (𝓝[<] t) atTop := by
      refine tendsto_atTop.2 fun U => ?_
      obtain ⟨s₀, hs₀, hU⟩ := hbd U
      filter_upwards [Ioo_mem_nhdsLT hs₀.2] with s hs
      exact hU.le.trans (clock_mono hpos hYc htau hs₀ ⟨hs₀.1.trans hs.1.le, hs.2⟩ hs.1.le)
    have hB : Tendsto (fun s => Bt s / τ s) (𝓝[<] t) (𝓝 0) := by
      refine (hβ.comp hτ).congr' ?_
      filter_upwards [Ioo_mem_nhdsLT ht] with s hs
      show β (τ s) / τ s = Bt s / τ s
      rw [hBt s ⟨hs.1.le, hs.2⟩]
    obtain ⟨Jm, hJm⟩ := J_bdd_infR ht hε (by linarith) hrep hYc htau hJ hint hτ hB
    have hev : ∀ᶠ s in 𝓝[<] t, Y s < Real.exp (-(2 * Jm + C)) :=
      hY.eventually (Iio_mem_nhds (Real.exp_pos _))
    obtain ⟨l, hl, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hev
    have hlt : max l 0 < t := max_lt hl ht
    set s₀ := (max l 0 + t) / 2 with hs₀
    have hs₀l : max l 0 < s₀ := by rw [hs₀]; linarith
    have hs₀t : s₀ < t := by rw [hs₀]; linarith
    have hs₀0 : 0 < s₀ := lt_of_le_of_lt (le_max_right _ _) hs₀l
    obtain ⟨u, hu, hβu⟩ := hneg (τ s₀)
    obtain ⟨s₂, hs₂, hus₂⟩ := hbd u
    have hs02 : s₀ ≤ s₂ := by
      by_contra hcon
      have := clock_mono hpos hYc htau hs₂ ⟨hs₀0.le, hs₀t⟩ (not_le.1 hcon).le
      linarith
    have hτc : ContinuousOn τ (Icc s₀ s₂) := (clock_contOn hpos hYc htau).mono
      fun r hr => ⟨lt_of_lt_of_le hs₀0 hr.1, lt_of_le_of_lt hr.2 hs₂.2⟩
    obtain ⟨s, hs, hτs⟩ := intermediate_value_Icc hs02 hτc ⟨hu.le, hus₂.le⟩
    have hsS : s ∈ Ico 0 t := ⟨hs₀0.le.trans hs.1, lt_of_le_of_lt hs.2 hs₂.2⟩
    have hYs := hsub ⟨lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hs₀l hs.1), hsS.2⟩
    have hr := hrep s hsS
    have hl' := logY_geR hr hε (N2_7Conv.J_nonneg hJ hwd ⟨le_rfl, ht⟩ hsS hsS.1) (hJm s hsS)
    have hBs : Bt s ≤ 0 := by rw [hBt s hsS, hτs]; exact hβu
    have h1 : 0 ≤ -a * Bt s := by nlinarith [mul_nonneg ha (neg_nonneg.2 hBs)]
    have h2 : 0 ≤ c * τ s := mul_nonneg hc (hτ0 s hsS)
    have hge : Real.exp (-(2 * Jm + C)) ≤ Y s :=
      calc Real.exp (-(2 * Jm + C)) ≤ Real.exp (Real.log (Y s)) :=
            Real.exp_le_exp.2 (by linarith)
        _ = Y s := Real.exp_log hr.pos
    exact absurd hYs (not_lt.2 hge)

end IGBlueprint.Lib.N2_7Real

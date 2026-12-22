import IGBlueprint.Lib.ExtYuFlowEv
import IGBlueprint.Lib.ExtYuFlowInc
import IGBlueprint.Lib.ExtYuFlowCore

/-! # Two solutions of the same force system have close side ratios at all late times -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open QuantumZipper (drive)
open QuantumZipper.RS (CPath canonBM)

namespace IGBlueprint.Lib.ExtYuFlow

open IGBlueprint.Lib.ExtYuOne
open IGBlueprint.Lib.ExtZhan (UP)

theorem div_close {a b a' b' m e : ℝ} (h0 : 0 ≤ a') (h1 : a' ≤ b') (hm0 : 0 < m) (hm : m ≤ b')
    (h2 : |a - a'| ≤ e) (h3 : |b - b'| ≤ e) (h4 : 2 * e ≤ m) : |a / b - a' / b'| ≤ 4 * e / m := by
  have hb' : 0 < b' := hm0.trans_le hm
  have he : 0 ≤ e := (abs_nonneg _).trans h2
  have hb : m / 2 ≤ b := by linarith [(abs_le.1 h3).1]
  have hb0 : 0 < b := by linarith
  have e1 : a / b - a' / b' = ((a - a') + a' / b' * (b' - b)) / b := by field_simp; ring
  have hr : |a' / b'| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg h0 hb'.le)]; exact (div_le_one hb').2 h1
  have h5 : |(a - a') + a' / b' * (b' - b)| ≤ 2 * e := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_sub_comm b' b]
    have := mul_le_mul hr h3 (abs_nonneg _) zero_le_one
    linarith
  rw [e1, abs_div, abs_of_pos hb0, div_le_div_iff₀ hb0 hm0]
  nlinarith [mul_le_mul h5 hb (by positivity) (by positivity)]

theorem exp_lip {H H' M : ℝ} (hH : H ≤ M) (hH' : H' ≤ M) :
    |Real.exp H - Real.exp H'| ≤ Real.exp M * |H - H'| := by
  have key : ∀ p q : ℝ, p ≤ q → q ≤ M → Real.exp q - Real.exp p ≤ Real.exp M * (q - p) := by
    intro p q hpq hq
    have h1 : Real.exp p = Real.exp q * Real.exp (-(q - p)) := by rw [← Real.exp_add]; ring_nf
    have h2 := Real.add_one_le_exp (-(q - p))
    have h3 := Real.exp_le_exp.2 hq
    have h4 := Real.exp_pos q
    calc Real.exp q - Real.exp p = Real.exp q * (1 - Real.exp (-(q - p))) := by rw [h1]; ring
      _ ≤ Real.exp q * (q - p) := mul_le_mul_of_nonneg_left (by linarith) h4.le
      _ ≤ _ := mul_le_mul_of_nonneg_right h3 (by linarith)
  rcases le_total H H' with h | h
  · rw [abs_sub_comm, abs_sub_comm H, abs_of_nonneg (by linarith [Real.exp_le_exp.2 h]),
      abs_of_nonneg (by linarith : 0 ≤ H' - H)]
    exact key H H' h hH'
  · rw [abs_of_nonneg (by linarith [Real.exp_le_exp.2 h]), abs_of_nonneg (by linarith : 0 ≤ H - H')]
    exact key H' H h hH

theorem mul_close {N N' H H' x e M h : ℝ} (hx : 0 < x) (h0 : 0 ≤ N') (h1 : N' ≤ x) (hN : |N - N'| ≤ e)
    (hH : H ≤ M) (hH' : H' ≤ M) (hh : |H - H'| ≤ h) :
    |N / x * Real.exp H - N' / x * Real.exp H'| ≤ Real.exp M * (e / x + h) := by
  have e1 : N / x * Real.exp H - N' / x * Real.exp H' =
      (N - N') / x * Real.exp H + N' / x * (Real.exp H - Real.exp H') := by ring
  have hr : |N' / x| ≤ 1 := by rw [abs_of_nonneg (div_nonneg h0 hx.le)]; exact (div_le_one hx).2 h1
  have h2 : |Real.exp H - Real.exp H'| ≤ Real.exp M * h :=
    (exp_lip hH hH').trans (mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le)
  rw [e1]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_div, abs_of_pos hx, abs_of_pos (Real.exp_pos H), mul_add, mul_comm (Real.exp M)]
  refine add_le_add ?_ ?_
  · have he : 0 ≤ e / x := div_nonneg ((abs_nonneg _).trans hN) hx.le
    gcongr
  · have := mul_le_mul hr h2 (abs_nonneg _) zero_le_one
    linarith

theorem sq_close {y y' S e : ℝ} (hy : 0 < y) (hy' : 0 < y') (h1 : 1 / y ≤ S) (h2 : 1 / y' ≤ S)
    (h : |y - y'| ≤ e) : |2 / y ^ 2 - 2 / y' ^ 2| ≤ 4 * S ^ 3 * e := by
  have hS : 0 ≤ S := (one_div_pos.2 hy).le.trans h1
  have e1 : 2 / y ^ 2 - 2 / y' ^ 2 = -(2 * ((y - y') * (1 / y * (1 / y')) * (1 / y + 1 / y'))) := by
    field_simp; ring
  have p1 : 0 < 1 / y := one_div_pos.2 hy
  have p2 : 0 < 1 / y' := one_div_pos.2 hy'
  rw [e1, abs_neg, abs_mul, abs_two, abs_mul, abs_mul, abs_of_pos (mul_pos p1 p2), abs_of_pos (add_pos p1 p2)]
  have he : 0 ≤ e := (abs_nonneg _).trans h
  calc 2 * (|y - y'| * (1 / y * (1 / y')) * (1 / y + 1 / y')) ≤ 2 * (e * (S * S) * (S + S)) := by gcongr
    _ = _ := by ring

/-- The deterministic estimate behind `close`. -/
theorem det {β Z p W U V Yu Yv W' U' V' Yu' Yv' : ℝ → ℝ}
    {r₀ r₁ T S δ x₀ x₁ u v u' v' s ε η a e m : ℝ} (h0 : 0 ≤ r₀) (hZ : Tk β 0 Z) (hS : 0 ≤ S) (hT : 0 < T)
    (ha : 0 < a) (hau : a ≤ u / 2) (ha1 : a ≤ 1 / 2)
    (hbox : ∀ t ∈ Icc 0 T, 1 / max (Z t) (a - β t) ≤ S) (hJ : ∫ r in (0 : ℝ)..T, 1 / Z r ≤ S)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (htail : ∀ t, T ≤ t → ∫ r in T..t, Z r ^ (-(2 + s)) ≤ ε)
    (hu : 0 < u) (huv : u < v) (hδ1 : δ ≤ 1 / 2) (hδu : δ ≤ u / 4) (hδv : δ ≤ (v - u) / 4)
    (he : e = (1 + 2 * cW r₀ r₁ S T) * δ) (hm : m = v * Real.exp (-(2 * S * S)))
    (c1 : 2 * (2 * e) ≤ m) (c2 : 4 * (2 * e) / m ≤ η / 3)
    (c3 : Real.exp (2 * S ^ 2 * T) * (2 * e / u + 4 * S ^ 3 * e * T) ≤ η / 3)
    (c4 : 2 * (v + 1) ^ s * ε ≤ η / 3)
    (hW : Pushed β (fun s => r₀ / U s + r₁ / V s + p s) W) (hU : Tk W x₀ U) (hV : Tk W x₁ V)
    (hYu : Tk W u' Yu) (hYv : Tk W v' Yv) (hW' : Pushed β (fun s => r₀ / U' s + r₁ / V' s) W')
    (hU' : Tk W' 0 U') (hV' : Tk W' 1 V') (hYu' : Tk W' u Yu') (hYv' : Tk W' v Yv')
    (hp : IntervalIntegrable p volume 0 T) (hpδ : ∫ s in (0 : ℝ)..T, |p s| ≤ δ)
    (hx₀ : 0 ≤ x₀) (hx₀δ : x₀ ≤ δ) (hx₁ : |x₁ - 1| ≤ δ) (hu' : |u' - u| ≤ δ) (hv' : |v' - v| ≤ δ) :
    ∀ t, T ≤ t → |rq U Yu Yv t - rq U' Yu' Yv' t| ≤ η ∧
      (x₀ = 0 → u' = u → |dq U Yu t - dq U' Yu' t| ≤ η) := by
  have hv : 0 < v := hu.trans huv
  have hδ : 0 ≤ δ := hx₀.trans hx₀δ
  obtain ⟨a1, a2⟩ := abs_le.1 hx₁
  obtain ⟨a3, a4⟩ := abs_le.1 hu'
  obtain ⟨a5, a6⟩ := abs_le.1 hv'
  have hTT : T ∈ Icc 0 T := ⟨hT.le, le_rfl⟩
  have hD := core h0 hT.le hS hW hU hV hW' hU' hV' hp hpδ hx₀ hx₀δ hx₁
    (low_inv hW hZ hV ha (by linarith) hbox) (low_inv hW' hZ hV' ha (by linarith) hbox)
  have hlip : ∀ {y y' : ℝ} {Y Y' : ℝ → ℝ}, Tk W y Y → Tk W' y' Y' → |y - y'| ≤ δ →
      ∀ t ∈ Icc 0 T, |Y t - Y' t| ≤ e := fun h1 h2 h3 t ht => by
    refine (lip h1 h2 hT.le hD t ht).trans ?_
    rw [he]; linarith
  have hZU : ∀ t, 0 ≤ t → Z t ≤ U t := fun t ht => mono hW hx₀ hZ hU ht
  have hZU' : ∀ t, 0 ≤ t → Z t ≤ U' t := fun t ht => mono hW' le_rfl hZ hU' ht
  have hUU := hlip hU hU' (by rw [sub_zero, abs_of_nonneg hx₀]; exact hx₀δ) T hTT
  have huu := hlip hYu hYu' hu'
  have hvv := hlip hYv hYv' hv' T hTT
  have hsub : ∀ {p q p' q' : ℝ}, |p - p'| ≤ e → |q - q'| ≤ e → |(p - q) - (p' - q')| ≤ 2 * e :=
    fun {p q p' q'} h1 h2 => by
      rw [show (p - q) - (p' - q') = (p - p') - (q - q') by ring]
      exact (abs_sub _ _).trans (by linarith)
  have hm0 : 0 < m := by rw [hm]; positivity
  intro t ht
  constructor
  · -- the side ratio
    have i1 := rq_inc hZ hZU hU hYu hYv hx₀ (by linarith) (by linarith) (L := v + 1) (by linarith) hs hs1 hT
      ht (htail t ht)
    have i2 := rq_inc hZ hZU' hU' hYu' hYv' le_rfl hu huv (L := v + 1) (by linarith) hs hs1 hT ht (htail t ht)
    have hgu := gap_bd hU' hYu' le_rfl hu hT.le
    have hguv := gap_bd hYu' hYv' hu.le huv hT.le
    obtain ⟨g1, g2⟩ := gap hU' hYv' hv hT.le
    have hmb : m ≤ Yv' T - U' T := by
      rw [g2, hm, sub_zero]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) hv.le
      have h1 : ∫ r in (0 : ℝ)..T, 2 / (U' r * Yv' r) ≤ ∫ r in (0 : ℝ)..T, 2 * S * (1 / Z r) := by
        refine intervalIntegral.integral_mono_on_of_le_Ioo hT.le g1 ((hZ.int T hT.le).const_mul _) fun r hr => ?_
        have q1 := hZ.pos r hr.1
        have q2 := one_div_le_one_div_of_le q1 (hZU' r hr.1.le)
        obtain ⟨q3, q4⟩ := low_inv hW' hZ hYv' ha (by linarith) hbox r ⟨hr.1.le, hr.2.le⟩
        have q5 := one_div_pos.2 (hU'.pos r hr.1)
        have q6 := one_div_pos.2 q3
        calc 2 / (U' r * Yv' r) = 2 * (1 / Yv' r) * (1 / U' r) := by
              simp only [div_eq_mul_inv, mul_inv]; ring
          _ ≤ 2 * S * (1 / Z r) := by gcongr
      rw [intervalIntegral.integral_const_mul] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hJ (by positivity))
    have i3 := div_close (a := Yu T - U T) (b := Yv T - U T) hgu.1.le
      (by linarith : Yu' T - U' T ≤ Yv' T - U' T) hm0 hmb (hsub (huu T hTT) hUU) (hsub hvv hUU) c1
    change |rq U Yu Yv T - rq U' Yu' Yv' T| ≤ _ at i3
    have := abs_le.1 (i1.trans c4)
    have := abs_le.1 (i2.trans c4)
    have := abs_le.1 (i3.trans c2)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · -- the side derivative
    rintro rfl rfl
    have i1 := dq_inc hZ hZU hU hYu hu (L := v + 1) (by linarith) hs hs1 hT ht (htail t ht)
    have i2 := dq_inc hZ hZU' hU' hYu' hu (L := v + 1) (by linarith) hs hs1 hT ht (htail t ht)
    obtain ⟨j1, -, f1⟩ := dq_form hU hYu hu hT.le
    obtain ⟨j2, -, f2⟩ := dq_form hU' hYu' hu hT.le
    have hg := gap_bd hU' hYu' le_rfl hu hT.le
    have b1 := low_inv hW hZ hYu ha (by linarith) hbox
    have b2 := low_inv hW' hZ hYu' ha (by linarith) hbox
    have hbd : ∀ {Y : ℝ → ℝ}, IntervalIntegrable (fun s => 2 / Y s ^ 2) volume 0 T →
        (∀ t ∈ Icc 0 T, 0 < Y t ∧ 1 / Y t ≤ S) → ∫ s in (0 : ℝ)..T, 2 / Y s ^ 2 ≤ 2 * S ^ 2 * T := by
      intro Y hi hb
      have h1 : ∫ s in (0 : ℝ)..T, 2 / Y s ^ 2 ≤ ∫ s in (0 : ℝ)..T, 2 * S ^ 2 := by
        refine intervalIntegral.integral_mono_on hT.le hi intervalIntegrable_const fun r hr => ?_
        obtain ⟨q1, q2⟩ := hb r hr
        have := one_div_pos.2 q1
        calc 2 / Y r ^ 2 = 2 * (1 / Y r) ^ 2 := by rw [one_div, inv_pow, div_eq_mul_inv]
          _ ≤ 2 * S ^ 2 := by gcongr
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm] at h1
      exact h1
    have hH : |(∫ s in (0 : ℝ)..T, 2 / Yu s ^ 2) - ∫ s in (0 : ℝ)..T, 2 / Yu' s ^ 2| ≤ 4 * S ^ 3 * e * T := by
      rw [← intervalIntegral.integral_sub j1 j2]
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := T)
        (f := fun s => 2 / Yu s ^ 2 - 2 / Yu' s ^ 2) (C := 4 * S ^ 3 * e) fun r hr => by
          rw [uIoc_of_le hT.le] at hr
          have hr' : r ∈ Icc 0 T := ⟨hr.1.le, hr.2⟩
          exact sq_close (b1 r hr').1 (b2 r hr').1 (b1 r hr').2 (b2 r hr').2 (huu r hr')
      rwa [sub_zero, abs_of_pos hT] at this
    have i3 := mul_close hu hg.1.le (hg.2.trans (by rw [sub_zero])) (hsub (huu T hTT) hUU) (hbd j1 b1)
      (hbd j2 b2) hH
    rw [← f1, ← f2] at i3
    have := abs_le.1 (i1.trans c4)
    have := abs_le.1 (i2.trans c4)
    have := abs_le.1 (i3.trans c3)
    exact abs_le.2 ⟨by linarith, by linarith⟩

theorem small (A : ℝ) {B : ℝ} (hB : 0 < B) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), A * δ ≤ B := by
  have h : Tendsto (fun δ : ℝ => A * δ) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun δ : ℝ => A * δ) (𝓝 0) (𝓝 (A * 0)) := (continuous_const_mul A).tendsto 0
    rw [mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  exact (h.eventually_lt_const hB).mono fun _ h => h.le

variable {κ : ℝ} {μ : Measure CPath}

/-- **Two solutions of the same force system, one of them perturbed, have close side ratios at all late times.** -/
theorem close (hκ : 0 < κ) (hκ4 : κ < 4) (hμ : IsBrownianReal canonBM μ) {r₀ r₁ : ℝ} (h0 : 0 ≤ r₀)
    {u v : ℝ} (hu : 0 < u) (huv : u < v) {η : ℝ} (hη : 0 < η) :
    ∃ (E : Set CPath) (T δ : ℝ), MeasurableSet E ∧ μ.real Eᶜ ≤ η ∧ 0 < T ∧ 0 < δ ∧
      ∀ c ∈ E, ∀ (p W U V Yu Yv W' U' V' Yu' Yv' : ℝ → ℝ) (x₀ x₁ u' v' : ℝ),
        Pushed (drive κ canonBM c) (fun s => r₀ / U s + r₁ / V s + p s) W → Tk W x₀ U → Tk W x₁ V →
        Tk W u' Yu → Tk W v' Yv →
        Pushed (drive κ canonBM c) (fun s => r₀ / U' s + r₁ / V' s) W' → Tk W' 0 U' → Tk W' 1 V' →
        Tk W' u Yu' → Tk W' v Yv' →
        IntervalIntegrable p volume 0 T → ∫ s in (0 : ℝ)..T, |p s| ≤ δ →
        0 ≤ x₀ → x₀ ≤ δ → |x₁ - 1| ≤ δ → |u' - u| ≤ δ → |v' - v| ≤ δ →
        ∀ t, T ≤ t → |rq U Yu Yv t - rq U' Yu' Yv' t| ≤ η ∧
          (x₀ = 0 → u' = u → |dq U Yu t - dq U' Yu' t| ≤ η) := by
  have hP := hμ.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  have hv := hu.trans huv
  obtain ⟨s, hs, hs1, hsκ⟩ := exists_exp hκ hκ4
  have hL : 0 < (v + 1) ^ s := Real.rpow_pos_of_pos (by linarith) s
  obtain ⟨E1, T, m1, p1, hT, b1⟩ := ev_small hκ hκ4 hμ hs hsκ
    (ε' := η / (6 * (v + 1) ^ s)) (by positivity) (half_pos hη)
  have hT0 : 0 < T := one_pos.trans_le hT
  have ha : 0 < min (u / 2) (1 / 2) := lt_min (by linarith) (by norm_num)
  obtain ⟨E2, S, m2, p2, hS, b2⟩ := ev_box hκ hκ4 hμ hT0.le ha (half_pos hη)
  set k := 1 + 2 * cW r₀ r₁ S T
  set m := v * Real.exp (-(2 * S * S)) with hm
  have hm0 : 0 < m := by positivity
  set X := Real.exp (2 * S ^ 2 * T)
  obtain ⟨δ, ⟨⟨⟨⟨⟨d1, d2⟩, d3⟩, d4⟩, d5⟩, d6⟩, hδ⟩ := ((((((small 1 (B := 1 / 2) (by norm_num)).and
    (small 1 (B := u / 4) (by linarith))).and (small 1 (B := (v - u) / 4) (by linarith))).and
    (small (4 * k) hm0)).and (small (8 * k / m) (B := η / 3) (by linarith))).and
    (small (X * (2 * k / u + 4 * S ^ 3 * k * T)) (B := η / 3) (by linarith))).and
    self_mem_nhdsWithin |>.exists
  rw [one_mul] at d1 d2 d3
  refine ⟨E1 ∩ E2, T, δ, m1.inter m2, ?_, hT0, hδ, ?_⟩
  · rw [compl_inter]
    have := measureReal_union_le (μ := μ) E1ᶜ E2ᶜ
    linarith
  rintro c ⟨hc1, hc2⟩ p W U V Yu Yv W' U' V' Yu' Yv' x₀ x₁ u' v' hW hU hV hYu hYv hW' hU' hV' hYu' hYv' hp hpδ
    hx₀ hx₀δ hx₁ hu' hv'
  obtain ⟨hZ, htail⟩ := b1 c hc1
  obtain ⟨-, hbox, hJ⟩ := b2 c hc2
  refine det (e := k * δ) (m := m) h0 hZ hS hT0 ha (min_le_left _ _) (min_le_right _ _) hbox hJ hs.le hs1 htail
    hu huv d1 d2 d3 rfl hm (by linarith) ?_ ?_ ?_ hW hU hV hYu hYv hW' hU' hV' hYu' hYv' hp hpδ hx₀ hx₀δ hx₁
    hu' hv'
  · refine le_trans (le_of_eq ?_) d5; ring
  · refine le_trans (le_of_eq ?_) d6; ring
  · refine le_of_eq ?_; field_simp; norm_num

end IGBlueprint.Lib.ExtYuFlow

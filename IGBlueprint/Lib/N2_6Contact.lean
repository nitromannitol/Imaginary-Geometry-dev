import IGBlueprint.Lib.N2_6Core

/-!
# Node 2.6: the contact of the outer right force process, reduced to a clock bound

Printed route (proof of the lemma on finite swallowing of an outer force cluster): with
`V₊` the outer right force process, `V₋` a left companion, `G = V₊ - V₋`, `X = (V₊ - W)/G`
and the clock `v = log (G/G₀)`, the Itô drift of `X^p` is at most `-h dv` (`jacobi_drift_le`);
offsets enter through bounded total variation (`offset_le`). Taking expectations bounds the
expected clock until `X` reaches a level `ε`, uniformly in `ε`; Markov's inequality gives the
`ClockBound` below.

This file proves the rest:
* `gap_tendsto`: without contact `G → ∞` (the clock never stops), from the integrated equations;
* `exists_clockEvent`, `ae_contact_of_clock`: the clock bound forces contact almost surely;
* `contact_of_clockBound`, `n2_6_of_clockBound`: assembly on runs and node 2.6.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N2_6

open IGBlueprint

/-! ### The generator of the printed proof -/

/-- **The drift of `X^p`.** With `N = V₊ - W > 0`, `M = W - V₋ > 0`, `G = N + M`, `x = N/G`,
outer weights `c` (right) and `o` (left) and variance `q`, the time drift of `x^p` is
`2/(NM)` (the clock rate) times `-(qp/4) x^{p-1} [(1-A-p)(1-x) + Bx]`,
`A = 2(2+c)/q`, `B = 2(2+o)/q`. -/
theorem jacobi_drift {q c o p N M : ℝ} (hq : q ≠ 0) (hN : 0 < N) (hM : 0 < M) :
    p * (N / (N + M)) ^ (p - 1) * (((2 + c) / N - (2 + o) / M) / (N + M)) +
        q / 2 * (p * (p - 1) * (N / (N + M)) ^ (p - 2)) / (N + M) ^ 2 =
      -(q * p / (2 * (N * M))) * (N / (N + M)) ^ (p - 1) *
        ((1 - 2 * (2 + c) / q - p) * (1 - N / (N + M)) + 2 * (2 + o) / q * (N / (N + M))) := by
  have hG : 0 < N + M := add_pos hN hM
  have hx : 0 < N / (N + M) := div_pos hN hG
  have h2 : (N / (N + M)) ^ (p - 2) = (N / (N + M)) ^ (p - 1) / (N / (N + M)) := by
    rw [show p - 2 = (p - 1) - 1 by ring, Real.rpow_sub_one hx.ne']
  rw [h2]
  generalize (N / (N + M)) ^ (p - 1) = y
  have hN0 := hN.ne'
  have hM0 := hM.ne'
  have hG0 := hG.ne'
  field_simp
  ring

/-- **The Lyapunov bound** (`B > 0`, `0 < p ≤ 1`, `p < 1 - A`): the drift of `x^p` is at most
`-h` times the clock rate `2/(NM)`, `h = (qp/4) min (1-A-p) B`. -/
theorem jacobi_drift_le {q c o p N M : ℝ} (hq : 0 < q) (hN : 0 < N) (hM : 0 < M) (hp : 0 < p)
    (hp1 : p ≤ 1) (hpA : p < 1 - 2 * (2 + c) / q) (hB : 0 < 2 * (2 + o) / q) :
    p * (N / (N + M)) ^ (p - 1) * (((2 + c) / N - (2 + o) / M) / (N + M)) +
        q / 2 * (p * (p - 1) * (N / (N + M)) ^ (p - 2)) / (N + M) ^ 2 ≤
      -(q * p / 4 * min (1 - 2 * (2 + c) / q - p) (2 * (2 + o) / q)) * (2 / (N * M)) := by
  rw [jacobi_drift hq.ne' hN hM]
  have hG : 0 < N + M := add_pos hN hM
  set x := N / (N + M) with hxdef
  have hx0 : 0 < x := div_pos hN hG
  have hx1 : x ≤ 1 := (div_le_one hG).2 (by linarith)
  have hy : 1 ≤ x ^ (p - 1) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hx0 hx1 (by linarith)
  set m := min (1 - 2 * (2 + c) / q - p) (2 * (2 + o) / q) with hmdef
  have hm : 0 < m := lt_min (by linarith) hB
  set br := (1 - 2 * (2 + c) / q - p) * (1 - x) + 2 * (2 + o) / q * x with hbrdef
  have hbr : m ≤ br := by
    have h1 : m ≤ 1 - 2 * (2 + c) / q - p := min_le_left _ _
    have h2 : m ≤ 2 * (2 + o) / q := min_le_right _ _
    nlinarith [mul_le_mul_of_nonneg_right h1 (sub_nonneg.2 hx1),
      mul_le_mul_of_nonneg_right h2 hx0.le]
  have hNM : 0 < N * M := mul_pos hN hM
  have hk : 0 < q * p / (2 * (N * M)) := by positivity
  have hyb : m ≤ x ^ (p - 1) * br := by
    nlinarith [mul_nonneg (sub_nonneg.2 hy) (le_trans hm.le hbr)]
  calc -(q * p / (2 * (N * M))) * x ^ (p - 1) * br
        = -(q * p / (2 * (N * M))) * (x ^ (p - 1) * br) := by ring
    _ ≤ -(q * p / (2 * (N * M))) * m := mul_le_mul_of_nonpos_left hyb (neg_nonpos.2 hk.le)
    _ = -(q * p / 4 * m) * (2 / (N * M)) := by
        have := hNM.ne'
        field_simp
        ring

/-- **Offsets.** For an inward offset `δ ≤ N` of a right mark, with `δ' ≤ 0` and `G' ≥ 0`, the
ratio `e = δ/G` has `e' = δ'/G - e G'/G`, and the offset correction to the drift of `x^p` is
dominated by `p e^{p-1} |e'|`, whose time integral is at most `e₀^p` (monotonicity of `e`). -/
theorem offset_le {p δ δ' N G G' : ℝ} (hG : 0 < G) (hδ : 0 < δ) (hδN : δ ≤ N) (hδ' : δ' ≤ 0)
    (hG' : 0 ≤ G') (hp0 : 0 ≤ p) (hp : p ≤ 1) :
    p * (N / G) ^ (p - 1) * (-δ' / G) ≤ p * (δ / G) ^ (p - 1) * (-(δ' / G - δ / G * G' / G)) := by
  have he : 0 < δ / G := div_pos hδ hG
  have h1 : (N / G) ^ (p - 1) ≤ (δ / G) ^ (p - 1) :=
    Real.rpow_le_rpow_of_nonpos he (div_le_div_of_nonneg_right hδN hG.le) (by linarith)
  have h2 : -δ' / G ≤ -(δ' / G - δ / G * G' / G) := by
    have : 0 ≤ δ / G * G' / G := div_nonneg (mul_nonneg he.le hG') hG.le
    rw [neg_div]
    linarith
  have h3 : 0 ≤ -δ' / G := div_nonneg (neg_nonneg.2 hδ') hG.le
  have h4 : 0 ≤ (N / G) ^ (p - 1) := Real.rpow_nonneg (div_nonneg (hδ.le.trans hδN) hG.le) _
  have h5 : 0 ≤ (δ / G) ^ (p - 1) := Real.rpow_nonneg he.le _
  have h6 := mul_le_mul h1 h2 h3 h5
  calc p * (N / G) ^ (p - 1) * (-δ' / G) = p * ((N / G) ^ (p - 1) * (-δ' / G)) := by ring
    _ ≤ p * ((δ / G) ^ (p - 1) * (-(δ' / G - δ / G * G' / G))) :=
        mul_le_mul_of_nonneg_left h6 hp0
    _ = p * (δ / G) ^ (p - 1) * (-(δ' / G - δ / G * G' / G)) := by ring

/-! ### Pathwise: the clock does not stop without contact -/

/-- The ratio `X = (V₊ - W)/(V₊ - V₋)`. -/
def ratio (W VP VM : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ := (VP t - W t) / (VP t - VM t)

/-- The clock `v = log (G_t/G_0)`, `G = V₊ - V₋`. -/
def clock (VP VM : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ := Real.log ((VP t - VM t) / (VP 0 - VM 0))

/-- The clock reaches `M` by time `T` while the ratio stays above `ε`. -/
def clockEvent (W VP VM : ℝ≥0 → ℝ) (ε : ℝ) (T : ℝ≥0) (M : ℝ) : Prop :=
  ∃ t ≤ T, (∀ s ≤ t, ε < ratio W VP VM s) ∧ M ≤ clock VP VM t

/-- The pathwise facts used: a right force process `VP` from `x`, and a nonincreasing
companion `VM` to the left of the driver. -/
structure OuterPair (W VP VM : ℝ≥0 → ℝ) (x : ℝ) : Prop where
  contW : Continuous W
  contP : Continuous VP
  contM : Continuous VM
  antiM : Antitone VM
  le_M : ∀ t, VM t ≤ W t
  le_P : ∀ t, W t ≤ VP t
  eqP : ∀ t : ℝ≥0, VP t = x + ∫ s in (0 : ℝ)..t, 2 / (VP s.toNNReal - W s.toNNReal)

/-- **Without contact the gap `G = V₊ - V₋` tends to infinity**: `G` is nondecreasing, and if
`G < b` throughout then `dV₊/dt = 2/(V₊ - W) ≥ 2/b`, so `G` would exceed `b`. -/
theorem gap_tendsto {W VP VM : ℝ≥0 → ℝ} {x : ℝ} (h : OuterPair W VP VM x)
    (hc : ∀ t, VP t ≠ W t) : Tendsto (fun t => VP t - VM t) atTop atTop := by
  have hD : ∀ t, 0 < VP t - W t := fun t => sub_pos.2 (lt_of_le_of_ne (h.le_P t) (hc t).symm)
  set D : ℝ → ℝ := fun s => 2 / (VP s.toNNReal - W s.toNNReal) with hDdef
  have hDc : Continuous D :=
    continuous_const.div ((h.contP.comp continuous_real_toNNReal).sub
      (h.contW.comp continuous_real_toNNReal)) (fun s => (hD _).ne')
  have hint : ∀ a b : ℝ, IntervalIntegrable D volume a b := fun a b => hDc.intervalIntegrable a b
  have heq : ∀ t : ℝ≥0, VP t = x + ∫ u in (0 : ℝ)..t, D u := fun t => h.eqP t
  have hmonoP : Monotone VP := by
    intro s t hst
    have hadd : ∫ u in (0 : ℝ)..t, D u = (∫ u in (0 : ℝ)..s, D u) + ∫ u in (s : ℝ)..t, D u :=
      (intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _)).symm
    have hnn : 0 ≤ ∫ u in (s : ℝ)..t, D u :=
      intervalIntegral.integral_nonneg (NNReal.coe_le_coe.2 hst)
        (fun u _ => (div_pos two_pos (hD _)).le)
    rw [heq s, heq t, hadd]
    linarith
  have hmonoG : Monotone fun t => VP t - VM t := by
    intro s t hst
    have h1 := hmonoP hst
    have h2 := h.antiM hst
    show VP s - VM s ≤ VP t - VM t
    linarith
  have hG0 : 0 < VP 0 - VM 0 := by linarith [hD 0, h.le_M 0]
  have hx : VP 0 = x := by
    rw [heq 0]
    simp
  refine tendsto_atTop_atTop_of_monotone hmonoG (fun b => ?_)
  by_contra hb
  push Not at hb
  have hb0 : 0 < b := lt_trans hG0 (hb 0)
  set T : ℝ≥0 := (b * b).toNNReal with hTdef
  have hT : (T : ℝ) = b * b := Real.coe_toNNReal _ (mul_self_nonneg b)
  have hlow : (T : ℝ) * (2 / b) ≤ ∫ u in (0 : ℝ)..T, D u := by
    have hc0 : ∫ u in (0 : ℝ)..T, (2 / b) = (T : ℝ) * (2 / b) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    rw [← hc0]
    refine intervalIntegral.integral_mono_on T.coe_nonneg intervalIntegrable_const (hint _ _)
      (fun u _ => ?_)
    have h1 : VP u.toNNReal - W u.toNNReal ≤ VP u.toNNReal - VM u.toNNReal := by
      linarith [h.le_M u.toNNReal]
    have h2 := hb u.toNNReal
    exact div_le_div_of_nonneg_left zero_le_two (hD _) (by linarith)
  have hM0 : VM T ≤ VM 0 := h.antiM (zero_le : (0 : ℝ≥0) ≤ T)
  have hbT := hb T
  have hTb : (T : ℝ) * (2 / b) = 2 * b := by
    rw [hT]
    field_simp
  rw [heq T] at hbT
  linarith

/-- **The clock event happens without contact**: for every level `M` there is `n` such that the
clock reaches `M` by time `n` while the ratio stays above `1/(n+1)`. -/
theorem exists_clockEvent {W VP VM : ℝ≥0 → ℝ} {x : ℝ} (h : OuterPair W VP VM x)
    (hc : ∀ t, VP t ≠ W t) (M : ℝ) :
    ∃ n : ℕ, clockEvent W VP VM (1 / ((n : ℝ) + 1)) (n : ℝ≥0) M := by
  have hD : ∀ t, 0 < VP t - W t := fun t => sub_pos.2 (lt_of_le_of_ne (h.le_P t) (hc t).symm)
  have hG : ∀ t, 0 < VP t - VM t := fun t => by linarith [hD t, h.le_M t]
  have hG0 := hG 0
  obtain ⟨t0, ht0⟩ :=
    ((gap_tendsto h hc).eventually_ge_atTop ((VP 0 - VM 0) * Real.exp M)).exists
  have hrc : Continuous (ratio W VP VM) :=
    (h.contP.sub h.contW).div (h.contP.sub h.contM) (fun t => (hG t).ne')
  obtain ⟨s0, -, hmin⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) t0)).exists_isMinOn
    (nonempty_Icc.2 (zero_le : (0 : ℝ≥0) ≤ t0)) hrc.continuousOn
  have hm : 0 < ratio W VP VM s0 := div_pos (hD s0) (hG s0)
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hm
  obtain ⟨j, hj⟩ := exists_nat_ge (t0 : ℝ)
  refine ⟨max k j, t0, ?_, fun s hs => ?_, ?_⟩
  · rw [← NNReal.coe_le_coe, NNReal.coe_natCast]
    exact hj.trans (by exact_mod_cast le_max_right k j)
  · have h1 : ratio W VP VM s0 ≤ ratio W VP VM s := hmin ⟨zero_le, hs⟩
    have h2 : 1 / (((max k j : ℕ) : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      have : (k : ℝ) ≤ ((max k j : ℕ) : ℝ) := by exact_mod_cast le_max_left k j
      linarith
    linarith
  · show M ≤ Real.log ((VP t0 - VM t0) / (VP 0 - VM 0))
    rw [← Real.log_exp M]
    apply Real.log_le_log (Real.exp_pos M)
    rw [le_div_iff₀ hG0]
    linarith

/-! ### From the clock bound to contact -/

/-- **The clock bound forces contact.** If on `Good` the pathwise facts hold almost surely and
the clock event has probability at most `C/M`, then almost surely on `Good` the force process
meets the driver. -/
theorem ae_contact_of_clock {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Good : Ω → Prop)
    (W VP VM : Ω → ℝ≥0 → ℝ) (x : ℝ)
    (hpair : ∀ᵐ ω ∂P, Good ω → OuterPair (W ω) (VP ω) (VM ω) x) (C : ℝ)
    (hC : ∀ ε : ℝ, 0 < ε → ∀ T : ℝ≥0, ∀ M : ℝ, 0 < M →
      P {ω | Good ω ∧ clockEvent (W ω) (VP ω) (VM ω) ε T M} ≤ ENNReal.ofReal (C / M)) :
    ∀ᵐ ω ∂P, Good ω → ∃ t, VP ω t = W ω t := by
  set Bad : Set Ω := {ω | Good ω ∧ OuterPair (W ω) (VP ω) (VM ω) x ∧ ∀ t, VP ω t ≠ W ω t}
    with hBaddef
  have hBad : ∀ M : ℝ, 0 < M → P Bad ≤ ENNReal.ofReal (C / M) := by
    intro M hM
    set E : ℕ → Set Ω :=
      fun n => {ω | Good ω ∧ clockEvent (W ω) (VP ω) (VM ω) (1 / ((n : ℝ) + 1)) (n : ℝ≥0) M}
      with hEdef
    have hEm : Monotone E := by
      intro n k hnk ω hω
      obtain ⟨hg, t, htn, hpos, hclk⟩ := hω
      refine ⟨hg, t, htn.trans (by exact_mod_cast hnk), fun s hs => lt_of_le_of_lt ?_ (hpos s hs),
        hclk⟩
      apply one_div_le_one_div_of_le (by positivity)
      have : (n : ℝ) ≤ k := by exact_mod_cast hnk
      linarith
    have hsub : Bad ⊆ ⋃ n, E n := by
      rintro ω ⟨hg, hp, hc⟩
      obtain ⟨n, hn⟩ := exists_clockEvent hp hc M
      exact mem_iUnion.2 ⟨n, hg, hn⟩
    calc P Bad ≤ P (⋃ n, E n) := measure_mono hsub
      _ = ⨆ n, P (E n) := hEm.measure_iUnion
      _ ≤ ENNReal.ofReal (C / M) := iSup_le fun n => hC _ (by positivity) _ M hM
  have hB0 : P Bad = 0 := by
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_) zero_le
    rw [zero_add]
    have hδ' : (0 : ℝ) < δ := NNReal.coe_pos.2 hδ
    have hM : 0 < (|C| + 1) / (δ : ℝ) := by positivity
    calc P Bad ≤ ENNReal.ofReal (C / ((|C| + 1) / (δ : ℝ))) := hBad _ hM
      _ ≤ ENNReal.ofReal (δ : ℝ) := by
          apply ENNReal.ofReal_le_ofReal
          rw [div_div_eq_mul_div, div_le_iff₀ (by positivity)]
          nlinarith [mul_nonneg hδ'.le (sub_nonneg.2 (le_abs_self C))]
      _ = δ := ENNReal.ofReal_coe_nnreal
  have hBae : ∀ᵐ ω ∂P, ω ∉ Bad := measure_eq_zero_iff_ae_notMem.1 hB0
  filter_upwards [hpair, hBae] with ω hp hb hg
  by_contra hne
  push Not at hne
  exact hb ⟨hg, hp hg, hne⟩

/-- **The clock bound of the printed proof** for the right force process `i` started at `x`: a
nonincreasing companion `VM` left of the driver on infinite lifetimes (the outermost left force
process, or the image of `0⁻` when there is no left mark), and a Markov bound `C/M` for the clock
reaching `M` while the ratio stays above any level. -/
def ClockBound {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Stage) (i : ℕ) : Prop :=
  ∃ (VM : Ω → ℝ≥0 → ℝ) (C : ℝ),
    (∀ᵐ ω ∂P, (X ω).life = ⊤ →
      Continuous (VM ω) ∧ Antitone (VM ω) ∧ ∀ t, VM ω t ≤ (X ω).W t) ∧
    ∀ ε : ℝ, 0 < ε → ∀ T : ℝ≥0, ∀ M : ℝ, 0 < M →
      P {ω | (X ω).life = ⊤ ∧ clockEvent (X ω).W ((X ω).V .right i) (VM ω) ε T M} ≤
        ENNReal.ofReal (C / M)

theorem outerPair_of_path {q : ℝ} {w : Word} {a : Drive} {b : ℝ≥0 → ℝ}
    (hp : InteractingSLE.IsIntegratedSLEPath q w.xL w.xR w.ρL w.ρR (fun t => a.W t)
      (fun i t => a.left w i t) (fun i t => a.right w i t) b a.life)
    (hl : a.life = ⊤) (i : Fin w.right.length) {VM : ℝ≥0 → ℝ} (hMc : Continuous VM)
    (hMa : Antitone VM) (hMW : ∀ t, VM t ≤ a.W t) :
    OuterPair a.W (a.V .right i) VM (w.xR i) := by
  obtain ⟨-, -, -, hwc, -, hvRc, -, -, hle, -, -, -, -, -, hvReq, -⟩ := hp
  have hlt : ∀ t : ℝ≥0, (t : ℝ≥0∞) < a.life := fun t => by rw [hl]; exact ENNReal.coe_lt_top
  have huniv : {t : ℝ≥0 | (t : ℝ≥0∞) < a.life} = univ := eq_univ_of_forall hlt
  rw [huniv] at hwc hvRc
  exact ⟨continuousOn_univ.1 hwc, continuousOn_univ.1 (hvRc i), hMc, hMa, hMW,
    fun t => hle t (hlt t) i, fun t => hvReq t (hlt t) i⟩

/-- **Contact from the clock bound** on every run. -/
theorem contact_of_clockBound {q : ℝ} {w : Word} {e : Experiment} {X : e.space → Stage}
    (hR : Runs q w e.law X) (i : Fin w.right.length) (hB : ClockBound e.law X i) :
    ∀ᵐ ω ∂e.law, (X ω).life = ⊤ → ∃ t, (X ω).V .right i t = (X ω).W t := by
  obtain ⟨VM, C, hVM, hC⟩ := hB
  obtain ⟨-, ⟨F, B, hEv⟩, -⟩ := hR
  obtain ⟨-, hevo⟩ := hEv
  refine ae_contact_of_clock e.law (fun ω => (X ω).life = ⊤) (fun ω => (X ω).W)
    (fun ω => (X ω).V .right i) VM (w.xR i) ?_ C hC
  filter_upwards [hevo.2.2.2.2, hVM] with ω hp hv hl
  obtain ⟨hMc, hMa, hMW⟩ := hv hl
  exact outerPair_of_path (a := (X ω).toDrive) hp hl i hMc hMa hMW

/-- **Node 2.6 from the clock bound.** -/
theorem n2_6_of_clockBound (q : ℝ) (w : Word) (hq : 0 < q) (hw : w.ready) (x : ℝ)
    (hx : IsGreatest (w.sites .right) x)
    (hclock : ∀ i : Fin w.right.length, w.xR i = x → 0 < x →
      ∀ (e : Experiment) (X : e.space → Stage), Runs q w e.law X → ClockBound e.law X i) :
    ∀ᵐ a ∂stageLaw q w, x = 0 ∨ (∃ t, a.toDrive.swallows x t) ∨
      (a.life < ⊤ ∧ a.toDrive.exposed x a.life.toNNReal) :=
  n2_6_of_contact q w hq hw x hx fun i hxi hx0 e X hR =>
    contact_of_clockBound hR i (hclock i hxi hx0 e X hR)

end IGBlueprint.Lib.N2_6

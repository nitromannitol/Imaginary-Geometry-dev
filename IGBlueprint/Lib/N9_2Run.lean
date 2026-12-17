import IGBlueprint.Lib.N9_2Proc
import IGBlueprint.Lib.N9_2Obs
import IGBlueprint.Lib.N2_6Coord

/-!
# Node 9.2: the state process of the supermartingale along one path

For an integrated evolution (Leo's pathwise conditions, bundled as `N2_6.Proc`) with a right
seed `iR` (the first right mark), a left seed `jL` (the first left mark) and right marks `iX`,
`iX2` (at `x` and `2x`), the five coordinates of `N9_2Obs` are (IG.tex 3578-3593):

* `st 0 = R - (W - √κ B)`, so `U = R - W = st 0 - √κ B`;
* `st 1 = H = g(x) - R`, `st 2 = R - L`, `st 3 = K = g(2x) - R`;
* `st 4 = -∫ 2 / max(g(x) - W, ε)²`. While `g(x) - W ≥ ε` this is `log g'(x)`. In general it is
  at least `log g'(x)`, and it is a continuous adapted integral for every path.

`st_eq`: `st t = st 0 + ∫₀ᵗ lam` before the lifetime.

`itoGen_st_le`: at a time with `U, V > 0` and `g(x) - W ≥ ε`, the drift of `Q^a(1/4 + J^α)` is
`≤ 0`. Here `p ≤ B` and `q ≥ r` come from the cumulative bounds by summation by parts
(`N9_2Proc`). Ties between marks at the same place are handled by `N9_2Proc.vR_eq_of_xR_eq` and
its left analogue `vL_eq_of_xL_eq`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N9_2Run

open IGBlueprint.Lib

/-- Two left marks at the same place keep the same image. -/
theorem vL_eq_of_xL_eq {a : ℝ} {nL nR : ℕ} {xL : Fin nL → ℝ} {xR : Fin nR → ℝ}
    {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ} {w : ℝ≥0 → ℝ} {vL : Fin nL → ℝ≥0 → ℝ}
    {vR : Fin nR → ℝ≥0 → ℝ} {b : ℝ≥0 → ℝ} {ζ : ℝ≥0∞}
    (h : InteractingSLE.IsIntegratedSLEPath a xL xR ρL ρR w vL vR b ζ) {i j : Fin nL}
    (hij : i ≤ j) (hx : xL i = xL j) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < ζ) : vL i t = vL j t := by
  obtain ⟨-, -, -, -, -, -, hanti, hvlw, -, -, hgapL, -, -, hvL, -, hcolL, -, -, -, -⟩ := h
  have hle : vL j t ≤ vL i t := hanti t ht hij
  have hint : ∀ k, IntervalIntegrable
      (fun s : ℝ => 2 / (vL k s.toNNReal - w s.toNNReal)) volume 0 t := fun k => by
    have := (hgapL t ht k).const_mul (-2)
    simpa only [N9_2Proc.two_div_sub] using this
  have hD : vL i t - vL j t = ∫ s in (0 : ℝ)..t,
      (2 / (vL i s.toNNReal - w s.toNNReal) - 2 / (vL j s.toNNReal - w s.toNNReal)) := by
    rw [intervalIntegral.integral_sub (hint i) (hint j), hvL t ht i, hvL t ht j, hx]
    ring
  have hae : ∀ᵐ s ∂(volume : Measure ℝ), ¬ (0 ≤ s ∧ ((s.toNNReal : ℝ≥0) : ℝ≥0∞) < ζ ∧
      w s.toNNReal = vL i s.toNNReal) :=
    ae_iff.2 (by simpa only [not_not] using hcolL i)
  have e : ∀ a b : ℝ, 2 / (a - b) = -(2 / (b - a)) := fun a b => by
    rw [← neg_sub b a, div_neg]
  have hf := intervalIntegral.integral_nonneg_of_ae_restrict (μ := volume) t.coe_nonneg
    (f := fun s : ℝ =>
      -(2 / (vL i s.toNNReal - w s.toNNReal) - 2 / (vL j s.toNNReal - w s.toNNReal))) (by
      filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem measurableSet_Icc] with s hs hsI
      have hst : s.toNNReal ≤ t := by
        rw [Real.toNNReal_le_iff_le_coe]
        exact hsI.2
      have hsz : ((s.toNNReal : ℝ≥0) : ℝ≥0∞) < ζ :=
        lt_of_le_of_lt (ENNReal.coe_le_coe.2 hst) ht
      have hne : w s.toNNReal ≠ vL i s.toNNReal := fun he => hs ⟨hsI.1, hsz, he⟩
      have h1 : vL i s.toNNReal ≤ w s.toNNReal := hvlw _ hsz i
      have h2 : vL j s.toNNReal ≤ vL i s.toNNReal := hanti _ hsz hij
      have hp : 0 < w s.toNNReal - vL i s.toNNReal :=
        sub_pos.2 (lt_of_le_of_ne h1 (Ne.symm hne))
      show (0 : ℝ) ≤ -(2 / (vL i s.toNNReal - w s.toNNReal) -
        2 / (vL j s.toNNReal - w s.toNNReal))
      rw [e (vL i s.toNNReal), e (vL j s.toNNReal), neg_nonneg, sub_nonpos, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left zero_le_two hp (by linarith))
  rw [intervalIntegral.integral_neg] at hf
  exact le_antisymm (by linarith) hle

/-- Interval integrals of `Fin 5`-valued functions are taken coordinatewise. -/
theorem integral_pi5 {f : ℝ → Fin 5 → ℝ} {a b : ℝ}
    (hf : ∀ k, IntervalIntegrable (f · k) volume a b) (k : Fin 5) :
    (∫ x in a..b, f x) k = ∫ x in a..b, f x k := by
  have hf' : IntervalIntegrable f volume a b :=
    ⟨Integrable.of_eval fun k => (hf k).1, Integrable.of_eval fun k => (hf k).2⟩
  have h := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) k).intervalIntegral_comp_comm
    hf'
  simpa using h.symm

section Run

variable {Ω : Type*} {nL nR : ℕ} (S : N2_6.Proc Ω nL nR) (iR iX iX2 : Fin nR) (jL : Fin nL)
  (ε : ℝ)

/-- The integrand of the regularized `log g'(x)`. -/
def gX (s : ℝ) (ω : Ω) : ℝ := 2 / (max (S.VR iX s.toNNReal ω - S.W s.toNNReal ω) ε) ^ 2

/-- The state process. -/
def st (t : ℝ≥0) (ω : Ω) : Fin 5 → ℝ :=
  ![S.VR iR t ω - (S.W t ω - Real.sqrt S.q * S.B t ω), S.VR iX t ω - S.VR iR t ω,
    S.VR iR t ω - S.VL jL t ω, S.VR iX2 t ω - S.VR iR t ω,
    -∫ s in (0 : ℝ)..t, gX S iX ε s ω]

/-- Its density. -/
def lam (s : ℝ) (ω : Ω) : Fin 5 → ℝ :=
  ![2 / (S.VR iR s.toNNReal ω - S.W s.toNNReal ω) - (S.lamc s ω).1,
    2 / (S.VR iX s.toNNReal ω - S.W s.toNNReal ω) -
      2 / (S.VR iR s.toNNReal ω - S.W s.toNNReal ω),
    2 / (S.VR iR s.toNNReal ω - S.W s.toNNReal ω) -
      2 / (S.VL jL s.toNNReal ω - S.W s.toNNReal ω),
    2 / (S.VR iX2 s.toNNReal ω - S.W s.toNNReal ω) -
      2 / (S.VR iR s.toNNReal ω - S.W s.toNNReal ω),
    -gX S iX ε s ω]

variable {S iR iX iX2 jL ε}

theorem intervalIntegrable_gX (hε : 0 < ε) {ω : Ω} (h : S.Path ω) {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < S.ζ ω) : IntervalIntegrable (fun s => gX S iX ε s ω) volume 0 t := by
  obtain ⟨-, -, -, hcW, -, hcR, -⟩ := h
  have hmaps : MapsTo (fun s : ℝ => s.toNNReal) (Icc 0 (t : ℝ))
      {u : ℝ≥0 | (u : ℝ≥0∞) < S.ζ ω} := fun s hs => by
    have : s.toNNReal ≤ t := by
      rw [Real.toNNReal_le_iff_le_coe]
      exact hs.2
    exact lt_of_le_of_lt (ENNReal.coe_le_coe.2 this) ht
  have hc : ContinuousOn (fun s : ℝ => S.VR iX s.toNNReal ω - S.W s.toNNReal ω)
      (Icc 0 (t : ℝ)) :=
    ((hcR iX).comp continuous_real_toNNReal.continuousOn hmaps).sub
      (hcW.comp continuous_real_toNNReal.continuousOn hmaps)
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le t.coe_nonneg]
  show ContinuousOn (fun s : ℝ =>
    2 / (max (S.VR iX s.toNNReal ω - S.W s.toNNReal ω) ε) ^ 2) (Icc 0 (t : ℝ))
  have hm : ContinuousOn (fun s : ℝ => max (S.VR iX s.toNNReal ω - S.W s.toNNReal ω) ε)
      (Icc 0 (t : ℝ)) :=
    (continuous_id.max continuous_const).comp_continuousOn hc
  refine continuousOn_const.div (hm.pow 2) fun s _ => ?_
  exact pow_ne_zero 2 (hε.trans_le (le_max_right _ _)).ne'

/-- The pieces of `lam` are integrable before the lifetime. -/
theorem intervalIntegrable_parts {ω : Ω} (h : S.Path ω) {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < S.ζ ω) :
    (∀ i, IntervalIntegrable
      (fun s : ℝ => 2 / (S.VR i s.toNNReal ω - S.W s.toNNReal ω)) volume 0 t) ∧
    (∀ j, IntervalIntegrable
      (fun s : ℝ => 2 / (S.VL j s.toNNReal ω - S.W s.toNNReal ω)) volume 0 t) ∧
    IntervalIntegrable (fun s : ℝ => (S.lamc s ω).1) volume 0 t := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hintL, hintR, -⟩ := h
  refine ⟨fun i => ?_, fun j => ?_, ?_⟩
  · simpa only [N2_6.Proc.two_div_eq] using (hintR t ht i).const_mul (-2)
  · simpa only [N2_6.Proc.two_div_eq] using (hintL t ht j).const_mul (-2)
  · have hL : ∀ j ∈ Finset.univ, IntervalIntegrable
        (fun s : ℝ => S.ρL j / (S.W s.toNNReal ω - S.VL j s.toNNReal ω)) volume 0 t :=
      fun j _ => by
        simpa only [div_eq_mul_inv] using (hintL t ht j).const_mul (S.ρL j)
    have hR : ∀ i ∈ Finset.univ, IntervalIntegrable
        (fun s : ℝ => S.ρR i / (S.W s.toNNReal ω - S.VR i s.toNNReal ω)) volume 0 t :=
      fun i _ => by
        simpa only [div_eq_mul_inv] using (hintR t ht i).const_mul (S.ρR i)
    have hsL := IntervalIntegrable.sum Finset.univ hL
    have hsR := IntervalIntegrable.sum Finset.univ hR
    rw [Finset.sum_fn] at hsL hsR
    exact hsL.add hsR

theorem intervalIntegrable_lam (hε : 0 < ε) {ω : Ω} (h : S.Path ω) {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < S.ζ ω) (k : Fin 5) :
    IntervalIntegrable (fun s => lam S iR iX iX2 jL ε s ω k) volume 0 t := by
  obtain ⟨hR, hL, h1⟩ := intervalIntegrable_parts h ht
  have h4 := (intervalIntegrable_gX (iX := iX) hε h ht).neg
  fin_cases k
  · exact (hR iR).sub h1
  · exact (hR iX).sub (hR iR)
  · exact (hR iR).sub (hL jL)
  · exact (hR iX2).sub (hR iR)
  · exact h4

/-- **The state equation before the lifetime.** -/
theorem st_eq (hq : 0 < S.q) (hε : 0 < ε) {ω : Ω} (h : S.Path ω) {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < S.ζ ω) :
    st S iR iX iX2 jL ε t ω = st S iR iX iX2 jL ε 0 ω +
      ∫ s in (0 : ℝ)..t, lam S iR iX iX2 jL ε s ω := by
  have hζ0 : (0 : ℝ≥0∞) < S.ζ ω := lt_of_le_of_lt zero_le ht
  obtain ⟨hR, hL, h1⟩ := intervalIntegrable_parts h ht
  have hgi := intervalIntegrable_gX (iX := iX) hε h ht
  -- the driving coordinate
  have hw : ∀ u : ℝ≥0, (u : ℝ≥0∞) < S.ζ ω →
      S.W u ω - Real.sqrt S.q * S.B u ω = ∫ s in (0 : ℝ)..u, (S.lamc s ω).1 := by
    intro u hu
    have h2 := N2_6.Proc.cof_eq hq h hu
    rw [N2_6.Proc.cof_zero hq h hζ0,
      N2_6.integral_co (N2_6.Proc.intervalIntegrable_lamc h hu)] at h2
    have h3 := congrArg Prod.fst h2
    simpa only [N2_6.Proc.cof, Prod.fst_add, zero_add] using h3
  have hw0 : S.W 0 ω - Real.sqrt S.q * S.B 0 ω = 0 := by
    rw [hw 0 hζ0]
    simp
  have hpath := h
  obtain ⟨-, hvL0, hvR0, -, -, -, -, -, -, -, -, -, -, hvLeq, hvReq, -⟩ := hpath
  have hvL0' : ∀ j, S.VL j 0 ω = S.xL j := hvL0
  have hvR0' : ∀ i, S.VR i 0 ω = S.xR i := hvR0
  have hvL' : ∀ j, S.VL j t ω = S.xL j +
      ∫ s in (0 : ℝ)..t, 2 / (S.VL j s.toNNReal ω - S.W s.toNNReal ω) := fun j => hvLeq t ht j
  have hvR' : ∀ i, S.VR i t ω = S.xR i +
      ∫ s in (0 : ℝ)..t, 2 / (S.VR i s.toNNReal ω - S.W s.toNNReal ω) := fun i => hvReq t ht i
  have e0 : st S iR iX iX2 jL ε t ω 0 = st S iR iX iX2 jL ε 0 ω 0 +
      ∫ s in (0 : ℝ)..t, lam S iR iX iX2 jL ε s ω 0 := by
    show S.VR iR t ω - (S.W t ω - Real.sqrt S.q * S.B t ω) =
      S.VR iR 0 ω - (S.W 0 ω - Real.sqrt S.q * S.B 0 ω) +
        ∫ s in (0 : ℝ)..t, (2 / (S.VR iR s.toNNReal ω - S.W s.toNNReal ω) - (S.lamc s ω).1)
    rw [intervalIntegral.integral_sub (hR iR) h1, ← hw t ht, hw0, hvR' iR, hvR0' iR]
    ring
  have e1 : st S iR iX iX2 jL ε t ω 1 = st S iR iX iX2 jL ε 0 ω 1 +
      ∫ s in (0 : ℝ)..t, lam S iR iX iX2 jL ε s ω 1 := by
    show S.VR iX t ω - S.VR iR t ω = S.VR iX 0 ω - S.VR iR 0 ω +
      ∫ s in (0 : ℝ)..t, (2 / (S.VR iX s.toNNReal ω - S.W s.toNNReal ω) -
        2 / (S.VR iR s.toNNReal ω - S.W s.toNNReal ω))
    rw [intervalIntegral.integral_sub (hR iX) (hR iR), hvR' iX, hvR' iR, hvR0' iX, hvR0' iR]
    ring
  have e2 : st S iR iX iX2 jL ε t ω 2 = st S iR iX iX2 jL ε 0 ω 2 +
      ∫ s in (0 : ℝ)..t, lam S iR iX iX2 jL ε s ω 2 := by
    show S.VR iR t ω - S.VL jL t ω = S.VR iR 0 ω - S.VL jL 0 ω +
      ∫ s in (0 : ℝ)..t, (2 / (S.VR iR s.toNNReal ω - S.W s.toNNReal ω) -
        2 / (S.VL jL s.toNNReal ω - S.W s.toNNReal ω))
    rw [intervalIntegral.integral_sub (hR iR) (hL jL), hvR' iR, hvL' jL, hvR0' iR, hvL0' jL]
    ring
  have e3 : st S iR iX iX2 jL ε t ω 3 = st S iR iX iX2 jL ε 0 ω 3 +
      ∫ s in (0 : ℝ)..t, lam S iR iX iX2 jL ε s ω 3 := by
    show S.VR iX2 t ω - S.VR iR t ω = S.VR iX2 0 ω - S.VR iR 0 ω +
      ∫ s in (0 : ℝ)..t, (2 / (S.VR iX2 s.toNNReal ω - S.W s.toNNReal ω) -
        2 / (S.VR iR s.toNNReal ω - S.W s.toNNReal ω))
    rw [intervalIntegral.integral_sub (hR iX2) (hR iR), hvR' iX2, hvR' iR, hvR0' iX2,
      hvR0' iR]
    ring
  have e4 : st S iR iX iX2 jL ε t ω 4 = st S iR iX iX2 jL ε 0 ω 4 +
      ∫ s in (0 : ℝ)..t, lam S iR iX iX2 jL ε s ω 4 := by
    show (-∫ s in (0 : ℝ)..t, gX S iX ε s ω) =
      (-∫ s in (0 : ℝ)..((0 : ℝ≥0) : ℝ), gX S iX ε s ω) +
        ∫ s in (0 : ℝ)..t, -gX S iX ε s ω
    rw [NNReal.coe_zero, intervalIntegral.integral_same, intervalIntegral.integral_neg]
    ring
  funext k
  rw [Pi.add_apply, integral_pi5 (intervalIntegrable_lam hε h ht) k]
  fin_cases k
  · exact e0
  · exact e1
  · exact e2
  · exact e3
  · exact e4

/-- **The drift of the observable is nonpositive** at a time with `U, V > 0`,
`H, K - H > 0` and `g(x) - W ≥ ε` (IG.tex 3579-3639). -/
theorem itoGen_st_le (hq : 0 < S.q) (hq4 : S.q ≤ 4) {ω : Ω} (h : S.Path ω)
    (hiR : ∀ i, iR ≤ i) (hjL : ∀ j, jL ≤ j) {s : ℝ≥0} (hs : (s : ℝ≥0∞) < S.ζ ω)
    (hU : S.W s ω < S.VR iR s ω) (hV : S.VL jL s ω < S.W s ω)
    (hH : S.VR iR s ω < S.VR iX s ω) (hKH : S.VR iX s ω < S.VR iX2 s ω)
    (hε : ε ≤ S.VR iX s ω - S.W s ω)
    {Bc r a α c : ℝ} (hB : 0 ≤ Bc) (hr : r ≤ 0)
    (hcumR : ∀ k, r ≤ ∑ j ∈ Finset.univ.filter (fun j => S.xR j ≤ S.xR k), S.ρR j)
    (hcumL : ∀ k, ∑ j ∈ Finset.univ.filter (fun j => -S.xL j ≤ -S.xL k), S.ρL j ≤ Bc)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hαd : α ≤ 4 / S.q * ((2 + r) / 2) / 2)
    (hc : c = Bc / (2 * α))
    (ha : a * (N9_2Obs.jF c 0 (S.VR iR s ω - S.W s ω) (S.VR iX s ω - S.VR iR s ω)
        (S.VR iR s ω - S.W s ω + (S.W s ω - S.VL jL s ω)) (S.VR iX2 s ω - S.VR iR s ω) ^
          (1 - α) / 4 +
        N9_2Obs.jF c 0 (S.VR iR s ω - S.W s ω) (S.VR iX s ω - S.VR iR s ω)
        (S.VR iR s ω - S.W s ω + (S.W s ω - S.VL jL s ω)) (S.VR iX2 s ω - S.VR iR s ω)) ≤
      α * ((2 + r) / 2) / 2) :
    InteractingSLE.Ito.itoGen (N9_2Obs.obs S.q a α c 0)
      (st S iR iX iX2 jL ε s ω, S.B s ω) (lam S iR iX iX2 jL ε (s : ℝ) ω) ≤ 0 := by
  have hs0 : (0 : ℝ≥0∞) < S.ζ ω := lt_of_le_of_lt zero_le hs
  have hpath := h
  obtain ⟨-, hvL0, hvR0, -, -, -, hanti, -, -, hmono, -⟩ := hpath
  have hvL0' : ∀ j, S.VL j 0 ω = S.xL j := hvL0
  have hvR0' : ∀ i, S.VR i 0 ω = S.xR i := hvR0
  have hU0 : 0 < S.VR iR s ω - S.W s ω := sub_pos.2 hU
  have hV0 : 0 < S.W s ω - S.VL jL s ω := sub_pos.2 hV
  have hdR : ∀ i, S.VR iR s ω - S.W s ω ≤ S.VR i s ω - S.W s ω := fun i => by
    have h1 : S.VR iR s ω ≤ S.VR i s ω := hmono s hs (hiR i)
    linarith
  have hdL : ∀ j, S.W s ω - S.VL jL s ω ≤ S.W s ω - S.VL j s ω := fun j => by
    have h1 : S.VL j s ω ≤ S.VL jL s ω := hanti s hs (hjL j)
    linarith
  -- the marks at time `0`
  have hxR : Monotone S.xR := fun i j hij => by
    have h1 : S.VR i 0 ω ≤ S.VR j 0 ω := hmono 0 hs0 hij
    rwa [hvR0' i, hvR0' j] at h1
  have hxL : Monotone fun j => -S.xL j := fun i j hij => by
    have h1 : S.VL j 0 ω ≤ S.VL i 0 ω := hanti 0 hs0 hij
    rw [hvL0' i, hvL0' j] at h1
    exact neg_le_neg h1
  have htieR : ∀ i j, S.xR i = S.xR j →
      S.VR i s ω - S.W s ω = S.VR j s ω - S.W s ω := fun i j hx => by
    rcases le_total i j with hij | hji
    · have e : S.VR i s ω = S.VR j s ω := N9_2Proc.vR_eq_of_xR_eq h hij hx hs
      rw [e]
    · have e : S.VR j s ω = S.VR i s ω := N9_2Proc.vR_eq_of_xR_eq h hji hx.symm hs
      rw [e]
  have htieL : ∀ i j, -S.xL i = -S.xL j →
      S.W s ω - S.VL i s ω = S.W s ω - S.VL j s ω := fun i j hx => by
    have hx' : S.xL i = S.xL j := neg_inj.1 hx
    rcases le_total i j with hij | hji
    · have e : S.VL i s ω = S.VL j s ω := vL_eq_of_xL_eq h hij hx' hs
      rw [e]
    · have e : S.VL j s ω = S.VL i s ω := vL_eq_of_xL_eq h hji hx'.symm hs
      rw [e]
  -- `q` and `p`
  obtain ⟨q, hqd⟩ : ∃ q, q = ∑ i, S.ρR i *
      ((S.VR iR s ω - S.W s ω) / (S.VR i s ω - S.W s ω)) := ⟨_, rfl⟩
  obtain ⟨p, hpd⟩ : ∃ p, p = ∑ j, S.ρL j *
      ((S.W s ω - S.VL jL s ω) / (S.W s ω - S.VL j s ω)) := ⟨_, rfl⟩
  have hqr : r ≤ q := by
    rw [hqd]
    exact N9_2Proc.le_sum_mul_div (x := S.xR) (d := fun i => S.VR i s ω - S.W s ω) hxR
      (fun i j hij => sub_le_sub_right (hmono s hs hij) _) htieR hU0 hdR hr hcumR
  have hpB : p ≤ Bc := by
    rw [hpd]
    exact N9_2Proc.sum_mul_div_le (x := fun j => -S.xL j)
      (d := fun j => S.W s ω - S.VL j s ω) hxL
      (fun i j hij => sub_le_sub_left (hanti s hs hij) _) htieL hV0 hdL hB hcumL
  have hq' : q / (S.VR iR s ω - S.W s ω) =
      -∑ i, S.ρR i / (S.W s ω - S.VR i s ω) := by
    rw [hqd, Finset.sum_div, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hd := (hU0.trans_le (hdR i)).ne'
    have hU' := hU0.ne'
    rw [show S.W s ω - S.VR i s ω = -(S.VR i s ω - S.W s ω) by ring, div_neg, neg_neg]
    field_simp
  have hp' : p / (S.W s ω - S.VL jL s ω) = ∑ j, S.ρL j / (S.W s ω - S.VL j s ω) := by
    rw [hpd, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hd := (hV0.trans_le (hdL j)).ne'
    have hV' := hV0.ne'
    field_simp
  have hcoe : ((s : ℝ)).toNNReal = s := Real.toNNReal_coe
  refine N9_2Obs.itoGen_obs_le (U := S.VR iR s ω - S.W s ω) (V := S.W s ω - S.VL jL s ω)
    (H := S.VR iX s ω - S.VR iR s ω) (K := S.VR iX2 s ω - S.VR iR s ω) (q := q) (p := p)
    (r := r) (C := 0) (B := Bc) (b := 0) hq hq4 hU0 hV0 (sub_pos.2 hH)
    (sub_lt_sub_right hKH _) hB le_rfl hpB (by simpa using hqr) hα0 hα1 hαd (Or.inl rfl)
    (by simp) hc ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ha
  · show S.VR iR s ω - (S.W s ω - Real.sqrt S.q * S.B s ω) - Real.sqrt S.q * S.B s ω = _
    ring
  · rfl
  · show S.VR iR s ω - S.VL jL s ω = _
    ring
  · rfl
  · show 2 / (S.VR iR (s : ℝ).toNNReal ω - S.W (s : ℝ).toNNReal ω) - (S.lamc (s : ℝ) ω).1 = _
    simp only [N2_6.Proc.lamc, hcoe]
    rw [add_div, hq', hp']
    ring
  · show 2 / (S.VR iX (s : ℝ).toNNReal ω - S.W (s : ℝ).toNNReal ω) -
      2 / (S.VR iR (s : ℝ).toNNReal ω - S.W (s : ℝ).toNNReal ω) = _
    rw [hcoe]
    ring
  · show 2 / (S.VR iR (s : ℝ).toNNReal ω - S.W (s : ℝ).toNNReal ω) -
      2 / (S.VL jL (s : ℝ).toNNReal ω - S.W (s : ℝ).toNNReal ω) = _
    rw [hcoe, N9_2Proc.two_div_sub (S.VL jL s ω)]
    ring
  · show 2 / (S.VR iX2 (s : ℝ).toNNReal ω - S.W (s : ℝ).toNNReal ω) -
      2 / (S.VR iR (s : ℝ).toNNReal ω - S.W (s : ℝ).toNNReal ω) = _
    rw [hcoe]
    ring
  · show -(2 / (max (S.VR iX (s : ℝ).toNNReal ω - S.W (s : ℝ).toNNReal ω) ε) ^ 2) = _
    rw [hcoe, max_eq_left hε]
    ring

end Run

/-! ### The observable at the two ends -/

theorem exp_eq_rpow {a L H : ℝ} (hH : 0 < H) :
    Real.exp (a * (L - Real.log H)) = (Real.exp L / H) ^ a := by
  rw [Real.rpow_def_of_pos (div_pos (Real.exp_pos L) hH),
    Real.log_div (Real.exp_pos L).ne' hH.ne', Real.log_exp, mul_comm]

/-- `Φ ≥ Q^a / 4` (IG.tex 3640). -/
theorem phi_ge {a α c b U H S K L : ℝ} (hH : 0 < H) (hJ : 0 ≤ N9_2Obs.jF c b U H S K) :
    (Real.exp L / H) ^ a / 4 ≤ N9_2Obs.phi a α c b U H S K L := by
  unfold N9_2Obs.phi
  rw [exp_eq_rpow hH]
  have h1 := Real.rpow_nonneg hJ α
  have h2 := Real.rpow_nonneg (div_pos (Real.exp_pos L) hH).le a
  nlinarith

theorem phi_nonneg {a α c b U H S K L : ℝ} (hH : 0 < H) (hJ : 0 ≤ N9_2Obs.jF c b U H S K) :
    0 ≤ N9_2Obs.phi a α c b U H S K L :=
  le_trans (div_nonneg (Real.rpow_nonneg (div_pos (Real.exp_pos L) hH).le a) (by norm_num))
    (phi_ge hH hJ)

/-- `Φ ≤ Q^a (5/4 + J)` for `0 < α ≤ 1`: the bound at the start time. -/
theorem phi_le {a α c b U H S K L : ℝ} (hH : 0 < H) (hJ : 0 ≤ N9_2Obs.jF c b U H S K)
    (hα0 : 0 < α) (hα1 : α ≤ 1) :
    N9_2Obs.phi a α c b U H S K L ≤
      (Real.exp L / H) ^ a * (5 / 4 + N9_2Obs.jF c b U H S K) := by
  unfold N9_2Obs.phi
  rw [exp_eq_rpow hH]
  have h2 := Real.rpow_nonneg (div_pos (Real.exp_pos L) hH).le a
  have hJα : N9_2Obs.jF c b U H S K ^ α ≤ 1 + N9_2Obs.jF c b U H S K := by
    rcases le_total (N9_2Obs.jF c b U H S K) 1 with h | h
    · have := Real.rpow_le_one hJ h hα0.le
      linarith
    · have := Real.rpow_le_rpow_of_exponent_le h hα1
      rw [Real.rpow_one] at this
      linarith
  have : 1 / 4 + N9_2Obs.jF c b U H S K ^ α ≤ 5 / 4 + N9_2Obs.jF c b U H S K := by
    linarith
  exact mul_le_mul_of_nonneg_left this h2

/-- `Φ ≥ u^a/4` once `Q ≥ u`. -/
theorem phi_ge_level {a α c b U H S K L u : ℝ} (hH : 0 < H) (hJ : 0 ≤ N9_2Obs.jF c b U H S K)
    (ha : 0 ≤ a) (hu : 0 ≤ u) (hQ : u ≤ Real.exp L / H) :
    u ^ a / 4 ≤ N9_2Obs.phi a α c b U H S K L :=
  le_trans (div_le_div_of_nonneg_right (Real.rpow_le_rpow hu hQ ha) (by norm_num))
    (phi_ge hH hJ)

/-- Markov's inequality in the form used for the tail. -/
theorem real_le_of_integral_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {f : Ω → ℝ} (hf0 : ∀ ω, 0 ≤ f ω) (hfi : Integrable f P) {E : Set Ω}
    {m M : ℝ} (hm : 0 < m) (hE : ∀ ω ∈ E, m ≤ f ω) (hM : ∫ ω, f ω ∂P ≤ M) :
    P.real E ≤ M / m := by
  have hmono : P.real E ≤ P.real {ω | m ≤ f ω} := measureReal_mono fun ω hω => hE ω hω
  have h := mul_meas_ge_le_integral_of_nonneg (μ := P) (Eventually.of_forall hf0) hfi m
  rw [le_div_iff₀ hm]
  have h' : m * P.real {ω | m ≤ f ω} ≤ ∫ ω, f ω ∂P := by
    simpa only [Measure.real] using h
  nlinarith

end IGBlueprint.Lib.N9_2Run

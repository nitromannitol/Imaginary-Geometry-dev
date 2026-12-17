import IGBlueprint.Lib.N10_5Death
import IGBlueprint.Lib.N10_5Safe

/-!
# Node 10.5, case (d): the width tail for a surviving right total

* `sok_params`: the parameters of the group test, depending only on `k` and the weights;
* `widthTail_surv`: `WidthTail k l r` for `0 < k ≤ 4` and `-2 < r.sum`, from `tail_death`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N10_5

open N2_6

/-- **The parameters of the group test.** -/
theorem sok_params {k sL sR rs : ℝ} (hk : 0 < k) (hk4 : k ≤ 4) (hrs : -2 < rs) (hsL : 0 ≤ sL)
    (hsR : 0 ≤ sR) :
    ∃ p a x ε q0 q1 m : ℝ, 0 < q0 ∧ q0 < q1 ∧ q1 ≤ 1 / 2 ∧ 0 < ε ∧
      ENNReal.ofReal (q1 ^ (-p) * ((1 + x ^ (-a)) ^ (p / a) * q0 ^ p)) ≤ 2⁻¹ ∧
      ∀ {nL nR : ℕ} (A : SData nL nR) (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ), A.q = k → A.p = p →
        A.a = a → A.x = x → A.ε = ε → ∑ j, |ρL j| = sL → ∑ i, |ρR i| = sR → ∑ i, ρR i = rs →
        SOk A ρL ρR q1 m := by
  set m := min 2 (2 + rs) with hm
  have hm0 : 0 < m := lt_min (by norm_num) (by linarith)
  have hm2 : m ≤ 2 := min_le_left _ _
  set p := m / 16 with hp
  set a := m / 16 with ha
  have hp0 : 0 < p := by positivity
  have ha0 : 0 < a := by positivity
  set x := (m / (16 * (sL + 2))) ^ a⁻¹ with hx
  have hx0 : 0 < x := Real.rpow_pos_of_pos (by positivity) _
  have hxa : x ^ a = m / (16 * (sL + 2)) := Real.rpow_inv_rpow (by positivity) ha0.ne'
  set ε := p * m / 16 with hε
  set q1 := min (1 / 2) (m / (16 * (sR + 1))) with hq1
  have hq10 : 0 < q1 := lt_min (by norm_num) (by positivity)
  set K1 := (1 + x ^ (-a)) ^ (p / a) with hK1
  have hK1 : 1 ≤ K1 := Real.one_le_rpow (le_add_of_nonneg_right (Real.rpow_nonneg hx0.le _))
    (by positivity)
  set q0 := q1 * (2 * K1) ^ (-p⁻¹) with hq0
  have h2K : 1 < 2 * K1 := by linarith
  have hfac : (2 * K1) ^ (-p⁻¹) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg h2K (neg_neg_of_pos (inv_pos.2 hp0))
  have hq00 : 0 < q0 := mul_pos hq10 (Real.rpow_pos_of_pos (by linarith) _)
  refine ⟨p, a, x, ε, q0, q1, m, hq00, ?_, min_le_left _ _, by positivity, ?_, ?_⟩
  · calc q0 < q1 * 1 := mul_lt_mul_of_pos_left hfac hq10
      _ = q1 := mul_one q1
  · have hq0p : q0 ^ p = q1 ^ p * (2 * K1)⁻¹ := by
      rw [hq0, Real.mul_rpow hq10.le (Real.rpow_nonneg (by linarith) _), ← Real.rpow_mul
        (by linarith), neg_mul, inv_mul_cancel₀ hp0.ne', Real.rpow_neg_one]
    have e : q1 ^ (-p) * (K1 * q0 ^ p) = 2⁻¹ := by
      rw [hq0p, Real.rpow_neg hq10.le]
      have h1 : 0 < q1 ^ p := Real.rpow_pos_of_pos hq10 _
      have h2 : 0 < K1 := by linarith
      field_simp
    rw [e, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
  · intro nL nR A ρL ρR hAq hAp hAa hAx hAε hL hR hRs
    have hmr : m ≤ 2 + rs := min_le_right _ _
    refine ⟨hAq ▸ hk, hAq ▸ hk4, hAp ▸ hp0, hAa ▸ ha0, ?_, hAx ▸ hx0, ?_, hm0, hm2,
      hRs ▸ hmr, hq10.le, min_le_left _ _, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hAa, ha]; linarith
    · rw [hAε]; positivity
    · rw [hR]
      have h1 : q1 ≤ m / (16 * (sR + 1)) := min_le_right _ _
      have h2 : 16 * (sR * q1) ≤ 16 * (sR * (m / (16 * (sR + 1)))) := by gcongr
      have h3 : 16 * (sR * (m / (16 * (sR + 1)))) ≤ m := by
        rw [show 16 * (sR * (m / (16 * (sR + 1)))) = m * (sR / (sR + 1)) by field_simp]
        exact mul_le_of_le_one_right hm0.le ((div_le_one (by linarith)).2 (by linarith))
      linarith
    · rw [hAp, hp]; linarith
    · rw [hAa, ha]; linarith
    · rw [hL, hAx, hAa, hxa]
      field_simp
      rfl
    · rw [hAε, hAp, hε]; linarith

variable {nL nR : ℕ}

/-- **The width of `±b` against the gap**: once the images of `b` and `-b` are `R b / 2` apart
(`R ≥ 8`), the gap between the outer right point and a left point started at or left of `0` is at
least `R b / 4`. -/
theorem gap_of_width {Ω : Type*} {S : Proc Ω nL nR} {ω : Ω} (h : S.Path ω) {iP : Fin nR}
    {jM : Fin nL} (hxM : S.xL jM ≤ 0) {b R t : ℝ} (hb : 0 < b) (hx : 0 ≤ S.xR iP)
    (hxb : S.xR iP ≤ b) (hR : 8 ≤ R)
    (ht0 : 0 ≤ t) (htζ : ((t.toNNReal : ℝ≥0) : ℝ≥0∞) < S.ζ ω) {up um : ℝ → ℝ}
    (hup : N9_2Unhit.FwdSol (fun s => S.W s.toNNReal ω) b t up)
    (hum : N9_2Unhit.FwdSol (fun s => S.W s.toNNReal ω) (-b) t um)
    (hw : R * b / 2 < up t - um t) :
    R * b / 4 ≤ S.VR iP t.toNNReal ω - S.VL jM t.toNNReal ω := by
  have hp' := h
  obtain ⟨hW0, -, -, hcW, -⟩ := h
  have hWc : ContinuousOn (fun s : ℝ => S.W s.toNNReal ω) (Icc 0 t) :=
    hcW.comp continuous_real_toNNReal.continuousOn fun s hs =>
      lt_of_le_of_lt (ENNReal.coe_le_coe.2 (Real.toNNReal_le_toNNReal hs.2)) htζ
  have hW00 : S.W 0 ω = 0 := hW0
  have hW0' : (fun s : ℝ => S.W s.toNNReal ω) 0 = 0 := by
    simp only [Real.toNNReal_zero]
    exact hW0
  have hF := flow_of_fwdSol hWc hW0' ht0 hb (neg_lt_zero.2 hb) hup hum
  have hup0 : up 0 = b := N9_2Unhit.FwdSol.zero hW0' ht0 hup
  have hum0 : um 0 = -b := N9_2Unhit.FwdSol.zero hW0' ht0 hum
  have hle := width_le hp' ht0 htζ hF hb.le (by
      show up 0 + S.W (0 : ℝ).toNNReal ω ≤ S.xR iP + b
      rw [Real.toNNReal_zero, hW00, hup0]
      linarith [hxb])
    (by
      show S.xL jM - b ≤ um 0 + S.W (0 : ℝ).toNNReal ω
      rw [Real.toNNReal_zero, hW00, hum0]
      linarith)
  have e : (up t + S.W t.toNNReal ω) - (um t + S.W t.toNNReal ω) = up t - um t := by ring
  have hR4 : R * b / 4 ≤ R * b / 2 - 2 * b := by nlinarith
  linarith

/-- **The width tail along a run**, from `tail_death`. -/
theorem tail_run {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} (S : Proc Ω nL nR)
    (hE : InteractingSLE.IsIntegratedSLEEvolution S.q S.xL S.xR S.ρL S.ρR P F S.W S.VL S.VR
      S.B S.ζ)
    (hthr : ¬ InteractingSLE.ForceWord.ThresholdCondition S.ρL S.ρR 0 S.xL S.xR)
    (A : SData nL nR) {q0 q1 m : ℝ}
    (hdw : ∀ᵐ ω ∂P, S.ζ ω < ⊤ → ∀ t1 : ℝ≥0, (t1 : ℝ≥0∞) < S.ζ ω →
      (∀ u : ℝ≥0, (u : ℝ≥0∞) < S.ζ ω → 0 < S.VR A.iP u ω - S.VR A.i0 u ω) ∧
      ∃ ts : ℝ≥0, t1 ≤ ts ∧ (ts : ℝ≥0∞) < S.ζ ω ∧ ∀ u : ℝ≥0, ts ≤ u → (u : ℝ≥0∞) < S.ζ ω →
        q1 < (S.VR A.iP u ω - S.VR A.i0 u ω) / (S.VR A.iP u ω - S.W u ω))
    (hok : SOk A S.ρL S.ρR q1 m) (hAq : A.q = S.q)
    (hiP : ∀ i, i ≤ A.iP) (hi0 : ∀ i, A.i0 ≤ i) (hjM : ∀ j, A.jM ≤ j)
    (hxM : S.xL A.jM = 0) (hx0 : 0 ≤ S.xR A.i0) (hD0 : 0 < S.xR A.iP - S.xR A.i0)
    (hq0 : 0 < q0) (hq01 : q0 < q1)
    (hc : ENNReal.ofReal (q1 ^ (-A.p) * ((1 + A.x ^ (-A.a)) ^ (A.p / A.a) * q0 ^ A.p)) ≤ 2⁻¹)
    {b R : ℝ} (hb : 0 < b) (hxb : S.xR A.iP ≤ b) (hq0h : q0 ≤ 1 / 2) (hRs : 8 / q0 ≤ R) :
    P {ω | S.ζ ω < ⊤ ∧ ∃ t : ℝ, 0 ≤ t ∧ ((t.toNNReal : ℝ≥0) : ℝ≥0∞) < S.ζ ω ∧
        ∃ up um : ℝ → ℝ, N9_2Unhit.FwdSol (fun s => S.W s.toNNReal ω) b t up ∧
          N9_2Unhit.FwdSol (fun s => S.W s.toNNReal ω) (-b) t um ∧ R * b / 2 < up t - um t} ≤
      ENNReal.ofReal (2 * (8 * Real.exp 1 / q0) ^ A.ε * R ^ (-A.ε)) := by
  have h16 : 16 ≤ 8 / q0 := by rw [le_div_iff₀ hq0]; linarith
  have hR8 : 8 ≤ R := by linarith
  have hR0 : 0 < R := by linarith
  set H := 2 * b / q0 with hHdef
  set L := R * b / 4 with hLdef
  have hHp : 0 < H := by positivity
  have hH : 2 * (S.xR A.iP - S.xR A.i0) / q0 ≤ H :=
    div_le_div_of_nonneg_right (by linarith) hq0.le
  have hz0 : S.z0 ∈ sRegion A := by
    refine ⟨?_, ?_, ?_⟩ <;>
      simp only [sD, sY, sG, sP, s0, sW, sM, Proc.z0, mul_zero, add_zero, hxM] <;> linarith
  have hG0 : sG A S.z0 ≤ H := by
    have e : sG A S.z0 = S.xR A.iP := by
      simp only [sG, sP, sM, Proc.z0, hxM, sub_zero]
    rw [e]
    have : b ≤ H := by
      rw [hHdef, le_div_iff₀ hq0]
      nlinarith
    linarith
  have hHL : H ≤ L := by
    rw [hHdef, hLdef, div_le_iff₀ hq0]
    have := (div_le_iff₀ hq0).1 hRs
    nlinarith
  have hT := tail_death S hE hthr A hok hAq hiP hi0 hjM hdw hxM.le hx0 hz0 hq0 hq01 hc hH hG0 hHL
  have hsub : P {ω | S.ζ ω < ⊤ ∧ ∃ t : ℝ, 0 ≤ t ∧ ((t.toNNReal : ℝ≥0) : ℝ≥0∞) < S.ζ ω ∧
        ∃ up um : ℝ → ℝ, N9_2Unhit.FwdSol (fun s => S.W s.toNNReal ω) b t up ∧
          N9_2Unhit.FwdSol (fun s => S.W s.toNNReal ω) (-b) t um ∧ R * b / 2 < up t - um t} ≤
      P {ω | S.ζ ω < ⊤ ∧ ∃ t : ℝ≥0, (t : ℝ≥0∞) < S.ζ ω ∧
        L ≤ S.VR A.iP t ω - S.VL A.jM t ω} := by
    refine measure_mono_ae ?_
    filter_upwards [hE.2.2.2.2] with ω hp
    rintro ⟨hζ, t, ht0, htζ, up, um, hup, hum, hw⟩
    exact ⟨hζ, t.toNNReal, htζ,
      gap_of_width hp hxM.le hb (by linarith) hxb hR8 ht0 htζ hup hum hw⟩
  refine hsub.trans (hT.trans (le_of_eq ?_))
  have hLe : 0 < L / Real.exp 1 := by positivity
  have hy : 0 < (L / Real.exp 1) ^ A.ε := Real.rpow_pos_of_pos hLe _
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_div_of_pos hy]
  congr 1
  rw [mul_div_assoc, ← Real.div_rpow hHp.le hLe.le,
    show H / (L / Real.exp 1) = 8 * Real.exp 1 / q0 / R by
      rw [hHdef, hLdef]
      field_simp
      ring,
    Real.div_rpow (by positivity) hR0.le, Real.rpow_neg hR0.le, div_eq_mul_inv, mul_assoc]

theorem sum_abs_ρL {w : Word} {l r : List ℝ} (h : w.hasWeights l r) :
    ∑ j, |w.ρL j| = (l.map abs).sum := by
  show ∑ i : Fin w.left.length, |(w.left.get i).2| = (l.map abs).sum
  rw [sum_abs_get_snd, h.1]

/-- **The width tail for a surviving right total** (`0 < k ≤ 4`, `-2 < r.sum`). -/
theorem widthTail_surv {k : ℝ} {l r : List ℝ} (hk : 0 < k) (hk4 : k ≤ 4) (hr : -2 < r.sum) :
    WidthTail k l r := by
  have hsL : 0 ≤ (l.map abs).sum := List.sum_nonneg fun x hx => by
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    exact abs_nonneg y
  have hsR : 0 ≤ (r.map abs).sum := List.sum_nonneg fun x hx => by
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    exact abs_nonneg y
  obtain ⟨p, a, x, ε, q0, q1, m, hq0, hq01, hq1, hε, hc, hsok⟩ := sok_params hk hk4 hr hsL hsR
  set R0 := 8 / q0 with hR0def
  have hR0p : 0 < R0 := by positivity
  set C := 2 * (8 * Real.exp 1 / q0) ^ ε + R0 ^ ε with hCdef
  refine ⟨C, ε, by positivity, hε, fun w hwl hrd hp b R hb hsite hR2 e X hX => ?_⟩
  have hR0 : 0 < R := by linarith
  obtain ⟨-, ⟨F, B, hPm, hE⟩, hae⟩ := hX
  haveI := hPm
  by_cases hRs : R < R0
  · refine prob_le_one.trans ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : R0 ^ (-ε) ≤ R ^ (-ε) := Real.rpow_le_rpow_of_nonpos hR0 hRs.le (by linarith)
    have h2 : R0 ^ ε * R0 ^ (-ε) = 1 := by
      rw [Real.rpow_neg hR0p.le, mul_inv_cancel₀ (by positivity)]
    have h3 : 0 ≤ 2 * (8 * Real.exp 1 / q0) ^ ε * R ^ (-ε) := by positivity
    have h4 : 0 < R0 ^ ε := by positivity
    nlinarith
  push Not at hRs
  have hq0h : q0 ≤ 1 / 2 := by linarith
  have hq1' : q1 < 1 := by linarith
  have hfin : ENNReal.ofReal (2 * (8 * Real.exp 1 / q0) ^ ε * R ^ (-ε)) ≤
      ENNReal.ofReal (C * R ^ (-ε)) := by
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have : 0 ≤ R0 ^ ε := by positivity
    linarith
  have hsum := sum_ρR hwl
  set S0 := runProc k w X B with hS0
  have hE0 : InteractingSLE.IsIntegratedSLEEvolution S0.q S0.xL S0.xR S0.ρL S0.ρR e.law F S0.W
      S0.VL S0.VR S0.B S0.ζ := hE
  have hcum0 : ∀ j, -2 < ∑ i ∈ Finset.univ.filter (fun i => S0.xL j ≤ S0.xL i), S0.ρL i :=
    fun j => lt_of_lt_of_le (by linarith : -2 < k / 2 - 2) (protects_sum hrd.1 hp (hrd.1.2.1 j))
  have hr0 : -2 < ∑ i, S0.ρR i := by
    rw [show (∑ i, S0.ρR i) = ∑ i, w.ρR i from rfl, hsum]
    exact hr
  have hrun : ∀ᵐ ω ∂e.law, S0.Path ω ∧ Continuous (fun t => S0.W t ω) ∧
      (∀ j, Continuous fun t => S0.VL j t ω) ∧ ∀ i, Continuous fun t => S0.VR i t ω := by
    filter_upwards [hE0.2.2.2.2, hae] with ω hpath hfg
    exact ⟨hpath, hfg.1.1, fun j => hfg.1.2.1 .left j.val, fun i => hfg.1.2.1 .right i.val⟩
  set Sset : Set e.space := {ω | (X ω).life < ⊤ ∧ ∃ t : ℝ, 0 ≤ t ∧
      ((t.toNNReal : ℝ≥0) : ℝ≥0∞) < (X ω).life ∧
      ∃ up um : ℝ → ℝ, N9_2Unhit.FwdSol (fun s => (X ω).W s.toNNReal) b t up ∧
        N9_2Unhit.FwdSol (fun s => (X ω).W s.toNNReal) (-b) t um ∧
        R * b / 2 < up t - um t} with hSset
  -- without right marks the lifetime is infinite
  by_cases hnR : w.right.length = 0
  · have h0 : e.law Sset = 0 := by
      refine measure_eq_zero_iff_ae_notMem.2 ?_
      filter_upwards [hrun] with ω ⟨hP, hW, hVL, hVR⟩
      rintro ⟨hlife, t, -, htl, -⟩
      have := life_top_of_merged hP hW hVL hVR hrd.1 hcum0 hr0 (σ := 0)
        (lt_of_le_of_lt (ENNReal.coe_le_coe.2 zero_le) htl)
        (fun i => absurd i.isLt (by omega))
      exact absurd this hlife.ne
    rw [h0]
    exact zero_le
  set iP : Fin w.right.length := ⟨w.right.length - 1, by omega⟩ with hiPdef
  have hiP : ∀ j : Fin w.right.length, j ≤ iP := fun j =>
    Fin.le_iff_val_le_val.2 (Nat.le_sub_one_of_lt j.isLt)
  set i0 : Fin w.right.length := ⟨0, by omega⟩ with hi0def
  have hi0 : ∀ j : Fin w.right.length, i0 ≤ j := fun j =>
    Fin.le_iff_val_le_val.2 (Nat.zero_le _)
  -- with all right marks at one site the lifetime is infinite
  by_cases hD0 : w.xR iP - w.xR i0 ≤ 0
  · have h0 : e.law Sset = 0 := by
      refine measure_eq_zero_iff_ae_notMem.2 ?_
      filter_upwards [hrun] with ω ⟨hP, hW, hVL, hVR⟩
      rintro ⟨hlife, t, -, htl, -⟩
      obtain ⟨hpos, -⟩ := death_window hP hW hVL hVR hrd.1 hcum0 hr0 hi0 hiP hlife htl
        (q1 := 0) (by norm_num)
      have h1 := hpos 0 (lt_of_le_of_lt (ENNReal.coe_le_coe.2 zero_le) htl)
      have e1 : S0.VR iP 0 ω = w.xR iP := hP.2.2.1 iP
      have e2 : S0.VR i0 0 ω = w.xR i0 := hP.2.2.1 i0
      linarith
    rw [h0]
    exact zero_le
  push Not at hD0
  have hx0 : 0 ≤ w.xR i0 := hrd.1.2.2.2 i0
  have hxb : w.xR iP ≤ b := hsite _ ⟨w.ρR iP, List.mem_iff_get.2 ⟨iP, rfl⟩⟩
  have hdw0 : ∀ᵐ ω ∂e.law, S0.Path ω ∧ (S0.ζ ω < ⊤ → ∀ t1 : ℝ≥0, (t1 : ℝ≥0∞) < S0.ζ ω →
      (∀ u : ℝ≥0, (u : ℝ≥0∞) < S0.ζ ω → 0 < S0.VR iP u ω - S0.VR i0 u ω) ∧
      ∃ ts : ℝ≥0, t1 ≤ ts ∧ (ts : ℝ≥0∞) < S0.ζ ω ∧ ∀ u : ℝ≥0, ts ≤ u → (u : ℝ≥0∞) < S0.ζ ω →
        q1 < (S0.VR iP u ω - S0.VR i0 u ω) / (S0.VR iP u ω - S0.W u ω)) := by
    filter_upwards [hrun] with ω ⟨hP, hW, hVL, hVR⟩
    exact ⟨hP, fun hζ t1 ht1 => death_window hP hW hVL hVR hrd.1 hcum0 hr0 hi0 hiP hζ ht1 hq1'⟩
  by_cases hneg : ∀ j, w.xL j < 0
  · -- a virtual left mark at `0`
    obtain ⟨G, hG, hPG, hGp⟩ := OnGood.exists_good hdw0
    have := OnGood.isProbabilityMeasure_onG hG hPG
    have hEG := OnGood.evolution_onG hG hPG hE
    obtain ⟨V, hE'⟩ := N2_5.seedLeftEvery N2_5.seedNoDefect k hk w.xL w.xR w.ρL w.ρR hrd.1 hneg
      (OnGood.onG e.law G) (OnGood.filt F G) _ _ _ _ _ hEG (fun y => (hGp y.1 y.2).1)
    set S := seedProc k w (fun y : G => X y.1) (fun t y => B t y.1) V with hS
    have hE2 : InteractingSLE.IsIntegratedSLEEvolution S.q S.xL S.xR S.ρL S.ρR
        (OnGood.onG e.law G) (OnGood.filt F G) S.W S.VL S.VR S.B S.ζ := hE'
    have exL : S.xL = (Fin.cons (0 : ℝ) w.xL : Fin (w.left.length + 1) → ℝ) := rfl
    have eρL : S.ρL = (Fin.cons (0 : ℝ) w.ρL : Fin (w.left.length + 1) → ℝ) := rfl
    have hthr' : ¬ InteractingSLE.ForceWord.ThresholdCondition S.ρL S.ρR 0 S.xL S.xR := by
      rintro (h | h)
      · have hs : ∑ j ∈ Finset.univ.filter (fun j => S.xL j = 0), S.ρL j = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          rw [Finset.mem_filter, exL] at hj
          rw [eρL]
          induction j using Fin.cases with
          | zero => simp
          | succ j =>
            simp only [Fin.cons_succ] at hj
            linarith [hneg j, hj.2]
        linarith
      · exact hrd.2 (Or.inr h)
    set A : SData (w.left.length + 1) w.right.length := ⟨k, p, a, x, ε, iP, i0, 0⟩ with hA
    have hsumL : ∑ j, |S.ρL j| = (l.map abs).sum := by
      rw [eρL, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, abs_zero, zero_add]
      exact sum_abs_ρL hwl
    have hok := hsok A S.ρL S.ρR rfl rfl rfl rfl rfl hsumL (sum_abs_ρR hwl) hsum
    have hT := tail_run S hE2 hthr' A (ae_of_all _ fun y => (hGp y.1 y.2).2) hok rfl hiP hi0
      (fun j => Fin.zero_le j) (by rw [exL]; rfl) hx0 hD0 hq0 hq01 hc hb hxb hq0h hRs
    have hdiff : e.law (Sset \ G) = 0 :=
      measure_mono_null (fun ω hω => hω.2) (ae_iff.1 hPG)
    have hinter : e.law (Sset ∩ G) = OnGood.onG e.law G (Subtype.val ⁻¹' Sset) := by
      rw [OnGood.onG, (MeasurableEmbedding.subtype_coe hG).comap_apply,
        Subtype.image_preimage_coe, inter_comm]
    calc e.law Sset ≤ e.law (Sset ∩ G) + e.law (Sset \ G) := measure_le_inter_add_sdiff _ _ _
      _ = OnGood.onG e.law G (Subtype.val ⁻¹' Sset) := by rw [hdiff, add_zero, hinter]
      _ ≤ _ := hT
      _ ≤ _ := hfin
  · -- a left mark at `0`
    push Not at hneg
    obtain ⟨j0, hj0⟩ := hneg
    have hnL : 0 < w.left.length := Fin.pos j0
    set jM : Fin w.left.length := ⟨0, hnL⟩ with hjMdef
    have hjM : ∀ j, jM ≤ j := fun j => Fin.le_iff_val_le_val.2 (Nat.zero_le _)
    have hxM : w.xL jM = 0 := le_antisymm (hrd.1.2.1 jM) (hj0.trans (hrd.1.1 (hjM j0)))
    set A : SData w.left.length w.right.length := ⟨k, p, a, x, ε, iP, i0, jM⟩ with hA
    have hok := hsok A S0.ρL S0.ρR rfl rfl rfl rfl rfl (sum_abs_ρL hwl) (sum_abs_ρR hwl) hsum
    have hT := tail_run S0 hE0 hrd.2 A (hdw0.mono fun ω h => h.2) hok rfl hiP hi0 hjM hxM hx0
      hD0 hq0 hq01 hc hb hxb hq0h hRs
    exact hT.trans hfin

end IGBlueprint.Lib.N10_5

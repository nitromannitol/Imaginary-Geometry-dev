import IGBlueprint.Lib.N10_5Stop
import IGBlueprint.Lib.N10_5Expo

/-!
# Node 10.5: the width tail for a killing right total

* `le_max_of_integral`: a function `f = f₀ + ∫ g` with `g ≤ 0` where `f > 0` stays below
  `max f₀ 0`;
* `width_le`: the images of `b` and `-b` are at most `b` beyond the outer right force process and
  the nearest left one, so their width is at most the gap plus `2b`;
* `tail_width`: the width event of an evolution has probability `O(R^-c)`;
* `widthTail`: `WidthTail k l r` for `0 < k ≤ 4` and `r.sum ≤ -2`;
* `n10_5_of_surv`: node 10.5 from `DriveTail` in the case `-2 < r.sum`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology intervalIntegral
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N10_5

open N2_6

/-- **Comparison.** A continuous `f = f₀ + ∫ g` on `[0, t]` with `g ≤ 0` almost everywhere where
`f > 0` stays below `max f₀ 0`. -/
theorem le_max_of_integral {f g : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) (hf : ContinuousOn f (Icc 0 t))
    (hg : IntervalIntegrable g volume 0 t)
    (he : ∀ s ∈ Icc 0 t, f s = f 0 + ∫ u in (0 : ℝ)..s, g u)
    (hneg : ∀ᵐ s ∂volume, s ∈ Icc 0 t → 0 < f s → g s ≤ 0) : f t ≤ max (f 0) 0 := by
  set m := max (f 0) 0 with hm
  by_contra hlt
  push Not at hlt
  set A := Icc 0 t ∩ f ⁻¹' Iic m with hA
  have hAc : IsCompact A := isCompact_Icc.of_isClosed_subset
    (hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
  have hA0 : (0 : ℝ) ∈ A := ⟨⟨le_rfl, ht⟩, (le_max_left _ _ : f 0 ≤ m)⟩
  obtain ⟨τ, hτA, hτmax⟩ := hAc.exists_isGreatest ⟨0, hA0⟩
  have hτt : τ < t := lt_of_le_of_ne hτA.1.2 fun h => by
    have := hτA.2
    rw [h] at this
    exact absurd this (not_le.2 hlt)
  have hpos : ∀ s ∈ Ioc τ t, m < f s := fun s hs => by
    by_contra hns
    push Not at hns
    have := hτmax ⟨⟨hτA.1.1.trans hs.1.le, hs.2⟩, hns⟩
    linarith [hs.1]
  have hgτ : IntervalIntegrable g volume τ t :=
    hg.mono_set (by
      rw [uIcc_of_le hτt.le, uIcc_of_le ht]
      exact Icc_subset_Icc hτA.1.1 le_rfl)
  have hdiff : f t - f τ = ∫ u in τ..t, g u := by
    rw [he t ⟨ht, le_rfl⟩, he τ hτA.1, add_sub_add_left_eq_sub,
      integral_interval_sub_left hg (hg.mono_set (by
        rw [uIcc_of_le hτA.1.1, uIcc_of_le ht]
        exact Icc_subset_Icc le_rfl hτA.1.2))]
  have hint : ∫ u in τ..t, g u ≤ ∫ u in τ..t, (0 : ℝ) := by
    refine integral_mono_ae_restrict hτt.le hgτ intervalIntegrable_const ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hneg,
      ae_restrict_of_ae ((countable_singleton τ).ae_notMem volume)] with s hs h1 h2
    have hsI : s ∈ Ioc τ t := ⟨lt_of_le_of_ne hs.1 (Ne.symm h2), hs.2⟩
    exact h1 ⟨hτA.1.1.trans hs.1, hs.2⟩ ((le_max_right _ _).trans_lt (hpos s hsI))
  rw [intervalIntegral.integral_zero] at hint
  have := hτA.2
  simp only [mem_preimage, mem_Iic] at this
  linarith

variable {nL nR : ℕ} {Ω : Type*} {S : Proc Ω nL nR}

/-- **The width of the images is at most the gap plus `2b`.** -/
theorem width_le {ω : Ω} (h : S.Path ω) {iP : Fin nR} {jM : Fin nL} {t b : ℝ} (ht : 0 ≤ t)
    (htζ : ((t.toNNReal : ℝ≥0) : ℝ≥0∞) < S.ζ ω) {P M : ℝ → ℝ}
    (hF : Flow (fun s => S.W s.toNNReal ω) P M t) (hb : 0 ≤ b) (hPb : P 0 ≤ S.xR iP + b)
    (hMb : S.xL jM - b ≤ M 0) :
    P t - M t ≤ S.VR iP t.toNNReal ω - S.VL jM t.toNNReal ω + 2 * b := by
  obtain ⟨-, -, -, hcW, hcL, hcR, -, hLw, hwR, -, hintL, hintR, -, hvLeq, hvReq, hcolL, hcolR,
    -⟩ := h
  have hlt : ∀ s ∈ Icc (0 : ℝ) t, ((s.toNNReal : ℝ≥0) : ℝ≥0∞) < S.ζ ω := fun s hs =>
    lt_of_le_of_lt (ENNReal.coe_le_coe.2 (Real.toNNReal_le_toNNReal hs.2)) htζ
  have hcomp : ∀ {v : ℝ≥0 → ℝ}, ContinuousOn v {s : ℝ≥0 | (s : ℝ≥0∞) < S.ζ ω} →
      ContinuousOn (fun s : ℝ => v s.toNNReal) (Icc 0 t) := fun hv =>
    hv.comp continuous_real_toNNReal.continuousOn fun s hs => hlt s hs
  have hIcc : uIcc (0 : ℝ) t = Icc 0 t := uIcc_of_le ht
  have htt : ((t.toNNReal : ℝ≥0) : ℝ) = t := Real.coe_toNNReal t ht
  have hsub : ∀ s ∈ Icc (0 : ℝ) t, uIcc 0 s ⊆ uIcc 0 t := fun s hs => by
    rw [hIcc, uIcc_of_le hs.1]
    exact Icc_subset_Icc le_rfl hs.2
  have h0ζ : ((0 : ℝ≥0) : ℝ≥0∞) < S.ζ ω := by
    have := hlt 0 ⟨le_rfl, ht⟩
    simpa using this
  have hR0 : S.VR iP (0 : ℝ).toNNReal ω = S.xR iP := by
    have := hvReq 0 h0ζ iP
    simpa using this
  have hL0 : S.VL jM (0 : ℝ).toNNReal ω = S.xL jM := by
    have := hvLeq 0 h0ζ jM
    simpa using this
  have hflip : ∀ v : ℝ≥0 → ℝ, (∀ s : ℝ≥0, (s : ℝ≥0∞) < S.ζ ω →
      IntervalIntegrable (fun u : ℝ => (S.W u.toNNReal ω - v u.toNNReal)⁻¹) volume 0 s) →
      IntervalIntegrable (fun u : ℝ => 2 / (v u.toNNReal - S.W u.toNNReal ω)) volume 0 t := by
    intro v hv
    have h1 := (hv t.toNNReal htζ).const_mul (-2)
    rw [htt] at h1
    refine h1.congr fun u _ => ?_
    rw [div_eq_mul_inv, ← neg_sub, inv_neg]
    ring
  -- right
  have hR : P t - S.VR iP t.toNNReal ω ≤ b := by
    have hi1 : IntervalIntegrable (fun s => 2 / (P s - S.W s.toNNReal ω)) volume 0 t :=
      (hF.contP).intervalIntegrable_of_Icc ht
    have hi2 := hflip (fun u => S.VR iP u ω) fun s hs => hintR s hs iP
    have hnull : ∀ᵐ u ∂(volume : Measure ℝ), u ∉ {s : ℝ | 0 ≤ s ∧
        (s.toNNReal : ℝ≥0∞) < S.ζ ω ∧ S.W s.toNNReal ω = S.VR iP s.toNNReal ω} :=
      measure_eq_zero_iff_ae_notMem.1 (hcolR iP)
    have key := le_max_of_integral (f := fun s => P s - S.VR iP s.toNNReal ω)
      (g := fun s => 2 / (P s - S.W s.toNNReal ω) - 2 / (S.VR iP s.toNNReal ω - S.W s.toNNReal ω))
      ht ((hF.2.1).sub (hcomp (hcR iP))) (hi1.sub hi2)
      (fun s hs => by
        show P s - S.VR iP s.toNNReal ω = (P 0 - S.VR iP (0 : ℝ).toNNReal ω) +
          ∫ u in (0 : ℝ)..s, (2 / (P u - S.W u.toNNReal ω) -
            2 / (S.VR iP u.toNNReal ω - S.W u.toNNReal ω))
        rw [hF.2.2.2.2.1 s hs, show S.VR iP s.toNNReal ω = _ from hvReq s.toNNReal (hlt s hs) iP, Real.coe_toNNReal s hs.1,
          integral_sub (hi1.mono_set (hsub s hs)) (hi2.mono_set (hsub s hs)), hR0]
        ring)
      (by
        filter_upwards [hnull] with s hn hs hfs
        have hfs' : 0 < P s - S.VR iP s.toNNReal ω := hfs
        have hne : S.W s.toNNReal ω ≠ S.VR iP s.toNNReal ω := fun he => hn ⟨hs.1, hlt s hs, he⟩
        have h1 : S.W s.toNNReal ω < S.VR iP s.toNNReal ω :=
          lt_of_le_of_ne (hwR _ (hlt s hs) iP) hne
        have := div_le_div_of_nonneg_left (zero_le_two : (0 : ℝ) ≤ 2) (sub_pos.2 h1)
          (by linarith : S.VR iP s.toNNReal ω - S.W s.toNNReal ω ≤ P s - S.W s.toNNReal ω)
        show 2 / (P s - S.W s.toNNReal ω) - 2 / (S.VR iP s.toNNReal ω - S.W s.toNNReal ω) ≤ 0
        linarith)
    have hf0 : P 0 - S.VR iP (0 : ℝ).toNNReal ω ≤ b := by rw [hR0]; linarith
    exact key.trans (max_le hf0 hb)
  -- left
  have hL : S.VL jM t.toNNReal ω - M t ≤ b := by
    have hi1 : IntervalIntegrable (fun s => 2 / (M s - S.W s.toNNReal ω)) volume 0 t :=
      (hF.contM).intervalIntegrable_of_Icc ht
    have hi2 := hflip (fun u => S.VL jM u ω) fun s hs => hintL s hs jM
    have hnull : ∀ᵐ u ∂(volume : Measure ℝ), u ∉ {s : ℝ | 0 ≤ s ∧
        (s.toNNReal : ℝ≥0∞) < S.ζ ω ∧ S.W s.toNNReal ω = S.VL jM s.toNNReal ω} :=
      measure_eq_zero_iff_ae_notMem.1 (hcolL jM)
    have key := le_max_of_integral (f := fun s => S.VL jM s.toNNReal ω - M s)
      (g := fun s => 2 / (S.VL jM s.toNNReal ω - S.W s.toNNReal ω) - 2 / (M s - S.W s.toNNReal ω))
      ht ((hcomp (hcL jM)).sub (hF.2.2.1)) (hi2.sub hi1)
      (fun s hs => by
        show S.VL jM s.toNNReal ω - M s = (S.VL jM (0 : ℝ).toNNReal ω - M 0) +
          ∫ u in (0 : ℝ)..s, (2 / (S.VL jM u.toNNReal ω - S.W u.toNNReal ω) -
            2 / (M u - S.W u.toNNReal ω))
        rw [hF.2.2.2.2.2 s hs, show S.VL jM s.toNNReal ω = _ from hvLeq s.toNNReal (hlt s hs) jM, Real.coe_toNNReal s hs.1,
          integral_sub (hi2.mono_set (hsub s hs)) (hi1.mono_set (hsub s hs)), hL0]
        ring)
      (by
        filter_upwards [hnull] with s hn hs hfs
        have hfs' : 0 < S.VL jM s.toNNReal ω - M s := hfs
        have hne : S.W s.toNNReal ω ≠ S.VL jM s.toNNReal ω := fun he => hn ⟨hs.1, hlt s hs, he⟩
        have h1 : S.VL jM s.toNNReal ω < S.W s.toNNReal ω :=
          lt_of_le_of_ne (hLw _ (hlt s hs) jM) hne.symm
        have := div_le_div_of_nonneg_left (zero_le_two : (0 : ℝ) ≤ 2) (sub_pos.2 h1)
          (by linarith : S.W s.toNNReal ω - S.VL jM s.toNNReal ω ≤ S.W s.toNNReal ω - M s)
        have e1 : 2 / (S.VL jM s.toNNReal ω - S.W s.toNNReal ω) =
            -(2 / (S.W s.toNNReal ω - S.VL jM s.toNNReal ω)) := by rw [← neg_sub, div_neg]
        have e2 : 2 / (M s - S.W s.toNNReal ω) = -(2 / (S.W s.toNNReal ω - M s)) := by
          rw [← neg_sub, div_neg]
        show 2 / (S.VL jM s.toNNReal ω - S.W s.toNNReal ω) - 2 / (M s - S.W s.toNNReal ω) ≤ 0
        rw [e1, e2]
        linarith)
    have hf0 : S.VL jM (0 : ℝ).toNNReal ω - M 0 ≤ b := by rw [hL0]; linarith
    exact key.trans (max_le hf0 hb)
  linarith

/-- **The width event of an evolution has probability `O(R^-c)`.** -/
theorem tail_width {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} (S : Proc Ω nL nR)
    (hE : InteractingSLE.IsIntegratedSLEEvolution S.q S.xL S.xR S.ρL S.ρR P F S.W S.VL S.VR
      S.B S.ζ)
    (hord : InteractingSLE.IsOrderedForceWord S.xL S.xR)
    (hthr : ¬ InteractingSLE.ForceWord.ThresholdCondition S.ρL S.ρR 0 S.xL S.xR)
    (hq : 0 < S.q) (hc : ∑ i, S.ρR i ≤ -2)
    (iP : Fin nR) (hiP : ∀ i, i ≤ iP) (jM : Fin nL) (hjM : ∀ j, jM ≤ j) (hxM : S.xL jM = 0)
    (hN0 : 0 < S.xR iP) (hEL : EffLeft S jM) {b R : ℝ} (hb : 0 < b) (hxb : S.xR iP ≤ b)
    (hR : 8 ≤ R) :
    P {ω | ∃ t : ℝ, 0 ≤ t ∧ ((t.toNNReal : ℝ≥0) : ℝ≥0∞) < S.ζ ω ∧
        ∃ up um : ℝ → ℝ, N9_2Unhit.FwdSol (fun s => S.W s.toNNReal ω) b t up ∧
          N9_2Unhit.FwdSol (fun s => S.W s.toNNReal ω) (-b) t um ∧ R * b / 2 < up t - um t} ≤
      ENNReal.ofReal ((2 + ∑ i, |S.ρR i|) * (4 / R) ^ ewF S.q S.ρR) := by
  have hR0 : 0 < R := by linarith
  have hL : 0 < R * b / 4 := by positivity
  have hsub : P {ω | ∃ t : ℝ, 0 ≤ t ∧ ((t.toNNReal : ℝ≥0) : ℝ≥0∞) < S.ζ ω ∧
        ∃ up um : ℝ → ℝ, N9_2Unhit.FwdSol (fun s => S.W s.toNNReal ω) b t up ∧
          N9_2Unhit.FwdSol (fun s => S.W s.toNNReal ω) (-b) t um ∧ R * b / 2 < up t - um t} ≤
      P {ω | ∃ t : ℝ≥0, (t : ℝ≥0∞) < S.ζ ω ∧ R * b / 4 ≤ S.VR iP t ω - S.VL jM t ω} := by
    refine measure_mono_ae ?_
    filter_upwards [hE.2.2.2.2] with ω hp
    rintro ⟨t, ht0, htζ, up, um, hup, hum, hw⟩
    have hp' : S.Path ω := hp
    obtain ⟨hW0, -, -, hcW, -⟩ := hp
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
        linarith)
      (by
        show S.xL jM - b ≤ um 0 + S.W (0 : ℝ).toNNReal ω
        rw [Real.toNNReal_zero, hW00, hum0, hxM]
        linarith)
    refine ⟨t.toNNReal, htζ, ?_⟩
    have e : (up t + S.W t.toNNReal ω) - (um t + S.W t.toNNReal ω) = up t - um t := by ring
    have hR4 : R * b / 4 ≤ R * b / 2 - 2 * b := by nlinarith
    linarith
  refine hsub.trans ((tail_ev S hE hord hthr hq hc iP hiP jM hjM hxM hN0 hEL hL).trans ?_)
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ ?_)
  · have hew : 0 ≤ ewF S.q S.ρR := div_nonneg hq.le (by
      have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => abs_nonneg (S.ρR i)
      linarith)
    refine Real.rpow_le_rpow (by positivity) ?_ hew
    rw [div_le_div_iff₀ hL hR0]
    nlinarith
  · have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => abs_nonneg (S.ρR i)
    linarith

/-- The force processes of a run, as a process. -/
def runProc {Ω : Type} (q : ℝ) (w : Word) (X : Ω → Stage) (B : ℝ≥0 → Ω → ℝ) :
    Proc Ω w.left.length w.right.length where
  q := q
  xL := w.xL
  xR := w.xR
  ρL := w.ρL
  ρR := w.ρR
  W t ω := (X ω).W t
  VL i t ω := (X ω).left w i t
  VR i t ω := (X ω).right w i t
  B := B
  ζ ω := (X ω).life

theorem sum_abs_get_snd (l : Marks) :
    ∑ i : Fin l.length, |(l.get i).2| = ((l.map Prod.snd).map abs).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.length_cons, Fin.sum_univ_succ, List.get_cons_zero, List.map_cons,
      List.sum_cons]
    rw [← ih]
    rfl

theorem sum_abs_ρR {w : Word} {l r : List ℝ} (h : w.hasWeights l r) :
    ∑ i, |w.ρR i| = (r.map abs).sum := by
  show ∑ i : Fin w.right.length, |(w.right.get i).2| = (r.map abs).sum
  rw [sum_abs_get_snd, h.2]

theorem sum_filter_cons {n : ℕ} (x ρ : Fin n → ℝ) {c : ℝ} (hc : c ≤ 0) :
    ∑ i ∈ Finset.univ.filter (fun i => c ≤ (Fin.cons (0 : ℝ) x : Fin (n + 1) → ℝ) i),
      (Fin.cons (0 : ℝ) ρ : Fin (n + 1) → ℝ) i =
    ∑ i ∈ Finset.univ.filter (fun i => c ≤ x i), ρ i := by
  rw [Finset.sum_filter, Fin.sum_univ_succ, Finset.sum_filter]
  simp only [Fin.cons_zero, Fin.cons_succ, ite_self, zero_add]

/-- **The width tail for a killing right total** (`0 < k ≤ 4`). -/
theorem widthTail {k : ℝ} {l r : List ℝ} (hk : 0 < k) (hk4 : k ≤ 4) (hr : r.sum ≤ -2) :
    WidthTail k l r := by
  set A := (r.map abs).sum with hA
  have hA0 : 0 ≤ A := List.sum_nonneg fun x hx => by
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    exact abs_nonneg y
  set c := k / (16 * (2 + A)) with hcdef
  have hc : 0 < c := by positivity
  refine ⟨(2 + A) * 4 ^ c + 8 ^ c, c, by positivity, hc,
    fun w hwl hrd hp b R hb hsite hR2 e X hX => ?_⟩
  have hR0 : 0 < R := by linarith
  obtain ⟨-, ⟨F, B, hPm, hE⟩, -⟩ := hX
  haveI := hPm
  by_cases hR8 : R < 8
  · refine prob_le_one.trans ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : (8 : ℝ) ^ (-c) ≤ R ^ (-c) :=
      Real.rpow_le_rpow_of_nonpos hR0 hR8.le (by linarith)
    have h2 : (8 : ℝ) ^ c * 8 ^ (-c) = 1 := by
      rw [Real.rpow_neg (by norm_num), mul_inv_cancel₀ (by positivity)]
    have h3 : 0 ≤ (2 + A) * 4 ^ c * R ^ (-c) := by positivity
    have h4 : 0 < (8 : ℝ) ^ c := by positivity
    nlinarith
  push Not at hR8
  have hc' : ∑ i, w.ρR i ≤ -2 := by rw [sum_ρR hwl]; exact hr
  have hnR : 0 < w.right.length := by
    by_contra h0
    have hs : ∑ i, w.ρR i = 0 := Finset.sum_eq_zero fun i _ => absurd i.isLt (by omega)
    linarith
  set iP : Fin w.right.length := ⟨w.right.length - 1, by omega⟩ with hiPdef
  have hiP : ∀ j : Fin w.right.length, j ≤ iP := fun j =>
    Fin.le_iff_val_le_val.2 (Nat.le_sub_one_of_lt j.isLt)
  have hxb : w.xR iP ≤ b := hsite _ ⟨w.ρR iP, List.mem_iff_get.2 ⟨iP, rfl⟩⟩
  have hN0 : 0 < w.xR iP := by
    refine lt_of_le_of_ne (hrd.1.2.2.2 iP) fun h0 => hrd.2 (Or.inr ?_)
    have hall : ∀ i, w.xR i = 0 := fun i =>
      le_antisymm ((hrd.1.2.2.1 (hiP i)).trans h0.symm.le) (hrd.1.2.2.2 i)
    beta_reduce
    rw [Finset.filter_true_of_mem fun i _ => hall i]
    exact hc'
  have hsumA : ∑ i, |w.ρR i| = A := sum_abs_ρR hwl
  have hq4 : k / 2 - 2 ≤ 0 := by linarith
  have hfin : ENNReal.ofReal ((2 + ∑ i, |w.ρR i|) * (4 / R) ^ ewF k w.ρR) ≤
      ENNReal.ofReal (((2 + A) * 4 ^ c + 8 ^ c) * R ^ (-c)) := by
    refine ENNReal.ofReal_le_ofReal ?_
    have he : ewF k w.ρR = c := by rw [ewF, hsumA]
    rw [hsumA, he, Real.div_rpow (by norm_num) hR0.le, Real.rpow_neg hR0.le, div_eq_mul_inv]
    have h1 : 0 ≤ (8 : ℝ) ^ c * (R ^ c)⁻¹ := by positivity
    have e : ((2 + A) * 4 ^ c + 8 ^ c) * (R ^ c)⁻¹ =
        (2 + A) * (4 ^ c * (R ^ c)⁻¹) + 8 ^ c * (R ^ c)⁻¹ := by ring
    rw [e]
    linarith
  by_cases hneg : ∀ j, w.xL j < 0
  · obtain ⟨G, hG, hPG, hGp⟩ := OnGood.exists_good hE.2.2.2.2
    have := OnGood.isProbabilityMeasure_onG hG hPG
    have hEG := OnGood.evolution_onG hG hPG hE
    obtain ⟨V, hE'⟩ := N2_5.seedLeftEvery N2_5.seedNoDefect k hk w.xL w.xR w.ρL w.ρR hrd.1 hneg
      (OnGood.onG e.law G) (OnGood.filt F G) _ _ _ _ _ hEG (fun y => hGp y.1 y.2)
    set S := seedProc k w (fun y : G => X y.1) (fun t y => B t y.1) V with hS
    have hE2 : InteractingSLE.IsIntegratedSLEEvolution S.q S.xL S.xR S.ρL S.ρR
        (OnGood.onG e.law G) (OnGood.filt F G) S.W S.VL S.VR S.B S.ζ := hE'
    have exL : S.xL = (Fin.cons (0 : ℝ) w.xL : Fin (w.left.length + 1) → ℝ) := rfl
    have eρL : S.ρL = (Fin.cons (0 : ℝ) w.ρL : Fin (w.left.length + 1) → ℝ) := rfl
    have hxL0 : ∀ j, S.xL j ≤ 0 := fun j => by
      rw [exL]
      induction j using Fin.cases with
      | zero => simp
      | succ j => simpa using hrd.1.2.1 j
    have hord' : InteractingSLE.IsOrderedForceWord S.xL S.xR := by
      refine ⟨fun a b hab => ?_, hxL0, hrd.1.2.2.1, hrd.1.2.2.2⟩
      induction b using Fin.cases with
      | zero =>
        have : a = 0 := le_antisymm hab (Fin.zero_le _)
        rw [this]
      | succ j =>
        induction a using Fin.cases with
        | zero => rw [exL]; simpa using hrd.1.2.1 j
        | succ i => rw [exL]; simpa using hrd.1.1 (Fin.succ_le_succ_iff.1 hab)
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
    have hEL : EffLeft S 0 := effLeft_of hord' (fun j => Fin.zero_le j) hq4 fun j => by
      have hc0 := hxL0 j
      rw [exL] at hc0 ⊢
      rw [eρL, sum_filter_cons _ _ hc0]
      exact protects_sum hrd.1 hp hc0
    have hT := tail_width S hE2 hord' hthr' hk hc' iP hiP 0 (fun j => Fin.zero_le j) rfl hN0
      hEL hb hxb hR8
    set Sset : Set e.space := {ω | (X ω).life < ⊤ ∧ ∃ t : ℝ, 0 ≤ t ∧
        ((t.toNNReal : ℝ≥0) : ℝ≥0∞) < (X ω).life ∧
        ∃ up um : ℝ → ℝ, N9_2Unhit.FwdSol (fun s => (X ω).W s.toNNReal) b t up ∧
          N9_2Unhit.FwdSol (fun s => (X ω).W s.toNNReal) (-b) t um ∧
          R * b / 2 < up t - um t} with hSset
    have hdiff : e.law (Sset \ G) = 0 :=
      measure_mono_null (fun ω hω => hω.2) (ae_iff.1 hPG)
    have hinter : e.law (Sset ∩ G) = OnGood.onG e.law G (Subtype.val ⁻¹' Sset) := by
      rw [OnGood.onG, (MeasurableEmbedding.subtype_coe hG).comap_apply,
        Subtype.image_preimage_coe, inter_comm]
    calc e.law Sset ≤ e.law (Sset ∩ G) + e.law (Sset \ G) := measure_le_inter_add_diff _ _ _
      _ = OnGood.onG e.law G (Subtype.val ⁻¹' Sset) := by rw [hdiff, add_zero, hinter]
      _ ≤ _ := measure_mono fun y hy => hy.2
      _ ≤ _ := hT
      _ ≤ _ := hfin
  · push Not at hneg
    obtain ⟨j0, hj0⟩ := hneg
    have hnL : 0 < w.left.length := Fin.pos j0
    set jM : Fin w.left.length := ⟨0, hnL⟩ with hjMdef
    have hjM : ∀ j, jM ≤ j := fun j => Fin.le_iff_val_le_val.2 (Nat.zero_le _)
    have hxM : w.xL jM = 0 := le_antisymm (hrd.1.2.1 jM) (hj0.trans (hrd.1.1 (hjM j0)))
    set S := runProc k w X B with hS
    have hE2 : InteractingSLE.IsIntegratedSLEEvolution S.q S.xL S.xR S.ρL S.ρR e.law F S.W S.VL
        S.VR S.B S.ζ := hE
    have hEL : EffLeft S jM := effLeft_of (S := S) hrd.1 hjM hq4 fun j =>
      protects_sum hrd.1 hp (hrd.1.2.1 j)
    have hT := tail_width S hE2 hrd.1 hrd.2 hk hc' iP hiP jM hjM hxM hN0 hEL hb hxb hR8
    exact (measure_mono fun ω hω => hω.2).trans (hT.trans hfin)

/-- **Node 10.5 reduced to a surviving right total.** For `ordinary k`, the conclusion of node
10.5 follows from `DriveTail k l r` in the case `-2 < r.sum`. -/
theorem n10_5_of_surv {k : ℝ} (hk : ordinary k) {l r : List ℝ}
    (hsurv : -2 < r.sum → DriveTail k l r) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ w : Word, w.hasWeights l r → w.ready → w.protects k .left →
    ∀ b R : ℝ, 0 < b → (∀ x ∈ w.sites .right, x ≤ b) → 2 ≤ R →
      (stageLaw k w).real {a | a.life < ⊤ ∧ ∃ t : ℝ≥0, (t : ℝ≥0∞) ≤ a.life ∧
        R*b < ‖a.η t‖} ≤ C*R^(-c) :=
  n10_5_of_driveTail hk.1 (driveTail_of_cases hk.1 (fun hr => widthTail hk.1 hk.2 hr) hsurv)

end IGBlueprint.Lib.N10_5

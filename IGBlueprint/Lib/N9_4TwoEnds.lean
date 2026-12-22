import IGBlueprint.Lib.N9_4Ends
import IGBlueprint.Lib.N2_6Core

/-!
# Node 9.4: two terminal totals at most `-2`, the conclusion

On an infinite lifetime without a collision of the driver with an outer force process the gap
between the outer force processes grows like the square root of time, against the bound on the
expected logarithm of the gap.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N9_4

open IGBlueprint IGBlueprint.Lib.N2_6

/-! ### Real functions -/

/-- Two gaps whose sum is fed by their reciprocals grow like the square root of time. -/
theorem gap_growth {N M : ℝ → ℝ} {T : ℝ} (hN : Continuous N) (hM : Continuous M)
    (hN0 : ∀ s, 0 < N s) (hM0 : ∀ s, 0 < M s) (hT : 0 ≤ T) {g0 : ℝ} (hg0 : 0 ≤ g0)
    (h : ∀ t, 0 ≤ t → N t + M t = g0 + ∫ s in (0 : ℝ)..t, (2 / N s + 2 / M s)) :
    (∀ s t, 0 ≤ s → s ≤ t → N s + M s ≤ N t + M t) ∧ 8 * T ≤ (N T + M T) ^ 2 := by
  have hc : Continuous fun s => 2 / N s + 2 / M s :=
    (continuous_const.div hN fun s => (hN0 s).ne').add
      (continuous_const.div hM fun s => (hM0 s).ne')
  have hmono : ∀ s t, 0 ≤ s → s ≤ t → N s + M s ≤ N t + M t := by
    intro s t hs hst
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := volume) 0 s) (hc.intervalIntegrable s t)
    have h2 : 0 ≤ ∫ u in s..t, (2 / N u + 2 / M u) :=
      intervalIntegral.integral_nonneg hst fun u _ =>
        add_nonneg (div_nonneg (by norm_num) (hN0 u).le) (div_nonneg (by norm_num) (hM0 u).le)
    rw [h s hs, h t (hs.trans hst)]
    linarith
  refine ⟨hmono, ?_⟩
  set GT := N T + M T with hGT
  have hGT0 : 0 < GT := add_pos (hN0 T) (hM0 T)
  have hlow : ∀ s ∈ Icc (0 : ℝ) T, 8 / GT ≤ 2 / N s + 2 / M s := by
    intro s hs
    have hNs := hN0 s
    have hMs := hM0 s
    have hle : N s + M s ≤ GT := hmono s T hs.1 hs.2
    have h1 : 8 / GT ≤ 8 / (N s + M s) :=
      div_le_div_of_nonneg_left (by norm_num) (add_pos hNs hMs) hle
    refine h1.trans ?_
    rw [div_add_div _ _ hNs.ne' hMs.ne', div_le_div_iff₀ (add_pos hNs hMs) (mul_pos hNs hMs)]
    nlinarith [sq_nonneg (N s - M s)]
  have h1 : ∫ _ in (0 : ℝ)..T, 8 / GT ≤ ∫ s in (0 : ℝ)..T, (2 / N s + 2 / M s) :=
    intervalIntegral.integral_mono_on hT intervalIntegrable_const (hc.intervalIntegrable _ _)
      hlow
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
  have h2 : T * (8 / GT) ≤ GT := by
    have h3 := h T hT
    rw [← hGT] at h3
    linarith
  rw [← mul_div_assoc, div_le_iff₀ hGT0] at h2
  nlinarith

/-- Two positive continuous ratios stay away from zero on a compact interval. -/
theorem ratio_lower {f g : ℝ≥0 → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hf0 : ∀ s, 0 < f s) (hg0 : ∀ s, 0 < g s) (T : ℝ≥0) (k0 : ℕ) :
    ∃ k : ℕ, ∀ s, s ≤ T → 1 / (((k0 + k : ℕ) : ℝ) + 1) < f s ∧
      1 / (((k0 + k : ℕ) : ℝ) + 1) < g s := by
  obtain ⟨u, -, hu⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_isMinOn
    ⟨0, le_rfl, zero_le⟩ (hf.min hg).continuousOn
  have hpos : 0 < min (f u) (g u) := lt_min (hf0 u) (hg0 u)
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hpos
  refine ⟨k, fun s hs => ?_⟩
  have h1 : 1 / (((k0 + k : ℕ) : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) := by
    refine one_div_le_one_div_of_le (by positivity) ?_
    push_cast
    linarith [(Nat.cast_nonneg k0 : (0 : ℝ) ≤ k0)]
  have h2 := isMinOn_iff.1 hu s ⟨zero_le, hs⟩
  have h3 := (h1.trans_lt hk).trans_le h2
  exact ⟨h3.trans_le (min_le_left _ _), h3.trans_le (min_le_right _ _)⟩

/-! ### The region -/

theorem mem_reg {nL nR : ℕ} (D : ObsData nL nR) (hη : 0 < D.η) {z : Co nL nR × ℝ}
    (hN : oW D z < oP D z) (hM : oM D z < oW D z)
    (hR : ∀ i, oW D z ≤ z.1.2.2 i ∧ z.1.2.2 i ≤ oP D z)
    (hL : ∀ j, z.1.2.1 j ≤ oW D z ∧ oM D z ≤ z.1.2.1 j) : z ∈ reg D := by
  have hG : 0 < oG D z := by
    unfold oG
    linarith
  have hηG : 0 < D.η * oG D z := mul_pos hη hG
  refine ⟨⟨hG, ?_, fun i => ?_, fun j => ?_⟩, ⟨?_, ?_, fun i => ?_, fun j => ?_⟩⟩
  · unfold oN
    linarith
  · linarith [(hR i).2]
  · linarith [(hL j).1]
  · rw [oG_swap]
    exact hG
  · rw [oN_swap]
    linarith
  · have eη : (swapD D).η = D.η := rfl
    rw [oP_swap, oG_swap, eη]
    show 0 < -oM D z - -z.1.2.1 i + D.η * oG D z
    linarith [(hL i).2]
  · rw [oP_swap]
    show 0 < -oM D z - -z.1.2.2 j
    linarith [(hR j).1]

theorem gg_lt {nL nR : ℕ} (D : ObsData nL nR) {z : Co nL nR × ℝ} {ε : ℝ}
    (h1 : ε < (oP D z - oW D z) / oG D z) (h2 : ε < (oW D z - oM D z) / oG D z) :
    gg D z < -ε := by
  have e1 : gauge D z < -ε := by
    show -(oN D z / oG D z) < -ε
    exact neg_lt_neg h1
  have e2 : gauge (swapD D) (mir nL nR z) < -ε := by
    show -(oN (swapD D) (mir nL nR z) / oG (swapD D) (mir nL nR z)) < -ε
    rw [oN_swap, oG_swap]
    exact neg_lt_neg h2
  exact max_lt e1 e2

/-! ### The collision -/

theorem ae_contact_two {q : ℝ} {w : Word} (hq : 0 < q) (hw : w.ready)
    (hρ : 2 + ∑ i, w.ρR i ≤ 0) (hl : 2 + ∑ j, w.ρL j ≤ 0)
    {iP : Fin w.right.length} {jM : Fin w.left.length}
    (hiP : ∀ i, i ≤ iP) (hjM : ∀ j, j ≤ jM) (hx : 0 < w.xR iP) (hy : w.xL jM < 0)
    (e : Experiment) (X : e.space → Stage) (hR : Runs q w e.law X) :
    ∀ᵐ ω ∂e.law, (X ω).life = ⊤ →
      ∃ t, (X ω).V .right iP t = (X ω).W t ∨ (X ω).V .left jM t = (X ω).W t := by
  obtain ⟨-, ⟨F, B, hEv⟩, -⟩ := hR
  obtain ⟨hPm, hE⟩ := hEv
  haveI := hPm
  have hX := InteractingSLE.Coupling.isMeasurableKilledDriving_of_adaptedBefore
    hE.2.1 hE.2.2.1 hE.2.2.2.1
  obtain ⟨Tn, ⟨hTs, hTm, hTlt, hTex⟩, -⟩ := hE.exists_isAnnouncingSeq_drivingFiltration hq hw.2 hX
  have hTG : ∀ m, IsStoppingTime (InteractingSLE.usualAugmentation F e.law)
      fun ω => (Tn m ω : WithTop ℝ≥0) := fun m =>
    InteractingSLE.Ito.isStoppingTime_usualAugmentation_of_drivingFiltration hE hX (hTs m)
  set S := procOf q w X B with hSdef
  have hgood : ∀ᵐ ω ∂e.law, S.Good Tn ω ∧ ∀ t : ℝ≥0, (t : ℝ≥0∞) < (X ω).life →
      ∃ k, t ≤ Tn k ω := by
    filter_upwards [hE.2.2.2.2, hE.1.1.cont, ae_all_iff.2 hTlt, hTex] with ω h1 h2 h3 h4
    exact ⟨⟨h1, h2, h3⟩, h4⟩
  obtain ⟨G, hGmeas, hGae, hGgood⟩ := OnGood.exists_good hgood
  have hG : ∀ ω ∈ G, S.Good Tn ω := fun ω hω => (hGgood ω hω).1
  have hGc : e.law Gᶜ = 0 := ae_iff.1 hGae
  have hGm0 : MeasurableSet[InteractingSLE.usualAugmentation F e.law 0] G := by
    have h := InteractingSLE.Ito.measurableSet_usualAugmentation_of_null (𝓕 := F) hGmeas.compl
      hGc 0
    simpa only [compl_compl] using h.compl
  have hBA := InteractingSLE.Ito.isFilteredBrownianReal_usualAugmentation hE.1
  have hBg : InteractingSLE.IsFilteredBrownianReal (InteractingSLE.usualAugmentation F e.law)
      (S.Bg G) e.law := by
    have h := (InteractingSLE.Ito.isFilteredBrownianReal_modify hBA hGmeas hGc
      (fun ω hω => (hG ω hω).2.1)).1
    rw [InteractingSLE.Ito.nullAugmented_usualAugmentation] at h
    exact h
  have hle := InteractingSLE.Ito.le_usualAugmentation F e.law
  have hWA : InteractingSLE.AdaptedBefore (InteractingSLE.usualAugmentation F e.law) S.ζ S.W :=
    InteractingSLE.Ito.adaptedBefore_mono hle hE.2.1
  have hVLA : ∀ j, InteractingSLE.AdaptedBefore (InteractingSLE.usualAugmentation F e.law) S.ζ
      (S.VL j) := fun j => InteractingSLE.Ito.adaptedBefore_mono hle (hE.2.2.1 j)
  have hVRA : ∀ i, InteractingSLE.AdaptedBefore (InteractingSLE.usualAugmentation F e.law) S.ζ
      (S.VR i) := fun i => InteractingSLE.Ito.adaptedBefore_mono hle (hE.2.2.2.1 i)
  have hBm : ∀ t, Measurable[InteractingSLE.usualAugmentation F e.law t] (S.B t) :=
    fun t => hBA.2.1 t
  have hSq : 0 < S.q := hq
  -- the word
  set x := w.xR iP with hxdef
  set y := w.xL jM with hydef
  have hxR : ∀ i, 0 ≤ w.xR i ∧ w.xR i ≤ x := fun i =>
    ⟨hw.1.2.2.2 i, hw.1.2.2.1 (hiP i)⟩
  have hxL : ∀ j, y ≤ w.xL j ∧ w.xL j ≤ 0 := fun j => ⟨hw.1.1 (hjM j), hw.1.2.1 j⟩
  have hxy : 0 < x - y := by linarith
  -- the set to be shown null
  set Bad : Set e.space := {ω | ω ∈ G ∧ S.ζ ω = ⊤ ∧
    ∀ t : ℝ≥0, S.W t ω ≠ S.VR iP t ω ∧ S.W t ω ≠ S.VL jM t ω} with hBad
  suffices h0 : e.law Bad = 0 by
    filter_upwards [hGae, measure_eq_zero_iff_ae_notMem.1 h0] with ω hω hn hlife
    by_contra hcon
    exact hn ⟨hω, hlife, fun t => ⟨fun h => hcon ⟨t, Or.inl h.symm⟩,
      fun h => hcon ⟨t, Or.inr h.symm⟩⟩⟩
  -- the constants
  have hsum0 : 0 ≤ (∑ j, |w.ρL j| * (w.left.length : ℝ)) +
      ∑ i, |w.ρR i| * (w.right.length : ℝ) :=
    add_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _))
  set Θ : ℝ := 4 * ((∑ j, |w.ρL j| * (w.left.length : ℝ)) +
    ∑ i, |w.ρR i| * (w.right.length : ℝ)) / (q * (1 / 4)) + 1 with hΘ
  have hΘ0 : 0 < Θ := by
    rw [hΘ]
    have : 0 ≤ 4 * ((∑ j, |w.ρL j| * (w.left.length : ℝ)) +
        ∑ i, |w.ρR i| * (w.right.length : ℝ)) / (q * (1 / 4)) :=
      div_nonneg (mul_nonneg (by norm_num) hsum0) (mul_nonneg hq.le (by norm_num))
    linarith
  have hΘq : 4 * ((∑ j, |w.ρL j| * (w.left.length : ℝ)) +
      ∑ i, |w.ρR i| * (w.right.length : ℝ)) ≤ Θ * (q * (1 / 4)) := by
    have hq4 : 0 < q * (1 / 4) := mul_pos hq (by norm_num)
    rw [hΘ, add_mul, div_mul_cancel₀ _ hq4.ne']
    linarith
  let D : ℝ → ObsData w.left.length w.right.length := fun η =>
    ⟨q, 1 / 2, η, Θ, q / 64, w.ρR, w.ρL, iP, jM⟩
  have hPar : ∀ η, 0 < η → η ≤ 1 → Params (D η) := by
    intro η hη hη1
    have es : (1 - (D η).p) / 2 = 1 / 4 := by
      show (1 - (1 / 2 : ℝ)) / 2 = 1 / 4
      norm_num
    refine ⟨hq, by show (0 : ℝ) < 1 / 2; norm_num, by show (1 / 2 : ℝ) < 1; norm_num, hη, hη1,
      hΘ0, ?_, hρ, hl, jM.pos, iP.pos, fun j => ?_, fun i => ?_⟩
    · rw [es]
      show q / 64 = q * (1 / 2) * (1 / 4) / 8
      ring
    · rw [es]
      show 4 * |w.ρL j| * (w.left.length : ℝ) ≤ Θ * (q * (1 / 4))
      refine le_trans ?_ hΘq
      have h1 := Finset.single_le_sum (f := fun j => |w.ρL j| * (w.left.length : ℝ))
        (fun j _ => mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _)) (Finset.mem_univ j)
      have h2 : 0 ≤ ∑ i, |w.ρR i| * (w.right.length : ℝ) :=
        Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _)
      linarith
    · rw [es]
      show 4 * |w.ρR i| * (w.right.length : ℝ) ≤ Θ * (q * (1 / 4))
      refine le_trans ?_ hΘq
      have h1 := Finset.single_le_sum (f := fun i => |w.ρR i| * (w.right.length : ℝ))
        (fun i _ => mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _)) (Finset.mem_univ i)
      have h2 : 0 ≤ ∑ j, |w.ρL j| * (w.left.length : ℝ) :=
        Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _)
      linarith
  set C : ℝ := (cc₁ (D 1).p (aa (D 1)) (bb (D 1)) * sideC (D 1) +
      cc₂ (D 1).p (aa (D 1)) (bb (D 1)) * sideC (swapD (D 1))) /
    ((cc₁ (D 1).p (aa (D 1)) (bb (D 1)) + cc₂ (D 1).p (aa (D 1)) (bb (D 1))) * (D 1).k) with hC
  -- the start
  obtain ⟨k0, hk0⟩ := exists_nat_one_div_lt (show 0 < min (x / (x - y)) (-y / (x - y)) from
    lt_min (div_pos hx hxy) (div_pos (neg_pos.2 hy) hxy))
  have key : ∀ L : ℝ, 0 < L → e.law Bad ≤ ENNReal.ofReal (C / L) := by
    intro L hL
    set t₁ : ℝ≥0 := (Real.exp (2 * (L + Real.log (x - y))) / 8).toNNReal with ht₁
    have ht₁c : (t₁ : ℝ) = Real.exp (2 * (L + Real.log (x - y))) / 8 := by
      rw [ht₁, Real.coe_toNNReal _ (div_nonneg (Real.exp_pos _).le (by norm_num))]
    set rN : ℝ≥0 → e.space → ℝ := fun s ω =>
      (S.VR iP s ω - S.W s ω) / (S.VR iP s ω - S.VL jM s ω) with hrN
    set rM : ℝ≥0 → e.space → ℝ := fun s ω =>
      (S.W s ω - S.VL jM s ω) / (S.VR iP s ω - S.VL jM s ω) with hrM
    let ε : ℕ → ℝ := fun k => 1 / (((k0 + k : ℕ) : ℝ) + 1)
    have hε0 : ∀ k, 0 < ε k := fun k => by positivity
    have hε1 : ∀ k, ε k ≤ 1 := fun k => by
      show 1 / (((k0 + k : ℕ) : ℝ) + 1) ≤ 1
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg (k0 + k) : (0 : ℝ) ≤ ((k0 + k : ℕ) : ℝ))]
    have hεmono : ∀ k k', k ≤ k' → ε k' ≤ ε k := fun k k' hkk => by
      refine one_div_le_one_div_of_le (by positivity) ?_
      have : ((k0 + k : ℕ) : ℝ) ≤ ((k0 + k' : ℕ) : ℝ) := by exact_mod_cast Nat.add_le_add_left hkk k0
      linarith
    have hεstart : ∀ k, ε k < x / (x - y) ∧ ε k < -y / (x - y) := fun k => by
      have h1 : ε k ≤ 1 / ((k0 : ℝ) + 1) := by
        refine one_div_le_one_div_of_le (by positivity) ?_
        have : (k0 : ℝ) ≤ ((k0 + k : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right k0 k
        linarith
      have h2 := h1.trans_lt hk0
      exact ⟨h2.trans_le (min_le_left _ _), h2.trans_le (min_le_right _ _)⟩
    set A : ℕ → Set e.space := fun k => {ω | ω ∈ Bad ∧ ∀ s, s ≤ t₁ → ε k < rN s ω ∧ ε k < rM s ω}
      with hA
    have hAmono : Monotone A := fun k k' hkk ω hω =>
      ⟨hω.1, fun s hs => ⟨(hεmono k k' hkk).trans_lt (hω.2 s hs).1,
        (hεmono k k' hkk).trans_lt (hω.2 s hs).2⟩⟩
    -- the paths of a bad outcome
    have hpaths : ∀ ω ∈ Bad,
        Continuous (fun s => S.W s ω) ∧ Continuous (fun s => S.VR iP s ω) ∧
        Continuous (fun s => S.VL jM s ω) ∧
        (∀ s, 0 < S.VR iP s ω - S.W s ω) ∧ (∀ s, 0 < S.W s ω - S.VL jM s ω) ∧
        (∀ s t : ℝ≥0, s ≤ t → S.VR iP s ω - S.VL jM s ω ≤ S.VR iP t ω - S.VL jM t ω) ∧
        8 * (t₁ : ℝ) ≤ (S.VR iP t₁ ω - S.VL jM t₁ ω) ^ 2 := by
      intro ω hω
      obtain ⟨hωG, hζ, hne⟩ := hω
      have hpath : S.Path ω := (hG ω hωG).1
      have hlt : ∀ t : ℝ≥0, (t : ℝ≥0∞) < S.ζ ω := fun t => by
        rw [hζ]
        exact ENNReal.coe_lt_top
      have huniv : {t : ℝ≥0 | (t : ℝ≥0∞) < S.ζ ω} = univ := eq_univ_of_forall hlt
      obtain ⟨-, hvL0, hvR0, hwc, hcL, hcR, -, hLw, hwR, -, -, -, -, hvLeq, hvReq, -⟩ := hpath
      rw [huniv, continuousOn_univ] at hwc
      have hcR' : Continuous (fun s => S.VR iP s ω) := by
        have h := hcR iP
        rwa [huniv, continuousOn_univ] at h
      have hcL' : Continuous (fun s => S.VL jM s ω) := by
        have h := hcL jM
        rwa [huniv, continuousOn_univ] at h
      have hNpos : ∀ s, 0 < S.VR iP s ω - S.W s ω := fun s =>
        sub_pos.2 (lt_of_le_of_ne (hwR s (hlt s) iP) (hne s).1)
      have hMpos : ∀ s, 0 < S.W s ω - S.VL jM s ω := fun s =>
        sub_pos.2 (lt_of_le_of_ne (hLw s (hlt s) jM) (Ne.symm (hne s).2))
      have hNc : Continuous fun s : ℝ => S.VR iP s.toNNReal ω - S.W s.toNNReal ω :=
        (hcR'.sub hwc).comp continuous_real_toNNReal
      have hMc : Continuous fun s : ℝ => S.W s.toNNReal ω - S.VL jM s.toNNReal ω :=
        (hwc.sub hcL').comp continuous_real_toNNReal
      have heq : ∀ t : ℝ, 0 ≤ t →
          (S.VR iP t.toNNReal ω - S.W t.toNNReal ω) +
            (S.W t.toNNReal ω - S.VL jM t.toNNReal ω) =
          (x - y) + ∫ s in (0 : ℝ)..t, (2 / (S.VR iP s.toNNReal ω - S.W s.toNNReal ω) +
            2 / (S.W s.toNNReal ω - S.VL jM s.toNNReal ω)) := by
        intro t ht
        have h1 : S.VR iP t.toNNReal ω = x + ∫ s in (0 : ℝ)..(t.toNNReal : ℝ),
            2 / (S.VR iP s.toNNReal ω - S.W s.toNNReal ω) := hvReq t.toNNReal (hlt _) iP
        have h2 : S.VL jM t.toNNReal ω = y + ∫ s in (0 : ℝ)..(t.toNNReal : ℝ),
            2 / (S.VL jM s.toNNReal ω - S.W s.toNNReal ω) := hvLeq t.toNNReal (hlt _) jM
        rw [Real.coe_toNNReal t ht] at h1 h2
        have e2 : (∫ s in (0 : ℝ)..t, 2 / (S.VL jM s.toNNReal ω - S.W s.toNNReal ω)) =
            -∫ s in (0 : ℝ)..t, 2 / (S.W s.toNNReal ω - S.VL jM s.toNNReal ω) := by
          rw [← intervalIntegral.integral_neg]
          refine intervalIntegral.integral_congr fun s _ => ?_
          show 2 / (S.VL jM s.toNNReal ω - S.W s.toNNReal ω) =
            -(2 / (S.W s.toNNReal ω - S.VL jM s.toNNReal ω))
          rw [← div_neg, neg_sub]
        have i1 : IntervalIntegrable
            (fun s : ℝ => 2 / (S.VR iP s.toNNReal ω - S.W s.toNNReal ω)) volume 0 t :=
          (continuous_const.div hNc fun s => (hNpos _).ne').intervalIntegrable _ _
        have i2 : IntervalIntegrable
            (fun s : ℝ => 2 / (S.W s.toNNReal ω - S.VL jM s.toNNReal ω)) volume 0 t :=
          (continuous_const.div hMc fun s => (hMpos _).ne').intervalIntegrable _ _
        rw [intervalIntegral.integral_add i1 i2]
        linarith
      obtain ⟨hmono, hbig⟩ := gap_growth (T := (t₁ : ℝ)) hNc hMc (fun s => hNpos _)
        (fun s => hMpos _) t₁.2 hxy.le heq
      refine ⟨hwc, hcR', hcL', hNpos, hMpos, fun s t hst => ?_, ?_⟩
      · have h := hmono (s : ℝ) (t : ℝ) s.2 (NNReal.coe_le_coe.2 hst)
        simp only [Real.toNNReal_coe] at h
        linarith
      · simp only [Real.toNNReal_coe] at hbig
        have e1 : S.VR iP t₁ ω - S.W t₁ ω + (S.W t₁ ω - S.VL jM t₁ ω) =
            S.VR iP t₁ ω - S.VL jM t₁ ω := by ring
        rwa [e1] at hbig
    have hcover : Bad ⊆ ⋃ k, A k := by
      intro ω hω
      obtain ⟨hwc, hcR, hcL, hN, hM, -, -⟩ := hpaths ω hω
      have hGpos : ∀ s, 0 < S.VR iP s ω - S.VL jM s ω := fun s => by
        have := hN s
        have := hM s
        linarith
      have hGc' : Continuous fun s => S.VR iP s ω - S.VL jM s ω := hcR.sub hcL
      obtain ⟨k, hk⟩ := ratio_lower (f := fun s => rN s ω) (g := fun s => rM s ω)
        ((hcR.sub hwc).div hGc' fun s => (hGpos s).ne')
        ((hwc.sub hcL).div hGc' fun s => (hGpos s).ne')
        (fun s => div_pos (hN s) (hGpos s)) (fun s => div_pos (hM s) (hGpos s)) t₁ k0
      exact mem_iUnion.2 ⟨k, hω, hk⟩
    have hAk : ∀ k, e.law (A k) ≤ ENNReal.ofReal (C / L) := by
      intro k
      have eW0 : oW (D (ε k)) (N9_4.z₀ S) = 0 := by
        simp only [oW, N9_4.z₀, mul_zero, add_zero]
      have eP0 : oP (D (ε k)) (N9_4.z₀ S) = x := rfl
      have eM0 : oM (D (ε k)) (N9_4.z₀ S) = y := rfl
      have eG0 : oG (D (ε k)) (N9_4.z₀ S) = x - y := rfl
      have hz0U : N9_4.z₀ S ∈ reg (D (ε k)) := by
        refine mem_reg (D (ε k)) (hε0 k) ?_ ?_ (fun i => ?_) (fun j => ?_)
        · rw [eW0, eP0]; exact hx
        · rw [eW0, eM0]; exact hy
        · rw [eW0, eP0]
          show (0 : ℝ) ≤ w.xR i ∧ w.xR i ≤ x
          exact hxR i
        · rw [eW0, eM0]
          show w.xL j ≤ 0 ∧ y ≤ w.xL j
          exact ⟨(hxL j).2, (hxL j).1⟩
      have hz0g : gg (D (ε k)) (N9_4.z₀ S) < -(ε k) := by
        refine gg_lt (D (ε k)) ?_ ?_
        · rw [eP0, eW0, eG0, sub_zero]; exact (hεstart k).1
        · rw [eM0, eW0, eG0, zero_sub]; exact (hεstart k).2
      have hX0 : ∀ᶠ n in atTop,
          N9_4.z₀ S ∉ InteractingSLE.Zhan.exitSet (reg (D (ε k))) (gg (D (ε k))) (-(ε k)) n :=
        eventually_notMem_exitSet (isOpen_reg _) (compl_reg_nonempty _) hz0U hz0g
      obtain ⟨N1, hN1⟩ := eventually_atTop.1 hX0
      set f : ℕ → e.space → ℝ := fun n ω =>
        Real.log (oG (D (ε k)) (Zt (D (ε k)) S G Tn (ε k) n ω)) -
          Real.log (oG (D (ε k)) (N9_4.z₀ S)) with hf
      have hev : ∀ ω ∈ A k, ∀ᶠ n in atTop, L ≤ f n ω := by
        intro ω hω
        obtain ⟨hωB, hrat⟩ := hω
        have hωG : ω ∈ G := hωB.1
        have hζ : S.ζ ω = ⊤ := hωB.2.1
        obtain ⟨hwc, hcR, hcL, hN, hM, hmono, hbig⟩ := hpaths ω hωB
        have hpath : S.Path ω := (hG ω hωG).1
        have hBc : Continuous (S.B · ω) := (hG ω hωG).2.1
        have hlt : ∀ t : ℝ≥0, (t : ℝ≥0∞) < S.ζ ω := fun t => by
          rw [hζ]
          exact ENNReal.coe_lt_top
        -- the path up to `t₁` is a compact part of the region
        set γ : ℝ≥0 → Co w.left.length w.right.length × ℝ := fun s => (S.cof s ω, S.B s ω)
          with hγ
        have hγc : Continuous γ := by
          have h := Proc.continuousOn_cof hpath hBc
          rw [show {t : ℝ≥0 | (t : ℝ≥0∞) < S.ζ ω} = univ from eq_univ_of_forall hlt,
            continuousOn_univ] at h
          exact h.prodMk hBc
        set K := γ '' Icc 0 t₁ with hK
        have hKc : IsCompact K := isCompact_Icc.image hγc
        have hKne : K.Nonempty := ⟨γ 0, 0, ⟨le_rfl, zero_le⟩, rfl⟩
        have hKprop : ∀ p ∈ K, p ∈ reg (D (ε k)) ∧ gg (D (ε k)) p < -(ε k) := by
          rintro p ⟨s, hs, rfl⟩
          have eW : oW (D (ε k)) (γ s) = S.W s ω := by
            show S.W s ω - Real.sqrt S.q * S.B s ω + Real.sqrt q * S.B s ω = S.W s ω
            have : S.q = q := rfl
            rw [this]
            ring
          have eP : oP (D (ε k)) (γ s) = S.VR iP s ω := rfl
          have eM : oM (D (ε k)) (γ s) = S.VL jM s ω := rfl
          obtain ⟨-, -, -, -, -, -, hanti, hLw, hwR, hmonoR, -⟩ := hpath
          refine ⟨mem_reg (D (ε k)) (hε0 k) ?_ ?_ (fun i => ?_) (fun j => ?_),
            gg_lt (D (ε k)) ?_ ?_⟩
          · rw [eW, eP]; exact sub_pos.1 (hN s)
          · rw [eW, eM]; exact sub_pos.1 (hM s)
          · rw [eW, eP]
            show S.W s ω ≤ S.VR i s ω ∧ S.VR i s ω ≤ S.VR iP s ω
            exact ⟨hwR s (hlt s) i, hmonoR s (hlt s) (hiP i)⟩
          · rw [eW, eM]
            show S.VL j s ω ≤ S.W s ω ∧ S.VL jM s ω ≤ S.VL j s ω
            exact ⟨hLw s (hlt s) j, hanti s (hlt s) (hjM j)⟩
          · have h := (hrat s hs.2).1
            rw [eP, eW]
            exact h
          · have h := (hrat s hs.2).2
            rw [eW, eM]
            exact h
        have hcompl : IsClosed (reg (D (ε k)))ᶜ := (isOpen_reg _).isClosed_compl
        obtain ⟨p0, hp0, hmin⟩ := hKc.exists_isMinOn hKne
          (continuous_infDist_pt (reg (D (ε k)))ᶜ).continuousOn
        have hd0 : 0 < infDist p0 (reg (D (ε k)))ᶜ :=
          (hcompl.notMem_iff_infDist_pos (compl_reg_nonempty _)).1
            (not_not_intro (hKprop p0 hp0).1)
        obtain ⟨R, hR'⟩ := hKc.isBounded.exists_norm_le
        obtain ⟨m, hm⟩ := exists_nat_one_div_lt hd0
        obtain ⟨n2, hn2⟩ := exists_nat_gt R
        obtain ⟨n3, hn3⟩ := (hGgood ω hωG).2 t₁ (hlt t₁)
        filter_upwards [eventually_ge_atTop m, eventually_ge_atTop n2, eventually_ge_atTop n3,
          eventually_ge_atTop ⌈(t₁ : ℝ)⌉₊] with n h1 h2 h3 h4
        have htn : t₁ ≤ Tn n ω := hn3.trans (hTm ω h3)
        have htnn : t₁ ≤ (n : ℝ≥0) := by
          rw [← NNReal.coe_le_coe, NNReal.coe_natCast]
          exact (Nat.le_ceil _).trans (by exact_mod_cast h4)
        have hnot : ∀ s, s ≤ t₁ → InteractingSLE.Zhan.pathX (S.Lam G (Tn n)) (S.Bg G) s ω ∉
            InteractingSLE.Zhan.exitSet (reg (D (ε k))) (gg (D (ε k))) (-(ε k)) n := by
          intro s hs hmem
          have e1 : InteractingSLE.Zhan.pathX (S.Lam G (Tn n)) (S.Bg G) s ω = γ s := by
            show (S.Lam G (Tn n) s ω, S.Bg G s ω) = (S.cof s ω, S.B s ω)
            rw [Proc.Lam_of_le hωG (hs.trans htn)]
            simp only [Proc.Bg, hωG, ↓reduceIte]
          rw [e1] at hmem
          have hsK : γ s ∈ K := ⟨s, ⟨zero_le, hs⟩, rfl⟩
          rcases hmem with h | h | h
          · have h5 : infDist p0 (reg (D (ε k)))ᶜ ≤ infDist (γ s) (reg (D (ε k)))ᶜ :=
              isMinOn_iff.1 hmin _ hsK
            have h6 : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := by
              refine one_div_le_one_div_of_le (by positivity) ?_
              have : (m : ℝ) ≤ n := by exact_mod_cast h1
              linarith
            exact absurd ((h5.trans h).trans h6) (not_le.2 hm)
          · have h5 : (n2 : ℝ) ≤ n := by exact_mod_cast h2
            exact absurd ((h.trans (hR' _ hsK)).trans_lt (hn2.trans_le h5)) (lt_irrefl _)
          · exact absurd h.2 (not_le.2 (hKprop _ hsK).2)
        have htloc : t₁ ≤ InteractingSLE.Zhan.locStop G (S.Lam G (Tn n)) (S.Bg G)
            (reg (D (ε k))) (gg (D (ε k))) (-(ε k)) n ω := by
          unfold InteractingSLE.Zhan.locStop
          rw [if_pos hωG]
          unfold MeasureTheory.hittingBtwn
          split_ifs with h
          · refine le_csInf ?_ fun i hi => ?_
            · obtain ⟨j, hj, hjs⟩ := h
              exact ⟨j, hj, hjs⟩
            · exact le_of_not_ge fun hc => hnot i hc hi.2
          · exact htnn
        set σ := tau (D (ε k)) S G Tn (ε k) n ω with hσ
        have htσ : t₁ ≤ σ := le_min htloc htn
        have hσT : σ ≤ Tn n ω := tau_le_T ω
        have eZ : Zt (D (ε k)) S G Tn (ε k) n ω = γ σ := by
          show (S.Lam G (Tn n) σ ω, S.Bg G σ ω) = (S.cof σ ω, S.B σ ω)
          rw [Proc.Lam_of_le hωG hσT]
          simp only [Proc.Bg, hωG, ↓reduceIte]
        have eG : oG (D (ε k)) (γ σ) = S.VR iP σ ω - S.VL jM σ ω := rfl
        have h5 := hmono t₁ σ htσ
        have h6 : Real.exp (L + Real.log (x - y)) ≤ S.VR iP t₁ ω - S.VL jM t₁ ω := by
          have h7 : 8 * (t₁ : ℝ) = Real.exp (L + Real.log (x - y)) ^ 2 := by
            rw [ht₁c, ← Real.exp_nat_mul]
            push_cast
            ring
          have hpos : 0 ≤ S.VR iP t₁ ω - S.VL jM t₁ ω := by
            have := hN t₁
            have := hM t₁
            linarith
          rw [h7] at hbig
          exact (sq_le_sq₀ (Real.exp_pos _).le hpos).1 hbig
        have h8 : L + Real.log (x - y) ≤ Real.log (S.VR iP σ ω - S.VL jM σ ω) := by
          have h9 := Real.log_le_log (Real.exp_pos _) (h6.trans h5)
          rwa [Real.log_exp] at h9
        show L ≤ Real.log (oG (D (ε k)) (Zt (D (ε k)) S G Tn (ε k) n ω)) -
          Real.log (oG (D (ε k)) (N9_4.z₀ S))
        rw [eZ, eG, eG0]
        linarith
      have htail : ∀ n, N1 ≤ n → e.law {ω | L ≤ f n ω} ≤ ENNReal.ofReal (C / L) := by
        intro n hn
        have h := lintegral_two (D := D (ε k)) (S := S) (G := G) (T := Tn) (ε := ε k) (n := n)
          (P := e.law) (𝓖 := InteractingSLE.usualAugmentation F e.law)
          (hPar _ (hε0 k) (hε1 k)) hSq hG hGm0 hWA hVLA hVRA hBm hBg hTG (hN1 n hn)
          hxR hxL rfl rfl rfl rfl hiP hjM
        exact tail_of_moment h.1 hL h.2
      have hsub : A k ⊆ ⋃ N, ⋂ n ∈ Ici N, {ω | L ≤ f n ω} := by
        intro ω hω
        obtain ⟨N, hN⟩ := eventually_atTop.1 (hev ω hω)
        exact mem_iUnion.2 ⟨N, mem_iInter₂.2 fun n hn => hN n hn⟩
      have hmonoI : Monotone fun N => ⋂ n ∈ Ici N, {ω | L ≤ f n ω} := fun N N' hNN =>
        biInter_subset_biInter_left (Ici_subset_Ici.2 hNN)
      refine (measure_mono hsub).trans ?_
      rw [hmonoI.measure_iUnion]
      refine iSup_le fun N => ?_
      exact (measure_mono (biInter_subset_of_mem (mem_Ici.2 (le_max_left N N1)))).trans
        (htail _ (le_max_right _ _))
    refine (measure_mono hcover).trans ?_
    rw [hAmono.measure_iUnion]
    exact iSup_le hAk
  have hlim : Tendsto (fun L : ℝ => ENNReal.ofReal (C / L)) atTop (𝓝 0) := by
    have h := ENNReal.tendsto_ofReal
      (Filter.Tendsto.div_atTop (tendsto_const_nhds (x := C)) tendsto_id)
    rwa [ENNReal.ofReal_zero] at h
  exact le_antisymm (ge_of_tendsto hlim ((eventually_gt_atTop 0).mono key)) zero_le

/-! ### Swallowing -/

/-- The drive seen from the left. -/
def mirD (a : Drive) : Drive := ⟨fun t => -a.W t, fun s i t => -a.V s i t, a.life⟩

theorem exposed_of_mirD (a : Drive) {x : ℝ} {t : ℝ≥0} (h : (mirD a).exposed (-x) t) :
    a.exposed x t := by
  obtain ⟨u, hu⟩ := h
  have h2 := InteractingSLE.LP.isForwardSol_neg hu
  have eW : (-(mirD a).realDriver) = a.realDriver := by
    funext s
    show - -a.W s.toNNReal = a.W s.toNNReal
    rw [neg_neg]
  have ex : InteractingSLE.LP.reflectC ((-x : ℝ) : ℂ) = (x : ℂ) := by
    unfold InteractingSLE.LP.reflectC
    rw [Complex.conj_ofReal]
    push_cast
    ring
  rw [eW, ex] at h2
  exact ⟨_, h2⟩

theorem swallows_of_mirD (a : Drive) {x : ℝ} {t : ℝ≥0} (h : (mirD a).swallows (-x) t)
    (hm : ∀ v, a.exposed x v → (mirD a).exposed (-x) v) : a.swallows x t :=
  ⟨h.1, h.2.1, fun hE => h.2.2.1 (hm t hE), fun v hv => exposed_of_mirD a (h.2.2.2 v hv)⟩

theorem mirD_mirD (a : Drive) : mirD (mirD a) = a := by
  cases a
  simp only [mirD, neg_neg]

theorem exposed_mirD (a : Drive) (x : ℝ) (t : ℝ≥0) (h : a.exposed x t) :
    (mirD a).exposed (-x) t := by
  refine exposed_of_mirD (mirD a) ?_
  rwa [mirD_mirD, neg_neg]

/-- **Two terminal totals at most `-2`.** -/
theorem twoEnds : TwoEnds := by
  intro q w hq hw htR htL x y hx hy
  by_cases hx0 : x = 0
  · exact Filter.Eventually.of_forall fun _ => Or.inl hx0
  by_cases hy0 : y = 0
  · exact Filter.Eventually.of_forall fun _ => Or.inr (Or.inl hy0)
  have hS := isStageLaw_stageLaw hq hw.1
  -- the outermost marks
  obtain ⟨b, hb⟩ := hx.1
  have hb' : (x, b) ∈ w.right := hb
  obtain ⟨i, hi⟩ := List.mem_iff_get.1 hb'
  have hxi : w.xR i = x := by
    show (w.right.get i).1 = x
    rw [hi]
  obtain ⟨c, hc⟩ := hy.1
  have hc' : (y, c) ∈ w.left := hc
  obtain ⟨j, hj⟩ := List.mem_iff_get.1 hc'
  have hyj : w.xL j = y := by
    show (w.left.get j).1 = y
    rw [hj]
  have hiL : w.right.length - 1 < w.right.length := by
    have := i.isLt
    omega
  have hjL : w.left.length - 1 < w.left.length := by
    have := j.isLt
    omega
  set iP : Fin w.right.length := ⟨_, hiL⟩ with hiPdef
  set jM : Fin w.left.length := ⟨_, hjL⟩ with hjMdef
  have hiP : ∀ i, i ≤ iP := fun i => by
    rw [Fin.le_def]
    show i.val ≤ w.right.length - 1
    have := i.isLt
    omega
  have hjM : ∀ j, j ≤ jM := fun j => by
    rw [Fin.le_def]
    show j.val ≤ w.left.length - 1
    have := j.isLt
    omega
  have exP : w.xR iP = x := by
    refine le_antisymm (hx.2 ⟨(w.right.get iP).2, ?_⟩) (hxi ▸ hw.1.2.2.1 (hiP i))
    exact List.get_mem w.right iP
  have eyM : w.xL jM = y := by
    refine le_antisymm (hyj ▸ hw.1.1 (hjM j)) (hy.2 ⟨(w.left.get jM).2, ?_⟩)
    exact List.get_mem w.left jM
  have hxpos : 0 < x := lt_of_le_of_ne (sites_right_nonneg hw.1 hx.1) (Ne.symm hx0)
  have hyneg : y < 0 := lt_of_le_of_ne (hyj ▸ hw.1.2.1 j) hy0
  have hxR : 0 < w.xR iP := by rw [exP]; exact hxpos
  have hyL : w.xL jM < 0 := by rw [eyM]; exact hyneg
  have hmy : 0 < -y := neg_pos.2 hyneg
  have hρ : 2 + ∑ i, w.ρR i ≤ 0 := by
    have e : ∑ i, w.ρR i = w.total .right := rfl
    rw [e]
    linarith
  have hl : 2 + ∑ j, w.ρL j ≤ 0 := by
    have e : ∑ j, w.ρL j = w.total .left := rfl
    rw [e]
    linarith
  -- transfer to the stage law
  have hD : Measurable fun a : Stage => a.toDrive := measurable_fst.comp measurable_stageObs
  have hLm : Measurable fun a : Stage => a.life :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_driveObs.comp hD)))
  have hWm : Measurable fun a : Stage => a.W := measurable_fst.comp (measurable_driveObs.comp hD)
  have hWn : Measurable fun a : Stage => fun t => -a.W t :=
    measurable_pi_iff.2 fun t => ((measurable_pi_apply t).comp hWm).neg
  have hM : MeasurableSet {a : Stage | a.life = ⊤ →
      a.W ∈ swal x hxpos ∨ (fun t => -a.W t) ∈ swal (-y) hmy} :=
    (hLm (measurableSet_singleton ⊤)).imp
      ((hWm (measurableSet_swal _ hxpos)).union (hWn (measurableSet_swal _ hmy)))
  have h1 : ∀ᵐ a ∂stageLaw q w, a.life = ⊤ →
      a.W ∈ swal x hxpos ∨ (fun t => -a.W t) ∈ swal (-y) hmy := by
    obtain ⟨e, X, hR, hlaw⟩ := id hS
    rw [← hlaw.2]
    refine (ae_map_iff hlaw.1 hM).2 ?_
    have hc0 := ae_contact_two hq hw hρ hl hiP hjM hxR hyL e X hR
    obtain ⟨-, ⟨F, B, hEv⟩, hfg⟩ := hR
    obtain ⟨-, hevo⟩ := hEv
    filter_upwards [hevo.2.2.2.2, hc0, hfg] with ω hp hcon hfg'
    intro hlife
    have hWc : Continuous (X ω).toDrive.W := hfg'.1.1
    have hW0 : (X ω).toDrive.W 0 = 0 := hp.1
    obtain ⟨t₀, ht₀ | ht₀⟩ := hcon hlife
    · left
      have hne := not_exposed_of_path (a := (X ω).toDrive) hp hlife iP hxR ht₀
      rw [exP] at hne
      refine (mem_swal_iff (X ω).toDrive hWc hW0 hxpos).2 ⟨⌈(t₀ : ℝ)⌉₊, fun hE => hne ?_⟩
      refine exposed_mono _ hE ?_
      rw [← NNReal.coe_le_coe, NNReal.coe_natCast]
      exact Nat.le_ceil _
    · right
      have huniv : {t : ℝ≥0 | (t : ℝ≥0∞) < (X ω).life} = univ := by
        rw [hlife]
        exact eq_univ_of_forall fun t => ENNReal.coe_lt_top
      have hlt : ∀ t : ℝ≥0, (t : ℝ≥0∞) < (X ω).life := fun t => by
        rw [hlife]
        exact ENNReal.coe_lt_top
      obtain ⟨-, hvL0, -, -, hcL, -, -, -, -, -, -, -, -, hvLeq, -⟩ := hp
      have hVc : Continuous fun t => -(X ω).toDrive.V .left jM.val t := by
        have h : ContinuousOn ((X ω).toDrive.V .left jM.val)
            {t : ℝ≥0 | (t : ℝ≥0∞) < (X ω).life} := hcL jM
        rw [huniv, continuousOn_univ] at h
        exact h.neg
      have hV0 : -(X ω).toDrive.V .left jM.val 0 = -y := by
        have h : (X ω).toDrive.V .left jM.val 0 = w.xL jM := hvL0 jM
        rw [h, eyM]
      have hV : ∀ t : ℝ≥0, -(X ω).toDrive.V .left jM.val t =
          -y + ∫ s in (0 : ℝ)..t, 2 / gapF (fun t => -(X ω).toDrive.V .left jM.val t)
            (mirD (X ω).toDrive).W s := by
        intro t
        have h : (X ω).toDrive.V .left jM.val t = w.xL jM +
            ∫ s in (0 : ℝ)..t, 2 / ((X ω).toDrive.V .left jM.val s.toNNReal -
              (X ω).toDrive.W s.toNNReal) := hvLeq t (hlt t) jM
        rw [h, eyM, neg_add, ← intervalIntegral.integral_neg]
        congr 1
        refine intervalIntegral.integral_congr fun s _ => ?_
        show -(2 / ((X ω).toDrive.V .left jM.val s.toNNReal - (X ω).toDrive.W s.toNNReal)) =
          2 / (-(X ω).toDrive.V .left jM.val s.toNNReal - -(X ω).toDrive.W s.toNNReal)
        rw [← div_neg]
        congr 1
        ring
      have hne := not_exposed_of_contact (mirD (X ω).toDrive) (hWc.neg) (by
        show -(X ω).toDrive.W 0 = 0
        rw [hW0, neg_zero]) hVc hmy hV0 hV (t₀ := t₀) (by
          show -(X ω).toDrive.V .left jM.val t₀ = -(X ω).toDrive.W t₀
          exact congrArg Neg.neg ht₀)
      refine (mem_swal_iff (mirD (X ω).toDrive) (hWc.neg) (by
        show -(X ω).toDrive.W 0 = 0
        rw [hW0, neg_zero]) hmy).2 ⟨⌈(t₀ : ℝ)⌉₊, fun hE => hne ?_⟩
      refine exposed_mono _ hE ?_
      rw [← NNReal.coe_le_coe, NNReal.coe_natCast]
      exact Nat.le_ceil _
  filter_upwards [h1, ae_good hS] with a ha hG
  have hWc : Continuous a.W := (of_decide_eq_true hG.1).1
  by_cases hlife : a.life = ⊤
  swap
  · exact Or.inr (Or.inr (Or.inr (Or.inr (lt_top_iff_ne_top.2 hlife))))
  have htop : ∀ T : ℝ≥0, (T : ℝ≥0∞) ≤ a.life := fun T => by
    rw [hlife]
    exact le_top
  rcases ha hlife with h | h
  · obtain ⟨n, hn⟩ := (mem_swal_iff a.toDrive hWc hG.2 hxpos).1 h
    have h2 := exists_swallows_of_not_exposed a.toDrive hWc (x := x) (by
      show a.W 0 < x
      rw [hG.2]
      exact hxpos) hn (htop _)
    exact Or.inr (Or.inr (Or.inl h2))
  · have hW0' : (mirD a.toDrive).W 0 = 0 := by
      show -a.W 0 = 0
      rw [hG.2, neg_zero]
    obtain ⟨n, hn⟩ := (mem_swal_iff (mirD a.toDrive) hWc.neg hW0' hmy).1 h
    obtain ⟨t, ht⟩ := exists_swallows_of_not_exposed (mirD a.toDrive) hWc.neg (x := -y) (by
      rw [hW0']
      exact hmy) hn (htop _)
    exact Or.inr (Or.inr (Or.inr (Or.inl
      ⟨t, swallows_of_mirD a.toDrive ht fun v hv => exposed_mirD a.toDrive y v hv⟩)))

end IGBlueprint.Lib.N9_4

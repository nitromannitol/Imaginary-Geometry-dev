import InteractingSLE.Spec.Supplement.LPAmalgamate

/-! 8.4: an integrated `SLE_a(ρ)` path of a force word with repeated marks is a path of the word
with the same total weight at every position. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology InteractingSLE
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N8_4

/-- A right force coordinate has a limit at a finite time at which the driver has one. -/
theorem force_tendsto {T : ℝ≥0} {v w : ℝ≥0 → ℝ} {x w₀ : ℝ}
    (hv : ContinuousOn v (Iio T)) (hw : ContinuousOn w (Iio T))
    (hle : ∀ t < T, w t ≤ v t)
    (hint : ∀ t < T, IntervalIntegrable
      (fun s : ℝ => (w s.toNNReal - v s.toNNReal)⁻¹) volume 0 t)
    (heq : ∀ t < T, v t = x + ∫ s in (0 : ℝ)..t, 2 / (v s.toNNReal - w s.toNNReal))
    (hwl : Tendsto w (𝓝[<] T) (𝓝 w₀)) :
    ∃ L, Tendsto v (𝓝[<] T) (𝓝 L) := by
  have hi : ∀ t < T, IntervalIntegrable
      (fun s : ℝ => 2 / (v s.toNNReal - w s.toNNReal)) volume 0 t := by
    intro t ht
    have h1 := (hint t ht).const_mul (-2)
    refine h1.congr fun s _ => ?_
    change -2 * (w s.toNNReal - v s.toNNReal)⁻¹ = 2 / (v s.toNNReal - w s.toNNReal)
    rw [div_eq_mul_inv, ← neg_sub (v s.toNNReal), inv_neg]; ring
  have hlt : ∀ {t : ℝ≥0} {s : ℝ}, t < T → 0 ≤ s → s ≤ t → s.toNNReal < T := by
    intro t s ht _ hs
    exact lt_of_le_of_lt (Real.toNNReal_le_iff_le_coe.2 hs) ht
  have hsub : ∀ a b : ℝ≥0, a ≤ b → b < T →
      v b - v a = ∫ s in (a : ℝ)..b, 2 / (v s.toNNReal - w s.toNNReal) := by
    intro a b hab hb
    rw [heq b hb, heq a (lt_of_le_of_lt hab hb),
      ← intervalIntegral.integral_interval_sub_left (hi b hb) (hi a (lt_of_le_of_lt hab hb))]
    ring
  have hmono : MonotoneOn v (Iio T) := by
    intro a _ b hb hab
    have h0 : 0 ≤ ∫ s in (a : ℝ)..b, 2 / (v s.toNNReal - w s.toNNReal) := by
      refine intervalIntegral.integral_nonneg (NNReal.coe_le_coe.2 hab) fun s hs => ?_
      have hsT := hlt hb (le_trans a.coe_nonneg hs.1) hs.2
      exact div_nonneg zero_le_two (sub_nonneg.2 (hle _ hsT))
    have := hsub a b hab hb
    linarith
  obtain ⟨M, hM⟩ : ∃ M, ∀ t < T, w t ≤ M := by
    have h1 : ∀ᶠ t in 𝓝[<] T, w t < w₀ + 1 := hwl.eventually_lt_const (by linarith)
    rcases eq_or_lt_of_le ((zero_le (a := T))) with h0 | h0
    · exact ⟨0, fun t ht => absurd ht (by rw [← h0]; exact not_lt_zero)⟩
    obtain ⟨c, hc, hsubc⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' h0).1 h1
    obtain ⟨d, hcd, hdT⟩ := exists_between (show c < T from hc)
    have hK : IsCompact (Icc (0 : ℝ≥0) d) := isCompact_Icc
    obtain ⟨B, hB⟩ := hK.bddAbove_image (hw.mono fun t ht => lt_of_le_of_lt ht.2 hdT)
    refine ⟨max B (w₀ + 1), fun t ht => ?_⟩
    rcases le_or_gt t d with h | h
    · exact le_max_of_le_left (hB ⟨t, ⟨zero_le, h⟩, rfl⟩)
    · exact le_max_of_le_right (hsubc ⟨hcd.trans h, ht⟩).le
  have hbdd : ∀ t < T, v t ≤ max x (M + 1) + 2 * T := by
    intro t ht
    set B := max x (M + 1) with hB
    rcases le_or_gt (v t) B with h | h
    · have := T.coe_nonneg
      linarith
    set S : Set ℝ := Icc 0 (t : ℝ) ∩ (fun s : ℝ => v s.toNNReal) ⁻¹' Iic B with hS
    have hcont : ContinuousOn (fun s : ℝ => v s.toNNReal) (Icc 0 (t : ℝ)) :=
      hv.comp continuous_real_toNNReal.continuousOn fun s hs => hlt ht hs.1 hs.2
    have hSc : IsClosed S := hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have h00 : (0 : ℝ) ∈ S := by
      refine ⟨⟨le_rfl, t.coe_nonneg⟩, ?_⟩
      have h1 := heq 0 (lt_of_le_of_lt (zero_le (a := t)) ht)
      simp only [NNReal.coe_zero, intervalIntegral.integral_same, add_zero] at h1
      change v (Real.toNNReal 0) ≤ B
      rw [Real.toNNReal_zero, h1]
      exact le_max_left _ _
    have hSb : BddAbove S := ⟨t, fun s hs => hs.1.2⟩
    have hm : sSup S ∈ S := hSc.csSup_mem ⟨0, h00⟩ hSb
    set a : ℝ≥0 := (sSup S).toNNReal with ha
    have haS : (a : ℝ) = sSup S := Real.coe_toNNReal _ hm.1.1
    have hat : a ≤ t := Real.toNNReal_le_iff_le_coe.2 hm.1.2
    have hva : v a ≤ B := hm.2
    have h2 : (∫ s in (a : ℝ)..t, 2 / (v s.toNNReal - w s.toNNReal)) ≤
        ∫ _s in (a : ℝ)..t, (2 : ℝ) := by
      have hie : IntervalIntegrable (fun s : ℝ => 2 / (v s.toNNReal - w s.toNNReal))
          volume (a : ℝ) t := (hi a (lt_of_le_of_lt hat ht)).symm.trans (hi t ht)
      refine intervalIntegral.integral_mono_on_of_le_Ioo (NNReal.coe_le_coe.2 hat) hie
        intervalIntegrable_const fun s hs => ?_
      have hs0 : 0 ≤ s := le_trans a.coe_nonneg hs.1.le
      have hsT := hlt ht hs0 hs.2.le
      have hsB : B < v s.toNNReal := by
        by_contra hcon
        have hsS : s ∈ S := ⟨⟨hs0, hs.2.le⟩, not_lt.1 hcon⟩
        have := le_csSup hSb hsS
        rw [← haS] at this
        exact absurd hs.1 (not_lt.2 this)
      have hge : (1 : ℝ) ≤ v s.toNNReal - w s.toNNReal := by
        have h3 := hM _ hsT
        have h4 : M + 1 ≤ B := le_max_right _ _
        linarith
      rw [div_le_iff₀ (lt_of_lt_of_le one_pos hge)]
      linarith
    have h5 := hsub a t hat ht
    rw [intervalIntegral.integral_const, smul_eq_mul] at h2
    have h6 : (t : ℝ) ≤ T := NNReal.coe_le_coe.2 ht.le
    have := a.coe_nonneg
    linarith
  let g : ℝ≥0 → ℝ := fun t => if t < T then v t else max x (M + 1) + 2 * T
  have hg : Monotone g := by
    intro a c hac
    simp only [g]
    by_cases hc : c < T
    · rw [if_pos hc, if_pos (lt_of_le_of_lt hac hc)]
      exact hmono (lt_of_le_of_lt hac hc) hc hac
    · rw [if_neg hc]
      split_ifs with ha
      · exact hbdd a ha
      · exact le_rfl
  exact ⟨_, (hg.tendsto_nhdsLT T).congr' (by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact if_pos ht)⟩

/-- Sums over one weighted family against the merged family. -/
theorem regroup {n m : ℕ} {x : Fin n → ℝ} {y : Fin m → ℝ} {ρ : Fin n → ℝ} {σ : Fin m → ℝ}
    (rep : Fin m → Fin n) (hx : ∀ j, x (rep j) = y j)
    (hm : ∀ F : ℝ → ℝ, ∑ i, ρ i * F (x i) = ∑ j, σ j * F (y j))
    {α : Type*} (u : Fin n → α) (hu : ∀ i k, x i = x k → u i = u k) (G : α → ℝ) :
    ∑ i, ρ i * G (u i) = ∑ j, σ j * G (u (rep j)) := by
  let F : ℝ → ℝ := fun z => if h : ∃ i, x i = z then G (u h.choose) else 0
  have hF : ∀ i, F (x i) = G (u i) := by
    intro i
    have h : ∃ k, x k = x i := ⟨i, rfl⟩
    simp only [F, dif_pos h]
    rw [hu _ _ h.choose_spec]
  have := hm F
  rw [Finset.sum_congr rfl fun i _ => by rw [hF i]] at this
  rw [this]
  exact Finset.sum_congr rfl fun j _ => by rw [← hx j, hF]

/-- The colliding weight of the threshold condition is that of the merged family. -/
theorem regroup_filter {n m : ℕ} {x : Fin n → ℝ} {y : Fin m → ℝ} {ρ : Fin n → ℝ} {σ : Fin m → ℝ}
    (rep : Fin m → Fin n) (hx : ∀ j, x (rep j) = y j)
    (hm : ∀ F : ℝ → ℝ, ∑ i, ρ i * F (x i) = ∑ j, σ j * F (y j))
    (u : Fin n → ℝ) (hu : ∀ i k, x i = x k → u i = u k) (c : ℝ) :
    ∑ i ∈ Finset.univ.filter (fun i => u i = c), ρ i =
      ∑ j ∈ Finset.univ.filter (fun j => u (rep j) = c), σ j := by
  have h := regroup rep hx hm u hu (fun z => if z = c then 1 else 0)
  simpa only [mul_ite, mul_one, mul_zero, ← Finset.sum_filter] using h

/-- **Merging an integrated path.** Repeated marks may be merged into the word with the same
total weight at every position. -/
theorem path_merge {a : ℝ} {nL nR mL mR : ℕ} {xL : Fin nL → ℝ} {xR : Fin nR → ℝ}
    {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ} {yL : Fin mL → ℝ} {yR : Fin mR → ℝ}
    {σL : Fin mL → ℝ} {σR : Fin mR → ℝ} {w : ℝ≥0 → ℝ} {vL : Fin nL → ℝ≥0 → ℝ}
    {vR : Fin nR → ℝ≥0 → ℝ} {b : ℝ≥0 → ℝ} {ζ : ℝ≥0∞}
    (repL : Fin mL → Fin nL) (repR : Fin mR → Fin nR)
    (hxL : ∀ j, xL (repL j) = yL j) (hxR : ∀ j, xR (repR j) = yR j)
    (hmL : ∀ F : ℝ → ℝ, ∑ i, ρL i * F (xL i) = ∑ j, σL j * F (yL j))
    (hmR : ∀ F : ℝ → ℝ, ∑ i, ρR i * F (xR i) = ∑ j, σR j * F (yR j))
    (hF : IsOrderedForceWord xL xR) (hG : IsOrderedForceWord yL yR)
    (hp : IsIntegratedSLEPath a xL xR ρL ρR w vL vR b ζ) :
    IsIntegratedSLEPath a yL yR σL σR w (fun j => vL (repL j)) (fun j => vR (repR j)) b ζ := by
  have hcL : ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ → ∀ i k, xL i = xL k → vL i t = vL k t :=
    fun t ht i k h => hp.vL_eq_of_xL_eq ht h
  have hcR : ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ → ∀ i k, xR i = xR k → vR i t = vR k t :=
    fun t ht i k h => hp.vR_eq_of_xR_eq ht h
  have thr : ∀ (uL : Fin nL → ℝ) (uR : Fin nR → ℝ) (c : ℝ),
      (∀ i k, xL i = xL k → uL i = uL k) → (∀ i k, xR i = xR k → uR i = uR k) →
      (ForceWord.ThresholdCondition ρL ρR c uL uR ↔
        ForceWord.ThresholdCondition σL σR c (fun j => uL (repL j)) (fun j => uR (repR j))) := by
    intro uL uR c huL huR
    unfold ForceWord.ThresholdCondition
    rw [regroup_filter repL hxL hmL uL huL c, regroup_filter repR hxR hmR uR huR c]
  obtain ⟨hw0, hvL0, hvR0, hcw, hcvL, hcvR, hanti, hLw, hwR, hmono, hiL, hiR, hweq, heL, heR, hnL,
    hnR, hnt, hz, hlim⟩ := hp
  refine ⟨hw0, fun j => (hvL0 _).trans (hxL j), fun j => (hvR0 _).trans (hxR j), hcw,
    fun j => hcvL _, fun j => hcvR _, fun t ht => ?_, fun t ht j => hLw t ht _,
    fun t ht j => hwR t ht _, fun t ht => ?_, fun t ht j => hiL t ht _, fun t ht j => hiR t ht _,
    fun t ht => ?_, fun t ht j => (heL t ht _).trans (by rw [hxL j]),
    fun t ht j => (heR t ht _).trans (by rw [hxR j]), fun j => hnL _, fun j => hnR _,
    fun t ht => ?_, fun hζ0 => ?_, fun T hT hTζ w₀ vL₀ vR₀ hT' => ?_⟩
  · intro j j' hjj'
    change vL (repL j') t ≤ vL (repL j) t
    rcases eq_or_lt_of_le (hG.1 hjj') with h | h
    · exact (hcL t ht _ _ (by rw [hxL, hxL, h])).le
    · have hidx : repL j ≤ repL j' := by
        refine (lt_of_not_ge fun hge => ?_).le
        have := hF.1 hge
        rw [hxL, hxL] at this
        exact absurd this (not_le.2 h)
      exact hanti t ht hidx
  · intro j j' hjj'
    change vR (repR j) t ≤ vR (repR j') t
    rcases eq_or_lt_of_le (hG.2.2.1 hjj') with h | h
    · exact (hcR t ht _ _ (by rw [hxR, hxR, h])).le
    · have hidx : repR j ≤ repR j' := by
        refine (lt_of_not_ge fun hge => ?_).le
        have := hF.2.2.1 hge
        rw [hxR, hxR] at this
        exact absurd this (not_le.2 h)
      exact hmono t ht hidx
  · have hle : ∀ s : ℝ, s ∈ uIcc (0 : ℝ) t → (s.toNNReal : ℝ≥0∞) < ζ := by
      intro s hs
      rw [uIcc_of_le t.coe_nonneg] at hs
      exact lt_of_le_of_lt (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hs.2)) ht
    have key : ∀ {n m : ℕ} (x : Fin n → ℝ) (y : Fin m → ℝ) (ρ : Fin n → ℝ) (σ : Fin m → ℝ)
        (rep : Fin m → Fin n), (∀ j, x (rep j) = y j) →
        (∀ F : ℝ → ℝ, ∑ i, ρ i * F (x i) = ∑ j, σ j * F (y j)) →
        ∀ v : Fin n → ℝ≥0 → ℝ, (∀ s : ℝ≥0, (s : ℝ≥0∞) < ζ → ∀ i k, x i = x k → v i s = v k s) →
        ∑ i, ∫ s in (0 : ℝ)..t, ρ i / (w s.toNNReal - v i s.toNNReal) =
          ∑ j, ∫ s in (0 : ℝ)..t, σ j / (w s.toNNReal - v (rep j) s.toNNReal) := by
      intro n m x y ρ σ rep hx hm v hv
      have h1 : ∀ (c : ℝ) (g : ℝ≥0 → ℝ), (∫ s in (0 : ℝ)..t, c / (w s.toNNReal - g s.toNNReal)) =
          c * ∫ s in (0 : ℝ)..t, (w s.toNNReal - g s.toNNReal)⁻¹ := fun c g =>
        LP.integral_div_eq_mul c (fun s => w s.toNNReal - g s.toNNReal) t
      simp_rw [h1]
      have h2 : ∀ i, (∫ s in (0 : ℝ)..t, (w s.toNNReal - v i s.toNNReal)⁻¹) =
          ∫ s in (0 : ℝ)..t, (w s.toNNReal - v i (min s.toNNReal t))⁻¹ := by
        intro i
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [uIcc_of_le t.coe_nonneg] at hs
        simp only [min_eq_left (Real.toNNReal_le_iff_le_coe.2 hs.2)]
      simp_rw [h2]
      refine regroup rep hx hm (fun i s => v i (min s t)) (fun i k h => ?_)
        (fun g => ∫ s in (0 : ℝ)..t, (w s.toNNReal - g s.toNNReal)⁻¹)
      funext s
      exact hv _ (lt_of_le_of_lt (ENNReal.coe_le_coe.2 (min_le_right _ _)) ht) i k h
    rw [hweq t ht, key xL yL ρL σL repL hxL hmL vL hcL, key xR yR ρR σR repR hxR hmR vR hcR]
  · intro hthr
    exact hnt t ht ((thr _ _ (w t) (hcL t ht) (hcR t ht)).2 hthr)
  · have h := (thr xL xR 0 (fun _ _ h => h) (fun _ _ h => h)).1 (hz hζ0)
    rwa [funext hxL, funext hxR] at h
  · have hlt : ∀ t : ℝ≥0, t < T → (t : ℝ≥0∞) < ζ := fun t ht => by
      rw [← hTζ]; exact ENNReal.coe_lt_coe.2 ht
    have h1 : Tendsto w (𝓝[<] T) (𝓝 w₀) := (continuous_fst.tendsto _).comp hT'
    have h2 : Tendsto (fun t => fun j => vL (repL j) t) (𝓝[<] T) (𝓝 vL₀) :=
      (continuous_fst.tendsto _).comp ((continuous_snd.tendsto _).comp hT')
    have h3 : Tendsto (fun t => fun j => vR (repR j) t) (𝓝[<] T) (𝓝 vR₀) :=
      (continuous_snd.tendsto _).comp ((continuous_snd.tendsto _).comp hT')
    have hsubz : Iio T ⊆ {t : ℝ≥0 | (t : ℝ≥0∞) < ζ} := fun t ht => hlt t ht
    have hR : ∀ i, ∃ L, Tendsto (vR i) (𝓝[<] T) (𝓝 L) := fun i =>
      force_tendsto (x := xR i) (w := w) ((hcvR i).mono hsubz) (hcw.mono hsubz)
        (fun t ht => hwR t (hlt t ht) i) (fun t ht => hiR t (hlt t ht) i)
        (fun t ht => heR t (hlt t ht) i) h1
    have hL : ∀ i, ∃ L, Tendsto (vL i) (𝓝[<] T) (𝓝 L) := by
      intro i
      obtain ⟨L, hL⟩ := force_tendsto (x := -xL i) (v := fun t => -vL i t) (w := fun t => -w t)
        ((hcvL i).mono hsubz).neg (hcw.mono hsubz).neg
        (fun t ht => neg_le_neg (hLw t (hlt t ht) i))
        (fun t ht => by
          refine (hiL t (hlt t ht) i).neg.congr fun s _ => ?_
          change -(w s.toNNReal - vL i s.toNNReal)⁻¹ = (-w s.toNNReal - -vL i s.toNNReal)⁻¹
          rw [← inv_neg]; congr 1; ring)
        (fun t ht => by
          rw [heL t (hlt t ht) i, neg_add, ← intervalIntegral.integral_neg]
          congr 1
          refine intervalIntegral.integral_congr fun s _ => ?_
          change -(2 / (vL i s.toNNReal - w s.toNNReal)) =
            2 / (-vL i s.toNNReal - -w s.toNNReal)
          rw [← div_neg]; congr 1; ring) h1.neg
      refine ⟨-L, ?_⟩
      simpa only [neg_neg] using hL.neg
    choose uL huL using hL
    choose uR huR using hR
    have : (𝓝[<] T).NeBot := by
      haveI : Nontrivial ℝ≥0 := inferInstance
      exact nhdsLT_neBot_of_exists_lt ⟨0, hT⟩
    have hev : ∀ᶠ t : ℝ≥0 in 𝓝[<] T, (t : ℝ≥0∞) < ζ := by
      filter_upwards [self_mem_nhdsWithin] with t ht using hlt t ht
    have heqL : ∀ i k, xL i = xL k → uL i = uL k := fun i k h =>
      tendsto_nhds_unique (huL i) ((huL k).congr' (hev.mono fun t ht => (hcL t ht i k h).symm))
    have heqR : ∀ i k, xR i = xR k → uR i = uR k := fun i k h =>
      tendsto_nhds_unique (huR i) ((huR k).congr' (hev.mono fun t ht => (hcR t ht i k h).symm))
    have eL : (fun j => uL (repL j)) = vL₀ := funext fun j =>
      tendsto_nhds_unique (huL (repL j)) (tendsto_pi_nhds.1 h2 j)
    have eR : (fun j => uR (repR j)) = vR₀ := funext fun j =>
      tendsto_nhds_unique (huR (repR j)) (tendsto_pi_nhds.1 h3 j)
    have h4 := (thr uL uR w₀ heqL heqR).1 (hlim T hT hTζ w₀ uL uR
      (h1.prodMk_nhds ((tendsto_pi_nhds.2 huL).prodMk_nhds (tendsto_pi_nhds.2 huR))))
    rwa [eL, eR] at h4

end IGBlueprint.Lib.N8_4

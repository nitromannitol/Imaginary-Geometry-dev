/-
Copyright (c) 2026 InteractingSLE contributors. All rights reserved.
The restart calculation specializes G12LowPath and G12Low to a
given terminal interior excursion, with no threshold hypothesis.
-/
import IGBlueprint.Lib.N4_3Budget
import IGBlueprint.Lib.N4_4

set_option autoImplicit false
noncomputable section
open InteractingSLE InteractingSLE.Supp7 InteractingSLE.Supp7.G12Low
namespace IGBlueprint.Lib.N4_3
section Path
open MeasureTheory Filter Set Topology Metric Finset
open scoped NNReal ENNReal
open QuantumZipper (H Hbar fwdMap fwdHull fwdMapInv IsForwardSol)
open GB7a

variable {nL nR : ℕ} {Ω : Type*} {κ : ℝ} {xL : Fin nL → ℝ} {xR : Fin nR → ℝ} {ρL : Fin nL → ℝ}
  {ρR : Fin nR → ℝ} {k j₀ : Fin nR} {S : ℝ} {W : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ}
  {VR : Fin nR → ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} {ω : Ω} {η : ℝ≥0 → ℂ}

theorem lowPic_of_excursion (hκ : 0 < κ) (h : Sec2.IsForcePath xL xR ρL ρR (W · ω) (fun i t => VL i t ω)
      (fun j t => VR j t ω) (ζ ω)) (hord : IsOrderedForceWord xL xR)
    (hη : IsGeneratingTrace (W · ω) (ζ ω) η) (hinj : InjOn η {t | (t : ℝ≥0∞) ≤ ζ ω})
    (hlimζ : ∀ T : ℝ≥0, 0 < T → (T : ℝ≥0∞) = ζ ω → ∃ (w₀ : ℝ) (vL₀ : Fin nL → ℝ) (vR₀ : Fin nR → ℝ),
      Tendsto (fun t => (W t ω, fun i => VL i t ω, fun i => VR i t ω)) (𝓝[<] T) (𝓝 (w₀, vL₀, vR₀)))
    (hkjx : xR k < xR j₀)
    (hSdef : S = ∑ i ∈ univ.filter (fun i => xR i < xR j₀), ρR i)
    {T p : ℝ≥0} (hTζ : (T : ℝ≥0∞) ≤ ζ ω) (hηT : η T = xR j₀)
    (hp : 0 < p) (hpt : p < T) (hH : ∀ s : ℝ≥0, (p : ℝ) ≤ s → s < T → η s ∈ H)
    (hgap : ∀ s ≤ p, xR j₀ - xR k < VR j₀ s ω - W s ω) :
    ∃ q : ℚ, 0 < (q : ℝ) ∧ (q : ℝ) < T ∧ ∃ C : ℕ,
      LowPic κ ρL xR ρR k j₀ S W VL VR ζ (q : ℝ).toNNReal C ω T := by
  have hp0 : 0 < (p : ℝ) := NNReal.coe_pos.2 hp
  have hpT : (p : ℝ) < T := NNReal.coe_lt_coe.2 hpt
  set w : ℝ≥0 → ℝ := (W · ω) with hwdef
  set vL : Fin nL → ℝ≥0 → ℝ := fun i t => VL i t ω with hvLdef
  set vR : Fin nR → ℝ≥0 → ℝ := fun j t => VR j t ω with hvRdef
  have hwc := h.continuousOn_w
  have hw0 := h.w_zero
  have hxk : 0 ≤ xR k := hord.2.2.2 k
  have hy0 : 0 < xR j₀ := lt_of_le_of_lt hxk hkjx
  have hT0 : 0 < T := NNReal.coe_pos.1 (hp0.trans hpT)
  obtain ⟨q, hpq, hqT⟩ := exists_rat_btwn hpT
  have hq0 : 0 < (q : ℝ) := hp0.trans hpq
  have hqN : (((q : ℝ).toNNReal : ℝ≥0) : ℝ) = q := Real.coe_toNNReal _ hq0.le
  obtain ⟨U, hU, hU0, hUw, hlimV⟩ := exists_driver h hTζ hT0 hlimζ
  set ηR : ℝ → ℂ := fun s => η s.toNNReal with hηRdef
  have hηR : IsLoewnerTraceLT U T ηR := isLoewnerTraceLT_of_agree hη hTζ hUw
  have hltζ : ∀ t : ℝ≥0, t < T → (t : ℝ≥0∞) < ζ ω := fun t ht =>
    (ENNReal.coe_lt_coe.2 ht).trans_le hTζ
  set ûR : Fin nR → ℝ → ℝ := fun j r => vR j r.toNNReal - w r.toNNReal with hûR
  set ûL : Fin nL → ℝ → ℝ := fun i r => vL i r.toNNReal - w r.toNNReal with hûL
  have pkgR := fun j (s : ℝ) (hs0 : 0 ≤ s) (hsT : s < T) => centredPkg hwc (h.continuousOn_vR j)
    (fun t ht => h.integrable_gapR ht j) (fun t ht => h.vR_eq ht j) (h.volume_collisionR j) hTζ hUw hs0 hsT
  have pkgL := fun i (s : ℝ) (hs0 : 0 ≤ s) (hsT : s < T) => centredPkg hwc (h.continuousOn_vL i)
    (fun t ht => h.integrable_gapL ht i) (fun t ht => h.vL_eq ht i) (h.volume_collisionL i) hTζ hUw hs0 hsT
  -- no force coordinate meets the driver on `[p, T)`
  have hoffR : ∀ t : ℝ≥0, (p : ℝ) ≤ t → t < T → ∀ j, w t ≠ vR j t := by
    intro t hpt htT j heq
    have htT' : (t : ℝ) < T := NNReal.coe_lt_coe.2 htT
    obtain ⟨hc, hue, hi, hn⟩ := pkgR j t t.coe_nonneg htT'
    obtain ⟨x, hx, -, -⟩ := hηR.exists_tip_real_of_collision_right hU hU0 t.coe_nonneg htT' hc
      (fun s hs => sub_nonneg.2 (h.w_le_vR (hltζ _ (lt_of_le_of_lt
        (by rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hs.1]; exact hs.2) htT)) j)) hue hi hn
      (by simp [heq])
    have hHt := hH t hpt htT
    have : (η t).im = 0 := by
      have hx' : η t = x := by simpa [hηRdef] using hx
      rw [hx', Complex.ofReal_im]
    exact absurd this (ne_of_gt hHt)
  have hoffL : ∀ t : ℝ≥0, (p : ℝ) ≤ t → t < T → ∀ i, w t ≠ vL i t := by
    intro t hpt htT i heq
    have htT' : (t : ℝ) < T := NNReal.coe_lt_coe.2 htT
    obtain ⟨hc, hue, hi, hn⟩ := pkgL i t t.coe_nonneg htT'
    obtain ⟨x, hx, -, -⟩ := hηR.exists_tip_real_of_collision_left hU hU0 t.coe_nonneg htT' hc
      (fun s hs => sub_nonpos.2 (h.vL_le_w (hltζ _ (lt_of_le_of_lt
        (by rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hs.1]; exact hs.2) htT)) i)) hue hi hn
      (by simp [heq])
    have hHt := hH t hpt htT
    have : (η t).im = 0 := by
      have hx' : η t = x := by simpa [hηRdef] using hx
      rw [hx', Complex.ofReal_im]
    exact absurd this (ne_of_gt hHt)
  have hopos : ∀ t < T, w t < vR k t := by
    intro t ht
    rcases le_total t p with htp|hpt'
    · have hkj : k ≤ j₀ := not_lt.1 fun hjk => absurd hkjx (not_lt.2 (hord.2.2.1 hjk.le))
      have hvr := h.vR_sub_vR_le (hltζ _ ht) hkj
      change VR j₀ t ω - VR k t ω ≤ xR j₀ - xR k at hvr
      change W t ω < VR k t ω
      linarith [hgap t htp]
    · exact lt_of_le_of_ne (h.w_le_vR (hltζ _ ht) k)
        (hoffR t (NNReal.coe_le_coe.2 hpt') ht k)
  have hy'0 := hy0
  have hqT' : (q : ℝ) < T := hqT
  -- the trace on `(q, T)`
  have hHR : ∀ s ∈ Ioo (q : ℝ) T, ηR s ∈ H := fun s hs => by
    have hs0 : 0 ≤ s := (hq0.trans hs.1).le
    refine hH s.toNNReal ?_ ?_
    · rw [Real.coe_toNNReal _ hs0]; linarith [hs.1]
    · rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hs0]; exact hs.2
  have hmemζ : ∀ r : ℝ, r ≤ T → ((r.toNNReal : ℝ≥0) : ℝ≥0∞) ≤ ζ ω := fun r hr =>
    (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hr)).trans hTζ
  have hinjR : ∀ s ∈ Ioo (q : ℝ) T, ηR s ∉ ηR '' Icc 0 q := by
    rintro s hs ⟨r, hr, hrs⟩
    have hrs' := hinj (hmemζ r (hr.2.trans hqT'.le)) (hmemζ s hs.2.le) hrs
    have hs0 : 0 ≤ s := (hq0.trans hs.1).le
    have := congrArg (fun x : ℝ≥0 => (x : ℝ)) hrs'
    simp only [Real.coe_toNNReal _ hr.1, Real.coe_toNNReal _ hs0] at this
    linarith [hr.2, hs.1]
  have hyq : (xR j₀ : ℂ) ∉ ηR '' Icc 0 q := by
    rintro ⟨r, hr, hry⟩
    rw [← hηT] at hry
    have hrT := hinj (hmemζ r (hr.2.trans hqT'.le)) hTζ hry
    have := congrArg (fun x : ℝ≥0 => (x : ℝ)) hrT
    simp only [Real.coe_toNNReal _ hr.1] at this
    linarith [hr.2]
  have hlimR : Tendsto ηR (𝓝[<] (T : ℝ)) (𝓝 (xR j₀ : ℂ)) := by
    rw [← hηT]
    exact tendsto_comp_toNNReal hη hTζ hT0
  -- the limit point is alive at `q`; order of the right marks in the chart
  obtain ⟨v, hv⟩ := exists_isForwardSol_at_restart hηR hU hU0 hq0.le hqT' hHR hinjR hy'0.ne' hlimR hyq
  obtain ⟨c₁, hc₁, hc₁le⟩ := exists_pos_le_re_of_isForwardSol hU hU0 hy'0 hq0.le hv
  have hV : 0 < (v q).re := hc₁.trans_le (hc₁le q ⟨hq0.le, le_rfl⟩)
  have hsT : ∀ s : ℝ, 0 ≤ s → s < T → s.toNNReal < T := fun s hs0 hsT => by
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hs0]; exact hsT
  have hnnR : ∀ j, ∀ s : ℝ, 0 ≤ s → s < T → 0 ≤ ûR j s := fun j s hs0 hsT' =>
    sub_nonneg.2 (h.w_le_vR (hltζ _ (hsT s hs0 hsT')) j)
  have hnpL : ∀ i, ∀ s : ℝ, 0 ≤ s → s < T → ûL i s ≤ 0 := fun i s hs0 hsT' =>
    sub_nonpos.2 (h.vL_le_w (hltζ _ (hsT s hs0 hsT')) i)
  have hneR : ∀ j, ∀ s ∈ Ico (q : ℝ) T, ûR j s ≠ 0 := by
    intro j s hs h0
    have hs0 : 0 ≤ s := hq0.le.trans hs.1
    refine hoffR s.toNNReal (by rw [Real.coe_toNNReal _ hs0]; linarith [hs.1]) (hsT s hs0 hs.2) j ?_
    simp only [hûR] at h0
    linarith
  have hneL : ∀ i, ∀ s ∈ Ico (q : ℝ) T, ûL i s ≠ 0 := by
    intro i s hs h0
    have hs0 : 0 ≤ s := hq0.le.trans hs.1
    refine hoffL s.toNNReal (by rw [Real.coe_toNNReal _ hs0]; linarith [hs.1]) (hsT s hs0 hs.2) i ?_
    simp only [hûL] at h0
    linarith
  have hûR0 : ∀ j, ûR j 0 = xR j := fun j => by simp [hûR, vR, w, h.vR_zero j, h.w_zero]
  have hpkgq := fun j => pkgR j q hq0.le hqT'
  have hlo : ∀ j, xR j < xR j₀ → ûR j q < (v q).re := fun j hj =>
    lt_re_of_centred hU hU0 hy'0 hq0.le hv (hpkgq j).1
      (fun s hs => hnnR j s hs.1 (hs.2.trans_lt hqT')) (hpkgq j).2.1 (by rw [hûR0]; exact hj)
  have hhi : ∀ j, xR j₀ < xR j → (v q).re < ûR j q := fun j hj =>
    re_lt_of_centred hU hU0 hy'0 hq0.le hv (hpkgq j).1
      (fun s hs => hnnR j s hs.1 (hs.2.trans_lt hqT')) (hpkgq j).2.1 (hpkgq j).2.2.1 (hpkgq j).2.2.2
      (by rw [hûR0]; exact hj)
  have rpkgR := fun j (s : ℝ) (hs : s ∈ Ico (q : ℝ) T) =>
    Aux25.centred_restrict (W := U) hq0.le hs.1 le_rfl (pkgR j s (hq0.le.trans hs.1) hs.2)
  have rpkgL := fun i (s : ℝ) (hs : s ∈ Ico (q : ℝ) T) =>
    Aux25.centred_restrict (W := U) hq0.le hs.1 le_rfl (pkgL i s (hq0.le.trans hs.1) hs.2)
  -- the energy bound: weights between the driver and the target sum to `S' − S = 0`
  set c : Fin nL ⊕ Fin nR → ℝ := Sum.elim ρL (fun j => ρR j - lowRefW xR ρR k j₀ S j) with hc
  set û : Fin nL ⊕ Fin nR → ℝ → ℝ := Sum.elim ûL (fun j => if xR j = xR j₀ then ûR k else ûR j) with hû
  have hpkg : ∀ j, ∀ s ∈ Ico (q : ℝ) T, ContinuousOn (û j) (Icc q s) ∧
      ∀ s₁ ∈ Icc (q : ℝ) s, ∀ s₂ ∈ Icc (q : ℝ) s, s₁ ≤ s₂ →
        û j s₂ - û j s₁ = -(U s₂ - U s₁) + ∫ r in s₁..s₂, 2 / û j r := by
    rintro (i | j) s hs
    · exact ⟨(rpkgL i s hs).1, (rpkgL i s hs).2.1⟩
    · by_cases hj : xR j = xR j₀
      · simp only [hû, Sum.elim_inr, hj, ↓reduceIte]
        exact ⟨(rpkgR k s hs).1, (rpkgR k s hs).2.1⟩
      · simp only [hû, Sum.elim_inr, hj, ↓reduceIte]
        exact ⟨(rpkgR j s hs).1, (rpkgR j s hs).2.1⟩
  have hne : ∀ j, ∀ s ∈ Ico (q : ℝ) T, û j s ≠ 0 := by
    rintro (i | j) s hs
    · exact hneL i s hs
    · by_cases hj : xR j = xR j₀
      · simp only [hû, Sum.elim_inr, hj, ↓reduceIte]; exact hneR k s hs
      · simp only [hû, Sum.elim_inr, hj, ↓reduceIte]; exact hneR j s hs
  have hûLq : ∀ i, ûL i q < 0 := fun i =>
    lt_of_le_of_ne (hnpL i q hq0.le hqT') (hneL i q ⟨le_rfl, hqT'⟩)
  have hûRq : ∀ j, 0 < ûR j q := fun j =>
    lt_of_le_of_ne (hnnR j q hq0.le hqT') (hneR j q ⟨le_rfl, hqT'⟩).symm
  have hsep : ∀ j, û j q ≠ (v q).re := by
    rintro (i | j)
    · exact ((hûLq i).trans hV).ne
    · by_cases hj : xR j = xR j₀
      · simp only [hû, Sum.elim_inr, hj, ↓reduceIte]; exact (hlo k hkjx).ne
      · simp only [hû, Sum.elim_inr, hj, ↓reduceIte]
        rcases lt_or_gt_of_ne hj with hlt | hgt
        · exact (hlo j hlt).ne
        · exact (hhi j hgt).ne'
  have hright : ∀ j : Fin nR, (0 < û (Sum.inr j) q ∧ û (Sum.inr j) q < (v q).re) ↔ xR j ≤ xR j₀ := by
    intro j
    by_cases hj : xR j = xR j₀
    · simp only [hû, Sum.elim_inr, hj, ↓reduceIte, le_refl, iff_true]
      exact ⟨hûRq k, hlo k hkjx⟩
    · simp only [hû, Sum.elim_inr, hj, ↓reduceIte]
      constructor
      · rintro ⟨-, h2⟩
        by_contra hjy
        exact absurd (hhi j (not_le.1 hjy)) (not_lt.2 h2.le)
      · intro hjy
        exact ⟨hûRq j, hlo j (lt_of_le_of_ne hjy hj)⟩
  have hcore : ∑ j ∈ univ.filter (fun j => 0 < û j q ∧ û j q < (v q).re), c j = 0 := by
    rw [Finset.sum_filter, Fintype.sum_sum_type]
    have hleft : ∑ i : Fin nL, (if 0 < û (Sum.inl i) q ∧ û (Sum.inl i) q < (v q).re
        then c (Sum.inl i) else 0) = 0 :=
      Finset.sum_eq_zero fun i _ => ite_eq_right_iff.2 fun hh => absurd hh.1 (not_lt.2 (hûLq i).le)
    rw [hleft, zero_add]
    simp_rw [hright]
    rw [← Finset.sum_filter]
    simp only [hc, Sum.elim_inr]
    -- split `x_j ≤ y` into `x_j < y` and the group of `y`
    have hsplit : univ.filter (fun j => xR j ≤ xR j₀) =
        univ.filter (fun j => xR j < xR j₀) ∪ univ.filter (fun j => xR j = xR j₀) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, le_iff_lt_or_eq]
    have hdisj : Disjoint (univ.filter (fun j => xR j < xR j₀)) (univ.filter (fun j => xR j = xR j₀)) :=
      Finset.disjoint_filter.2 fun j _ h1 h2 => h1.ne h2
    rw [hsplit, Finset.sum_union hdisj]
    have hgrp : ∑ j ∈ univ.filter (fun j => xR j = xR j₀), (ρR j - lowRefW xR ρR k j₀ S j) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hj' : xR j = xR j₀ := (Finset.mem_filter.1 hj).2
      have hjk : j ≠ k := fun hjk => by rw [hjk] at hj'; exact hkjx.ne hj'
      simp only [lowRefW, hjk, hj', ↓reduceIte, zero_add, sub_self]
    have hnear : ∑ j ∈ univ.filter (fun j => xR j < xR j₀), (ρR j - lowRefW xR ρR k j₀ S j) = 0 := by
      rw [Finset.sum_sub_distrib, ← hSdef]
      have : ∑ j ∈ univ.filter (fun j => xR j < xR j₀), lowRefW xR ρR k j₀ S j = S := by
        have e : ∀ j ∈ univ.filter (fun j => xR j < xR j₀), lowRefW xR ρR k j₀ S j = if j = k then S else 0 :=
          fun j hj => by
            have hj' : xR j ≠ xR j₀ := (Finset.mem_filter.1 hj).2.ne
            simp only [lowRefW, hj', ↓reduceIte, add_zero]
        rw [Finset.sum_congr rfl e, Finset.sum_ite_eq']
        simp [hkjx]
      rw [this, sub_self]
    rw [hgrp, hnear, add_zero]
  obtain ⟨Cb, hCb⟩ := exists_energy_bound_of_restart hηR hU hU0 hq0.le hqT' hHR hinjR hy0 hlimR hv
    û c hpkg hne hsep hcore
  refine ⟨q, hq0, hqT', ⌈Cb / κ⌉₊, ?_, hTζ, fun t ht => hopos t ht, fun t hqt ht => ?_, fun t hqt ht => ?_⟩
  · rw [← NNReal.coe_lt_coe, hqN]; exact hqT'
  · have hqt' : (p : ℝ) ≤ t := by
      have : (q : ℝ) ≤ t := by rw [← hqN]; exact NNReal.coe_le_coe.2 hqt
      linarith
    exact ⟨fun i => hoffL t hqt' ht i, fun j => hoffR t hqt' ht j⟩
  · have hqt' : (q : ℝ) ≤ t := by rw [← hqN]; exact NNReal.coe_le_coe.2 hqt
    have hb := hCb t ⟨hqt', NNReal.coe_lt_coe.2 ht⟩
    have hgrp0 : ∀ j, xR j = xR j₀ → ρR j - lowRefW xR ρR k j₀ S j = 0 := fun j hj => by
      have hjk : j ≠ k := fun hjk => by rw [hjk] at hj; exact hkjx.ne hj
      simp only [lowRefW, hjk, hj, ↓reduceIte, zero_add, sub_self]
    have key : ∀ s : ℝ, ∑ x, c x / û x s = -lowD ρL xR ρR k j₀ S W VL VR ω s := fun s => by
      rw [Fintype.sum_sum_type]
      simp only [hc, hû, Sum.elim_inl, Sum.elim_inr]
      unfold lowD
      rw [neg_add, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        show ρL i / (VL i s.toNNReal ω - W s.toNNReal ω) = -(ρL i / (W s.toNNReal ω - VL i s.toNNReal ω))
        rw [← neg_sub (W s.toNNReal ω), div_neg]
      · refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : xR j = xR j₀
        · rw [hgrp0 j hj, zero_div, zero_div, neg_zero]
        · simp only [hj, ↓reduceIte]
          show (ρR j - lowRefW xR ρR k j₀ S j) / (VR j s.toNNReal ω - W s.toNNReal ω) =
            -((ρR j - lowRefW xR ρR k j₀ S j) / (W s.toNNReal ω - VR j s.toNNReal ω))
          rw [← neg_sub (W s.toNNReal ω), div_neg]
    have heq : ∫ s in (q : ℝ)..t, (∑ j, c j / û j s) ^ 2 =
        ∫ s in ((q : ℝ).toNNReal : ℝ)..t, lowD ρL xR ρR k j₀ S W VL VR ω s ^ 2 := by
      rw [hqN]
      refine intervalIntegral.integral_congr fun s _ => ?_
      rw [key s, neg_sq]
    have hκC : Cb ≤ κ * (⌈Cb / κ⌉₊ : ℝ) := by
      have := Nat.le_ceil (Cb / κ)
      rw [div_le_iff₀ hκ] at this
      linarith
    rw [← heq]
    exact hb.trans hκC

end Path
open MeasureTheory ProbabilityTheory Set Filter Topology Finset
open scoped NNReal ENNReal Classical
open InteractingSLE.Supp7.G12 (rhoY)
variable {nL nR : ℕ} {xL : Fin nL → ℝ} {xR : Fin nR → ℝ} {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ}
  {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} {κ : ℝ}
  {W : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ} {B : ℝ≥0 → Ω → ℝ}
  {ζ : Ω → ℝ≥0∞}

theorem ae_no_excursion [IsProbabilityMeasure P] (hκ : 0 < κ) (hκ4 : κ ≤ 4)
    (hord : IsOrderedForceWord xL xR) (hE : IsIntegratedSLEEvolution κ xL xR ρL ρR P 𝓕 W VL VR B ζ)
    {η : Ω → ℝ≥0 → ℂ} (hη : ∀ᵐ ω ∂P, IsGeneratingTrace (fun t => W t ω) (ζ ω) (η ω))
    {k j₀ : Fin nR} (hxk : 0 < xR k) (hkjx : xR k < xR j₀)
    (hS' : ∑ i ∈ univ.filter (fun i => xR i < xR j₀), ρR i < κ / 2 - 2)
    (hS : ∑ i ∈ univ.filter (fun i => xR i ≤ xR j₀), ρR i ≤ κ / 2 - 4) :
    ∀ᵐ ω ∂P, ∀ t₀ p : ℝ≥0, (t₀ : ℝ≥0∞) ≤ ζ ω → 0 < p → p < t₀ →
      (∀ s : ℝ≥0, p ≤ s → s < t₀ → η ω s ∈ QuantumZipper.H) →
      (∀ s ≤ p, xR j₀ - xR k < VR j₀ s ω - W s ω) → η ω t₀ ≠ xR j₀ := by
  set S := ∑ i ∈ univ.filter (fun i => xR i < xR j₀), ρR i with hSdef
  have hkj : k ≤ j₀ := not_lt.1 fun hjk => absurd hkjx (not_lt.2 (hord.2.2.1 hjk.le))
  have hbp : lowBp κ S (rhoY xR ρR j₀) ≤ 0 := by
    have := sum_le_eq_sum_lt_add_rhoY (xR := xR) (ρR := ρR) j₀
    unfold lowBp
    linarith
  have hbm : lowBm κ S < 0 := by unfold lowBm; linarith
  have hinj := N2_8Four.aux25_le hκ hκ4 hE
  have hlim := hE.ae_tendsto_threshold hκ
  have hbud := ae_freshBudget_bounded (S := S) hκ hord hE hkj hkjx hxk hbm hbp
  filter_upwards [hinj, hlim, hE.2.2.2.2, hη, hbud] with ω h1 h2 h3 h4 h5
  intro t₀ p ht₀ζ hp hpt hH hgap hvis₀
  have hF := h3.isForcePath
  have hltζ : ∀ s : ℝ≥0, s < t₀ → (s : ℝ≥0∞) < ζ ω := fun s hs =>
    (ENNReal.coe_lt_coe.2 hs).trans_le ht₀ζ
  obtain ⟨q, hq0, hqt₀, C, hpic⟩ := lowPic_of_excursion hκ hF hord h4 (h1 _ h4)
    (fun T hT hζ => let ⟨w₀, vL₀, vR₀, hl, _⟩ := h2 T hT hζ; ⟨w₀, vL₀, vR₀, hl⟩)
    hkjx rfl ht₀ζ hvis₀ hp hpt (fun s hs => hH s (NNReal.coe_le_coe.1 hs)) hgap
  have hopos := hpic.2.2.1
  have hupos : ∀ t < t₀, W t ω < VR j₀ t ω := fun t ht =>
    (hopos t ht).trans_le (hF.monotone_vR (hltζ t ht) hkj)
  obtain ⟨K, hK⟩ := h5 q C t₀ hpic
  set q' : ℝ≥0 := (q : ℝ).toNNReal with hq'def
  have hq'N : (q' : ℝ) = q := Real.coe_toNNReal _ hq0.le
  have hq't₀ : q' < t₀ := by rw [← NNReal.coe_lt_coe, hq'N]; exact hqt₀
  have hK0 : 0 ≤ K := by
    have := hK q' le_rfl hq't₀
    rwa [intervalIntegral.integral_same] at this
  -- the budget before `q`
  have hlifeq : G11.IsMarkLife (W · ω) (VR j₀ · ω) (ζ ω) q' :=
    ⟨hltζ q' hq't₀, fun u hu => hupos u (lt_of_le_of_lt hu hq't₀)⟩
  have hiq := intervalIntegrable_pairBudget hF (k := k) (j₀ := j₀) (hltζ q' hq't₀)
    (fun r hr => hopos r (lt_of_le_of_lt hr hq't₀)) (fun r hr => hupos r (lt_of_le_of_lt hr hq't₀))
  set Bq := ∫ x in (0 : ℝ)..q', G12.pairBudget (W · ω) (VR k · ω) (VR j₀ · ω) x
  refine absurd hvis₀ (G12.trace_ne_of_budget_lt hF hkj (hord.2.2.2 k) hkjx h4 ht₀ζ (C := Bq + K)
    fun s hs hst₀ => ?_)
  rcases le_total s q' with hsq | hqs
  · have := intervalIntegral.integral_mono_interval (μ := volume) le_rfl s.coe_nonneg
      (by exact_mod_cast hsq) ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun x hx =>
        G12.pairBudget_nonneg hF hkj hlifeq ⟨hx.1.le, hx.2⟩)) hiq
    linarith
  · have his := intervalIntegrable_pairBudget hF (k := k) (j₀ := j₀) (hltζ s hst₀)
      (fun r hr => hopos r (lt_of_le_of_lt hr hst₀)) (fun r hr => hupos r (lt_of_le_of_lt hr hst₀))
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hiq (hiq.symm.trans his)
    have hKs := hK s hqs hst₀
    have e : ∫ x in (q' : ℝ)..s, lowBudget W VR k j₀ ω x =
        ∫ x in (q' : ℝ)..s, G12.pairBudget (W · ω) (VR k · ω) (VR j₀ · ω) x := rfl
    rw [e] at hKs
    linarith

end IGBlueprint.Lib.N4_3

import IGBlueprint.Lib.N27_3K6Ae
import InteractingSLE.Spec.Supplement.G12LowPath

/-!
# K6, part A.5: the picture of one path that visits an interval of low weight

One path of an integrated `SLE_κ(ρ)` evolution with a continuous generating trace that is injective up to the
lifetime. If the trace visits the open interval between a right mark and the next one, then before the first real
contact `T` after some interior time: no mark meets the driver, the marks beyond the interval have not collided at any
earlier time, every drift whose weights sum to `0` on the marks up to the interval has bounded energy, and the marks up
to the interval collide with the driver at `T` (after `GB7a.rightCmpPath_of_visit`).
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal
open IGBlueprint IGBlueprint.Lib.N27_3Fin
open IGBlueprint.Lib.N27_5Fin (Cut Lead GoodLine regions)
open IGBlueprint.Lib.N28_2Fin (IsPath Fine)

namespace IGBlueprint.Lib.N27_3K6

open InteractingSLE InteractingSLE.GB7a
open QuantumZipper (H Hbar fwdMap fwdHull fwdMapInv IsForwardSol)

variable {nL nR : ℕ} {xL : Fin nL → ℝ} {xR : Fin nR → ℝ} {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ}
  {w : ℝ≥0 → ℝ} {vL : Fin nL → ℝ≥0 → ℝ} {vR : Fin nR → ℝ≥0 → ℝ} {ζ : ℝ≥0∞} {η : ℝ≥0 → ℂ}

/-- **The restart picture of a visit.** -/
theorem exists_restart_of_visit (h : Sec2.IsForcePath xL xR ρL ρR w vL vR ζ)
    (hord : IsOrderedForceWord xL xR) (hη : IsGeneratingTrace w ζ η)
    (hinj : InjOn η {t | (t : ℝ≥0∞) ≤ ζ})
    (hlimζ : ∀ T : ℝ≥0, 0 < T → (T : ℝ≥0∞) = ζ → ∃ (w₀ : ℝ) (vL₀ : Fin nL → ℝ) (vR₀ : Fin nR → ℝ),
      Tendsto (fun t => (w t, fun i => vL i t, fun i => vR i t)) (𝓝[<] T) (𝓝 (w₀, vL₀, vR₀)))
    {k : Fin nR} {a' : ℝ} (hnext : ∀ j, xR k < xR j → a' ≤ xR j)
    (hvis : ∃ t : ℝ≥0, (t : ℝ≥0∞) ≤ ζ ∧ ∃ y ∈ Ioo (xR k) a', η t = y) :
    ∃ (q : ℚ) (T : ℝ≥0), 0 < (q : ℝ) ∧ (q : ℝ) < T ∧ (T : ℝ≥0∞) ≤ ζ ∧
      (∀ t : ℝ≥0, (q : ℝ) ≤ t → t < T → (∀ i, w t ≠ vL i t) ∧ ∀ j, w t ≠ vR j t) ∧
      (∀ t : ℝ≥0, t < T → ∀ j, xR k < xR j → w t < vR j t) ∧
      (∀ c : Fin nL ⊕ Fin nR → ℝ, ∑ j ∈ Finset.univ.filter (fun j => xR j ≤ xR k), c (Sum.inr j) = 0 →
        ∃ C : ℝ, ∀ t : ℝ≥0, (q : ℝ) ≤ t → t < T →
          ∫ s in (q : ℝ)..t, ((∑ i, c (Sum.inl i) / (vL i s.toNNReal - w s.toNNReal)) +
            ∑ j, c (Sum.inr j) / (vR j s.toNNReal - w s.toNNReal)) ^ 2 ≤ C) ∧
      ∀ j, xR j ≤ xR k → Tendsto (fun t => vR j t - w t) (𝓝[<] T) (𝓝 0) := by
  obtain ⟨t₀, ht₀, y, hy, he⟩ := hvis
  have hwc := h.continuousOn_w
  have hw0 := h.w_zero
  have hxk : 0 ≤ xR k := hord.2.2.2 k
  obtain ⟨p, T, y', hp0, hpT, hTt₀, hy', hηT, hH⟩ := exists_firstContact hη hwc hw0 hxk ht₀ hy he
  have hTζ : (T : ℝ≥0∞) ≤ ζ := (ENNReal.coe_le_coe.2 hTt₀).trans ht₀
  have hT0 : 0 < T := NNReal.coe_pos.1 (hp0.trans hpT)
  obtain ⟨q, hpq, hqT⟩ := exists_rat_btwn hpT
  have hq0 : 0 < (q : ℝ) := hp0.trans hpq
  have hqN : (((q : ℝ).toNNReal : ℝ≥0) : ℝ) = q := Real.coe_toNNReal _ hq0.le
  obtain ⟨U, hU, hU0, hUw, hlimV⟩ := exists_driver h hTζ hT0 hlimζ
  set ηR : ℝ → ℂ := fun s => η s.toNNReal with hηRdef
  have hηR : IsLoewnerTraceLT U T ηR := isLoewnerTraceLT_of_agree hη hTζ hUw
  have hltζ : ∀ t : ℝ≥0, t < T → (t : ℝ≥0∞) < ζ := fun t ht =>
    (ENNReal.coe_lt_coe.2 ht).trans_le hTζ
  -- the centred force coordinates and their packages on `[0, s]`, `s < T`
  set ûR : Fin nR → ℝ → ℝ := fun j r => vR j r.toNNReal - w r.toNNReal with hûR
  set ûL : Fin nL → ℝ → ℝ := fun i r => vL i r.toNNReal - w r.toNNReal with hûL
  have pkgR := fun j (s : ℝ) (hs0 : 0 ≤ s) (hsT : s < T) => centredPkg hwc (h.continuousOn_vR j)
    (fun t ht => h.integrable_gapR ht j) (fun t ht => h.vR_eq ht j) (h.volume_collisionR j) hTζ hUw hs0 hsT
  have pkgL := fun i (s : ℝ) (hs0 : 0 ≤ s) (hsT : s < T) => centredPkg hwc (h.continuousOn_vL i)
    (fun t ht => h.integrable_gapL ht i) (fun t ht => h.vL_eq ht i) (h.volume_collisionL i) hTζ hUw hs0 hsT
  -- (2) no force coordinate meets the driver on `[p, T)`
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
  have hy'0 : 0 < y' := lt_of_le_of_lt hxk hy'.1
  have hqT' : (q : ℝ) < T := hqT
  -- the trace on `(q, T)`
  have hHR : ∀ s ∈ Ioo (q : ℝ) T, ηR s ∈ H := fun s hs => by
    have hs0 : 0 ≤ s := (hq0.trans hs.1).le
    refine hH s.toNNReal ?_ ?_
    · rw [Real.coe_toNNReal _ hs0]; linarith [hs.1]
    · rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hs0]; exact hs.2
  have hmemζ : ∀ r : ℝ, r ≤ T → ((r.toNNReal : ℝ≥0) : ℝ≥0∞) ≤ ζ := fun r hr =>
    (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hr)).trans hTζ
  have hinjR : ∀ s ∈ Ioo (q : ℝ) T, ηR s ∉ ηR '' Icc 0 q := by
    rintro s hs ⟨r, hr, hrs⟩
    have hrs' := hinj (hmemζ r (hr.2.trans hqT'.le)) (hmemζ s hs.2.le) hrs
    have hs0 : 0 ≤ s := (hq0.trans hs.1).le
    have := congrArg (fun x : ℝ≥0 => (x : ℝ)) hrs'
    simp only [Real.coe_toNNReal _ hr.1, Real.coe_toNNReal _ hs0] at this
    linarith [hr.2, hs.1]
  have hyq : (y' : ℂ) ∉ ηR '' Icc 0 q := by
    rintro ⟨r, hr, hry⟩
    rw [← hηT] at hry
    have hrT := hinj (hmemζ r (hr.2.trans hqT'.le)) hTζ hry
    have := congrArg (fun x : ℝ≥0 => (x : ℝ)) hrT
    simp only [Real.coe_toNNReal _ hr.1] at this
    linarith [hr.2]
  have hlimR : Tendsto ηR (𝓝[<] (T : ℝ)) (𝓝 (y' : ℂ)) := by
    rw [← hηT]
    exact tendsto_comp_toNNReal hη hTζ hT0
  -- (3) the limit point is alive at `q`; strict order of the right marks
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
  have hûR0 : ∀ j, ûR j 0 = xR j := fun j => by simp [hûR, h.vR_zero j, h.w_zero]
  have hpkgq := fun j => pkgR j q hq0.le hqT'
  have hlo : ∀ j, xR j ≤ xR k → ûR j q < (v q).re := fun j hj =>
    lt_re_of_centred hU hU0 hy'0 hq0.le hv (hpkgq j).1
      (fun s hs => hnnR j s hs.1 (hs.2.trans_lt hqT')) (hpkgq j).2.1
      (by rw [hûR0]; linarith [hy'.1])
  have hhi : ∀ j, xR k < xR j → (v q).re < ûR j q := fun j hj =>
    re_lt_of_centred hU hU0 hy'0 hq0.le hv (hpkgq j).1
      (fun s hs => hnnR j s hs.1 (hs.2.trans_lt hqT')) (hpkgq j).2.1 (hpkgq j).2.2.1 (hpkgq j).2.2.2
      (by rw [hûR0]; linarith [hnext j hj, hy'.2])
  -- packages on `[q, s]`
  have rpkgR := fun j (s : ℝ) (hs : s ∈ Ico (q : ℝ) T) =>
    Aux25.centred_restrict (W := U) hq0.le hs.1 le_rfl (pkgR j s (hq0.le.trans hs.1) hs.2)
  have rpkgL := fun i (s : ℝ) (hs : s ∈ Ico (q : ℝ) T) =>
    Aux25.centred_restrict (W := U) hq0.le hs.1 le_rfl (pkgL i s (hq0.le.trans hs.1) hs.2)
  -- (4) the marks up to `k` collide at `T`
  have hcoll : ∀ j, xR j ≤ xR k → Tendsto (fun t => vR j t - w t) (𝓝[<] T) (𝓝 0) := by
    intro j hj
    obtain ⟨L, hL⟩ := hlimV j
    have hL0 : L = 0 :=
      eq_zero_of_tendsto_restart hηR hU hU0 hq0.le hqT' hHR hy'0 hlimR hv (u := ûR j)
        (fun s hs => ⟨(rpkgR j s hs).1, (rpkgR j s hs).2.1, (rpkgR j s hs).2.2.1⟩)
        (fun s hs => lt_of_le_of_ne (hnnR j s (hq0.le.trans hs.1) hs.2) (hneR j s hs).symm)
        (hlo j hj).le (tendsto_comp_toNNReal' hT0 hL)
    rwa [hL0] at hL
  -- the marks beyond the interval have not collided before `T`
  have hbey : ∀ t : ℝ≥0, t < T → ∀ j, xR k < xR j → w t < vR j t := by
    intro t htT j hj
    rcases le_or_gt (q : ℝ) t with hqt | htq
    · exact lt_of_le_of_ne (h.w_le_vR (hltζ t htT) j) (hoffR t (by linarith) htT j)
    · have hvt := QuantumZipper.isForwardSol_restrict hv t.coe_nonneg htq.le
      have pk := pkgR j t t.coe_nonneg (NNReal.coe_lt_coe.2 htT)
      have h1 : (v t).re < ûR j t := re_lt_of_centred hU hU0 hy'0 t.coe_nonneg hvt pk.1
        (fun s hs => hnnR j s hs.1 (hs.2.trans_lt (NNReal.coe_lt_coe.2 htT))) pk.2.1 pk.2.2.1 pk.2.2.2
        (by rw [hûR0]; linarith [hnext j hj, hy'.2])
      have h2 := hc₁le t ⟨t.coe_nonneg, htq.le⟩
      have h3 : ûR j t = vR j t - w t := by simp [hûR]
      rw [h3] at h1
      linarith
  -- (5) the energy bound
  set û : Fin nL ⊕ Fin nR → ℝ → ℝ := Sum.elim ûL ûR with hû
  have hpkg : ∀ j, ∀ s ∈ Ico (q : ℝ) T, ContinuousOn (û j) (Icc q s) ∧
      ∀ s₁ ∈ Icc (q : ℝ) s, ∀ s₂ ∈ Icc (q : ℝ) s, s₁ ≤ s₂ →
        û j s₂ - û j s₁ = -(U s₂ - U s₁) + ∫ r in s₁..s₂, 2 / û j r := by
    rintro (i | j) s hs
    · exact ⟨(rpkgL i s hs).1, (rpkgL i s hs).2.1⟩
    · exact ⟨(rpkgR j s hs).1, (rpkgR j s hs).2.1⟩
  have hne : ∀ j, ∀ s ∈ Ico (q : ℝ) T, û j s ≠ 0 := by
    rintro (i | j) s hs
    exacts [hneL i s hs, hneR j s hs]
  have hûLq : ∀ i, ûL i q < 0 := fun i =>
    lt_of_le_of_ne (hnpL i q hq0.le hqT') (hneL i q ⟨le_rfl, hqT'⟩)
  have hûRq : ∀ j, 0 < ûR j q := fun j =>
    lt_of_le_of_ne (hnnR j q hq0.le hqT') (hneR j q ⟨le_rfl, hqT'⟩).symm
  have hsep : ∀ j, û j q ≠ (v q).re := by
    rintro (i | j)
    · exact ((hûLq i).trans hV).ne
    · rcases le_or_gt (xR j) (xR k) with hj | hj
      · exact (hlo j hj).ne
      · exact (hhi j hj).ne'
  have hright : ∀ j : Fin nR, (0 < û (Sum.inr j) q ∧ û (Sum.inr j) q < (v q).re) ↔ xR j ≤ xR k := by
    intro j
    constructor
    · rintro ⟨-, h2⟩
      by_contra hj
      exact absurd (hhi j (not_le.1 hj)) (not_lt.2 h2.le)
    · intro hj
      exact ⟨hûRq j, hlo j hj⟩
  refine ⟨q, T, hq0, hqT', hTζ, fun t hqt htT => ⟨hoffL t (by linarith) htT, hoffR t (by linarith) htT⟩, hbey,
    fun c hc0 => ?_, hcoll⟩
  have hcore : ∑ j ∈ Finset.univ.filter (fun j => 0 < û j q ∧ û j q < (v q).re), c j = 0 := by
    rw [Finset.sum_filter, Fintype.sum_sum_type]
    have hleft : ∑ i : Fin nL, (if 0 < û (Sum.inl i) q ∧ û (Sum.inl i) q < (v q).re
        then c (Sum.inl i) else 0) = 0 :=
      Finset.sum_eq_zero fun i _ => ite_eq_right_iff.2 fun hh => absurd hh.1 (not_lt.2 (hûLq i).le)
    rw [hleft, zero_add]
    simp_rw [hright]
    rw [← Finset.sum_filter]
    exact hc0
  obtain ⟨C, hC⟩ := exists_energy_bound_of_restart hηR hU hU0 hq0.le hqT' hHR hinjR hy'0 hlimR hv
    û c hpkg hne hsep hcore
  refine ⟨C, fun t hqt htT => ?_⟩
  have hb := hC t ⟨hqt, NNReal.coe_lt_coe.2 htT⟩
  refine le_of_eq_of_le (intervalIntegral.integral_congr fun s _ => ?_) hb
  simp only [Fintype.sum_sum_type, hû, Sum.elim_inl, Sum.elim_inr, hûL, hûR]

end IGBlueprint.Lib.N27_3K6

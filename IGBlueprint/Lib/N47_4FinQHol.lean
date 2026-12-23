import IGBlueprint.Lib.N47_2FinCov

/-!
# Node 47.4: a path whose beginnings do not separate the sphere

`path_conn`: `γ` is a path in the plane which is at its end point only at the end. If the complements of late beginnings are connected, then so is the
complement of the whole path. (Eilenberg: branches of the logarithm of `(z-a)/(z-b)` on the beginnings fit together, and near the end point they agree
with a local branch up to a constant.)
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N47_4Fin

open IGBlueprint IGBlueprint.Lib
open QuantumZipper.CA.Topo (HasLogOn hasLogOn_of_not_separates not_separates_of_hasLogOn)
open IGBlueprint.Lib.N47_2Fin (fill_plane)

/-- Two logarithms of one function along a connected set of times differ by a constant. -/
theorem log_const {S : Set ℝ} (hS : IsPreconnected S) {f f' g : ℝ → ℂ} (hf : ContinuousOn f S) (hf' : ContinuousOn f' S)
    (he : ∀ t ∈ S, Complex.exp (f t) = g t) (he' : ∀ t ∈ S, Complex.exp (f' t) = g t) {s t : ℝ} (hs : s ∈ S) (ht : t ∈ S) :
    f t - f' t = f s - f' s := by
  have h2pi : (2 * π * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have hconst : (f t - f' t) / (2 * π * Complex.I) = (f s - f' s) / (2 * π * Complex.I) := by
    refine hS.constant_of_mapsTo (f := fun v => (f v - f' v) / (2 * π * Complex.I))
      Complex.isClosedEmbedding_intCast.isInducing.isDiscrete_range ((hf.sub hf').div_const _) (fun v hv => ?_) ht hs
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 (show Complex.exp (f v - f' v) = 1 by
      rw [Complex.exp_sub, he v hv, he' v hv, div_self (by rw [← he v hv]; exact Complex.exp_ne_zero _)])
    exact ⟨n, by simp only [hn, mul_div_cancel_right₀ _ h2pi]⟩
  exact (div_left_inj' h2pi).1 hconst

variable {γ : ℝ → ℂ}

/-- Times whose points are away from the end point are bounded away from one. -/
theorem away_end (hγ : ContinuousOn γ (Icc 0 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ T ∈ Ico (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ε ≤ dist (γ t) (γ 1) → t ≤ T := by
  obtain ⟨δ, hδ, h2⟩ := Metric.continuousOn_iff.1 hγ 1 ⟨zero_le_one, le_rfl⟩ ε hε
  refine ⟨max 0 (1 - δ), ⟨le_max_left _ _, max_lt one_pos (by linarith)⟩, fun t ht hn => ?_⟩
  by_contra hc
  have h3 := (max_lt_iff.1 (not_le.1 hc)).2
  exact (h2 t ht (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith [ht.2]⟩)).not_ge hn

/-- **Logarithms on the beginnings fit together.** -/
theorem glue_log (hγ : ContinuousOn γ (Icc 0 1)) {g : ℂ → ℂ} (h : ∀ T ∈ Ico (0 : ℝ) 1, HasLogOn g (γ '' Icc 0 T)) :
    ∃ L : ℂ → ℂ, ContinuousOn L (γ '' Icc 0 1 \ {γ 1}) ∧ ∀ z ∈ γ '' Icc 0 1 \ {γ 1}, Complex.exp (L z) = g z := by
  have hsub : ∀ T ∈ Ico (0 : ℝ) 1, Icc 0 T ⊆ Icc (0 : ℝ) 1 := fun T hT => Icc_subset_Icc_right hT.2.le
  have hm : ∀ T : ℝ, ∀ t ∈ Icc 0 T, γ t ∈ γ '' Icc 0 T := fun T t ht => mem_image_of_mem _ ht
  obtain ⟨L₀, -, hL₀⟩ := h 0 ⟨le_rfl, one_pos⟩
  have h00 := hL₀ (γ 0) (hm 0 0 ⟨le_rfl, le_rfl⟩)
  have key : ∀ T : Ico (0 : ℝ) 1, ∃ L : ℂ → ℂ, ContinuousOn L (γ '' Icc 0 T.1) ∧ (∀ z ∈ γ '' Icc 0 T.1, Complex.exp (L z) = g z) ∧ L (γ 0) = L₀ (γ 0) := fun T => by
    obtain ⟨L, hL, he⟩ := h T.1 T.2
    have h0 := he (γ 0) (hm T.1 0 ⟨le_rfl, T.2.1⟩)
    refine ⟨fun z => L z + (L₀ (γ 0) - L (γ 0)), hL.add continuousOn_const, fun z hz => ?_, by ring⟩
    rw [Complex.exp_add, Complex.exp_sub, h00, h0, div_self (by rw [← h0]; exact Complex.exp_ne_zero _), mul_one, he z hz]
  choose B hB hBe hB0 using key
  have hmono : ∀ S T : Ico (0 : ℝ) 1, S.1 ≤ T.1 → EqOn (B S) (B T) (γ '' Icc 0 S.1) := by
    rintro S T hST _ ⟨t, ht, rfl⟩
    have hs : Icc 0 S.1 ⊆ Icc 0 T.1 := Icc_subset_Icc_right hST
    have hc := hγ.mono (hsub S.1 S.2)
    have h1 := log_const (g := g ∘ γ) isPreconnected_Icc ((hB S).comp hc (hm S.1)) ((hB T).comp hc fun t ht => hm T.1 t (hs ht))
      (fun t ht => hBe S _ (hm S.1 t ht)) (fun t ht => hBe T _ (hm T.1 t (hs ht))) (s := 0) ⟨le_rfl, S.2.1⟩ ht
    simp only [Function.comp, hB0, sub_self] at h1
    exact sub_eq_zero.1 h1
  have hex : ∀ z ∈ γ '' Icc 0 1 \ {γ 1}, ∃ T : Ico (0 : ℝ) 1, z ∈ γ '' Icc 0 T.1 := by
    rintro _ ⟨⟨t, ht, rfl⟩, hz⟩
    have h1 : t < 1 := lt_of_le_of_ne ht.2 fun e => hz (by rw [e]; rfl)
    exact ⟨⟨t, ht.1, h1⟩, mem_image_of_mem _ ⟨ht.1, le_rfl⟩⟩
  classical
  let L : ℂ → ℂ := fun z => if hz : ∃ T : Ico (0 : ℝ) 1, z ∈ γ '' Icc 0 T.1 then B hz.choose z else 0
  have hL : ∀ T : Ico (0 : ℝ) 1, EqOn L (B T) (γ '' Icc 0 T.1) := fun T z hz => by
    have hz' : ∃ T : Ico (0 : ℝ) 1, z ∈ γ '' Icc 0 T.1 := ⟨T, hz⟩
    have e : L z = B hz'.choose z := dite_eq_left hz'
    rw [e]
    rcases le_total hz'.choose.1 T.1 with h1 | h1
    · exact hmono _ _ h1 hz'.choose_spec
    · exact (hmono _ _ h1 hz).symm
  refine ⟨L, fun z hz => ?_, fun z hz => ?_⟩
  · have hz0 : 0 < dist z (γ 1) := dist_pos.2 hz.2
    obtain ⟨T, hT, h1⟩ := away_end hγ (half_pos hz0)
    have h2 : ∀ᶠ y in 𝓝[γ '' Icc 0 1 \ {γ 1}] z, y ∈ γ '' Icc 0 T := by
      have h3 : ∀ᶠ y in 𝓝 z, dist z (γ 1) / 2 < dist y (γ 1) :=
        (continuous_id.dist continuous_const).continuousAt.eventually (lt_mem_nhds (half_lt_self hz0))
      filter_upwards [mem_nhdsWithin_of_mem_nhds h3, self_mem_nhdsWithin] with y hy hy'
      obtain ⟨⟨t, ht, rfl⟩, -⟩ := hy'
      exact ⟨t, ⟨ht.1, h1 t ht (le_of_lt hy)⟩, rfl⟩
    have hzT : z ∈ γ '' Icc 0 T := h2.self_of_nhdsWithin hz
    have h4 : ContinuousWithinAt (B ⟨T, hT⟩) (γ '' Icc 0 1 \ {γ 1}) z := (hB ⟨T, hT⟩ z hzT).mono_of_mem_nhdsWithin h2
    exact h4.congr_of_eventuallyEq (h2.mono fun y hy => hL ⟨T, hT⟩ hy) (hL ⟨T, hT⟩ hzT)
  · obtain ⟨T, hT⟩ := hex z hz
    rw [hL T hT, hBe T z hT]

/-- **The logarithm extends to the end point.** -/
theorem end_log (hγ : ContinuousOn γ (Icc 0 1)) (h1 : ∀ t ∈ Ico (0 : ℝ) 1, γ t ≠ γ 1) {g : ℂ → ℂ} (hg0 : g (γ 1) ≠ 0)
    (hg : ∀ᶠ z in 𝓝 (γ 1), ContinuousAt g z) (h : ∀ T ∈ Ico (0 : ℝ) 1, HasLogOn g (γ '' Icc 0 T)) : HasLogOn g (γ '' Icc 0 1) := by
  obtain ⟨L, hL, hLe⟩ := glue_log hγ h
  set c := γ 1 with hc
  -- a local branch
  have hsl : ∀ᶠ z in 𝓝 c, g z / g c ∈ Complex.slitPlane := by
    have : ContinuousAt (fun z => g z / g c) c := hg.self_of_nhds.div_const _
    refine this.eventually (Complex.isOpen_slitPlane.mem_nhds ?_)
    show g c / g c ∈ _
    rw [div_self hg0]; exact Complex.one_mem_slitPlane
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hg.and hsl)
  set ℓ : ℂ → ℂ := fun z => Complex.log (g z / g c) + Complex.log (g c) with hℓ
  have hℓc : ∀ z ∈ ball c δ, ContinuousAt ℓ z := fun z hz =>
    (((hball z hz).1.div_const _).clog (hball z hz).2).add continuousAt_const
  have hℓe : ∀ z ∈ ball c δ, Complex.exp (ℓ z) = g z := fun z hz => by
    show Complex.exp (Complex.log _ + _) = _
    rw [Complex.exp_add, Complex.exp_log (Complex.slitPlane_ne_zero (hball z hz).2), Complex.exp_log hg0, div_mul_cancel₀ _ hg0]
  obtain ⟨T, hT, hTn⟩ := away_end hγ hδ
  set T' := (T + 1) / 2 with hT'
  have t1 : T < T' ∧ T' < 1 := ⟨by rw [hT']; linarith [hT.2], by rw [hT']; linarith [hT.2]⟩
  have hin : ∀ t ∈ Icc T' 1, γ t ∈ ball c δ := fun t ht => by
    by_contra hh
    have := hTn t ⟨hT.1.trans (t1.1.le.trans ht.1), ht.2⟩ (not_lt.1 hh)
    linarith [ht.1, t1.1]
  have hS : Ico T' 1 ⊆ Icc (0 : ℝ) 1 := fun t ht => ⟨hT.1.trans (t1.1.le.trans ht.1), ht.2.le⟩
  have hSm : ∀ t ∈ Ico T' 1, γ t ∈ γ '' Icc 0 1 \ {c} := fun t ht => ⟨mem_image_of_mem _ (hS ht), h1 t ⟨(hS ht).1, ht.2⟩⟩
  set k := L (γ T') - ℓ (γ T') with hk
  have hT0 : T' ∈ Ico T' 1 := ⟨le_rfl, t1.2⟩
  have hconst : ∀ t ∈ Ico T' 1, L (γ t) = ℓ (γ t) + k := fun t ht => by
    have := log_const (g := g ∘ γ) isPreconnected_Ico (hL.comp (hγ.mono hS) hSm)
      (fun t ht => (hℓc _ (hin t ⟨ht.1, ht.2.le⟩)).comp_continuousWithinAt ((hγ.mono hS) t ht)) (fun t ht => hLe _ (hSm t ht))
      (fun t ht => hℓe _ (hin t ⟨ht.1, ht.2.le⟩)) hT0 ht
    simp only [Function.comp] at this
    rw [hk, ← this]; ring
  have hke : Complex.exp k = 1 := by
    have h2 := hLe _ (hSm _ hT0)
    rw [hk, Complex.exp_sub, h2, hℓe _ (hin _ ⟨le_rfl, t1.2.le⟩), div_self (by rw [← h2]; exact Complex.exp_ne_zero _)]
  classical
  set L' : ℂ → ℂ := fun z => if z = c then ℓ c + k else L z with hL'
  have hL'n : ∀ z, z ≠ c → L' z = L z := fun z hz => ite_eq_right hz
  have hL'c : L' c = ℓ c + k := ite_eq_left rfl
  refine ⟨L', fun z hz => ?_, fun z hz => ?_⟩
  · by_cases hzc : z = c
    · subst hzc
      have hcl : IsClosed (γ '' Icc 0 T') := (isCompact_Icc.image_of_continuousOn (hγ.mono (Icc_subset_Icc_right t1.2.le))).isClosed
      have hn : γ 1 ∉ γ '' Icc 0 T' := by
        rintro ⟨t, ht, e⟩; exact h1 t ⟨ht.1, ht.2.trans_lt t1.2⟩ e
      refine ((hℓc _ (mem_ball_self hδ)).add continuousAt_const).continuousWithinAt.congr_of_eventuallyEq (f := fun z => ℓ z + k) ?_ hL'c
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hcl.isOpen_compl.mem_nhds hn), self_mem_nhdsWithin] with y hy hy'
      by_cases hyc : y = c
      · rw [hyc]; exact hL'c
      · obtain ⟨t, ht, rfl⟩ := hy'
        rw [hL'n _ hyc]
        exact hconst t ⟨(not_le.1 fun hh => hy ⟨t, ⟨ht.1, hh⟩, rfl⟩).le, ht.2.lt_of_ne fun e => hyc (by rw [e])⟩
    · have h2 : ContinuousWithinAt L (γ '' Icc 0 1) z := (hL z ⟨hz, hzc⟩).mono_of_mem_nhdsWithin
        (inter_mem_nhdsWithin _ (isOpen_compl_singleton.mem_nhds hzc))
      refine h2.congr_of_eventuallyEq ?_ (hL'n z hzc)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_compl_singleton.mem_nhds hzc)] with y hy using hL'n y hy
  · by_cases hzc : z = c
    · rw [hzc, hL'c, Complex.exp_add, hke, mul_one, hℓe _ (mem_ball_self hδ)]
    · rw [hL'n z hzc]; exact hLe z ⟨hz, hzc⟩

/-- **The complement of the path is connected.** -/
theorem path_conn (hγ : ContinuousOn γ (Icc 0 1)) (h1 : ∀ t ∈ Ico (0 : ℝ) 1, γ t ≠ γ 1)
    (h : ∀ t < (1 : ℝ), ∃ τ ∈ Ioo t 1, IsPreconnected (pt '' (γ '' Icc 0 τ))ᶜ) : IsPreconnected (pt '' (γ '' Icc 0 1))ᶜ := by
  have hE : IsCompact (γ '' Icc 0 1) := isCompact_Icc.image_of_continuousOn hγ
  obtain ⟨R, hR⟩ := hE.isBounded.exists_norm_le
  set b : ℂ := ((|R| + 1 : ℝ) : ℂ) with hb
  have hbn : R < ‖b‖ := by rw [hb, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith [le_abs_self R]
  have hbE : b ∉ γ '' Icc 0 1 := fun hh => (hR b hh).not_gt hbn
  have hpole : ∀ S : Set ℂ, pole ∈ (pt '' S)ᶜ := fun S => by rintro ⟨z, -, e⟩; exact OnePoint.coe_ne_infty z e
  have swap : ∀ {S : Set ℂ} {x y : ℂ}, x ∈ connectedComponentIn S y → y ∈ connectedComponentIn S x := fun {S x y} hh => by
    rw [← connectedComponentIn_eq hh]; exact mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨x, hh⟩)
  suffices key : (pt '' (γ '' Icc 0 1))ᶜ ⊆ connectedComponentIn (pt '' (γ '' Icc 0 1))ᶜ pole by
    rw [Subset.antisymm key (connectedComponentIn_subset _ _)]; exact isPreconnected_connectedComponentIn
  intro x hx
  induction x using OnePoint.rec with
  | infty => exact mem_connectedComponentIn hx
  | coe a =>
    have ha : a ∉ γ '' Icc 0 1 := fun hh => hx ⟨a, hh, rfl⟩
    rw [← N47_2Fin.compl_fill]
    refine (fill_plane hE hR hbn a).2 (swap (not_separates_of_hasLogOn hE ha hbE ?_))
    have hne : γ 1 ∈ γ '' Icc 0 1 := ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
    have ha1 : γ 1 - a ≠ 0 := sub_ne_zero.2 fun e => ha (e ▸ hne)
    have hb1 : γ 1 ≠ b := fun e => hbE (e ▸ hne)
    refine end_log hγ h1 (div_ne_zero ha1 (sub_ne_zero.2 hb1)) ?_ fun T hT => ?_
    · filter_upwards [isOpen_ne.mem_nhds hb1] with z hz
      exact (continuousAt_id.sub continuousAt_const).div (continuousAt_id.sub continuousAt_const) (sub_ne_zero.2 hz)
    · obtain ⟨τ, hτ, hτc⟩ := h T hT.2
      have hs : γ '' Icc 0 τ ⊆ γ '' Icc 0 1 := image_mono (Icc_subset_Icc_right hτ.2.le)
      have hEτ : IsCompact (γ '' Icc 0 τ) := isCompact_Icc.image_of_continuousOn (hγ.mono (Icc_subset_Icc_right hτ.2.le))
      have h2 : a ∈ connectedComponentIn (γ '' Icc 0 τ)ᶜ b := by
        refine (fill_plane hEτ (fun z hz => hR z (hs hz)) hbn a).1 ?_
        rw [← mem_compl_iff, N47_2Fin.compl_fill]
        exact hτc.subset_connectedComponentIn (hpole _) Subset.rfl fun ⟨z, hz, e⟩ => ha (OnePoint.coe_injective e ▸ hs hz)
      obtain ⟨M, hM, hMe⟩ := hasLogOn_of_not_separates hEτ (swap h2)
      have hTτ : γ '' Icc 0 T ⊆ γ '' Icc 0 τ := image_mono (Icc_subset_Icc_right hτ.1.le)
      exact ⟨M, hM.mono hTτ, fun z hz => hMe z (hTτ hz)⟩

end IGBlueprint.Lib.N47_4Fin

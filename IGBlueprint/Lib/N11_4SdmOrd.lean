import IGBlueprint.Lib.N11_1RepConv

/-! # Node 11.1, for words which are only ordered

The mean off a stopped path exists for every ORDERED word: `conv_ord`. The proofs of `N11_1RepConvFrame`, `N11_1RepConvVal`, `N11_1RepConvCalm`,
`N11_1RepConvFar`, `N11_1RepConvAsm` use the order of the marks only, and are repeated here without the threshold condition. (After a cut at the lifetime of
a stage the word may be at the threshold.) -/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N11_1Rep.Ord

section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
open IGBlueprint
open IGBlueprint.Lib.N11_1FinDefs (Fine)
open IGBlueprint.Lib.N11_1FinCur (cutE)
open IGBlueprint.Lib.N11_1FinRail (Dat)
open IGBlueprint.Lib.N4_1Diff (activeMean)

/-- `N11_1Rep.Frames` for ordered words. -/
def Frames : Prop := ∀ (w : Word) (a : Stage) (T : ℝ≥0∞), w.ordered → Fine w a → 0 < T → T ≤ a.life →
  ∀ z ∈ off (cutE a T), ∃ τ Y l v c, let O := connectedComponentIn (off (cutE a T)) z
    Last a T O τ ∧ Frame a O τ Y l v c ∧ Angles w a τ z

/-- `N11_1Rep.Values` for ordered words. -/
def Values : Prop := ∀ (k : ℝ) (w : Word) (a : Stage) (τ : ℝ≥0∞) (O : Set ℂ) (Y : ℂ → ℂ) (l : ℂ → ℝ)
    (v c : ℝ≥0 → ℝ), ordinary k → w.ordered → Fine w a → 0 < τ → τ ≤ a.life → IsOpen O →
  IsConnected O → O ⊆ H → (∀ s : ℝ≥0, (s : ℝ≥0∞) < τ → Disjoint O (a.toDrive.hull s)) →
  Frame a O τ Y l v c → ∀ z ∈ O, Angles w a τ z →
  ∃ b Bad h, (∀ B : ℝ, (∀ s r, 0 ≤ r → |w.cum s r| ≤ B) → Dat b (lam k * (1 + B)) Bad h) ∧
    TendstoLocallyUniformlyOn (activeMean k w a) (fun z => b (Y z) - chi k * l z) (tail τ) O

/-- `N11_1Rep.Calm` for ordered words. -/
def Calm : Prop := ∀ (k : ℝ) (w : Word) (a : Stage) (T : ℝ≥0∞), ordinary k → w.ordered → Fine w a → 0 < T →
  T ≤ a.life → ∀ x : ℝ, pt x ∉ (cutE a T).trace → ∀ ε > 0,
    ∀ᶠ z in 𝓝[off (cutE a T)] (x : ℂ), ∀ s : ℝ≥0, (s : ℝ≥0∞) < T → z ∉ a.toDrive.hull s →
      |activeMean k w a s z - w.mean k z| ≤ ε

/-- `N11_1Rep.Far` for ordered words. -/
def Far : Prop := ∀ (k : ℝ) (w : Word) (a : Stage) (T : ℝ≥0∞), ordinary k → w.ordered → Fine w a → 0 < T →
  T ≤ a.life → pole ∉ (cutE a T).trace → ∀ ε > 0,
    ∀ᶠ z in cocompact ℂ ⊓ 𝓟 (off (cutE a T)), ∀ s : ℝ≥0, (s : ℝ≥0∞) < T → z ∉ a.toDrive.hull s →
      |activeMean k w a s z - w.mean k z| ≤ ε

end

section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
open QuantumZipper (fwdHull fwdMap swallowTime)
open InteractingSLE InteractingSLE.MartChar.RealFlow
open IGBlueprint
open IGBlueprint.Lib.N11_1FinDefs (Fine)
open IGBlueprint.Lib.N11_1FinCur (cutE)
variable {w : Word} {a : Stage} {T : ℝ≥0∞}

theorem frames : Frames := by
  intro w a T hw ha hT hTl z hz
  obtain ⟨η, h1, h2, h3⟩ := global_trace ha
  have hW : Continuous a.toDrive.realDriver := ha.traced.frozen.1.comp continuous_real_toNNReal
  have h0 : a.toDrive.realDriver 0 = 0 := by
    show a.W (Real.toNNReal 0) = 0
    rw [Real.toNNReal_zero]; exact ha.traced.zero
  have hoff : off (cutE a T) = offT η T := by
    ext y
    rw [mem_off ha hTl]
    refine and_congr_right fun _ => forall₂_congr fun t ht => ?_
    rw [h2 t (ht.trans hTl)]
  rw [hoff] at hz
  set τ := min T (swallowTime a.toDrive.realDriver z) with hτ
  have hnot : ∀ s : ℝ≥0, (s : ℝ≥0∞) < τ → z ∈ QuantumZipper.H \ fwdHull a.toDrive.realDriver s := fun s hs =>
    ⟨hz.1, fun h => by
      have := h.2
      rw [ENNReal.ofReal_coe_nnreal] at this
      exact absurd (hs.trans_le (min_le_right _ _)) (not_lt.2 this)⟩
  have hsw : 0 < swallowTime a.toDrive.realDriver z := by
    refine pos_iff_ne_zero.2 fun e => ?_
    have h4 : z ∈ fwdHull a.toDrive.realDriver 0 := ⟨hz.1, by rw [e]; exact zero_le⟩
    rwa [QuantumZipper.RS.fwdHull_zero_eq_empty hW] at h4
  have hrun : Run a.toDrive.realDriver η τ z := by
    refine ⟨hW, h0, h1, lt_min hT hsw, hnot, ?_⟩
    rcases eq_or_ne τ ⊤ with h4 | h4
    · exact Or.inl ⟨h4, h3 (top_unique ((h4.symm.le.trans (min_le_left _ _)).trans hTl))⟩
    · obtain ⟨t, ht⟩ := (⟨_, ENNReal.coe_toNNReal h4⟩ : ∃ S : ℝ≥0, (S : ℝ≥0∞) = τ)
      exact Or.inr ⟨t, ht.symm, hz.2 t (ht.trans_le (min_le_left _ _))⟩
  have hends : Ends a.toDrive.realDriver τ T z := by
    refine ⟨min_le_left _ _, ?_⟩
    rcases min_choice T (swallowTime a.toDrive.realDriver z) with h4 | h4
    · exact Or.inl h4
    · rcases eq_or_ne τ ⊤ with h5 | h5
      · exact Or.inl (h5.trans (top_unique (h5.symm.le.trans (min_le_left _ _))).symm)
      · obtain ⟨t, ht⟩ := (⟨_, ENNReal.coe_toNNReal h5⟩ : ∃ S : ℝ≥0, (S : ℝ≥0∞) = τ)
        refine Or.inr ⟨t, ht.symm, hz.1, ?_⟩
        rw [ENNReal.ofReal_coe_nnreal, ht, hτ, h4]
  have hop : IsOpen (offT η T) := hoff ▸ isOpen_off _
  obtain ⟨Y, v, c, hc, hY1, hY2, hY3⟩ := hrun.lim_map hends hz hop
  have hal : ∀ y ∈ connectedComponentIn (offT η T) z, ∀ s : ℝ≥0, (s : ℝ≥0∞) < τ →
      y ∈ QuantumZipper.H \ fwdHull a.toDrive.realDriver s := fun y hy s hs => comp_not_swallowed hrun hends.le hz hy hs
  obtain ⟨l, hl1, hl2, hl3⟩ := hrun.lim_arg hop.connectedComponentIn hal hc hY1 hY2.injOn hY3
  refine ⟨τ, Y, l, v, c, ?_⟩
  rw [hoff]
  refine ⟨⟨hrun.pos, hends.le, fun s hs => Set.disjoint_left.2 fun y hy h => (hal y hy s hs).2 h, ?_⟩,
    ⟨hY1, hY2, ⟨hl1, hl2⟩, (tail_lt τ).mono hc, hY3, hl3⟩, ?_⟩
  · rcases hends.last with h4 | ⟨t, h4, -⟩
    · exact Or.inl h4
    · refine (eq_or_ne τ T).imp id fun h5 => ⟨t, h4, fun y hy => ?_⟩
      exact ((hrun.comp hends hz hy).2.last.resolve_left h5).elim fun t' ht' => by
        have : t' = t := ENNReal.coe_injective (ht'.1.symm.trans h4)
        exact this ▸ ht'.2
  · have hlife : ∀ᶠ s : ℝ≥0 in tail τ, (s : ℝ≥0∞) < a.life := (tail_lt τ).mono fun s hs => hs.trans_le (hends.le.trans hTl)
    refine ⟨hrun.tip, fun i => ?_, fun j => ?_⟩
    · obtain ⟨φ, hφ⟩ := hrun.left (-w.xL i)
      refine ⟨φ, hφ.congr' ?_⟩
      filter_upwards [hlife] with s hs
      have h4 := N42_1Fin.left_img ha.traced.frozen.1 ha.traced.transports hs i
      have h5 : -a.toDrive.realDriver s ≤ rightImg (fun s => -a.toDrive.realDriver s) (-w.xL i) s :=
        (Sec5.Aux61Cpt.le_rightImg_zero hW.neg s.coe_nonneg).trans (rightImg_mono_index hW.neg s.coe_nonneg (neg_nonneg.2 (hw.2.1 i)))
      have h6 : a.toDrive.realDriver s = a.W s := by simp [Drive.realDriver]
      rw [min_eq_right (by rw [h4, ← h6]; linarith), h4, ← h6]
      rfl
    · obtain ⟨φ, hφ⟩ := hrun.right (w.xR j)
      refine ⟨φ, hφ.congr' ?_⟩
      filter_upwards [hlife] with s hs
      have h4 := N42_1Fin.right_img ha.traced.frozen.1 ha.traced.zero ha.traced.transports hs j
      have h5 : a.toDrive.realDriver s ≤ rightImg a.toDrive.realDriver (w.xR j) s :=
        (Sec5.Aux61Cpt.le_rightImg_zero hW s.coe_nonneg).trans (rightImg_mono_index hW s.coe_nonneg (hw.2.2.2 j))
      have h6 : a.toDrive.realDriver s = a.W s := by simp [Drive.realDriver]
      rw [max_eq_right (by rw [h4, ← h6]; linarith), h4, ← h6]
      rfl

end

section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Classical
open InteractingSLE InteractingSLE.MartChar.RealFlow
open IGBlueprint
open IGBlueprint.Lib.N11_1FinDefs (Fine)
open IGBlueprint.Lib.N11_1FinRail (Dat)
open IGBlueprint.Lib.N4_1Diff (activeMean mean_reword_eq isBHE_reword)

theorem values : Values := by
  intro k w a τ O Y l v c hk hw ha hτ hτl hO hOc hOH hdis hF z hz hA
  have := tail_neBot hτ
  have hW : Continuous a.toDrive.realDriver := ha.traced.frozen.1.comp continuous_real_toNNReal
  have him : ∀ᶠ s in tail τ, ∀ y ∈ O, 0 < (a.toDrive.centered s y).im := by
    filter_upwards [tail_lt τ] with s hs y hy
    exact N4_1Diff.im_centered_pos ha.traced.frozen.1 (hOH hy) fun h => Set.disjoint_left.1 (hdis s hs) hy h
  have hYc := hF.diff.continuousOn
  have hYm : MapsTo Y O QuantumZipper.H := hF.bij.mapsTo
  have hNi : ∀ᶠ s in tail τ, ∀ y ∈ O, 0 < ((a.toDrive.centered s y - (v s : ℝ)) / (c s : ℝ) : ℂ).im := by
    filter_upwards [him, hF.pos] with s h1 h2 y hy
    rw [Complex.div_ofReal_im, Complex.sub_im, Complex.ofReal_im, sub_zero]
    exact div_pos (h1 y hy) h2
  have key : ∀ p : ℝ≥0 → ℝ, (∃ φ : ℝ, Tendsto (fun s => (a.toDrive.centered s z - (p s : ℝ)).arg) (tail τ) (𝓝 φ)) →
      ∃ A E g, AngLim A E g ∧
        TendstoLocallyUniformlyOn (fun s y => (a.toDrive.centered s y - (p s : ℝ)).arg) (fun y => A (Y y)) (tail τ) O := by
    rintro p ⟨φ, hφ⟩
    have he : ∀ᶠ s in tail τ, ∀ y : ℂ, ((a.toDrive.centered s y - (v s : ℝ)) / (c s : ℝ) - (((p s - v s) / c s : ℝ) : ℂ)).arg =
        (a.toDrive.centered s y - (p s : ℝ)).arg := by
      filter_upwards [hF.pos] with s hs y
      rw [← arg_pos_mul (a.toDrive.centered s y - (p s : ℝ)) hs]
      congr 1
      have : (c s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
      push_cast; field_simp; ring
    obtain ⟨A, E, g, h1, h2⟩ := marker_lim hF.conv hYc hYm hNi hz (q := fun s => (p s - v s) / c s) (φ := φ)
      (hφ.congr' (he.mono fun s hs => (hs z).symm))
    refine ⟨A, E, g, h1, fun u hu x hx => ?_⟩
    obtain ⟨t, ht, h3⟩ := h2 u hu x hx
    refine ⟨t, ht, ?_⟩
    filter_upwards [h3, he] with s h4 h5 y hy
    have h6 := h4 y hy
    simp only [h5 y] at h6
    exact h6
  obtain ⟨A0, E0, g0, h0, h0'⟩ := key (fun _ => 0) (by simpa using hA.tip)
  choose AL EL gL hL hL' using fun i => key _ (hA.left i)
  choose AR ER gR hR hR' using fun i => key _ (hA.right i)
  set b : ℂ → ℝ := fun z => comb k w (A0 z) (fun i => AL i z) fun i => AR i z with hb
  have hAc : ∀ {A : ℂ → ℝ} {E g}, AngLim A E g → ContinuousOn (fun y => A (Y y)) O := fun {A _ _} h => by
    have h1 : ContinuousOn A QuantumZipper.H := fun x hx => (h.harm x hx).1.continuousAt.continuousWithinAt
    exact h1.comp hYc hYm
  have hbc : ∀ x ∈ O, Tendsto (fun p : ℝ≥0 × ℂ => (a.reword w p.1).mean k (a.toDrive.centered p.1 p.2))
      (tail τ ×ˢ 𝓝[O] x) (𝓝 (b (Y x))) := fun x hx => by
    have h1 := comb_tendsto (k := k) (w := w) (cc_of h0' (hAc h0) hx) (fun i => cc_of (hL' i) (hAc (hL i)) hx)
      (fun i => cc_of (hR' i) (hAc (hR i)) hx)
    refine h1.congr' ?_
    filter_upwards [prod_mem_prod him self_mem_nhdsWithin] with p hp
    rw [mean_reword_eq k w a p.1 (hp.1 p.2 hp.2)]
    simp only [comb, Complex.ofReal_zero, sub_zero]
  have hlc := hF.lift.1
  refine ⟨b, E0 ∪ (Finset.univ.biUnion EL ∪ Finset.univ.biUnion ER), fun x => comb k w (g0 x) (fun i => gL i x) fun i => gR i x,
    fun B hB => ⟨fun ζ hζ => comb_harm (h0.harm ζ hζ) (fun i => (hL i).harm ζ hζ) fun i => (hR i).harm ζ hζ, ?_, ?_⟩, ?_⟩
  · intro ζ hζ
    obtain ⟨y, hy, rfl⟩ := hF.bij.surjOn hζ
    refine le_of_tendsto ((hbc y hy).comp (tendsto_id.prodMk (tendsto_const_pure.mono_right (pure_le_nhdsWithin hy)))).abs ?_
    filter_upwards [tail_lt τ, him] with s hs h1
    exact reword_le ha hk.1 hw hB (hs.trans_le hτl) _ (h1 y hy)
  · intro x hx
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, not_or, not_exists] at hx
    exact comb_tendsto (h0.lim x hx.1) (fun i => (hL i).lim x (hx.2.1 i)) fun i => (hR i).lim x (hx.2.2 i)
  · refine of_cc ?_ fun x hx => (hbc x hx).sub ((cc_of hF.arg hlc hx).const_mul (chi k))
    refine ContinuousOn.sub (fun x hx => ?_) (continuousOn_const.mul hlc)
    exact ((comb_harm (h0.harm _ (hYm hx)) (fun i => (hL i).harm _ (hYm hx)) fun i =>
      (hR i).harm _ (hYm hx)).1.continuousAt.comp_continuousWithinAt (hYc x hx) : _)

end

section
open Set Filter Topology Metric
open scoped NNReal ENNReal Classical
open InteractingSLE InteractingSLE.MartChar.RealFlow
open QuantumZipper (fwdHull fwdMap logDerivFwd)
open IGBlueprint
open IGBlueprint.Lib.N11_1FinDefs (Fine)
open IGBlueprint.Lib.N11_1FinCur (cutE)
open IGBlueprint.Lib.N4_1Diff (activeMean mean_reword_eq)
variable {w : Word} {a : Stage} {T : ℝ≥0∞} {k : ℝ}

theorem calm : Calm := by
  intro k w a T hk hw ha hT hTl x hx ε hε
  obtain ⟨C, hC, h⟩ := mean_close k w hw
  obtain ⟨r, hr, h00, -, hf⟩ := free_ball ha hTl hx
  have hsub : off (cutE a T) ⊆ QuantumZipper.H := fun z hz => hz.1
  filter_upwards [nhdsWithin_mono _ hsub (close_near hw hr h00 (div_pos hε hC)), self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (x : ℂ) hr)] with z hz hzo hzb s hs hzs
  have := h a s z _ ha (hs.trans_le hTl) hzo.1 hzs (hz _ s (hf s hs z ⟨hzb, hzo.1⟩ hzs))
  rwa [mul_div_cancel₀ _ hC.ne'] at this

end

section
open Set Filter Topology Metric
open scoped NNReal ENNReal Classical
open InteractingSLE InteractingSLE.MartChar.RealFlow
open QuantumZipper (fwdHull fwdMap logDerivFwd)
open IGBlueprint
open IGBlueprint.Lib.N11_1FinDefs (Fine)
open IGBlueprint.Lib.N11_1FinCur (cutE)
open IGBlueprint.Lib.N4_1Diff (activeMean)

theorem far : Far := by
  intro k w a T hk hw ha hT hTl hp ε hε
  obtain ⟨C, hC, h⟩ := mean_close k w hw
  have hT1 : T ≠ ⊤ := fun e => hp ((pole_mem_cut ha hTl).2 e)
  obtain ⟨R, hR⟩ := close_far w (driver_cont ha) (driver_zero ha) T.toReal_nonneg (div_pos hε hC)
  have h1 : ∀ᶠ z in cocompact ℂ, R < ‖z‖ := (tendsto_norm_cocompact_atTop).eventually_gt_atTop R
  filter_upwards [mem_inf_of_left h1, mem_inf_of_right (mem_principal_self _)] with z hz hzo s hs hzs
  have h2 : (s : ℝ) ∈ Icc 0 T.toReal := ⟨s.coe_nonneg, by
    have := ENNReal.toReal_mono hT1 hs.le
    simpa using this⟩
  have := h a s z _ ha (hs.trans_le hTl) hzo.1 hzs (hR z hzo.1 hz s h2 hzs)
  rwa [mul_div_cancel₀ _ hC.ne'] at this

end

section
open Set Filter Topology
open scoped NNReal ENNReal Classical
open IGBlueprint
open IGBlueprint.Lib.N11_1FinDefs (Fine)
open IGBlueprint.Lib.N11_1FinCur (cutE)
open IGBlueprint.Lib.N11_1FinRail (Dat)
open IGBlueprint.Lib.N11_1FinRec (Late)
open IGBlueprint.Lib.N4_1Diff (activeMean continuousOn_activeMean hull_mono)
variable {k : ℝ} {w : Word} {a : Stage} {T τ τ' : ℝ≥0∞} {O : Set ℂ}

theorem exists_piece (h1 : Frames) (h2 : Values) (hk : ordinary k) (hw : w.ordered) (ha : Fine w a)
    (hT0 : 0 < T) (hT : T ≤ a.life) {z : ℂ} (hz : z ∈ off (cutE a T)) :
    ∃ τ Y b l Bad h v c, Piece k w a T (connectedComponentIn (off (cutE a T)) z) τ Y b l Bad h v c := by
  obtain ⟨τ, Y, l, v, c, h3, h4, h5⟩ := h1 w a T hw ha hT0 hT z hz
  have hzO : z ∈ connectedComponentIn (off (cutE a T)) z := mem_connectedComponentIn hz
  obtain ⟨b, Bad, h, h6, h7⟩ := h2 k w a τ _ Y l v c hk hw ha h3.pos (h3.le.trans hT)
    (isOpen_off _).connectedComponentIn (isConnected_connectedComponentIn_iff.2 hz)
    ((connectedComponentIn_subset _ _).trans fun _ h => h.1) h3.off h4 z hzO h5
  exact ⟨τ, Y, b, l, Bad, h, v, c, h3, h4, h6, h7⟩

/-- The mean off the record, for all points at once. -/
theorem exists_mean (h1 : Frames) (h2 : Values) (hk : ordinary k) (hw : w.ordered) (ha : Fine w a)
    (hT0 : 0 < T) (hT : T ≤ a.life) : ∃ m : ℂ → ℝ, ∀ z ∈ off (cutE a T),
      ∃ τ Y b l Bad h v c, Piece k w a T (connectedComponentIn (off (cutE a T)) z) τ Y b l Bad h v c ∧
        EqOn m (fun z => b (Y z) - chi k * l z) (connectedComponentIn (off (cutE a T)) z) := by
  have h3 : ∀ z : ℂ, ∃ x : ℝ, z ∈ off (cutE a T) → ∀ τ, Last a T (connectedComponentIn (off (cutE a T)) z) τ →
      Tendsto (fun s => activeMean k w a s z) (tail τ) (𝓝 x) := by
    intro z
    by_cases hz : z ∈ off (cutE a T)
    · obtain ⟨τ, Y, b, l, Bad, h, v, c, h4⟩ := exists_piece h1 h2 hk hw ha hT0 hT hz
      refine ⟨b (Y z) - chi k * l z, fun _ τ' h5 => ?_⟩
      rw [h5.unique h4.last ⟨z, mem_connectedComponentIn hz⟩]
      exact h4.lim.tendsto_at (mem_connectedComponentIn hz)
    · exact ⟨0, fun h => absurd h hz⟩
  choose m hm using h3
  refine ⟨m, fun z hz => ?_⟩
  obtain ⟨τ, Y, b, l, Bad, h, v, c, h4⟩ := exists_piece h1 h2 hk hw ha hT0 hT hz
  refine ⟨τ, Y, b, l, Bad, h, v, c, h4, fun y hy => ?_⟩
  have := tail_neBot h4.last.pos
  have h5 := hm y (connectedComponentIn_subset _ _ hy) τ (by rw [← connectedComponentIn_eq hy]; exact h4.last)
  exact tendsto_nhds_unique h5 (h4.lim.tendsto_at hy)

theorem mean_zero (k : ℝ) (hk : ordinary k) (hw : w.ordered) (ha : Fine w a) : Mean k w a 0 (w.mean k) := by
  have hoff : off (cutE a 0) = H := by
    ext z
    rw [mem_off ha zero_le]
    refine ⟨fun h => h.1, fun h => ⟨h, fun t ht e => ?_⟩⟩
    have h1 : t = 0 := by simpa using ht
    rw [h1, ha.traced.generated.1.1] at e
    exact lt_irrefl (0 : ℝ) (by have : 0 < z.im := h; rwa [← e] at this)
  obtain ⟨h1, -, -⟩ := N4_1.mean_spec' k w
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hoff]; exact h1
  · intro K _ _ _ _ s hs
    refine tendstoUniformlyOn_iff_tendsto.2 ?_
    have h2 : ∀ j, s j = 0 := fun j => by simpa using hs.le j
    refine (tendsto_congr fun q => ?_).2 (tendsto_diag_uniformity (fun q : ℕ × ℂ => w.mean k q.2) _)
    rw [h2, active_zero k ha]
  · intro x _
    simp only [sub_self]
    exact tendsto_const_nhds
  · intro _
    simp only [sub_self]
    exact tendsto_const_nhds
  · intro z hz
    rw [hoff] at hz ⊢
    have hc : connectedComponentIn H z = H :=
      (convex_halfSpace_im_gt 0).isPreconnected.connectedComponentIn hz
    rw [hc]
    refine ⟨id, w.mean k, fun _ => 0, _, w.heights k, differentiableOn_id, bijOn_id _,
      fun B hB => word_dat hk.1 hw hB, ⟨continuousOn_const, fun z _ => ?_⟩, fun z _ => by simp, fun x _ _ => ?_⟩
    · rw [deriv_id]
      exact ⟨one_ne_zero, by simp [cis]⟩
    · exact ⟨tendsto_const_nhds, 1, one_pos, inter_subset_right, id, differentiableOn_id, injOn_id _,
        fun _ _ => rfl, fun t _ => Complex.ofReal_im t⟩

/-- **The mean of the field off a stopped path exists**, for an ordered word. -/
theorem conv_ord (k : ℝ) (w : Word) (a : Stage) (T : ℝ≥0∞) (hk : ordinary k) (hw : w.ordered) (ha : Fine w a) (hT : T ≤ a.life) : ∃ m, Mean k w a T m := by
  have h1 : Frames := frames
  have h2 : Values := values
  have h3 : Free := free
  have h4 : Calm := calm
  have h5 : Far := far
  rcases eq_zero_or_pos T with rfl | hT0
  · exact ⟨_, mean_zero k hk hw ha⟩
  obtain ⟨m, hm⟩ := exists_mean h1 h2 hk hw ha hT0 hT
  have hbd : ∀ z ∈ off (cutE a T), ∀ ε : ℝ, (∀ s : ℝ≥0, (s : ℝ≥0∞) < T → z ∉ a.toDrive.hull s →
      |activeMean k w a s z - w.mean k z| ≤ ε) → |m z - w.mean k z| ≤ ε := by
    intro z hz ε h
    obtain ⟨τ, Y, b, l, Bad, bv, v, c, h6, h7⟩ := hm z hz
    have hzO := mem_connectedComponentIn hz
    have := tail_neBot h6.last.pos
    rw [h7 hzO]
    refine le_of_tendsto ((h6.lim.tendsto_at hzO).sub_const _).abs ?_
    filter_upwards [tail_lt τ] with s hs
    exact h s (hs.trans_le h6.last.le) (disjoint_left.1 (h6.last.off s hs) hzO)
  refine ⟨m, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨τ, Y, b, l, Bad, bv, v, c, h6, h7⟩ := hm z hz
    have hO := (isOpen_off (cutE a T)).connectedComponentIn (x := z)
    have hzO := mem_connectedComponentIn hz
    obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ s r, 0 ≤ r → |w.cum s r| ≤ B := exists_cum_le w
    have h8 := N4_1.harmonicAt_comp ((h6.dat B hB).harm (Y z) (h6.frame.bij.mapsTo hzO))
      (h6.frame.diff.analyticAt (hO.mem_nhds hzO))
    have h9 := (N4_1.harmonicOnNhd_lift hO h6.frame.diff h6.frame.lift z hzO).const_smul (c := chi k)
    refine (InnerProductSpace.harmonicAt_congr_nhds ?_).2 (h8.sub h9)
    filter_upwards [hO.mem_nhds hzO] with y hy
    exact h7 hy
  · intro K hKc hKp hKn hK s hs
    obtain ⟨z, hz⟩ := hKn
    obtain ⟨τ, Y, b, l, Bad, bv, v, c, h6, h7⟩ := hm z (hK hz)
    have hKO : K ⊆ connectedComponentIn (off (cutE a T)) z := hKp.subset_connectedComponentIn hz hK
    by_cases hc : ∃ t : ℝ≥0, T = t ∧ T < a.life ∧ Disjoint K (a.toDrive.hull t)
    · obtain ⟨t, rfl, h8, h9⟩ := hc
      have hτ : τ = t := by
        rcases h6.last.last with e | ⟨r, rfl, hr⟩
        · exact e
        · exact absurd (hull_mono (ENNReal.coe_le_coe.1 h6.last.le) (hr (hKO hz))) (disjoint_left.1 h9 hz)
      have h10 : EqOn (activeMean k w a t) m K := fun y hy => by
        refine end_eq ha (ENNReal.coe_pos.1 hT0) (hK hy).1 (disjoint_left.1 h9 hy) ?_
        rw [h7 (hKO hy), ← hτ]
        exact h6.lim.tendsto_at (hKO hy)
      refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
      filter_upwards [hs.late t le_rfl h8 h9] with j hj y hy
      have h11 : s j = t := le_antisymm (ENNReal.coe_le_coe.1 (hs.le j)) hj
      rw [h11, h10 hy, dist_self]
      exact hε
    · have h8 := late_tail h6.last hT ⟨z, hz⟩ hKO hc hs
      have h9 := (tendstoLocallyUniformlyOn_iff_forall_isCompact
        (isOpen_off (cutE a T)).connectedComponentIn).1 h6.lim K hKO hKc
      have h10 : TendstoUniformlyOn (fun j => activeMean k w a (s j)) (fun z => b (Y z) - chi k * l z) atTop K :=
        fun u hu => h8.eventually (h9 u hu)
      exact h10.congr_right fun y hy => (h7 (hKO hy)).symm
  · intro x hx
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [h4 k w a T hk hw ha hT0 hT x hx (ε / 2) (half_pos hε), self_mem_nhdsWithin] with z hz hz'
    rw [Real.dist_eq, sub_zero]
    exact (hbd z hz' _ hz).trans_lt (half_lt_self hε)
  · intro hp
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [h5 k w a T hk hw ha hT0 hT hp (ε / 2) (half_pos hε), mem_inf_of_right (mem_principal_self _)]
      with z hz hz'
    rw [Real.dist_eq, sub_zero]
    exact (hbd z hz' _ hz).trans_lt (half_lt_self hε)
  · intro z hz
    obtain ⟨τ, Y, b, l, Bad, bv, v, c, h6, h7⟩ := hm z hz
    exact ⟨Y, b, l, Bad, bv, h6.frame.diff, h6.frame.bij, h6.dat, h6.frame.lift, h7,
      h3 w a T τ _ Y l v c ha hT0 hT ⟨z, hz, rfl⟩ h6.last h6.frame⟩

end

end IGBlueprint.Lib.N11_1Rep.Ord

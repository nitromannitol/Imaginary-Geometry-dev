import IGBlueprint.Lib.N11_1RepConvCut
import IGBlueprint.Lib.N11_1RepConvWord
import IGBlueprint.Lib.N4_1CorrA

/-! # Node 11.1, `Conv`: the assembly of the five parts -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N11_1Rep

open IGBlueprint
open IGBlueprint.Lib.N11_1FinDefs (Fine)
open IGBlueprint.Lib.N11_1FinCur (cutE)
open IGBlueprint.Lib.N11_1FinRail (Dat)
open IGBlueprint.Lib.N11_1FinRec (Late)
open IGBlueprint.Lib.N4_1Diff (activeMean continuousOn_activeMean hull_mono)

variable {k : ℝ} {w : Word} {a : Stage} {T τ τ' : ℝ≥0∞} {O : Set ℂ}

theorem Last.unique (h : Last a T O τ) (h' : Last a T O τ') (hO : O.Nonempty) : τ = τ' := by
  have key : ∀ {τ τ' : ℝ≥0∞}, Last a T O τ → Last a T O τ' → ¬ τ < τ' := by
    intro τ τ' h h' hl
    rcases h.last with e | ⟨t, rfl, ht⟩
    · exact absurd (hl.trans_le h'.le) (by rw [e]; exact lt_irrefl _)
    · obtain ⟨z, hz⟩ := hO
      exact disjoint_left.1 (h'.off t hl) hz (ht hz)
  exact le_antisymm (not_lt.1 (key h' h)) (not_lt.1 (key h h'))

/-- One component with its data. -/
structure Piece (k : ℝ) (w : Word) (a : Stage) (T : ℝ≥0∞) (O : Set ℂ) (τ : ℝ≥0∞) (Y : ℂ → ℂ) (b l : ℂ → ℝ)
    (Bad : Finset ℝ) (h : ℝ → ℝ) (v c : ℝ≥0 → ℝ) : Prop where
  last : Last a T O τ
  frame : Frame a O τ Y l v c
  dat : ∀ B : ℝ, (∀ s r, 0 ≤ r → |w.cum s r| ≤ B) → Dat b (lam k * (1 + B)) Bad h
  lim : TendstoLocallyUniformlyOn (activeMean k w a) (fun z => b (Y z) - chi k * l z) (tail τ) O

theorem exists_piece (h1 : Frames) (h2 : Values) (hk : ordinary k) (hw : w.ready) (ha : Fine w a)
    (hT0 : 0 < T) (hT : T ≤ a.life) {z : ℂ} (hz : z ∈ off (cutE a T)) :
    ∃ τ Y b l Bad h v c, Piece k w a T (connectedComponentIn (off (cutE a T)) z) τ Y b l Bad h v c := by
  obtain ⟨τ, Y, l, v, c, h3, h4, h5⟩ := h1 w a T hw ha hT0 hT z hz
  have hzO : z ∈ connectedComponentIn (off (cutE a T)) z := mem_connectedComponentIn hz
  obtain ⟨b, Bad, h, h6, h7⟩ := h2 k w a τ _ Y l v c hk hw ha h3.pos (h3.le.trans hT)
    (isOpen_off _).connectedComponentIn (isConnected_connectedComponentIn_iff.2 hz)
    ((connectedComponentIn_subset _ _).trans fun _ h => h.1) h3.off h4 z hzO h5
  exact ⟨τ, Y, b, l, Bad, h, v, c, h3, h4, h6, h7⟩

/-- The mean off the record, for all points at once. -/
theorem exists_mean (h1 : Frames) (h2 : Values) (hk : ordinary k) (hw : w.ready) (ha : Fine w a)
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

theorem late_tail (hL : Last a T O τ) (hT : T ≤ a.life) {K : Set ℂ} (hK : K.Nonempty) (hKO : K ⊆ O)
    (hc : ¬ ∃ t : ℝ≥0, T = t ∧ T < a.life ∧ Disjoint K (a.toDrive.hull t)) {s : ℕ → ℝ≥0} (hs : Late K a T s) :
    Tendsto s atTop (tail τ) := by
  refine tendsto_tail (Eventually.of_forall fun j => not_le.1 fun hj => ?_) fun t ht => ?_
  · rcases hL.last with e | ⟨t, rfl, ht⟩
    · have h1 : T = s j := le_antisymm (e ▸ hj) (hs.le j)
      exact hc ⟨s j, h1, h1 ▸ hs.lt j, hs.off j⟩
    · obtain ⟨z, hz⟩ := hK
      exact disjoint_left.1 (hs.off j) hz (hull_mono (ENNReal.coe_le_coe.1 hj) (ht (hKO hz)))
  · exact hs.late t (ht.le.trans hL.le) (ht.trans_le (hL.le.trans hT)) ((hL.off t ht).mono_left hKO)

/-- The active mean at the end of a record at which the points are not swallowed. -/
theorem end_eq (ha : Fine w a) {T : ℝ≥0} (hT0 : 0 < T) {z : ℂ} (hzH : z ∈ H) (hz : z ∉ a.toDrive.hull T)
    {x : ℝ} (h : Tendsto (fun s => activeMean k w a s z) (tail (T : ℝ≥0∞)) (𝓝 x)) : activeMean k w a T z = x := by
  have h1 := (continuousOn_activeMean ha.traced.frozen.1 ha.traced.frozen.2.1 k w hzH hz) T self_mem_Iic
  have h2 : Tendsto (fun s => activeMean k w a s z) (tail (T : ℝ≥0∞)) (𝓝 (activeMean k w a T z)) :=
    h1.tendsto.mono_left ((tail_coe T).trans (nhdsWithin_mono _ Iio_subset_Iic_self))
  have := tail_neBot (ENNReal.coe_pos.2 hT0)
  exact tendsto_nhds_unique h2 h

theorem mean_zero (k : ℝ) (hk : ordinary k) (hw : w.ready) (ha : Fine w a) : Mean k w a 0 (w.mean k) := by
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
      fun B hB => word_dat hk.1 hw.1 hB, ⟨continuousOn_const, fun z _ => ?_⟩, fun z _ => by simp, fun x _ _ => ?_⟩
    · rw [deriv_id]
      exact ⟨one_ne_zero, by simp [cis]⟩
    · exact ⟨tendsto_const_nhds, 1, one_pos, inter_subset_right, id, differentiableOn_id, injOn_id _,
        fun _ _ => rfl, fun t _ => Complex.ofReal_im t⟩

theorem conv_of (h1 : Frames) (h2 : Values) (h3 : Free) (h4 : Calm) (h5 : Far) : Conv := by
  intro k w a T hk hw ha hT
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

end IGBlueprint.Lib.N11_1Rep

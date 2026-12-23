import IGBlueprint.Lib.N28_2P7Orient
import IGBlueprint.Lib.N37_3G1
import IGBlueprint.Lib.N4_1ChainJordan
import IGBlueprint.Lib.N29_5FinLog

/-!
# Node 28.2, piece P7: a landing and the sides of the arcs near the contact

`Lands.seat`: the closed cap of a valid nest contains a closed half-disc, and the chart carries the origin to the
contact. `not_lands_across`: a path which leaves an arc of the wall on the other side than it came from does not land.
`not_lands_back`: if the wall off the own past is on the side `E` of the path near the contact, the path does not land
with this wall on the side `E` of the chart.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N28_2P7

open IGBlueprint IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N28_2FinPer

theorem halfDisc_sub {A : Cap} (hA : A.valid) : ∃ r > 0, Kd r ⊆ closure (points A.inside) ∧
    ∀ x : ℝ, |x| ≤ r → x ∈ A.flat := by
  have h0 : (0 : ℝ) ∈ A.flat := ⟨hA.1.le, hA.2.1.le⟩
  have hE : realPt 0 ∉ A.edge.trace := fun h => by
    rcases N4_1Chain.real_edge hA h with h | h
    · exact hA.1.ne h.symm
    · exact hA.2.1.ne h
  obtain ⟨ε, hε, h1⟩ := N37_3.nhd_closure_inside hA h0 hE
  have hr : 0 < min (ε / 2) (min (-A.l) A.r) := lt_min (by linarith) (lt_min (by linarith [hA.1]) hA.2.1)
  refine ⟨_, hr, fun z hz => ?_, fun x hx => ?_⟩
  · have h2 := h1 z (by
      rw [Complex.ofReal_zero, mem_ball_zero_iff]
      exact (hz.1.trans (min_le_left _ _)).trans_lt (by linarith)) hz.2
    rw [OnePoint.isOpenEmbedding_coe.isInducing.closure_eq_preimage_closure_image]
    exact h2
  · obtain ⟨h2, h3⟩ := abs_le.1 (hx.trans (min_le_right _ _))
    exact ⟨by linarith [min_le_left (-A.l) A.r], by linarith [min_le_right (-A.l) A.r]⟩

theorem closure_H : closure H = {z : ℂ | 0 ≤ z.im} := Complex.closure_setOf_lt_im 0

/-- An inverse of an injective map on a compact set is continuous along paths. -/
theorem cont_lift {K : Set ℂ} (hK : IsCompact K) {χ : ℂ → ℂ} (hc : ContinuousOn χ K) (hi : InjOn χ K) {q : ℝ → ℂ}
    {s : Set ℝ} (hq : MapsTo q s K) (h : ContinuousOn (χ ∘ q) s) : ContinuousOn q s := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have h1 : IsClosedEmbedding (K.restrict χ) :=
    (continuousOn_iff_continuous_restrict.1 hc).isClosedEmbedding (injOn_iff_injective.1 hi)
  rw [continuousOn_iff_continuous_restrict] at h ⊢
  have h2 : Continuous fun t : s => (⟨q t, hq t.2⟩ : K) := by
    rw [h1.isInducing.continuous_iff]; exact h
  exact continuous_subtype_val.comp h2

variable {D W : Set ℂ} {u : ℂ} {N : Nest} {E : Side} {p : ℝ → ℂ} {τ : ℝ} {χ : ℂ → ℂ}

theorem cell_off {z : ℂ} (hz : z ∈ cellOf D W u) : z ∉ W := (connectedComponentIn_subset _ _ hz).2

theorem isCompact_Kd (r : ℝ) : IsCompact (Kd r) := by
  have : Kd r = closedBall 0 r ∩ {z : ℂ | 0 ≤ z.im} := by
    ext z; simp [Kd]
  rw [this]
  exact (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Complex.continuous_im)

/-- The seat of a landing: a closed half-disc in the closed cap. -/
structure Seat (D W : Set ℂ) (u : ℂ) (E : Side) (p : ℝ → ℂ) (τ : ℝ) (χ : ℂ → ℂ) (r : ℝ) : Prop where
  pos : 0 < r
  cont : ContinuousOn χ (Kd r)
  inj : InjOn χ (Kd r)
  zero : χ 0 = p τ
  cell : ∀ z ∈ Kd r, 0 < z.im → χ z ∈ cellOf D W u
  wall : ∀ x : ℝ, |x| ≤ r → χ x ∈ W
  past : ∃ x : ℝ → ℝ, ∀ᶠ t in 𝓝[<] τ, |x t| ≤ r ∧ 0 < E.opp.sign * x t ∧ χ (x t) = p t
  next : ∃ y : ℝ → ℂ, ∀ᶠ t in 𝓝[>] τ, y t ∈ Kd r ∧ χ (y t) = p t

theorem Seat.real_mem {r : ℝ} {x : ℝ} (hx : |x| ≤ r) : (x : ℂ) ∈ Kd r :=
  ⟨by rwa [Complex.norm_real, Real.norm_eq_abs], by simp⟩

/-- A point of the seat over the cell is in the half-plane. -/
theorem Seat.up {r : ℝ} (h : Seat D W u E p τ χ r) {z : ℂ} (hz : z ∈ Kd r) (hc : χ z ∈ cellOf D W u) : 0 < z.im := by
  rcases hz.2.lt_or_eq with h1 | h1
  · exact h1
  · have e : z = ((z.re : ℝ) : ℂ) := Complex.ext rfl (by simpa using h1.symm)
    refine absurd ?_ (cell_off hc)
    rw [e]
    refine h.wall _ ?_
    have := hz.1
    rwa [e, Complex.norm_real, Real.norm_eq_abs] at this

theorem lands_seat (hN : N.valid) (hL : Lands D W u N E p τ χ) (hp : ContinuousAt p τ) :
    ∃ r₀ > 0, ∀ r, 0 < r → r ≤ r₀ → Seat D W u E p τ χ r := by
  obtain ⟨r₀, hr₀, h1, h2⟩ := halfDisc_sub hN.2.2.1
  refine ⟨r₀, hr₀, fun r hr hrr => ?_⟩
  have hK : Kd r ⊆ closure (points N.outer.inside) := fun z hz => h1 ⟨hz.1.trans hrr, hz.2⟩
  obtain ⟨x, hx0, hx⟩ := hL.back
  obtain ⟨y, hy0, hy⟩ := hL.fwd
  have hxr : ∀ᶠ t in 𝓝[<] τ, |x t| ≤ r := by
    filter_upwards [hx0.eventually (closedBall_mem_nhds _ hr)] with t ht
    simpa [Real.dist_eq] using ht
  refine ⟨hr, hL.cont.mono hK, hL.inj.mono hK, ?_, fun z _ hzi => hL.bij.mapsTo hzi,
    fun z hz => hL.wall z (h2 z (hz.trans hrr)), ⟨x, ?_⟩, y, ?_⟩
  · have h3 : Tendsto (fun t => χ (x t)) (𝓝[<] τ) (𝓝 (χ 0)) := by
      have h4 := (hL.cont.mono hK) 0 (zero_mem_Kd hr)
      refine h4.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, hxr.mono fun t ht => Seat.real_mem ht⟩)
      simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp hx0
    exact tendsto_nhds_unique h3 ((hp.tendsto.mono_left nhdsWithin_le_nhds).congr' (hx.mono fun t ht => ht.2.symm))
  · filter_upwards [hxr, hx] with t h3 h4 using ⟨h3, h4.1, h4.2⟩
  · filter_upwards [hy, hy0.eventually (closedBall_mem_nhds _ hr)] with t h3 h4
    exact ⟨⟨by simpa using h4, by have := h3.1; rwa [closure_H] at this⟩, h3.2⟩

/-- A path which runs in the wall after the contact does not land. -/
theorem not_lands_run (hL : Lands D W u N E p τ χ) (h : ∀ᶠ v in 𝓝[>] τ, p v ∈ W) : False := by
  obtain ⟨t, h1, h2⟩ := (hL.enters.and_eventually h).exists
  exact cell_off h1 h2

/-- **A path which leaves on the other side of an arc of the wall does not land.** -/
theorem not_lands_across (hN : N.valid) (hL : Lands D W u N E p τ χ) (hp : ContinuousAt p τ) {F : ℂ → ℂ}
    (hF : Continuous F) (hreal : ∀ᶠ z in 𝓝 (p τ), (F z).im = 0 → z ∈ W) {σ : ℝ}
    (before : ∃ᶠ v in 𝓝[<] τ, 0 < σ * (F (p v)).im) (after : ∀ᶠ v in 𝓝[>] τ, σ * (F (p v)).im ≤ 0) : False := by
  obtain ⟨r₀, hr₀, hS⟩ := lands_seat hN hL hp
  have hs₀ := hS r₀ hr₀ le_rfl
  have hc0 := hs₀.cont 0 (zero_mem_Kd hr₀)
  have h1 : ∀ᶠ z in 𝓝[Kd r₀] (0 : ℂ), (F (χ z)).im = 0 → χ z ∈ W := by
    have := hc0.tendsto
    rw [hs₀.zero] at this
    exact this.eventually hreal
  obtain ⟨ε, hε, h2⟩ := Metric.mem_nhdsWithin_iff.1 h1
  set r := min (ε / 2) r₀ with hr
  have hr0 : 0 < r := lt_min (by linarith) hr₀
  have s := hS r hr0 (min_le_right _ _)
  have h3 : ∀ z ∈ Kd r, (F (χ z)).im = 0 → χ z ∈ W := fun z hz => h2 ⟨mem_ball_zero_iff.2
    ((hz.1.trans (min_le_left _ _)).trans_lt (by linarith)), hz.1.trans (min_le_right _ _), hz.2⟩
  set V := ball (0 : ℂ) r ∩ {z : ℂ | 0 < z.im} with hV
  have hVK : V ⊆ Kd r := fun z hz => ⟨(mem_ball_zero_iff.1 hz.1).le, le_of_lt hz.2⟩
  have hσ : σ ≠ 0 := by
    obtain ⟨v, hv⟩ := before.exists
    rintro rfl; simp at hv
  have hgc : ContinuousOn (fun z => σ * (F (χ z)).im) (Kd r) :=
    continuousOn_const.mul (Complex.continuous_im.comp_continuousOn (hF.comp_continuousOn s.cont))
  have hne : ∀ z ∈ Kd r, 0 < z.im → σ * (F (χ z)).im ≠ 0 := fun z hz hi h0 =>
    cell_off (s.cell z hz hi) (h3 z hz ((mul_eq_zero.1 h0).resolve_left hσ))
  -- a point with the sign of the past
  obtain ⟨x, hx⟩ := s.past
  obtain ⟨v, hv, hx1, -, hx2⟩ := (before.and_eventually hx).exists
  have hxK := Seat.real_mem hx1
  have hcl : (x v : ℂ) ∈ closure V := Kd_subset_closure hr0 hxK
  obtain ⟨z₀, hz₀, hz₀V⟩ : ∃ z₀, 0 < σ * (F (χ z₀)).im ∧ z₀ ∈ V := by
    have h4 : ContinuousWithinAt (fun z => σ * (F (χ z)).im) V (x v) := (hgc _ hxK).mono hVK
    have := mem_closure_iff_nhdsWithin_neBot.1 hcl
    have h5 := h4.tendsto.eventually (lt_mem_nhds (show 0 < σ * (F (χ (x v))).im by rw [hx2]; exact hv))
    exact (h5.and eventually_mem_nhdsWithin).exists
  have hall : ∀ z ∈ Kd r, 0 < z.im → 0 < σ * (F (χ z)).im := by
    have hU : IsPreconnected (Kd r ∩ {z : ℂ | 0 < z.im}) := by
      have h1 : Kd r ∩ {z : ℂ | 0 < z.im} = closedBall 0 r ∩ {z : ℂ | 0 < z.im} := by
        ext z
        simp only [Kd, mem_inter_iff, mem_closedBall_zero_iff, mem_setOf_eq]
        exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.le⟩, h.2⟩⟩
      rw [h1]
      exact ((convex_closedBall _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected
    intro z hz hi
    by_contra! hn
    obtain ⟨w, hw, he⟩ := (hU.image _ (hgc.mono inter_subset_left)).ordConnected.out
      ⟨z, ⟨hz, hi⟩, rfl⟩ ⟨z₀, ⟨hVK hz₀V, hz₀V.2⟩, rfl⟩ ⟨hn, hz₀.le⟩
    exact hne w hw.1 hw.2 he
  obtain ⟨y, hy⟩ := s.next
  obtain ⟨t, ht, ht2, hyK, hyt⟩ := (hL.enters.and_eventually (after.and hy)).exists
  have h5 := hall _ hyK (s.up hyK (hyt ▸ ht))
  rw [hyt] at h5
  exact absurd h5 (not_lt.2 ht2)

/-- **The orientation of a landing.** Near the contact the wall is the own past and points on the side `E` of the path.
Then the path does not land with the rest of the wall on the side `E` of the chart. -/
theorem not_lands_back (hN : N.valid) (hL : Lands D W u N E p τ χ) {f : Flattening} (hf : PairLift univ f.F f.L)
    {d : ℝ} (hS : Straight f.F p τ d) (hp : ContinuousOn p (Icc (τ - d) (τ + d))) (hpast : ∀ v ∈ Icc (τ - d) τ, p v ∈ W)
    (hW : ∀ d' ∈ Ioc 0 d, ∀ᶠ z in 𝓝 (p τ), z ∈ W → (∃ v ∈ Icc (τ - d') τ, p v = z) ∨ 0 ≤ E.sign * (f.F z).im) :
    False := by
  have hd := hS.pos
  have hpc : ContinuousAt p τ := hp.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  obtain ⟨r₀, hr₀, hseat⟩ := lands_seat hN hL hpc
  have s₀ := hseat r₀ hr₀ le_rfl
  obtain ⟨x, hx⟩ := s₀.past
  obtain ⟨l, hl, hx⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hx
  set δ := min d ((τ - l) / 2) with hδ
  have hδ0 : 0 < δ := lt_min hd (by linarith [show l < τ from hl])
  have hδd : δ ≤ d := min_le_left _ _
  have hδl : l < τ - δ := by linarith [min_le_right d ((τ - l) / 2), show l < τ from hl]
  have hS' := hS.shrink hδ0 hδd
  have hpc' : ContinuousOn p (Icc (τ - δ) (τ + δ)) := hp.mono (Icc_subset_Icc (by linarith) (by linarith))
  -- the good half-disc
  have h1 : ∀ᶠ z in 𝓝[Kd r₀] (0 : ℂ), ((f.F (χ z)).im = 0 → χ z ∈ p '' Icc (τ - δ) (τ + δ)) ∧
      (χ z ∈ W → (∃ v ∈ Icc (τ - δ) τ, p v = χ z) ∨ 0 ≤ E.sign * (f.F (χ z)).im) := by
    have := (s₀.cont 0 (zero_mem_Kd hr₀)).tendsto
    rw [s₀.zero] at this
    exact this.eventually ((hS'.on_arc hpc').and (hW δ ⟨hδ0, hδd⟩))
  obtain ⟨ε, hε, h2⟩ := Metric.mem_nhdsWithin_iff.1 h1
  set r := min (ε / 2) r₀ with hr
  have hr0 : 0 < r := lt_min (by linarith) hr₀
  have s := hseat r hr0 (min_le_right _ _)
  have h3 : ∀ z ∈ Kd r, _ := fun z hz => h2 ⟨mem_ball_zero_iff.2
    ((hz.1.trans (min_le_left _ _)).trans_lt (by linarith)), hz.1.trans (min_le_right _ _), hz.2⟩
  -- the lift of the chart followed by the flattening
  obtain ⟨ℓ, hℓ⟩ := N29_5Fin.exists_pairLift (g := χ) (W := ball (0 : ℂ) r ∩ {z : ℂ | 0 < z.im}) (T := Kd r)
    ((convex_ball _ _).inter (convex_halfSpace_im_gt 0))
    (isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_im))
    ⟨((r / 2 : ℝ) : ℂ) * Complex.I, by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith, by
      show 0 < (((r / 2 : ℝ) : ℂ) * Complex.I).im
      rw [Complex.im_ofReal_mul, Complex.I_im, mul_one]; linarith⟩
    (fun z hz => ⟨(mem_ball_zero_iff.1 hz.1).le, le_of_lt hz.2⟩) (Kd_subset_closure hr0)
    (hL.holo.mono fun z hz => hz.2) s.cont s.inj
  have hG := pairLift_comp hℓ s.cont hf (mapsTo_univ _ _)
  have hF0 : f.F (p τ) = 0 := hS.zero
  -- real values which are not positive belong to the past
  have key : ∀ z ∈ Kd r, (f.F (χ z)).im = 0 → (f.F (χ z)).re ≤ 0 → ∃ v ∈ Icc (τ - δ) τ, p v = χ z := by
    intro z hz hi hre
    obtain ⟨v, hv, he⟩ := (h3 z hz).1 hi
    refine ⟨v, ⟨hv.1, ?_⟩, he⟩
    by_contra! hn
    obtain ⟨q, hq, hq2⟩ := hS'.forward hv hn
    rw [he] at hq2
    rw [hq2, Complex.ofReal_re] at hre
    linarith
  have hpastW : ∀ v ∈ Icc (τ - δ) τ, p v ∈ W := fun v hv => hpast v ⟨by linarith [hv.1], hv.2⟩
  -- the path after the contact, in the chart
  obtain ⟨y, hy⟩ := s.next
  obtain ⟨l', hl', hy⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hy
  set η := min δ ((l' - τ) / 2) with hη
  have hη0 : 0 < η := lt_min hδ0 (by linarith [show τ < l' from hl'])
  have hηl : τ + η < l' := by linarith [min_le_right δ ((l' - τ) / 2), show τ < l' from hl']
  have hηδ : η ≤ δ := min_le_left _ _
  let q : ℝ → ℂ := fun t => if t = 0 then 0 else y (τ + η * t)
  have hq : ∀ t ∈ Icc (0 : ℝ) 1, q t ∈ Kd r ∧ χ (q t) = p (τ + η * t) := by
    intro t ht
    by_cases h0 : t = 0
    · simp only [q, h0, ite_true, mul_zero, add_zero]
      exact ⟨zero_mem_Kd hr0, s.zero⟩
    · have ht0 : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm h0)
      simp only [q, h0, ite_false]
      exact hy ⟨by nlinarith, by nlinarith [ht.2]⟩
  have hin : MapsTo (fun t : ℝ => τ + η * t) (Icc 0 1) (Icc (τ - δ) (τ + δ)) := fun t ht =>
    ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  refine orient_side (G := f.F ∘ χ) (y := q) E hr0 hG (f.F.continuous.comp_continuousOn s.cont)
    (by show f.F (χ 0) = 0; rw [s.zero, hF0]) (fun z hz hzi hi => ?_) (fun t ht => ?_) ?_ (by simp [q])
    (fun t ht => (hq t ht).1) (fun t ht => ?_) ?_
  · by_contra! hn
    obtain ⟨v, hv, he⟩ := key z hz hi hn
    exact cell_off (s.cell z hz hzi) (he ▸ hpastW v hv)
  · have habs : |E.sign * t| ≤ r := by
      rw [abs_mul, abs_of_pos ht.1]
      have : |E.sign| = 1 := by cases E <;> simp [Side.sign]
      rw [this, one_mul]; exact ht.2
    have hK := Seat.real_mem habs
    have hno : ¬ ∃ v ∈ Icc (τ - δ) τ, p v = χ ((E.sign * t : ℝ) : ℂ) := by
      rintro ⟨v, hv, he⟩
      have hne : E.sign * t ≠ 0 := mul_ne_zero (by cases E <;> norm_num [Side.sign]) ht.1.ne'
      rcases hv.2.lt_or_eq with h4 | h4
      · obtain ⟨h5, h6, h7⟩ := hx ⟨hδl.trans_le hv.1, h4⟩
        have h8 := s₀.inj (Seat.real_mem h5)
          (Seat.real_mem (habs.trans (min_le_right _ _))) (h7.trans he)
        rw [Complex.ofReal_injective h8] at h6
        have h9 : E.opp.sign * E.sign = -1 := by cases E <;> norm_num [Side.sign, Side.opp]
        rw [← mul_assoc, h9] at h6
        linarith [ht.1]
      · rw [h4, ← s.zero] at he
        exact hne (by simpa using (s.inj (zero_mem_Kd hr0) hK he).symm)
    refine ⟨((h3 _ hK).2 (s.wall _ habs)).resolve_left hno, fun hi => ?_⟩
    by_contra! hn
    exact hno (key _ hK hi hn)
  · refine cont_lift (isCompact_Kd r) s.cont s.inj (fun t ht => (hq t ht).1) ?_
    exact (hpc'.comp (by fun_prop) hin).congr fun t ht => (hq t ht).2
  · obtain ⟨a, ha, he⟩ := hS'.forward (hin ⟨ht.1.le, ht.2⟩) (by nlinarith [ht.1])
    show (f.F (χ (q t))).im = 0 ∧ 0 < (f.F (χ (q t))).re
    rw [(hq t ⟨ht.1.le, ht.2⟩).2, he]
    exact ⟨Complex.ofReal_im _, by rwa [Complex.ofReal_re]⟩
  · have h4 : Tendsto (fun v => (v - τ) / η) (𝓝[>] τ) (𝓝[>] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Continuous fun v : ℝ => (v - τ) / η := by fun_prop
        have h5 := this.tendsto τ
        rw [sub_self, zero_div] at h5
        exact h5.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with v hv
        exact div_pos (sub_pos.2 hv) hη0
    refine h4.frequently ?_
    refine (hL.enters.and_eventually (Ioc_mem_nhdsGT (show τ < τ + η by linarith))).mono fun v hv => ?_
    have h5 : (v - τ) / η ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (by linarith [hv.2.1]) hη0.le,
      (div_le_one hη0).2 (by linarith [hv.2.2])⟩
    obtain ⟨h6, h7⟩ := hq _ h5
    rw [mul_div_cancel₀ _ hη0.ne', add_sub_cancel] at h7
    exact s.up h6 (h7 ▸ hv.1)

end IGBlueprint.Lib.N28_2P7

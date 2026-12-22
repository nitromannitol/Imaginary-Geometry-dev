import IGBlueprint.Lib.N15_4Fin
import IGBlueprint.Lib.N4_1Final
import IGBlueprint.Lib.N15_5FinNear

/-!
# Node 15.5: the line from an interior root does not see the far left weight

* `land_reweight_far`: `N5_4Fin.land_reweight` with an arbitrary positive margin;
* `cum_word`, `line_legal`, `line_law`: for the data of the word `(l;m)`, the word of the line from
  the root `x > 0` has the weights `(-2-m;m)` and the total left weight `l` beyond the distance `x`;
* **`line_transfer`**: if this line visits a compact set `E` inside the disk of radius `r` about `x`,
  `6 r ≤ x`, with positive probability, then so does the chord with the weights `(-2-m;m)` from `x`;
* **`chord_hits`**: hence the chord from `0` of any word `(l';m)` visits `E` with positive
  probability (node 15.4).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N15_5Fin

open IGBlueprint InteractingSLE IGBlueprint.Lib.N5_4Fin IGBlueprint.Lib.N15_4Fin
open IGBlueprint.Lib.N5_2Fin

variable {k : ℝ} {w : Word}

/-- **Landings survive a change of the weights of far marks**, with any positive margin `δ`. -/
theorem land_reweight_far (hk : ordinary k) (hw : w.ready) {v : Word}
    (hv : v.ready) (hl : w.left.length = v.left.length) (hr : w.right.length = v.right.length)
    (hxL : ∀ i, v.xL (Fin.cast hl i) = w.xL i) (hxR : ∀ i, v.xR (Fin.cast hr i) = w.xR i)
    {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ)
    (hfL : ∀ i, v.ρL (Fin.cast hl i) ≠ w.ρL i → w.xL i ≤ -(5 * R + δ))
    (hfR : ∀ i, v.ρR (Fin.cast hr i) ≠ w.ρR i → 5 * R + δ ≤ w.xR i) {J : Set ℝ}
    {F : Set ℂ} (hJ : IsCompact J) (hJne : J.Nonempty) (hJ0 : (0 : ℝ) ∉ J) (hF : IsCompact F)
    (hFR : F ⊆ closedBall 0 R) (hpos : 0 < chordal k w (Land J F)) :
    0 < chordal k v (Land J F) := by
  obtain ⟨Ω, mΩ, P, X, η, S⟩ := exists_sample hk.1 hw.1
  obtain ⟨Q, X', η', hPQ, S', hag⟩ := S.reweight hk.1 hw hv.1 hl hr hxL hxR
    (fun i hi => by have := hfL i hi; linarith) (fun i hi => by have := hfR i hi; linarith)
    hδ (R ^ 2).toNNReal
  rw [S.chordal_land hk hw hJ hJne hJ0 hF] at hpos
  rw [S'.chordal_land hk hv hJ hJne hJ0 hF]
  refine pos_iff_ne_zero.2 fun h0 => hpos.ne' ?_
  have h1 := hPQ h0
  refine measure_mono_null_ae ?_ h1
  filter_upwards [S.ae_path, hag, hPQ.ae_le S'.ae_path] with ω hω hagω hω' hland
  obtain ⟨hg, hW0, b, hp⟩ := hω
  obtain ⟨hg', hW0', -⟩ := hω'
  obtain ⟨s₀, hs₀, hx, hF₀⟩ := hland
  have hWc := (S.cont ω).1
  have hWc' := (S'.cont ω).1
  have hball : ∀ s ≤ s₀, η ω s ∈ closedBall (0 : ℂ) R := fun s hs => hFR (hF₀ s hs)
  have hW5 : ∀ t < s₀, |(X ω).W t| ≤ 5 * R := fun t ht =>
    abs_W_le_of_trace (a := ⟨X ω, η ω⟩) hg hWc hW0
      (lt_of_lt_of_le (by exact_mod_cast ht) hs₀) hR fun s hs => hball s (hs.trans ht.le)
  have ht2 : ∀ t < s₀, (t : ℝ) ≤ R ^ 2 := fun t ht => by
    have := time_le_of_trace (a := ⟨X ω, η ω⟩) hg hWc hW0
      (lt_of_lt_of_le (by exact_mod_cast ht) hs₀) hR fun s hs => hball s (hs.trans ht.le)
    linarith [t.coe_nonneg]
  have hT : s₀ ≤ (R ^ 2).toNNReal := by
    by_contra hlt
    obtain ⟨t, h2, h3⟩ := exists_between (not_le.1 hlt)
    exact absurd (ht2 t h3) (not_le.2 (Real.toNNReal_lt_iff_lt_coe (sq_nonneg R) |>.1 h2))
  have hpu := hp.isSLEPathUpTo (le_refl (X ω).life)
  obtain ⟨hl', hW'⟩ := hagω s₀ hT hs₀ fun t ht => by
    have htl : (t : ℝ≥0∞) < (X ω).life := lt_of_lt_of_le (by exact_mod_cast ht) hs₀
    have hWt := abs_le.1 (hW5 t ht)
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · have h2 : (X ω).left w i t ≤ w.xL i := LocalExt.vL_le_of_lt hpu i htl
      have h3 := hfL i hi
      exact le_trans (by linarith) (le_abs_self _)
    · have h2 : w.xR i ≤ (X ω).right w i t := LocalExt.le_vR_of_lt hpu i htl
      have h3 := hfR i hi
      rw [abs_sub_comm]
      exact le_trans (by linarith) (le_abs_self _)
  have he := eta_congr (a := ⟨X' ω, η' ω⟩) (b := ⟨X ω, η ω⟩) hg' hWc' hW0' hg hWc hW0 hl' hs₀ hW'
  refine ⟨s₀, hl', ?_, fun s hs => ?_⟩
  · obtain ⟨x, hxJ, hxe⟩ := hx
    exact ⟨x, hxJ, (he s₀ le_rfl).trans hxe⟩
  · show η' ω s ∈ F
    rw [show η' ω s = η ω s from he s hs]
    exact hF₀ s hs

/-! ### The word of the line from an interior root -/

theorem heights_adjacent (k l m : ℝ) {y : ℝ} (hy : y ≠ 0) :
    (Word.adjacent l m).heights k y = if y < 0 then -lam k * (1 + l) else lam k * (1 + m) := by
  rw [N14_1.heights_of_unmarked_cum (N3_2.ordered_adj l m) k fun h => hy (by
    simpa using adjacent_marks' l m h)]
  rw [N3_2.cum_adjacent_side l m .left (abs_nonneg y),
    N3_2.cum_adjacent_side l m .right (abs_nonneg y)]
  simp only [neg_mul]
  rfl
where
  adjacent_marks' (l q : ℝ) : (Word.adjacent l q).marks ⊆ {0} := by
    rintro x (rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩)
    · rfl
    · change Fin 1 at i
      rw [Subsingleton.elim i 0]
      rfl
    · change Fin 1 at i
      rw [Subsingleton.elim i 0]
      rfl

section Root

variable {l m x : ℝ}

theorem line_cum (hk : 0 < k) (hx : 0 < x) (s : Side) {r : ℝ} (hr : 0 ≤ r) :
    ((N7_1H.stepsOf k (Word.adjacent l m)).word k x 0).cum s r =
      (twoStep x (-2 - m) m (l + 2 + m) 0).cum s r := by
  have hb := N7_1H.stepsOf_valid k (Word.adjacent l m)
  have hlam := N4_3.lam_pos hk
  have hval : ∀ y : ℝ, y ≠ 0 → (N7_1H.stepsOf k (Word.adjacent l m)).value y =
      if y < 0 then -lam k * (1 + l) else lam k * (1 + m) := fun y hy => heights_adjacent k l m hy
  cases s
  · rw [twoStep_cum_left hx hr]
    have h := cum_left_lim hk hb x 0 hr
    rw [zero_mul, add_zero] at h
    split_ifs with hrx
    · rw [limL_eq (c := -lam k * (1 + l)) (by
        filter_upwards [self_mem_nhdsWithin] with z hz
        have hz' : z < 0 := lt_of_lt_of_le hz (by linarith)
        rw [hval z hz'.ne, ite_eq_left hz'])] at h
      have := mul_left_cancel₀ (neg_ne_zero.2 hlam.ne') h
      linarith
    · push Not at hrx
      rw [limL_eq (c := lam k * (1 + m)) (by
        filter_upwards [Ioo_mem_nhdsLT (show 0 < -r + x by linarith)] with z hz
        rw [hval z hz.1.ne', ite_eq_right (not_lt.2 hz.1.le)])] at h
      have h2 : -lam k * (1 + ((N7_1H.stepsOf k (Word.adjacent l m)).word k x 0).cum .left r) =
          -lam k * (1 + (-2 - m)) := by rw [h]; ring
      have := mul_left_cancel₀ (neg_ne_zero.2 hlam.ne') h2
      linarith
  · rw [twoStep_cum_right hx hr]
    have h := cum_right_lim hk hb x 0 hr
    rw [zero_mul, add_zero, limR_eq (c := lam k * (1 + m)) (by
      filter_upwards [self_mem_nhdsWithin] with z hz
      have hz' : 0 < z := lt_of_le_of_lt (by linarith) (show r + x < z from hz)
      rw [hval z hz'.ne', ite_eq_right (not_lt.2 hz'.le)])] at h
    have := mul_left_cancel₀ hlam.ne' h
    simp only [ite_self]
    linarith

theorem far_legal (hx : 0 < x) (hl : -2 < l) (hm : m ∈ Ioo (-2 : ℝ) 0) :
    (twoStep x (-2 - m) m (l + 2 + m) 0).legal :=
  twoStep_legal hx (by linarith [hm.2]) hm.1 (by linarith) (by linarith [hm.1])

theorem line_legal (hk : 0 < k) (hx : 0 < x) (hl : -2 < l) (hm : m ∈ Ioo (-2 : ℝ) 0) :
    ((N7_1H.stepsOf k (Word.adjacent l m)).word k x 0).legal :=
  ⟨N5_2.word_ordered _ _ _ _, fun s r hr => by
    rw [line_cum hk hx s hr]; exact (far_legal hx hl hm).2 s r hr⟩

theorem line_law (hk : 0 < k) (hx : 0 < x) :
    chordal k ((N7_1H.stepsOf k (Word.adjacent l m)).word k x 0) =
      chordal k (twoStep x (-2 - m) m (l + 2 + m) 0) :=
  N14_1.chordal_eq_of_cum hk (N5_2.word_ordered _ _ _ _) (twoStep_ordered hx)
    fun s _ hr => line_cum hk hx s hr

end Root

/-! ### Visits read from the root -/

theorem hits_iff_land {E : Set ℝ} {x r : ℝ} {d : Curve} :
    hitsWithin E (closedBall (x : ℂ) r) (d.map (translate (x : ℂ))) ↔
      d ∈ Land ((fun e => e - x) '' E) (closedBall 0 r) := by
  have hF : ContinuousOn (translate (x : ℂ) ∘ d.run) unitInterval :=
    (N5_2.continuous_translate _).comp_continuousOn (N5_2Fin.continuousOn_run d)
  have back : ∀ (q : Sph) (z : ℂ), translate (x : ℂ) q = pt z → q = pt (z - x) := by
    intro q z hq
    induction q using OnePoint.rec with
    | infty => exact absurd hq.symm (OnePoint.coe_ne_infty z)
    | coe z' =>
      have h1 : z' + (x : ℂ) = z := OnePoint.coe_injective hq
      show pt z' = _
      rw [← h1, add_sub_cancel_right]
  rw [mem_land_run]
  constructor
  · rintro ⟨t, ht, ⟨e, he, hte⟩, hsub⟩
    obtain ⟨s, hs, hse, hsu⟩ := (fol_run hF).2 t ht
    refine ⟨⟨s, hs⟩, ⟨e - x, ⟨e, he, rfl⟩, ?_⟩, fun u hu => ?_⟩
    · have := back _ (e : ℂ) (hse.trans hte.symm)
      show pt ((e - x : ℝ) : ℂ) = d.run s
      rw [this]
      push_cast
      rfl
    · obtain ⟨u', hu', hue⟩ := hsu u ⟨u.2.1, hu⟩
      obtain ⟨z, hz, hze⟩ := hsub (mem_image_of_mem _ hu')
      refine ⟨z - x, ?_, (back _ z (hue.trans hze.symm)).symm⟩
      rw [mem_closedBall_zero_iff, ← dist_eq_norm]
      exact hz
  · rintro ⟨s, ⟨_, ⟨e, he, rfl⟩, hse⟩, hsub⟩
    obtain ⟨t, ht, hte, htu⟩ := (fol_run hF).1 s s.2
    refine ⟨t, ht, ⟨e, he, ?_⟩, ?_⟩
    · show _ = (Curve.ofFun (translate (x : ℂ) ∘ d.run)).run t
      rw [hte]
      show _ = translate (x : ℂ) (d.run s)
      rw [← hse]
      show pt (e : ℂ) = pt (((e - x : ℝ) : ℂ) + (x : ℂ))
      congr 1
      push_cast
      ring
    · rintro _ ⟨u, hu, rfl⟩
      obtain ⟨u', hu', hue⟩ := htu u hu
      obtain ⟨z, hz, hze⟩ := hsub ⟨u', hu'.1, hu'.2.trans s.2.2⟩ hu'.2
      refine ⟨z + x, ?_, ?_⟩
      · rw [mem_closedBall, dist_eq_norm, add_sub_cancel_right]
        exact mem_closedBall_zero_iff.1 hz
      · show _ = (Curve.ofFun (translate (x : ℂ) ∘ d.run)).run u
        rw [hue]
        show _ = translate (x : ℂ) (d.run u')
        rw [← hze]
        rfl

/-- **The chord from `0` with any legal left weight visits `E`.** -/
theorem chord_hits (hk : flowing k) {l l' m x r : ℝ} (hl : -2 < l) (hl' : -2 < l')
    (hm : m ∈ Ioo (-2 : ℝ) 0) (hr : 0 < r) (hrx : 6 * r ≤ x) {E : Set ℝ} (hE : IsCompact E)
    (hEx : E ⊆ Ioo x (x + r))
    (h : 0 < chordal k ((N7_1H.stepsOf k (Word.adjacent l m)).word k x 0)
      {d | hitsWithin E (closedBall (x : ℂ) r) (d.map (translate (x : ℂ)))}) :
    0 < adjLaw k l' m {c | ∃ t ∈ unitInterval, c.run t ∈ realPt '' E} := by
  have hk0 := hk.1
  have hlam := N4_3.lam_pos hk0
  have hx : 0 < x := by linarith
  simp only [hits_iff_land, ofPred_mem_eq] at h
  rw [line_law hk0 hx] at h
  have hne : E.Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty] at hn
    refine h.ne' (measure_mono_null (t := ∅) ?_ measure_empty)
    rintro c ⟨t, ht, -⟩
    rw [hn, image_empty, image_empty] at ht
    exact ht
  have h0 : (twoStep x (-2 - m) m 0 0).legal :=
    twoStep_legal hx (by linarith [hm.2]) hm.1 (by linarith [hm.2]) (by linarith [hm.1])
  have h1 : 0 < adjLaw k (-2 - m) m (Land ((fun e => e - x) '' E) (closedBall 0 r)) := by
    rw [adjLaw_eq hk0 hx]
    refine land_reweight_far (δ := r) ⟨hk0, hk.2.le⟩ (N5_2.ready_of_legal (far_legal hx hl hm))
      (N5_2.ready_of_legal h0) rfl rfl (fun i => ?_) (fun i => ?_) hr hr (fun i hi => ?_)
      (fun i hi => ?_) (hE.image (continuous_id.sub continuous_const)) (hne.image _) ?_
      (isCompact_closedBall 0 r) Subset.rfl h
    · change Fin 2 at i
      fin_cases i <;> rfl
    · change Fin 2 at i
      fin_cases i <;> rfl
    · change Fin 2 at i
      fin_cases i
      · exact absurd rfl hi
      · show -x ≤ _
        linarith
    · change Fin 2 at i
      fin_cases i
      · exact absurd rfl hi
      · exact absurd rfl hi
    · rintro ⟨e, he, h2⟩
      have h3 : e - x = 0 := h2
      linarith [(hEx he).1]
  have hhit : 0 < inChart (translate x) (adjLaw k (-((m + 2) * lam k) / lam k)
      ((m + 2) * lam k / lam k - 2)) {c | hitsWithin E (closedBall (x : ℂ) r) c} := by
    rw [show -((m + 2) * lam k) / lam k = -2 - m by field_simp; ring,
      show (m + 2) * lam k / lam k - 2 = m by field_simp; ring]
    refine lt_of_lt_of_le ?_ (Measure.le_map_apply
      (N61_1.measurable_cmap (N5_2.continuous_translate (x : ℂ))).aemeasurable _)
    refine h1.trans_le (measure_mono fun d hd => ?_)
    exact hits_iff_land.2 hd
  have h4 := n15_4_of N4_1Final.n4_1 k ((m + 2) * lam k) x r hk hx hr (Word.adjacent l' m)
    (N7_1.legal_adj hl' hm.1) ⟨mul_pos (by linarith [hm.1]) hlam, by nlinarith [hm.2]⟩
    (disjoint_left.2 fun y hy hy' => by
      have : y = 0 := by
        rcases hy' with h | h
        · exact h
        · simpa using heights_adjacent.adjacent_marks' l' m h
      linarith [hy.1])
    (fun y hy => by
      have : 0 < y := by linarith [hy.1]
      rw [heights_adjacent k l' m this.ne', ite_eq_right (not_lt.2 this.le)]
      ring) E hE hEx hhit (r + 1) (by linarith)
  exact h4.trans_le (measure_mono fun c ⟨t, ht, h, _⟩ => ⟨t, ht, h⟩)

end IGBlueprint.Lib.N15_5Fin

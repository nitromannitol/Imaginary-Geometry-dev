import IGBlueprint.Lib.N8_4FinOne
import IGBlueprint.Lib.N8_4FinSmall
import IGBlueprint.Lib.N8_4FinUp

/-!
# Node 8.4: the state after the first piece

`fst_ur`: after a small first piece, the state of the pass along the wall with changed bottom displacement
is related to the initial state of the pass along the wall itself.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N8_4Fin

open IGBlueprint IGBlueprint.Lib.N8_1Fin
open IGBlueprint.Lib.N7_3Fin (Stop Fit sign_ne realPt_mem passWord_heights passWord_ordered pushed)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

variable {k : ℝ} {s : Side} {u : Wall}

theorem heights_off (k : ℝ) (s : Side) {v : Wall} (hv : v.valid) : ∃ S : Set ℝ, S.Finite ∧ ∀ z ∉ S,
    (0 < s.sign * z → (passWord k s v).heights k z = s.sign * lam k * (v.val (s.sign * z) - 1)) ∧
      (s.sign * z < 0 → (passWord k s v).heights k z = -(s.sign * lam k * (1 + avoid k))) := by
  refine ⟨insert 0 ((v.steps.map Prod.fst).toFinset ∪ (v.steps.map fun m => -m.1).toFinset : Set ℝ),
    (Set.Finite.union (Finset.finite_toSet _) (Finset.finite_toSet _)).insert 0, fun y hy => ?_⟩
  rw [mem_insert_iff, mem_union, not_or, not_or] at hy
  obtain ⟨hy0, hy1, hy2⟩ := hy
  have h := passWord_heights (k := k) (s := s) hv hy0 fun m hm e => by
    rcases abs_choice y with h | h
    · refine hy1 (Finset.mem_coe.2 (List.mem_toFinset.2 (List.mem_map.2 ⟨m, hm, ?_⟩)))
      rw [e, h]
    · refine hy2 (Finset.mem_coe.2 (List.mem_toFinset.2 (List.mem_map.2 ⟨m, hm, ?_⟩)))
      rw [e, h, neg_neg]
  refine ⟨fun h1 => ?_, h.2⟩
  rw [h.1 h1, abs_of_side h1.le]

/-- **The first piece leads near the initial state.** -/
theorem fst_ur (hk : ordinary k) (hu : u.valid) (hβ : u.bottom < 0) {a : Stage}
    (ha : Fit s (tw k s u.bottom 1) a) (hl : a.life ≠ ⊤) {d : ℕ → ℝ≥0} (hd0 : ∀ j, 0 < d j)
    (hd : Tendsto (fun j => (d j : ℝ)) atTop (𝓝 0)) (hdm : ∀ j, ∀ m ∈ u.steps, (d j : ℝ) < m.1)
    {b : ℕ → Stage} (hb : ∀ j, Fit s (passWord k s (u.changeBottom (d j))) (b j))
    (hs : ∀ j, Scaled (d j) a (b j)) (hp : ∀ j, (b j).path = a.path.map (dilation (d j))) :
    Ur k s u.bottom (fun j => actS (ini k s (u.changeBottom (d j))) (b j)) (ini k s u) := by
  obtain ⟨xa, Sa, -, -⟩ := ha.stop_at (lt_top_iff_ne_top.2 hl)
  obtain ⟨A, hA⟩ := ax_of_stop Sa
  have hlb := fun j => scaled_life hl (hs j)
  choose xb Sb wb ob using fun j => (hb j).stop_at (lt_top_iff_ne_top.2 (hlb j))
  have hB := fun j => ax_stage ha hl (hb j) (hd0 j) (hs j) (hp j) hA
  have hd0' : ∀ j, (0 : ℝ) < d j := fun j => NNReal.coe_pos.2 (hd0 j)
  have hv := fun j => cb_valid hu (hd0' j) (hdm j)
  have hw := tw_ready hk s hβ one_pos
  -- the landing point
  have hxa : 1 ≤ s.sign * xa := by
    by_contra h
    have h1 := cum_land hk hw.1 ha hl hA
    rw [(tw_cum (k := k) (β := u.bottom) s one_pos hA.pos.le).1 (not_le.1 h)] at h1
    linarith
  set T : ℕ → ℝ ≃o ℝ := fun j => (dl A (d j) (hd0 j)).symm with hT
  have hAT : ∀ j z, dl A (d j) (hd0 j) (T j z) = z := fun j z => OrderIso.apply_symm_apply _ _
  have hdx : ∀ j, (d j : ℝ) ≤ s.sign * dl A (d j) (hd0 j) 0 := fun j => by
    rw [(hB j).zero]
    have := mul_le_mul_of_nonneg_left hxa (hd0' j).le
    linarith
  -- the position of the images
  have hpos : ∀ j z, 0 < s.sign * T j z → d j < s.sign * z := fun j z h => by
    refine lt_of_le_of_lt (hdx j) ?_
    have h1 := (sign_mv (T := dl A (d j) (hd0 j)) s (T j z) 0).not.2 (by rw [mul_zero]; exact not_le.2 h)
    rw [hAT, not_le] at h1
    exact h1
  have hneg : ∀ j z, s.sign * T j 0 ≤ s.sign * T j z ↔ 0 ≤ s.sign * z := fun j z => by
    rw [sign_mv, mul_zero]
  have hT0 : ∀ j, s.sign * T j 0 < 0 := fun j => by
    by_contra h
    have h1 := (sign_mv (T := dl A (d j) (hd0 j)) s 0 (T j 0)).2 (by rw [mul_zero]; exact not_lt.1 h)
    rw [hAT, mul_zero] at h1
    linarith [hdx j, hd0' j]
  -- the charts
  have hec : ∀ j, EqOn (ch (actS (ini k s (u.changeBottom (d j))) (b j)))
      ((b j).zipChart (b j).life.toNNReal) (closure half) := fun j p hp' => by
    refine (ch_bk (comp_cont (ch_cont (ini k s (u.changeBottom (d j)))) (Sb j).emb) _ _ hp').trans ?_
    exact ch_ini _ ((Sb j).emb.maps hp')
  have hsc := fun j => scale (hd0 j) (hs j) Sa (Sb j)
  obtain ⟨X₀, hX0, hX⟩ := exists_low u.steps ((N7_3Fin.valid_iff u).1 hu).2
  have hur : ¬ (passWord k s u).ready := fun h => by linarith [(pw_ready hk s hu).1 h]
  refine ⟨T, fun j => {r | s.sign * T j 0 ≤ s.sign * r ∧ s.sign * r ≤ s.sign * 0}, 0, fun _ => 0,
    { past := ?_
      chart := ?_
      lim := fun y => small_lim Sa.cut hA hd0 hd y
      cl := fun j => (isClosed_le continuous_const (continuous_const.mul continuous_id)).inter
        (isClosed_le (continuous_const.mul continuous_id) continuous_const)
      hts := .of_forall fun j => ?_
      sts := .of_forall fun j z hz => ?_
      rd := .of_forall fun j => iff_of_false ((hb j).dies (lt_top_iff_ne_top.2 (hlb j))).thr hur
      ze := fun h => absurd h hur
      av := fun p => .of_forall fun j r hr h => ?_ },
    { yo := by simp
      hy := ch_ini u (realPt_mem 0)
      hyT := .of_forall fun j => ?_
      nl := tendsto_const_nhds
      nT := .of_forall fun j => ⟨by rw [mul_zero]; exact hT0 j, by simp⟩
      In := .of_forall fun j => rfl
      near := ?_
      nz := fun h => absurd h hur }⟩
  · -- the past
    have h1 : ∀ j, ((b j).path.map (N3_2.fillChart (bk id))) = (b j).path := fun j => by
      rw [N17_2Chart.map_congr (Sb j).walk.sub (fill_bk continuousOn_id), N1_1.map_id]
    have h2 : Tendsto (fun j => (b j).path) atTop (𝓝 (Curve.const (pt 0))) := by
      refine tendsto_const fun ε hε => ?_
      obtain ⟨δ, hδ, h3⟩ := Metric.eventually_nhds_iff.1
        ((OnePoint.continuous_coe.tendsto (0 : ℂ)).eventually (Metric.ball_mem_nhds _ hε))
      obtain ⟨M, hM⟩ := Sa.cut.cpt.isBounded.exists_norm_le
      have h4 : Tendsto (fun j => (d j : ℝ) * |M|) atTop (𝓝 0) := by simpa using hd.mul_const |M|
      filter_upwards [h4.eventually (gt_mem_nhds hδ)] with j hj p hp'
      rw [hp j, N7_1C.trace_map _ (N61_1.continuous_dilation (hd0' j).ne'), Sa.tr] at hp'
      obtain ⟨-, ⟨z, hz, rfl⟩, rfl⟩ := hp'
      have e : dilation (d j) (pt z) = pt ((d j : ℂ) * z) := by
        rw [N17_2Chart.dilation_eq]
        show pt _ = pt _
        push_cast
        rw [add_zero]
      rw [e]
      refine h3 ?_
      rw [dist_zero_right, norm_mul]
      refine lt_of_le_of_lt ?_ hj
      have h5 : ‖(d j : ℂ)‖ = d j := by
        rw [show (d j : ℂ) = ((d j : ℝ) : ℂ) from rfl, Complex.norm_real, Real.norm_of_nonneg (hd0' j).le]
      rw [h5]
      exact mul_le_mul_of_nonneg_left ((hM z hz).trans (le_abs_self M)) (hd0' j).le
    have h3 := tendsto_join (tendsto_const_nhds (x := Curve.const (pt 0)) (f := atTop)) h2
      (fun j => (const_ends (pt 0)).2.trans (Sb j).walk.start.symm)
      ((const_ends (pt 0)).2.trans (const_ends (pt 0)).1.symm)
    have h4 : (Curve.const (pt 0)).join (Curve.const (pt 0)) = Curve.const (pt 0) := by
      have := join_const (Curve.const (pt 0))
      rwa [(const_ends (pt 0)).2] at this
    rw [h4] at h3
    refine h3.congr fun j => ?_
    show _ = (Curve.const (pt 0)).join ((b j).path.map (N3_2.fillChart (bk id)))
    rw [h1 j]
  · exact (cc_small Sa.cut Sa.inf hd0' hd).congr (.of_forall fun j p hp' => (hec j hp').trans (hsc j hp'))
      (ch_ini u)
  · -- the heights
    obtain ⟨S, hS, h1⟩ := heights_ax (Sb j) (by
      have h := hB j
      rw [show (d j : ℝ) * xa = xb j from N7_3Fin.realPt_inj (by
        have h2 := (hB j).real 0 (.inl (by simp))
        rw [show realPt 0 = pt 0 from rfl, (Sb j).zero, (hB j).zero] at h2
        exact h2.symm)] at h
      exact h) k (passWord_ordered (s := s) (k := k) (hv j))
    obtain ⟨S1, hS1, h2⟩ := heights_off k s hu
    obtain ⟨S2, hS2, h3⟩ := heights_off k s (hv j)
    refine ⟨T j ⁻¹' S ∪ (S1 ∪ (S2 ∪ {0})), (hS.preimage (T j).injective.injOn).union
      (hS1.union (hS2.union (finite_singleton 0))), fun z hz => ?_⟩
    simp only [mem_union, mem_preimage, mem_singleton_iff, not_or] at hz
    obtain ⟨g1, g2, g3, g4⟩ := hz
    obtain ⟨h4, h5⟩ := h1 _ g1
    rw [hAT] at h4 h5
    have hword : (actS (ini k s (u.changeBottom (d j))) (b j)).2.1 =
      pushed (passWord k s (u.changeBottom (d j))) (b j).toDrive.realDriver (b j).life.toNNReal := wb j
    show ((T j z ∈ {r | s.sign * T j 0 ≤ s.sign * r ∧ s.sign * r ≤ s.sign * 0}) → _) ∧ _
    rw [hword]
    constructor
    · rintro ⟨h6, h7⟩
      rw [mul_zero] at h7
      exact h5 h7 ((hneg j z).1 h6)
    · intro h6
      by_cases h7 : s.sign * T j z ≤ 0
      · have h8 : s.sign * z < 0 := not_le.1 fun h => h6 ⟨(hneg j z).2 h, by rw [mul_zero]; exact h7⟩
        rw [h4 (.inr h8), (h3 z g3).2 h8]
        exact ((h2 z g2).2 h8).symm
      · have h8 := hpos j z (not_le.1 h7)
        have h9 := (hd0' j).trans h8
        rw [h4 (.inl (not_le.1 h7)), (h3 z g3).1 h9, (cb_val (hdm j) _).2 h8.le]
        exact ((h2 z g2).1 h9).symm
  · -- the sites
    have hword : (actS (ini k s (u.changeBottom (d j))) (b j)).2.1 =
      pushed (passWord k s (u.changeBottom (d j))) (b j).toDrive.realDriver (b j).life.toNNReal := wb j
    have hBj : Ax s ((b j).zipChart (b j).life.toNNReal) (xb j) (b j).path (dl A (d j) (hd0 j)) := by
      have h := hB j
      rw [show (d j : ℝ) * xa = xb j from N7_3Fin.realPt_inj (by
        have h2 := (hB j).real 0 (.inl (by simp))
        rw [show realPt 0 = pt 0 from rfl, (Sb j).zero, (hB j).zero] at h2
        exact h2.symm)] at h
      exact h
    rw [hword, sit_ax (Sb j) hBj, hAT, pass_sit (hv j)]
    show _ ↔ z ∈ sit s (passWord k s u)
    rw [pass_sit hu]
    constructor
    · rintro ⟨h1, m, hm, rfl⟩
      rcases List.mem_cons.1 hm with rfl | hm
      · have := hpos j _ h1
        rw [ss] at this
        exact absurd this (lt_irrefl _)
      · exact ⟨m, hm, rfl⟩
    · rintro ⟨m, hm, rfl⟩
      refine ⟨not_le.1 fun h => hz ⟨(hneg j _).2 ?_, by rw [mul_zero]; exact h⟩, m, List.mem_cons_of_mem _ hm, rfl⟩
      rw [ss]
      exact (((N7_3Fin.valid_iff u).1 hu).2 m hm).le
  · have := hr.2
    rw [mul_zero] at this
    linarith
  · refine (hec j (realPt_mem _)).trans ?_
    rw [(hB j).real _ (.inr (by rw [hAT, mul_zero])), hAT]
    rfl
  · obtain ⟨S, hS, h1⟩ := heights_off k s hu
    have h5 : ((fun r : ℝ => s.sign * r) ⁻¹' S).Finite :=
      hS.preimage fun a _ b _ e => mul_left_cancel₀ (sign_ne s) e
    rw [mul_zero]
    filter_upwards [(off_finite h5 0).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hX0)] with r h2 h3 h4
    have h6 := (h1 _ (h2 (ne_of_gt h3))).1 (by rw [ss]; exact h3)
    rw [ss, val_low_part hX h4] at h6
    exact h6

end IGBlueprint.Lib.N8_4Fin

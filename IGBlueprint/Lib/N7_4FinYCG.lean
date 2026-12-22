import IGBlueprint.Lib.N7_4FinYCF

/-!
# Node 7.4: the region beyond the second line, before and after a cut

`pushed_aeq`: the heights at a time depend on the heights at the start only. `cut_region`: the region beyond
the second line, seen after a cut, is the region beyond its rest, up to a dilation, with the same heights.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N7_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N7_3Fin (Drv Emb Fit loc pushed locs realPt_inj realPt_mem sign_ne sign_opp sign_sq)
open IGBlueprint.Lib.N6_4Fin (Al img)
open IGBlueprint.Lib.N8_4Fin (ss)
open IGBlueprint.Lib.N17_2Chart (aff)
open IGBlueprint.Lib.N8_2Fin (Pre Cuts)

variable {k : ℝ} {s : Side} {w : Word} {e : ℝ} {v u : Word} {a d : Stage} {T : ℝ≥0} {W : ℝ → ℝ} {t : ℝ}

theorem side_ex {y : ℝ} (h : y ≠ 0) : ∃ d : Side, 0 < d.sign * y := by
  rcases lt_or_gt_of_ne h with h | h
  · exact ⟨.left, by simp only [Side.sign]; linarith⟩
  · exact ⟨.right, by simp only [Side.sign]; linarith⟩

/-- **The heights at a time depend on the heights at the start only.** -/
theorem pushed_aeq (h : Drv W t) (hv : v.ordered) (hu : u.ordered) (he : Aeq (v.heights k) (u.heights k)) :
    Aeq ((pushed v W t).heights k) ((pushed u W t).heights k) := by
  obtain ⟨S, hS, he⟩ := he
  refine ⟨insert 0 (((locs v W t : Set ℝ) ∪ (locs u W t : Set ℝ)) ∪ img W t '' S),
    (((Finset.finite_toSet _).union (Finset.finite_toSet _)).union (hS.image _)).insert 0, fun y hy => ?_⟩
  simp only [mem_insert_iff, mem_union, not_or] at hy
  obtain ⟨h0, ⟨h1, h2⟩, h3⟩ := hy
  obtain ⟨d, hd⟩ := side_ex h0
  by_cases hz : ∃ z, 0 < d.sign * z ∧ Al W t z ∧ img W t z = y
  · obtain ⟨z, h4, h5, h6⟩ := hz
    have key : ∀ {v : Word}, y ∉ (locs v W t : Set ℝ) → (pushed v W t).heights k y = v.heights k z := fun {v} hl =>
      h.heights_alive k d v h4 h5 h6 hd hl fun m hm he' => hl (by
        have h9 := N7_3Fin.mem_locs (W := W) (t := t) hm
        rw [he', h.loc_self h4 h5, h6] at h9
        exact h9)
    rw [key h1, key h2]
    exact he z fun hm => h3 ⟨z, hm, h6⟩
  · push Not at hz
    rw [h.heights_flank k d v hd h1 (fun m hm => N42_1Fin.ordered_side hv hm) hz,
      h.heights_flank k d u hd h2 (fun m hm => N42_1Fin.ordered_side hu hm) hz]

/-- The heights of the second line after the cut. -/
theorem oword_cut (hk : 0 < k) (a : Stage) (T : ℝ≥0) :
    Aeq ((oword k s (yW k s w e a T) (yE s e a T)).heights k) ((a.reword (oword k s w e) T).heights k) := by
  have hStp : Stp fun y => (a.reword (oword k s w e) T).heights k y + -hh k s := (stp_heights k _).add _
  obtain ⟨S₁, hS₁, h2⟩ := wdOf_heights hk hStp (-yE s e a T)
  refine (oword_heights hk s (yW k s w e a T) (yE s e a T)).trans
    ⟨(fun y => y + yE s e a T) ⁻¹' S₁, hS₁.preimage (add_left_injective _).injOn, fun y hy => ?_⟩
  show (yW k s w e a T).heights k (y + yE s e a T) + hh k s = _
  rw [show (yW k s w e a T).heights k (y + yE s e a T) = _ from h2 _ hy]
  beta_reduce
  rw [add_neg_cancel_right]; ring_nf

/-- The chart at the image of a point of the closed ray. -/
theorem Iso.zip' {F : ℝ ≃o ℝ} (h : Iso s a T F) (hc : ContinuousOn (a.zipChart T) (closure half)) {r : ℝ}
    (hr : 0 ≤ r) : a.zipChart T (realPt (s.sign * F r)) = realPt (s.sign * r) := by
  have h1 : Continuous fun r : ℝ => a.zipChart T (realPt (s.sign * F r)) :=
    hc.comp_continuous (N8_1Fin.continuous_realPt.comp (continuous_const.mul F.continuous)) fun _ => realPt_mem _
  have h2 : Continuous fun r : ℝ => realPt (s.sign * r) :=
    N8_1Fin.continuous_realPt.comp (continuous_const.mul continuous_id)
  have h3 : EqOn (fun r : ℝ => a.zipChart T (realPt (s.sign * F r))) (fun r : ℝ => realPt (s.sign * r)) (Ioi 0) :=
    fun r hr => h.zip r hr
  have h4 := h3.closure h1 h2
  rw [closure_Ioi] at h4
  exact h4 hr

/-- The flank of the first part lies on this part. -/
theorem flank_seg (hr : N42_1Fin.Reg v a) (hT : 0 < T) (ht : (T : ℝ≥0∞) ≤ a.life) {F : ℝ ≃o ℝ} (h : Iso s a T F)
    {q : ℝ} (hq : 0 < q) (hq' : q < F 0) : a.zipChart T (realPt (s.sign * q)) ∈ (a.segment T).trace := by
  obtain ⟨W, hWe, -, h1, -, -, -, -⟩ := hr.alive hT ht
  rcases h1 s (s.sign * q) (by show 0 < s.sign * _; rw [ss]; exact hq) with h2 | ⟨y, hy, -, -, h3⟩
  · exact h2
  · have h4 : y = s.sign * (s.sign * y) := (ss s y).symm
    rw [h4, hWe, h.img _ hy] at h3
    have h5 := mul_left_cancel₀ (sign_ne s) h3
    have h6 := F.strictMono (show 0 < s.sign * y from hy)
    rw [h5] at h6
    exact absurd hq' (not_lt.2 h6.le)

/-- The launch point after the cut. -/
theorem yE_eq {F : ℝ ≃o ℝ} (h : Iso s.opp a T F) (he : 0 ≤ s.sign * e) :
    -yE s e a T = s.opp.sign * F (s.sign * e) := by
  have h1 : s.opp.sign * (s.sign * e) = -e := by rw [sign_opp, neg_mul, ss]
  have h2 := h.loc _ he
  rw [h1] at h2
  unfold yE
  rw [h2, neg_neg]

/-- The heights beyond the second line and beyond its rest, for a finite lifetime. -/
theorem rht_fin (hk : 0 < k) (ha : Pre a) (hTl : (T : ℝ≥0∞) < a.life) (hc : Cuts a T d)
    (hrw : a.reword (oword k s w e) T = pushed (oword k s w e) a.toDrive.realDriver T)
    (hord : (a.reword (oword k s w e) T).ordered) (hl : a.life ≠ ⊤) (hF : Fit s (oword k s w e) a)
    (hF' : Fit s (oword k s (yW k s w e a T) (yE s e a T)) d) :
    Aeq (rht k s (oword k s (yW k s w e a T) (yE s e a T)) d) (rht k s (oword k s w e) a) := by
  have hdl : d.life ≠ ⊤ := by rw [hc.life]; exact ENNReal.sub_ne_top hl
  obtain ⟨x, hX, h1, -⟩ := hF.stop_at (lt_top_iff_ne_top.2 hl)
  obtain ⟨x', hX', h2, -⟩ := hF'.stop_at (lt_top_iff_ne_top.2 hdl)
  have hsum : T + d.life.toNNReal = a.life.toNNReal := by
    rw [← ENNReal.coe_inj, ENNReal.coe_add, ENNReal.coe_toNNReal hl, ENNReal.coe_toNNReal hdl, hc.life,
      add_tsub_cancel_of_le hTl.le]
  unfold rht
  rw [ite_eq_right hl, ite_eq_right hdl, h1, h2]
  have h3 := N8_2Fin.pushed_pushed (W := a.toDrive.realDriver) (V := d.toDrive.realDriver)
    (ha.cont.comp continuous_real_toNNReal) T.coe_nonneg d.life.toNNReal.coe_nonneg
    (hc.pre.cont.comp continuous_real_toNNReal) (fun r hr => by
      show d.W r.toNNReal = a.W ((T : ℝ) + r).toNNReal - a.W (T : ℝ).toNNReal
      rw [hc.drv, Real.toNNReal_add T.coe_nonneg hr.1, Real.toNNReal_coe]
      rfl) (oword k s w e)
  rw [← hsum, NNReal.coe_add, ← h3, ← hrw]
  exact pushed_aeq hX'.drv (N5_2.word_ordered _ _ _ _) hord (oword_cut hk a T)

/-- The heights beyond the second line and beyond its rest, for an infinite lifetime. -/
theorem rht_inf (hk : 0 < k) (hr : N42_1Fin.Reg (oword k s w e) a) (hT : 0 < T)
    (hTl : (T : ℝ≥0∞) < a.life) (hc : Cuts a T d)
    (hrw : a.reword (oword k s w e) T = pushed (oword k s w e) a.toDrive.realDriver T)
    (hl : a.life = ⊤) (hF : Fit s (oword k s w e) a)
    (hF' : Fit s (oword k s (yW k s w e a T) (yE s e a T)) d) {A : ℝ ≃o ℝ} (hA : Iso s.opp a T A) {δ c : ℝ}
    (hδ : 0 < δ) (hZ : ∀ y : ℝ, a.zipChart T (rch s d (realPt y)) = rch s a (realPt (δ * y + c))) :
    Aeq (rht k s (oword k s (yW k s w e a T) (yE s e a T)) d) fun y => rht k s (oword k s w e) a (δ * y + c) := by
  set v' := oword k s (yW k s w e a T) (yE s e a T) with hv'
  have hdl : d.life = ⊤ := by rw [hc.life, hl]; exact ENNReal.top_sub_coe
  obtain ⟨-, h1⟩ := N7_3Fin.side1_incident hF.walk hF.simple (StrongMarkov.path_finish' hF.gen hl)
  obtain ⟨-, h2⟩ := N7_3Fin.side1_incident hF'.walk hF'.simple (StrongMarkov.path_finish' hF'.gen hdl)
  obtain ⟨-, -, S₁, hS₁, H1⟩ := reg_inf (w := w) (e := e) hk h1
  obtain ⟨h3, h4, S₂, hS₂, H2⟩ := reg_inf (w := yW k s w e a T) (e := yE s e a T) hk h2
  obtain ⟨S₃, hS₃, H3⟩ := oword_cut (s := s) (w := w) (e := e) hk a T
  obtain ⟨S₄, hS₄, H4⟩ := op_heights hA (v := oword k s w e) (N5_2.word_ordered _ _ _ _) k
  have hca : rch s a = (incident a.path s.opp.sign).chart := ite_eq_left hl
  have hcd : rch s d = (incident d.path s.opp.sign).chart := ite_eq_left hdl
  have hE : Emb (rch s d) := hcd ▸ h3.emb
  rw [← hv', ← hcd] at H2
  rw [← hca] at H1
  have hra : rht k s (oword k s w e) a = (incident a.path s.opp.sign).pocketHeights (oword k s w e) k := ite_eq_left hl
  have hrd : rht k s v' d = (incident d.path s.opp.sign).pocketHeights v' k := ite_eq_left hdl
  rw [hra, hrd]
  have hf1 : {y : ℝ | δ * y + c ∈ S₁}.Finite := finite_affine hδ.ne' c hS₁
  have hf2 := finite_pre hE ((hS₃.union hS₄).insert (s.opp.sign * A 0))
  obtain ⟨-, hTr⟩ := cut_trace hc
  refine ⟨insert 0 ((S₂ ∪ {y : ℝ | δ * y + c ∈ S₁}) ∪ _), ((hS₂.union hf1).union hf2).insert 0, fun y hy => ?_⟩
  simp only [mem_insert_iff, mem_union, not_or] at hy
  obtain ⟨hy0, ⟨hy2, hy1⟩, hy3⟩ := hy
  have H1y := H1 _ hy1
  rw [← hZ] at H1y
  beta_reduce
  rcases lt_or_ge (s.sign * y) 0 with h5 | h5
  · obtain ⟨z, hz, h6⟩ := real_mem (h2.to_opp (y := y) (by show 0 < s.opp.sign * y; rw [sign_opp]; linarith))
    rw [← hcd] at h6
    have hz3 : z ∉ insert (s.opp.sign * A 0) (S₃ ∪ S₄) := fun hm => hy3 ⟨z, hm, h6⟩
    simp only [mem_insert_iff, mem_union, not_or] at hz3
    have h7 : realPt z ∉ d.path.trace := fun hm => disjoint_left.1 hF'.off hm ⟨z, hz, rfl⟩
    rw [(H2 y hy2).1 z h6 h7, H3 z hz3.2.1, hrw]
    have hzq : z = s.opp.sign * (s.opp.sign * z) := (ss _ z).symm
    set q := s.opp.sign * z with hq
    rw [h6] at H1y
    rw [hzq] at H1y ⊢
    have hq4 : s.opp.sign * q ∉ S₄ := hzq ▸ hz3.2.2
    have hq0 : q ≠ A 0 := fun h => hz3.1 (by rw [hzq, h])
    rcases lt_or_gt_of_ne hq0 with h8 | h8
    · rw [(H4 q hz hq4).2 h8, H1y.2 (by rw [hTr]; exact Or.inl (flank_seg hr hT hTl.le hA hz h8)), sign_opp]
      ring
    · have hr0 : 0 < A.symm q := by rw [A.lt_symm_apply]; exact h8
      have h9 := hA.zip _ hr0
      rw [A.apply_symm_apply] at h9
      rw [(H4 q hz hq4).1 _ hr0 (A.apply_symm_apply q).symm,
        H1y.1 _ h9 fun hm => disjoint_left.1 hF.off hm (ray_mem hr0)]
  · have h6 := h4.right y h5
    rw [← hcd] at h6
    rw [(H2 y hy2).2 h6, H1y.2 (by rw [hTr]; exact Or.inr ⟨_, h6, rfl⟩)]

/-- **The region beyond the second line is the region beyond its rest**, up to a dilation, with the same
heights. -/
theorem cut_region (hk : 0 < k) (he : 0 ≤ s.sign * e) (hr : N42_1Fin.Reg (oword k s w e) a) (ha : Pre a)
    (hT : 0 < T) (hTl : (T : ℝ≥0∞) < a.life) (hc : Cuts a T d)
    (hrw : a.reword (oword k s w e) T = pushed (oword k s w e) a.toDrive.realDriver T)
    (hord : (a.reword (oword k s w e) T).ordered) (hF : Fit s (oword k s w e) a)
    (hF' : Fit s (oword k s (yW k s w e a T) (yE s e a T)) d) {A : ℝ ≃o ℝ} (hA : Iso s.opp a T A)
    (hLa : Line a.path) (hLd : Line d.path) (hE : Emb (rch s a)) {o o' : ℝ}
    (ho : rch s a (realPt o) = realPt (-e)) (ho' : rch s d (realPt o') = realPt (-yE s e a T)) :
    ∃ δ : ℝ, 0 < δ ∧
      EqOn (a.zipChart T ∘ rch s d ∘ aff 1 o') (rch s a ∘ aff 1 o ∘ dilation δ) (closure half) ∧
      Aeq (rht k s (oword k s (yW k s w e a T) (yE s e a T)) d)
        fun y => rht k s (oword k s w e) a (δ * y + (o - δ * o')) := by
  have hx : a.zipChart T (rch s d (realPt o')) = rch s a (realPt o) := by
    rw [ho, ho', yE_eq hA he, hA.zip' hc.cont he, sign_opp, neg_mul, ss]
  by_cases hl : a.life = ⊤
  · have hdl : d.life = ⊤ := by rw [hc.life, hl]; exact ENNReal.top_sub_coe
    have hca : rch s a = (pk s.opp a.path).chart := ite_eq_left hl
    have hcd : rch s d = (pk s.opp d.path).chart := ite_eq_left hdl
    have hx' := hx
    rw [hca, hcd] at hx'
    obtain ⟨-, h1⟩ := pk_cut (s := s.opp) hr ha hT hc hl hLa ⟨StrongMarkov.path_finish' hF.gen hl, hF.simple, hF.off⟩ hLd
    obtain ⟨δ, hδ, h2⟩ := h1 o' o hx'
    rw [← hca, ← hcd] at h2
    refine ⟨δ, hδ, h2, rht_inf hk hr hT hTl hc hrw hl hF hF' hA hδ fun y => ?_⟩
    have h3 := h2 (realPt_mem (y - o'))
    simp only [Function.comp_apply, N17_2Chart.dilation_eq, N7_3Fin.aff_realPt] at h3
    rw [show 1 * (y - o') + o' = y by ring, show 1 * (δ * (y - o') + 0) + o = δ * y + (o - δ * o') by ring] at h3
    exact h3
  · have hdl : d.life ≠ ⊤ := by rw [hc.life]; exact ENNReal.sub_ne_top hl
    have hca : rch s a = a.zipChart a.life.toNNReal := ite_eq_right hl
    have hcd : rch s d = d.zipChart d.life.toNNReal := ite_eq_right hdl
    have h1 : EqOn (rch s a) (a.zipChart T ∘ rch s d) (closure half) := by
      rw [hca, hcd]; exact hc.zip hl
    have h2 : o' = o := realPt_inj (hE.inj (realPt_mem _) (realPt_mem _) ((h1 (realPt_mem o')).trans hx))
    subst h2
    refine ⟨1, one_pos, fun p hp => ?_, ?_⟩
    · have h3 : dilation 1 p = p := N8_1Fin.dilation_one p
      simp only [Function.comp_apply, h3]
      exact (h1 ((Emb.aff one_pos o').maps hp)).symm
    · have h3 : (fun y => rht k s (oword k s w e) a (1 * y + (o' - 1 * o'))) = rht k s (oword k s w e) a := by
        funext y; congr 1; ring
      rw [h3]
      exact rht_fin hk ha hTl hc hrw hord hl hF hF'

end IGBlueprint.Lib.N7_4Fin

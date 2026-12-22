import IGBlueprint.Lib.N7_4FinM

/-!
# Node 7.4: the first line in the region beyond the second

`outer_word`, `outer_law`: the word and the law of the first line in the region beyond a stage that fits.
`gd_iff`: the first line of the ambient field is good if and only if the line launched in the region is.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N7_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_2Fin
open IGBlueprint.Lib.N7_3Fin (Emb Side1 Walk Cls Fit FRel Trav Last Facts EndMean shut realPt_inj realPt_mem
  mem_opp sign_opp sign_ne)
open IGBlueprint.Lib.N17_2Chart (aff)

variable {k : ℝ} {s : Side} {w : Word} {e : ℝ} {a : Stage} {y₁ : ℝ} {J : Finset ℝ}

theorem Byd.stp (hB : Byd k s w e a y₁ J) : Stp (rht k s (oword k s w e) a) := ⟨J, hB.data.val⟩

theorem Byd.real (hB : Byd k s w e a y₁ J) {y : ℝ} (hy : s.sign * y < s.sign * y₁) :
    rch s a (realPt y) = realPt (rv (rch s a) y) ∧ s.sign * rv (rch s a) y < 0 := by
  obtain ⟨v, hv, h⟩ := real_mem (hB.data.off y hy)
  rw [sign_opp] at hv
  rw [rv_of h]
  exact ⟨h, by linarith⟩

/-- The root of the first line in the region. -/
theorem Byd.root (hB : Byd k s w e a y₁ J) (he : 0 < s.sign * e) :
    ∃ o, s.sign * o < s.sign * y₁ ∧ rch s a (realPt o) = realPt (-e) :=
  cover_ray hB.data.emb hB.data.off hB.data.tip (by linarith [mul_neg s.sign e])

/-- **The word of the first line in the region is ready.** -/
theorem outer_word (hk : 0 < k) (hw : w.ready) (hcan : can k w = w) (hB : Byd k s w e a y₁ J) {o : ℝ}
    (hoy : s.sign * o < s.sign * y₁) (ho : rch s a (realPt o) = realPt (-e)) :
    (wdOf k (hout k s (oword k s w e) a) o).ready := by
  obtain ⟨S, hS, hdat⟩ := hB.data.dat
  have hopen : ∀ᶠ y in 𝓝 o, s.sign * y < s.sign * y₁ :=
    (continuous_const.mul continuous_id).continuousAt.eventually (gt_mem_nhds hoy)
  have ho' : rv (rch s a) o = -e := rv_of ho
  rw [can_eq] at hcan
  rw [← hcan] at hw
  refine (ready_transfer hk (stp_heights k w) (hB.stp.add _) (x := 0) (x' := o)
    (v := fun y => rv (rch s a) y + e) ((rv_cont hB.data.emb o).add continuousAt_const)
    (by show rv (rch s a) o + e = 0; rw [ho']; ring) (fun d => ?_) hS ?_).2 hw
  · have t0 := sgn_tend d o 0
    rw [mul_zero, zero_add] at t0
    filter_upwards [t0.eventually hopen, self_mem_nhdsWithin] with z hz hz0
    have hz0' : 0 < z := hz0
    have h1 : ∀ y y', s.sign * y < s.sign * y₁ → s.sign * y' < s.sign * y₁ → y < y' →
        rv (rch s a) y < rv (rch s a) y' := by
      intro y y' hy hy' h
      cases s
      · have := lower_of_le hB.data.emb hB.data.off hy (y := y') (by simp only [Side.sign]; linarith)
        simp only [Side.sign] at this; linarith
      · have := lower_of_le hB.data.emb hB.data.off hy' (y := y) (by simp only [Side.sign]; linarith)
        simp only [Side.sign] at this; linarith
    cases d
    · have := h1 _ _ hz hoy (by simp only [Side.sign]; linarith)
      rw [ho'] at this
      simp only [Side.sign] at this ⊢; linarith
    · have := h1 _ _ hoy hz (by simp only [Side.sign]; linarith)
      rw [ho'] at this
      simp only [Side.sign] at this ⊢; linarith
  · filter_upwards [hopen] with y hy hyS
    have h2 := hdat y hyS hy _ (hB.real hy).1
    show rht k s (oword k s w e) a y + -hh k s = _
    rw [show rht k s (oword k s w e) a y = _ from h2]
    ring

/-- **The law of the first line's field in the region.** -/
theorem outer_law (hk : 0 < k) {v : Word} {μ : Measure HField} [IsProbabilityMeasure μ] {s : Side}
    (hr : v.ready) (hR : a ∈ N8_1Fin.Reg) (hF : Fit s v a) (hfa : Facts v a)
    (h1 : ∀ (D : Window) (m : ℂ → ℝ), EndMean k v a D m →
      LQGMetric.IsZBGFFProcess D (N4_5J.offProc D m) μ)
    (h2 : a.path.finish = pole → ∀ p : Pocket, p.ofChord a.path →
      InteractingSLE.IsGFFWithBoundaryData μ (p.inPocket k) (p.pocketHeights v k) (p.changes v)) (c o : ℝ) :
    AEMeasurable (fun g => shiftField o (shift (rfd k s a g) c)) μ ∧
      μ.map (fun g => shiftField o (shift (rfd k s a g) c)) =
        (wdOf k (fun y => rht k s v a y + c) o).field k := by
  by_cases hl : a.life = ⊤
  · have hfin : a.path.finish = pole := StrongMarkov.path_finish' hF.gen hl
    obtain ⟨-, h3⟩ := N7_3Fin.side1_incident hF.walk hF.simple hfin
    obtain ⟨-, u, hu, -⟩ := N4_5PointMean.exists_pointMean h3.chord k v
    have h4 := law_up hk (b := pst h3.chord v k) (pst_valid h3.chord v k)
      (N5_3Fin.preimage_finite h3.chord v) (h2 hfin _ h3.chord) ⟨u, hu⟩ c o
    rw [wdOf_eq (up_valid (pst_valid h3.chord v k) c)] at h4
    unfold rfd rht
    rw [ite_eq_left hl, ite_eq_left hl]
    exact h4
  · obtain ⟨x, hX, -, -⟩ := hF.stop_at (lt_top_iff_ne_top.2 hl)
    have h3 := N7_3Fin.active_law hfa (ENNReal.coe_toNNReal hl).symm hX h1
    have hm : Measurable fun g => a.active k g a.life.toNNReal := by
      let x : N7_3Fin.Cst := (.const pole, v, N8_1Fin.bk id)
      have h4 : Measurable fun g => N7_3Fin.nfd k s ((x, a), g) :=
        (N7_3Fin.measurable_nfd k s).comp measurable_prodMk_left
      rwa [show (fun g => N7_3Fin.nfd k s ((x, a), g)) = fun g => a.active k g a.life.toNNReal from
        funext fun g => N7_3Fin.nfd_active (x := x) hr hR hl hF g] at h4
    unfold rfd rht
    rw [ite_eq_right hl, ite_eq_right hl]
    refine ⟨((measurable_up c o).comp hm).aemeasurable, ?_⟩
    have h4 := word_law_up hk (a.reword v a.life.toNNReal) c o
    rw [← h3, Measure.map_map (measurable_up c o) hm,
      wdOf_eq (up_valid (base_valid k _) c)] at h4
    exact h4

/-- The chart from the region to the half-plane. -/
def phi (s : Side) (e : ℝ) (a : Stage) (o : ℝ) : SphereMap := aff 1 e ∘ rch s a ∘ aff 1 o

theorem aff_real (o x : ℝ) : aff 1 o (realPt x) = realPt (x + o) := by
  show aff 1 o (pt (x : ℂ)) = pt _
  rw [N17_2Chart.aff_pt]; push_cast; rw [one_mul]

theorem emb_phi (hB : Byd k s w e a y₁ J) (o : ℝ) : Emb (phi s e a o) := by
  have h := emb_rel hB.data.emb o (-e)
  unfold rel at h
  rwa [neg_neg] at h

/-- **Good lines correspond.** -/
theorem gd_of_inner (hB : Byd k s w e a y₁ J) {o : ℝ} (hoy : s.sign * o < s.sign * y₁)
    (ho : rch s a (realPt o) = realPt (-e)) {c : Curve} (hc : Line c) (hg : c ∈ Gd s) :
    c.map (phi s e a o) ∈ Gd s := by
  have hE := emb_phi hB (e := e) o
  obtain ⟨-, h2, h3⟩ := map_facts' (hE.cont.mono hc.sub)
  refine ⟨h2.trans ((congrArg _ hg.1).trans hE.inf), simple_map' hg.2.1 (hE.cont.mono hc.sub)
    (hE.inj.mono hc.sub), ?_⟩
  rw [h3]
  refine disjoint_left.2 ?_
  rintro _ ⟨p, hp, rfl⟩ h4
  obtain ⟨v, hv, h5⟩ := real_mem h4
  rcases N7_3Fin.closed_cases (hc.sub hp) with h6 | h6 | ⟨x, h6⟩
  · have := hE.up h6
    rw [h5] at this
    exact N7_3Fin.realPt_not_half v this
  · rw [h6, hE.inf] at h5
    exact OnePoint.coe_ne_infty _ h5.symm
  · have h7 : s.sign * x ≤ 0 := by
      by_contra hcon
      exact disjoint_left.1 hg.2.2 hp (h6 ▸ ⟨x, not_le.1 hcon, rfl⟩)
    have h8 : s.sign * (x + o) < s.sign * y₁ := by linarith [mul_add s.sign x o]
    have h9 : s.sign * rv (rch s a) (x + o) ≤ s.sign * rv (rch s a) o := by
      rcases h7.lt_or_eq with h7 | h7
      · exact (lower_of_le hB.data.emb hB.data.off hoy (by linarith [mul_add s.sign x o])).le
      · have : x = 0 := (mul_eq_zero.1 h7).resolve_left (sign_ne s)
        rw [this, zero_add]
    rw [rv_of ho] at h9
    have h10 : phi s e a o p = realPt (rv (rch s a) (x + o) + e) := by
      rw [h6]
      show aff 1 e (rch s a (aff 1 o (realPt x))) = _
      rw [aff_real, (hB.real h8).1, aff_real]
    rw [h10] at h5
    rw [← realPt_inj h5] at hv
    linarith [mul_add s.sign (rv (rch s a) (x + o)) e, mul_neg s.sign e]

theorem inner_of_gd (hB : Byd k s w e a y₁ J) (he : 0 ≤ s.sign * e) {o : ℝ}
    (ho : rch s a (realPt o) = realPt (-e)) {c : Curve} (hc : Line c)
    (hg : c.map (phi s e a o) ∈ Gd s)
    (hd : ∀ p ∈ (c.map (phi s e a o)).trace, p ≠ pole → p ∉ (a.path.map (aff 1 e)).trace) : c ∈ Gd s := by
  have hE := emb_phi hB (e := e) o
  obtain ⟨-, h2, h3⟩ := map_facts' (hE.cont.mono hc.sub)
  have h1mem : c.run 1 ∈ c.trace := ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  have hf : c.run 1 = pole := by
    refine hE.inj (hc.sub h1mem) N17_2Chart.pole_mem ?_
    rw [hE.inf, ← h2]
    exact hg.1
  refine ⟨hf, ?_, disjoint_left.2 ?_⟩
  · intro t ht u hu h
    rcases ht.2.lt_or_eq with h4 | h4 <;> rcases hu.2.lt_or_eq with h5 | h5
    · exact hc.inj ⟨ht.1, h4⟩ ⟨hu.1, h5⟩ h
    · rw [h5, hf] at h; exact absurd h (hc.alive t ⟨ht.1, h4⟩)
    · rw [h4, hf] at h; exact absurd h.symm (hc.alive u ⟨hu.1, h5⟩)
    · rw [h4, h5]
  · intro p hp h4
    obtain ⟨x, hx, rfl⟩ := real_mem h4
    have h5 : phi s e a o (realPt x) ∈ (c.map (phi s e a o)).trace := by rw [h3]; exact ⟨_, hp, rfl⟩
    have h6 : phi s e a o (realPt x) = aff 1 e (rch s a (realPt (x + o))) := by
      show aff 1 e (rch s a (aff 1 o (realPt x))) = _
      rw [aff_real]
    have hreal : ∀ v, rch s a (realPt (x + o)) = realPt v → s.sign * (v + e) ≤ 0 := by
      intro v hv
      by_contra hcon
      refine disjoint_left.1 hg.2.2 h5 ?_
      rw [h6, hv, aff_real]
      exact ⟨v + e, not_le.1 hcon, rfl⟩
    rcases lt_or_ge (s.sign * (x + o)) (s.sign * y₁) with h7 | h7
    · have h8 := hreal _ (hB.real h7).1
      have h9 := lower_of_le hB.data.emb hB.data.off h7 (y := o) (by linarith [mul_add s.sign x o])
      rw [rv_of ho] at h9
      linarith [mul_add s.sign (rv (rch s a) (x + o)) e, mul_neg s.sign e]
    · rcases hB.far _ h7 with h8 | ⟨v, hv, h8⟩
      · refine hd _ h5 (hE.ne_pole x) ?_
        rw [(map_facts' (N17_2Chart.continuous_aff one_pos e).continuousOn).2.2, h6]
        exact ⟨_, h8, rfl⟩
      · have h9 := hreal v h8
        linarith [mul_add s.sign v e]

/-- **The two descriptions of the first line agree**, in a region with a fixed stage. -/
theorem two_lines (hk : ordinary k) (h41 : Local41 k) (hw : w.ready) (hcan : can k w = w)
    (he : 0 < s.sign * e) (hB : Byd k s w e a y₁ J) {o : ℝ} (hoy : s.sign * o < s.sign * y₁)
    (ho : rch s a (realPt o) = realPt (-e)) {μ : Measure HField} [IsProbabilityMeasure μ]
    (Φ : Fam k (can k w))
    (hm : AEMeasurable (fun g => shiftField o (shift (rfd k s a g) (-hh k s))) μ)
    (hlaw : μ.map (fun g => shiftField o (shift (rfd k s a g) (-hh k s))) =
      (wdOf k (hout k s (oword k s w e) a) o).field k)
    {T : HField → HField} (hTm : Measurable T)
    (hT : ∀ g, shiftField e (shift (T g) (hh k s)) = g)
    (hgood : ∀ᵐ g ∂μ, Φ.good (T g) ∧ Line (graphPath k (can k w) (T g)))
    (hsep : ∀ᵐ g ∂μ, graphPath k w (T g) ∈ Gd s →
      ∀ p ∈ (graphPath k w (T g)).trace, p ≠ pole → p ∉ (a.path.map (aff 1 e)).trace) :
    (μ.map fun g => graphPath k w (T g)).restrict (Gd s) =
      ((chordal k (wdOf k (hout k s (oword k s w e) a) o)).restrict (Gd s)).map
        fun m => m.map (phi s e a o) := by
  have hmR := outer_word hk.1 hw hcan hB hoy ho
  have hmw : wdOf k (hout k s (oword k s w e) a) o = mword k s ⟨rht k s (oword k s w e) a, J⟩ o :=
    (wdOf_eq (up_valid hB.data.val _) k o).symm
  have hlaw' := hlaw
  rw [hmw] at hlaw'
  have h1 := outer_line hk h41 (by rw [hcan]; exact hw) hB.data ho hoy (by rw [← hmw]; exact hmR) Φ hm hlaw'
    (T := T) (Eventually.of_forall hT) hgood
  set V : HField → HField := fun g => shiftField o (shift (rfd k s a g) (-hh k s)) with hV
  set v := wdOf k (hout k s (oword k s w e) a) o with hv
  have hgm := meas_graph hk.1 hmR.1
  have hdm : Measurable fun g => graphPath k w (T g) := (meas_graph hk.1 hw.1).comp hTm
  have hE := emb_phi hB (e := e) o
  have hcl : IsCompact (closure half) := isClosed_closure.isCompact
  have hφm : AEMeasurable (fun m : Curve => m.map (phi s e a o)) (chordal k v) :=
    N17_2Chart.aemeasurable_map hcl hE.cont (by filter_upwards [ae_line' hk hmR] with A hA using hA.sub)
  have hG := measurableSet_gd s
  have hcm : AEMeasurable (fun g => graphPath k v (V g)) μ := hgm.comp_aemeasurable hm
  have hch : μ.map (fun g => graphPath k v (V g)) = chordal k v := by
    rw [← chordal_map hk.1 hmR.1, ← hlaw, AEMeasurable.map_map_of_aemeasurable hgm.aemeasurable hm]
    rfl
  have key : ∀ᵐ g ∂μ, (graphPath k w (T g) ∈ Gd s ↔ graphPath k v (V g) ∈ Gd s) ∧
      (graphPath k v (V g) ∈ Gd s → graphPath k w (T g) = (graphPath k v (V g)).map (phi s e a o)) := by
    filter_upwards [h1, hsep] with g h1 hsep
    rw [hcan, ← hmw] at h1
    obtain ⟨hL, h2, h3⟩ := h1
    have h4 : graphPath k v (V g) ∈ Gd s → graphPath k w (T g) = (graphPath k v (V g)).map (phi s e a o) :=
      fun hg => h2 hg.2.1 (stay_of_off (s := s.opp) (by rw [sign_opp]; linarith [mul_sub s.sign o y₁]) hL
        (by rw [opp_opp]; exact hg.2.2))
    refine ⟨⟨fun hg => ?_, fun hg => ?_⟩, h4⟩
    · have h5 : graphPath k w (T g) = (graphPath k v (V g)).map (phi s e a o) := by
        refine h3 hg.2.1 hg.1 fun t ht y hy h6 => ?_
        have hmem : (graphPath k w (T g)).run t ∈ (graphPath k w (T g)).trace := ⟨t, ⟨ht.1, ht.2.le⟩, rfl⟩
        rcases hB.far y hy with h7 | ⟨u, hu, h7⟩
        · refine hsep hg _ hmem ?_ ?_
          · rw [h6]
            obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 (hB.data.emb.ne_pole y)
            rw [← hz]
            exact OnePoint.coe_ne_infty _
          · rw [h6, (map_facts' (N17_2Chart.continuous_aff one_pos e).continuousOn).2.2]
            exact ⟨_, h7, rfl⟩
        · refine disjoint_left.1 hg.2.2 hmem ?_
          rw [h6, h7, aff_real]
          refine ⟨u + e, ?_, rfl⟩
          show 0 < s.sign * (u + e)
          linarith [mul_add s.sign u e]
      rw [h5] at hg hsep
      exact inner_of_gd hB he.le ho hL hg (hsep hg)
    · rw [h4 hg]
      exact gd_of_inner hB hoy ho hL hg
  rw [Measure.restrict_map hdm hG, ← hch, Measure.restrict_map_of_aemeasurable hcm hG]
  have hset : (fun g => graphPath k w (T g)) ⁻¹' Gd s =ᵐ[μ] (fun g => graphPath k v (V g)) ⁻¹' Gd s := by
    filter_upwards [key] with g hg
    exact propext hg.1
  rw [Measure.restrict_congr_set hset]
  have hcm' := hcm.mono_measure (Measure.restrict_le_self (s := (fun g => graphPath k v (V g)) ⁻¹' Gd s))
  rw [AEMeasurable.map_map_of_aemeasurable _ hcm']
  · refine Measure.map_congr ?_
    have h5 : NullMeasurableSet ((fun g => graphPath k v (V g)) ⁻¹' Gd s) μ := hcm.nullMeasurable hG
    rw [Filter.EventuallyEq, ae_restrict_iff'₀ h5]
    filter_upwards [key] with g hg h6 using hg.2 h6
  · refine hφm.mono_measure ?_
    rw [← hch]
    exact Measure.map_mono_of_aemeasurable Measure.restrict_le_self hcm

end IGBlueprint.Lib.N7_4Fin

import IGBlueprint.Lib.N7_4FinK
import IGBlueprint.Lib.N7_2FinDens
import IGBlueprint.Lib.N15_3Up

/-!
# Node 7.4: the second line in the pocket of a good chord

`Gd s`: the complete simple chords that miss the ray `s`. `inner_data`: the word launched in the pocket of
a good chord is ready and has no threshold on the opposite side. `side_facts`: almost surely the second line
of a good chord is simple and misses the chord and the ray opposite to `s`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N7_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_2Fin
open IGBlueprint.Lib.N7_3Fin (Emb Side1 Walk Cls Fit FRel Trav Last Facts shut realPt_inj realPt_mem mem_opp
  sign_opp sign_ne)
open IGBlueprint.Lib.N17_2Chart (aff)

variable {k : ℝ} {s : Side}

/-- The complete simple chords that miss the ray `s`. -/
def Gd (s : Side) : Set Curve := {c | c.finish = pole ∧ c.Simple ∧ Disjoint c.trace s.physicalRay}

theorem measurableSet_gd (s : Side) : MeasurableSet (Gd s) :=
  N15_3.measurableSet_finish_pole.inter
    (N4_5I.measurableSet_simple.inter (N7_2Fin.measurableSet_av s))

theorem opp_opp (s : Side) : s.opp.opp = s := by cases s <;> rfl

/-! ### Laws of paths -/

theorem meas_graph (hk : 0 < k) {w : Word} (hw : w.ordered) : Measurable (graphPath k w) :=
  (N15_6.fieldGraph_graphPath hk hw).1

theorem chordal_map (hk : 0 < k) {w : Word} (hw : w.ordered) :
    (w.field k).map (graphPath k w) = chordal k w := by
  have hm : Measurable fun h : HField => (graphPath k w h, h) := (meas_graph hk hw).prodMk measurable_id
  rw [← N15_6.paired_fst hk hw, ← graph_pair hk hw, Measure.map_map measurable_fst hm]
  rfl

theorem ae_chordal (hk : 0 < k) {w : Word} (hw : w.ordered) {Q : Curve → Prop} :
    (∀ᵐ c ∂chordal k w, Q c) ↔ ∀ᵐ h ∂w.field k, Q (graphPath k w h) := by
  have : IsProbabilityMeasure (w.field k) := N7_1F.isProb_word k w
  rw [← chordal_map hk hw]
  exact ⟨fun h => ae_of_ae_map (meas_graph hk hw).aemeasurable h,
    fun h => AeFactor.ae_map_of_ae (meas_graph hk hw) h⟩

/-- Almost every path is a line. -/
theorem ae_line' (hk : ordinary k) {w : Word} (hw : w.ready) : ∀ᵐ c ∂chordal k w, Line c :=
  (ae_chordal hk.1 hw.1).2 (ae_line hk hw)

theorem line_walk {c : Curve} (h : Line c) (hd : Disjoint c.trace s.opp.physicalRay) : Walk s c :=
  ⟨h.zero, h.sub, hd⟩

/-! ### The pocket of a good chord -/

/-- The pocket of `c` on the side `s`. -/
abbrev pk (s : Side) (c : Curve) : Pocket := incident c s.sign

/-- The heights of the added field in the pocket. -/
def hin (k : ℝ) (s : Side) (w : Word) (c : Curve) : ℝ → ℝ :=
  fun y => (pk s c).pocketHeights w k y + hh k s

theorem side1_pk {c : Curve} (hc : Line c) (hg : c ∈ Gd s) : Side1 s.opp c (pk s c) := by
  obtain ⟨-, h⟩ := N7_3Fin.side1_incident (s := s.opp) (line_walk hc (by rw [opp_opp]; exact hg.2.2)) hg.2.1 hg.1
  rwa [opp_opp] at h

theorem pk_side {c : Curve} {q : Pocket} (h : Side1 s.opp c q) : q.side = s := by rw [h.side, opp_opp]

theorem stp_pocket {c : Curve} {q : Pocket} (h : q.ofChord c) (w : Word) (k : ℝ) :
    Stp (q.pocketHeights w k) := ⟨_, pst_valid h w k⟩

theorem iword_eq {c : Curve} {q : Pocket} (h : q.ofChord c) (w : Word) (x₀ : ℝ) :
    iword h k s w x₀ = wdOf k (fun y => q.pocketHeights w k y + hh k s) x₀ :=
  wdOf_eq (up_valid (pst_valid h w k) (hh k s)) k x₀

theorem oword_eq (w : Word) (e : ℝ) : oword k s w e = wdOf k (fun y => w.heights k y + hh k s) e :=
  wdOf_eq (up_valid (base_valid k w) (hh k s)) k e

theorem stp_up (w : Word) : Stp fun y => w.heights k y + hh k s := (stp_heights k w).add _

theorem lp_eq (hk : 0 < k) : lp k = lam k * k / 4 := by
  rw [N15_6.lp_eq hk]
  show _ = Real.pi / √k * k / 4
  rw [div_mul_eq_mul_div]
  congr 1
  rw [mul_div_assoc, Real.div_sqrt]

theorem bank_height (hk : 0 < k) : s.sign * lam k + hh k s = -(s.sign * lam k * (1 + avoid k)) := by
  unfold hh avoid; rw [lp_eq hk]; ring

/-- The heights of the first line do not exceed its own bank before `e`. -/
def Low (k : ℝ) (s : Side) (w : Word) (e : ℝ) : Prop :=
  ∃ S : Set ℝ, S.Finite ∧ ∀ y ∉ S, 0 < s.sign * y → s.sign * y < s.sign * e → s.sign * w.heights k y ≤ lam k

/-- **The word launched in the pocket of a good chord.** -/
theorem inner_data (hk : ordinary k) {w : Word} {e : ℝ} (he : 0 < s.sign * e)
    (ho : (oword k s w e).ready) (hlow : Low k s w e) {c : Curve} {q : Pocket} (hq : Side1 s.opp c q) :
    ∃ x₀, 0 < s.sign * x₀ ∧ q.chart (realPt x₀) = realPt e ∧ (iword hq.chord k s w x₀).ready ∧
      Cls k s (iword hq.chord k s w x₀) := by
  have hqs := pk_side hq
  have h1 : realPt e ∈ q.base := by rw [hq.base, opp_opp]; exact ⟨e, he, rfl⟩
  obtain ⟨_, ⟨x₀, hx, rfl⟩, h2⟩ := h1
  have hray : q.side.ray = s.ray := by rw [hqs]
  rw [hray] at hx
  have hx' : 0 < s.sign * x₀ := hx
  have hre : ∀ y ∈ s.ray, ∃ v, 0 < s.sign * v ∧ q.chart (realPt y) = realPt v ∧ q.atReal y = v := by
    intro y hy
    have h3 : q.chart (realPt y) ∈ q.base := ⟨_, ⟨y, by rw [hray]; exact hy, rfl⟩, rfl⟩
    rw [hq.base, opp_opp] at h3
    obtain ⟨v, hv, h4⟩ := real_mem h3
    exact ⟨v, hv, h4, by unfold Pocket.atReal; rw [h4]; rfl⟩
  have hat : q.atReal x₀ = e := by unfold Pocket.atReal; rw [h2]; rfl
  have hmono : ∀ y ∈ s.ray, ∀ z ∈ s.ray, y < z → q.atReal y < q.atReal z := by
    have h3 := atReal_mono hq.chord
    rw [hray] at h3
    exact fun y hy z hz h => h3 hy hz h
  have hopen : s.ray ∈ 𝓝 x₀ := by
    have h3 : IsOpen s.ray := isOpen_lt continuous_const (continuous_const.mul continuous_id)
    exact h3.mem_nhds hx
  have hcont : ContinuousAt q.atReal x₀ := rv_cont hq.emb x₀
  have hin : ∀ y ∈ s.ray, q.pocketHeights w k y = w.heights k (q.atReal y) := fun y hy => by
    unfold Pocket.pocketHeights
    rw [ite_eq_left (by rw [hray]; exact hy)]
  have hstp := (stp_pocket hq.chord w k).add (hh k s)
  obtain ⟨hcum, hrdy⟩ := ready_transfer (S := ∅) hk.1 (stp_up (k := k) (s := s) w) hstp hcont hat
    (fun d => by
      have t0 := sgn_tend d x₀ 0
      rw [mul_zero, zero_add] at t0
      filter_upwards [t0.eventually hopen, self_mem_nhdsWithin] with z hz hz0
      have hz0' : 0 < z := hz0
      rw [← hat]
      cases d
      · have := hmono _ hz _ hx (by simp only [Side.sign]; linarith)
        simp only [Side.sign] at this ⊢; linarith
      · have := hmono _ hx _ hz (by simp only [Side.sign]; linarith)
        simp only [Side.sign] at this ⊢; linarith) finite_empty
    (by filter_upwards [hopen] with y hy _; rw [hin y hy])
  rw [oword_eq] at ho
  refine ⟨x₀, hx', h2, by rw [iword_eq]; exact hrdy ho, by rw [iword_eq]; exact wdOf_ordered _ _ _,
    fun r hr => ?_⟩
  rw [iword_eq]
  obtain ⟨S, hS, hlow⟩ := hlow
  refine cum_ge hk.1 hstp hr ?_
  have hfin : (q.atReal ⁻¹' S ∩ s.ray).Finite := by
    refine Set.Finite.of_finite_image (f := q.atReal) (hS.subset ?_) ?_
    · rintro _ ⟨y, hy, rfl⟩; exact hy.1
    · intro y hy z hz h
      rcases lt_trichotomy y z with h3 | h3 | h3
      · exact absurd h (hmono y hy.2 z hz.2 h3).ne
      · exact h3
      · exact absurd h (hmono z hz.2 y hy.2 h3).ne'
  filter_upwards [sgn_fin s.opp x₀ r hfin, self_mem_nhdsWithin] with z hz hzr
  have hz0 : 0 < z := lt_of_le_of_lt hr hzr
  have hsq := N7_3Fin.sign_sq s
  by_cases hy : s.opp.sign * z + x₀ ∈ s.ray
  · rw [hin _ hy]
    obtain ⟨v, hv, -, hv'⟩ := hre _ hy
    have hlt : s.sign * v < s.sign * e := by
      rw [← hv', ← hat]
      cases s
      · have := hmono _ hx _ hy (by simp only [Side.sign, Side.opp]; linarith)
        simp only [Side.sign] at this ⊢; linarith
      · have := hmono _ hy _ hx (by simp only [Side.sign, Side.opp]; linarith)
        simp only [Side.sign] at this ⊢; linarith
    have h3 := hlow v (fun hm => hz ⟨by rw [mem_preimage, hv']; exact hm, hy⟩) hv hlt
    rw [hv', sign_opp]
    unfold hh avoid
    rw [lp_eq hk.1]
    have h4 : -s.sign * (w.heights k v + -(s.sign * (2 * (lam k * k / 4)))) =
        -(s.sign * w.heights k v) + (s.sign * s.sign) * (lam k * k / 2) := by ring
    rw [h4, hsq]
    linarith
  · unfold Pocket.pocketHeights
    rw [ite_eq_right (by rw [hray]; exact hy), hqs, bank_height hk.1, sign_opp]
    have h4 : -s.sign * -(s.sign * lam k * (1 + avoid k)) = (s.sign * s.sign) * (lam k * (1 + avoid k)) := by
      ring
    rw [h4, hsq, one_mul]

/-- The chart of the pocket sends the points off the ray `s` to the chord. -/
theorem pocket_off {c : Curve} {q : Pocket} (hq : Side1 s.opp c q) {x : ℝ} (hx : s.sign * x ≤ 0) :
    q.chart (realPt x) ∈ c.trace :=
  hq.right (by rw [sign_opp]; linarith)

/-- **The second line of a good chord.** -/
theorem side_facts (hk : ordinary k) (h41 : Local41 k) {w : Word} (hw : w.ready) {e : ℝ}
    (he : 0 < s.sign * e) (ho : (oword k s w e).ready) (hlow : Low k s w e) [IsFiniteMeasure (paired k w)] :
    ∀ᵐ c ∂chordal k w, c ∈ Gd s → ∀ᵐ h ∂(paired k w).condKernel c,
      let Y := graphPath k (oword k s w e) (shiftField e (shift h (hh k s)))
      Y.Simple ∧ Disjoint Y.trace s.opp.physicalRay ∧ ∀ p ∈ c.trace, p ≠ pole → p ∉ (Y.map (aff 1 e)).trace := by
  filter_upwards [ae_line' hk hw, inner_line hk h41 hw ho] with c hc hi hg
  have hq := side1_pk hc hg
  obtain ⟨x₀, hx, hx₀, hiR, hiC⟩ := inner_data hk he ho hlow hq
  obtain ⟨hm, hlaw, hY⟩ := hi hg.1 _ hq x₀ hx₀ hx hiR hiC
  have h1 := (ae_cls hk hiR hiC).and (ae_line hk hiR)
  rw [← hlaw] at h1
  filter_upwards [hY, ae_of_ae_map hm.aemeasurable h1] with h hY h1
  obtain ⟨⟨a, ha, -, hF⟩, hL⟩ := h1
  set A := graphPath k (iword hq.chord k s w x₀) (shiftField x₀ (shift ((pk s c).inPocket k h) (hh k s)))
  have hAs : A.Simple := ha ▸ hF.simple
  have hAo : Disjoint A.trace s.opp.physicalRay := ha ▸ hF.off
  have hE := emb_rel hq.emb x₀ e
  have hcA : ContinuousOn (rel (pk s c).chart x₀ e) A.trace := hE.cont.mono hL.sub
  obtain ⟨-, -, htr⟩ := map_facts' hcA
  have h2 : ∀ p ∈ A.trace, (pk s c).chart (aff 1 x₀ p) ≠ pole → (pk s c).chart (aff 1 x₀ p) ∉ c.trace ∧
      ∀ v : ℝ, (pk s c).chart (aff 1 x₀ p) = realPt v → s.sign * e ≤ s.sign * v := by
    intro p hp hpole
    rcases N7_3Fin.closed_cases (hL.sub hp) with h3 | h3 | ⟨x, h3⟩
    · have hph := N17_2Chart.mapsTo_aff_half one_pos x₀ h3
      refine ⟨hq.last.disj _ hph, fun v hv => ?_⟩
      have h3 := hq.emb.up hph
      rw [hv] at h3
      exact absurd h3 (N7_3Fin.realPt_not_half v)
    · refine absurd ?_ hpole
      rw [h3, show aff 1 x₀ pole = pole from rfl, hq.emb.inf]
    · have h4 : aff 1 x₀ p = realPt (x + x₀) := by
        rw [h3]
        show aff 1 x₀ (pt (x : ℂ)) = pt _
        rw [N17_2Chart.aff_pt]; push_cast; rw [one_mul]
      have h0 : 0 ≤ s.sign * x := by
        by_contra hcon
        refine disjoint_left.1 hAo hp ?_
        rw [h3]
        refine ⟨x, ?_, rfl⟩
        show 0 < s.opp.sign * x
        rw [sign_opp]
        linarith [not_le.1 hcon]
      have h5 : 0 < s.sign * (x + x₀) := by linarith [mul_add s.sign x x₀]
      have h6 : (pk s c).chart (realPt (x + x₀)) ∈ (pk s c).base :=
        ⟨_, ⟨x + x₀, by rw [pk_side hq]; exact h5, rfl⟩, rfl⟩
      rw [hq.base, opp_opp] at h6
      obtain ⟨v, hv, h7⟩ := real_mem h6
      rw [h4]
      refine ⟨fun hm => disjoint_left.1 hg.2.2 hm h6, fun u hu => ?_⟩
      have h8 := atReal_mono hq.chord
      rw [pk_side hq] at h8
      have h9 : (pk s c).atReal (x + x₀) = u := by unfold Pocket.atReal; rw [hu]; rfl
      have h10 : (pk s c).atReal x₀ = e := by unfold Pocket.atReal; rw [hx₀]; rfl
      rw [← h9, ← h10]
      cases s
      · have := h8.le_iff_le (show x + x₀ ∈ Side.left.ray from h5) (show x₀ ∈ Side.left.ray from hx)
        simp only [Side.sign] at h0 ⊢
        linarith [this.2 (by linarith)]
      · have := h8.le_iff_le (show x₀ ∈ Side.right.ray from hx) (show x + x₀ ∈ Side.right.ray from h5)
        simp only [Side.sign] at h0 ⊢
        linarith [this.2 (by linarith)]
  have hYt : (graphPath k (oword k s w e) (shiftField e (shift h (hh k s)))).trace =
      rel (pk s c).chart x₀ e '' A.trace := by rw [hY, htr]
  have hback : ∀ p, aff 1 e (rel (pk s c).chart x₀ e p) = (pk s c).chart (aff 1 x₀ p) := fun p =>
    aff_undo e _
  have hYsub : (graphPath k (oword k s w e) (shiftField e (shift h (hh k s)))).trace ⊆ closure half := by
    rw [hYt]
    rintro _ ⟨p, hp, rfl⟩
    exact hE.maps (hL.sub hp)
  refine ⟨?_, ?_, ?_⟩
  · rw [hY]
    exact simple_map' hAs hcA (hE.inj.mono hL.sub)
  · rw [hYt]
    refine disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩ h3
    obtain ⟨v, hv, h4⟩ := real_mem h3
    have h5 : (pk s c).chart (aff 1 x₀ p) = realPt (v + e) := by
      rw [← hback, h4]
      show aff 1 e (pt (v : ℂ)) = pt _
      rw [N17_2Chart.aff_pt]; push_cast; rw [one_mul]
    have h6 := (h2 p hp (by rw [h5]; exact OnePoint.coe_ne_infty _)).2 _ h5
    rw [sign_opp] at hv
    linarith [mul_add s.sign v e]
  · intro p hp hpp
    rw [(map_facts' (N17_2Chart.continuous_aff one_pos e).continuousOn).2.2, hYt]
    rintro ⟨_, ⟨x, hx, rfl⟩, h3⟩
    rw [hback] at h3
    exact (h2 x hx (by rw [h3]; exact hpp)).1 (h3 ▸ hp)

end IGBlueprint.Lib.N7_4Fin

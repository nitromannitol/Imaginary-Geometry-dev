import IGBlueprint.Lib.N7_4FinS
import IGBlueprint.Lib.N7_3FinTail

/-!
# Node 7.4: the pocket of the first line, measurably

The launch point `lp0` and the word `iw` of the second line in the pocket of the first line are measurable
functions of the first line.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N7_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_2Fin
open IGBlueprint.Lib.N7_3Fin (Emb Side1 exists_of_graph realPt_mem sign_opp)
open IGBlueprint.Lib.N3_2 (BankMap BankDomain fillChart fill_at wallChart measurable_wallChart)
open IGBlueprint.Lib.N7_3Fin (measurable_fillChart)
open IGBlueprint.Lib.N17_2Chart (aff)

variable {k : ℝ} {s : Side} {w : Word}

/-- **The chart of the pocket of a good line is measurable.** -/
theorem wch_eq {c : Curve} (hc : Line c) (hg : c ∈ Gd s) :
    EqOn (fillChart (wallChart s c)) (pk s c).chart (closure half) := by
  obtain ⟨h, -⟩ := N7_3Fin.side1_incident (s := s.opp) (line_walk hc (by rw [opp_opp]; exact hg.2.2))
    hg.2.1 hg.1
  rw [opp_opp] at h
  exact N3_2.wallChart_spec h

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

/-! ### The launch point -/

def ptG (e : ℝ) : Set (BankMap × ℝ) := {q | Function.Injective q.1 ∧ fillChart q.1 (realPt q.2) = realPt e}

theorem measurableSet_ptG (e : ℝ) : MeasurableSet (ptG e) :=
  (measurable_fst N3_2.bankMap_injective).inter (measurableSet_eq_fun
    (measurable_fillChart.comp (measurable_fst.prodMk (N4_5ZE.continuous_realPt.measurable.comp measurable_snd)))
    measurable_const)

theorem exists_pt (e : ℝ) : ∃ g : BankMap → ℝ, Measurable g ∧ ∀ x y, (x, y) ∈ ptG e → y = g x := by
  refine exists_of_graph (measurableSet_ptG e) fun x y y' h h' => ?_
  have h1 := h.2.trans h'.2.symm
  rw [fill_at x (realPt_mem y), fill_at x (realPt_mem y')] at h1
  exact N7_3Fin.realPt_inj (congrArg Subtype.val (h.1 h1))

/-- The launch point in the pocket. -/
def lp0 (s : Side) (e : ℝ) (c : Curve) : ℝ := (exists_pt e).choose (wallChart s c)

theorem measurable_lp0 (e : ℝ) : Measurable (lp0 s e) :=
  (exists_pt e).choose_spec.1.comp (measurable_wallChart s)

theorem lp0_eq {e x₀ : ℝ} {c : Curve} (hc : Line c) (hg : c ∈ Gd s) (hx : (pk s c).chart (realPt x₀) = realPt e) :
    lp0 s e c = x₀ := by
  have h0 := wch_eq hc hg
  refine ((exists_pt e).choose_spec.2 _ x₀ ⟨fun p q h => ?_, (h0 (realPt_mem x₀)).trans hx⟩).symm
  refine Subtype.ext ((side1_pk hc hg).emb.inj p.2 q.2 ?_)
  rw [← h0 p.2, ← h0 q.2, fill_at _ p.2, fill_at _ q.2]
  exact h

/-! ### Step functions equal almost everywhere -/

theorem aeq_of_ae {b b' : ℝ → ℝ} (h : Stp b) (h' : Stp b') (he : ∀ᵐ y : ℝ, b y = b' y) : Aeq b b' := by
  obtain ⟨I, hI⟩ := h
  obtain ⟨I', hI'⟩ := h'
  refine ⟨(I ∪ I' : Finset ℝ), Finset.finite_toSet _, fun y hy => ?_⟩
  have hy1 : y ∉ I := fun h1 => hy (Finset.mem_coe.2 (Finset.mem_union_left _ h1))
  have hy2 : y ∉ I' := fun h1 => hy (Finset.mem_coe.2 (Finset.mem_union_right _ h1))
  obtain ⟨c, hc, hcv⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 ((eventually_limR hI y).and (eventually_limR hI' y))
  have h1 : (volume : Measure ℝ) (Ioo y c) ≠ 0 := by
    rw [Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.2 (sub_pos.2 hc)).ne'
  obtain ⟨z, hz, hz1⟩ := ((frequently_ae_mem_iff.2 h1).and_eventually he).exists
  have h2 := hcv hz
  have e1 : limR b y = b y := (lim_eq_of_notMem hI hy1).2
  have e2 : limR b' y = b' y := (lim_eq_of_notMem hI' hy2).2
  have e3 : b z = limR b y := h2.1.2
  have e4 : b' z = limR b' y := h2.2.2
  rw [← e1, ← e2, ← e3, ← e4, hz1]

open InteractingSLE.PiecewiseConstantBoundaryData (jumpSet leftLim rightLim) in
/-- **The word of translated heights.** -/
theorem word_trans (b : ℝ → ℝ) (J : Finset ℝ) (k x : ℝ) :
    (⟨fun y => b (y + x), J.map (OrderIso.addRight (-x)).toEmbedding⟩ : Steps).word k 0 0 =
      (⟨b, J⟩ : Steps).word k x 0 := by
  let T : ℝ ≃o ℝ := OrderIso.addRight (-x)
  have hT : ∀ y, T y = y + -x := fun _ => rfl
  have hx : T x = 0 := by rw [hT]; ring
  let b' : ℝ → ℝ := fun y => b (y + x)
  have hb : ∀ y, b' (T y) = b y := fun y => by
    show b (y + -x + x) = b y
    rw [neg_add_cancel_right]
  have hJ := N8_1Fin.jumpSet_mv hb J
  have hm : ∀ y, N8_1Fin.jmark k b' 0 (T y) = N8_1Fin.jmark k b x y := fun y => by
    unfold N8_1Fin.jmark
    rw [N8_1Fin.leftLim_mv hb, N8_1Fin.rightLim_mv hb]
    exact Prod.ext (by show T y - 0 = y - x; rw [hT]; ring) rfl
  have hsort : ∀ S : Finset ℝ, (S.map T.toEmbedding).sort.map (N8_1Fin.jmark k b' 0) =
      S.sort.map (N8_1Fin.jmark k b x) := fun S => by
    rw [← (T.strictMono.strictMonoOn _).map_finsetSort (f := T.toEmbedding), List.map_map]
    exact List.map_congr_left fun y _ => hm y
  have h1 : ((jumpSet b' (J.map T.toEmbedding)).filter ((0 : ℝ) < ·)) =
      ((jumpSet b J).filter (x < ·)).map T.toEmbedding := by
    rw [hJ, Finset.filter_map]
    congr 1
    refine Finset.filter_congr fun y _ => ?_
    show 0 < T y ↔ _
    rw [← hx]
    exact T.lt_iff_lt
  have h2 : ((jumpSet b' (J.map T.toEmbedding)).filter (· < (0 : ℝ))) =
      ((jumpSet b J).filter (· < x)).map T.toEmbedding := by
    rw [hJ, Finset.filter_map]
    congr 1
    refine Finset.filter_congr fun y _ => ?_
    show T y < 0 ↔ _
    rw [← hx]
    exact T.lt_iff_lt
  have l0 : leftLim b' 0 = leftLim b x := by rw [← hx]; exact N8_1Fin.leftLim_mv hb x
  have r0 : rightLim b' 0 = rightLim b x := by rw [← hx]; exact N8_1Fin.rightLim_mv hb x
  have hl : ((⟨b', J.map T.toEmbedding⟩ : Steps).word k 0 0).left = ((⟨b, J⟩ : Steps).word k x 0).left := by
    rw [N8_1Fin.word_left, N8_1Fin.word_left]
    show _ :: (((((jumpSet b' (J.map T.toEmbedding)).filter (· < (0 : ℝ)))).sort.map _).reverse) = _
    rw [h2, hsort]
    show (0, -(leftLim b' 0 + _) / _ - 1) :: _ = _
    rw [l0]
  have hr : ((⟨b', J.map T.toEmbedding⟩ : Steps).word k 0 0).right = ((⟨b, J⟩ : Steps).word k x 0).right := by
    rw [N8_1Fin.word_right, N8_1Fin.word_right]
    show _ :: ((((jumpSet b' (J.map T.toEmbedding)).filter ((0 : ℝ) < ·))).sort.map _) = _
    rw [h1, hsort]
    show (0, (rightLim b' 0 + _) / _ - 1) :: _ = _
    rw [r0]
  exact N8_4Fin.tw_ext .left hl hr

/-- The word launched at `x` is the word launched at the origin in the translated heights. -/
theorem wdOf_trans {b : ℝ → ℝ} (h : Stp b) (k x : ℝ) : wdOf k (fun y => b (y + x)) 0 = wdOf k b x := by
  obtain ⟨J, hJ⟩ := h
  have h1 : (⟨fun y => b (y + x), J.map (OrderIso.addRight (-x)).toEmbedding⟩ : Steps).valid := by
    intro y hy
    have h2 : y + x ∉ J := fun h2 => hy (Finset.mem_map.2 ⟨y + x, h2, by
      show y + x + -x = y; ring⟩)
    exact ((continuous_add_const x).tendsto y).eventually (hJ (y + x) h2)
  rw [← wdOf_eq (b := ⟨b, J⟩) hJ, ← word_trans b J k x, wdOf_eq h1]

/-! ### The word in the pocket -/

/-- The heights in the pocket. -/
def hinM (k : ℝ) (s : Side) (w : Word) (q : Curve × ℝ) : ℝ :=
  (if q.2 ∈ s.ray then w.heights k (value (fillChart (wallChart s q.1) (realPt q.2))).re
    else s.sign * lam k) + hh k s

theorem measurable_hinM : Measurable (hinM k s w) := by
  have h1 : Measurable fun q : Curve × ℝ => fillChart (wallChart s q.1) (realPt q.2) :=
    measurable_fillChart.comp (((measurable_wallChart s).comp measurable_fst).prodMk
      (N4_5ZE.continuous_realPt.measurable.comp measurable_snd))
  refine Measurable.add_const (Measurable.ite ?_ ?_ measurable_const) _
  · refine measurable_snd ?_
    exact measurableSet_lt measurable_const (measurable_const.mul measurable_id)
  · exact N42_1Fin.measurable_heights measurable_const k
      (Complex.measurable_re.comp (N1_1.measurable_value.comp h1))

theorem hinM_eq {c : Curve} (hc : Line c) (hg : c ∈ Gd s) (y : ℝ) : hinM k s w (c, y) = hin k s w c y := by
  have h1 : (pk s c).side = s := pk_side (side1_pk hc hg)
  unfold hinM hin Pocket.pocketHeights Pocket.atReal
  rw [h1, wch_eq hc hg (realPt_mem y)]

def iwG (k : ℝ) (s : Side) (w : Word) : Set ((Curve × ℝ) × Word) :=
  {q | (q.2.ordered ∧ q.2.atNewRoot k 0 = q.2) ∧
    (volume : Measure ℝ) {y | q.2.heights k y ≠ hinM k s w (q.1.1, y + q.1.2)} = 0}

theorem measurableSet_iwG : MeasurableSet (iwG k s w) := by
  have h1 : MeasurableSet {q : (Curve × ℝ) × Word | q.2.ordered} := measurable_snd (N42_1Fin.measurableSet_ordered measurable_id)
  have h2 : MeasurableSet {q : (Curve × ℝ) × Word | q.2.atNewRoot k 0 = q.2} :=
    measurableSet_eq_fun (N42_1Fin.measurable_atNewRoot measurable_snd k measurable_const) measurable_snd
  have h3 : MeasurableSet {p : ((Curve × ℝ) × Word) × ℝ |
      p.1.2.heights k p.2 ≠ hinM k s w (p.1.1.1, p.2 + p.1.1.2)} := by
    refine (measurableSet_eq_fun ?_ ?_).compl
    · exact N42_1Fin.measurable_heights (V := fun p : ((Curve × ℝ) × Word) × ℝ => p.1.2)
        (measurable_snd.comp measurable_fst) k measurable_snd
    · exact measurable_hinM.comp ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
        (measurable_snd.add (measurable_snd.comp (measurable_fst.comp measurable_fst))))
  have h4 : Measurable fun q : (Curve × ℝ) × Word => (volume : Measure ℝ)
      (Prod.mk q ⁻¹' {p : ((Curve × ℝ) × Word) × ℝ |
        p.1.2.heights k p.2 ≠ hinM k s w (p.1.1.1, p.2 + p.1.1.2)}) := measurable_measure_prodMk_left h3
  exact (h1.inter h2).inter (h4 (measurableSet_singleton 0))

theorem exists_iw (k : ℝ) (s : Side) (w : Word) : ∃ g : Curve × ℝ → Word, Measurable g ∧
    ∀ x y, (x, y) ∈ iwG k s w → y = g x := by
  refine exists_of_graph measurableSet_iwG fun x y y' h h' => ?_
  have h1 : Aeq (y.heights k) (y'.heights k) := aeq_of_ae (stp_heights k y) (stp_heights k y') (by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h.2, measure_eq_zero_iff_ae_notMem.1 h'.2] with r hr hr'
    exact (not_not.1 hr).trans (not_not.1 hr').symm)
  have h2 : ∀ v : Word, v.atNewRoot k 0 = wdOf k (v.heights k) 0 := fun v => can_eq k v
  exact h.1.2.symm.trans (((h2 y).trans ((wdOf_congr (stp_heights k y) (stp_heights k y') h1 k 0).trans (h2 y').symm)).trans h'.1.2)

/-- The word of the second line in the pocket. -/
def iw (k : ℝ) (s : Side) (w : Word) (e : ℝ) (c : Curve) : Word :=
  (exists_iw k s w).choose (c, lp0 s e c)

theorem measurable_iw (e : ℝ) : Measurable (iw k s w e) :=
  (exists_iw k s w).choose_spec.1.comp (measurable_id.prodMk (measurable_lp0 e))

theorem iw_eq (hk : 0 < k) {e x₀ : ℝ} {c : Curve} (hc : Line c) (hg : c ∈ Gd s)
    (hx : (pk s c).chart (realPt x₀) = realPt e) : iw k s w e c = wdOf k (hin k s w c) x₀ := by
  have hS : Stp (hin k s w c) := (stp_pocket (side1_pk hc hg).chord w k).add _
  unfold iw
  rw [lp0_eq hc hg hx]
  refine ((exists_iw k s w).choose_spec.2 (c, x₀) (wdOf k (hin k s w c) x₀) ⟨⟨wdOf_ordered _ _ _, ?_⟩, ?_⟩).symm
  · refine (can_eq k (wdOf k (hin k s w c) x₀)).trans ?_
    rw [← wdOf_trans hS k x₀]
    refine wdOf_congr (stp_heights k _) ?_ ?_ k 0
    · have h1 := hS.comp one_ne_zero x₀
      simpa only [one_mul] using h1
    · rw [wdOf_trans hS k x₀]
      exact wdOf_heights hk hS x₀
  · obtain ⟨S, hSf, h2⟩ := wdOf_heights hk hS x₀
    refine measure_mono_null (fun y hy => ?_) (hSf.measure_zero _)
    by_contra hyS
    refine hy ((h2 y hyS).trans ?_)
    exact (hinM_eq hc hg (y + x₀)).symm

end IGBlueprint.Lib.N7_4Fin

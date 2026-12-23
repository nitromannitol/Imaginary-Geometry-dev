import IGBlueprint.Lib.ExtWangWuLevelFlank
import IGBlueprint.Lib.ExtWangWuLevelRevSym
import IGBlueprint.Lib.ExtWangWuLevelKernel
import InteractingSLE.Spec.Supplement.WalkNormSide

/-! # The contact step under a fixed past

`step_kernel`: let `u` be the word of the reverse line restarted at an interior time, with the past
fixed. If the restarted reverse field has the law of `u`, the forward line passes through the
exchanged tip. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtWangWuLevel

open IGBlueprint IGBlueprint.Lib.N5_2Fin IGBlueprint.Lib.N6_3Rest
open InteractingSLE.WangWu (chartAL chartAR revChartInv isConformalBijection_revChartInv)
open InteractingSLE.MartChar.RealFlow
open QuantumZipper (fwdMap)

theorem neg_inv_neg_inv' (x : ℝ) : -(-x⁻¹)⁻¹ = x := by rw [inv_neg, inv_inv, neg_neg]

variable {w w' : Word} {a : Stage} {t : ℝ≥0}

/-- The left end of the interval seen by the forward line. -/
def endL (a : Stage) (t : ℝ≥0) : ℝ := -(chartAR a.toDrive.realDriver t)⁻¹

/-- The right end of the interval seen by the forward line. -/
def endR (a : Stage) (t : ℝ≥0) : ℝ := -(chartAL a.toDrive.realDriver t)⁻¹

theorem Cut.ends (hC : Cut w' a t) : endL a t < 0 ∧ 0 < endR a t :=
  ⟨neg_neg_of_pos (inv_pos.2 hC.flanks.2), neg_pos.2 (inv_lt_zero.2 hC.flanks.1)⟩

/-- **The marks and heights correspond on the interval.** -/
theorem Cut.match_point (hC : Cut w' a t) (hT : Turned w w') {x : ℝ} (hx : x ≠ 0)
    (h1 : endL a t < x) (h2 : x < endR a t) :
    ∃ y : ℝ, y ≠ 0 ∧ a.toDrive.exposed y t ∧
      fwdMap a.toDrive.realDriver t (y : ℂ) = ((-x⁻¹ : ℝ) : ℂ) ∧
      (-y⁻¹ ∈ w.marks ↔ x ∈ (a.reword w' t).check.marks) ∧
      (-y⁻¹ ∉ w.marks → w.heights 4 (-y⁻¹) = (a.reword w' t).check.heights 4 x) := by
  obtain ⟨f1, f2⟩ := hC.flanks
  have key : ∃ y : ℝ, y ≠ 0 ∧ a.toDrive.exposed y t ∧
      fwdMap a.toDrive.realDriver t (y : ℂ) = ((-x⁻¹ : ℝ) : ℂ) ∧
      (-x⁻¹ ∈ (a.reword w' t).marks ↔ y ∈ w'.marks) ∧
      (a.reword w' t).heights 4 (-x⁻¹) = w'.heights 4 y := by
    rcases lt_or_gt_of_ne hx with h | h
    · obtain ⟨y, hy, h3⟩ := hC.right_point 4 (x := -x⁻¹) (by
        unfold endL at h1
        have h4 : -x < (chartAR a.toDrive.realDriver t)⁻¹ := by linarith
        have h5 := (lt_inv_comm₀ (neg_pos.2 h) f2).1 h4
        rwa [inv_neg] at h5)
      exact ⟨y, hy.ne', h3⟩
    · obtain ⟨y, hy, h3⟩ := hC.left_point 4 (x := -x⁻¹) (by
        unfold endR at h2
        have h4 : x < (-chartAL a.toDrive.realDriver t)⁻¹ := by rwa [inv_neg]
        have h5 := (lt_inv_comm₀ h (neg_pos.2 f1)).1 h4
        linarith)
      exact ⟨y, hy.ne, h3⟩
  obtain ⟨y, hy, hex, hf, hm, hh⟩ := key
  have hy' : -y⁻¹ ≠ 0 := neg_ne_zero.2 (inv_ne_zero hy)
  obtain ⟨t1, t2⟩ := hT (-y⁻¹) hy'
  rw [neg_inv_neg_inv'] at t1 t2
  refine ⟨y, hy, hex, hf, ?_, fun hn => ?_⟩
  · rw [mem_marks_check _ hx, hm, t1]
  · rw [t2 hn, N7_1H.heights_check _ hC.ord' 4 hx, hh]

/-- **The reversed word of the restarted line is a barrier word.** -/
theorem Cut.barrier (hC : Cut w' a t) (hT : Turned w w') (hw : w.ready)
    (h0L : (0 : ℝ) ∈ w'.sites .left) (h0R : (0 : ℝ) ∈ w'.sites .right) :
    Barrier (a.reword w' t).check (endL a t) (endR a t) := by
  obtain ⟨f1, f2⟩ := hC.flanks
  obtain ⟨e1, e2⟩ := hC.ends
  set v := (a.reword w' t).check with hv
  have ho : v.ordered := N7_1K.ordered_check hC.ord'
  have hl := lam_four_pos
  have hcum : ∀ s : Side, v.cum s.opp 0 = w.cum s.opp 0 := fun s => by
    rw [hv, check_cum_zero, reword_total, turned_total hT hw.1 hC.ord]
  have hready : v.ready := N61_1.ready_of ho fun s => by
    have := hcum s.opp
    rw [show s.opp.opp = s by cases s <;> rfl] at this
    rw [this]
    exact cum_of_ready hw s
  have offR : ∀ x, endR a t < x → v.cum .right x = 0 := by
    intro x hx
    have hx0 : 0 < x := e2.trans hx
    have h1 : chartAL a.toDrive.realDriver t < -x⁻¹ := by
      unfold endR at hx
      have h4 : (-chartAL a.toDrive.realDriver t)⁻¹ < x := by rwa [inv_neg]
      have h5 := (inv_lt_comm₀ (neg_pos.2 f1) hx0).1 h4
      linarith
    have h2 : -x⁻¹ < 0 := neg_neg_of_pos (inv_pos.2 hx0)
    have h3 : x ∉ v.marks := by
      rw [mem_marks_check _ hx0.ne']
      exact hC.notMem_marks h2.ne h1 (h2.trans f2)
    have h4 := N14_1.heights_of_unmarked_cum ho 4 h3
    rw [hv, N7_1H.heights_check _ hC.ord' 4 hx0.ne', hC.heights_flank 4 h1 (h2.trans f2),
      if_pos h2, neg_neg, if_neg (not_lt.2 hx0.le), abs_of_pos hx0, ← hv] at h4
    have : lam 4 * v.cum .right x = 0 := by linear_combination -h4
    exact (mul_eq_zero.1 this).resolve_left hl.ne'
  have offL : ∀ x, |endL a t| < x → v.cum .left x = 0 := by
    intro x hx
    have hx0 : 0 < x := (abs_nonneg _).trans_lt hx
    have h1 : x⁻¹ < chartAR a.toDrive.realDriver t := by
      rw [abs_of_neg e1] at hx
      unfold endL at hx
      rw [neg_neg] at hx
      exact (inv_lt_comm₀ f2 hx0).1 hx
    have h2 : 0 < x⁻¹ := inv_pos.2 hx0
    have hxn : -x ≠ 0 := neg_ne_zero.2 hx0.ne'
    have e : -(-x)⁻¹ = x⁻¹ := by rw [inv_neg, neg_neg]
    have h3 : -x ∉ v.marks := by
      rw [mem_marks_check _ hxn, e]
      exact hC.notMem_marks h2.ne' (f1.trans h2) h1
    have h4 := N14_1.heights_of_unmarked_cum ho 4 h3
    rw [hv, N7_1H.heights_check _ hC.ord' 4 hxn, e, hC.heights_flank 4 (f1.trans h2) h1,
      if_neg (not_lt.2 h2.le), if_pos (neg_neg_of_pos hx0), abs_neg, abs_of_pos hx0, ← hv] at h4
    have : lam 4 * v.cum .left x = 0 := by linear_combination h4
    exact (mul_eq_zero.1 this).resolve_left hl.ne'
  have hlim : ∀ (s : Side) (r : ℝ), (∀ x, r < x → v.cum s x = 0) → ∀ x, r ≤ x → v.cum s x = 0 := by
    intro s r h x hx
    rcases hx.lt_or_eq with h1 | rfl
    · exact h x h1
    · obtain ⟨z, hz, hz0⟩ := ((eventually_cum v s r).and self_mem_nhdsWithin).exists
      rw [← hz]
      exact h z hz0
  have siteChk : ∀ (s : Side) (x : ℝ), x ≠ 0 → x ∈ (a.reword w' t).sites s →
      -x⁻¹ ∈ v.sites s.opp := by
    rintro s x hx ⟨b, hb⟩
    refine ⟨-b, ?_⟩
    have e : v.atSide s.opp = (a.reword w' t).checkSide s := by cases s <;> rfl
    rw [e]
    refine List.mem_cons_of_mem _ (List.mem_map.2 ⟨(x, b), List.mem_reverse.2
      (List.mem_filter.2 ⟨hb, by simpa using hx⟩), rfl⟩)
  have rootChk : ∀ s : Side, (0 : ℝ) ∈ v.sites s := by
    intro s
    cases s
    · exact ⟨_, List.mem_cons_self⟩
    · exact ⟨_, List.mem_cons_self⟩
  refine ⟨hready, e1, e2, rootChk _, rootChk _, ?_, ?_, hlim _ _ offL, hlim _ _ offR⟩
  · obtain ⟨j, hj⟩ := N2_7Life.mem_sites_right.1 h0R
    refine siteChk .right _ f2.ne' (N2_7Life.mem_sites_right.2
      ⟨Fin.cast N15_1M.length_right_rw.symm j, ?_⟩)
    rw [hC.xR_eq, chartAR, Cut.driver_t]
    show rightImg _ (w'.xR j) t - _ = _
    rw [hj]
  · obtain ⟨j, hj⟩ := N5_1Full.mem_sites_left.1 h0L
    refine siteChk .left _ f1.ne (N5_1Full.mem_sites_left.2
      ⟨Fin.cast N15_1M.length_left_rw.symm j, ?_⟩)
    rw [hC.xL_eq, chartAL, Cut.driver_t]
    show -rightImg _ (-w'.xL j) t - _ = _
    rw [hj, neg_zero]

/-- **The contact step under a fixed past.** -/
theorem step_kernel (h41 : Local41 4) (hC : Cut w' a t) (hl : a.life = ⊤) (hT : Turned w w')
    (hw : w.ready) (h0L : (0 : ℝ) ∈ w'.sites .left) (h0R : (0 : ℝ) ∈ w'.sites .right)
    (Φ : Fam 4 w) {Ω' : Type} [MeasurableSpace Ω'] {μ : Measure Ω'} {h g : Ω' → HField}
    (hg : AEMeasurable g μ) (hlaw : μ.map g = (a.reword w' t).check.field 4)
    (hgm : ∀ᵐ ω ∂μ, g ω = pull (revChartInv a.toDrive.realDriver t) (h ω))
    (hgood : ∀ᵐ ω ∂μ, Φ.good (h ω)) :
    ∀ᵐ ω ∂μ, (graphPath 4 w (h ω)).run 1 = pole →
      exchange (pt (a.η t)) ∈ (graphPath 4 w (h ω)).trace := by
  have hB := hC.barrier hT hw h0L h0R
  have ht0 : (0 : ℝ) < t := NNReal.coe_pos.2 hC.pos
  have hW := hC.contD
  have hW0 := hC.zeroD
  have hη : InteractingSLE.IsLoewnerTrace a.toDrive.realDriver (fun s : ℝ => a.η s.toNNReal) := by
    have h1 := hC.gen.1
    rw [hl] at h1
    exact InteractingSLE.isLoewnerTrace_of_isGeneratingTrace h1
  have hreal : ∀ x : ℝ, x ≠ 0 → endL a t < x → x < endR a t →
      ∃ y : ℝ, y ≠ 0 ∧ ext a.toDrive.realDriver t ((-x⁻¹ : ℝ) : ℂ) = y ∧
        (-y⁻¹ ∈ w.marks ↔ x ∈ (a.reword w' t).check.marks) ∧
        (-y⁻¹ ∉ w.marks → w.heights 4 (-y⁻¹) = (a.reword w' t).check.heights 4 x) := by
    intro x hx h1 h2
    obtain ⟨y, hy, ⟨u, hu⟩, hf, hm, hh⟩ := hC.match_point hT hx h1 h2
    refine ⟨y, hy, ?_, hm, hh⟩
    have h3 := InteractingSLE.Theorem14.WalkNorm.extendFrom_fwdMap_real hη hW hW0 ht0.le hu
    rwa [hf, Complex.ofReal_re] at h3
  obtain ⟨F, hF, hψ, hmF⟩ := rev_sym hη hW hW0 ht0 hB.neg hB.pos fun x hx h1 h2 => by
    obtain ⟨y, hy, he, -⟩ := hreal x hx h1 h2
    exact ⟨y, hy, he⟩
  have hK := sym_koeI hB.neg hB.pos
  have hconf := isConformalBijection_revChartInv (s := (t : ℝ)) hW hW0 ht0.le
  have hmat : ∀ x : ℝ, |x| < 1 → ((F x).re ∈ w.marks ↔
      (koeI (endL a t) (endR a t) x).re ∈ (a.reword w' t).check.marks) ∧
      ((F x).re ∉ w.marks → w.heights 4 (F x).re =
        (a.reword w' t).check.heights 4 (koeI (endL a t) (endR a t) x).re) := by
    intro x hx
    by_cases h0 : x = 0
    · have hz1 : (F x).re = 0 := by rw [h0, Complex.ofReal_zero, hF.zero]; rfl
      have hz2 : (koeI (endL a t) (endR a t) x).re = 0 := by
        rw [h0, Complex.ofReal_zero, hK.zero]; rfl
      rw [hz1, hz2]
      have hz : ∀ v : Word, (0 : ℝ) ∈ v.marks := fun v => mem_insert _ _
      exact ⟨iff_of_true (hz _) (hz _), fun h => absurd (hz _) h⟩
    · have hxb := Sym.mem_ball_real.2 hx
      obtain ⟨h1, h2⟩ := koeI_real hB.neg hB.pos hx
      have hKx := hK.real_eq hx
      set ξ := (koeI (endL a t) (endR a t) x).re with hξ
      have hξ0 : ξ ≠ 0 := by
        intro h
        rw [h, Complex.ofReal_zero, ← hK.zero] at hKx
        have := hK.inj hxb (mem_ball_self one_pos) hKx
        exact h0 (Complex.ofReal_eq_zero.1 this)
      obtain ⟨y, hy, he, hm, hh⟩ := hreal ξ hξ0 h1 h2
      have h3 := hψ x hxb (Complex.ofReal_im x).ge
      rw [hKx, psi_real hξ0 hy he] at h3
      have h4 : (F x).re = -y⁻¹ := by
        rw [← OnePoint.coe_injective h3, Complex.ofReal_re]
      rw [h4]
      exact ⟨hm, hh⟩
  have hfin := pole_kernel h41 hw hB.ready hK hF (continuous_psi hη hW hW0 ht0) hψ hconf.1
    hconf.2.injOn (fun z hz => (hconf.2.mapsTo hz).1) (fun z hz hi => (hmF z hz hi).symm) hmat
    hB.ae_chart Φ hg hlaw hgm hgood
  filter_upwards [hfin] with ω hω hp
  have h1 := hω hp
  have h2 : ext a.toDrive.realDriver t 0 = a.η t := by
    have := InteractingSLE.WangWu.extendFrom_zero hη hW hW0 ht0.le
    rwa [Real.toNNReal_coe] at this
  rwa [psi_pole, h2] at h1

end IGBlueprint.Lib.ExtWangWuLevel

import IGBlueprint.Lib.N11_4ArcMiss
import IGBlueprint.Lib.N17_2Far

/-!
# Node 11.4: the two flanks are disjoint a little before the labels

A flank along the wall cannot reach a point of the half plane there. Two flanks with labels are the two shields of
a redrawing: the point lies on the central part of each, in the part which belongs to the compact family of the
shield label, and `Central.shields` separates the two families.
-/

set_option autoImplicit false

noncomputable section

namespace IGBlueprint.Lib.N11_4

open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4F

/-- The point of a flank with a shield label lies, in the coordinates of its box, on a member of the compact
family of the label. -/
theorem flankSep_member {J : Junction} (hJ : J.OK) {t : Side} (hw : J.e.wallValue (J.p.wall t) ≠ 0) {D d : ℝ}
    (hd0 : D ≤ d) (hd1 : d ≤ D + J.L) {c : Curve}
    (hu : Uses (J.A.edge J.h t) J.e (zoomEnd J.e d c))
    (hs : startIn (J.edgeK J.h t) J.e (20 * J.L) (15 * J.L) (centralPart (J.A.edge J.h t) J.e (zoomEnd J.e d c)))
    {q : Sph} (hq : q ∈ c.trace) (h1 : D - 10 * J.L ≤ J.e.sign * level q) (h2 : J.e.sign * level q ≤ D - 4 * J.L)
    {w : Sph} (hwq : w = dilation (Real.exp (J.e.sign * (-d))) q) (hdep : J.e.sign * level w = J.e.sign * level q + (-d))
    (hwh : w ∈ half) : ∃ y ∈ J.edgeK J.h t, w ∈ y.trace := by
  have hL : 0 < J.L := hJ.pos
  set z := zoomEnd J.e d c with hz
  have hwz : w ∈ z.trace := by
    have e : z = c.map (dilation (Real.exp (-(J.e.sign * d)))) := rfl
    rw [e, N62_6Fin.trace_map' (N17_2Rev.continuous_dilation (Real.exp_pos _)).continuousOn, hwq, mul_neg]
    exact mem_image_of_mem _ hq
  have hwa : w ∈ (J.e.outward z).trace := by
    unfold End.outward
    split
    · exact hwz
    · rw [N14_1.trace_rev_eq]; exact hwz
  have hval := hJ.valid.2.1 J.h t hw
  have hmar := (hval.2.2.2.2.2.1 z hu.1 hu.2.1 hu.2.2).1
  have hfrom : w ∈ (centralPart (J.A.edge J.h t) J.e z).trace := by
    rcases toV_fromV_cover hval.1 (J.e.outward z) hwa with h | h
    · have := (mem_near_iff J.e (-J.L) hwh).1 (hmar h)
      rw [hdep] at this
      linarith
    · exact h
  obtain ⟨s, hsI, hK, -, hlate⟩ := hs
  set g := centralPart (J.A.edge J.h t) J.e z with hg
  obtain ⟨u, huI, hu'⟩ := hfrom
  refine ⟨_, hK, ?_⟩
  rw [part_trace_eq g N11_3Fin.I0 hsI hsI.1]
  refine ⟨u, ⟨huI.1, ?_⟩, hu'⟩
  by_contra hus
  refine hlate u ⟨(not_le.1 hus).le, huI.2⟩ ?_
  rw [hu', mem_near_iff J.e _ hwh, hdep]
  linarith

/-- **The two flanks are disjoint a little before the labels.** -/
theorem flank_sep {J : Junction} (hJ : J.OK) {κ : Shape} {D H : ℝ} (hH : H ≤ D + J.L) {c : Side → Curve}
    (hc : ∀ t, halfChord (c t)) (hf : ∀ t, J.flankOK (J.flank κ t) t D H (c t)) {q : Sph} (hq : ∀ t, q ∈ (c t).trace)
    (hqh : q ∈ half) (h1 : D - 10 * J.L ≤ J.e.sign * level q) (h2 : J.e.sign * level q ≤ D - 4 * J.L) : False := by
  have hL : 0 < J.L := hJ.pos
  -- a flank along the wall does not reach `q`
  have hwall : ∀ t, J.flank κ t = none → False := by
    intro t ht
    have h := hf t
    rw [ht] at h
    have hmem : q ∈ closure t.physicalRay := by
      refine h ⟨hq t, (mem_near_iff J.e _ hqh).2 ?_⟩
      linarith
    have hdis : Disjoint half t.physicalRay := by
      rw [Set.disjoint_left]
      rintro p ⟨v, hv, rfl⟩ ⟨x, -, hx⟩
      have e : (x : ℂ) = v := OnePoint.coe_injective hx
      have hv' : 0 < v.im := hv
      rw [← e, Complex.ofReal_im] at hv'
      exact lt_irrefl _ hv'
    exact Set.disjoint_left.1 (hdis.closure_right N17_2Far.isOpen_half) hqh hmem
  have hlab : ∀ t, J.flank κ t = some (J.edgePiece t) ∧ J.e.wallValue (J.p.wall t) ≠ 0 := by
    intro t
    cases κ with
    | redraw =>
      by_cases hw : J.e.wallValue (J.p.wall t) ≠ 0
      · exact ⟨ite_eq_left hw, hw⟩
      · exact (hwall t (ite_eq_right hw)).elim
    | walk s => exact (hwall s (ite_eq_left rfl)).elim
    | free => exact (hwall t rfl).elim
  -- two shields
  set o : ℝ := ((max J.a J.b : ℕ) : ℝ) * J.L with ho
  have ho0 : 0 ≤ o := mul_nonneg (Nat.cast_nonneg _) hL.le
  have ho1 : o ≤ J.L := by
    have h : max J.a J.b ≤ 1 := max_le hJ.small.1 hJ.small.2.1
    have h' : ((max J.a J.b : ℕ) : ℝ) ≤ 1 := by exact_mod_cast h
    calc o ≤ 1 * J.L := mul_le_mul_of_nonneg_right h' hL.le
      _ = J.L := one_mul _
  obtain ⟨-, -, -, -, hwh⟩ := dil_half_pt hqh (J.e.sign * (-(D + o)))
  set w := dilation (Real.exp (J.e.sign * (-(D + o)))) q with hwq
  have hdep : J.e.sign * level w = J.e.sign * level q + (-(D + o)) := depth_dil J.e _ hqh
  have hmem : ∀ t, ∃ y ∈ J.edgeK J.h t, w ∈ y.trace := by
    intro t
    have h := hf t
    rw [(hlab t).1] at h
    exact flankSep_member hJ (hlab t).2 (d := D + o) (by linarith) (by linarith) h.1 h.2 (hq t) h1 h2 hwq hdep hwh
  obtain ⟨y, hy, hwy⟩ := hmem Side.left
  obtain ⟨y', hy', hwy'⟩ := hmem Side.right
  have hsep := (hJ.central.shields J.i J.h J.j J.a J.b hJ.fits Side.left Side.right (by decide)
    (hlab Side.left).2 (hlab Side.right).2 y hy y' hy').1
  -- the point in the logarithmic coordinate
  obtain ⟨v, hv, hwv⟩ := hwh
  have hv' : 0 < v.im := hv
  have hv0 : v ≠ 0 := by
    rintro rfl
    exact lt_irrefl (0 : ℝ) hv'
  have hlog : logPoint (Complex.log v) = w := by
    rw [← hwv]
    show pt (Complex.exp (Complex.log v)) = pt v
    rw [Complex.exp_log hv0]
  have hS : Complex.log v ∈ Sclosed := by
    refine ⟨?_, ?_⟩
    · rw [Complex.log_im]; exact Complex.arg_nonneg_iff.2 hv'.le
    · rw [Complex.log_im]; exact Complex.arg_le_pi _
  have hre : |(Complex.log v).re| ≤ 20 * J.L := by
    have e : (Complex.log v).re = level w := by
      rw [Complex.log_re, ← hwv]; rfl
    have s2 : |J.e.sign| = 1 := by
      cases J.e <;> simp [End.sign]
    have : |J.e.sign * level w| ≤ 11 * J.L := by
      rw [hdep, abs_le]
      constructor <;> linarith
    rw [abs_mul, s2, one_mul] at this
    rw [e]
    linarith
  have hin : ∀ y : Curve, w ∈ y.trace → Complex.log v ∈ inBand (20 * J.L) y := by
    intro y h
    refine ⟨⟨hS, ?_⟩, hre⟩
    rw [hlog]
    exact h
  have := hsep _ (hin y hwy) _ (hin y' hwy')
  rw [sub_self, norm_zero] at this
  exact absurd hJ.central.pos (not_lt.2 this)

end IGBlueprint.Lib.N11_4

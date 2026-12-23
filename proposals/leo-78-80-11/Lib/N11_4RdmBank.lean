import IGBlueprint.Lib.S2_N11_4GateGeom
import IGBlueprint.Lib.N11_4PokGeo
import IGBlueprint.Lib.N11_4CrlDep

/-!
# Node 11.4: banks and marks after a departure of the redrawn chord

The word has one mark on each side, at `0`. After a simple departure:
* `beyond_zero`: where the chart leaves the closed ray of a side, the accumulated weight of that side is `0`;
* `marks_base`: every mark other than `0` sits at the base `0`;
* `depart_bound`, `tip_open`: the size of the departure, and an open set of the box round its tip.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.R11w.Rdm

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Protected IGBlueprint.Lib.N11_4Gate
open IGBlueprint.Lib.N11_4ProtectedStroke IGBlueprint.Lib.N13_1Fin IGBlueprint.Lib.StrongMarkov IGBlueprint.Lib.LiftedFuture
open InteractingSLE InteractingSLE.MartChar.RealFlow
open IGBlueprint.Lib.N11_4Pok

variable {w : Word} {c : Stage} {t : ℝ≥0}

/-- Before the image of the base the accumulated weight is `0`. -/
theorem beyond_zero (hord : w.ordered) (hc : c ∈ GoodSt) (hm : c ∈ wordM w) (ht : 0 < t) {s : Side} {u : ℝ}
    (hu : u ∈ s.ray) (hv : segChart (c.segment t) (realPt u) ∉ closure s.physicalRay) :
    (c.reword w t).cum s |u| = 0 := by
  have hn : ¬ (rightImg (fun r => s.sign * c.toDrive.realDriver r) 0 t -
      s.sign * c.toDrive.realDriver t ≤ s.sign * u) := fun h => hv (N11_4GateGeom.bank_beyond hc ht s u h)
  refine cum_none fun a ha => ?_
  have hW := realDriver_cont hc.2.2.1.1
  have ht0 := NNReal.coe_nonneg t
  have hWt : c.toDrive.realDriver t = c.W t := by
    show c.W (t : ℝ).toNNReal = c.W t
    rw [Real.toNNReal_coe]
  obtain ⟨hL, hR'⟩ := N11_4GateGeom.force_all hc hm t
  have habs : |u| = s.sign * u := by
    have h9 : 0 < s.sign * u := hu
    cases s
    · have e : Side.left.sign = -1 := rfl
      rw [e, neg_one_mul] at h9 ⊢
      exact abs_of_neg (by linarith)
    · have e : Side.right.sign = 1 := rfl
      rw [e, one_mul] at h9 ⊢
      exact abs_of_pos h9
  rw [habs]
  refine (not_le.1 hn).trans_le ?_
  cases s
  · have e : Side.left.sign = -1 := rfl
    simp only [e, neg_one_mul]
    obtain ⟨i, hi⟩ := List.mem_iff_get.1 ha
    have hai : a.1 = (c.reword w t).xL i := by rw [← hi]; rfl
    have h1' := rightImg_mono_index (w := fun r => -c.toDrive.realDriver r) hW.neg ht0
      (show (0 : ℝ) ≤ -w.xL (Fin.cast N15_1M.length_left_rw i) from neg_nonneg.2 (hord.2.1 _))
    have hle := le_rightImg (w := fun r => -c.toDrive.realDriver r) hW.neg 0 ht0
    have h2 : a.1 = -rightImg (fun r => -c.toDrive.realDriver r)
        (-w.xL (Fin.cast N15_1M.length_left_rw i)) t - c.W t := by
      rw [hai]
      refine (N15_1M.xL_rw i).trans ?_
      rw [hL]
    rw [h2, ← hWt, abs_of_nonpos (by linarith)]
    linarith
  · have e : Side.right.sign = 1 := rfl
    simp only [e, one_mul]
    obtain ⟨j, hj⟩ := List.mem_iff_get.1 ha
    have haj : a.1 = (c.reword w t).xR j := by rw [← hj]; rfl
    have h1' := rightImg_mono_index (w := c.toDrive.realDriver) hW ht0
      (show (0 : ℝ) ≤ w.xR (Fin.cast N15_1M.length_right_rw j) from hord.2.2.2 _)
    have hle := le_rightImg (w := c.toDrive.realDriver) hW 0 ht0
    have h2 : a.1 = rightImg c.toDrive.realDriver (w.xR (Fin.cast N15_1M.length_right_rw j)) t -
        c.W t := by
      rw [haj]
      refine (N15_1M.xR_rw j).trans ?_
      rw [hR']
    rw [h2, ← hWt, abs_of_nonneg (by linarith)]
    linarith

/-- The word with one mark on each side has its marks at `0`. -/
theorem adjacent_marks {a b m : ℝ} (hm : m ∈ (Word.adjacent a b).marks) : m = 0 := by
  rcases mem_marks hm with h | ⟨s, q, hq, rfl⟩
  · exact h
  · cases s <;> exact congrArg Prod.fst (List.mem_singleton.1 hq)

/-- After a simple departure every mark of that word other than `0` sits at the base. -/
theorem marks_base {a b : ℝ} (hord : (Word.adjacent a b).ordered) (hc : c ∈ GoodSt)
    (hm : c ∈ wordM (Word.adjacent a b)) (ht : 0 < t) (hs : Stub (c.segment t)) {m : ℝ}
    (hmm : m ∈ (c.reword (Word.adjacent a b) t).marks) (hm0 : m ≠ 0) :
    segChart (c.segment t) (realPt m) = pt 0 := by
  have hoh := N11_4GateGeom.mark_off_half hord hc hm ht hmm hm0
  rcases N11_4GateGeom.bank_marks hord hc hm ht hmm hm0 with h | ⟨m₀, hm₀, he⟩
  · obtain ⟨r, hr, e⟩ := h
    rcases hr.1.eq_or_lt with h0 | h0
    · rw [← e, ← h0]
      exact hs.start
    · exact absurd (e ▸ hs.sub ⟨r, ⟨h0, hr.2⟩, rfl⟩) hoh
  · rw [he, adjacent_marks hm₀]
    show pt ((0 : ℝ) : ℂ) = pt 0
    rw [Complex.ofReal_zero]

/-- The size of a departure at the lower end, seen in the coordinates of the chord. -/
theorem depart_bound {J : Junction} (hJ : J.OK) (hbot : J.e = .bottom) {h : ℝ} (hpos : 0 ≤ h) {u P : Curve}
    (hfu : (box₀ J).front u) (hPu : P = zoomEnd J.e (-h) u) (hP : P.trace ⊆ closure half) :
    ∀ q ∈ P.trace, ∃ z : ℂ, q = pt z ∧ ‖z‖ ≤ Real.exp (max (4 * J.L) J.H) := by
  have hV : N11_4R.boxValid (box₀ J) J.N J.H := (hJ.models.midBox J.i).valid
  have hdc : Continuous (dilation (Real.exp h)) := N17_2Rev.continuous_dilation (Real.exp_pos _)
  have huz : u = zoomEnd J.e h P := by rw [hPu, zoom_neg_cancel]
  have huy' : u = P.map (dilation (Real.exp h)) := by
    rw [huz, zoom_apply, hbot]
    show P.map (dilation (Real.exp (-((-1) * h)))) = _
    rw [neg_one_mul, neg_neg]
  have hut : u.trace = dilation (Real.exp h) '' P.trace := by rw [huy', N62_6Fin.trace_map' hdc.continuousOn]
  have huc : u.trace ⊆ closure half := by
    rw [hut]
    rintro _ ⟨q, hq, rfl⟩
    have hm' : MapsTo (dilation (Real.exp h)) half half := (N11_4ProtectedStroke.extended_dil (Real.exp_pos h)).1.2.2.1.mapsTo
    exact hm'.closure hdc (hP hq)
  have hbroad : ∀ i, i < (box₀ J).outer.n → (box₀ J).outer.patch i ∩ closure half ⊆ End.bottom.near (-(4 * J.L)) := by
    have e : (box₀ J).outer = (J.A.mid J.i).broad := (hJ.models.midBox J.i).outer
    have T := ((hJ.models.midThrough J.i).1).banks
    rw [hbot] at T
    rw [e]
    exact T
  intro q hq
  have h9 : dilation (Real.exp h) q ∈ u.trace := hut ▸ mem_image_of_mem _ hq
  obtain ⟨z, hz, hn⟩ := front_bound hV hbroad hfu huc _ h9
  have hn := hn.trans (max_le (Real.exp_le_exp.2 (le_max_left _ _)) (Real.exp_le_exp.2 (le_max_right _ _)))
  induction q using OnePoint.rec with
  | infty => exact absurd hz.symm (OnePoint.coe_ne_infty z)
  | coe q =>
    have e : ((Real.exp h : ℝ) : ℂ) * q = z := OnePoint.coe_injective hz
    refine ⟨q, rfl, le_trans ?_ hn⟩
    rw [← e, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos h).le]
    exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp hpos)

/-- The tip of a front has an open neighbourhood in the box. -/
theorem tip_open {J : Junction} (hJ : J.OK) {u : Curve} (hfu : (box₀ J).front u) :
    ∃ O : Set Sph, IsOpen O ∧ O ⊆ (box₀ J).box.area ∧ u.finish ∈ O := by
  have hV : N11_4R.boxValid (box₀ J) J.N J.H := (hJ.models.midBox J.i).valid
  obtain ⟨η, hη, -, hpatch0, hfin⟩ := (hJ.models.midInner J.i).corridor
  have hpatch : (box₀ J).small.patch 0 = (box₀ J).box.F '' tipPatch η := hpatch0
  have hsmall : (box₀ J).small.valid := hV.2.2.2.2.1
  refine ⟨(box₀ J).box.F '' tipPatch η, ?_, ?_, ?_⟩
  · rw [← hpatch]
    exact hsmall.2 0 hsmall.1
  · refine image_mono fun z hz => ?_
    obtain ⟨⟨r0, r1⟩, i0⟩ := hz
    have : 0 ≤ |z.im| := abs_nonneg _
    have hη' : |z.im| < 1 - η := i0
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    linarith [hη.1]
  · have e : (box₀ J).box.toW u = u := hfu.1.symm
    have ecr : (box₀ J).box.crossing u = (u.rev.through (box₀ J).box.v).rev := by
      simp only [EndBox.crossing, e]
    have hcf : ((box₀ J).box.crossing u).finish = u.finish := by
      rw [ecr, N9_4Fin.finish_rev', N37_4Fin.through_start]
      exact N1_1J.part_start u 1 0
    have h9 := hfin _ hfu.2.2.1
    rw [← hcf, ← hpatch]
    exact h9

end IGBlueprint.R11w.Rdm

end

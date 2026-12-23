import IGBlueprint.Lib.N11_4RdmBank
import IGBlueprint.Lib.N11_4CrlCore

/-!
# Node 11.4: the flanks of the redrawn chord at both ends, and a chord which passes the test

* `flanks_tied`: two shields which pass the test of the walks are flanks of the junction of the copy, at either end.
* `passes_area`: a chord through a box has a point of its open trace on the box.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.R11w.Rdm

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Protected IGBlueprint.Lib.N11_4Gate
open IGBlueprint.Lib.N11_4ProtectedStroke IGBlueprint.R11w.Crl

theorem outward_trace (e : End) (c : Curve) : (e.outward c).trace = c.trace := by
  cases e
  · rfl
  · exact N14_1.trace_rev_eq c

/-- An inactive shield runs along the wall in the window of an end. -/
theorem idle_end {p : Profile} {e : End} {R : ℝ} {w : Walks} (h : w.uninterrupted p e R) {t : Side}
    (h0 : e.wallValue (p.wall t) = 0) : (walkArc w t false).trace ∩ e.near R ⊆ closure t.physicalRay := by
  obtain ⟨-, h2, h3, -⟩ := h t
  rintro z ⟨hz, hR⟩
  exact (h2 h0.le).1 ⟨trace_visits (h3 h0) ⟨by rw [outward_trace]; exact hz, hR⟩, hR⟩

/-- **The shields are flanks of the junction**, at either end. -/
theorem flanks_tied {J : Junction} (hJ : J.OK) {A : Labels} {p : Profile} {e : End} {L : ℝ} (eA : J.A = A) (ep : J.p = p)
    (ee : J.e = e) (eL : J.L = L) {h : Fin A.w} (eh : (h : ℕ) = J.h) {H D : ℝ} (eH : H = J.deep D) {w : Walks}
    (hw : w.proper) (hfit : A.shieldOK p e L h H w) :
    ∀ t : Side, J.flankOK (J.flank .redraw t) t D (D + J.a * J.L) (t.select (shields w).1 (shields w).2) := by
  subst eA ep ee eL eH
  have eh' : h = J.h := Fin.ext eh
  subst eh'
  have arc : ∀ t : Side, walkArc w t false = t.select (shields w).1 (shields w).2 := by
    intro t; cases t <;> rfl
  refine flanks_of_fit hJ hw.1 (fun t ht => arc t ▸ hfit.2 t ht) fun t ht => ?_
  have h := idle_end hfit.1 (t := t) ht
  rw [arc] at h
  refine (inter_subset_inter_right _ (near_mono' _ ?_)).trans h
  show D + ((max J.a J.b : ℕ) : ℝ) * J.L - 40 * J.L ≤ _
  have hL := hJ.pos
  have hab : ((max J.a J.b : ℕ) : ℝ) ≤ 1 := by exact_mod_cast max_le hJ.small.1 hJ.small.2.1
  have ha0 : (0 : ℝ) ≤ J.a := Nat.cast_nonneg _
  nlinarith

theorem through_sub (c : Curve) (Z : Set Sph) : (c.through Z).trace ⊆ c.trace := by
  obtain ⟨s, hs, e⟩ := N11_3Fin.through_pre c Z
  rw [← e, N15_1.trace_part c le_rfl hs.1 hs.2]
  rintro _ ⟨r, hr, rfl⟩
  exact ⟨r, ⟨hr.1, hr.2.trans hs.2⟩, rfl⟩

/-- A chord which passes a box in the half plane has a point of its open trace on it. -/
theorem passes_area {B : EndBox} (hB : B.valid) {e : End} {r : ℝ} {x : Curve} (hx : halfChord x)
    (h : B.passes (e.outward (zoomEnd e r x))) :
    ∃ q ∈ x.openTrace, dilation (Real.exp (-(e.sign * r))) q ∈ B.area := by
  set c := e.outward (zoomEnd e r x) with hc
  obtain ⟨-, ⟨-, hv, -⟩, -⟩ := h
  have hd := cont_zoom e r
  have m : (B.crossing c).start ∈ c.trace := by
    have h1 : (B.crossing c).start ∈ (B.crossing c).trace := ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    have h2 : (B.crossing c).trace ⊆ c.trace := by
      show (((B.toW c).rev.through B.v).rev).trace ⊆ _
      rw [N14_1.trace_rev_eq]
      refine (through_sub _ _).trans ?_
      rw [N14_1.trace_rev_eq]
      exact through_sub _ _
    exact h2 h1
  rw [hc, outward_trace, zoom_apply, N62_6Fin.trace_map' hd.continuousOn] at m
  obtain ⟨q, hq, eq⟩ := m
  have ha : dilation (Real.exp (-(e.sign * r))) q ∈ B.area := by
    rw [eq]
    exact image_mono (sep_subset _ _) hv
  refine ⟨q, ?_, ha⟩
  have hh := hB.2.2 ha
  rcases N9_3Fin.trace_split x hq with h | h | h
  · exact h
  · exfalso
    rw [h, hx.1] at hh
    have e0 : dilation (Real.exp (-(e.sign * r))) (pt 0) = pt 0 := by
      show pt (_ * 0) = pt 0
      rw [mul_zero]
    rw [e0] at hh
    exact N15_1.pt_notMem_half (z := 0) rfl hh
  · exfalso
    rw [h, hx.2.1] at hh
    exact N15_1.pole_notMem_half hh

end IGBlueprint.R11w.Rdm

end

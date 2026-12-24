import IGBlueprint.Lib.N78_1FinUqd
import IGBlueprint.Lib.N78_LshFinEnd

/-!
# `LiftShift` of 78.1

The crossing pair of a cut and the crossing pair of the same cut turned by `k` differ by `k` turns. For each path of the pair both lifts
have the same image, the piece of the line between the stub and the outer edge; `shifted` compares them. The heights of the tip
are avoided by `ordered`, and `0` is met by both lines only at their start.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N78_LshFin
open IGBlueprint.E3

/-- What `crossing` says on one path. -/
theorem good_of {I : AnnularCut} {x B : DirectedPair} (h : crossProp I x B) : Good I B.1 ∧ Good I B.2 := by
  obtain ⟨⟨⟨h1, -⟩, -⟩, p1, p2, -⟩ := h
  obtain ⟨a1, -, a2, a3, a4, a5⟩ := h1 false
  obtain ⟨b1, -, b2, b3, b4, b5⟩ := h1 true
  exact ⟨⟨a1, a2, a3, a4, p1, fun j => a5 j false⟩, ⟨b1, b2, b3, b4, p2, fun j => b5 j false⟩⟩

theorem turn_good {I : AnnularCut} {k : ℤ} {B : Curve} (h : Good (turnCut I k) B) : Good I B := by
  refine ⟨h.simple, h.finish, h.strip, h.first, h.fin, fun j => ?_⟩
  have h1 := h.turned (j - k)
  have e : deck (j - k) (value ((turnCut I k).start false)) = deck j (value (I.start false)) := by
    show deck (j - k) (((I.driver + k * fullTurn : ℝ) : ℂ) * Complex.I) = deck j ((I.driver : ℂ) * Complex.I)
    unfold deck; push_cast; ring
  rwa [e] at h1

theorem stub_start {e : PlaneRay} (he : e.generated) (T : ℝ) : (e.prefixTo T).run 0 = pt 0 := by
  obtain ⟨φ, hm, -, hmaps, hsurj, hrun⟩ := stub_clock he T
  obtain ⟨s, hs, h⟩ := hsurj 0 ⟨le_rfl, zero_le_one⟩
  have h0 : φ 0 = 0 := le_antisymm ((hm ⟨le_rfl, zero_le_one⟩ hs hs.1).trans_eq h) (hmaps ⟨le_rfl, zero_le_one⟩).1
  rw [← h0, hrun 0 ⟨le_rfl, zero_le_one⟩]
  simp [stubFn]

/-- `0` is met at the start only. -/
theorem zero_inside {A : Curve} (hA : A ∈ properCurves) {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) : A.run r ≠ pt 0 := fun h =>
  disjoint_left.1 hA.2.2 ⟨r, hr, rfl⟩ (Or.inl h)

theorem starts {I : AnnularCut} {k : ℤ} {A B : Curve} {s : Bool} (h : A.start = I.start s) (h' : B.start = (turnCut I k).start s) :
    value (B.run 0) = value (A.run 0) + (k * fullTurn : ℝ) * Complex.I := by
  change A.run 0 = _ at h
  change B.run 0 = _ at h'
  rw [h, h']
  cases s
  · show (((I.driver + k * fullTurn : ℝ) : ℂ)) * Complex.I = (I.driver : ℂ) * Complex.I + _
    push_cast; ring
  · show (((I.force + k * fullTurn : ℝ) : ℂ)) * Complex.I = (I.force : ℂ) * Complex.I + _
    push_cast; ring

/-- The mark is read at the same point after a turn. -/
theorem mark_turn (I : AnnularCut) (k : ℤ) :
    (turnCut I k).logPoint ((turnCut I k).force * Complex.I) = I.logPoint (I.force * Complex.I) := by
  show I.logPoint (((I.force + k * fullTurn : ℝ) : ℂ) * Complex.I) = _
  rw [turn_height, logPoint_turn]

/-- **B1: `LiftShift`.** -/
theorem _root_.IGBlueprint.E3.liftShift : LiftShift := by
  intro o x s hx1 hx2 _ I k B B' hI hB hB'
  obtain ⟨-, -, -, hmk, hsep, hsm, -⟩ := hI
  have hn : Numbers I := ⟨hmk, hsep, hsm⟩
  obtain ⟨e, he, hse, -⟩ := hmk.2.2.2.2.2.2.2.1
  obtain ⟨μ, H⟩ := banks hmk hsep hsm (fun u v huv => noArc hn huv) (by rw [hse]; exact noRetrace_prefix he _)
  have s0 : I.stub.run 0 = pt 0 := by rw [hse]; exact stub_start he _
  obtain ⟨g1, g2⟩ := good_of hB
  obtain ⟨g1', g2'⟩ := good_of hB'
  obtain ⟨-, -, -, ⟨e1, i1⟩, ⟨e2, i2⟩, -⟩ := hB
  obtain ⟨-, -, -, ⟨e1', i1'⟩, ⟨e2', i2'⟩, -⟩ := hB'
  have G1' : Good I B'.1 := turn_good g1'
  have G2' : Good I B'.2 := turn_good g2'
  have E1' : B'.1.map (I.logPoint ∘ value) = x.1.part (x.1.firstTime {I.stub.finish}) (x.1.firstTime (frontier I.outer.region)) := e1'
  have E2' : B'.2.map (I.logPoint ∘ value) = x.2.part (x.2.firstTime {I.logPoint (I.force * Complex.I)})
      (x.2.firstTime (frontier I.outer.region)) := by
    rw [← mark_turn I k]; exact e2'
  have u := fun (c : Curve) (K : Set Sph) => N4_1.firstTime_mem c K
  have n1 := ends_ne H hmk g1 e1
  have n2 := ends_ne H hmk g2 e2
  refine Prod.ext ?_ ?_
  · exact shifted H hmk g1 G1' e1 E1' (fun r hr => by rw [s0]; exact zero_inside hx1 (inside_unit (u _ _) (u _ _) n1 hr)) (starts i1 i1')
  · exact shifted H hmk g2 G2' e2 E2' (fun r hr => by rw [s0]; exact zero_inside hx2 (inside_unit (u _ _) (u _ _) n2 hr)) (starts i2 i2')

end IGBlueprint.Lib.N78_LshFin

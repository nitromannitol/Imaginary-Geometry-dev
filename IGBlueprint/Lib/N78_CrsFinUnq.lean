import IGBlueprint.Lib.N78_1FinUqd
import IGBlueprint.Lib.N78_LshFinEnd
import IGBlueprint.Lib.N78_CcdFinCrs

/-!
# 78.1, `crossing_select`: a cut has at most one crossing pair

`cross_unique`: for a marked, separated cut with `stubMark` and two proper paths there is at most one pair `B` with `crossProp I x B` (written `CrsP`, the same
words). No condition on the tip is needed (`CutGood` is not used).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N78_CrsFin

open IGBlueprint IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N78_LshFin
open IGBlueprint.Lib.N78_CcdFin (CrsP)

/-- What `crossing` says on one path. -/
theorem good_of {I : AnnularCut} {x B : DirectedPair} (h : CrsP I x B) : Good I B.1 ∧ Good I B.2 := by
  obtain ⟨⟨⟨h1, -⟩, -⟩, p1, p2, -⟩ := h
  obtain ⟨a1, -, a2, a3, a4, a5⟩ := h1 false
  obtain ⟨b1, -, b2, b3, b4, b5⟩ := h1 true
  exact ⟨⟨a1, a2, a3, a4, p1, fun j => a5 j false⟩, ⟨b1, b2, b3, b4, p2, fun j => b5 j false⟩⟩

theorem stub_start {e : PlaneRay} (he : e.generated) (T : ℝ) : (e.prefixTo T).run 0 = pt 0 := by
  obtain ⟨φ, hm, -, hmaps, hsurj, hrun⟩ := stub_clock he T
  obtain ⟨s, hs, h⟩ := hsurj 0 ⟨le_rfl, zero_le_one⟩
  have h0 : φ 0 = 0 := le_antisymm ((hm ⟨le_rfl, zero_le_one⟩ hs hs.1).trans_eq h) (hmaps ⟨le_rfl, zero_le_one⟩).1
  rw [← h0, hrun 0 ⟨le_rfl, zero_le_one⟩]
  simp [stubFn]

/-- `0` is met at the start only. -/
theorem zero_inside {A : Curve} (hA : A ∈ properCurves) {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) : A.run r ≠ pt 0 := fun h =>
  disjoint_left.1 hA.2.2 ⟨r, hr, rfl⟩ (Or.inl h)

/-- **At most one crossing pair.** -/
theorem cross_unique {I : AnnularCut} {x B B' : DirectedPair} (hx1 : x.1 ∈ properCurves) (hx2 : x.2 ∈ properCurves) (hmk : I.marked)
    (hsep : I.separated) (hsm : I.stubMark) (hB : CrsP I x B) (hB' : CrsP I x B') : B' = B := by
  have hn : Numbers I := ⟨hmk, hsep, hsm⟩
  obtain ⟨e, he, hse, -⟩ := hmk.2.2.2.2.2.2.2.1
  obtain ⟨μ, H⟩ := banks hmk hsep hsm (fun u v huv => noArc hn huv) (by rw [hse]; exact noRetrace_prefix he _)
  have s0 : I.stub.run 0 = pt 0 := by rw [hse]; exact stub_start he _
  obtain ⟨g1, g2⟩ := good_of hB
  obtain ⟨g1', g2'⟩ := good_of hB'
  obtain ⟨-, -, -, ⟨e1, i1⟩, ⟨e2, i2⟩, -⟩ := hB
  obtain ⟨-, -, -, ⟨e1', i1'⟩, ⟨e2', i2'⟩, -⟩ := hB'
  have u := fun (c : Curve) (K : Set Sph) => N4_1.firstTime_mem c K
  have n1 := ends_ne H hmk g1 e1
  have n2 := ends_ne H hmk g2 e2
  have st : ∀ {A A' : Curve} {q : Sph}, A.start = q → A'.start = q →
      value (A'.run 0) = value (A.run 0) + (((0:ℤ):ℝ) * fullTurn : ℝ) * Complex.I := fun {A A' q} h h' => by
    change A.run 0 = q at h
    change A'.run 0 = q at h'
    rw [h, h']; simp
  refine Prod.ext ?_ ?_
  · rw [← liftShift_zero B.1]
    exact shifted H hmk g1 g1' e1 e1' (fun r hr => by rw [s0]; exact zero_inside hx1 (inside_unit (u _ _) (u _ _) n1 hr)) (st i1 i1')
  · rw [← liftShift_zero B.2]
    exact shifted H hmk g2 g2' e2 e2' (fun r hr => by rw [s0]; exact zero_inside hx2 (inside_unit (u _ _) (u _ _) n2 hr)) (st i2 i2')

end IGBlueprint.Lib.N78_CrsFin

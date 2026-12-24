import IGBlueprint.Lib.N78_MsePts
import IGBlueprint.Lib.N78_MsgPnt
import IGBlueprint.Lib.N78_MsgAvg
import IGBlueprint.Lib.N30_2ComponentTest
import InteractingSLE.Spec.Supplement.GW3LawJointIndep

/-!
# Node 78.1, `GreenStep`

The covariance of two averages in an attached open set is their covariance in one component, or `0`. In a component it is the double mean of the Green function
(`LQGMetric.zeroGFFTestCov_eq_green`), which `green_le` and `green_small` bound.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real ENNReal NNReal
open QuantumZipper (greenH)
open SupercriticalConformalCovariance (IsConformalBijection)
open QuantumZipper.CA.Koebe (koebeCovConst koebeDistExp koebeCovConst_pos koebeDistExp_pos)

namespace IGBlueprint.Lib.N78_Msg

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib.N78_Mse

variable {U : Set ℂ} {y z : ℂ} {r s : ℝ}

theorem tst_av (hr : 0 < r) (hB : closedBall y r ⊆ points hWin) : ⇑(tst y r) = av y r := by
  unfold tst
  rw [dite_eq_left (show 0 < r ∧ closedBall y r ⊆ points hWin from ⟨hr, hB⟩)]
  rfl

/-- A ball in `U` is in the component of its centre. -/
theorem ball_comp (hr : 0 < r) (hB : closedBall y r ⊆ U) : closedBall y r ⊆ connectedComponentIn U y :=
  (convex_closedBall y r).isPreconnected.subset_connectedComponentIn (mem_closedBall_self hr.le) hB

/-- The covariance in a component. -/
theorem cov_comp (hU : IsOpen U) (hUH : U ⊆ QuantumZipper.H) (hA : Att U) (hy : y ∈ U) (hr : 0 < r) (hs : 0 < s)
    (hB : closedBall y r ⊆ connectedComponentIn U y) (hB' : closedBall z s ⊆ connectedComponentIn U y) :
    ∃ m : ℂ → ℂ, IsConformalBijection m (connectedComponentIn U y) QuantumZipper.H ∧
      greenCov U (tst y r) (tst z s) = ∫ p, av y r p.1 * av z s p.2 * greenH (m p.1) (m p.2) ∂((volume : Measure ℂ).prod volume) := by
  set D := connectedComponentIn U y with hD
  have hDU : D ⊆ U := connectedComponentIn_subset _ _
  have hDH : D ⊆ QuantumZipper.H := hDU.trans hUH
  have hDo : IsOpen D := hU.connectedComponentIn
  obtain ⟨φ, hφ, -⟩ := InteractingSLE.exists_isConformalBijection_ball hDo (isConnected_connectedComponentIn_iff.2 hy) (simply_comp hU hUH hA hy)
    (InteractingSLE.RLC.RetZone.ne_univ_of_subset_H hDH) (mem_connectedComponentIn hy)
  have hm := InteractingSLE.isConformalBijection_comp InteractingSLE.isConformalBijection_cayleyInv hφ
  refine ⟨_, hm, ?_⟩
  have e1 := tst_av (y := y) hr (hB.trans hDH)
  have e2 := tst_av (y := z) hs (hB'.trans hDH)
  let V : TopologicalSpace.Opens ℂ := ⟨D, hDo⟩
  let f : LQGMetric.TestOn V := ⟨tst y r, (tst y r).contDiff, (tst y r).hasCompactSupport, by rw [e1]; exact (av_supp hr).trans hB⟩
  let g : LQGMetric.TestOn V := ⟨tst z s, (tst z s).contDiff, (tst z s).hasCompactSupport, by rw [e2]; exact (av_supp hs).trans hB'⟩
  have h1 := LQGMetric.zeroGFFTestCov_eq_green (V := V) hDH ((InteractingSLE.isConformalBijection_iff_isConformalOnto hDo).1 hm) f g
  have h2 : greenCov U (tst y r) (tst z s) = greenCov D (tst y r) (tst z s) :=
    InteractingSLE.Theorem14.GW3Joint.zeroGFFTestCov_eq_of_split hDo (N30_2ComponentTest.isOpen_diff_connectedComponentIn hU y) hDU f.tsupport_subset g.tsupport_subset
  rw [h2]
  refine h1.trans ?_
  show ∫ p : ℂ × ℂ, (tst y r) p.1 * (tst z s) p.2 * _ ∂_ = _
  rw [e1, e2]

/-- A ball off the component. -/
theorem cov_off (hU : IsOpen U) (hUH : U ⊆ QuantumZipper.H) (hr : 0 < r) (hs : 0 < s) (hB : closedBall y r ⊆ U) (hB' : closedBall z s ⊆ U)
    (hz : z ∉ connectedComponentIn U y) : greenCov U (tst y r) (tst z s) = 0 := by
  have hDU : connectedComponentIn U y ⊆ U := connectedComponentIn_subset _ _
  refine InteractingSLE.Theorem14.GW3Joint.zeroGFFTestCov_eq_zero_of_split hU hUH hU.connectedComponentIn (N30_2ComponentTest.isOpen_diff_connectedComponentIn hU y) hDU
    (tst y r).continuous (tst y r).hasCompactSupport ?_ (tst z s).continuous (tst z s).hasCompactSupport ?_
  · rw [tst_av hr (hB.trans hUH)]; exact (av_supp hr).trans (ball_comp hr hB)
  · rw [tst_av hs (hB'.trans hUH)]
    refine (av_supp hs).trans fun w hw => ⟨hB' hw, fun h => hz ?_⟩
    have h1 := ball_comp hs hB' hw
    rw [connectedComponentIn_eq h, ← connectedComponentIn_eq h1]
    exact mem_connectedComponentIn (hB' (mem_closedBall_self hs.le))

/-- **`GreenStep`.** -/
theorem greenStep : GreenStep := by
  intro c hc
  refine ⟨1 + A0 * 2 * Kb / c, fun U hU hUH hA => ⟨fun y r hr hB hcr => ?_, fun y r hr hB p hp ε hε => ?_⟩⟩
  · -- the variance
    have hy : y ∈ U := hB (mem_closedBall_self hr.le)
    have hBD := ball_comp hr hB
    have hne : U ≠ univ := InteractingSLE.RLC.RetZone.ne_univ_of_subset_H hUH
    obtain ⟨m, hm, he⟩ := cov_comp hU hUH hA hy hr hr hBD hBD
    rw [he]
    have hd : infDist y (connectedComponentIn U y)ᶜ = room U y := InteractingSLE.LocalSets.infDist_compl_connectedComponentIn hU hne hy
    have hrd : r ≤ room U y := InteractingSLE.GFF.le_infDist_of_ball_subset hne (ball_subset_closedBall.trans hB)
    have hA0 := A0_pos
    have hK := Kb_pos
    have hd0 : 0 ≤ room U y := hr.le.trans hrd
    refine (av_double hr (G := fun p => greenH (m p.1) (m p.2)) (k := A0 * (2 * room U y)) (by positivity) fun p h1 h2 h12 => ?_).trans ?_
    · refine (green_le hU.connectedComponentIn ((connectedComponentIn_subset _ _).trans hUH) hm (hBD h1) (hBD h2) h12).trans ?_
      have h3 : infDist p.1 (connectedComponentIn U y)ᶜ ≤ 2 * room U y := by
        have h4 := infDist_le_infDist_add_dist (x := p.1) (y := y) (s := (connectedComponentIn U y)ᶜ)
        rw [hd] at h4
        linarith [mem_closedBall.1 h1]
      gcongr
    · have h3 : room U y / r ≤ 1 / c := by
        rw [div_le_div_iff₀ hr hc]; linarith
      have h4 : A0 * (2 * room U y) * Kb / r = A0 * 2 * Kb * (room U y / r) := by ring
      rw [h4, div_eq_mul_one_div (A0 * 2 * Kb) c]
      gcongr
  · -- the covariance near the complement
    have hy : y ∈ U := hB (mem_closedBall_self hr.le)
    have hBD := ball_comp hr hB
    have hpB : p ∉ closedBall y r := fun h => hp (hB h)
    set l0 := infDist p (closedBall y r) with hl0
    have hl : 0 < l0 := (isClosed_closedBall.notMem_iff_infDist_pos ⟨y, mem_closedBall_self hr.le⟩).1 hpB
    have hk : 0 < 1 - Real.exp (-ε) := by
      have : Real.exp (-ε) < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
      linarith
    have hη : 0 < koebeCovConst * (l0 / 2) * (1 - Real.exp (-ε)) ^ koebeDistExp :=
      mul_pos (mul_pos koebeCovConst_pos (by linarith)) (Real.rpow_pos_of_pos hk _)
    set η := koebeCovConst * (l0 / 2) * (1 - Real.exp (-ε)) ^ koebeDistExp
    refine ⟨min (l0 / 4) (η / 2), lt_min (by linarith) (by linarith), fun z s hs hB' _ hzp => ?_⟩
    by_cases hz : z ∈ connectedComponentIn U y
    swap
    · rw [cov_off hU hUH hr hs hB hB' hz, abs_zero]; exact hε.le
    have hDz : connectedComponentIn U y = connectedComponentIn U z := connectedComponentIn_eq hz
    have hBD' : closedBall z s ⊆ connectedComponentIn U y := by rw [hDz]; exact ball_comp hs hB'
    obtain ⟨m, hm, he⟩ := cov_comp hU hUH hA hy hr hs hBD hBD'
    rw [he]
    have hsp : s < dist z p := by
      by_contra h
      push Not at h
      exact hp (hB' (by rw [mem_closedBall, dist_comm]; exact h))
    have h1 := lt_of_lt_of_le hzp (min_le_left _ _)
    have h2 := lt_of_lt_of_le hzp (min_le_right _ _)
    refine av_small hr hs (G := fun p => greenH (m p.1) (m p.2)) fun q hq1 hq2 => ?_
    have h3 : dist q.2 p < 2 * dist z p := by
      have := dist_triangle q.2 z p
      linarith [mem_closedBall.1 hq2]
    have h4 : l0 ≤ dist p q.1 := infDist_le_dist_of_mem hq1
    have h5 : l0 / 2 ≤ dist q.1 q.2 := by
      have := dist_triangle p q.2 q.1
      rw [dist_comm p q.2, dist_comm q.2 q.1] at this
      linarith
    have h6 : infDist q.2 (connectedComponentIn U y)ᶜ < η := by
      have h7 : p ∈ (connectedComponentIn U y)ᶜ := fun h => hp (connectedComponentIn_subset _ _ h)
      linarith [infDist_le_dist_of_mem (x := q.2) h7]
    have hne : q.1 ≠ q.2 := fun h => by rw [h, dist_self] at h5; linarith
    have hH : ∀ w ∈ connectedComponentIn U y, m w ∈ QuantumZipper.Hbar := fun w hw => QuantumZipper.K3.H_subset_Hbar_K3 (hm.2.mapsTo hw)
    show |greenH (m q.1) (m q.2)| ≤ ε
    rw [abs_of_nonneg (QuantumZipper.greenH_nonneg (hH _ (hBD hq1)) (hH _ (hBD' hq2)) fun h => hne (hm.2.injOn (hBD hq1) (hBD' hq2) h)), QuantumZipper.greenH_symm]
    exact green_small hU.connectedComponentIn ((connectedComponentIn_subset _ _).trans hUH) hm (hBD' hq2) (hBD hq1) (by linarith) hε h5 h6

end IGBlueprint.Lib.N78_Msg

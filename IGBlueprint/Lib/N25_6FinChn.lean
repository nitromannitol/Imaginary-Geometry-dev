import IGBlueprint.Lib.N25_6FinBnk
import IGBlueprint.Lib.N22_1FinPlane
import IGBlueprint.Lib.N25_1FinBank
import IGBlueprint.Lib.N24_3FinTopo

/-!
# Node 25.6: the tests of the middle cap in the plane

`exists_chain`: a test of the middle cap pushed by the opening and then by the chart of the trace of
a plane ray is a test of the domain; its Green variance off the trace is at most the variance of the
original test in the half plane.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology Metric TopologicalSpace
open scoped NNReal ENNReal ComplexConjugate Classical

namespace IGBlueprint.Lib.N25_6Fin

open IGBlueprint LQGMetric IGBlueprint.Lib IGBlueprint.Lib.N24_1Fin
open IGBlueprint.Lib.N21_2Fin (IsPush exists_push exists_test_window chart_conf)
open IGBlueprint.Lib.N22_1Fin (Pit Anch)

/-- the map of the middle cap into the plane -/
def fx (e : PlaneRay) (s : ℝ) (o : Opening) : ℂ → ℂ := localCoord (e.inv s) ∘ o.f

variable {o : Opening} {N : Nest} {e : PlaneRay} {s : ℝ}

theorem f_mid (hu : o.usable N) : MapsTo o.f (points N.middle.inside) (points punctured) := by
  intro z hz
  have hzi : 0 < o.z.im := (geo_of_valid hu.1).z_pos
  have hM := hu.2.1
  have hzH : 0 < z.im := middle_le hM hz
  rw [PlaneTurn.points_punctured]
  refine ⟨f_mem_D hzi hzH, fun h => ?_⟩
  have h1 : o.f z = o.f o.z := (show o.f z = 0 from h).trans f_center.symm
  have h2 := (fbij hzi).2.injOn (show z ∈ points hWin from hzH) (show o.z ∈ points hWin from hzi) h1
  refine z_not_clos hu (h2 ▸ clos_mono hM.2.2.2.2 (subset_closure ⟨z, hz, rfl⟩))

theorem opening_conf (hu : o.usable N) : DifferentiableOn ℂ o.f (points N.middle.inside) ∧
    InjOn o.f (points N.middle.inside) := by
  have hzi : 0 < o.z.im := (geo_of_valid hu.1).z_pos
  have hV := middle_le hu.2.1
  exact ⟨(fbij hzi).1.mono hV, (fbij hzi).2.injOn.mono hV⟩

theorem fx_conf (hu : o.usable N) (he : e.generated) :
    DifferentiableOn ℂ (fx e s o) (points N.middle.inside) ∧
      InjOn (fx e s o) (points N.middle.inside) ∧
      MapsTo (fx e s o) (points N.middle.inside) (e.exterior s) := by
  obtain ⟨h1, h2, h3⟩ := chart_conf he s
  obtain ⟨h4, h5⟩ := opening_conf hu
  exact ⟨h1.comp h4 (f_mid hu), h2.comp h5 (f_mid hu), h3.comp (f_mid hu)⟩

/-- **The push of a test of the middle cap.** -/
theorem exists_chain (hu : o.usable N) (he : e.generated) (hP : Pit (e.outside s)) {U : Window}
    (hm : MapsTo (fx e s o) (points N.middle.inside) (points U)) (β : Test N.middle.inside) :
    ∃ φ : Test U, IsPush (fx e s o) N.middle.inside β φ ∧
      tsupport (φ : ℂ → ℝ) ⊆ fx e s o '' tsupport (β : ℂ → ℝ) ∧
      greenCov (points U \ e.trace s) φ φ ≤ greenCov QuantumZipper.H β β := by
  have hzi : 0 < o.z.im := (geo_of_valid hu.1).z_pos
  have hV := middle_le hu.2.1
  obtain ⟨hd, hi, hmx⟩ := chart_conf he s
  obtain ⟨hod, hoi⟩ := opening_conf hu
  have hfm := f_mid hu
  have hf := fbij hzi
  set g := localCoord (e.inv s) with hg
  -- the test in the disk
  let βH : HTest := asTest hWin β
  have hβH : (βH : ℂ → ℝ) = β := N2_3.coe_asTest β (β.tsupport_subset.trans hV)
  set ψ : DiskTest := pushD hzi βH with hψ
  have hψs : tsupport (ψ : ℂ → ℝ) ⊆ o.f '' tsupport (β : ℂ → ℝ) := by
    have := tsupport_pushD hzi βH
    rwa [hβH] at this
  let W1 : Window := ⟨o.f '' points N.middle.inside,
    N24_3Fin.isOpen_image N.middle.inside.isOpen hod hoi⟩
  have hW1 : points W1 ⊆ points punctured := image_subset_iff.2 hfm
  obtain ⟨ψ1, hψ1⟩ := exists_test_window (W := W1) ψ (hψs.trans (image_mono β.tsupport_subset))
  have p1 : IsPush o.f N.middle.inside β ψ1 := by
    rw [hψ1]
    refine ⟨fun y hy => image_eq_zero_of_notMem_tsupport fun h =>
      hy (image_mono β.tsupport_subset (hψs h)), fun z hz => ?_⟩
    have := confPush_gen hf βH (hV hz)
    rw [hβH] at this
    exact this
  have hm1 : MapsTo g (points W1) (points U) := by
    rintro _ ⟨z, hz, rfl⟩
    exact hm hz
  have hd1 := hd.mono hW1
  have hi1 := hi.mono hW1
  obtain ⟨φ, p2, hφs⟩ := exists_push (U := U) hd1 hi1 hm1 ψ1
  rw [hψ1] at hφs
  have hs2 : tsupport (φ : ℂ → ℝ) ⊆ fx e s o '' tsupport (β : ℂ → ℝ) := by
    refine hφs.trans ((image_mono hψs).trans ?_)
    rw [← image_comp]; exact le_rfl
  refine ⟨φ, p1.comp hod hd1 hi1 (mapsTo_image _ _) p2, hs2, ?_⟩
  -- the variance
  let W2 : Window := ⟨g '' points W1, N24_3Fin.isOpen_image W1.isOpen hd1 hi1⟩
  have hW2 : points W2 ⊆ e.exterior s := by
    rintro _ ⟨z, hz, rfl⟩
    exact hmx (hW1 hz)
  have hφ2 : tsupport (φ : ℂ → ℝ) ⊆ points W2 := by
    refine hφs.trans (image_mono ?_)
    rw [← hψ1]; exact ψ1.tsupport_subset
  obtain ⟨φ2, hφ2'⟩ := exists_test_window (W := W2) φ hφ2
  have hback : IsPush (e.jCoord s) W2 φ2 ψ := by
    rw [hφ2', ← hψ1]
    refine p2.inv hd1 hi1 (fun z hz => ?_) (fun y hy => hφ2 (subset_tsupport _ hy)) le_rfl
      fun z hz => ?_
    · exact image_eq_zero_of_notMem_tsupport fun h => hz (ψ1.tsupport_subset h)
    · have h1 := hW1 hz
      rw [N21_2Fin.points_punctured] at h1
      exact N21_3.jCoord_chart (N21_2Fin.rd he s) h1
  have h1 := N21_2Fin.green_step he s 0 (W := W2) hW2 (φ := φ2) (ψ := ψ) hback
  rw [NNReal.coe_zero, add_zero, hφ2'] at h1
  have hro : IsOpen ((e.inward s).residual 0) :=
    (N21_1Pair.radial_residual_open (N21_2Fin.inward_valid he s) (s := 0) ENNReal.coe_lt_top).1
  let R : Window := ⟨(e.inward s).residual 0, hro⟩
  have hR : R ≤ dWin := fun z hz => by
    have h2 : z ∈ points dWin := by rw [N21_1Pair.points_diskWin]; exact hz.1
    exact h2
  have h2 : greenCov (points R) ψ ψ ≤ greenCov (points dWin) ψ ψ :=
    N26_1Fin.greenCov_le N21_1Pair.diskWin_admissible hR ψ
  have h3 : greenCov (points dWin) ψ ψ = greenCov QuantumZipper.H β β := by
    have := SupercriticalConformalCovariance.ZBConformal.zeroGFFTestCov_conformal hf βH βH
    rw [hβH] at this
    exact this
  -- monotonicity in the plane
  have hKc : IsClosed (e.trace s) := N21_2Fin.trace_closed he s
  let B : Window := ⟨points U \ e.trace s, U.isOpen.sdiff hKc⟩
  have hBA : B ≤ hP.op := fun z hz => hz.2
  have hBne : (B : Set ℂ).Nonempty := by
    obtain ⟨z, hz⟩ := N4_1.nonempty_points_cap hu.2.1.2.1
    refine ⟨fx e s o z, hm hz, fun h => ?_⟩
    exact N21_3.exterior_subset_outside (N21_2Fin.rd he s) (hW2 ⟨o.f z, ⟨z, hz, rfl⟩, rfl⟩) h
  let φC : TestC := ⟨φ, φ.contDiff, φ.hasCompactSupport, subset_univ _⟩
  have h4 : greenCov (points U \ e.trace s) φ φ ≤ greenCov (e.outside s) φ φ :=
    N22_1Fin.gc_mono hP.anch hP.ne (hP.anch.mono hBA) hBA hBne φC
  calc greenCov (points U \ e.trace s) φ φ ≤ greenCov (e.outside s) φ φ := h4
    _ = greenCov (points R) ψ ψ := h1
    _ ≤ greenCov (points dWin) ψ ψ := h2
    _ = greenCov QuantumZipper.H β β := h3

end IGBlueprint.Lib.N25_6Fin

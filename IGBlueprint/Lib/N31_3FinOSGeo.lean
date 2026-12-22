import IGBlueprint.Lib.N31_3FinDefs
import IGBlueprint.Lib.N26_3FinRay
import IGBlueprint.Lib.N26_3FinMove

/-!
# Node 31.3, one seed: the parts about one path and one plateau

* `stop_exitPath_eq`: two regular rays with the same geometry have the same trace up to the exit from an inner window.
* `abs_plate_le`: the plateau increment on a test of mass one is one, up to the Green deviation of the test times the energy
  norm of the plateau.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real RealInnerProductSpace

namespace IGBlueprint.Lib.N31_3Fin

open IGBlueprint IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N26_1Fin

section Path

variable {p : Seed} {A O V : Window}

/-- Paths with the same trace up to the exit from `O` have the same trace up to the exit from an inner window. -/
theorem exitPath_restrict_eq {e e' : PlaneRay} (h : Adm p O e) (h' : Adm p O e') (h0 : (0 : ℂ) ∈ points A)
    (hAO : points A ⊆ points O) (hz : e.exitPath O = e'.exitPath O) :
    (e.exitRay A).exitPath A = (e'.exitRay A).exitPath A := by
  have hg := h.geometricTo_le le_rfl
  have hg' := h'.geometricTo_le le_rfl
  have hη : EqOn e.η e'.η (Iic (e.exitTime O)) := fun s hs => (match_time hg hg' hz hs).2
  have hle := h.le_exit h0 hAO
  have ht : e'.exitTime A = e.exitTime A :=
    exitTime_congr (a := ⟨fun _ => 0, fun _ => 0, e.η⟩) (b := ⟨fun _ => 0, fun _ => 0, e'.η⟩)
      ⟨fun _ _ => rfl, fun _ _ => rfl, hη⟩ (h.leaves_sub h0 hAO) hle
  have h1 : (e.exitRay A).exitTime A = e.exitTime A := h.exitTime_restrict h0 hAO
  have h2 : (e'.exitRay A).exitTime A = e.exitTime A := (h'.exitTime_restrict h0 hAO).trans ht
  have hr := (h.restrict h0 hAO).geometricTo_le le_rfl
  rw [h1] at hr
  show (e.exitRay A).prefixTo _ = (e'.exitRay A).prefixTo _
  rw [h1, h2]
  refine (prefix_congr hr fun s hs => ?_).symm
  show e.η (min (e.exitTime A) s) = e'.η (min (e'.exitTime A) s)
  rw [ht]
  exact hη ((min_le_left _ _).trans hle)

/-- **The geometry reads the trace up to the exit from an inner window.** -/
theorem stop_exitPath_eq {g g' : Ray} (h : N25_1Fin.Rg p V g) (h' : N25_1Fin.Rg p V g') (h0 : (0 : ℂ) ∈ points A)
    (hA : insideCompactly A V) (hz : Ray.code V g = Ray.code V g') :
    (Ray.stop V A g).exitPath A = (Ray.stop V A g').exitPath A := by
  obtain ⟨n, hn⟩ := N25_1Fin.exists_level h.ex hA
  have hn' := subset_closure.trans hn
  rw [h.stop_eq h0 hA hn', h'.stop_eq h0 hA hn']
  exact exitPath_restrict_eq (h.adm n) (h'.adm n) h0 hn' (congrFun hz n)

theorem code_of_geometry {U : Window} {z : ℂ} {g g' : Ray} (h : Ray.geometry U z g = Ray.geometry U z g') :
    Ray.code (around U z) g = Ray.code (around U z) g' := by
  funext i
  have h1 : (Ray.code (around U z) g i).map (translate z) = (Ray.code (around U z) g' i).map (translate z) := congrFun h i
  rw [← N26_3Fin.translate_cancel z (Ray.code (around U z) g i), h1, N26_3Fin.translate_cancel]

end Path

section Plate

open QuantumZipper LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm N30_2AmbientCov

variable {W : Window} {K : Set ℂ}

/-- **The plateau increment on a test of mass one.** -/
theorem abs_plate_le (hne : (W : Set ℂ).Nonempty) (hW : ZBAdmissible W) (hK : IsClosed K) {g : ℂ → ℝ}
    (hg : g ∈ zeroSpace (W : Set ℂ)) (φ : Test W) (hφ : ∫ z, φ z = 1) (h1 : EqOn g (fun _ => 1) (tsupport φ)) {s : ℝ}
    (hs : greenCov (points W \ K) φ φ ≤ s) :
    |plateU W K g φ - 1| ≤ Real.sqrt s * Real.sqrt (energy univ g) := by
  set f : zsSub (W : Set ℂ) := ⟨g, hg⟩
  have hle := sv_le (U := W) hK
  have e1 : ∫ z, g z * φ z = 1 := by
    rw [← hφ]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    by_cases hz : z ∈ tsupport (φ : ℂ → ℝ)
    · show g z * φ z = φ z
      rw [h1 hz, one_mul]
    · show g z * φ z = φ z
      rw [image_eq_zero_of_notMem_tsupport hz, mul_zero]
  have e2 : plateU W K g φ - 1 = -greenCov (points W \ K) (cmTestOn f) φ := by
    rw [show plateU W K g φ = _ from plateU_apply hne hW hK f φ, show ∫ z, f.1 z * φ z = 1 from e1]
    ring
  have e3 : greenCov (points W \ K) (cmTestOn f) φ =
      ⟪ambientRiesz (sv W K hK) (cmTestOn f), ambientRiesz (sv W K hK) φ⟫ := greenCov_eq hW hle _ _
  have e4 : ‖ambientRiesz (sv W K hK) φ‖ ≤ Real.sqrt s := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [← real_inner_self_eq_norm_sq, ← greenCov_eq hW hle]
    exact hs
  have e5 : ‖ambientRiesz (sv W K hK) (cmTestOn f)‖ ≤ Real.sqrt (energy univ g) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [← real_inner_self_eq_norm_sq, ← greenCov_eq hW hle]
    refine (greenCov_le hW hle _).trans ?_
    rw [energy_eq_cov hW f]
    exact (N30_2Around.energy_of_tsupport hg.2.2).le
  rw [e2, abs_neg, e3, mul_comm]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul e5 e4 (norm_nonneg _) (Real.sqrt_nonneg _))

end Plate

end IGBlueprint.Lib.N31_3Fin

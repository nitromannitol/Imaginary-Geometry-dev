import IGBlueprint.Lib.N27_5SitesBase
import IGBlueprint.Lib.N22_1ProperFieldMarginal
import IGBlueprint.Lib.N25_2GffLaw
import IGBlueprint.Lib.N22_1MarkovCore
import IGBlueprint.Lib.N30_1SelectedCut

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_5

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1 N25_2 InteractingSLE.GFF LQGMetric

/-- The basic facts on a disk window. -/
theorem disk_facts {U : Window} (hU : Disk U) :
    U ≠ ⊤ ∧ ZBAdmissible U ∧ IsConnected (points U) := by
  obtain ⟨c, r, hr, hUb⟩ := hU
  have htop : U ≠ ⊤ := by
    intro h
    have h1 : c + (r : ℂ) ∈ points U := by rw [h]; exact Set.mem_univ _
    rw [hUb, mem_ball, dist_eq_norm] at h1
    simp [abs_of_pos hr] at h1
  refine ⟨htop, zbAdmissible_of_disjoint_ball (c := c + (3 * r : ℝ)) hr ?_, ?_⟩
  · rw [hUb]
    refine ball_disjoint_ball ?_
    rw [dist_self_add_right, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith
  · rw [hUb]
    exact (convex_ball c r).isConnected (nonempty_ball.2 hr)

theorem points_around_iff {U : Window} {z w : ℂ} :
    w ∈ points (around U z) ↔ w + z ∈ points U :=
  N30_1SelectedCut.mem_around_iff

theorem disk_around {U : Window} (hU : Disk U) (z : ℂ) : Disk (around U z) := by
  obtain ⟨c, r, hr, hUb⟩ := hU
  refine ⟨c - z, r, hr, ?_⟩
  ext w
  rw [points_around_iff, hUb, mem_ball, mem_ball, dist_eq_norm, dist_eq_norm,
    show w + z - c = w - (c - z) by ring]

theorem around_zero (U : Window) : around U 0 = U := by
  refine TopologicalSpace.Opens.ext (Set.ext fun w => ?_)
  show w ∈ points (around U 0) ↔ w ∈ points U
  rw [points_around_iff, add_zero]

/-- A translated field read on a test function. -/
theorem moveField_translate {U : Window} (z : ℂ) :
    ∃ P : TestOn (around U z) → TestOn U,
      (∀ (h : Fld U) (φ : TestOn (around U z)), moveField (around U z) z 0 h φ = h (P φ)) ∧
      (∀ (φ : TestOn (around U z)) (x : ℂ), P φ x = φ (x - z)) := by
  have hm : MapsTo (fun w : ℂ => w + z) (points (around U z)) (points U) :=
    fun w hw => points_around_iff.1 hw
  obtain ⟨P, hs, hP, -, hval⟩ := N4_6FieldCompose.pullAdd_rule (f := fun w : ℂ => w + z)
    (b := fun _ => (0 : ℝ)) (differentiable_id.add_const z).differentiableOn
    (add_left_injective z).injOn hm continuousOn_const
  refine ⟨P, fun h φ => ?_, fun φ x => ?_⟩
  · unfold moveField
    rw [hP]
    simp
  · by_cases hx : x ∈ points U
    · have hw : x - z ∈ points (around U z) := points_around_iff.2 (by rwa [sub_add_cancel])
      have h1 := hval φ _ hw
      have hd : deriv (fun w : ℂ => w + z) (x - z) = 1 := by
        rw [deriv_add_const, deriv_id'']
      rw [hd] at h1
      simpa using h1
    · have h1 : (P φ : ℂ → ℝ) x = 0 := by
        refine image_eq_zero_of_notMem_tsupport fun h => hx ?_
        obtain ⟨w, hw, rfl⟩ := hs φ h
        exact hm hw
      have h2 : (φ : ℂ → ℝ) (x - z) = 0 := by
        refine image_eq_zero_of_notMem_tsupport fun h => hx ?_
        have h3 := points_around_iff.1 (φ.tsupport_subset h)
        rwa [sub_add_cancel] at h3
      rw [h1, h2]

theorem moveField_zero_window {U : Window} (h : Fld U) : moveField U 0 0 h = h := by
  have hm : MapsTo (fun w : ℂ => w + 0) (points U) (points U) := fun w hw => by simpa using hw
  obtain ⟨P, hs, hP, -, hval⟩ := N4_6FieldCompose.pullAdd_rule (f := fun w : ℂ => w + 0)
    (b := fun _ => (0 : ℝ)) (differentiable_id.add_const 0).differentiableOn
    (add_left_injective 0).injOn hm continuousOn_const
  have hPφ (φ : TestOn U) : P φ = φ := by
    refine TestFunction.ext fun x => ?_
    by_cases hx : x ∈ points U
    · have h1 := hval φ x hx
      have hd : deriv (fun w : ℂ => w + 0) x = 1 := by
        rw [deriv_add_const, deriv_id'']
      rw [hd] at h1
      simpa using h1
    · have h1 : (P φ : ℂ → ℝ) x = 0 := by
        refine image_eq_zero_of_notMem_tsupport fun h => hx ?_
        obtain ⟨w, hw, rfl⟩ := hs φ h
        simpa using hw
      have h2 : (φ : ℂ → ℝ) x = 0 :=
        image_eq_zero_of_notMem_tsupport fun h => hx (φ.tsupport_subset h)
      rw [h1, h2]
  have key : ∀ φ : IGBlueprint.Test U, moveField U 0 0 h φ = h φ := fun φ =>
    (hP h φ).trans ((congrArg₂ (· + ·) (congrArg h (hPφ φ))
      (by simp : ∫ z, (0 : ℝ) * φ z = 0)).trans (add_zero _))
  exact ContinuousLinearMap.ext key

/-- The zero boundary field is carried to the translated window. -/
theorem gffLaw_moveField {U : Window} (hU : Disk U) (z : ℂ) :
    (gffLaw U fun _ => 0).map (moveField (around U z) z 0) =
      gffLaw (around U z) fun _ => 0 := by
  have hUa := (disk_facts hU).2.1
  have hVa := (disk_facts (disk_around hU z)).2.1
  have hm : MapsTo (fun w : ℂ => w + z) (points (around U z)) (points U) :=
    fun w hw => points_around_iff.1 hw
  have hmeas : Measurable (moveField (U := U) (around U z) z 0) := N25_1.measurable_moveField z 0 hm
  obtain ⟨P, hP, hPx⟩ := moveField_translate (U := U) z
  have hzb := isZeroBoundaryGFF_gffLaw_zero hUa
  refine map_eq_gffLaw_zero hVa ⟨hmeas, ?_⟩
  have e : affOpens 1 z (around U z) = U := by
    refine TopologicalSpace.Opens.ext (Set.ext fun x => ?_)
    show affMap 1 z x ∈ points (around U z) ↔ x ∈ points U
    rw [points_around_iff]
    have h1 : affMap 1 z x + z = x := by
      have h2 := affFwd_affMap (z := z) one_ne_zero x
      simpa [affFwd] using h2
    rw [h1]
  have key : ∀ (W : Window), W = U → ∀ (Q : Measure (Fld U)),
      IsZBGFFProcess U (fun φ T => T φ) Q →
      IsZBGFFProcess W (fun φ T => T (asTest U φ)) Q := by
    intro W hW Q hQ
    subst hW
    have h1 : (fun (φ : TestOn W) (T : Fld W) => T (asTest W φ)) = fun φ T => T φ := by
      funext φ T
      congr 1
      exact TestFunction.ext fun x => by
        rw [N2_3R.asTest_eq (le_refl W)]
        simp [N2_3R.incl, TestFunction.monoCLM_apply]
    rw [h1]
    exact hQ
  have h3 := (key _ e _ hzb.process).affine one_ne_zero
  have h4 : (fun (φ : TestOn (around U z)) (T : Fld U) =>
      ((1 : ℝ) ^ 2)⁻¹ * T (asTest U (zbPull 1 z one_ne_zero φ))) =
      fun φ T => moveField (around U z) z 0 T φ := by
    funext φ T
    rw [hP]
    have h5 : asTest U (zbPull 1 z one_ne_zero φ) = P φ := by
      refine TestFunction.ext fun x => ?_
      rw [N2_3R.asTest_eq e.le]
      simp [N2_3R.incl, TestFunction.monoCLM_apply, e.le, hPx, affMap, sub_eq_add_neg]
    rw [h5]
    simp
  rw [h4] at h3
  exact h3

/-- Translating back and forth restricts the field. -/
theorem moveField_restrict {U A : Window} (hA : A ≤ U) (z : ℂ) (h : Fld U) :
    moveField A (-z) 0 (moveField (around U z) z 0 h) = restrictField A h := by
  have h1 := moveField_back (W := U) (D := around U z) (A := A) (z := -z) h
    (fun w hw => points_around_iff.2 (by rw [neg_add_cancel_right]; exact hA hw))
    (fun w hw => by rw [sub_neg_eq_add]; exact points_around_iff.1 hw)
  rw [neg_neg] at h1
  rw [h1, restrictField_eq hA]

/-- The maximal law of a helper frame: its field is the translated field, and its rays have a
conditional law given the field. -/
theorem helper_frame {k : ℝ} (hk : flowing k) {U : Window} (hU : Disk U) {z : ℂ}
    (hz : z ∈ points U) :
    (Seed.flow k 0 0).good ∧ properData (around U z) (fun _ => 0) ∧
      IsProbabilityMeasure (maximal (.flow k 0 0) (around U z) (fun _ => 0)) ∧
      (maximal (.flow k 0 0) (around U z) (fun _ => 0)).map Prod.snd =
        (gffLaw U fun _ => 0).map (moveField (around U z) z 0) := by
  have hp : (Seed.flow k 0 0).good := ⟨hk.1, by
    show -2 < 2 - k + fullTurn * 0 / lam k
    rw [mul_zero, zero_div]
    linarith [hk.2]⟩
  obtain ⟨htop, hadm, hconn⟩ := disk_facts hU
  have hG : Greenian U := ⟨⟨z, hz⟩, hadm⟩
  have hdata : properData (around U z) (fun _ => 0) := by
    simpa only [zero_add] using
      N30_2Around.properData_around (m := fun _ => (0 : ℝ)) (z := z) 0 hG htop hconn
        (fun x _ => InnerProductSpace.harmonicAt_const 0) hz
  obtain ⟨hex, hprob, -, -⟩ := maximal_exit_law hp hdata
  refine ⟨hp, hdata, hprob, ?_⟩
  rw [gffLaw_moveField hU z]
  obtain ⟨hloc, hexh, hmax, -⟩ := n22_1 (Seed.flow k 0 0) (around U z) (fun _ => 0) hp hdata
  have hM : Maximal (.flow k 0 0) (around U z) (fun _ => 0) (exhauster (around U z))
      (maximal (.flow k 0 0) (around U z) (fun _ => 0)) :=
    Classical.epsilon_spec (hmax _ hex).exists
  have hspec : ExitPrescription (.flow k 0 0) (fun _ => 0) (exhauster (around U z) 0)
      (exitJoint (.flow k 0 0) (fun _ => 0) (exhauster (around U z) 0) (around U z)) :=
    Classical.epsilon_spec (hloc _ (hex.1 0).1).1.exists
  have h2 := (hM.2.2 0)
  have h3 := proper_field_marginal (m := fun _ => (0 : ℝ)) locallyIntegrableOn_zero
    (disk_facts (disk_around hU z)).2.1 hspec.1
  rw [← h3, ← h2.2, AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable h2.1]
  rfl

end IGBlueprint.Lib.N27_5

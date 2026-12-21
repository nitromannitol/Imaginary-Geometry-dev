import IGBlueprint.Lib.N28_2TranslationLaw
import IGBlueprint.Lib.N28_2HelperCalibration

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open LQGMetric

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- Undoing the translation and angle shift restores the exact
centered regular field. -/
theorem moveField_translate_inverse {V : Window} (hV : V ≠ ⊤) (z : ℂ) (c : ℝ)
    (g : Fld (around V z)) :
    moveField (around V z) z c (moveField V (-z) (-c) g) = g := by
  have hbij := around_translate_bij hV z
  have hmaps := around_translate_back hV z
  unfold moveField
  rw [show (fun w : ℂ => w+ -z) = (fun w => w-z) from funext fun _ => (sub_eq_add_neg _ _).symm]
  rw [N4_6FieldCompose.pullAdd_comp hbij.1 hbij.2.injOn hbij.2.mapsTo continuousOn_const
    (differentiable_id.add_const z).differentiableOn (fun _ _ _ _ h => add_right_cancel h)
    hmaps continuousOn_const]
  have he : (fun w : ℂ => w-z) ∘ (fun w => w+z) = id := funext fun w => add_sub_cancel_right w z
  rw [he]
  simp only [neg_add_cancel]
  rw [N21_2.pullAdd_id_restrict le_rfl,N21_2.restrictField_self]

/-- The actual centered maximal sample gives a proper ordinary
RaySample with angular shift β and with the full physical zero-mean
field. Its restriction is the precise helperAt field read. -/
theorem reference_helper_sample {V : Window} (hV : Greenian V) (hVtop : V ≠ ⊤)
    (hConn : IsConnected (points V)) {z : ℂ} (hz : z ∈ points V)
    (hW : Greenian (around V z)) (hWtop : around V z ≠ ⊤)
    (hWConn : IsConnected (points (around V z))) {k β : ℝ} (hk : flowing k) :
    let p := Seed.flow k 0 0
    let μ := maximal p (around V z) (fun _ => β*chi k)
    let h := fun x : MaxPair (around V z) => moveField V (-z) (-β*chi k) x.2
    IsProbabilityMeasure μ ∧ (Background.proper V (fun _ => 0)).fits p ∧
      HasLawOn μ h (Background.proper V (fun _ => 0)).law ∧
      RaySample (Background.proper V (fun _ => 0)) p μ z β h Prod.fst := by
  simp only [neg_mul]
  have hp := (ordinary_seed_calibration hk).1
  have h0 : (0 : ℂ) ∈ points (around V z) := by
    simpa only [sub_self] using (around_translate_bij hVtop z).2.mapsTo hz
  have hdata : properData (around V z) (fun _ => β*chi k) :=
    ⟨hW,hWConn,h0,hWtop,fun _ _ => InnerProductSpace.harmonicAt_const _⟩
  have hMax := maximal_reference_law hp hdata
  let μ := maximal (.flow k 0 0) (around V z) (fun _ => β*chi k)
  let f := moveField V (-z) (-(β*chi k))
  have hf : Measurable f := by
    rw [show f = (fun g => SupercriticalConformalCovariance.ZBConformal.distPullback
      (around_translate_bij hVtop z) (g - regular (around V z) (fun _ => β*chi k))) from
      funext (moveField_translate_formula hVtop z (β*chi k))]
    exact (SupercriticalConformalCovariance.ZBConformal.measurable_distPullback _).comp
      (N25_2.measurable_sub_fld _)
  refine ⟨hMax.1.1,⟨Or.inl ⟨hV,hVtop,fun _ _ => InnerProductSpace.harmonicAt_const _,rfl⟩,
    hConn,fun he => False.elim (hVtop he)⟩,?_,?_⟩
  · refine ⟨(hf.comp measurable_snd).aemeasurable,?_⟩
    change μ.map (f ∘ Prod.snd) = if V = ⊤ then _ else gffLaw V (fun _ => 0)
    rw [if_neg hVtop,← Measure.map_map hf measurable_snd,hMax.2.1]
    exact translated_reference_law hV hVtop z hW (β*chi k)
  · refine ⟨hz,measurable_fst.aemeasurable,?_⟩
    simp only [Background.proper,if_neg hVtop,zero_add,show (Seed.flow k 0 0).σ = chi k from rfl]
    have he : (fun x : MaxPair (around V z) =>
      (x.1,moveField (around V z) z (β*chi k) (moveField V (-z) (-(β*chi k)) x.2))) = id := by
      funext x
      rw [moveField_translate_inverse hVtop]
      rfl
    -- Normalize the product observation to the literal centered maximal law.
    change HasLawOn μ (fun x : MaxPair (around V z) =>
      (x.1,moveField (around V z) z (β*chi k) (moveField V (-z) (-(β*chi k)) x.2))) μ
    rw [he]
    exact ⟨measurable_id.aemeasurable,Measure.map_id⟩

/-- Restricting the recovered full field gives exactly the field read
specified in the frozen helperAt predicate. -/
theorem restrict_helper_move {V O : Window} (hVtop : V ≠ ⊤) (hOV : O ≤ V)
    (z : ℂ) (βc : ℝ) (g : Fld (around V z)) :
    restrictField O (moveField V (-z) (-βc) g) = moveField O (-z) (-βc) g := by
  have hbij := around_translate_bij hVtop z
  unfold moveField
  rw [show (fun w : ℂ => w+ -z) = (fun w => w-z) from funext fun _ => (sub_eq_add_neg _ _).symm]
  exact N21_2.restrictField_pullAdd hOV hbij.1 hbij.2.injOn hbij.2.mapsTo continuousOn_const g

end IGBlueprint.Lib.N28_2

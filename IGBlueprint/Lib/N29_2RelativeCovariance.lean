import IGBlueprint.Lib.N29_2CanonicalLine
import IGBlueprint.Lib.N29_1RelativeTransport

set_option autoImplicit false
noncomputable section

open Filter MeasureTheory Set Topology

namespace IGBlueprint.Lib.N29_2

open IGBlueprint N29_1

/-- Relative equality of the transported raw drivers, including the canonical section
offsets, suffices for the common range covariance of a pair at a fixed angular difference. -/
theorem canonical_covariance_of_relative_driver {p : Seed} (hp : p.good) (d : ℝ)
    {F : WPField p.r → PlaneRay} (hF : PlaneVersion p F)
    (hInv : HasLawOn (entrance p) (dyadicJoint p) (entrance p))
    (J : WPField p.r → ℤ) (L : WPField p.r → ℝ → ℂ)
    (hgen : ∀ᵐ y ∂wpField p.r, (F y).generated ∧ ∀ t, (F y).η t ≠ 0)
    (hline : ∀ y, (F y).generated → (∀ t, (F y).η t ≠ 0) → L y = deck (J y) ∘ (F y).tipLog)
    (hdiff : ∀ᵐ y ∂wpField p.r,
      let e := F y
      let f := F (y.raise d)
      let c := Real.log 2
      let j := J (y.raise d) + angleOffset p d y
      let j' := J ((dyadicField p y).raise d) + angleOffset p d (dyadicField p y)
      fracTurn (e.U c) + (J (dyadicField p y) : ℝ) * fullTurn - (e.U c + (J y : ℝ) * fullTurn) =
      fracTurn (f.U c) + (j' : ℝ) * fullTurn - (f.U c + (j : ℝ) * fullTurn)) :
    ∀ᵐ y ∂wpField p.r, ∃ w : ℂ,
      range (L (dyadicField p y)) = (fun z => z + w) '' range (L y) ∧
      range (deck (angleOffset p d (dyadicField p y)) ∘ L ((dyadicField p y).raise d)) =
        (fun z => z + w) '' range (deck (angleOffset p d y) ∘ L (y.raise d)) := by
  let D := dyadicField p
  let R := fun y : WPField p.r => y.raise d
  have hDm : Measurable D := N24_5.measurable_inChart_scale (N21_2.seed_r_pos hp) two_ne_zero _
  have hRm : Measurable R := measurable_modField_raise (N21_2.seed_r_pos hp) d
  have hDlaw : (wpField p.r).map D = wpField p.r := wpField_map_dyadic hp hInv
  have hRlaw : (wpField p.r).map R = wpField p.r := wpField_map_raise hp d
  have hDY := ae_planeVersion_dyadic hp hF hInv
  have hDYR : ∀ᵐ y ∂wpField p.r, F (D (R y)) = dyadicRay (F (R y)) := by
    refine ae_of_ae_map hRm.aemeasurable (p := fun y => F (D y) = dyadicRay (F y)) ?_
    rwa [hRlaw]
  have hDgen : ∀ᵐ y ∂wpField p.r, (F (D y)).generated ∧ ∀ t, (F (D y)).η t ≠ 0 := by
    refine ae_of_ae_map hDm.aemeasurable (p := fun y => (F y).generated ∧ ∀ t, (F y).η t ≠ 0) ?_
    rwa [hDlaw]
  have hRgen : ∀ᵐ y ∂wpField p.r, (F (R y)).generated ∧ ∀ t, (F (R y)).η t ≠ 0 := by
    refine ae_of_ae_map hRm.aemeasurable (p := fun y => (F y).generated ∧ ∀ t, (F y).η t ≠ 0) ?_
    rwa [hRlaw]
  have hRDgen : ∀ᵐ y ∂wpField p.r, (F (R (D y))).generated ∧ ∀ t, (F (R (D y))).η t ≠ 0 := by
    refine ae_of_ae_map hDm.aemeasurable (p := fun y => (F (R y)).generated ∧ ∀ t, (F (R y)).η t ≠ 0) ?_
    rwa [hDlaw]
  filter_upwards [hgen, hDgen, hRgen, hRDgen, hDY, hDYR, hdiff] with y he heD hf hfD hDy hDr hd
  have hFro : F (R (D y)) = dyadicRay (F (R y)) := by
    have hcomm : D (R y) = R (D y) := dyadicField_raise hp d y
    rw [← hcomm]
    exact hDr
  have hl0 := hline y he.1 he.2
  have hl1 := hline (R y) hf.1 hf.2
  have hld0 := hline (D y) heD.1 heD.2
  have hld1 := hline (R (D y)) hfD.1 hfD.2
  let j := J (R y) + angleOffset p d y
  let j' := J (R (D y)) + angleOffset p d (D y)
  have h := common_selected_range_transport he.1 hf.1 (Real.log 2) (J y) j (J (D y)) j' hd
  have hcomp (a b : ℤ) (f : ℝ → ℂ) : deck b ∘ (deck a ∘ f) = deck (a+b) ∘ f := by
    funext t
    exact deck_deck a b _
  change ∃ w : ℂ,
    range (L (D y)) = (fun z => z + w) '' range (L y) ∧
    range (deck (angleOffset p d (D y)) ∘ L (R (D y))) =
      (fun z => z + w) '' range (deck (angleOffset p d y) ∘ L (R y))
  rw [hl0, hl1, hld0, hld1, hcomp, hcomp]
  change F (D y) = dyadicRay (F y) at hDy
  rw [hDy, hFro]
  exact h

end IGBlueprint.Lib.N29_2

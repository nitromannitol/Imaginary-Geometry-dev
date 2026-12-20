import IGBlueprint.Lib.N3_1Assembly
import IGBlueprint.Lib.N3_2

/-! Cancellation on the two independent input chords. All inverse identities
are only required almost surely on the laws where they are used. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
namespace IGBlueprint.Lib.N3_2
open IGBlueprint N3_1

def starPath (c : Curve) := c.rev.map antiExchange

theorem measurable_starPath : Measurable starPath :=
  ((N17_2Chart.continuous_mapCurve continuous_antiExchange).comp
    N17_2Rev.continuous_rev).measurable

theorem star_map (P : Measure Curve) :
    P.map starPath = inChart antiExchange (P.map Curve.rev) := by
  unfold inChart
  rw [Measure.map_map (N17_2Chart.continuous_mapCurve continuous_antiExchange).measurable
    N17_2Rev.continuous_rev.measurable]
  rfl

theorem cancel_law {P Q P' Q' : Measure Self}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [IsProbabilityMeasure P'] [IsProbabilityMeasure Q'] (e : Law P Q = Law P' Q') :
    (P = P' → Q = Q') ∧ (Q = Q' → P = P') := by
  apply cancel
  rw [map_comp_eq,map_comp_eq]
  exact congrArg (Measure.map (fun f : Self => f.val)) e

theorem law_of_code {P Q : Measure Curve} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {F : Curve → Self} (hF : Measurable F)
    {J : Curve × Curve → Curve} (hJ : Measurable J)
    (he : ∀ᵐ p ∂P.prod Q, F (J p) = comp (F p.1) (F p.2)) :
    ((P.prod Q).map J).map F = Law (P.map F) (Q.map F) := by
  unfold Law
  rw [Measure.map_map hF hJ,Measure.map_prod_map P Q hF hF,
    Measure.map_map measurable_comp (hF.prodMap hF)]
  exact Measure.map_congr he

theorem recover_code {P : Measure Curve} {F : Curve → Self} {D : Self → Curve}
    (hF : Measurable F) (hD : Measurable D)
    (h₁ : ∀ᵐ c ∂P, D (F c) = c) (h₂ : ∀ᵐ c ∂P, D (F (starPath c)) = starPath c)
    (he : P.map F = P.map (F ∘ starPath)) : P.map starPath = P := by
  calc
    P.map starPath = (P.map (F ∘ starPath)).map D := by
      rw [Measure.map_map hD (hF.comp measurable_starPath)]
      exact Measure.map_congr (Filter.EventuallyEq.symm h₂)
    _ = (P.map F).map D := by rw [he]
    _ = P := by
      rw [Measure.map_map hD hF]
      exact (Measure.map_congr (g := id) h₁).trans Measure.map_id

/-- The factors and the composite have oriented chord codes. The conjugation
by inversion preserves the order of the factors. -/
structure Factorization (P Q R : Measure Curve) where
  F : Curve → Self
  D : Self → Curve
  J : Curve × Curve → Curve
  codeMeas : Measurable F
  readMeas : Measurable D
  joinMeas : Measurable J
  law : (P.prod Q).map J = R
  left : ∀ᵐ c ∂P, D (F c) = c ∧ D (F (starPath c)) = starPath c
  right : ∀ᵐ c ∂Q, D (F c) = c ∧ D (F (starPath c)) = starPath c
  composite : ∀ᵐ p ∂P.prod Q, F (J p) = comp (F p.1) (F p.2)
  reflected : ∀ᵐ p ∂P.prod Q,
    F (starPath (J p)) = comp (F (starPath p.1)) (F (starPath p.2))

theorem Factorization.cancel_inputs {P Q R : Measure Curve}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (W : Factorization P Q R)
    (hR : R.map starPath = R) :
    (P.map starPath = P → Q.map starPath = Q) ∧
    (Q.map starPath = Q → P.map starPath = P) := by
  have e : Law (P.map W.F) (Q.map W.F) =
      Law (P.map (W.F ∘ starPath)) (Q.map (W.F ∘ starPath)) := by
    rw [← law_of_code W.codeMeas W.joinMeas W.composite,
      ← law_of_code (W.codeMeas.comp measurable_starPath) W.joinMeas W.reflected,
      W.law,← Measure.map_map W.codeMeas measurable_starPath,hR]
  have eq := cancel_law e
  constructor
  · intro hp
    apply recover_code W.codeMeas W.readMeas (W.right.mono fun _ h => h.1)
      (W.right.mono fun _ h => h.2)
    exact eq.1 (by rw [← Measure.map_map W.codeMeas measurable_starPath,hp])
  · intro hq
    apply recover_code W.codeMeas W.readMeas (W.left.mono fun _ h => h.1)
      (W.left.mono fun _ h => h.2)
    exact eq.2 (by rw [← Measure.map_map W.codeMeas measurable_starPath,hq])

end IGBlueprint.Lib.N3_2

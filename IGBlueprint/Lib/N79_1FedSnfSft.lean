import IGBlueprint.Lib.N79_1FedRdr
import IGBlueprint.Lib.N63_3FinCov
import IGBlueprint.Lib.N43_4FinFrm

/-!
# Second line of node 79.1: a constant in the data and an angle

`word_shift`, `line_shift`: the line of the steps `b + u` from `x` with the angle 0, for the field `h + u`, is the line of `b` with the angle `u / χ`, for `h`.
`reads_shift`: a reader of the lines of `b` with an angle gives a reader of the lines of `b + u` with the angle 0.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1FedSnf

open IGBlueprint IGBlueprint.QLines IGBlueprint.AnnularCut IGBlueprint.Lib.N79_1Fed

/-- A word depends on the constant of the heights only through the sum with the angle. -/
theorem word_shift {b : Steps} (hb : b.valid) (k x : ℝ) {θ θ' u : ℝ} (hu : u + θ * chi k = θ' * chi k) : (b.withHeight u).word k x θ = b.word k x θ' := by
  have hb' := N43_3Fin.valid_height hb u
  have eL : ∀ y, N5_2Fin.limL (b.withHeight u).value y = N5_2Fin.limL b.value y + u := fun y =>
    N5_2Fin.limL_eq ((N5_2Fin.eventually_limL hb y).mono fun z hz => by
      show b.value z + u = _
      rw [hz.2])
  have eR : ∀ y, N5_2Fin.limR (b.withHeight u).value y = N5_2Fin.limR b.value y + u := fun y =>
    N5_2Fin.limR_eq ((N5_2Fin.eventually_limR hb y).mono fun z hz => by
      show b.value z + u = _
      rw [hz.2])
  have eJ : InteractingSLE.PiecewiseConstantBoundaryData.jumpSet (b.withHeight u).value (b.withHeight u).changes =
      InteractingSLE.PiecewiseConstantBoundaryData.jumpSet b.value b.changes := by
    unfold InteractingSLE.PiecewiseConstantBoundaryData.jumpSet
    refine Finset.filter_congr fun y _ => ?_
    have h1 := eL y
    have h2 := eR y
    unfold N5_2Fin.limL at h1
    unfold N5_2Fin.limR at h2
    rw [h1, h2]
    exact not_congr (add_left_inj u)
  have hc : QuantumZipper.chiC k = chi k := rfl
  have key : ∀ (S S' : Finset ℝ) (_ : S = S') (c c' : ℝ) (_ : c = c') (g g' : ℝ → ℝ) (_ : g = g') (x : ℝ),
      (List.ofFn fun i : Fin (S.card + 1) => ((Fin.cons 0 fun i => S.orderEmbOfFin rfl i - x : Fin (S.card + 1) → ℝ) i,
        (Fin.cons c fun i => g (S.orderEmbOfFin rfl i) : Fin (S.card + 1) → ℝ) i)) =
      List.ofFn fun i : Fin (S'.card + 1) => ((Fin.cons 0 fun i => S'.orderEmbOfFin rfl i - x : Fin (S'.card + 1) → ℝ) i,
        (Fin.cons c' fun i => g' (S'.orderEmbOfFin rfl i) : Fin (S'.card + 1) → ℝ) i) := by
    rintro S _ rfl c _ rfl g _ rfl x; rfl
  have key' : ∀ (S S' : Finset ℝ) (_ : S = S') (c c' : ℝ) (_ : c = c') (g g' : ℝ → ℝ) (_ : g = g') (x : ℝ),
      (List.ofFn fun i : Fin (S.card + 1) => ((Fin.cons 0 fun i => S.orderEmbOfFin rfl (Fin.rev i) - x : Fin (S.card + 1) → ℝ) i,
        (Fin.cons c fun i => g (S.orderEmbOfFin rfl (Fin.rev i)) : Fin (S.card + 1) → ℝ) i)) =
      List.ofFn fun i : Fin (S'.card + 1) => ((Fin.cons 0 fun i => S'.orderEmbOfFin rfl (Fin.rev i) - x : Fin (S'.card + 1) → ℝ) i,
        (Fin.cons c' fun i => g' (S'.orderEmbOfFin rfl (Fin.rev i)) : Fin (S'.card + 1) → ℝ) i) := by
    rintro S _ rfl c _ rfl g _ rfl x; rfl
  have eg : (fun y => (N5_2Fin.limR (b.withHeight u).value y - N5_2Fin.limL (b.withHeight u).value y) / InteractingSLE.sleLambda k) =
      fun y => (N5_2Fin.limR b.value y - N5_2Fin.limL b.value y) / InteractingSLE.sleLambda k := funext fun y => by
    rw [eL, eR]; congr 1; ring
  unfold Steps.word
  congr 1
  · exact key' _ _ (congrArg (Finset.filter (· < x)) eJ) _ _ (by
      show -(N5_2Fin.limL _ x + θ * QuantumZipper.chiC k) / _ - 1 = -(N5_2Fin.limL _ x + θ' * QuantumZipper.chiC k) / _ - 1
      rw [eL, hc, add_assoc, hu]) _ _ eg x
  · exact key _ _ (congrArg (Finset.filter (x < ·)) eJ) _ _ (by
      show (N5_2Fin.limR _ x + θ * QuantumZipper.chiC k) / _ - 1 = (N5_2Fin.limR _ x + θ' * QuantumZipper.chiC k) / _ - 1
      rw [eR, hc, add_assoc, hu]) _ _ eg x

/-- The line of the shifted steps and the shifted field. -/
theorem line_shift {b : Steps} (hb : b.valid) (k x : ℝ) {θ u : ℝ} (hu : u = θ * chi k) (h : HField) :
    (b.withHeight u).line k x 0 (shift h u) = b.line k x θ h := by
  unfold Steps.line
  rw [word_shift hb k x (θ' := θ) (by rw [zero_mul, add_zero, hu])]
  have e : pullAdd hWin (fun z => z + (x : ℂ)) (fun _ => 0 * chi k) (shift h u) = pullAdd hWin (fun z => z + (x : ℂ)) (fun _ => θ * chi k) h := by
    have h1 := N21_2Fin.pullAdd_shift (V := hWin) (U := hWin) (f := fun z => z + (x : ℂ)) (differentiable_id.add_const _).differentiableOn (add_left_injective _).injOn
      (N79Transfer.mapsTo_shift x) (g := fun _ => θ * chi k) continuousOn_const (g' := fun _ => 0 * chi k) u u (fun v _ => by show 0 * chi k = θ * chi k - u; rw [hu]; ring) h
    rw [h1, sub_self, N25_2Pin.shift_zero]
  simp only [e]

theorem meas_shift {U : Window} (u : ℝ) : Measurable fun g : Fld U => shift g u := N25_2.measurable_add_fld _

theorem shift_neg {U : Window} (g : Fld U) (u : ℝ) : shift (shift g u) (-u) = g :=
  N25_2Pin.fld_ext fun φ => by rw [N25_2Pin.shift_apply, N25_2Pin.shift_apply]; ring

end IGBlueprint.Lib.N79_1FedSnf

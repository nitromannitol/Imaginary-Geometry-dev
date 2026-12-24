import IGBlueprint.S30Observation

/-!
# P7: the mean which has the flow line values at the banks

Statements only; nothing here is proved. They stand beside the nodes and change none of them.

`M` is the marked mean of node 30.5. `B` is the germ mean `M0` of node 30.2 moved by the origin,
`B = shift M0 (-origin * r)`. It has the flow line values at the banks (node 30.4, which needs no
compactness), but the observer knows it only modulo the period. The two means agree on tests of
mass zero; in a proper window they are equal. In the plane their equality is lane B.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.PrintedIV
open IGBlueprint

variable {n m : ℕ} {Ω : Type} [MeasurableSpace Ω] {d : Survey n}

/-- **A bank mean.** `harmonic`; the field minus `B` is centred with the Green noise of the
complement, given the record; `banks` is the bank clause of `SurveyRun.prescriptions`, word for
word, for `B`. -/
structure BankMean (P : Measure Ω) (r : SurveyRun d m Ω) (B : Ω → Fld d.b.U) : Prop where
  meas : AEMeasurable B (P.restrict r.positive)
  harmonic : ∀ᵐ x ∂P.restrict r.positive, HarmonicDist (B x) (points (r.complement x))
  noise : GreenGiven (P.restrict r.positive) (readSigma (P.restrict r.positive) r.R)
    (fun x => r.field x - B x) (fun _ => 0) (points ∘ r.complement)
  banks : ∀ᵐ x ∂P.restrict r.positive,
    let V := r.complement x
    ∀ j : Fin m, ∀ t : ℚ, (r.s x j).atCut.containsTime t →
      let i := (r.s x j).label
      let z := d.z i
      let U := around d.b.U z
      let e := (Ray.atClock U (r.γ x i) t).addIndex (-r.origin x)
      Ray.live U (r.γ x i) t → e.freshTip t →
      ∀ f : ℂ → ℂ, ∀ R : ℝ, 0 < R →
        ContinuousOn f (closure (halfDisk R)) → InjOn f (closure (halfDisk R)) →
        DifferentiableOn ℂ f (halfDisk R) → MapsTo f (halfDisk R) (points V) →
        (∀ y ∈ Ioo (-R) R, f y - z ∈ e.trace t) →
        ∀ u ∈ Ioo 0 R, oddAcross u
          (fun w => hvalue (B x) (f w) - (e.mean d.p t (f w-z) - d.θ i*d.p.σ))

/-- **Lane A: the two means.** -/
theorem two_means (P : Measure Ω) (r : SurveyRun d m Ω) (hr : r.legal P) (he : r.escapes P) :
    ∃ M B : Ω → Fld d.b.U, r.marked P M ∧ BankMean P r B ∧
      (∀ᵐ x ∂P.restrict r.positive, ∀ φ : Test d.b.U, mass φ = 0 → M x φ = B x φ) ∧
      (d.b.U ≠ ⊤ → ∀ᵐ x ∂P.restrict r.positive, M x = B x) := by
  sorry

/-- **Lane B: the constant in the plane.** The shape lane A uses; the chart lemma goes into its
proof. -/
theorem plane_constant (P : Measure Ω) (r : SurveyRun d m Ω) (hr : r.legal P) (hU : d.b.U = ⊤)
    (M B : Ω → Fld d.b.U) (hM : r.marked P M) (hB : BankMean P r B)
    (h0 : ∀ᵐ x ∂P.restrict r.positive, ∀ φ : Test d.b.U, mass φ = 0 → M x φ = B x φ) :
    ∀ᵐ x ∂P.restrict r.positive, M x = B x := by
  sorry

end IGBlueprint.PrintedIV

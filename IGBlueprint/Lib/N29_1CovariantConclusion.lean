import IGBlueprint.Lib.N29_1CanonicalOrdering

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N29_1
open IGBlueprint N29_2

/-- The frozen ordering body follows from the canonical real relative-bank covariance.
The normalized field-determined version and entrance invariance are explicit earlier-node
inputs. The remaining scalar transport identity is precisely the difference of the two
selected raw-driver discrepancies at the new capacity origin. -/
theorem ae_ordering_of_relative_driver {Ω : Type} [MeasurableSpace Ω] {p : Seed} {P : Measure Ω}
    {θ : Fin 2 → ℝ} {h : Ω → PlaneField} {γ : Ω → Fin 2 → Ray}
    (hp : p.good) (hq : p.q < 4) (hg : conicPair p P θ h γ)
    (ha : 0 ≤ θ 0) (hb : θ 0 < θ 1) (hc : θ 1 < p.r/p.σ)
    {F : WPField p.r → PlaneRay} (hF : PlaneVersion p F)
    (hInv : HasLawOn (entrance p) (dyadicJoint p) (entrance p))
    (J : WPField p.r → ℤ) (L : WPField p.r → ℝ → ℂ) (hLm : ∀ t : ℝ, Measurable fun y => L y t)
    (hshape : ∀ y, (F y).generated → (∀ t, (F y).η t ≠ 0) → L y = deck (J y) ∘ (F y).tipLog)
    (hprop : ∀ y, (F y).generated → (∀ t, (F y).η t ≠ 0) → ProperLine (F y).tipLog → ProperLine (L y))
    (hread : ∀ H : PlaneField, let y := reduceField p.r H
      let e := F y
      let m := ⌊H (unitTest ⊤) / p.r⌋
      e.generated → (∀ t, e.η t ≠ 0) → ∀ i : ℤ, (e.addIndex i).aligned p H →
        deck i ∘ e.tipLog = deck m ∘ L y)
    (hdiff : let d := (θ 1-θ 0)*p.σ
      ∀ᵐ y ∂wpField p.r,
        let e := F y
        let f := F (y.raise d)
        let c := Real.log 2
        let j := J (y.raise d) + angleOffset p d y
        let j' := J ((dyadicField p y).raise d) + angleOffset p d (dyadicField p y)
        fracTurn (e.U c) + (J (dyadicField p y) : ℝ)*fullTurn - (e.U c+(J y : ℝ)*fullTurn) =
        fracTurn (f.U c) + (j' : ℝ)*fullTurn - (f.U c + (j : ℝ)*fullTurn)) :
    ∀ᵐ x ∂P,
      let a := sheets p (θ 0) (γ x 0)
      let b := sheets p (θ 1) (γ x 1)
      let A := (a 0).project 0
      let B := (b 0).project 0
      A.crossPairs B = ∅ ∧ ¬ A.sharedAny B ∧
      (∀ i j, (a i).line ∧ (b j).line ∧ (a i).crossPairs (b j) = ∅) ∧
      ∀ j, ∃ i, (a i).between (b j) (a (i+1)) := by
  have hreg : ∀ᵐ e ∂p.rayLaw, e.generated ∧ LogProps e :=
    ((N24_5.planeLaw_rayLaw hp).2.1.mono fun _ he => he.1).and (ae_logProps hp hq)
  have hgen : ∀ᵐ y ∂wpField p.r, (F y).generated ∧ ∀ t, (F y).η t ≠ 0 :=
    (ae_planeVersion_of_property hp hF hreg).mono fun _ hy => ⟨hy.1,hy.2.ne⟩
  have htrans := canonical_pointwise_covariance_of_relative_driver hp ((θ 1-θ 0)*p.σ) hF hInv J L hgen hshape hdiff
  exact ae_ordering_of_closed_sides hp hq hg
    ((ae_no_shared_and_no_runAlong hp hq hg hF hInv ha hb hc).mono fun _ hx => hx.1)
    (ae_closed_sides_of_canonical_covariance hp hq hg ha hb hc hF hInv L hLm hprop hread htrans)

end IGBlueprint.Lib.N29_1

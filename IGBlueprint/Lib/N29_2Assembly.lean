import IGBlueprint.Lib.N29_2NormalizePair
import IGBlueprint.Lib.N29_2FixedPair
import IGBlueprint.Lib.N29_2RelativeCovariance

set_option autoImplicit false
noncomputable section

open Filter MeasureTheory Set Topology

namespace IGBlueprint.Lib.N29_2

open IGBlueprint N29_1

/-- Reduction of 29.2 on the actual given pair to the normalized comparison conclusions of
29.1, ordinary normalized-ray regularity and joint mixing, and a single relative-driver
transport identity for the canonical selected indices. -/
theorem fixed_pair_between_of_relative_driver {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {p : Seed}
    (hp : p.good) (hk : p.q < 4) {θ : Fin 2 → ℝ} {h : Ω → PlaneField} {γ : Ω → Fin 2 → Ray}
    (hg : RayFamily (.plane p.r) p P (fun _ => 0) θ h γ) (hd : θ 1 - θ 0 ∈ Ioo 0 (p.r/p.σ))
    {F : WPField p.r → PlaneRay} (hF : PlaneVersion p F)
    (hreg : ∀ᵐ e ∂p.rayLaw, e.generated ∧ LogProps e ∧ Continuous e.tipLog)
    (hMix : Mixing (entrance p) (dyadicJoint p))
    (hordered : ∀ (φ : Fin 2 → ℝ) (δ : Ω → Fin 2 → Ray),
      RayFamily (.plane p.r) p P (fun _ => 0) φ h δ →
      0 ≤ φ 0 → φ 0 < φ 1 → φ 1 < p.r/p.σ →
      ∀ᵐ ω ∂P,
        (∀ i j : ℤ, IsLine (Passage.logLine ⊤ (δ ω 0) p (φ 0) i) ∧ IsLine (Passage.logLine ⊤ (δ ω 1) p (φ 1) j)) ∧
        ¬ ((Passage.logLine ⊤ (δ ω 0) p (φ 0) 0).project 0).sharedAny ((Passage.logLine ⊤ (δ ω 1) p (φ 1) 0).project 0) ∧
        ∀ j : ℤ, ∃ i : ℤ, range (Passage.logLine ⊤ (δ ω 1) p (φ 1) j).pos ⊆
          closure (upSet (Passage.logLine ⊤ (δ ω 0) p (φ 0) i).pos) ∩
          closure (downSet (Passage.logLine ⊤ (δ ω 0) p (φ 0) (i+1)).pos))
    (J : WPField p.r → ℤ) (L : WPField p.r → ℝ → ℂ) (hLm : ∀ t : ℝ, Measurable fun y => L y t)
    (hshape : ∀ y, (F y).generated → (∀ t, (F y).η t ≠ 0) → L y = deck (J y) ∘ (F y).tipLog)
    (hread : ∀ H : PlaneField, let y := reduceField p.r H
      let e := F y
      let m := ⌊H (unitTest ⊤) / p.r⌋
      e.generated → (∀ t, e.η t ≠ 0) → ∀ i : ℤ, (e.addIndex i).aligned p H →
        deck i ∘ e.tipLog = deck m ∘ L y)
    (hdiff : let d := (θ 1 - θ 0) * p.σ
      ∀ᵐ y ∂wpField p.r,
      let e := F y
      let f := F (y.raise d)
      let c := Real.log 2
      let j := J (y.raise d) + angleOffset p d y
      let j' := J ((dyadicField p y).raise d) + angleOffset p d (dyadicField p y)
      fracTurn (e.U c) + (J (dyadicField p y) : ℝ) * fullTurn - (e.U c + (J y : ℝ) * fullTurn) =
      fracTurn (f.U c) + (j' : ℝ) * fullTurn - (f.U c + (j : ℝ) * fullTurn)) :
    ∀ᵐ ω ∂P, range (Passage.logLine ⊤ (γ ω 1) p (θ 1) 0).pos ⊆
      closure (upSet (Passage.logLine ⊤ (γ ω 0) p (θ 0) 0).pos) ∩
      closure (downSet (Passage.logLine ⊤ (γ ω 0) p (θ 0) 1).pos) := by
  let d := (θ 1 - θ 0) * p.σ
  have hσ := seed_sigma_pos hp hk
  have hd' : d ∈ Ioo 0 p.r := ⟨mul_pos hd.1 hσ, (lt_div_iff₀ hσ).1 hd.2⟩
  have hgen : ∀ᵐ y ∂entrance p, y.1.generated := ae_entrance_fst hp (hreg.mono fun _ h => h.1)
  have hcomp := ae_comparable_from_basic_interval hp hk hg hd hgen fun φ δ hδ h0 h1 h2 => by
    filter_upwards [hordered φ δ hδ h0 h1 h2] with ω ho
    intro i j
    exact strict_comparable_at_decks i j ho.1 ho.2.1 (ho.2.2 j)
  have hgen' : ∀ᵐ y ∂wpField p.r, (F y).generated ∧ ∀ t, (F y).η t ≠ 0 :=
    ae_planeVersion_of_property hp hF (Q := fun e => e.generated ∧ ∀ t, e.η t ≠ 0)
      (hreg.mono fun _ he => ⟨he.1, he.2.1.ne⟩)
  have htrans := canonical_covariance_of_relative_driver hp d hF hMix.1 J L hgen' hshape hdiff
  refine fixed_pair_between_of_comparison_covariance hp hg hF hd' hreg hMix ?_ L hLm ?_ hread htrans
  · filter_upwards [hcomp] with ω hc
    exact ⟨hc 0 0, (hc 1 0).symm⟩
  · intro y hy hn hP
    rw [hshape y hy hn]
    exact properLine_deck hP _

end IGBlueprint.Lib.N29_2

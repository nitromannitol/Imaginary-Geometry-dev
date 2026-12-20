import IGBlueprint.Lib.N29_1CovariantConclusion
import IGBlueprint.Lib.N29_2Assembly

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N29_2
open IGBlueprint N29_1

/-- The two ordered-lift propositions follow with the same canonical relative-driver
identity for every genuine conic angle difference. The second conclusion uses the
already proved deterministic additive order and the dyadic mixing input. -/
theorem ae_selected_between_of_all_relative_drivers {Ω : Type} [MeasurableSpace Ω] {p : Seed} {P : Measure Ω}
    {θ : Fin 2 → ℝ} {h : Ω → PlaneField} {γ : Ω → Fin 2 → Ray}
    (hp : p.good) (hq : p.q < 4) (hg : conicPair p P θ h γ)
    (hd : θ 1-θ 0 ∈ Ioo 0 (p.r/p.σ))
    {F : WPField p.r → PlaneRay} (hF : PlaneVersion p F)
    (hMix : Mixing (entrance p) (dyadicJoint p))
    (J : WPField p.r → ℤ) (L : WPField p.r → ℝ → ℂ) (hLm : ∀ t : ℝ, Measurable fun y => L y t)
    (hshape : ∀ y, (F y).generated → (∀ t, (F y).η t ≠ 0) → L y = deck (J y) ∘ (F y).tipLog)
    (hread : ∀ H : PlaneField, let y := reduceField p.r H
      let e := F y
      let m := ⌊H (unitTest ⊤) / p.r⌋
      e.generated → (∀ t, e.η t ≠ 0) → ∀ i : ℤ, (e.addIndex i).aligned p H →
        deck i ∘ e.tipLog = deck m ∘ L y)
    (hdiff : ∀ d ∈ Ioo 0 p.r, ∀ᵐ y ∂wpField p.r,
        let e := F y
        let f := F (y.raise d)
        let c := Real.log 2
        let j := J (y.raise d)+angleOffset p d y
        let j' := J ((dyadicField p y).raise d)+angleOffset p d (dyadicField p y)
        fracTurn (e.U c)+(J (dyadicField p y) : ℝ)*fullTurn-(e.U c+(J y : ℝ)*fullTurn) =
        fracTurn (f.U c)+(j' : ℝ)*fullTurn-(f.U c+(j : ℝ)*fullTurn)) :
    ∀ᵐ x ∂P,
      (sheets p (θ 0) (γ x 0) 0).between (sheets p (θ 1) (γ x 1) 0) (sheets p (θ 0) (γ x 0) 1) := by
  have hreg : ∀ᵐ e ∂p.rayLaw, e.generated ∧ LogProps e ∧ Continuous e.tipLog :=
    ((N24_5.planeLaw_rayLaw hp).2.1.mono fun _ he => he.1).and ((ae_logProps hp hq).and (ae_continuous_tipLog hp hq))
  have hσ := seed_sigma_pos hp hq
  have hprop (y : WPField p.r) (hy : (F y).generated) (hn : ∀ t, (F y).η t ≠ 0)
      (hproper : ProperLine (F y).tipLog) : ProperLine (L y) := by
    rw [hshape y hy hn]
    exact properLine_deck hproper _
  refine fixed_pair_between_of_relative_driver hp hq hg hd hF hreg hMix ?_ J L hLm hshape hread
    (hdiff _ ⟨mul_pos hd.1 hσ,(lt_div_iff₀ hσ).1 hd.2⟩)
  intro φ δ hδ h0 h1 h2
  have h := ae_ordering_of_relative_driver hp hq hδ h0 h1 h2 hF hMix.1 J L hLm hshape hprop hread
    (hdiff _ ⟨mul_pos (sub_pos.2 h1) hσ,(lt_div_iff₀ hσ).1 ((sub_le_self _ h0).trans_lt h2)⟩)
  filter_upwards [h] with x hx
  exact ⟨fun i j => ⟨(hx.2.2.1 i j).1,(hx.2.2.1 i j).2.1⟩,hx.2.1,hx.2.2.2⟩

end IGBlueprint.Lib.N29_2

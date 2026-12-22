import IGBlueprint.Lib.N27_1_BankFamilyNull

/-! 27.1: the fixed-region bank null clause of the collar reference. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N27_1
open LQGMetric Metric RefLaw

theorem BankFixedNull {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    [Nonempty Y] {P : Measure Ω} [IsFiniteMeasure P] {rec₀ : Ω → X} {raw : Ω → Y}
    {K : X → Measure Y} (hK : Given P rec₀ raw K)
    {D : Set X} (hD : MeasurableSet D) {E : Set Ω} {col : Ω → Fld hWin}
    {g : X × Y → Fld hWin} (hg : Measurable g)
    (hloc : ∀ᵐ ω ∂P, ω ∈ E → rec₀ ω ∈ D ∧ col ω = g (rec₀ ω, raw ω))
    {R : Set ℂ} {e' : Side} {k : ℝ}
    (hs : ∀ᵐ r ∂P.map rec₀, r ∈ D →
      let L := K r
      let G := fun y => g (r,y)
      let mb := e'.sign * lam k
      ∃ (V : Window) (C : Corridor) (m : ℂ → ℝ) (σ : ℝ) (F : Y → Fld V),
      C.fits V ∧ Harmonic (points V) m ∧
      (∀ x ∈ C.contacts, ∃ r : ℝ, 0 < r ∧ ∀ t ∈ Ioo (x - r) (x + r),
        Tendsto (fun z => m (C.f z) - σ * C.a z) (𝓝[IGBlueprint.H] (t : ℂ)) (𝓝 mb)) ∧
      Measurable F ∧ L.map F = gffLaw V m ∧
      ((fun y => restrictField C.obs (G y)) =ᵐ[L]
        (fun y => coordField C.obs C.f C.a σ (F y))) ∧
      ∀ z ∈ closure R, z ∈ (hWin : Set ℂ) → z ∈ points C.obs) :
    ∀ B, MeasurableSet[nearFld R] B → gffLaw hWin (fun _ => e'.sign * lam k) B = 0 →
          P (E ∩ col ⁻¹' B) = 0 := by
  intro B hB h0
  exact BankFamilyNull hK hD hg hloc (R := fun _ => R) (mb := fun _ => e'.sign * lam k)
    (B := fun _ => B) hs (measurable_snd (RefLaw.nearFld_le R B hB))
    (Eventually.of_forall fun r _ => ⟨hB, h0⟩)

end IGBlueprint.Lib.N27_1

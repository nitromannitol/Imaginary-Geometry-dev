import IGBlueprint.Lib.N27_1_BankFamilyNull

/-! 27.1: the recordwise fixed-region bank null clause of the collar reference. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N27_1
open LQGMetric Metric RefLaw

theorem BankFixedNull {Ω Rc Y : Type} [MeasurableSpace Ω] [mR : MeasurableSpace Rc] [MeasurableSpace Y]
    [Nonempty Y] {P : Measure Ω} [IsFiniteMeasure P] {rc : Ω → Rc} {raw : Ω → Y}
    {K : Rc → Measure Y} (hK : Given P rc raw K)
    {D : Set Rc} (hD : MeasurableSet D) {E : Set Ω} {col : Ω → Fld hWin}
    {g : Rc × Y → Fld hWin} (hg : Measurable g)
    (hloc : ∀ᵐ ω ∂P, ω ∈ E → rc ω ∈ D ∧ col ω = g (rc ω, raw ω))
    {R : Set ℂ} {e' : Side} {k : ℝ}
    (hs : ∀ᵐ r ∂P.map rc, r ∈ D →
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
    ∀ B : Set (Rc × Fld hWin), MeasurableSet[mR.prod (nearFld R)] B →
          (∀ r, gffLaw hWin (fun _ => e'.sign * lam k) {T | (r, T) ∈ B} = 0) →
          P (E ∩ {x | (rc x, col x) ∈ B}) = 0 := by
  intro B hB h0
  have hj : @Measurable (Rc × Fld hWin) (Rc × Fld hWin) inferInstance
      (mR.prod (nearFld R)) id :=
    measurable_fst.prodMk (measurable_snd.mono le_rfl (RefLaw.nearFld_le R))
  have hsec : ∀ r : Rc, @Measurable (Fld hWin) (Rc × Fld hWin) (nearFld R)
      (mR.prod (nearFld R)) (fun T => (r, T)) := fun r => by
    letI : MeasurableSpace (Fld hWin) := nearFld R
    exact measurable_prodMk_left
  exact BankFamilyNull hK hD hg hloc (R := fun _ => R) (mb := fun _ => e'.sign * lam k)
    (B := fun r => {T | (r, T) ∈ B}) hs (hj hB)
    (Eventually.of_forall fun r _ => ⟨hsec r hB, h0 r⟩)

end IGBlueprint.Lib.N27_1

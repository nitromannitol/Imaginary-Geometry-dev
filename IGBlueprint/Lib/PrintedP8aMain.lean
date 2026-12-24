import IGBlueprint.Lib.PrintedP8aItem3
import IGBlueprint.Lib.PrintedP8aLaws

/-!
# The field given two boundary flow lines

The three conditional laws and the finite energy of the differences of the means, from the statement that the union
mean of two flow lines is a function of the two lines (`UnionMeanReadable`).
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology InnerProductSpace
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.PrintedP8a

open InteractingSLE InteractingSLE.LocalSets InteractingSLE.WholeField

/-- Adding a function harmonic near a point to a field which is a harmonic function there adds the values. -/
theorem hvalue_add_function {A : Set ℂ} (hA : IsOpen A) (hAH : A ⊆ QuantumZipper.H) {g s : HField}
    {v u : ℂ → ℝ} (hv : Harmonic A v) (hu : Harmonic A u) (hgv : Represents g A v)
    (hsu : Represents s A u) {z : ℂ} (hz : z ∈ A) : hvalue (g + s) z = hvalue g z + u z := by
  have hsum : Harmonic A (v + u) := fun w hw => (hv w hw).add (hu w hw)
  have hrep : Represents (g + s) A (v + u) := fun φ hφ => by
    let D : Window := ⟨A, hA⟩
    let ψ : Test D := ⟨φ, φ.contDiff, φ.hasCompactSupport, hφ⟩
    have i1 : Integrable fun z => v z * φ z :=
      IGBlueprint.Lib.N30_2EnergyLocalRep.integrable_mul_test (U := D)
        (fun z hz => (hv z hz).1.continuousAt.continuousWithinAt) ψ
    have i2 : Integrable fun z => u z * φ z :=
      IGBlueprint.Lib.N30_2EnergyLocalRep.integrable_mul_test (U := D)
        (fun z hz => (hu z hz).1.continuousAt.continuousWithinAt) ψ
    have e : (g + s) φ = (∫ z, v z * φ z) + ∫ z, u z * φ z := by
      rw [← hgv φ hφ, ← hsu φ hφ]
      rfl
    rw [e, ← integral_add i1 i2]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    show _ = (v z + u z) * φ z
    ring
  rw [IGBlueprint.Lib.N26_2.hvalue_eq (U := hWin) hA hAH hsum hrep hz,
    IGBlueprint.Lib.N26_2.hvalue_eq (U := hWin) hA hAH hv hgv hz]
  rfl

/-- Finite energy after a cutoff passes to a second function which agrees with the first on the window. -/
theorem dirichletMember_congr {A : Window} {f g : ℂ → ℝ} (h : ∀ z ∈ (A : Set ℂ), f z = g z)
    (hf : dirichletMember A f) : dirichletMember A g := by
  obtain ⟨C, hC, hb⟩ := hf
  refine ⟨C, hC, fun φ => ?_⟩
  have e : ∫ z, g z * φ z = ∫ z, f z * φ z := by
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    show g z * φ z = f z * φ z
    by_cases hz : z ∈ tsupport φ
    · rw [h z (φ.tsupport_subset hz)]
    · rw [image_eq_zero_of_notMem_tsupport hz, mul_zero, mul_zero]
  rw [e]
  exact hb φ

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **The field given two boundary emanating flow lines**, from the measurability of the union mean. -/
theorem boundary_two_law_of_readable {k x y θ φ : ℝ} (hk : flowing k) {b : Steps} (hb : b.valid)
    {h : Ω → HField} (hh : IsGFFWithBoundaryData P h b.value b.changes) {X Y : Ω → Curve}
    (hX : BoundaryLine k b x θ P h X) (hY : BoundaryLine k b y φ P h Y) (h4 : UnionMeanReadable P) :
    let offX : Ω → Set ℂ := fun ω => QuantumZipper.H \ (X ω).finiteTrace
    let offY : Ω → Set ℂ := fun ω => QuantumZipper.H \ (Y ω).finiteTrace
    let rest : Ω → Set ℂ := fun ω => QuantumZipper.H \ ((X ω).finiteTrace ∪ (Y ω).finiteTrace)
    ∃ M MX MY : Ω → HField,
      (∀ᵐ ω ∂P, HarmonicDist (M ω) (rest ω) ∧ HarmonicDist (MX ω) (offX ω) ∧
        HarmonicDist (MY ω) (offY ω)) ∧
      GreenGiven P (readSigma P (fun ω => (X ω, Y ω))) h M rest ∧
      GreenGiven P (readSigma P X) h MX offX ∧
      GreenGiven P (readSigma P Y) h MY offY ∧
      ∀ᵐ ω ∂P, ∀ χ : ℂ → ℝ, smooth χ → HasCompactSupport χ →
        (Disjoint (tsupport χ) (closure ((Y ω).finiteTrace \ (X ω).finiteTrace)) →
          dirichletMember (win (rest ω))
            (fun z => χ z * (hvalue (M ω) z - hvalue (MX ω) z))) ∧
        (Disjoint (tsupport χ) (closure ((X ω).finiteTrace \ (Y ω).finiteTrace)) →
          dirichletMember (win (rest ω))
            (fun z => χ z * (hvalue (M ω) z - hvalue (MY ω) z))) := by
  intro offX offY rest
  have hb' : IsPiecewiseConstantBoundaryData b.value b.changes := hb
  obtain ⟨u₀, hu₀, -⟩ := PiecewiseConstant.existsUnique_isBoundedHarmonicExtension hb'
  obtain ⟨AX, AY, g, gX, gY, ⟨hAX, hAY⟩, hsets, ⟨hlX, hlY⟩, hci, ⟨hunbX, hunbY⟩, ⟨hg, hgX, hgY⟩,
    hharm, hG, hGX, hGY⟩ := exists_means hk hb hh hX hY hu₀ h4
  have hh₀ := Restart.isZeroBoundaryGFF_centredField_of_isGFFWithBoundaryData hh hu₀
  set s := SupercriticalConformalCovariance.GM24.smoothDist upperHalfPlaneOpens u₀ with hs
  refine ⟨fun ω => g ω + s, fun ω => gX ω + s, fun ω => gY ω + s, hharm, hG, hGX, hGY, ?_⟩
  have h3X := IGBlueprint.PrintedIV.union_mean_finite_energy P _ hh₀ AY AX hAY hAX hci.symm hlY hlX
    (Eventually.of_forall hunbX) g gX (by simpa only [union_comm] using hg) hgX
  have h3Y := IGBlueprint.PrintedIV.union_mean_finite_energy P _ hh₀ AX AY hAX hAY hci hlX hlY
    (Eventually.of_forall hunbY) g gY hg hgY
  filter_upwards [h3X, h3Y, hsets, hg.2.1, hgX.2.1, hgY.2.1, hlX.2.1, hlY.2.1] with ω e3X e3Y
    ⟨eX, eY⟩ ⟨v, hv, hvr⟩ ⟨vX, hvX, hvXr⟩ ⟨vY, hvY, hvYr⟩ oX oY χ hχ hχc
  have hrest : QuantumZipper.H \ (AX ω ∪ AY ω) = rest ω := by
    rw [eX, eY]
    ext z
    simp only [rest, Set.mem_sdiff, mem_union, mem_inter_iff]
    tauto
  have hDo : IsOpen (QuantumZipper.H \ (AX ω ∪ AY ω)) := by
    have e : QuantumZipper.H \ (AX ω ∪ AY ω) = (QuantumZipper.H \ AX ω) ∩ (QuantumZipper.H \ AY ω) := by
      ext z
      simp only [Set.mem_sdiff, mem_union, mem_inter_iff, not_or]
      tauto
    rw [e]
    exact oX.2.inter oY.2
  have hDH : QuantumZipper.H \ (AX ω ∪ AY ω) ⊆ QuantumZipper.H := sdiff_subset
  have hsubX : QuantumZipper.H \ (AX ω ∪ AY ω) ⊆ QuantumZipper.H \ AX ω :=
    sdiff_subset_sdiff_right subset_union_left
  have hsubY : QuantumZipper.H \ (AX ω ∪ AY ω) ⊆ QuantumZipper.H \ AY ω :=
    sdiff_subset_sdiff_right subset_union_right
  have hu : Harmonic (QuantumZipper.H \ (AX ω ∪ AY ω)) u₀ := fun z hz => hu₀.1 z (hDH hz)
  have hsu : Represents s (QuantumZipper.H \ (AX ω ∪ AY ω)) u₀ := fun ψ _ => by
    rw [hs]
    exact Coupling.smoothDist_apply_eq
      (fun z hz => (hu₀.1 z hz).1.continuousAt.continuousWithinAt) ψ
  have hwin : (win (rest ω) : Set ℂ) = QuantumZipper.H \ (AX ω ∪ AY ω) := by
    rw [← hrest]
    exact hDo.interior_eq
  have hw : win (QuantumZipper.H \ (AX ω ∪ AY ω)) = win (rest ω) := by rw [hrest]
  have hdiff : ∀ (T : HField) (w : ℂ → ℝ), Harmonic (QuantumZipper.H \ (AX ω ∪ AY ω)) w →
      Represents T (QuantumZipper.H \ (AX ω ∪ AY ω)) w → ∀ z ∈ (win (rest ω) : Set ℂ),
      χ z * (hvalue (g ω) z - hvalue T z) = χ z * (hvalue (g ω + s) z - hvalue (T + s) z) := by
    intro T w hw hT z hz
    rw [hwin] at hz
    rw [hvalue_add_function hDo hDH (g := g ω) (v := v) (fun z hz => hv z hz) hu
        (fun ψ hψ => hvr ψ hψ) hsu hz,
      hvalue_add_function hDo hDH hw hu hT hsu hz]
    ring
  refine ⟨fun hdis => ?_, fun hdis => ?_⟩
  · have hsub : AY ω \ AX ω ⊆ (Y ω).finiteTrace \ (X ω).finiteTrace := by
      rw [eX, eY]
      exact fun z hz => ⟨hz.1.1, fun h => hz.2 ⟨h, hz.1.2⟩⟩
    have h1 := e3X χ hχ hχc (hdis.mono_right (closure_mono hsub))
    rw [union_comm (AY ω), hw] at h1
    exact dirichletMember_congr
      (hdiff (gX ω) vX (fun z hz => hvX z (hsubX hz)) fun ψ hψ => hvXr ψ (hψ.trans hsubX)) h1
  · have hsub : AX ω \ AY ω ⊆ (X ω).finiteTrace \ (Y ω).finiteTrace := by
      rw [eX, eY]
      exact fun z hz => ⟨hz.1.1, fun h => hz.2 ⟨h, hz.1.2⟩⟩
    have h1 := e3Y χ hχ hχc (hdis.mono_right (closure_mono hsub))
    rw [hw] at h1
    exact dirichletMember_congr
      (hdiff (gY ω) vY (fun z hz => hvY z (hsubY hz)) fun ψ hψ => hvYr ψ (hψ.trans hsubY)) h1

end IGBlueprint.Lib.PrintedP8a

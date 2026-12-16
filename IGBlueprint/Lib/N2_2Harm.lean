import IGBlueprint.Lib.N2_2Cond
import InteractingSLE.Spec.Coupling.WholeField9Main
import InteractingSLE.Spec.Sobolev.ThinRange
import InteractingSLE.GFF.LocalSets.Prop39

/-!
# Node 2.2, item 4: the master field is harmonic off the trace

For a stop `τ < ζ` of the driving filtration and a field `M` with `M(ψ) = m(ψ) − I_τ(ψ)` almost surely for each
test, almost surely `M` is harmonic on `ℍ \ η[0, τ]` (`ae_isHarmonicDistOn_master`):

* at the bounded stops `σ_n = τ ∧ n` this is Leo's `WholeField.ae_isHarmonicDistOn_version` (harmonic off the
  label set of the stop), with the label set inside the trace (`WholeField.offLabels_subset_image`);
* the limits `I_τ` and `I_{σ_n}` agree almost surely where the two stops agree (`ilimF_eq_of_eq`), so on
  `{τ ≤ n}` the two fields agree on the countable test family of `Sobolev.testFam`, hence agree
  (`Sobolev.eq_zero_off_of_testFam`).
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology MeasureTheory Function ProbabilityTheory Complex
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.N2_2Integrand

open IGBlueprint IGBlueprint.Lib.N2_2Green IGBlueprint.Lib.N2_2Adapt IGBlueprint.Lib.N2_2Ito
  QuantumZipper InteractingSLE InteractingSLE.Coupling InteractingSLE.Ito LQGMetric

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {q : ℝ} {w : Word} {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {h : Ω → HField}

/-- **Where two stops agree, so do the limits of their predictable sums.** -/
theorem ilimF_eq_of_eq (hC : SignedCoupling q w P F X B h) {τ τ' : Ω → ℝ≥0∞}
    (hτ : IsStoppingTime (filt F P) τ) (hτ' : IsStoppingTime (filt F P) τ') (φ : HTest) :
    ∀ᵐ ω ∂P, τ ω = τ' ω → ilimF hC hτ φ ω = ilimF hC hτ' φ ω := by
  have h1 := (ilimF_spec hC hτ φ).2.2
  have h2 := (ilimF_spec hC hτ' φ).2.2
  obtain ⟨ns, hns, hae1⟩ := h1.exists_seq_tendsto_ae'
  obtain ⟨ns', hns', hae2⟩ := (h2.comp hns).exists_seq_tendsto_ae'
  filter_upwards [hae1, hae2] with ω a1 a2 heq
  have e : ∀ k, predSum (stoppedProcess (noiseC P B) τ) (integrand P X φ) (ns (ns' k)) ω =
      predSum (stoppedProcess (noiseC P B) τ') (integrand P X φ) (ns (ns' k)) ω := fun k => by
    simp only [predSum, elemSum, coef, stoppedProcess, heq]
  refine tendsto_nhds_unique (a1.comp hns') ?_
  refine a2.congr fun k => ?_
  exact (e k).symm

/-- The stop `τ ∧ n`, finite. -/
def locStop (τ : Ω → ℝ≥0∞) (n : ℕ) : Ω → ℝ≥0 := fun ω => min ((τ ω : WithTop ℝ≥0).untopD 0) n

theorem isStoppingTime_locStop {r : RecordedDrive w X} {τ : Ω → ℝ≥0∞}
    (hτ : IsStoppingTime (driveInfo P w X r) τ) (hτζ : ∀ᵐ ω ∂P, τ ω < (X ω).life) (n : ℕ) :
    IsStoppingTime (driveInfo P w X r) fun ω => ((locStop τ n ω : ℝ≥0) : ℝ≥0∞) := by
  have h1 := (isStoppingTime_finStop hτ hτζ).min_const (n : ℝ≥0)
  have e : (fun ω => min (finStop τ ω) ((n : ℝ≥0) : WithTop ℝ≥0)) =
      fun ω => ((locStop τ n ω : ℝ≥0) : WithTop ℝ≥0) := funext fun ω => by
    simp only [finStop, locStop, WithTop.coe_min]
  rw [e] at h1
  exact h1

theorem locStop_le_tau {τ : Ω → ℝ≥0∞} (n : ℕ) {ω : Ω} (hne : τ ω ≠ ⊤) :
    ((locStop τ n ω : ℝ≥0) : ℝ≥0∞) ≤ τ ω := by
  simp only [locStop]
  lift τ ω to ℝ≥0 using hne with a
  have : ((a : ℝ≥0∞) : WithTop ℝ≥0).untopD 0 = a := rfl
  rw [this]
  exact_mod_cast min_le_left _ _

theorem locStop_eq {τ : Ω → ℝ≥0∞} {n : ℕ} {ω : Ω} (hn : τ ω ≤ n) :
    ((locStop τ n ω : ℝ≥0) : ℝ≥0∞) = τ ω := by
  have hne : τ ω ≠ ⊤ := ne_top_of_le_ne_top (by simp) hn
  simp only [locStop]
  lift τ ω to ℝ≥0 using hne with a
  have : ((a : ℝ≥0∞) : WithTop ℝ≥0).untopD 0 = a := rfl
  rw [this]
  have han : a ≤ (n : ℝ≥0) := by exact_mod_cast hn
  rw [min_eq_left han]

section Stop

variable (hC : SignedCoupling q w P F X B h) (hq : 0 < q) (hw : w.ordered) (r : RecordedDrive w X)

include hC hq hw

/-- **Harmonicity at a bounded stop** (Leo's harmonic version off the label set). -/
theorem ae_isHarmonicDistOn_bounded {σ : Ω → ℝ≥0}
    (hσ : IsStoppingTime (driveInfo P w X r) fun ω => ((σ ω : ℝ≥0) : ℝ≥0∞))
    (hσζ : ∀ᵐ ω ∂P, ((σ ω : ℝ≥0) : ℝ≥0∞) < (X ω).life) {N : ℝ≥0} (hσN : ∀ ω, σ ω ≤ N)
    {M : Ω → HField}
    (hmean : ∀ ψ : HTest, (fun ω => M ω ψ) =ᵐ[P]
      fun ω => meanD w q ψ - ilimF hC (isStoppingTime_filt hC r hσ) ψ ω) :
    ∀ᵐ ω ∂P, IsHarmonicDistOn (M ω) (QuantumZipper.H \ (X ω).η '' Icc 0 (σ ω)) := by
  have hP : IsProbabilityMeasure P := hC.1
  have hE := hC.2.1.1
  have hu₀ := mean_ext w q
  have hσ' : IsStoppingTime (drivingFiltration P r) fun ω => ((σ ω : ℝ≥0) : WithTop ℝ≥0) := hσ
  have hh₁ : ∀ ψ : HTest, (fun ω => (M ω - meanD w q) ψ) =ᵐ[P]
      P[fun ω => WholeField.centredField h (w.mean q) ω ψ | hσ'.measurableSpace] := fun ψ => by
    have h2 := condExp_centred hC hq hw r hσ hσζ ψ
    filter_upwards [hmean ψ, h2] with ω h1 h3
    have h3' : (P[fun ω => WholeField.centredField h (w.mean q) ω ψ | hσ'.measurableSpace]) ω =
        -ilimF hC (isStoppingTime_filt hC r hσ) ψ ω := h3
    rw [h3', sub_apply, h1]
    ring
  obtain ⟨G, -, hGgood, hGall⟩ := WholeField.exists_labelEvents hE hq r hσ' hσζ
  have hharm := WholeField.ae_isHarmonicDistOn_version hC.2.1 hq r hσ' hσζ hσN hu₀ hh₁ hGgood hGall
  filter_upwards [hharm, hC.2.2, hE.2.2.2.2, hσζ, hGall] with ω hω hgen hp hlt hgω
  have hoff : WholeField.offLabels G ω ⊆ (X ω).η '' Icc 0 (σ ω) :=
    WholeField.offLabels_subset_image hp.2.2.2.1 hgen hlt fun q hq hl => (hgω q hq).2 hl
  have hcpt : IsCompact ((X ω).η '' Icc 0 (σ ω)) :=
    isCompact_Icc.image_of_continuousOn (hgen.2.1.mono fun t ht =>
      le_trans (ENNReal.coe_le_coe.2 ht.2) hlt.le)
  have hVo : IsOpen (QuantumZipper.H \ (X ω).η '' Icc 0 (σ ω)) := isOpen_H.sdiff hcpt.isClosed
  have e : M ω = (M ω - meanD w q) + meanD w q := (sub_add_cancel _ _).symm
  rw [e]
  refine Coupling.IsHarmonicDistOn.add' hVo (hω _ hVo sdiff_subset ?_)
    (LocalSets.IsHarmonicDistOn.mono (WholeField.isHarmonicDistOn_smoothDist hu₀.1) sdiff_subset)
  exact Set.disjoint_left.2 fun z hz hzA => hz.2 (hoff hzA)

variable {τ : Ω → ℝ≥0∞} (hτ : IsStoppingTime (driveInfo P w X r) τ) (hτζ : ∀ᵐ ω ∂P, τ ω < (X ω).life)

include hτζ

/-- **The master field is harmonic off the trace.** -/
theorem ae_isHarmonicDistOn_master {M : Ω → HField}
    (hmean : ∀ ψ : HTest, (fun ω => M ω ψ) =ᵐ[P]
      fun ω => meanD w q ψ - ilimF hC (isStoppingTime_filt hC r hτ) ψ ω) :
    ∀ᵐ ω ∂P, IsHarmonicDistOn (M ω)
      (IGBlueprint.H \ (IGBlueprint.H ∩ (X ω).track (τ ω).toNNReal)) := by
  have hσ := isStoppingTime_locStop hτ hτζ
  have hσζ : ∀ n, ∀ᵐ ω ∂P, ((locStop τ n ω : ℝ≥0) : ℝ≥0∞) < (X ω).life := fun n => by
    filter_upwards [hτζ] with ω hω
    exact lt_of_le_of_lt (locStop_le_tau n (ne_top_of_lt hω)) hω
  have hex : ∀ n : ℕ, ∃ Mn : Ω → HField, ∀ ψ : HTest, (fun ω => Mn ω ψ) =ᵐ[P]
      fun ω => meanD w q ψ - ilimF hC (isStoppingTime_filt hC r (hσ n)) ψ ω := fun n => by
    obtain ⟨Mn, -, hm, -⟩ := exists_master hC hq hw r (hσ n) (hσζ n)
    exact ⟨Mn, hm⟩
  choose Mn hMn using hex
  have hharm : ∀ n : ℕ, ∀ᵐ ω ∂P, IsHarmonicDistOn (Mn n ω)
      (QuantumZipper.H \ (X ω).η '' Icc 0 (locStop τ n ω)) := fun (n : ℕ) =>
    ae_isHarmonicDistOn_bounded hC hq hw r (hσ n) (hσζ n) (N := n) (fun ω => min_le_right _ _) (hMn n)
  -- on `{τ ≤ n}` the two fields agree
  have hagree : ∀ n : ℕ, ∀ᵐ ω ∂P, τ ω ≤ n → M ω = Mn n ω := fun n => by
    have hi : ∀ i : Sobolev.TestIdx hWin, ∀ᵐ ω ∂P, τ ω ≤ n →
        M ω (Sobolev.testFam i) = Mn n ω (Sobolev.testFam i) := fun i => by
      filter_upwards [hmean (Sobolev.testFam i), hMn n (Sobolev.testFam i),
        ilimF_eq_of_eq hC (isStoppingTime_filt hC r hτ) (isStoppingTime_filt hC r (hσ n))
          (Sobolev.testFam i)] with ω h1 h2 h3 hn
      rw [h1, h2, h3 (locStop_eq hn).symm]
    filter_upwards [ae_all_iff.2 hi] with ω hω hn
    have h0 : ∀ φ : HTest, Disjoint (tsupport φ) (∅ : Set ℂ) → (M ω - Mn n ω) φ = 0 :=
      Sobolev.eq_zero_off_of_testFam (by simp) fun i _ => by
        rw [sub_apply, hω i hn, sub_self]
    ext φ
    have := h0 φ (disjoint_empty _)
    rw [sub_apply, sub_eq_zero] at this
    exact this
  filter_upwards [ae_all_iff.2 hharm, ae_all_iff.2 hagree, hτζ] with ω h1 h2 hlt
  have hne : τ ω ≠ ⊤ := ne_top_of_lt hlt
  obtain ⟨n, hn⟩ := exists_nat_ge (τ ω).toNNReal
  have hn' : τ ω ≤ n := by
    rw [← ENNReal.coe_toNNReal hne]; exact_mod_cast hn
  rw [h2 n hn']
  have e1 : locStop τ n ω = (τ ω).toNNReal := by
    have := locStop_eq (n := n) hn'
    rw [← ENNReal.coe_toNNReal hne] at this
    exact_mod_cast this
  have e2 : IGBlueprint.H \ (IGBlueprint.H ∩ (X ω).track (τ ω).toNNReal) =
      QuantumZipper.H \ (X ω).η '' Icc 0 (locStop τ n ω) := by
    rw [e1, Stage.track]
    exact sdiff_self_inter
  rw [e2]
  exact h1 n

end Stop

end IGBlueprint.Lib.N2_2Integrand

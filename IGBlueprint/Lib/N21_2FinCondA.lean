import IGBlueprint.Lib.N21_2FinObs
import IGBlueprint.Lib.N21_2FinCE
import IGBlueprint.Lib.N21_2FinOut
import IGBlueprint.Lib.N21_2FinPath
import IGBlueprint.Lib.N21_2FinDecode
import IGBlueprint.Lib.N21_2FinStopJt

/-! # Node 21.2: conditional characters of the plane field over one record -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_2Fin

open N20_0

/-- Observations which are Borel functions of each other have the same completed σ-algebra. -/
theorem readSigma_recode {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure Ω} {F : Ω → X} {G : Ω → Y} {D : X → Y} {S : Y → X} (hD : Measurable D) (hS : Measurable S)
    (hG : ∀ᵐ x ∂P, G x = D (F x)) (hF : ∀ᵐ x ∂P, F x = S (G x)) : readSigma P F = readSigma P G := by
  ext A
  rw [N21_2FinK.mem_readSigma, N21_2FinK.mem_readSigma]
  constructor
  · rintro ⟨h, C, hC, hA⟩
    refine ⟨h, S ⁻¹' C, hS hC, ?_⟩
    filter_upwards [hA, hF] with x h1 h2
    rw [h1, mem_preimage, ← h2]
  · rintro ⟨h, C, hC, hA⟩
    refine ⟨h, D ⁻¹' C, hD hC, ?_⟩
    filter_upwards [hA, hG] with x h1 h2
    rw [h1, mem_preimage, ← h2]

/-- The observations read from the radial record. -/
def obsOf (y : RadRecord) : Obs :=
  (y.1, fun j => y.2.1.1 (j : ℝ).toNNReal, fun j => y.2.1.2.1 0 (j : ℝ).toNNReal)

theorem measurable_obsOf : Measurable obsOf :=
  measurable_fst.prodMk ((Measurable.of_eval fun j : ℚ =>
    (measurable_pi_apply (j : ℝ).toNNReal).comp measurable_snd.fst.fst).prodMk
    (Measurable.of_eval fun j : ℚ =>
      (measurable_pi_apply (j : ℝ).toNNReal).comp ((measurable_pi_apply 0).comp measurable_snd.fst.snd.fst)))

theorem obsOf_record (r : Radial) (a : CircleWord) (θ : ℝ≥0) : obsOf (r.record a θ) = obs θ r := rfl

variable {p : Seed} [hg : Fact p.good]
variable {L : CircleWord → Measure DiskPair} {K : Kernel CircleWord DiskPair}

theorem glueRay_cont (s : ℝ) (x : PlaneRecord × Radial) : glueRay s x ∈ planeCont := readRay_cont _

omit hg in
/-- The conditional characters of the plane field over one record of a ray. -/
theorem fibre_char {s : ℝ} {W : Window} (hW : ∀ e : PlaneRay, e.generated → points W ⊆ e.exterior s)
    {e₀ : PlaneRay} (he₀ : FineRay e₀) {M : Radial → ℝ≥0 → DiskField}
    (hM : PathData p.q p.b p.C L (e₀.initial p.ρ s) M) {θ : Radial → ℝ≥0}
    (hθ : RecordStop (radial p.q (p.b/Real.sqrt p.q) (e₀.initial p.ρ s)) Radial.past θ)
    (hgood : ∀ᵐ x ∂L (e₀.initial p.ρ s), (glueRay s (e₀.record p.ρ s, x.1)).generated ∧
      (glueRay s (e₀.record p.ρ s, x.1)).inward s = x.1 ∧
      ∀ t ≤ s, (glueRay s (e₀.record p.ρ s, x.1)).η t = e₀.η t)
    (φ : Test W) :
    condExp (readSigma (L (e₀.initial p.ρ s)) fun x : DiskPair => obs (θ x.1) (radC x.1)) (L (e₀.initial p.ρ s))
      (fun x => cis (planeField W e₀ p s x.2 φ)) =ᵐ[L (e₀.initial p.ρ s)]
      fun x => charGaussian (planeField W e₀ p s (M x.1 (θ x.1)) φ)
        (greenCov ((glueRay s (e₀.record p.ρ s, x.1)).outside (s + θ x.1)) φ φ) := by
  have := hM.prob
  have hWe := hW e₀ he₀.1
  obtain ⟨ψ, hψ, -⟩ := exists_push (U := dWin) (jd he₀.1 hWe) (ji he₀.1 hWe) (jm he₀.1 hWe) φ
  set c := ∫ z, e₀.chartTerm p s z * φ z with hc
  have happ : ∀ k : DiskField, planeField W e₀ p s k φ = k ψ + c := fun k =>
    hψ.apply (jd he₀.1 hWe) (ji he₀.1 hWe) (jm he₀.1 hWe) (contOn_chartTerm he₀.1 p hWe) k
  have hrec : (readSigma (L (e₀.initial p.ρ s)) fun x : DiskPair => x.1.record (e₀.initial p.ρ s) (θ x.1)) =
      readSigma (L (e₀.initial p.ρ s)) fun x : DiskPair => obs (θ x.1) (radC x.1) := by
    refine readSigma_recode (D := obsOf) (S := recOf p.ρ) measurable_obsOf (measurable_recOf p.ρ) ?_ ?_
    · refine hgood.mono fun x hx => ?_
      have h1 := inward_mem_Cset (glueRay_cont s (e₀.record p.ρ s, x.1)) s
      rw [hx.2.1] at h1
      rw [obsOf_record, radC_of_mem h1]
    · refine hgood.mono fun x hx => ?_
      have h1 := inward_mem_Cset (glueRay_cont s (e₀.record p.ρ s, x.1)) s
      rw [hx.2.1] at h1
      have h2 : x.1.life = ⊤ := by rw [← hx.2.1]; rfl
      rw [radC_of_mem h1]
      refine (recOf_obs h1 h2 (fun i hi0 => ?_) _ _ p.ρ (θ x.1)).symm
      rw [← hx.2.1]
      funext u
      show (if i = 0 then _ else (0 : ℝ)) = 0
      rw [ite_eq_right hi0]
  have h1 := hM.char θ hθ ψ
  rw [hrec] at h1
  have h2 := condExp_smul (μ := L (e₀.initial p.ρ s)) (cis c) (fun x : DiskPair => cis (x.2 ψ))
    (readSigma (L (e₀.initial p.ρ s)) fun x : DiskPair => obs (θ x.1) (radC x.1))
  have h3 : (fun x : DiskPair => cis (planeField W e₀ p s x.2 φ)) = cis c • fun x : DiskPair => cis (x.2 ψ) := by
    funext x
    rw [happ, add_comm, N21_2.cis_add]; rfl
  rw [h3]
  filter_upwards [h1, h2, hgood] with x h1 h2 hx
  obtain ⟨he', hi, hη⟩ := hx
  rw [h2, Pi.smul_apply, h1, smul_eq_mul, cis_charGaussian, happ]
  congr 1
  have hj : (glueRay s (e₀.record p.ρ s, x.1)).jCoord s = e₀.jCoord s := jCoord_past (trace_past hη)
  have h4 := green_step he' s (θ x.1) (hW _ he') (φ := φ) (ψ := ψ) (by rw [hj]; exact hψ)
  rw [h4, hi]

end IGBlueprint.Lib.N21_2Fin

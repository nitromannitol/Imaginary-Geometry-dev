import IGBlueprint.Lib.N66_3FinLwn
import IGBlueprint.Lib.N48_3FinShz
import IGBlueprint.Lib.N44_2FinCpl
import IGBlueprint.Lib.N29_8FinProj

/-!
# Node 66.3: the path of the kernels is the graph path of its field

`Knl.prj`: the projection identities at the observed times. `Knl.graph`: a path with kernels as in `Knl` collapses onto the stage of the graph path
of its field.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N66_3Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_4Fin
open IGBlueprint.Lib.N44_2Fin (Lab gp gp_of gp_mem Prj)
open IGBlueprint.Lib.N29_8Fin (bR)

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {Y : Type} [MeasurableSpace Y] {c : ℕ → Ω → Y} {s : ℕ → ℝ≥0} {S : Set Ω} {E : ℕ → Set Ω}
  {T : ℕ → Ω → ℝ≥0} {X : Ω → HalfPath} {ω₀ : Ω} [IsProbabilityMeasure P] [StandardBorelSpace Ω] [StandardBorelSpace Y] {K : ℝ} {w : Word} {b p : ℝ}
  {f : Ω → HField} {W : Ω → ℝ≥0 → ℝ} {n : ℕ → Ω → ℤ} {ℋ : ℕ → MeasurableSpace Ω} {M : ℕ → Ω → HField} {D : ℕ → Ω → Set ℂ}

section
variable (h : Obs P c s S E T X) (k : Knl P c S E T X K w b p f W n ℋ M D) (j : Knh P S E T X W M D)
include h k j

/-- **The projection identities.** -/
theorem Knl.prj (h0 : ω₀ ∈ S) : Prj P (fun i => readSigma P (c i)) (fun i => gp S ω₀ ⁻¹' E i) (fun i ω => (E i).indicator (T i) (gp S ω₀ ω))
    (fun ω => X (gp S ω₀ ω)) f := by
  intro i V hV g Ξ A hA hAE
  obtain ⟨μ, hμ⟩ := k.gff
  have hA' : MeasurableSet[ℋ i] A := k.fine i _ hA
  have iF : ∀ φ : HTest, Integrable (fun ω => cis (f ω φ)) P := fun φ => by
    have := N44_2Fin.cis_int (P := P) (N29_8Fin.memLp_gff hμ φ).1 1
    simpa using this
  rw [← setIntegral_condExp (k.le i) (iF _) hA', ← setIntegral_condExp (k.le i) (iF Ξ) hA', ← integral_const_mul]
  refine setIntegral_congr_ae (k.le i _ hA') ?_
  filter_upwards [k.char i (InteractingSLE.LocalSets.lapTest V g + Ξ), k.char i Ξ, j.opn i, j.harm i, h.ae] with ω a1 a2 a3 a4 a5 hω
  obtain ⟨b1, b2⟩ := hAE ω hω
  have b1 : gp S ω₀ ω ∈ E i := b1
  rw [gp_of a5] at b1
  have b3 : (V : Set ℂ) ⊆ D i ω := by
    refine subset_trans ?_ (j.ext i ω a5 b1)
    have b4 : (V : Set ℂ) ⊆ (X (gp S ω₀ ω)).exterior ((E i).indicator (T i) (gp S ω₀ ω)) := b2
    rwa [gp_of a5, indicator_of_mem b1] at b4
  rw [a1, a2]
  exact N29_8Fin.cg_factor a3 (j.sub i ω) a4 hV b3 g Ξ

end

/-- **The path of the kernels is the graph path of its field.** -/
theorem Knl.graph (h : Obs P c s S E T X) (k : Knl P c S E T X K w (bR K w) p f W n ℋ M D) (j : Knh P S E T X W M D) (hp : 0 < p)
    (hcum : ∀ s, 2 + w.cum s 0 ∈ Ioc 0 (p / 2)) (hf : GFF P f (w.mean K)) :
    ∀ᵐ ω ∂P, ∃ Y : Stage, (X ω).collapse Y ∧ Y.generated ∧ graphPath K w (f ω) = Y.path := by
  obtain ⟨ω₀, h0⟩ := h.ae.exists
  have h1 := k.lawn h h0
  have h2 := h1.toLaw k.legal k.pos hp hcum (ae_of_all _ fun ω => ⟨W (gp S ω₀ ω), j.capc _ (gp_mem h0 ω), fun i _ => rfl⟩)
  filter_upwards [h2.graph (k.prj h j h0) k.legal k.pos hf, h.ae] with ω a1 a2
  rwa [gp_of a2] at a1

end IGBlueprint.Lib.N66_3Fin

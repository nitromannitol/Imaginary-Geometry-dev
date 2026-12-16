import IGBlueprint.Couplings
import InteractingSLE.Spec.Sec2.CriticalLifetime
import InteractingSLE.Spec.Coupling.MartMeans2Announce

/-!
# Helpers for node 2.2

The finite limits at a finite lifetime (IG I, Aux. lemma 3, `ae_tendsto_threshold` of Leo's library) and
the announcing sequence of the lifetime in the driving filtration
(`IsIntegratedSLEEvolution.exists_isAnnouncingSeq_drivingFiltration`), read in the package's coordinates.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N2_2

open IGBlueprint

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- The recorded drive carried by a signed coupling (the measurability witness of its optional
hull clause). -/
theorem recordedDrive_of_coupling {q : ℝ} {w : Word} {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
    {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {h : Ω → HField}
    (hC : SignedCoupling q w P F X B h) : RecordedDrive w X :=
  hC.2.1.2.2.2.choose

theorem finiteLimits_of_coupling {q : ℝ} {w : Word} (hq : 0 < q) {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {h : Ω → HField}
    (hC : SignedCoupling q w P F X B h) :
    ∀ᵐ ω ∂P, (X ω).toDrive.finiteLimits w := by
  haveI := hC.1
  have hE := hC.2.1.1
  filter_upwards [hE.ae_tendsto_threshold hq] with ω hω
  intro t ht hlife
  obtain ⟨w₀, vL₀, vR₀, hT, -⟩ := hω t ht hlife
  refine ⟨⟨w₀, (continuous_fst.tendsto _).comp hT⟩, ?_⟩
  intro s i hi
  cases s with
  | left =>
    have hi' : i < w.left.length := by simpa [Word.atSide, Side.select] using hi
    refine ⟨vL₀ ⟨i, hi'⟩, ?_⟩
    have h2 := ((continuous_apply (⟨i, hi'⟩ : Fin w.left.length)).comp
      (continuous_fst.comp continuous_snd)).tendsto _ |>.comp hT
    exact h2
  | right =>
    have hi' : i < w.right.length := by simpa [Word.atSide, Side.select] using hi
    refine ⟨vR₀ ⟨i, hi'⟩, ?_⟩
    have h2 := ((continuous_apply (⟨i, hi'⟩ : Fin w.right.length)).comp
      (continuous_snd.comp continuous_snd)).tendsto _ |>.comp hT
    exact h2

theorem announced_of_coupling {q : ℝ} {w : Word} (hq : 0 < q) (hw : w.ready) {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {h : Ω → HField}
    (hC : SignedCoupling q w P F X B h) (r : RecordedDrive w X) :
    Announced P (driveInfo P w X r) (fun ω => (X ω).life) := by
  haveI := hC.1
  obtain ⟨T, ⟨hstop, hmono, hlt, hex⟩, hle⟩ :=
    hC.2.1.1.exists_isAnnouncingSeq_drivingFiltration hq hw.2 r
  refine ⟨fun n ω => (T n ω : ℝ≥0∞), hstop, ?_⟩
  have hlt' : ∀ᵐ ω ∂P, ∀ n, ((T n ω : ℝ≥0∞)) < (X ω).life := ae_all_iff.2 hlt
  filter_upwards [hlt', hex] with ω h1 h2
  have hmono' : Monotone fun n => (T n ω : ℝ≥0∞) := fun a b hab => by
    have := hmono ω hab
    simp only at this ⊢
    exact_mod_cast this
  refine ⟨hmono', fun n => ⟨h1 n, by exact_mod_cast hle n ω⟩, ?_⟩
  have hsup : (⨆ n, (T n ω : ℝ≥0∞)) = (X ω).life := by
    refine le_antisymm (iSup_le fun n => (h1 n).le) ?_
    by_contra hcon
    push Not at hcon
    obtain ⟨t, ht1, ht2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hcon
    obtain ⟨n, hn⟩ := h2 t ht2
    have : (t : ℝ≥0∞) ≤ ⨆ n, (T n ω : ℝ≥0∞) := le_iSup_of_le n (by exact_mod_cast hn)
    exact absurd ht1 (not_lt.2 this)
  rw [← hsup]
  exact tendsto_atTop_iSup hmono'

end IGBlueprint.Lib.N2_2

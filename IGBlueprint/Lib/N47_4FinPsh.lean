import IGBlueprint.Lib.N47_4FinLmt
import IGBlueprint.Lib.N37_4FinGau
import IGBlueprint.Lib.N66_1FinLaw
import IGBlueprint.Lib.N63_1FinLvt

/-!
# Node 47.4: tests and fields in the chart of a cell

`Push`: the push of a test by a chart of a cell. The character of the field at a test in one cell is that of the field in this cell.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real ENNReal

namespace IGBlueprint.Lib.N47_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin (gc)
open IGBlueprint.Lib.N21_2Fin (IsPush)

/-- A univalent map of the half-plane into itself. -/
structure Uni (F : ℂ → ℂ) : Prop where
  hol : DifferentiableOn ℂ F H
  inj : InjOn F H
  map : MapsTo F H H

variable {F : ℂ → ℂ}

theorem Uni.isOpen (h : Uni F) : IsOpen (F '' H) := QuantumZipper.CA.isOpen_image_of_injOn' QuantumZipper.isOpen_H h.hol h.inj

/-- The image as a window. -/
def Uni.win (h : Uni F) : Window := ⟨F '' H, h.isOpen⟩

theorem Uni.win_le (h : Uni F) : h.win ≤ hWin := fun _ ⟨_, hz, e⟩ => e ▸ h.map hz

theorem Uni.push (h : Uni F) (ψ : HTest) : ∃ φ : HTest, IsPush F hWin ψ φ ∧ tsupport (φ : ℂ → ℝ) ⊆ F '' tsupport (ψ : ℂ → ℝ) :=
  N21_2Fin.exists_push (V := hWin) (U := hWin) h.hol h.inj h.map ψ

/-- **Every test in the image is a push.** -/
theorem Uni.pull (h : Uni F) (φ : HTest) (hφ : tsupport (φ : ℂ → ℝ) ⊆ F '' H) : ∃ ψ : HTest, IsPush F hWin ψ φ := by
  obtain ⟨g, hg1, hg2⟩ : ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (F '' H) ∧ ∀ ξ ∈ H, g (F ξ) = ξ :=
    ⟨_, QuantumZipper.CA.differentiableOn_univalentOPH_symm QuantumZipper.isOpen_H h.hol h.inj,
      fun ξ hξ => QuantumZipper.CA.univalentOPH_symm_apply_apply QuantumZipper.isOpen_H h.hol h.inj hξ⟩
  have hgi : InjOn g (F '' H) := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ e
    rw [hg2 a ha, hg2 b hb] at e; rw [e]
  have hgm : MapsTo g (F '' H) H := by rintro _ ⟨a, ha, rfl⟩; rw [hg2 a ha]; exact ha
  let φ' : Test h.win := ⟨φ, φ.contDiff, φ.hasCompactSupport, hφ⟩
  obtain ⟨ψ, h1, -⟩ := N21_2Fin.exists_push (V := h.win) (U := hWin) hg1 hgi hgm φ'
  refine ⟨ψ, h1.inv (g := F) (W := hWin) (V := h.win) hg1 hgi (fun z hz => ?_) (fun y hy => ?_) (fun z hz => ?_) ?_⟩
  · exact image_eq_zero_of_notMem_tsupport fun hh => hz (hφ hh)
  · exact ψ.tsupport_subset (subset_tsupport _ hy)
  · exact ⟨F z, ⟨z, hz, rfl⟩, hg2 z hz⟩
  · rintro _ ⟨a, ha, rfl⟩; rw [hg2 a ha]

variable {ψ φ : HTest}

theorem Uni.supp (h : Uni F) (hp : IsPush F hWin ψ φ) : tsupport (φ : ℂ → ℝ) ⊆ F '' H := by
  obtain ⟨φ', h1, h2⟩ := h.push ψ
  rw [hp.unique (V := hWin) h.hol h.inj h1]
  exact h2.trans (image_mono ψ.tsupport_subset)

theorem Uni.green (h : Uni F) (hp : IsPush F hWin ψ φ) : gc (F '' H) φ φ = gc H ψ ψ := by
  let φ' : Test h.win := ⟨φ, φ.contDiff, φ.hasCompactSupport, h.supp hp⟩
  have hp' : IsPush F hWin ψ φ' := hp
  have h1 := N24_3Fin.green_push (U := h.win) (V := hWin) (g := F) h.hol h.inj.bijOn_image (K := ∅) (K' := ∅) isClosed_empty isClosed_empty
    (fun z _ => Iff.rfl) hp' hp'
  rwa [sdiff_empty, sdiff_empty] at h1

theorem Uni.apply (h : Uni F) (hp : IsPush F hWin ψ φ) {β : ℂ → ℝ} (hβ : ContinuousOn β H) (T : HField) :
    pullAdd hWin F β T ψ = T φ + ∫ z, β z * ψ z := hp.apply (V := hWin) (U := hWin) h.hol h.inj h.map hβ T

theorem Uni.integral (h : Uni F) (hp : IsPush F hWin ψ φ) {m m' : ℂ → ℝ} (e : ∀ z ∈ H, m (F z) = m' z) : ∫ y, m y * φ y = ∫ z, m' z * ψ z := by
  rw [hp.integral (V := hWin) (U := hWin) h.hol h.inj h.map m]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  show m (F z) * ψ z = m' z * ψ z
  by_cases hz : z ∈ H
  · rw [e z hz]
  · rw [image_eq_zero_of_notMem_tsupport fun hh => hz (ψ.tsupport_subset hh), mul_zero, mul_zero]

/-! ### The field in the chart of a cell -/

variable {K : ℝ} {w : Word} {u : ℂ} {Z : BankPair} {X : Curve} {t : Sph}

/-- The outward field in a cell. -/
def cOut (R : RoundCell) (K : ℝ) (u : ℂ) (g : HField) : HField :=
  coordField hWin (localCoord (R.chart u)) R.arg (chi (dual K)) (centeredOut (dual K) g)

theorem cOut_eq (R : RoundCell) (g : HField) : centeredOut (dual K) (R.field K u g) = cOut R K u g := N63_1Fin.out_in K _

/-- The law of the outward field in a cell. -/
theorem cOut_law {ν : Measure HField} {R : RoundCell} (hK : 0 < K) (hb : R.b.valid) (h : HasLawOn ν (R.field K u) ((R.b.innerWord K).field K)) :
    HasLawOn ν (cOut R K u) R.b.law := by
  have hm := N56_9Fin.meas_out (dual K)
  have e : cOut R K u = centeredOut (dual K) ∘ R.field K u := funext fun g => (cOut_eq R g).symm
  refine ⟨e ▸ hm.comp_aemeasurable h.1, ?_⟩
  rw [e, ← AEMeasurable.map_map_of_aemeasurable hm.aemeasurable h.1, h.2, ← N66_1Fin.inner_law hK hb,
    Measure.map_map hm (N48_1Fin.meas_in _)]
  have : centeredOut (dual K) ∘ signedIn (dual K) = id := funext fun G => N63_1Fin.out_in K G
  rw [this, Measure.map_id]

theorem Rnd.uni (h : Rnd K u Z X t) {C : Chamber} (hC : C ∈ Z.disks) {f : SphereMap} (hf : Z.fits C f) : Uni (localCoord (toOut u ∘ f)) :=
  ⟨h.chart_hol hC hf, (h.chart_inj hC hf).mono subset_closure, fun _ hz => h.chart_half hC hf hz⟩

end IGBlueprint.Lib.N47_4Fin

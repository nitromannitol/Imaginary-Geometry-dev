import IGBlueprint.Lib.N11_1RepNearLaw
import IGBlueprint.Lib.N11_1FinHar
import IGBlueprint.Lib.N11_1FinVan
import Mathlib.Analysis.Complex.Harmonic.Analytic

/-! # Node 11.1, `Near`: the affinity of the laws in the gates from the means and the traces -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal
open IGBlueprint.Lib.N11_1FinAff (Gs af)
open IGBlueprint.Lib.N11_1FinCov (box box_mono cells ccells mem_cells isOpen_box isOpen_cells cells_mono Gated HCut push push_apply cell_unique exists_hcut exists_stepF pair_small)
open IGBlueprint.Lib.N11_1FinRail
open IGBlueprint.Lib.N11_1FinGeo
open IGBlueprint.Lib.N11_1FinDefs
open IGBlueprint.Lib.N11_1FinDec (Van mb)
open IGBlueprint.Lib.N11_1FinCap (Mv)

namespace IGBlueprint.Lib.N11_1RepNear

open IGBlueprint IGBlueprint.Lib.N11_1Rep

variable {n : ℕ} {P P' : Partition n} {N : ℕ} {B δ k : ℝ} {e e' : Curve} {K K' : Measure HField} {m m' : ℂ → ℝ}

open Classical in
/-- Functions on the gates placed side by side. -/
def uu (d : Fin n → ℂ → ℝ) (z : ℂ) : ℝ :=
  if h : ∃ i : Fin n, |z.re - 10 * i| < 4 then d h.choose (z - ((10 * (h.choose : ℝ) : ℝ) : ℂ)) else 0

theorem uu_eq (d : Fin n → ℂ → ℝ) {i : Fin n} {z : ℂ} (hz : |z.re - 10 * i| < 4) :
    uu d z = d i (z - ((10 * (i : ℝ) : ℝ) : ℂ)) := by
  have h : ∃ i : Fin n, |z.re - 10 * i| < 4 := ⟨i, hz⟩
  have e : h.choose = i := cell_unique (h.choose_spec.trans (by norm_num)) (hz.trans (by norm_num))
  unfold uu
  rw [dite_eq_left h, e]

theorem uu_near (d : Fin n → ℂ → ℝ) {i : Fin n} {z : ℂ} (hz : |z.re - 10 * i| < 4) :
    uu d =ᶠ[𝓝 z] fun z => d i (z - ((10 * (i : ℝ) : ℝ) : ℂ)) := by
  have h3 : {w : ℂ | |w.re - 10 * i| < 4} ∈ 𝓝 z :=
    (isOpen_lt ((Complex.continuous_re.sub continuous_const).abs) continuous_const).mem_nhds hz
  filter_upwards [h3] with w hw using uu_eq d hw

theorem push_meas {S : Set ℂ} {F : ℂ → ℂ} {g : ℂ → ℝ} (hS : IsOpen S) (hd : DifferentiableOn ℂ F S)
    (hF : InjOn F S) (hg : ContinuousOn g S) : Measurable (push S F g) := by
  classical
  have hO : IsOpen (F '' S) := (QuantumZipper.CA.univalentOPH hS hd hF).open_target
  have h1 : ContinuousOn (fun w => g (Function.invFunOn F S w)) (F '' S) :=
    hg.comp (inv_diff hS hd hF).continuousOn fun w hw => Function.invFunOn_mem hw
  have h2 := h1.measurable_piecewise (continuousOn_const (c := (0 : ℝ)) (s := (F '' S)ᶜ)) hO.measurableSet
  convert h2 using 1
  funext w
  unfold push Set.piecewise
  congr 1

theorem push_cont {S : Set ℂ} {F : ℂ → ℂ} {g : ℂ → ℝ} (hS : IsOpen S) (hd : DifferentiableOn ℂ F S)
    (hF : InjOn F S) (hg : ContinuousOn g S) : ContinuousOn (push S F g) (F '' S) := by
  have h1 : ContinuousOn (fun w => g (Function.invFunOn F S w)) (F '' S) :=
    hg.comp (inv_diff hS hd hF).continuousOn fun w hw => Function.invFunOn_mem hw
  refine h1.congr fun w hw => ?_
  unfold push
  rw [ite_eq_left hw]

/-- Integrability against a test. -/
theorem int_test {u φ : ℂ → ℝ} {O : Set ℂ} (hu : ContinuousOn u O) (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ O) : Integrable fun z => u z * φ z := by
  have h1 : IntegrableOn (fun z => u z * φ z) (tsupport φ) :=
    ((hu.mono hs).mul hφ.continuousOn).integrableOn_compact hc
  rw [← integrableOn_iff_integrable_of_support_subset (s := tsupport φ)]
  · exact h1
  · intro z hz
    refine subset_tsupport _ fun h => hz ?_
    show u z * φ z = 0
    rw [h, mul_zero]

theorem slab_cells (i : Fin n) {z : ℂ} (hz : z ∈ points slab) :
    z + ((10 * (i : ℝ) : ℝ) : ℂ) ∈ box (cells n (31 / 10)) 0 1 := by
  have h1 : 1 < z.re ∧ z.re < 3 := hz.1
  refine ⟨mem_cells.2 ⟨i, ?_⟩, ?_⟩
  · rw [Complex.add_re, Complex.ofReal_re, add_sub_cancel_right, abs_lt]
    constructor <;> linarith [h1.1, h1.2]
  · rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact hz.2

end IGBlueprint.Lib.N11_1RepNear

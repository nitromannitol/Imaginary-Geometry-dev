import IGBlueprint.Lib.N7_1Heights
import IGBlueprint.Lib.N4_5J
import IGBlueprint.Lib.N9_5M
import IGBlueprint.Lib.N25_2Markov
import LQGMetric.Complex.HarmonicComp
import InteractingSLE.Spec.Sec7.StripSysField
import InteractingSLE.Impl.ForceBoundaryData
import InteractingSLE.Frozen.Spec.existsUnique_isBoundedHarmonicExtension_forceBoundaryData

/-!
# Node 7.1: the field of a word and its negated exchange

IG.tex 2691-2692: "Negating the field and reversing the endpoints reverses the cumulatives in
physical wall order."

* `gff_word`: the identity of `w.field q` is a GFF with the boundary data of `w`.
* `ext_check`: minus the mean of `w` read through `J(z) = -z⁻¹` is the bounded harmonic extension
  of the boundary data of `w.check` (from `N7_1H.heights_check`).
* `gff_check`: under `w.field q`, the field `pullAdd hWin J 0 (-h)` (the coordinate change of
  `J` adds nothing at `κ = 4`, and is not added here at any `q`) is a GFF with the boundary data
  of `w.check` (Leo's conformal invariance of the zero-boundary GFF, through `N4_5J.zbgff_pull`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open InteractingSLE (Chart)
open LQGMetric (IsZBGFFProcess)

namespace IGBlueprint.Lib.N7_1F

open IGBlueprint IGBlueprint.Lib

/-! ### The mean of a word -/

theorem mean_spec (q : ℝ) (w : Word) :
    InteractingSLE.IsBoundedHarmonicExtension (w.heights q) w.marks (w.mean q) := by
  obtain ⟨u, hu, -⟩ := InteractingSLE.existsUnique_isBoundedHarmonicExtension_forceBoundaryData
    q w.ρL w.ρR w.xL w.xR
  exact Classical.epsilon_spec (p := InteractingSLE.IsBoundedHarmonicExtension (w.heights q)
    w.marks) ⟨u, hu⟩

theorem locInt_mean (q : ℝ) (w : Word) : LocallyIntegrableOn (w.mean q) (points hWin) := by
  have h := (mean_spec q w).1
  exact ContinuousOn.locallyIntegrableOn (fun z hz => (h z hz).1.continuousAt.continuousWithinAt)
    QuantumZipper.isOpen_H.measurableSet

theorem hWin_adm : LQGMetric.ZBAdmissible hWin := LQGMetric.zbAdmissible_of_subset_H subset_rfl

/-- Two functions equal on `H` have the same integral against a test of `H`. -/
theorem integral_congr_H {u v : ℂ → ℝ} (huv : EqOn u v QuantumZipper.H) (φ : HTest) :
    ∫ z, u z * φ z = ∫ z, v z * φ z := by
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ QuantumZipper.H
  · simp only [huv hz]
  · have h0 : φ z = 0 := φ.zero_on_compl hz
    simp only [h0, mul_zero]

/-- The zero-boundary process of the word field. -/
theorem zb_word (q : ℝ) (w : Word) :
    IsZBGFFProcess hWin (fun φ (f : HField) => f φ - ∫ z, w.mean q z * φ z) (w.field q) := by
  have h := N25_2.gff_gffLaw hWin_adm (locInt_mean q w)
  exact h.2.2

theorem isProb_word (q : ℝ) (w : Word) : IsProbabilityMeasure (w.field q) :=
  (N25_2.gff_gffLaw hWin_adm (locInt_mean q w)).1

/-- **The word field is a GFF with the boundary data of the word.** -/
theorem gff_word (q : ℝ) (w : Word) :
    InteractingSLE.IsGFFWithBoundaryData (w.field q) id (w.heights q) w.marks := by
  refine ⟨measurable_id, fun u₀ hu₀ => ?_⟩
  have he : EqOn u₀ (w.mean q) QuantumZipper.H :=
    InteractingSLE.Impl.eqOn_of_isBoundedHarmonicExtension (N7_1H.finite_marks w)
      (mean_spec q w) hu₀
  have e : (fun φ (f : HField) => id f φ - ∫ z, u₀ z * φ z) =
      fun φ (f : HField) => f φ - ∫ z, w.mean q z * φ z := by
    funext φ f
    rw [integral_congr_H he φ]
    rfl
  rw [e]
  exact zb_word q w

/-! ### The exchange `J(z) = -z⁻¹` -/

/-- The exchange of the ends. -/
def J (z : ℂ) : ℂ := -z⁻¹

theorem J_mem {z : ℂ} (hz : z ∈ QuantumZipper.H) : J z ∈ QuantumZipper.H := by
  have hz' : 0 < z.im := hz
  show 0 < (-z⁻¹).im
  rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
  exact div_pos hz' (Complex.normSq_pos.2 fun h => by rw [h] at hz'; simp at hz')

theorem ne_zero_of_mem {z : ℂ} (hz : z ∈ QuantumZipper.H) : z ≠ 0 := fun h => by
  have hz' : 0 < z.im := hz
  rw [h] at hz'
  simp at hz'

theorem J_J {z : ℂ} (hz : z ≠ 0) : J (J z) = z := by
  simp [J, inv_neg, inv_inv]

theorem mapsTo_J : MapsTo J QuantumZipper.H QuantumZipper.H := fun _ hz => J_mem hz

theorem differentiableOn_J : DifferentiableOn ℂ J QuantumZipper.H := fun z hz =>
  ((differentiableAt_inv (ne_zero_of_mem hz)).neg).differentiableWithinAt

theorem injOn_J : InjOn J QuantumZipper.H := fun a ha b hb hab => by
  rw [← J_J (ne_zero_of_mem ha), hab, J_J (ne_zero_of_mem hb)]

theorem deriv_J_ne {z : ℂ} (hz : z ≠ 0) : deriv J z ≠ 0 := by
  have hd : HasDerivAt (fun y : ℂ => -y⁻¹) (-(-(z ^ 2)⁻¹)) z := (hasDerivAt_inv hz).neg
  rw [show J = fun y : ℂ => -y⁻¹ from rfl, hd.deriv, neg_neg]
  exact inv_ne_zero (pow_ne_zero 2 hz)

theorem image_J : J '' QuantumZipper.H = QuantumZipper.H := by
  refine Subset.antisymm (image_subset_iff.2 fun z hz => J_mem hz) fun z hz => ?_
  exact ⟨J z, J_mem hz, J_J (ne_zero_of_mem hz)⟩

/-- The chart of `J` with zero lift. -/
abbrev cJ : Chart := N4_5J.pchart J (fun _ => 0)

theorem cJ_conformal : cJ.IsConformal :=
  N4_5J.isConformal_pchart differentiableOn_J mapsTo_J injOn_J

theorem cJ_dom : (cJ.dom : Set ℂ) = QuantumZipper.H := by
  rw [cJ_conformal.coe_dom]
  exact image_J

/-! ### The boundary data after the exchange -/

theorem tendsto_J {x : ℝ} (hx : x ≠ 0) :
    Tendsto J (𝓝[QuantumZipper.H] (x : ℂ)) (𝓝[QuantumZipper.H] ((-x⁻¹ : ℝ) : ℂ)) := by
  have hx' : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx
  have hc : ContinuousAt J (x : ℂ) := ((continuousAt_inv₀ hx').neg)
  have e : J (x : ℂ) = ((-x⁻¹ : ℝ) : ℂ) := by simp [J]
  refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun z hz => J_mem hz⟩
  rw [← e]
  exact hc.tendsto.mono_left nhdsWithin_le_nhds

/-- **Minus the mean read through `J` extends the data of the reversed word.** -/
theorem ext_check (q : ℝ) (w : Word) (hw : w.ordered) :
    InteractingSLE.IsBoundedHarmonicExtension (w.check.heights q) w.check.marks
      (fun z => -(w.mean q (J z))) := by
  obtain ⟨hh, ⟨C, hC⟩, hlim⟩ := mean_spec q w
  refine ⟨?_, ⟨C, fun z hz => ?_⟩, fun x hx => ?_⟩
  · have := LQGMetric.harmonicOnNhd_comp_holo QuantumZipper.isOpen_H QuantumZipper.isOpen_H hh
      differentiableOn_J mapsTo_J
    exact this.neg
  · rw [abs_neg]
    exact hC _ (J_mem hz)
  · obtain ⟨hx0, hxm⟩ := N7_1H.notMem_marks_check w hx
    rw [N7_1H.heights_check w hw q hx0]
    exact ((hlim _ hxm).comp (tendsto_J hx0)).neg

/-! ### The field after the exchange -/

theorem testIncl_self (φ : HTest) : InteractingSLE.GFF.testIncl hWin hWin φ = φ := by
  ext z
  rw [InteractingSLE.GFF.coe_testIncl le_rfl]

theorem g_zero : (fun _ : ℂ => (0 : ℝ)) = fun z => -(0 : ℝ) * (fun _ : ℂ => (0 : ℝ)) z := by
  funext z
  simp

/-- The negated exchanged field. -/
def turn (f : HField) : HField := pullAdd hWin J (fun _ => 0) (-f)

theorem turn_eq (f : HField) :
    turn f = pullAdd hWin (fun z => -z⁻¹) (fun _ => 0) (-f) := rfl

theorem measurable_neg_fld : Measurable fun f : HField => -f := by
  rw [N25_2.measurable_fld_iff]
  intro φ
  exact (N25_2.measurable_eval φ).neg

theorem measurable_turn : Measurable turn := by
  have hex : ∀ h : HField, ∃ k : HField, PullAdd J (fun _ => 0) h k := fun h => by
    rw [g_zero]
    exact ⟨_, N4_5J.pullAdd_pchart cJ_conformal injOn_J continuousOn_const 0 h⟩
  exact (N9_5.measurable_pullAdd (V := hWin) (U := hWin) (fun z hz => deriv_J_ne (ne_zero_of_mem hz)) hex).comp
    measurable_neg_fld

/-- **The negated exchanged field is a GFF with the boundary data of the reversed word.** -/
theorem gff_check (q : ℝ) (w : Word) (hw : w.ordered) :
    InteractingSLE.IsGFFWithBoundaryData (w.field q) turn (w.check.heights q) w.check.marks := by
  refine ⟨measurable_turn, fun u₀ hu₀ => ?_⟩
  have he : EqOn u₀ (fun z => -(w.mean q (J z))) QuantumZipper.H :=
    InteractingSLE.Impl.eqOn_of_isBoundedHarmonicExtension (N7_1H.finite_marks w.check)
      (ext_check q w hw) hu₀
  have hdU : cJ.dom ≤ hWin := cJ_conformal.dom_le
  have hsplit : IsOpen ((hWin : Set ℂ) \ cJ.dom) := by
    rw [cJ_dom]
    show IsOpen (QuantumZipper.H \ QuantumZipper.H)
    rw [diff_self]
    exact isOpen_empty
  have hG : IsZBGFFProcess hWin (N4_5J.offProc hWin (w.mean q)) (w.field q) := by
    have e : N4_5J.offProc hWin (w.mean q) = fun φ (f : HField) => f φ - ∫ z, w.mean q z * φ z := by
      funext φ f
      rw [N4_5J.offProc, testIncl_self]
    rw [e]
    exact zb_word q w
  have hP := InteractingSLE.Sec7.StripSysField.isZBGFFProcess_neg (N4_5J.zbgff_pull cJ_conformal hdU hsplit hG)
  have key : ∀ (φ : HTest) (f : HField), turn f φ - ∫ z, u₀ z * φ z =
      -N4_5J.offProc hWin (w.mean q) (N4_5J.ztest cJ_conformal hWin φ) f := by
    intro φ f
    rw [turn, g_zero, N4_5J.pull_apply cJ_conformal injOn_J continuousOn_const hdU le_rfl 0
      (fun z => -w.mean q z) (-f) φ, integral_congr_H he φ, N4_5J.offProc, N4_5J.offProc,
      N4_5J.pmean]
    have e1 : (-f) (InteractingSLE.GFF.testIncl hWin hWin (N4_5J.ztest cJ_conformal hWin φ)) =
        -f (InteractingSLE.GFF.testIncl hWin hWin (N4_5J.ztest cJ_conformal hWin φ)) := rfl
    have e2 : ∫ z, -w.mean q z * (N4_5J.ztest cJ_conformal hWin φ) z =
        -∫ z, w.mean q z * (N4_5J.ztest cJ_conformal hWin φ) z := by
      rw [← integral_neg]
      simp only [neg_mul]
    have e3 : ∫ z, -w.mean q (J z) * φ z = -∫ z, w.mean q (J z) * φ z := by
      rw [← integral_neg]
      simp only [neg_mul]
    rw [e1, e2, e3]
    simp only [zero_mul, sub_zero]
    ring
  have e : (fun φ (f : HField) => turn f φ - ∫ z, u₀ z * φ z) =
      fun φ f => -N4_5J.offProc hWin (w.mean q) (N4_5J.ztest cJ_conformal hWin φ) f := by
    funext φ f
    exact key φ f
  rw [e]
  exact hP

end IGBlueprint.Lib.N7_1F

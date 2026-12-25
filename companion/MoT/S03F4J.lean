import MoT.S03F4C
import MoT.S03F4G
import MoT.S03F4I
import MoT.S03F2F

/-!
# F4, part J: continuity of the density (general form); shifts of the fields in cells
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S03F4

open MoT.S03F1 MoT.S03F2

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {U : Window} {S : Submodule ℝ (Test U)}
  {h : Ω → Fld U} {V : Set (ℂ → ℝ)}

theorem FinE.sub (hV : Nice V U) {u v : ℂ → ℝ} {G F : ℂ → ℂ} (hu : FinE V U u G) (hv : FinE V U v F) :
    FinE V U (fun z => u z - v z) fun z => G z - F z := by
  obtain ⟨a1, a2, f, a3, a4, a5⟩ := hu
  obtain ⟨b1, b2, g, b3, b4, b5⟩ := hv
  refine ⟨a1.sub b1, a2.sub b2, fun n z => f n z - g n z, fun n => hV.sub _ (a3 n) _ (b3 n), ?_,
    fun φ => ?_⟩
  · have h1 := a4.add b4
    rw [add_zero] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => bot_le)
      fun n => ?_
    refine le_trans (le_of_eq ?_) (eLpNorm_sub_le ((hV.grad _ (a3 n)).sub a2).aestronglyMeasurable
      ((hV.grad _ (b3 n)).sub b2).aestronglyMeasurable one_le_two)
    refine eLpNorm_congr_ae ?_
    filter_upwards [hV.gsub _ (a3 n) _ (b3 n)] with z hz
    rw [hz]
    simp only [Pi.sub_apply]
    ring
  · have h1 := (a5 φ).sub (b5 φ)
    rw [← integral_sub (integrable_mul_test a1 φ) (integrable_mul_test b1 φ)] at h1
    simp only [sub_mul]
    refine h1.congr fun n => ?_
    rw [← integral_sub (integrable_mul_test (hV.loc (a3 n)) φ) (integrable_mul_test (hV.loc (b3 n)) φ)]

/-- **(c), general form.** -/
theorem dens_lim_gen (H : CG S P h) (hV : Nice V U)
    (hd : ∀ {u : ℂ → ℝ} {G : ℂ → ℂ}, FinE V U u G →
      ∃ X, IsDir S P h u X ∧ ∫ ω, X ω ^ 2 ∂P = gradE U G)
    {u : ℕ → ℂ → ℝ} {G : ℕ → ℂ → ℂ} {u₀ : ℂ → ℝ} {G₀ : ℂ → ℂ}
    (hu : ∀ n, FinE V U (u n) (G n)) (hu₀ : FinE V U u₀ G₀)
    (hl : Tendsto (fun n => gradE U fun z => G n z - G₀ z) atTop (𝓝 0))
    {X : ℕ → Ω → ℝ} {X₀ : Ω → ℝ} (hX : ∀ n, IsDir S P h (u n) (X n)) (hX₀ : IsDir S P h u₀ X₀) :
    Tendsto (fun n => eLpNorm
      (fun ω => dens (X n) (gradE U (G n)) ω - dens X₀ (gradE U G₀) ω) 2 P) atTop (𝓝 0) := by
  have key : ∀ {v : ℂ → ℝ} {F : ℂ → ℂ} {Y : Ω → ℝ}, FinE V U v F → IsDir S P h v Y →
      ∫ ω, Y ω ^ 2 ∂P = gradE U F := by
    intro v F Y hv hY
    obtain ⟨Z, hZ, hE⟩ := hd hv
    rw [← hE]
    exact integral_congr_ae ((hY.unique H hZ).mono fun ω hω => by show Y ω ^ 2 = Z ω ^ 2; rw [hω])
  have h1 : ∀ n, ∫ ω, X n ω ^ 2 ∂P = gradE U (G n) := fun n => key (hu n) (hX n)
  have h2 : ∫ ω, X₀ ω ^ 2 ∂P = gradE U G₀ := key hu₀ hX₀
  have h3 : ∀ n, ∫ ω, (X n ω - X₀ ω) ^ 2 ∂P = gradE U fun z => G n z - G₀ z := fun n =>
    key ((hu n).sub hV hu₀) ((hX n).sub H (hu n).loc hu₀.loc hX₀)
  have hG : Tendsto (fun n => gradE U (G n)) atTop (𝓝 (gradE U G₀)) := by
    refine tendsto_gradE (fun n => (hu n).grad) hu₀.grad ?_
    have h4 : ∀ n, eLpNorm (fun z => G n z - G₀ z) 2 (volume.restrict (points U)) =
        ENNReal.ofReal (√(2 * π * gradE U fun z => G n z - G₀ z)) := by
      intro n
      have m := (hu n).grad.sub hu₀.grad
      rw [show (fun z => G n z - G₀ z) = G n - G₀ from rfl, gradE_eq m, ← mul_assoc,
        mul_inv_cancel₀ (by positivity), one_mul, Real.sqrt_sq ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal m.2.ne]
    simp only [h4]
    simpa using ENNReal.tendsto_ofReal (hl.const_mul (2 * π)).sqrt
  have h5 := dens_lim H (fun n => (hu n).loc) hu₀.loc hX hX₀ (by simpa only [h1, h2] using hG)
    (by simpa only [h3] using hl)
  simpa only [h1, h2] using h5

/-! ## Cells -/

theorem zb_cg {D : Window} {Z : Ω → Fld D} (hZ : LQGMetric.IsZeroBoundaryGFF D Z P) : CG ⊤ P Z := by
  have := hZ.process.gaussian.isProbabilityMeasure
  refine ⟨this, hZ.measurable.aemeasurable, fun φ _ => ?_⟩
  have h1 := (hZ.process.gaussian.hasGaussianLaw_eval φ).map_eq_gaussianReal
  have h2 : ∫ ω, Z ω φ ∂P = 0 := hZ.process.centered φ
  exact ⟨_, by rw [h1, h2]⟩

theorem zb_sq {D : Window} {Z : Ω → Fld D} (hZ : LQGMetric.IsZeroBoundaryGFF D Z P) (φ : Test D) :
    ∫ ω, Z ω φ ^ 2 ∂P = QuantumZipper.zeroGFFTestCov (D : Set ℂ) φ φ := by
  have H := zb_cg hZ
  have := H.prob
  have h1 : cov[fun ω => Z ω φ, fun ω => Z ω φ; P] = _ := hZ.process.covariance_eq φ φ
  rw [← h1, covariance_eq_sub (H.memLp trivial) (H.memLp trivial), H.mean trivial]
  simp [sq]

/-- Transfer along equality of laws. -/
theorem cg_of_law {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} {h' : Ω' → Fld U}
    (H : CG S P' h') (hm : AEMeasurable h P) (hl : P.map h = P'.map h') :
    CG S P h ∧ ∀ φ, ∫ ω, h ω φ ^ 2 ∂P = ∫ ω, h' ω φ ^ 2 ∂P' := by
  have hP' := H.prob
  have h1 : ∀ φ : Test U, P.map (fun ω => h ω φ) = P'.map fun ω => h' ω φ := by
    intro φ
    have a := AEMeasurable.map_map_of_aemeasurable (measurable_eval φ).aemeasurable hm
    have b := AEMeasurable.map_map_of_aemeasurable (measurable_eval φ).aemeasurable H.meas
    rw [hl, b] at a
    exact a.symm
  refine ⟨⟨⟨?_⟩, hm, fun φ hφ => ?_⟩, fun φ => ?_⟩
  · rw [← hP'.measure_univ, ← preimage_univ (f := h), ← Measure.map_apply_of_aemeasurable hm .univ, hl,
      Measure.map_apply_of_aemeasurable H.meas .univ, preimage_univ]
  · rw [h1]; exact H.gauss φ hφ
  · have a := integral_map (f := fun x : ℝ => x ^ 2) ((measurable_eval φ).comp_aemeasurable hm)
      (continuous_pow 2).aestronglyMeasurable
    have b := integral_map (f := fun x : ℝ => x ^ 2) ((measurable_eval φ).comp_aemeasurable H.meas)
      (continuous_pow 2).aestronglyMeasurable
    exact a.symm.trans ((congrArg (fun μ => ∫ x, x ^ 2 ∂μ) (h1 φ)).trans b)

theorem dir_cell (C : Cell) (hr : 0 < C.rad) {Z : Ω → Fld C.dom} (hZ : C.IsLocal P Z) :
    CG ⊤ P Z ∧ ∀ {u : ℂ → ℝ} {G : ℂ → ℂ}, FinE (cellDir C) C.dom u G →
      ∃ X, IsDir ⊤ P Z u X ∧ ∫ ω, X ω ^ 2 ∂P = gradE C.dom G := by
  cases C with
  | disk z r =>
    have H := zb_cg hZ
    exact ⟨H, fun hu => dir_lip_whole (base_disk (ball_bdd z r)) H (fun φ _ =>
      (zb_sq hZ φ).trans (zbForm_apply _ φ φ).symm) hu⟩
  | half x r =>
    obtain ⟨hm, Ω', _, P', Z', hZ', hl⟩ := hZ
    have hs : MapsTo star (points (S03F2.ballWin (x : ℂ) r)) (points (S03F2.ballWin (x : ℂ) r)) :=
      fun w hw => ball_star hw
    have hVU : (Cell.half x r).dom ≤ S03F2.ballWin (x : ℂ) r := inf_le_left
    have H' : CG ⊤ P' fun ω => evenFld (Cell.half x r).dom (Z' ω) := by
      have H0 := zb_cg hZ'
      refine ⟨H0.prob, (measurable_evenFld hs hVU).comp_aemeasurable H0.meas, fun φ _ => ?_⟩
      simp only [evenFld_eval hs hVU]
      exact H0.gauss _ trivial
    obtain ⟨H, hq⟩ := cg_of_law H' hm.aemeasurable hl
    refine ⟨H, fun hu => dir_lip_half (base_disk (ball_bdd (x : ℂ) r)) hs rfl ?_ le_top
      (fun _ _ => trivial) H (fun φ _ => ?_) hu⟩
    · refine ⟨x + ((r / 2 : ℝ) : ℂ) * Complex.I, ?_, ?_⟩
      · show _ ∈ Metric.ball (x : ℂ) r
        have hr' : 0 < r := hr
        rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        linarith
      · show 0 < (_ : ℂ).im
        have hr' : 0 < r := hr
        simp [hr']
    · rw [hq]
      simp only [evenFld_eval hs hVU]
      exact (zb_sq hZ' _).trans (zbForm_apply _ _ _).symm

theorem shift_cell_aux (C : Cell) (hr : 0 < C.rad) {Z : Ω → Fld C.dom} (hZ : C.IsLocal P Z)
    {u : ℂ → ℝ} {G : ℂ → ℂ} (hu : FinE (cellDir C) C.dom u G) :
    ∃ X : Ω → ℝ, IsDir ⊤ P Z u X ∧ ∫ ω, X ω ^ 2 ∂P = gradE C.dom G ∧
      (tilt P X (gradE C.dom G)).map Z = P.map (fun ω => Z ω + regular C.dom u) ∧
      Equi (P.map fun ω => Z ω + regular C.dom u) (P.map Z) := by
  obtain ⟨H, hd⟩ := dir_cell C hr hZ
  obtain ⟨X, hX, hE⟩ := hd hu
  have h1 := law_field H hu.loc hX
  rw [hE] at h1
  exact ⟨X, hX, hE, h1, equi_of_tilt hX.meas H.meas h1⟩

theorem dens_lim_cell_aux (C : Cell) (hr : 0 < C.rad) {Z : Ω → Fld C.dom} (hZ : C.IsLocal P Z)
    {u : ℕ → ℂ → ℝ} {G : ℕ → ℂ → ℂ} {u₀ : ℂ → ℝ} {G₀ : ℂ → ℂ}
    (hu : ∀ n, FinE (cellDir C) C.dom (u n) (G n)) (hu₀ : FinE (cellDir C) C.dom u₀ G₀)
    (hl : Tendsto (fun n => gradE C.dom fun z => G n z - G₀ z) atTop (𝓝 0))
    {X : ℕ → Ω → ℝ} {X₀ : Ω → ℝ} (hX : ∀ n, IsDir ⊤ P Z (u n) (X n)) (hX₀ : IsDir ⊤ P Z u₀ X₀) :
    Tendsto (fun n => eLpNorm
      (fun ω => dens (X n) (gradE C.dom (G n)) ω - dens X₀ (gradE C.dom G₀) ω) 2 P) atTop (𝓝 0) := by
  obtain ⟨H, hd⟩ := dir_cell C hr hZ
  exact dens_lim_gen H (nice_lip C.full C.dom) hd hu hu₀ hl hX hX₀

end MoT.S03F4

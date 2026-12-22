import IGBlueprint.Lib.N8_2FinTwo
import IGBlueprint.Lib.StrongMarkovStage
import IGBlueprint.Lib.N6_3Fix
import IGBlueprint.Lib.N4_5StageFacts

/-!
# Node 8.2: the germ of the two-mark driver

`Gp t` is the past of the (continuous version of the) driver up to `t`. The state at `t` is
`Gp t`-measurable (`stt_eq`), `phi F (stt t)` is the conditional mean of `F` of the future driver
(`condExp_phi`), and for two adjacent seeds the germ is trivial (`germ_two`). Hence
`phi F (stt t) → phi F (0,0)` in mean as `t → 0` (`phi_state_tendsto`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N8_2Fin

open IGBlueprint IGBlueprint.Lib.StageMarkov InteractingSLE.LawUnique IGBlueprint.Lib.N2_1
open InteractingSLE.Certify2426 (isRightForceImage_iff isLeftForceImage_iff)
open InteractingSLE.LP.ZeroOne (pathPast pathPast_le pathPast_mono measurable_coord_pathPast
  comap_pathPast_le killedPath map_killedPath_germ measurable_killedPath)
open IGBlueprint.Lib.N6_1 (limg)
open IGBlueprint.Lib.StrongMarkov (cW ContStage continuous_cW measurableSet_contStage)
open InteractingSLE.MartChar.RealFlow (rightImg)

variable {K α β : ℝ} {y : ℝ × ℝ}

theorem measurable_cW : Measurable cW :=
  measurable_pi_iff.2 fun t => Measurable.ite measurableSet_contStage (stW t) measurable_const

/-- The past of the driver up to `t`. -/
def Gp (t : ℝ≥0) : MeasurableSpace Stage := (pathPast t).comap cW

theorem Gp_le (t : ℝ≥0) : Gp t ≤ (inferInstance : MeasurableSpace Stage) := by
  refine (MeasurableSpace.comap_mono (pathPast_le t)).trans ?_
  exact measurable_cW.comap_le

theorem Gp_mono : Monotone Gp := fun _ _ h => MeasurableSpace.comap_mono (pathPast_mono h)

theorem measurable_cW_Gp {s t : ℝ≥0} (h : s ≤ t) : Measurable[Gp t] fun a : Stage => cW a s := by
  letI : MeasurableSpace Stage := Gp t
  have h1 : Measurable[Gp t, pathPast t] cW := comap_measurable _
  exact (measurable_coord_pathPast h).comp h1

theorem ae_cW (hK : ordinary K) {w : Word} (hw : w.legal) :
    ∀ᵐ a ∂stageLaw K w, a.life = ⊤ ∧ a.toDrive.frozen w ∧ a.generated ∧ a.W 0 = 0 ∧
      a.toDrive.transports w ∧ cW a = a.W ∧ N6_3.kpath a = a.W := by
  filter_upwards [N7_2Fin.ae_facts hK (N5_2.ready_of_legal hw)] with a ha
  have hl := ha.2.2.2.2.2 hw
  refine ⟨hl, ha.1, ha.2.1, ha.2.2.2.1, ha.2.2.2.2.1, ?_, ?_⟩
  · exact funext fun t => if_pos ⟨ha.1.1, ha.1.2.1⟩
  · exact funext fun t => if_pos (by rw [hl]; exact ENNReal.coe_lt_top)

/-- Events of the past of the driver are past events of the stage, up to null sets. -/
theorem exists_past (hK : ordinary K) {w : Word} (hw : w.legal) {t : ℝ≥0} {B : Set Stage}
    (hB : MeasurableSet[Gp t] B) : ∃ B', PastMeasurable w t B' ∧ B =ᵐ[stageLaw K w] B' := by
  obtain ⟨B₀, hB₀, rfl⟩ := hB
  refine ⟨N6_3.kpath ⁻¹' B₀, N6_3.measurable_kpath_past w t hB₀, ?_⟩
  filter_upwards [ae_cW hK hw] with a ha
  show (cW a ∈ B₀) = (N6_3.kpath a ∈ B₀)
  rw [ha.2.2.2.2.2.1, ha.2.2.2.2.2.2]

/-- The state read off the driver. -/
def stR (y : ℝ × ℝ) (t : ℝ≥0) (a : Stage) : ℝ × ℝ :=
  (cW a t - limg (fun s : ℝ => cW a s.toNNReal) (-y.1) t,
    rightImg (fun s : ℝ => cW a s.toNNReal) y.2 t - cW a t)

theorem measurable_stR (y : ℝ × ℝ) (t : ℝ≥0) : Measurable[Gp t] (stR y t) := by
  set F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Stage) :=
    Filtration.const ℝ≥0 (Gp t) (Gp_le t)
  letI : MeasurableSpace Stage := Gp t
  have hc : ∀ s ≤ t, Measurable[Gp t] fun a : Stage => cW a s := fun s hs => measurable_cW_Gp hs
  -- stop the driver at `t`
  have hstop : ∀ a : Stage, Continuous fun s : ℝ≥0 => cW a (min s t) := fun a =>
    (continuous_cW a).comp (continuous_id.min continuous_const)
  have hR : ∀ x, Measurable[Gp t] fun a : Stage =>
      rightImg (InteractingSLE.Bessel.realPath (fun s a => cW a (min s t)) a) x t := fun x =>
    InteractingSLE.MartChar.measurable_rightImg_realPath (𝓕 := F)
      (W := fun s a => cW a (min s t)) (fun s => hc _ (min_le_right _ _)) hstop x t
  have hL : ∀ x, Measurable[Gp t] fun a : Stage =>
      rightImg (InteractingSLE.Bessel.realPath (fun s a => -cW a (min s t)) a) x t := fun x =>
    InteractingSLE.MartChar.measurable_rightImg_realPath (𝓕 := F)
      (W := fun s a => -cW a (min s t)) (fun s => (hc _ (min_le_right _ _)).neg)
      (fun a => (hstop a).neg) x t
  have eR : ∀ (a : Stage) (x : ℝ), rightImg (fun s : ℝ => cW a s.toNNReal) x t =
      rightImg (InteractingSLE.Bessel.realPath (fun s a => cW a (min s t)) a) x t := fun a x =>
    (InteractingSLE.Sec7.Lemma71B.rightImg_congr
      ((continuous_cW a).comp continuous_real_toNNReal) t.coe_nonneg (fun s hs => by
        show cW a (min s.toNNReal t) = cW a s.toNNReal
        rw [min_eq_left (Real.toNNReal_le_iff_le_coe.2 hs.2)]) x).symm
  have eL : ∀ (a : Stage) (x : ℝ), rightImg (fun s : ℝ => -cW a s.toNNReal) x t =
      rightImg (InteractingSLE.Bessel.realPath (fun s a => -cW a (min s t)) a) x t := fun a x =>
    (InteractingSLE.Sec7.Lemma71B.rightImg_congr
      ((continuous_cW a).comp continuous_real_toNNReal).neg
      t.coe_nonneg (fun s hs => by
        show -cW a (min s.toNNReal t) = -cW a s.toNNReal
        rw [min_eq_left (Real.toNNReal_le_iff_le_coe.2 hs.2)]) x).symm
  refine Measurable.prodMk ((hc t le_rfl).sub ?_) (Measurable.sub ?_ (hc t le_rfl))
  · simp only [limg, eL]; exact (hL _).neg
  · simp only [eR]; exact hR _

theorem right_img {w : Word} {a : Stage} (hl : a.life = ⊤) (hW : Continuous a.W)
    (htr : a.toDrive.transports w) (t : ℝ≥0) (j : Fin w.right.length) :
    a.toDrive.right w j t = rightImg a.realDriver (w.xR j) t := by
  obtain ⟨v, hv, he⟩ := (htr t (by rw [hl]; exact ENNReal.coe_lt_top)).2 j
  rw [he ⟨zero_le, le_rfl⟩, (isRightForceImage_iff.1 hv).2.2.2]
  refine InteractingSLE.Sec7.Lemma71B.rightImg_congr (hW.comp continuous_real_toNNReal)
    t.coe_nonneg (fun s hs => ?_) _
  exact (N4_5ZH.stop_agree a t s ⟨hs.1, hs.2⟩).symm

theorem left_img {w : Word} {a : Stage} (hl : a.life = ⊤) (hW : Continuous a.W)
    (htr : a.toDrive.transports w) (t : ℝ≥0) (i : Fin w.left.length) :
    a.toDrive.left w i t = limg a.realDriver (w.xL i) t := by
  obtain ⟨v, hv, he⟩ := (htr t (by rw [hl]; exact ENNReal.coe_lt_top)).1 i
  rw [he ⟨zero_le, le_rfl⟩, (isLeftForceImage_iff.1 hv).2.2.2, limg]
  congr 1
  refine InteractingSLE.Sec7.Lemma71B.rightImg_congr (hW.comp continuous_real_toNNReal).neg
    t.coe_nonneg (fun s hs => ?_) _
  exact congrArg Neg.neg (N4_5ZH.stop_agree a t s ⟨hs.1, hs.2⟩).symm

theorem stt_eq (hK : ordinary K) (hα : -2 < α) (hβ : -2 < β) (h1 : 0 ≤ y.1) (h2 : 0 ≤ y.2)
    (t : ℝ≥0) : ∀ᵐ a ∂stageLaw K (U α β y), stt t a = stR y t a := by
  filter_upwards [ae_cW hK (legal_U hα hβ h1 h2)] with a hp
  obtain ⟨hl, hf, -, -, htr, hc, -⟩ := hp
  have hR := right_img hl hf.1 htr t ⟨0, by simp [U]⟩
  have hL := left_img hl hf.1 htr t ⟨0, by simp [U]⟩
  have e : (fun s : ℝ => cW a s.toNNReal) = a.realDriver := by rw [hc]; rfl
  refine Prod.ext ?_ ?_
  · show a.W t - a.V .left 0 t = cW a t - limg (fun s : ℝ => cW a s.toNNReal) (-y.1) t
    rw [e, hc]
    exact congrArg _ hL
  · show a.V .right 0 t - a.W t = rightImg (fun s : ℝ => cW a s.toNNReal) y.2 t - cW a t
    rw [e, hc]
    exact congrArg (· - a.W t) hR

end IGBlueprint.Lib.N8_2Fin

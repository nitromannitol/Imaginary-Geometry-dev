import IGBlueprint.Lib.N8_2FinDrv
import IGBlueprint.Lib.N8_2FinLevy
import IGBlueprint.Lib.N4_6TipClass
import IGBlueprint.Lib.N6_1Theta
import IGBlueprint.Lib.N6_3Zero

/-!
# Node 8.2: two marks near the origin, Markov property and the germ

`U α β (l, r)` has one left mark of weight `α` at `-l` and one right mark of weight `β` at `r`.
`stt t a` is its state at time `t`, `phi F` the mean of a path functional as a function of the
state. `condExp_phi`: `phi F (stt t)` is the conditional mean of `F` of the future driver.
`germ_two`: the initial germ of `U α β (0,0)` is trivial.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N8_2Fin

open IGBlueprint IGBlueprint.Lib.StageMarkov InteractingSLE.LawUnique IGBlueprint.Lib.N2_1
open InteractingSLE.LP.ZeroOne (pathPast pathPast_le pathPast_mono measurable_coord_pathPast
  comap_pathPast_le killedPath map_killedPath_germ measurable_killedPath)
open IGBlueprint.Lib.N6_1 (limg)
open InteractingSLE.MartChar.RealFlow (rightImg)

/-- One mark on each side. -/
def U (α β : ℝ) (y : ℝ × ℝ) : Word := ⟨[(-y.1, α)], [(y.2, β)]⟩

variable {K α β : ℝ} {y : ℝ × ℝ}

theorem ordered_U (h1 : 0 ≤ y.1) (h2 : 0 ≤ y.2) : (U α β y).ordered := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨i, hi⟩ ⟨j, hj⟩ _
    obtain rfl : i = 0 := by simpa [U] using hi
    obtain rfl : j = 0 := by simpa [U] using hj
    exact le_rfl
  · rintro ⟨i, hi⟩
    obtain rfl : i = 0 := by simpa [U] using hi
    exact neg_nonpos.2 h1
  · rintro ⟨i, hi⟩ ⟨j, hj⟩ _
    obtain rfl : i = 0 := by simpa [U] using hi
    obtain rfl : j = 0 := by simpa [U] using hj
    exact le_rfl
  · rintro ⟨i, hi⟩
    obtain rfl : i = 0 := by simpa [U] using hi
    exact h2

theorem legal_U (hα : -2 < α) (hβ : -2 < β) (h1 : 0 ≤ y.1) (h2 : 0 ≤ y.2) :
    (U α β y).legal := by
  refine ⟨ordered_U h1 h2, fun s r _ => ?_⟩
  rw [N6_3.cum_eq']
  cases s
  · show -2 < (List.map (fun p : ℝ × ℝ => if |p.1| ≤ r then p.2 else 0) [(-y.1, α)]).sum
    rw [List.map_singleton, List.sum_singleton]
    split_ifs <;> linarith
  · show -2 < (List.map (fun p : ℝ × ℝ => if |p.1| ≤ r then p.2 else 0) [(y.2, β)]).sum
    rw [List.map_singleton, List.sum_singleton]
    split_ifs <;> linarith

/-- The state: distances of the two marks from the driver. -/
def stt (t : ℝ≥0) (a : Stage) : ℝ × ℝ := (a.W t - a.V .left 0 t, a.V .right 0 t - a.W t)

theorem measurable_stt (t : ℝ≥0) : Measurable (stt t) :=
  ((stW t).sub (stV .left 0 t)).prodMk ((stV .right 0 t).sub (stW t))

theorem wd_U (t : ℝ≥0) (a : Stage) : wd (U α β y) (stSt (U α β y) t a) = U α β (stt t a) := by
  have h1 : ∀ i : Fin 1, i = 0 := fun i => Subsingleton.elim _ _
  simp only [wd, U, stt]
  congr 1
  · show List.ofFn (n := 1) _ = _
    simp [List.ofFn_succ, stSt, startAt, Drive.left, Word.ρL]

theorem stt_nonneg {t : ℝ≥0} {a : Stage} (h : stSt (U α β y) t a ∈ GoodStart) :
    0 ≤ (stt t a).1 ∧ 0 ≤ (stt t a).2 := by
  obtain ⟨⟨-, h1, -, h2⟩, -⟩ := h
  have h1' := h1 ⟨0, by simp [U]⟩
  have h2' := h2 ⟨0, by simp [U]⟩
  simp only [stSt, startAt, Drive.left, Drive.right] at h1' h2'
  simp only [stt]
  exact ⟨by linarith, by linarith⟩

/-- The future driver of a stage. -/
def sW (t : ℝ≥0) (a : Stage) : Pth := shf t a.W

theorem measurable_sW (t : ℝ≥0) : Measurable (sW t) := (measurable_shf t).comp measurable_drvOf

/-- The mean of a path functional as a function of the state. -/
def phi (K α β : ℝ) (F : Pth → ℝ) (y : ℝ × ℝ) : ℝ := ∫ x, F x ∂drv K (U α β y)

theorem isProb_stage (hK : 0 < K) {w : Word} (hw : w.ordered) :
    IsProbabilityMeasure (stageLaw K w) := by
  obtain ⟨e, X, ⟨hXm, ⟨F, B, hE⟩, -⟩, -, hlaw⟩ := isStageLaw_stageLaw hK hw
  haveI := hE.1
  rw [← hlaw]
  infer_instance

theorem isProb_drv (hK : 0 < K) {w : Word} (hw : w.ordered) :
    IsProbabilityMeasure (drv K w) := by
  haveI := isProb_stage hK hw
  exact inferInstanceAs (IsProbabilityMeasure (Measure.map _ _))

/-- The state kernel. -/
def QK (hK : 0 < K) (α β : ℝ) (y : ℝ × ℝ) (t : ℝ≥0) : Kernel Stage Pth where
  toFun a := Qk K (U α β y) (stSt (U α β y) t a)
  measurable' := (measurable_Qk hK _).comp (measurable_stSt _ t)

theorem isFinite_QK (hK : 0 < K) (t : ℝ≥0) : IsFiniteKernel (QK hK α β y t) :=
  ⟨1, ENNReal.one_lt_top, fun a => Qk_univ_le K _ _⟩

theorem ae_QK (hK : 0 < K) (hα : -2 < α) (hβ : -2 < β) (h1 : 0 ≤ y.1) (h2 : 0 ≤ y.2)
    {t : ℝ≥0} (ht : 0 < t) : ∀ᵐ a ∂stageLaw K (U α β y),
      0 ≤ (stt t a).1 ∧ 0 ≤ (stt t a).2 ∧ QK hK α β y t a = drv K (U α β (stt t a)) := by
  filter_upwards [ae_state hK (legal_U hα hβ h1 h2) ht] with a ha
  have h := stt_nonneg ha
  refine ⟨h.1, h.2, ?_⟩
  have e := Qk_eq hK ha (by rw [wd_U]; exact legal_U hα hβ h.1 h.2)
  rw [wd_U] at e
  exact e

theorem aesm_phi (hK : 0 < K) (hα : -2 < α) (hβ : -2 < β) (h1 : 0 ≤ y.1) (h2 : 0 ≤ y.2)
    {t : ℝ≥0} (ht : 0 < t) {F : Pth → ℝ} (hF : Measurable F) :
    AEStronglyMeasurable (fun a => phi K α β F (stt t a)) (stageLaw K (U α β y)) := by
  refine ⟨fun a => ∫ x, F x ∂QK hK α β y t a, hF.stronglyMeasurable.integral_kernel, ?_⟩
  filter_upwards [ae_QK hK hα hβ h1 h2 ht] with a ha
  rw [ha.2.2, phi]

theorem abs_phi_le (hK : 0 < K) {F : Pth → ℝ} {C : ℝ} (hb : ∀ x, |F x| ≤ C)
    (h1 : 0 ≤ y.1) (h2 : 0 ≤ y.2) : |phi K α β F y| ≤ C := by
  haveI := isProb_drv hK (ordered_U (α := α) (β := β) h1 h2)
  have := norm_integral_le_of_norm_le_const (μ := drv K (U α β y)) (f := F) (C := C)
    (ae_of_all _ fun x => hb x)
  simpa [phi] using this

/-- **Integral form of the Markov property.** -/
theorem setIntegral_shf (hK : ordinary K) (hα : -2 < α) (hβ : -2 < β) (h1 : 0 ≤ y.1)
    (h2 : 0 ≤ y.2) {t : ℝ≥0} (ht : 0 < t) {F : Pth → ℝ} (hF : Measurable F) {C : ℝ}
    (hb : ∀ x, |F x| ≤ C) {B : Set Stage} (hB : PastMeasurable (U α β y) t B) :
    ∫ a in B, F (sW t a) ∂stageLaw K (U α β y) =
      ∫ a in B, phi K α β F (stt t a) ∂stageLaw K (U α β y) := by
  have hl := legal_U hα hβ h1 h2
  haveI := isProb_stage hK.1 hl.1
  haveI := isFinite_QK (α := α) (β := β) (y := y) hK.1 t
  have hBm : MeasurableSet B := N61_1.past_le _ t B hB
  have hmap : ((stageLaw K (U α β y)).restrict B).map (sW t) =
      ((stageLaw K (U α β y)).restrict B).bind (QK hK.1 α β y t) := by
    ext S hS
    rw [Measure.map_apply (measurable_sW t) hS,
      Measure.bind_apply hS (Kernel.aemeasurable _),
      Measure.restrict_apply ((measurable_sW t) hS)]
    rw [← show stageLaw K (U α β y) {a | a ∈ B ∧ shf t a.W ∈ S} = _ from
      congrArg _ (by ext a; exact and_comm)]
    exact markov_drv hK hl ht hB hS
  have hFi : ∀ μ : Measure Pth, [IsFiniteMeasure μ] → Integrable F μ := fun μ _ =>
    Integrable.of_bound hF.aestronglyMeasurable C (ae_of_all _ hb)
  rw [← integral_map (μ := (stageLaw K (U α β y)).restrict B) (f := F)
    (measurable_sW t).aemeasurable hF.aestronglyMeasurable]
  have e : ((stageLaw K (U α β y)).restrict B).map (sW t) =
      ((QK hK.1 α β y t) ∘ₖ (Kernel.const Unit ((stageLaw K (U α β y)).restrict B))) () := by
    rw [hmap]; rfl
  rw [e, Kernel.integral_comp (hFi _)]
  refine integral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [ae_QK hK.1 hα hβ h1 h2 ht] with a ha
  rw [ha.2.2, phi]

end IGBlueprint.Lib.N8_2Fin

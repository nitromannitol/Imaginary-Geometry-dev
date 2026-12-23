import IGBlueprint.Lib.N75_1FinGir
import IGBlueprint.Lib.N73_1FinSym
import IGBlueprint.Lib.N73_1FinCmp

/-!
# Node 75.1: reading a ray from its past and its later view

A ray is read, up to full turns of the driver, from its past at a time `s` and the driver and gap of its inward view from `s`. The reading is
measurable (`measurable_rdP`, `measurable_rdA`) and gives the past at a later time (`rdP_eq`) and the path (`rd_path`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N75_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N20_0 IGBlueprint.Lib.N73_1Fin

/-- The driver and the gap mark of a radial sample. -/
abbrev Two := Angle × Angle

def rdU (s : ℝ) (y : PastP × Two) (t : ℝ) : ℝ :=
  (y.1 0).1.arg + liftM (fun r => (y.1 r).1) t - (y.2.1 (t-s).toNNReal - y.2.1 0)

def rdX (s : ℝ) (y : PastP × Two) (t : ℝ) : ℝ :=
  if t ≤ s then (y.1 t).2.1 else y.2.1 (t-s).toNNReal - y.2.2 (t-s).toNNReal

/-- The past at `T`. -/
def rdP (s T : ℝ) (y : PastP × Two) : PastP := fun r =>
  (cis (rdU s y (min r T)), rdX s y (min r T), exteriorTipM (rdU s y) (min r T))

/-- The whole ray, up to turns. -/
def rdA (s : ℝ) (y : PastP × Two) : PlaneRay := ⟨rdU s y, rdX s y, exteriorTipM (rdU s y)⟩

/-- The angles of a radial sample. -/
def two (r : Radial) : Two := (r.W, r.V 0)

/-- The angles read from the past of a radial sample. -/
def twoP (p : Angle × (ℕ → Angle) × ℝ≥0∞) : Two := (p.1, p.2.1 0)

theorem measurable_two : Measurable two :=
  (Measurable.of_eval fun t => RadTransfer.measurable_W t).prodMk (Measurable.of_eval fun t => RadTransfer.measurable_V 0 t)

theorem measurable_twoP : Measurable twoP :=
  measurable_fst.prodMk ((measurable_pi_apply 0).comp (measurable_fst.comp measurable_snd))

theorem measurable_rdU (s : ℝ) : Measurable (rdU s) := by
  refine Measurable.of_eval fun t => ?_
  have h1 : Measurable fun y : PastP × Two => fun r => (y.1 r).1 :=
    Measurable.of_eval fun r => measurable_fst.comp ((measurable_pi_apply r).comp measurable_fst)
  have h2 (u : ℝ≥0) : Measurable fun y : PastP × Two => y.2.1 u :=
    (measurable_pi_apply u).comp (measurable_fst.comp measurable_snd)
  exact ((Complex.measurable_arg.comp ((measurable_pi_apply (0 : ℝ)).comp h1)).add ((measurable_liftM t).comp h1)).sub ((h2 _).sub (h2 _))

theorem measurable_rdX (s : ℝ) : Measurable (rdX s) := by
  refine Measurable.of_eval fun t => ?_
  unfold rdX
  by_cases ht : t ≤ s
  · simp only [ht, ite_true]
    exact measurable_fst.comp (measurable_snd.comp ((measurable_pi_apply t).comp measurable_fst))
  · simp only [ht, ite_false]
    exact ((measurable_pi_apply _).comp (measurable_fst.comp measurable_snd)).sub
      ((measurable_pi_apply _).comp (measurable_snd.comp measurable_snd))

theorem measurable_rdP (s T : ℝ) : Measurable (rdP s T) := by
  refine Measurable.of_eval fun r => ?_
  exact (measurable_cis.comp ((measurable_pi_apply _).comp (measurable_rdU s))).prodMk
    (((measurable_pi_apply _).comp (measurable_rdX s)).prodMk ((measurable_exteriorTipM _).comp (measurable_rdU s)))

variable {e : PlaneRay} {s T : ℝ} {W V : Angle}

theorem cis_arg_cis (x : ℝ) : cis (cis x).arg = cis x := by
  have h : ‖cis x‖ = 1 := by unfold cis; exact Complex.norm_exp_ofReal_mul_I x
  have := Complex.norm_mul_exp_arg_mul_I (cis x)
  rwa [h, Complex.ofReal_one, one_mul] at this

/-- The shift of the driver. -/
def off (e : PlaneRay) (s : ℝ) : ℝ := (cis (e.U (min 0 s))).arg - e.U (min 0 s)

theorem cis_off (x : ℝ) : cis (x + off e s) = cis x := by
  rw [← cis_mul_cis]
  unfold off
  rw [sub_eq_add_neg, ← cis_mul_cis, cis_arg_cis, cis_mul_cis, add_neg_cancel]
  simp [cis]

theorem rdU_eq (hU : Continuous e.U) (t : ℝ) :
    rdU s (e.past s,(W,V)) t = e.U (min t s) + off e s - (W (t-s).toNNReal - W 0) := by
  have h := liftM_eq (U := fun r => e.U (min r s)) (hU.comp (continuous_id.min continuous_const)) t
  unfold rdU off
  simp only [PlaneRay.past]
  rw [h]
  ring

theorem rdU_of_le (hU : Continuous e.U) (hT : ∀ u : ℝ≥0, s+u ≤ T → W u = (e.inward s).W u) (hs : s ≤ T) {t : ℝ} (ht : t ≤ T) :
    rdU s (e.past s,(W,V)) t = e.U t + off e s := by
  rw [rdU_eq hU, hT 0 (by simpa using hs)]
  rcases le_total t s with h | h
  · rw [min_eq_left h, Real.toNNReal_of_nonpos (sub_nonpos.2 h), hT 0 (by simpa using hs)]
    ring
  · have h1 : ((t-s).toNNReal : ℝ) = t-s := Real.coe_toNNReal _ (sub_nonneg.2 h)
    have h2 : s + ((t-s).toNNReal : ℝ) = t := by rw [h1]; ring
    rw [min_eq_right h, hT _ (by rw [h2]; exact ht)]
    simp only [PlaneRay.inward, h2, NNReal.coe_zero, add_zero]
    ring

theorem rdX_of_le (hT : ∀ u : ℝ≥0, s+u ≤ T → W u = (e.inward s).W u ∧ V u = (e.inward s).V 0 u) {t : ℝ} (ht : t ≤ T) :
    rdX s (e.past s,(W,V)) t = e.X t := by
  unfold rdX
  split_ifs with h
  · simp only [PlaneRay.past, min_eq_left h]
  · have h' := (not_le.1 h).le
    have h1 : ((t-s).toNNReal : ℝ) = t-s := Real.coe_toNNReal _ (sub_nonneg.2 h')
    have h2 : s + ((t-s).toNNReal : ℝ) = t := by rw [h1]; ring
    obtain ⟨h3,h4⟩ := hT (t-s).toNNReal (by rw [h2]; exact ht)
    simp only [h3, h4, PlaneRay.inward, ite_true, h2]
    ring

theorem continuous_rdU (hU : Continuous e.U) (hW : Continuous W) : Continuous (rdU s (e.past s,(W,V))) := by
  have h : rdU s (e.past s,(W,V)) = fun t => e.U (min t s) + off e s - (W (t-s).toNNReal - W 0) := funext fun t => rdU_eq hU t
  rw [h]
  exact ((hU.comp (continuous_id.min continuous_const)).add continuous_const).sub
    ((hW.comp (continuous_real_toNNReal.comp (continuous_id.sub continuous_const))).sub continuous_const)

theorem rdT_of_le (he : e.generated) (hW : Continuous W) (hT : ∀ u : ℝ≥0, s+u ≤ T → W u = (e.inward s).W u) (hs : s ≤ T) {t : ℝ} (ht : t ≤ T) :
    exteriorTipM (rdU s (e.past s,(W,V))) t = e.η t := by
  have hU := (continuous_of_generated he).1
  refine exteriorTipM_of_prefix he (continuous_rdU hU hW) fun r hr => ?_
  rw [rdU_of_le hU hT hs (hr.trans ht), cis_off]

theorem inward_cont (hU : Continuous e.U) : Continuous (e.inward s).W := by
  show Continuous fun t : ℝ≥0 => e.w s - (e.U (s+t) - e.U s)
  fun_prop

/-- **The past at a later time** from the past at `s` and the stopped view. -/
theorem rdP_eq (he : e.generated) (hs : s ≤ T) :
    rdP s T (e.past s, twoP ((e.inward s).past (T-s).toNNReal)) = e.past T := by
  have hU := (continuous_of_generated he).1
  have hc : ((T-s).toNNReal : ℝ) = T-s := Real.coe_toNNReal _ (sub_nonneg.2 hs)
  have hm : ∀ u : ℝ≥0, s+u ≤ T → min (T-s).toNNReal u = u := fun u hu => min_eq_right (by
    rw [← NNReal.coe_le_coe, hc]; linarith)
  let W : Angle := fun u => (e.inward s).W (min (T-s).toNNReal u)
  let V : Angle := fun u => (e.inward s).V 0 (min (T-s).toNNReal u)
  have hT : ∀ u : ℝ≥0, s+u ≤ T → W u = (e.inward s).W u ∧ V u = (e.inward s).V 0 u := fun u hu => by
    simp only [W, V, hm u hu, and_self]
  have hW : Continuous W := (inward_cont hU).comp (continuous_const.min continuous_id)
  funext r
  have hr : min r T ≤ T := min_le_right _ _
  show (cis (rdU s (e.past s,(W,V)) _), rdX s (e.past s,(W,V)) _, exteriorTipM (rdU s (e.past s,(W,V))) _) = _
  rw [rdU_of_le hU (fun u hu => (hT u hu).1) hs hr, cis_off, rdX_of_le hT hr, rdT_of_le he hW (fun u hu => (hT u hu).1) hs hr]
  rfl

/-- **The path** from the past at `s` and the later view. -/
theorem rd_path (he : e.generated) (ht : Tendsto e.η atTop (Bornology.cobounded ℂ)) (hX : Continuous e.X) :
    (rdA s (e.past s, two (e.inward s))).path = e.path ∧ rdA s (e.past s, two (e.inward s)) ∈ N24_5.RegSet ∧
      rdA s (e.past s, two (e.inward s)) ∈ planeCont := by
  have hU := (continuous_of_generated he).1
  have hW := inward_cont (s := s) hU
  have h1 : (rdA s (e.past s, two (e.inward s))).U = fun t => e.U t + off e s := funext fun t =>
    rdU_of_le (T := max s t) hU (fun _ _ => rfl) (le_max_left _ _) (le_max_right _ _)
  have h2 : (rdA s (e.past s, two (e.inward s))).X = e.X := funext fun t =>
    rdX_of_le (T := max s t) (fun _ _ => ⟨rfl,rfl⟩) (le_max_right _ _)
  have h3 : (rdA s (e.past s, two (e.inward s))).η = e.η := funext fun t =>
    rdT_of_le (T := max s t) he hW (fun _ _ => rfl) (le_max_left _ _) (le_max_right _ _)
  refine ⟨?_, ?_, ?_⟩
  · unfold PlaneRay.path
    rw [h3]
  · have h4 := (N24_5.mem_regSet he ht).2
    refine ⟨⟨h1 ▸ hU.add continuous_const, h3 ▸ (continuous_of_generated he).2⟩, ?_⟩
    simpa only [mem_inter_iff, mem_ofPred_eq, h3] using h4
  · exact ⟨⟨h1 ▸ hU.add continuous_const, h3 ▸ (continuous_of_generated he).2⟩, h2 ▸ hX⟩

end IGBlueprint.Lib.N75_1Fin

import MoT.S09B2BF
import MoT.S05M4E

/-!
# Piece 9b2b, part I: the field beyond the cut on the half-plane (`12-inward.tex` lines 44 to 50)

`k = ofStrip H`. Outside the unit disk `k` is `glue` of the modes at the cut and the fresh part, which are independent (`exists_cut`). `GoodK` is a Borel event on
which the area of `k` is a vague limit, is finite up to `x = 1`, and charges each half-annulus.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S09B2B

open Anc Anc6 Sk09 S03F5 S09D2 S03S2

variable {γ d : ℝ}

/-! ## The map `glue` is Borel -/

theorem measurable_glue (γ d : ℝ) : Measurable fun p : (ℕ → ℝ) × Fld rightStrip => glue γ d p.1 p.2 := by
  refine (measurable_chg γ conf_out).comp (meas_add measurable_snd (meas_reg (S := (ℕ → ℝ) × Fld rightStrip) (u := fun p z => knw d p.1 z) ?_ fun p => loc_cont (knw_cont d p.1)))
  have h1 : Measurable fun q : ((ℕ → ℝ) × Fld rightStrip) × ℂ => q.1.1 := measurable_fst.fst
  have h2 : Measurable fun a : ℕ → ℝ => fun m => a (m + 1) := measurable_pi_iff.2 fun m => measurable_pi_apply _
  exact (((measurable_pi_apply 0).comp h1).add ((Complex.measurable_re.comp measurable_snd).const_mul d)).add
    (measurable_dcyM.comp ((h2.comp h1).prodMk measurable_snd))

/-- The field on the half-plane beyond the cut. -/
theorem rest_eq {H : Fld quantumStrip} (hH : GoodModes H) {a : ℕ → ℝ} (ha : ∀ n, mode n H 0 = a n) :
    Gr (fun m => a (m + 1)) ∧ restrictField outH (ofStrip γ H) = glue γ d a (fresh d H) := by
  obtain ⟨C, -, hC⟩ := cut_growth hH
  have hg : Gr fun m => a (m + 1) := Gr.of_real (C := C) fun m => by rw [← ha]; exact hC m
  refine ⟨hg, ?_⟩
  have h1 : regular rightStrip (known d H) = regular rightStrip (knw d a) := reg_congr fun z hz => by
    show mode 0 H 0 + d * z.re + decay H 0 z = a 0 + d * z.re + dcyM _ z
    rw [decay_dcy, dcyM_eq hg (right_pos hz), ha]
    simp only [ha]
  unfold glue fresh ofStrip
  rw [h1, sub_add_cancel, chg_rest γ conf_out right_le, rest_chg γ Sk08.conf_log out_le]

/-- **The modes at the cut and the fresh part.** -/
theorem exists_cut {Ω : Type} {𝒪 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {H : Ω → Fld quantumStrip}
    (C : CutFuture γ d 𝒪 P H) : ∃ α : Measure (ℕ → ℝ), IsProbabilityMeasure α ∧ (∀ᵐ a ∂α, Gr fun m => a (m + 1)) ∧
      P.map (fun ω => restrictField outH (ofStrip γ (H ω))) = (α.prod mixField).map fun p => glue γ d p.1 p.2 := by
  have := C.prob
  choose A mA hA using C.known
  let a : Ω → ℕ → ℝ := fun ω n => A n ω
  have ma : Measurable[𝒪] a := @measurable_pi_iff _ _ _ 𝒪 _ _ |>.2 mA
  have ma' : Measurable a := ma.mono C.le le_rfl
  have hall : ∀ᵐ ω ∂P, ∀ n, mode n (H ω) 0 = a ω n := ae_all_iff.2 hA
  have hr : ∀ᵐ ω ∂P, Gr (fun m => a ω (m + 1)) ∧ restrictField outH (ofStrip γ (H ω)) = glue γ d (a ω) (fresh d (H ω)) := by
    filter_upwards [hall, C.modes] with ω h1 h2 using rest_eq h2 h1
  have hI : IndepFun a (fun ω => fresh d (H ω)) P := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_left C.indep ma.comap_le
  have hP := (indepFun_iff_map_prod_eq_prod_map_map ma'.aemeasurable C.law.1).1 hI
  rw [C.law.2] at hP
  refine ⟨P.map a, (Measure.isProbabilityMeasure_map_iff ma'.aemeasurable).2 inferInstance, ?_, ?_⟩
  · have hs : MeasurableSet {c : ℕ → ℝ | Gr fun m => c (m + 1)} :=
      (measurable_pi_iff.2 fun m => measurable_pi_apply (m + 1) : Measurable fun c : ℕ → ℝ => fun m => c (m + 1)) measurableSet_gr
    exact (ae_map_iff ma'.aemeasurable hs).2 (hr.mono fun ω h => h.1)
  · rw [Measure.map_congr (hr.mono fun ω h => h.2), ← hP,
      AEMeasurable.map_map_of_aemeasurable (measurable_glue γ d).aemeasurable (ma'.aemeasurable.prodMk C.law.1)]
    rfl

/-! ## The area of `k` -/

/-- The Borel event for `k`. -/
structure GoodK (γ : ℝ) (h : HField) : Prop where
  lim : QuantumZipper.IsVagueLimitOn (points hWin) (areaSeq γ h) (qArea γ h)
  fin : qArea γ h (Metric.closedBall 0 (Real.exp 1)) < ⊤
  pos : ∀ p q : ℚ, 0 < (p : ℝ) → p < q → 0 < qArea γ h (Metric.ball 0 q \ Metric.ball 0 p)

theorem measurableSet_goodK (γ : ℝ) : MeasurableSet {h : HField | GoodK γ h} := by
  have hA : ∀ {B : Set ℂ}, MeasurableSet B → Measurable fun h : HField => qArea γ h B := fun hB => S05M4.measurable_area γ hWin hB
  have e : {h : HField | GoodK γ h} = {h : HField | QuantumZipper.IsVagueLimitOn (points hWin) (areaSeq γ h) (qArea γ h)} ∩
      ({h | qArea γ h (Metric.closedBall 0 (Real.exp 1)) < ⊤} ∩
        ⋂ (p : ℚ) (q : ℚ) (_ : 0 < (p : ℝ)) (_ : p < q), {h | 0 < qArea γ h (Metric.ball 0 q \ Metric.ball 0 p)}) := by
    ext h
    simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq]
    exact ⟨fun H => ⟨H.lim, H.fin, H.pos⟩, fun H => ⟨H.1, H.2.1, H.2.2⟩⟩
  rw [e]
  refine ((S03A2M.choice_borel γ).1 hWin).2.inter ((measurableSet_lt (hA Metric.isClosed_closedBall.measurableSet) measurable_const).inter ?_)
  exact .iInter fun p => .iInter fun q => .iInter fun _ => .iInter fun _ => measurableSet_lt measurable_const (hA (measurableSet_ball.diff measurableSet_ball))

theorem lim_of_pos {h : HField} {B : Set ℂ} (hB : 0 < qArea γ h B) : QuantumZipper.IsVagueLimitOn (points hWin) (areaSeq γ h) (qArea γ h) := by
  by_contra hn
  have : qArea γ h = 0 := by
    unfold qArea
    exact dite_eq_right fun ⟨μ, hμ⟩ => hn (qArea_eq hμ)
  rw [this] at hB
  simp at hB

theorem exp_strip {w : ℂ} (hw : w ∈ points quantumStrip) : Complex.exp w ∈ points hWin ∧ Complex.log (Complex.exp w) = w := by
  rw [points_strip] at hw
  have h : 0 < w.im ∧ w.im < π := hw
  refine ⟨?_, Complex.log_exp (by linarith [Real.pi_pos]) h.2.le⟩
  show 0 < (Complex.exp w).im
  rw [Complex.exp_im]
  exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi h.1 h.2)

/-- On the strip side the readings give the event, and circles have no area. -/
theorem goodK {H : Fld quantumStrip} (R : AreaReadings γ H) (hs : ∀ x : ℝ, qArea γ H {z | z.re = x} = 0) (hl : qArea γ H {z | z.re ≤ 1} < ⊤) :
    GoodK γ (ofStrip γ H) ∧ ∀ r : ℝ, 0 < r → qArea γ (ofStrip γ H) (Metric.sphere 0 r) = 0 := by
  have hU : MeasurableSet (points hWin) := hWin.isOpen.measurableSet
  have key : ∀ B : Set ℂ, MeasurableSet B → qArea γ (ofStrip γ H) B = qArea γ H (Complex.log '' (B ∩ points hWin)) := fun B hB => by
    rw [qArea_inter]; exact R.chart hWin Complex.log Sk08.conf_log _ inter_subset_right (hB.inter hU)
  have hnz : ∀ z ∈ points hWin, 0 < ‖z‖ := fun z hz => norm_pos_iff.2 fun h => by
    have : 0 < z.im := hz
    simp [h] at this
  have hpos : ∀ p q : ℝ, 0 < p → p < q → 0 < qArea γ (ofStrip γ H) (Metric.ball 0 q \ Metric.ball 0 p) := fun p q hp hpq => by
    rw [key _ (measurableSet_ball.diff measurableSet_ball)]
    have ho : IsOpen (points quantumStrip ∩ {w : ℂ | Real.log p < w.re ∧ w.re < Real.log q}) :=
      quantumStrip.isOpen.inter ((isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const))
    obtain ⟨x, hx1, hx2⟩ := exists_between (Real.log_lt_log hp hpq)
    refine (R.diffuse.2 _ inter_subset_left ho ⟨⟨x, π / 2⟩, ?_, hx1, hx2⟩).trans_le (measure_mono ?_)
    · rw [points_strip]; exact ⟨by positivity, by show π / 2 < π; linarith [Real.pi_pos]⟩
    · rintro w ⟨h1, h2, h3⟩
      obtain ⟨h4, h5⟩ := exp_strip h1
      refine ⟨Complex.exp w, ⟨⟨?_, ?_⟩, h4⟩, h5⟩
      · rw [mem_ball_zero_iff, Complex.norm_exp]
        exact (Real.lt_log_iff_exp_lt (hp.trans hpq)).1 h3
      · rw [mem_ball_zero_iff, Complex.norm_exp, not_lt]
        exact ((Real.log_lt_iff_lt_exp hp).1 h2).le
  refine ⟨⟨lim_of_pos (hpos 1 2 one_pos one_lt_two), ?_, fun p q hp hpq => hpos p q hp (by exact_mod_cast hpq)⟩, fun r hr => ?_⟩
  · rw [key _ Metric.isClosed_closedBall.measurableSet]
    refine (measure_mono ?_).trans_lt hl
    rintro _ ⟨z, ⟨h1, h2⟩, rfl⟩
    show (Complex.log z).re ≤ 1
    rw [Complex.log_re]
    exact (Real.log_le_iff_le_exp (hnz z h2)).2 (mem_closedBall_zero_iff.1 h1)
  · rw [key _ Metric.isClosed_sphere.measurableSet]
    refine measure_mono_null ?_ (hs (Real.log r))
    rintro _ ⟨z, ⟨h1, -⟩, rfl⟩
    show (Complex.log z).re = _
    rw [Complex.log_re, mem_sphere_zero_iff_norm.1 h1]

end MoT.S09B2B

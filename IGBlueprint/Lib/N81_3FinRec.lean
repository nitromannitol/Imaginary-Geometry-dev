import IGBlueprint.Lib.N73_1FinKer
import IGBlueprint.Lib.N73_1FinLift
import IGBlueprint.Lib.N81_3FinBase

/-! # Node 81.3: the stub is read from its circle path

`det`: on a set of full measure the circle path up to time `t` determines the ray up to time `t`. `read_stub`: a Borel function reads the stub, the angle
correction and the argument of the tip from the circle path. This is the first clause of the node. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N81_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N20_0 QuantumZipper.RS OneLaw

variable {q ρ μ : ℝ}

/-- The good samples. -/
def Gs (q ρ μ : ℝ) : Set EntranceSample := {x | (∀ n, Fin q ρ μ π (entranceIncrement bilateralNoise n) x.1) ∧
  (rawEntranceRay q ρ μ x).generated ∧ Continuous (rawEntranceRay q ρ μ x).X}

theorem ae_Gs (hq : 0 < q) (hρ : -2 < ρ) : ∀ᵐ x ∂Q0, x ∈ Gs q ρ μ := by
  have hπ : π ∈ Icc (0 : ℝ) (2 * π) := ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩
  have hfin : ∀ᵐ w ∂W0.prod W0, ∀ n, Fin q ρ μ π (entranceIncrement bilateralNoise n) w :=
    ae_all_iff.2 fun n => measure_not_fin (brownInc n) (fun u => (measurable_bilateralNoise _).sub (measurable_bilateralNoise _))
      (fun ω => ((continuous_bilateralNoise ω).comp (continuous_const.add NNReal.continuous_coe)).sub continuous_const) hρ hπ
  filter_upwards [ae_fst hfin, rawEntranceRay_ae_generated (μ := μ) hq hρ brown0] with x h1 h2 using ⟨h1, h2.1, h2.2.1⟩

theorem cis_add (x y : ℝ) : cis (x + y) = cis x * cis y := by
  unfold cis; rw [← Complex.exp_add]; congr 1; push_cast; ring

/-- **Determination.** Equal circle paths up to `t` give equal rays up to `t`, with angles modulo a turn. -/
theorem det (hq : 0 < q) (hρ : -2 < ρ) {x y : EntranceSample} (hx : x ∈ Gs q ρ μ) (hy : y ∈ Gs q ρ μ) {t : ℝ}
    (h : ∀ s ≤ t, cis (ph ρ (rawEntranceRay q ρ μ x) s) = cis (ph ρ (rawEntranceRay q ρ μ y) s)) :
    ∀ s ≤ t, (rawEntranceRay q ρ μ x).X s = (rawEntranceRay q ρ μ y).X s ∧
      cis ((rawEntranceRay q ρ μ x).U s) = cis ((rawEntranceRay q ρ μ y).U s) ∧ (rawEntranceRay q ρ μ x).η s = (rawEntranceRay q ρ μ y).η s := by
  have hq' : Real.sqrt q ≠ 0 := (Real.sqrt_pos.2 hq).ne'
  have hn : ρ + 2 ≠ 0 := by linarith
  have cx := ph_continuous (ρ := ρ) (continuous_of_generated hx.2.1).1 hx.2.2
  have cy := ph_continuous (ρ := ρ) (continuous_of_generated hy.2.1).1 hy.2.2
  have hB : ∀ s ≤ t, bilateralNoise s x.1 - bilateralNoise t x.1 = bilateralNoise s y.1 - bilateralNoise t y.1 := fun s hs => by
    have h1 := inc_eq cx cy h hs
    rw [ph_sub hq hρ, ph_sub hq hρ] at h1
    have h2 := mul_left_cancel₀ (div_ne_zero two_ne_zero hn) h1
    exact mul_left_cancel₀ hq' (add_right_cancel h2)
  have hX : ∀ s ≤ t, (rawEntranceRay q ρ μ x).X s = (rawEntranceRay q ρ μ y).X s := fun s hs => gap_det hρ hx.1 hy.1 hB hs
  have hU : ∀ s ≤ t, cis ((rawEntranceRay q ρ μ x).U s) = cis ((rawEntranceRay q ρ μ y).U s) := fun s hs => by
    have h1 := h s hs
    rw [ph_apply, ph_apply, hX s hs, sub_eq_add_neg, sub_eq_add_neg (a := (rawEntranceRay q ρ μ y).U s), cis_add, cis_add] at h1
    exact mul_right_cancel₀ (Complex.exp_ne_zero _) h1
  refine fun s hs => ⟨hX s hs, hU s hs, ?_⟩
  exact (exteriorTipM_of_prefix hx.2.1 (continuous_of_generated hy.2.1).1 fun r hr => (hU r (hr.trans hs)).symm).symm

/-- What is read at the cut `t`. -/
def cutObs (ρ t : ℝ) (e : PlaneRay) : (Curve × ℝ) × ℝ := ((e.prefixTo t, ac ρ e t), (e.η t).arg)

theorem cutObs_congr {e e' : PlaneRay} (he : e.generated) {t : ℝ}
    (h : ∀ s ≤ t, e.X s = e'.X s ∧ cis (e.U s) = cis (e'.U s) ∧ e.η s = e'.η s) : cutObs ρ t e = cutObs ρ t e' := by
  have h1 : e'.prefixTo t = e.prefixTo t := N26_1Fin.prefix_congr (he t) fun s hs => (h s hs).2.2
  have h2 : e.trace t = e'.trace t := by
    unfold PlaneRay.trace
    rw [show e.η '' Iic t = e'.η '' Iic t from image_congr fun s hs => (h s hs).2.2]
  have h3 : cis (-(e.U t)) = cis (-(e'.U t)) := by
    have : ∀ x : ℝ, cis (-x) = (cis x)⁻¹ := fun x => by unfold cis; rw [← Complex.exp_neg]; congr 1; push_cast; ring
    rw [this, this, (h t le_rfl).2.1]
  have h4 : e.reciprocalCorrection t = e'.reciprocalCorrection t := by
    simp only [PlaneRay.reciprocalCorrection, PlaneRay.inv, h2, h3]
  unfold cutObs ac PlaneRay.reciprocalGap
  rw [h1, h4, (h t le_rfl).1, (h t le_rfl).2.2]

theorem aemeasurable_cutObs (μ t : ℝ) (hq : 0 < q) (hρ : -2 < ρ) : AEMeasurable (cutObs ρ t) (wpLaw q ρ μ) := by
  obtain ⟨M, hM, hMe⟩ := N29_2.exists_measurable_tipLog_at t
  have hX : Measurable fun e : PlaneRay => e.X t := (measurable_pi_apply t).comp measurable_planeX
  have hU : Measurable fun e : PlaneRay => e.U t := (measurable_pi_apply t).comp measurable_planeU
  have hη : Measurable fun e : PlaneRay => e.η t := (measurable_pi_apply t).comp measurable_planeη
  have hc := N26_1Fin.measurable_prefCurve (T := fun _ => t) measurable_const
  refine ⟨fun e => ((N26_1Fin.prefCurve (fun _ => t) e, ρ*(fullTurn - e.X t)/(ρ+2) + ((M e).im - e.U t)), (e.η t).arg),
    (hc.prodMk ((((measurable_const.sub hX).const_mul ρ).div_const _).add ((Complex.measurable_im.comp hM).sub hU))).prodMk
      (Complex.measurable_arg.comp hη), ?_⟩
  filter_upwards [N38_6Fin.wp_reg μ hq hρ, (N38_6Fin.wp_law' μ hq hρ).2.1] with e he he'
  have hc := continuous_of_generated he.1
  have h0 : Tendsto e.η atBot (𝓝 0) := (he.1 t).1
  have h1 := N26_1Fin.prefCurve_eq (fun _ => t) (N22_1Fin.starts_of ⟨hc.1, hc.2, he'.2.1⟩ h0)
  have h2 : (M e).im - e.U t = e.reciprocalCorrection t := by
    rw [hMe e he.1 (he.2.2 t), N75_0Fin.reciprocalCorrection_eq, N29_1.tipLog_eq_drvLog]
    simp
  show cutObs ρ t e = _
  simp only [h1, h2]
  rfl

/-- **Recovery from determination on fibres** (the argument of `N65_4Fin.recovers_of`). -/
theorem factor_of {Ω Y Z : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace Z]
    [StandardBorelSpace Z] [Nonempty Z] {P : Measure Ω} {A : Ω → Y} {f : Ω → Z} (hA : Measurable A) (hf : AEMeasurable f P)
    {G : Set Ω} (hG : ∀ᵐ x ∂P, x ∈ G) (h : ∀ x ∈ G, ∀ y ∈ G, A x = A y → f x = f y) : ∃ F : Y → Z, Measurable F ∧ ∀ᵐ x ∂P, F (A x) = f x := by
  obtain ⟨f', hf', e⟩ := hf
  have hB : ∀ᵐ x ∂P, x ∈ G ∩ {x | f x = f' x} := by filter_upwards [hG, e] with x h1 h2 using ⟨h1, h2⟩
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (show P (G ∩ {x | f x = f' x})ᶜ = 0 from hB)
  have hin : ∀ x ∈ Nᶜ, x ∈ G ∧ f x = f' x := fun x hx => by
    by_contra h'; exact hx (hN h')
  have : StandardBorelSpace (Nᶜ : Set Ω) := hNm.compl.standardBorel
  set A₀ : (Nᶜ : Set Ω) → Y := fun x => A x
  have hA₀ : Measurable A₀ := hA.comp measurable_subtype_coe
  have hfib : ∀ x y : (Nᶜ : Set Ω), A₀ x = A₀ y → f' x = f' y := fun x y hxy => by
    rw [← (hin x x.2).2, ← (hin y y.2).2]
    exact h _ (hin x x.2).1 _ (hin y y.2).1 hxy
  let q : range A₀ → Z := fun y => f' (Classical.choose (show ∃ x, A₀ x = y.1 from y.2) : (Nᶜ : Set Ω)).1
  have hq : q ∘ rangeFactorization A₀ = fun x : (Nᶜ : Set Ω) => f' x := funext fun x =>
    hfib _ _ (Classical.choose_spec (show ∃ y, A₀ y = (rangeFactorization A₀ x).1 from (rangeFactorization A₀ x).2))
  have hr : Measurable (rangeFactorization A₀) := hA₀.subtype_mk
  have hqm : Measurable q := (hr.measurable_comp_iff_of_surjective rangeFactorization_surjective).1 (by
    rw [hq]; exact hf'.comp measurable_subtype_coe)
  obtain ⟨F, hF, hFe⟩ := Measurable.exists_eq_measurable_comp (f := (Subtype.val : range A₀ → Y)) hqm
  refine ⟨F, hF, ?_⟩
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN0] with x hx
  rw [(hin x hx).2]
  have h1 := congrFun hFe (rangeFactorization A₀ ⟨x, hx⟩)
  have h2 := congrFun hq ⟨x, hx⟩
  exact h1.symm.trans h2

/-- An almost sure equation of two maps passes to an image law. -/
theorem ae_map_eq {Ω Y Z : Type} [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableEq Z] {P : Measure Ω} {R : Ω → Y}
    (hR : Measurable R) {f g : Y → Z} (hf : AEMeasurable f (P.map R)) (hg : AEMeasurable g (P.map R)) (h : ∀ᵐ x ∂P, f (R x) = g (R x)) :
    ∀ᵐ y ∂P.map R, f y = g y := by
  have h1 : ∀ᵐ y ∂P.map R, hf.mk f y = hg.mk g y := by
    refine (ae_map_iff hR.aemeasurable (measurableSet_eq_fun hf.measurable_mk hg.measurable_mk)).2 ?_
    filter_upwards [h, ae_of_ae_map hR.aemeasurable hf.ae_eq_mk, ae_of_ae_map hR.aemeasurable hg.ae_eq_mk] with x h1 h2 h3
    rw [← h2, ← h3, h1]
  filter_upwards [h1, hf.ae_eq_mk, hg.ae_eq_mk] with y h1 h2 h3
  rw [h2, h3, h1]

theorem borel_sample : StandardBorelSpace EntranceSample := by
  have : StandardBorelSpace CPath := N73_1Fin.borel_cpath
  have : StandardBorelSpace (AddCircle fullTurn) := by
    have : Fact (0 < fullTurn) := ⟨by unfold fullTurn; linarith [Real.pi_pos]⟩
    infer_instance
  infer_instance

/-- **The stub is read from its circle path.** -/
theorem read_stub (μ t : ℝ) (hq : 0 < q) (hρ : -2 < ρ) : ∃ F : (ℝ → ℂ) → (Curve × ℝ) × ℝ, Measurable F ∧
    ∀ᵐ e ∂wpLaw q ρ μ, F (fun s => cis (ph ρ e (min t s))) = cutObs ρ t e := by
  obtain ⟨R, hRm, hR, he⟩ := exists_ray μ hq hρ
  have := borel_sample
  let A : EntranceSample → ℚ → ℂ := fun x r => cis (ph ρ (R x) (min t r))
  have hcis : Measurable cis := N73_1Fin.measurable_cis
  have hph (s : ℝ) : Measurable fun e : PlaneRay => ph ρ e s := by
    have : (fun e : PlaneRay => ph ρ e s) = fun e => e.U s - ρ * (fullTurn - e.X s)/(ρ+2) := funext fun e => ph_apply ρ e s
    rw [this]
    exact ((measurable_pi_apply s).comp measurable_planeU).sub
      (((measurable_const.sub ((measurable_pi_apply s).comp measurable_planeX)).const_mul ρ).div_const _)
  have hA : Measurable A := Measurable.of_eval fun r => hcis.comp ((hph _).comp hRm)
  have hf : AEMeasurable (cutObs ρ t ∘ R) Q0 := (hR.symm ▸ aemeasurable_cutObs μ t hq hρ : AEMeasurable (cutObs ρ t) (Q0.map R)).comp_measurable hRm
  obtain ⟨F, hF, hFe⟩ := factor_of hA hf (G := {x | x ∈ Gs q ρ μ ∧ R x = rawEntranceRay q ρ μ x})
    (by filter_upwards [ae_Gs hq hρ, he] with x h1 h2 using ⟨h1, h2⟩) (fun x hx y hy hxy => by
      show cutObs ρ t (R x) = cutObs ρ t (R y)
      rw [hx.2, hy.2]
      refine cutObs_congr hx.1.2.1 (det hq hρ hx.1 hy.1 fun s hs => ?_)
      have cx := ph_continuous (ρ := ρ) (continuous_of_generated hx.1.2.1).1 hx.1.2.2
      have cy := ph_continuous (ρ := ρ) (continuous_of_generated hy.1.2.1).1 hy.1.2.2
      have hc : Continuous cis := by unfold cis; fun_prop
      have key := Continuous.ext_on Rat.denseRange_cast (hc.comp (cx.comp (continuous_const (y := t).min continuous_id)))
        (hc.comp (cy.comp (continuous_const (y := t).min continuous_id))) (by
          rintro _ ⟨r, rfl⟩
          have := congrFun hxy r
          simp only [A, hx.2, hy.2] at this
          exact this)
      simpa [min_eq_right hs] using congrFun key s)
  have hG : Measurable fun (c : ℝ → ℂ) (r : ℚ) => c r := Measurable.of_eval fun r => measurable_pi_apply _
  refine ⟨fun c => F fun r => c r, hF.comp hG, ?_⟩
  rw [← hR]
  have h1 : AEMeasurable (fun e => F fun r : ℚ => cis (ph ρ e (min t r))) (Q0.map R) :=
    (hF.comp (Measurable.of_eval fun r => hcis.comp (hph _))).aemeasurable
  have h2 : AEMeasurable (cutObs ρ t) (Q0.map R) := hR.symm ▸ aemeasurable_cutObs μ t hq hρ
  exact ae_map_eq hRm h1 h2 hFe

end IGBlueprint.Lib.N81_3Fin

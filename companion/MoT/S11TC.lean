import MoT.S11TB
import MoT.S11S1
import MoT.S11S2
import MoT.S11ZA

/-!
# 11.T, part C: the zoom at the root of the slit

The field is `J = K₀ - C`, `C` a random constant which depends on the chord. The zoom of `J` at the height `b` is the zoom of `K₀` at the
height `b - C`; the constant is absorbed by the uniform height (`shift_tv`), and `K₀` is independent of the chord.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open QuantumZipper.TV
open scoped NNReal ENNReal Real Classical

namespace MoT.S11T

open Anc Sk11

instance (γ W : ℝ) (g : Anc.Gauge) : IsProbabilityMeasure (unitWedge γ W g) := by unfold unitWedge; infer_instance

theorem model_zoom : ∀ {γ θ : ℝ} (hγ : γ ∈ Ioo 0 2) (hθ : θ < Q γ) (s : Side) {r : ℝ} (hr : 0 < r),
    (∀ ρ > 0, Tendsto (fun b => modelH θ {h | ρ ≤ zoomScale γ (.len s) r b h}) atTop (𝓝 0)) ∧
    (∀ ρ ∈ Ioc 0 r, ∀ᵐ h ∂modelH θ, ∀ b : ℝ, zoomScale γ (.len s) r b h < ρ →
      0 < zoomScale γ (.len s) r b h ∧
        (zoomScale γ (.len s) r b h < 1 → zoomScale γ (.len s) ρ b h = zoomScale γ (.len s) r b h)) ∧
    ∀ R > 0, Tendsto (fun b => tvDist ((modelH θ).map fun h => near R (zoom γ (.len s) r b h))
      ((unitWedge γ (γ ^ 2 + 2 - γ * θ) (.len s)).map (near R))) atTop (𝓝 0) := @MoT.S11ZA2.zoom_model

/-- The scale of the zoom at `0`, gauge: the negative ray up to `-1`. -/
def scl (γ : ℝ) (p : HField × ℝ) : ℝ := zoomScale γ (.len .left) 1 p.2 p.1

theorem measurable_scl {γ : ℝ} (hγ : γ ∈ Ioo 0 2) : Measurable (scl γ) :=
  Measurable.comp (g := fun q : ℝ × ℝ × HField => zoomScale γ (.len .left) q.1 q.2.1 q.2.2) (f := fun p : HField × ℝ => ((1 : ℝ), p.2, p.1))
    (S11ZA.zoom_borel hγ .left).1 (measurable_const.prodMk (measurable_snd.prodMk measurable_fst))

/-- The zoomed field near `0`. -/
def fld (γ R : ℝ) (p : HField × ℝ) : Fld (ballWin hWin R) := near R (zoom γ (.len .left) 1 p.2 p.1)

theorem measurable_fld {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (R : ℝ) : Measurable (fld γ R) := by
  have h : Measurable fun p : HField × ℝ => zoom γ (.len .left) 1 p.2 p.1 :=
    Measurable.comp (g := fun q : ℝ × ℝ × HField => zoom γ (.len .left) q.1 q.2.1 q.2.2) (f := fun p : HField × ℝ => ((1 : ℝ), p.2, p.1))
      (S11ZA.zoom_borel hγ .left).2.1 (measurable_const.prodMk (measurable_snd.prodMk measurable_fst))
  exact Measurable.comp (g := (near R : HField → Fld (ballWin hWin R))) (S11ZG.measurable_near R) h

/-- The zoomed field near `0` and the whole rescaled chord. -/
def both (γ R : ℝ) (p : (HField × Stage) × ℝ) : Fld (ballWin hWin R) × (ℝ≥0∞ → Sph) :=
  (fld γ R (p.1.1, p.2), chordZoom (p.1.2, scl γ (p.1.1, p.2)))

theorem measurable_both {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (R : ℝ) : Measurable (both γ R) := by
  have h : Measurable fun p : (HField × Stage) × ℝ => (p.1.1, p.2) := (measurable_fst.comp measurable_fst).prodMk measurable_snd
  exact ((measurable_fld hγ R).comp h).prodMk
    (measurable_chordZoom.comp ((measurable_snd.comp measurable_fst).prodMk ((measurable_scl hγ).comp h)))

theorem theta_lt {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : γ ^ 2 / 2 < w) : thetaS γ w < Q γ := by
  have h := hγ.1
  have e : Q γ - thetaS γ w = (4 - γ ^ 2 / 2 + (w - γ ^ 2 / 2) - 2) / γ + (γ ^ 2 / 2) / γ := by
    unfold thetaS alphaS Q QuantumZipper.Qc; field_simp; ring
  have h1 : γ ^ 2 < 4 := by nlinarith [hγ.1, hγ.2]
  have h2 : 0 < Q γ - thetaS γ w := by rw [e]; have : 0 < 4 - γ ^ 2 / 2 + (w - γ ^ 2 / 2) - 2 := by linarith
                                       positivity
  linarith

theorem weight_eq {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) : γ ^ 2 + 2 - γ * thetaS γ w = w + 2 := by
  have h := hγ.1.ne'
  unfold thetaS alphaS; field_simp; ring

/-- For the model field the scale is positive at all heights. -/
theorem scl_pos {γ θ : ℝ} (hγ : γ ∈ Ioo 0 2) (hθ : θ < Q γ) : ∀ᵐ h ∂modelH θ, ∀ b, 0 < scl γ (h, b) := by
  filter_upwards [(model_zoom hγ hθ .left one_pos).2.1 1 ⟨one_pos, le_rfl⟩] with h hh b
  rcases lt_or_ge (zoomScale γ (.len .left) 1 b h) 1 with h1 | h1
  · exact (hh b h1).1
  · exact one_pos.trans_le h1

section Sample

variable {γ w : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {S : Ω → Stage} {G : Ω → HField} {σ : Test hWin}

/-- The terminal field and the chord. -/
def dat (γ w : ℝ) (S : Ω → Stage) (G : Ω → HField) (ω : Ω) : HField × Stage := (fieldK γ w (G ω), S ω)

theorem aem_K (hS : SlitSample γ w P S G σ) : AEMeasurable (fun ω => fieldK γ w (G ω)) P :=
  (Lib.N25_2.measurable_add_fld _).comp_aemeasurable hS.field.meas

theorem aem_dat (hS : SlitSample γ w P S G σ) : AEMeasurable (dat γ w S G) P := (aem_K hS).prodMk hS.chord.1

theorem law_K (hS : SlitSample γ w P S G σ) : P.map (fun ω => fieldK γ w (G ω)) = modelH (thetaS γ w) := by
  unfold modelH
  rw [← hS.field.map_eq, AEMeasurable.map_map_of_aemeasurable (Lib.N25_2.measurable_add_fld _).aemeasurable hS.field.meas]
  rfl

/-- `K₀` is the model field and is independent of the chord. -/
theorem law_dat (hS : SlitSample γ w P S G σ) :
    P.map (dat γ w S G) = (modelH (thetaS γ w)).prod (stageLaw (γ ^ 2) (.adjacent (w - 2) 0)) := by
  have := hS.field.prob
  have hi : IndepFun (fun ω => fieldK γ w (G ω)) S P :=
    hS.indep.symm.comp (φ := fun g : HField => fieldK γ w g) (Lib.N25_2.measurable_add_fld _) measurable_id
  rw [← law_K hS, ← hS.chord.2]
  exact (indepFun_iff_map_prod_eq_prod_map_map (aem_K hS) hS.chord.1).1 hi

/-- `J` at the height `b` is `K₀` at the height `b - C`: the scale. -/
theorem scaleJ_eq (γ w : ℝ) (σ : Test hWin) (a : Stage) (g : HField) (b : ℝ) :
    scaleJ γ w σ a g b = scl γ (fieldK γ w g, b + -pinC γ w σ a g) := zoomScale_shift _ _ _ _ _ _

theorem ae_pos (hγ : γ ∈ Ioo 0 2) (hw : γ ^ 2 / 2 < w) (hS : SlitSample γ w P S G σ) :
    ∀ᵐ ω ∂P, ∀ b, 0 < scl γ (fieldK γ w (G ω), b) := by
  have h := scl_pos hγ (theta_lt hγ hw)
  rw [← law_K hS] at h
  exact ae_of_ae_map (aem_K hS) h

theorem ae_simple (hγ : γ ∈ Ioo 0 2) (hw : γ ^ 2 / 2 < w) (hS : SlitSample γ w P S G σ) : ∀ᵐ ω ∂P,
    Continuous (S ω).η ∧ Function.Injective (S ω).η ∧ (S ω).η 0 = 0 ∧ Tendsto (pt ∘ (S ω).η) atTop (𝓝 pole) := by
  have h := stage_simple (ord hγ) (left_ok hw) (show (-2 : ℝ) < 0 by norm_num)
  rw [← hS.chord.2] at h
  exact ae_of_ae_map hS.chord.1 h

/-- The bound of 11.U for the constant `C`. -/
theorem cost (hγ : γ ∈ Ioo 0 2) (hw : γ ^ 2 / 2 < w) (hS : SlitSample γ w P S G σ) : AEMeasurable (fun ω => -pinC γ w σ (S ω) (G ω)) P ∧
    Tendsto (fun N : ℝ => ∫⁻ ω, min 1 (ENNReal.ofReal (|-pinC γ w σ (S ω) (G ω)| / N)) ∂P) atTop (𝓝 0) := by
  have := hS.field.prob
  have h := (S11S1.prezip_law hγ hw hS).1.neg
  exact ⟨h, S11U.tendsto_uniform_bound h⟩

/-! ## Clause 1 -/

theorem zoom_tendsto (hγ : γ ∈ Ioo 0 2) (hw : γ ^ 2 / 2 < w) (hS : SlitSample γ w P S G σ) {R : ℝ} (hR : 0 < R) :
    Tendsto (fun N : ℝ => tvDist
        ((P.prod (heightLaw N)).map fun q =>
          (near R (zoom γ (.len .left) 1 q.2 (fieldJ γ w σ (S q.1) (G q.1))),
            S11G.zoom (S q.1) (scaleJ γ w σ (S q.1) (G q.1) q.2)))
        (((unitWedge γ (w + 2) (.len .left)).map (near R)).prod
          ((stageLaw (γ ^ 2) (.adjacent (w - 2) 0)).map fun a => S11G.zoom a 1)))
      atTop (𝓝 0) := by
  have := hS.field.prob
  have hr : (-2 : ℝ) < 0 := by norm_num
  have := stage_prob (ord hγ).1 (left_ok hw) hr
  have hp1 : IsProbabilityMeasure ((unitWedge γ (w + 2) (.len .left)).map (near R : HField → _)) :=
    (Measure.isProbabilityMeasure_map_iff (S11ZG.measurable_near R).aemeasurable).2 inferInstance
  have hp2 : IsProbabilityMeasure ((stageLaw (γ ^ 2) (.adjacent (w - 2) 0)).map fun a => S11G.zoom a 1) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_zoom 1).aemeasurable).2 inferInstance
  have hθ := theta_lt hγ hw
  -- the model with a fixed height
  have h1 : Tendsto (fun b => tvDist (((modelH (thetaS γ w)).prod (stageLaw (γ ^ 2) (.adjacent (w - 2) 0))).map fun x => both γ R (x, b))
      (((unitWedge γ (w + 2) (.len .left)).map (near R)).prod
        ((stageLaw (γ ^ 2) (.adjacent (w - 2) 0)).map fun a => S11G.zoom a 1))) atTop (𝓝 0) := by
    have h2 := (model_zoom hγ hθ .left one_pos).2.2 R hR
    rw [weight_eq hγ] at h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => bot_le) fun b => ?_
    have hb : Measurable fun h : HField => (h, b) := measurable_id.prodMk measurable_const
    have e := prod_zoom (μ := modelH (thetaS γ w)) (ord hγ) (left_ok hw) hr ((measurable_fld hγ R).comp hb)
      ((measurable_scl hγ).comp hb) ((scl_pos hγ hθ).mono fun h hh => hh b)
    have e' : (fun x : HField × Stage => both γ R (x, b)) =
        fun p => ((fld γ R ∘ fun h : HField => (h, b)) p.1, chordZoom (p.2, (scl γ ∘ fun h : HField => (h, b)) p.1)) := rfl
    show tvDist _ _ ≤ _
    rw [e', e]
    exact tvDist_prod_right_le
  have h3 := avg_tendsto' (measurable_both hγ R).aemeasurable h1
  obtain ⟨hC, hc⟩ := cost hγ hw hS
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by have h := hc.add h3; rwa [add_zero] at h) (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have := heightLaw_prob hN
  have h4 := shift_tv (aem_dat hS) hC (measurable_both hγ R) hN
  rw [law_dat hS] at h4
  have h5 : (P.prod (heightLaw N)).map (fun q => (near R (zoom γ (.len .left) 1 q.2 (fieldJ γ w σ (S q.1) (G q.1))),
      S11G.zoom (S q.1) (scaleJ γ w σ (S q.1) (G q.1) q.2))) =
      (P.prod (heightLaw N)).map fun q => both γ R (dat γ w S G q.1, q.2 + -pinC γ w σ (S q.1) (G q.1)) := by
    refine Measure.map_congr ?_
    filter_upwards [ae_height hN (ae_pos hγ hw hS), ae_height hN (ae_simple hγ hw hS)] with q h6 h7
    refine Prod.ext ?_ ?_
    · exact congrArg (near R) (zoom_shift γ .left 1 q.2 _ (fieldK γ w (G q.1)) (h6 _))
    · rw [scaleJ_eq]; exact (chordZoom_eq h7.1 _).symm
  rw [h5]
  have : IsProbabilityMeasure ((((modelH (thetaS γ w)).prod (stageLaw (γ ^ 2) (.adjacent (w - 2) 0))).prod (heightLaw N)).map (both γ R)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_both hγ R).aemeasurable).2 inferInstance
  exact tvDist_triangle.trans (add_le_add h4 le_rfl)

/-! ## Clause 2 -/

theorem scale_tendsto (hγ : γ ∈ Ioo 0 2) (hw : γ ^ 2 / 2 < w) (hS : SlitSample γ w P S G σ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun N : ℝ => (P.prod (heightLaw N)) {q | δ ≤ scaleJ γ w σ (S q.1) (G q.1) q.2}) atTop (𝓝 0) := by
  have := hS.field.prob
  have hA : MeasurableSet {p : HField × ℝ | δ ≤ scl γ p} := measurableSet_le measurable_const (measurable_scl hγ)
  have h1 := avg_set hA ((model_zoom hγ (theta_lt hγ hw) .left one_pos).1 δ hδ)
  obtain ⟨hC, hc⟩ := cost hγ hw hS
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by have h := hc.add h1; rwa [add_zero] at h) (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have := heightLaw_prob hN
  have h2 := shift_tv (aem_K hS) hC (measurable_scl hγ) hN
  rw [law_K hS] at h2
  have hm : AEMeasurable (fun q : Ω × ℝ => scl γ (fieldK γ w (G q.1), q.2 + -pinC γ w σ (S q.1) (G q.1))) (P.prod (heightLaw N)) :=
    (measurable_scl hγ).comp_aemeasurable (((aem_K hS).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).prodMk
      (measurable_snd.aemeasurable.add (hC.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)))
  have h3 := (le_tvDist (measurableSet_Ici (a := δ))).trans h2
  rw [Measure.map_apply_of_aemeasurable hm measurableSet_Ici, Measure.map_apply (measurable_scl hγ) measurableSet_Ici,
    tsub_le_iff_right] at h3
  simp only [scaleJ_eq]
  exact h3

/-! ## Clause 3 -/

theorem cut_tendsto (hγ : γ ∈ Ioo 0 2) (hw : γ ^ 2 / 2 < w) (hS : SlitSample γ w P S G σ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun N : ℝ => (P.prod (heightLaw N))
      {q | δ ≤ S11G.cutError (S q.1) (lastVisit (S q.1)) (scaleJ γ w σ (S q.1) (G q.1) q.2)}) atTop (𝓝 0) := by
  have := hS.field.prob
  have hsim := ae_simple hγ hw hS
  have hT : ∀ᵐ ω ∂P, 0 < lastVisit (S ω) := by
    have h := S11S2.slit_geometry hγ hw
    rw [← hS.chord.2] at h
    exact (ae_of_ae_map hS.chord.1 h).mono fun ω hω => hω.elim fun _ hy => hy.pos
  have hD : AEMeasurable (fun ω => away (S ω)) P := by
    have h := aem_away hγ hw
    rw [← hS.chord.2] at h
    exact h.comp_aemeasurable hS.chord.1
  -- the chord stays away from its root after the last visit
  have hsmall : Tendsto (fun n : ℕ => P {ω | away (S ω) < ENNReal.ofReal (1 / ((n : ℝ) + 1))}) atTop (𝓝 0) := by
    have h0 : P (⋂ n : ℕ, {ω | away (S ω) < ENNReal.ofReal (1 / ((n : ℝ) + 1))}) = 0 := by
      refine measure_eq_zero_iff_ae_notMem.2 ?_
      filter_upwards [hsim, hT] with ω h1 h2 h3
      have h4 : away (S ω) ≤ ENNReal.ofReal 0 := by
        refine ge_of_tendsto' ((ENNReal.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat) fun n => ?_
        exact (mem_iInter.1 h3 n).le
      rw [ENNReal.ofReal_zero] at h4
      exact absurd (away_pos h1.1 h1.2.1 h1.2.2.1 h1.2.2.2 h2) (not_lt.2 h4)
    rw [← h0]
    refine tendsto_measure_iInter_atTop (fun n => nullMeasurableSet_lt hD aemeasurable_const) (fun n m hnm ω hω => ?_) ⟨0, measure_ne_top _ _⟩
    exact lt_of_lt_of_le hω (ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le (by positivity) (by gcongr)))
  refine ENNReal.tendsto_nhds_zero.2 fun e he => ?_
  have he2 : 0 < e / 2 := ENNReal.half_pos he.ne'
  obtain ⟨n, hn⟩ := (ENNReal.tendsto_nhds_zero.1 hsmall _ he2).exists
  have hm : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have hρ : 0 < δ * (1 / ((n : ℝ) + 1)) / (2 * π) := by have := Real.pi_pos; positivity
  filter_upwards [ENNReal.tendsto_nhds_zero.1 (scale_tendsto hγ hw hS hρ) _ he2, eventually_gt_atTop 0] with N h1 hN
  have := heightLaw_prob hN
  have h2 : (P.prod (heightLaw N)) {q | away (S q.1) < ENNReal.ofReal (1 / ((n : ℝ) + 1))} ≤ e / 2 := by
    have : {q : Ω × ℝ | away (S q.1) < ENNReal.ofReal (1 / ((n : ℝ) + 1))} =
        {ω | away (S ω) < ENNReal.ofReal (1 / ((n : ℝ) + 1))} ×ˢ univ := by ext q; simp
    rw [this, Measure.prod_prod, measure_univ, mul_one]; exact hn
  calc _ ≤ (P.prod (heightLaw N)) ({q | away (S q.1) < ENNReal.ofReal (1 / ((n : ℝ) + 1))} ∪
        {q | δ * (1 / ((n : ℝ) + 1)) / (2 * π) ≤ scaleJ γ w σ (S q.1) (G q.1) q.2}) := by
        refine measure_mono_ae ?_
        filter_upwards [ae_height hN hsim, ae_height hN (ae_pos hγ hw hS)] with q h3 h4 h5
        by_contra h6
        rw [mem_union, not_or] at h6
        have h7 : 0 < scaleJ γ w σ (S q.1) (G q.1) q.2 := by rw [scaleJ_eq]; exact h4 _
        exact absurd h5 (not_le.2 (cut_small h3.1 hm h7 (not_lt.1 h6.1) (not_le.1 h6.2)))
    _ ≤ e / 2 + e / 2 := (measure_union_le _ _).trans (add_le_add h2 h1)
    _ = e := ENNReal.add_halves e

end Sample

end MoT.S11T

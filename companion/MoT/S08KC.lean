import MoT.S08KB
import MoT.S04L5
import MoT.S04L6
import MoT.S08K4A

/-!
# Piece 8k2, part B: the good event of the ambient fields

* `law_mul`: an additive constant multiplies the area by `e^{γ c}`.
* `Fine G`: for the pinned free field `G` and the insertion `-θ log|z|`: the area is good off `0` and finite on bounded sets;
  `ae_fine_plane`, `ae_fine_half` from 3.A2 and 4.L6.
* `ae_infinite`: the plane with the insertion `θ = Q - w/(2γ)` has infinite area. The field agrees outside the unit disk with the cone of
  weight `w` in the first-hit chart (radial part `B_x + d x`, `d = w/(2γ) > 0`), and the cone has infinite area, but finite area in bounded
  sets (4.L5).
* `cone_null`: a fixed null set has no area for the cone.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real

namespace MoT.S08K

open MoT.Anc MoT.S03A2 MoT.S03F1

variable {γ θ : ℝ} {U V : Window}

/-- The insertion. -/
def ins (θ : ℝ) (z : ℂ) : ℝ := -θ * Real.log ‖z‖

theorem ins_loc (θ : ℝ) (U : Window) : LocallyIntegrableOn (ins θ) (points U) :=
  (S04L4.loc_log.smul (-θ)).locallyIntegrableOn _

theorem mem_del {z : ℂ} : z ∈ points deletedPlane ↔ z ≠ 0 := by
  show z ∈ interior ({0}ᶜ : Set ℂ) ↔ _
  rw [isOpen_compl_singleton.interior_eq]; rfl

theorem ins_cont (θ : ℝ) : ContinuousOn (ins θ) {0}ᶜ :=
  continuousOn_const.mul (Real.continuousOn_log.comp continuous_norm.continuousOn fun _ hz => norm_ne_zero_iff.2 hz)

/-- The two windows on which the area is read. -/
inductive Win : Window → Window → (ℂ → ℂ → ℝ) → Measure ℂ → Prop
  | plane : Win ⊤ deletedPlane kerC circ
  | half : Win hWin hWin kerH semi

variable {K : ℂ → ℂ → ℝ} {σ : Measure ℂ}

theorem Win.le (h : Win U V K σ) : V ≤ U := by cases h; exacts [le_top, le_rfl]

theorem Win.flat (h : Win U V K σ) : Flat U K := by cases h; exacts [.plane, .half]

theorem Win.pin (h : Win U V K σ) : IsPin U σ := by cases h; exacts [circ_pin.1, semi_pin.1]

theorem Win.off (h : Win U V K σ) : points V ⊆ {0}ᶜ := by
  cases h
  · exact fun z hz => mem_del.1 hz
  · intro z hz h0
    have h1 : 0 < z.im := hz
    rw [show z = 0 from h0] at h1
    exact lt_irrefl _ h1

/-- The area of `(h, 0, ∞)`: `planeArea` on the plane, `qArea` on the half-plane. -/
def ar (γ : ℝ) (V : Window) (h : Fld U) : Measure ℂ := qArea γ (restrictField V h)

theorem ar_plane (γ : ℝ) (h : PlaneField) : ar γ deletedPlane h = planeArea γ h := rfl

theorem ar_half (γ : ℝ) (h : HField) : ar γ hWin h = qArea γ h := by unfold ar; rw [S08K4.rest_self]

theorem ar_meas (γ : ℝ) (hVU : V ≤ U) : Measurable (ar γ V : Fld U → Measure ℂ) :=
  (area_meas γ V).comp (Lib.N2_3R.measurable_restrictField hVU)

/-- A continuous addition on `V`. -/
theorem ar_add (hVU : V ≤ U) {h : Fld U} (H : AreaGood γ (restrictField V h)) {u : ℂ → ℝ} (hu : LocallyIntegrableOn u (points U))
    (hc : ContinuousOn u (points V)) : AreaGood γ (restrictField V (h + regular U u)) ∧
      ar γ V (h + regular U u) = (ar γ V h).withDensity fun z => ENNReal.ofReal (Real.exp (γ * u z)) := by
  unfold ar
  rw [S03S2.rest_add hVU, S03S2.rest_reg hVU hu]
  exact area_weyl H hc

/-- **An additive constant multiplies the area.** -/
theorem ar_shift (hVU : V ≤ U) {h : Fld U} (H : AreaGood γ (restrictField V h)) (c : ℝ) :
    ar γ V (shift h c) = ENNReal.ofReal (Real.exp (γ * c)) • ar γ V h := by
  rw [shift, (ar_add hVU H (S03S2.loc_cont continuousOn_const) continuousOn_const).2]
  exact withDensity_const _

/-- What holds for almost every pinned free field, with the insertion `-θ log|z|`. -/
structure Fine (γ θ : ℝ) (V : Window) (G : Fld U) : Prop where
  good : AreaGood γ (restrictField V G)
  fin : ∀ r : ℝ, ar γ V (G + regular U (ins θ)) (Metric.ball 0 r) < ⊤

theorem pinned_gauss (h : Win U V K σ) : IsGaussField U (pinKer K σ) (gaussField U (pinKer K σ)) := isGaussField_pin h.flat h.pin

theorem pinned_loc (h : Win U V K σ) : LocGFF V ((gaussField U (pinKer K σ)).map (restrictField V)) :=
  S03S2.loc_rest h.le ((S03S2.fields (γ := 1) ⟨one_pos, one_lt_two⟩).1 U K σ h.flat h.pin)

theorem pinned_bulk (h : Win U V K σ) : ∃ g, pinKer K σ = bulkKer g ∧ Cont2 g (points V) := by
  cases h
  · refine ⟨fun z w => Real.posLog ‖z‖ + Real.posLog ‖w‖, ?_, ?_⟩
    · funext z w; rw [circ_pin.2]; rfl
    · exact ((Real.continuous_posLog.comp (continuous_norm.comp continuous_fst)).add
        (Real.continuous_posLog.comp (continuous_norm.comp continuous_snd))).continuousOn
  · refine ⟨fun z w => -Real.log ‖z - star w‖ + 2 * (Real.posLog ‖z‖ + Real.posLog ‖w‖), ?_, ?_⟩
    · funext z w; rw [semi_pin.2]; unfold kerH bulkKer; ring
    · refine ContinuousOn.add (ContinuousOn.neg (ContinuousOn.log (by fun_prop) fun p hp => ?_)) ?_
      · refine norm_ne_zero_iff.2 fun h0 => ?_
        have h1 : 0 < p.1.im := hp.1
        have h2 : 0 < p.2.im := hp.2
        have h3 := congrArg Complex.im h0
        simp only [Complex.sub_im, Complex.star_def, Complex.conj_im, Complex.zero_im] at h3
        linarith
      · exact (((Real.continuous_posLog.comp (continuous_norm.comp continuous_fst)).add
          (Real.continuous_posLog.comp (continuous_norm.comp continuous_snd))).const_mul 2).continuousOn

theorem measurable_ins (θ : ℝ) (U : Window) : Measurable fun G : Fld U => G + regular U (ins θ) :=
  Lib.N2_3R.measurable_fld_iff.2 fun φ => (Lib.N25_2.measurable_eval φ).add_const _

/-- **The good event for the pinned field**: 3.A2 and 4.L6. -/
theorem ae_fine (h : Win U V K σ) (hγ : γ ∈ Ioo 0 2) (hθ : θ < Q γ) :
    ∀ᵐ G ∂gaussField U (pinKer K σ), Fine γ θ V G := by
  obtain ⟨g, hg, hc⟩ := pinned_bulk h
  have h1 := (null_fixed hγ h.le hc (hg ▸ pinned_gauss h) (hg ▸ pinned_loc h)).1
  rw [← hg] at h1
  have h2 : ∀ᵐ G ∂gaussField U (pinKer K σ), ∀ r : ℝ, ar γ V (G + regular U (ins θ)) (Metric.ball 0 r) < ⊤ := by
    have L := S04L6.insertion hγ hθ
    cases h
    · exact ae_of_ae_map (measurable_ins θ ⊤).aemeasurable L.2.2.2.2.1
    · refine (ae_of_ae_map (measurable_ins θ hWin).aemeasurable L.2.2.2.1).mono fun G hG r => ?_
      rw [ar_half]; exact (hG r).1
  filter_upwards [h1, h2] with G a b using ⟨a.self, b⟩

/-- A fixed null set has no area for the pinned field. -/
theorem pinned_null (h : Win U V K σ) (hγ : γ ∈ Ioo 0 2) {B : Set ℂ} (hB : MeasurableSet B) (h0 : volume B = 0) :
    ∀ᵐ G ∂gaussField U (pinKer K σ), ar γ V G B = 0 := by
  obtain ⟨g, hg, hc⟩ := pinned_bulk h
  have h1 := (null_fixed hγ h.le hc (hg ▸ pinned_gauss h) (hg ▸ pinned_loc h)).2 B hB h0
  rwa [← hg] at h1

/-! ## The cone -/

theorem lat_bulk : latC = bulkKer (fun z w => Real.log (max ‖z‖ ‖w‖)) ∧
    Cont2 (fun z w => Real.log (max ‖z‖ ‖w‖)) (points deletedPlane) :=
  ⟨rfl, ContinuousOn.log (by fun_prop) fun p hp => (lt_max_of_lt_left (norm_pos_iff.2 (mem_del.1 hp.1))).ne'⟩

theorem lat_gauss : IsGaussField ⊤ latC (gaussField ⊤ latC) := by
  unfold gaussField; rw [dite_eq_left S03F3.exists_latC]; exact S03F3.exists_latC.choose_spec

theorem lat_loc : LocGFF deletedPlane ((gaussField ⊤ latC).map (restrictField deletedPlane)) := by
  have h := S03S2.marked_latC.1
  unfold offMarks at h
  rwa [S03S2.range_zero] at h

/-- The radial part of the cone field. -/
def coneRad (γ w : ℝ) (b : TwoSided) (z : ℂ) : ℝ := firstHit 1 (coneDrift γ w) b (Real.log ‖z‖) - Q γ * Real.log ‖z‖

theorem coneRad_loc {b : TwoSided} (hb : S03S2.Good b) (w : ℝ) (U : Window) :
    LocallyIntegrableOn (coneRad γ w b) (points U) ∧ ContinuousOn (coneRad γ w b) (points deletedPlane) :=
  ⟨((S03S2.loc_first hb _ _).sub (S04L4.loc_log.smul (Q γ))).locallyIntegrableOn _,
    (S03S2.rad_cont (S03S2.cont_first hb _ _) _).mono fun _ hz => mem_del.1 hz⟩

theorem cone_field (γ w : ℝ) (p : TwoSided × PlaneField) :
    radField γ (firstHit 1 (coneDrift γ w) p.1) p.2 = p.2 + regular ⊤ (coneRad γ w p.1) := rfl

theorem cone_meas (γ w : ℝ) : AEMeasurable (fun p : TwoSided × PlaneField => radField γ (firstHit 1 (coneDrift γ w) p.1) p.2)
    (fieldSample ⊤ latC) := (S04L4.firstHit_law γ .cylinder _).1

theorem lat_good (hγ : γ ∈ Ioo 0 2) : ∀ᵐ Y ∂gaussField ⊤ latC, AreaGood γ (restrictField deletedPlane Y) := by
  have h := (null_fixed (U := ⊤) hγ le_top lat_bulk.2 (lat_bulk.1 ▸ lat_gauss) (lat_bulk.1 ▸ lat_loc)).1
  rw [← lat_bulk.1] at h
  exact h.mono fun _ h => h.self

/-- **A fixed null set has no area for the cone.** -/
theorem cone_null (hγ : γ ∈ Ioo 0 2) (w : ℝ) {B : Set ℂ} (hB : MeasurableSet B) (h0 : volume B = 0) :
    ∀ᵐ h ∂coneField γ w, planeArea γ h B = 0 := by
  have h1 := (null_fixed (U := ⊤) hγ le_top lat_bulk.2 (lat_bulk.1 ▸ lat_gauss) (lat_bulk.1 ▸ lat_loc)).2 B hB h0
  rw [← lat_bulk.1] at h1
  have hm : MeasurableSet {h : PlaneField | planeArea γ h B = 0} :=
    ((Measure.measurable_coe hB).comp (ar_meas γ le_top)) (measurableSet_singleton 0)
  refine (ae_map_iff (cone_meas γ w) hm).2 ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae S03S2.good_ae, Measure.quasiMeasurePreserving_snd.ae h1,
    Measure.quasiMeasurePreserving_snd.ae (lat_good hγ)] with p hb hn hg
  obtain ⟨c1, c2⟩ := coneRad_loc (γ := γ) hb w ⊤
  show ar γ deletedPlane _ B = 0
  rw [cone_field, (ar_add le_top hg c1 c2).2]
  exact withDensity_absolutelyContinuous _ _ hn

/-! ## Infinite area -/

/-- The outside of the unit disk. -/
def outer : Window := ⟨{z : ℂ | 1 < ‖z‖}, isOpen_lt continuous_const continuous_norm⟩

theorem outer_le : outer ≤ deletedPlane := fun z hz => mem_del.2 fun h => by
  have h1 : 1 < ‖z‖ := hz
  rw [h, norm_zero] at h1; linarith

/-- **The plane with the insertion has infinite area.** -/
theorem ae_infinite (hγ : γ ∈ Ioo 0 2) {w : ℝ} (hw : 0 < w) (hθ : θ = Q γ - w / (2 * γ)) :
    ∀ᵐ G ∂gaussField ⊤ (pinKer kerC circ), planeArea γ (G + regular ⊤ (ins θ)) univ = ⊤ := by
  have hθ' : θ < Q γ := by have := div_pos hw (mul_pos two_pos hγ.1); linarith
  have hP := S04L4.pinned_law .cylinder (Or.inl ⟨rfl, rfl, rfl⟩)
  have hM : MeasurePreserving (Prod.map (S03F3.radPath 1) (id : PlaneField → PlaneField)) (fieldSample ⊤ latC)
      ((S03F3.radLaw 1).prod (gaussField ⊤ latC)) :=
    MeasurePreserving.prod ⟨S03F3.measurable_radPath 1, rfl⟩ (MeasurePreserving.id _)
  have hA : AEMeasurable (fun p : TwoSided × PlaneField => p.2 + S03F3.radFld ⊤ (S03F3.radPath 1 p.1)) (fieldSample ⊤ latC) :=
    hP.1.comp_quasiMeasurePreserving hM.quasiMeasurePreserving
  have hlaw : (fieldSample ⊤ latC).map (fun p => p.2 + S03F3.radFld ⊤ (S03F3.radPath 1 p.1)) = gaussField ⊤ (pinKer kerC circ) := by
    rw [← hP.2, ← hM.map_eq, AEMeasurable.map_map_of_aemeasurable (hM.map_eq ▸ hP.1) hM.measurable.aemeasurable]; rfl
  have hm : MeasurableSet {G : PlaneField | planeArea γ (G + regular ⊤ (ins θ)) univ = ⊤} :=
    ((Measure.measurable_coe MeasurableSet.univ).comp ((ar_meas γ le_top).comp (measurable_ins θ ⊤))) (measurableSet_singleton ⊤)
  have hG := ae_fine .plane hγ hθ'
  have hrad : ∀ᵐ b ∂twoSided, ∀ R : ℕ, IntegrableOn (fun z : ℂ => S03F3.radPath 1 b (Real.log ‖z‖)) (Metric.ball 0 R) := by
    obtain ⟨r, -, h⟩ := S03F3.exists_rad zero_le_one ⊤
    exact (ae_of_ae_map (S03F3.measurable_radPath 1).aemeasurable h).mono fun _ hb => hb.1
  have hgr := (S04L5.two_ends hγ).2 w hw
  rw [← hlaw] at hG ⊢
  refine (ae_map_iff hA hm).2 ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae S03S2.good_ae, Measure.quasiMeasurePreserving_snd.ae (lat_good hγ),
    ae_of_ae_map hA hG, ae_of_ae_map (cone_meas γ w) hgr, Measure.quasiMeasurePreserving_fst.ae hrad] with p hb hY hF hC hr
  set X := S03F3.radPath 1 p.1 with hX
  set C : PlaneField := radField γ (firstHit 1 (coneDrift γ w) p.1) p.2 with hCdef
  set A : PlaneField := p.2 + S03F3.radFld ⊤ X + regular ⊤ (ins θ) with hAdef
  obtain ⟨c1, c2⟩ := coneRad_loc (γ := γ) hb w ⊤
  have gC : AreaGood γ (restrictField deletedPlane C) := (ar_add le_top hY c1 c2).1
  have gA : AreaGood γ (restrictField deletedPlane A) :=
    (ar_add le_top hF.good (ins_loc θ ⊤) ((ins_cont θ).mono fun _ hz => mem_del.1 hz)).1
  -- the two fields agree outside the unit disk
  have hrl : LocallyIntegrableOn (fun z : ℂ => X (Real.log ‖z‖)) (points ⊤) := (S03F3.loc_of_ball hr).locallyIntegrableOn _
  have hO : outer ≤ (⊤ : Window) := le_top
  have e : restrictField outer C = restrictField outer A := by
    rw [hCdef, cone_field, hAdef, S03F3.radFld, S03S2.rest_add hO, S03S2.rest_add hO, S03S2.rest_add hO, S03S2.rest_reg hO c1,
      S03S2.rest_reg hO hrl, S03S2.rest_reg hO (ins_loc θ ⊤), add_assoc,
      ← S03S2.reg_add (hrl.mono_set hO) ((ins_loc θ ⊤).mono_set hO)]
    congr 1
    refine S03S2.reg_congr fun z hz => ?_
    have hz1 : 1 < ‖z‖ := hz
    have hx : 0 ≤ Real.log ‖z‖ := Real.log_nonneg hz1.le
    show firstHit 1 (coneDrift γ w) p.1 (Real.log ‖z‖) - Q γ * Real.log ‖z‖ =
      √1 * ((p.1.1 (Real.log ‖z‖).toNNReal - p.1.1 0) + (p.1.2.1 0 (-Real.log ‖z‖).toNNReal - p.1.2.1 0 0)) + -θ * Real.log ‖z‖
    rw [firstHit, ite_eq_left hx, Real.toNNReal_of_nonpos (neg_nonpos.2 hx), hb.1, hθ, coneDrift]
    ring
  have e1 : (planeArea γ C).restrict (points outer) = (planeArea γ A).restrict (points outer) := by
    have a1 := (area_loc outer_le gC).2
    have a2 := (area_loc outer_le gA).2
    rw [S03S2.rest_rest outer_le le_top] at a1 a2
    exact a1.symm.trans ((congrArg (qArea γ) e).trans a2)
  -- the cone has infinite area outside the unit disk
  have h1 : planeArea γ C univ = ⊤ :=
    top_unique (le_of_tendsto' hC.top fun x => measure_mono (subset_univ _))
  have h2 : planeArea γ C (points outer) = ⊤ := by
    by_contra h3
    have h4 : planeArea γ C univ ≤ planeArea γ C (points outer) + planeArea γ C (Metric.ball 0 2) := by
      refine (measure_mono fun z _ => ?_).trans (measure_union_le _ _)
      rcases lt_or_ge 1 ‖z‖ with h | h
      · exact Or.inl h
      · exact Or.inr (mem_ball_zero_iff.2 (by linarith))
    exact (h4.trans_lt (ENNReal.add_lt_top.2 ⟨lt_top_iff_ne_top.2 h3, hC.fin 2⟩)).ne h1
  have h3 := congrArg (fun m : Measure ℂ => m univ) e1
  simp only [Measure.restrict_apply_univ] at h3
  exact top_unique ((h2.symm.trans h3).le.trans (measure_mono (subset_univ _)))

end MoT.S08K

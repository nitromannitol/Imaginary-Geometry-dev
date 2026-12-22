import IGBlueprint.Lib.N29_8FinCoup
import IGBlueprint.Lib.StrongMarkovConcat
import IGBlueprint.Lib.N15_6

/-!
# Node 29.8: the observed path is the graph path of its field

`hcurve`: the curve of a half path run to infinity. `hcurve_eq`: a path which collapses onto a stage without
constancy has the curve of the stage. `Fib.graph`: the graph identity for one lens.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real unitInterval

namespace IGBlueprint.Lib.N29_8Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_4Fin

/-- The curve of a half path, run to infinity. -/
def hcurve (X : HalfPath) : Curve :=
  Curve.ofFun fun u => if u < 1 then pt (X.η (u / (1 - u)).toNNReal) else pole

variable {X : HalfPath} {Y : Stage}

/-- The change of time. -/
def chg (X : HalfPath) (u : ℝ) : ℝ :=
  if u < 1 then (X.cap (u / (1 - u)).toNNReal : ℝ) / (1 + X.cap (u / (1 - u)).toNNReal) else 1

theorem chg_lt {u : ℝ} (hu : u < 1) : chg X u < 1 ∧ 0 ≤ chg X u ∧
    (chg X u / (1 - chg X u)).toNNReal = X.cap (u / (1 - u)).toNNReal := by
  set c := X.cap (u / (1 - u)).toNNReal with hc
  have h0 : (0 : ℝ) ≤ c := c.2
  have e : chg X u = (c : ℝ) / (1 + c) := by unfold chg; rw [ite_eq_left hu]
  have h1 : (0 : ℝ) < 1 + c := by linarith
  refine ⟨by rw [e, div_lt_one h1]; linarith, by rw [e]; positivity, ?_⟩
  have h2 : chg X u / (1 - chg X u) = c := by rw [e]; field_simp; ring
  rw [h2, Real.toNNReal_coe]

theorem chg_mono (ha : X.valid) : MonotoneOn (chg X) I := by
  intro u hu v hv huv
  rcases hv.2.lt_or_eq with h1 | h1
  · have h2 := huv.trans_lt h1
    have h3 : X.cap (u / (1 - u)).toNNReal ≤ X.cap (v / (1 - v)).toNNReal := by
      refine cap_mono ha (Real.toNNReal_le_toNNReal ?_)
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith [hu.1]
    have h4 : ((X.cap (u / (1 - u)).toNNReal : ℝ≥0) : ℝ) ≤ X.cap (v / (1 - v)).toNNReal := by exact_mod_cast h3
    unfold chg; rw [ite_eq_left h1, ite_eq_left h2]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  · have : chg X v = 1 := by unfold chg; rw [ite_eq_right (by linarith)]
    rw [this]
    rcases hu.2.lt_or_eq with h2 | h2
    · exact (chg_lt h2).1.le
    · unfold chg; rw [ite_eq_right (by linarith)]

theorem time_tendsto : Tendsto (fun u : ℝ => (u / (1 - u)).toNNReal) (𝓝[<] 1) atTop := by
  refine tendsto_real_toNNReal_atTop.comp ?_
  have h1 : Tendsto (fun u : ℝ => (1 - u)⁻¹) (𝓝[<] 1) atTop := by
    refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · have : Tendsto (fun u : ℝ => 1 - u) (𝓝 1) (𝓝 (1 - 1)) := (continuous_const.sub continuous_id).tendsto _
      rw [sub_self] at this; exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u hu using sub_pos.2 (show u < 1 from hu)
  have h2 := tendsto_atTop_add_const_right _ (-1 : ℝ) h1
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  have : 1 - u ≠ 0 := (sub_pos.2 (show u < 1 from hu)).ne'
  field_simp; ring

theorem time_cont {u : ℝ} (hu : u < 1) : ContinuousAt (fun u : ℝ => (u / (1 - u)).toNNReal) u :=
  continuous_real_toNNReal.continuousAt.comp (f := fun u : ℝ => u / (1 - u))
    (continuousAt_id.div (continuousAt_const.sub continuousAt_id) (sub_pos.2 hu).ne')

theorem chg_cont (ha : X.valid) (ht : Tendsto X.cap atTop atTop) : ContinuousOn (chg X) I := by
  intro u hu
  rcases hu.2.lt_or_eq with h1 | h1
  · have h2 : ContinuousAt (fun u : ℝ => ((X.cap (u / (1 - u)).toNNReal : ℝ≥0) : ℝ)) u :=
      NNReal.continuous_coe.continuousAt.comp ((cap_cont ha).continuousAt.comp (time_cont h1))
    have h3 := h2.div (continuousAt_const.add h2) (by positivity : (1 : ℝ) + X.cap (u / (1 - u)).toNNReal ≠ 0)
    refine (h3.congr ?_).continuousWithinAt
    filter_upwards [Iio_mem_nhds h1] with v hv
    unfold chg; rw [ite_eq_left (show v < 1 from hv)]; rfl
  · rw [h1]
    have h2 : Tendsto (chg X) (𝓝[<] 1) (𝓝 1) := by
      have h3 : Tendsto (fun u : ℝ => ((X.cap (u / (1 - u)).toNNReal : ℝ≥0) : ℝ)) (𝓝[<] 1) atTop :=
        NNReal.tendsto_coe_atTop.2 (ht.comp time_tendsto)
      have h4 : Tendsto (fun c : ℝ => 1 - (1 + c)⁻¹) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ _ tendsto_id))
      rw [sub_zero] at h4
      refine (h4.comp h3).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with v hv
      have h0 : (0 : ℝ) ≤ X.cap (v / (1 - v)).toNNReal := NNReal.coe_nonneg _
      have h5 : (1 : ℝ) + X.cap (v / (1 - v)).toNNReal ≠ 0 := by positivity
      show 1 - (1 + (X.cap (v / (1 - v)).toNNReal : ℝ))⁻¹ = chg X v
      unfold chg; rw [ite_eq_left (show v < 1 from hv)]; field_simp; ring
    have h6 : chg X 1 = 1 := by unfold chg; rw [ite_eq_right (lt_irrefl _)]
    unfold ContinuousWithinAt
    rw [h6]
    have h7 : ContinuousWithinAt (chg X) (Iio 1) 1 := by unfold ContinuousWithinAt; rw [h6]; exact h2
    have hsub : I ⊆ insert (1 : ℝ) (Iio 1) := fun v hv => by
      rcases hv.2.lt_or_eq with h | h
      · exact mem_insert_of_mem _ h
      · exact h ▸ mem_insert _ _
    have h8 := (continuousWithinAt_insert_self.2 h7).mono hsub
    unfold ContinuousWithinAt at h8; rwa [h6] at h8

/-- The curve of a stage is continuous in its time. -/
theorem fromTime_cont (hY : Y.generated) (hl : Y.life = ⊤) : ContinuousOn Y.fromTime I := by
  have hc : Continuous Y.η := by
    rw [← continuousOn_univ]
    exact hY.1.2.1.mono fun t _ => by show (t : ℝ≥0∞) ≤ Y.life; rw [hl]; exact le_top
  have hi := hY.2.2.2 hl
  have he : ∀ u : ℝ, u < 1 → Y.fromTime u = pt (Y.η (u / (1 - u)).toNNReal) := fun u hu => ite_eq_left hu
  have h1 : Y.fromTime 1 = pole := by unfold Stage.fromTime Stage.endPoint; rw [ite_eq_right (lt_irrefl _), ite_eq_left hl]
  intro u hu
  rcases hu.2.lt_or_eq with h | h
  · have h2 : ContinuousAt (fun u : ℝ => pt (Y.η (u / (1 - u)).toNNReal)) u :=
      OnePoint.continuous_coe.continuousAt.comp (hc.continuousAt.comp (time_cont h))
    refine (h2.congr ?_).continuousWithinAt
    filter_upwards [Iio_mem_nhds h] with v hv using (he v hv).symm
  · rw [h]
    have h2 : ContinuousWithinAt Y.fromTime (Iio 1) 1 := by
      unfold ContinuousWithinAt; rw [h1]
      refine (hi.comp time_tendsto).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with v hv using (he v hv).symm
    refine (continuousWithinAt_insert_self.2 h2).mono fun v hv => ?_
    rcases hv.2.lt_or_eq with h | h
    · exact mem_insert_of_mem _ h
    · exact h ▸ mem_insert _ _

/-- **An injective path which collapses onto a stage has the curve of the stage.** -/
theorem hcurve_eq (ha : X.valid) (hi : Function.Injective X.η) (hc : X.collapse Y) (hY : Y.generated) :
    hcurve X = Y.path := by
  obtain ⟨hl, ht, -, he⟩ := hc
  have hact : ∀ t, X.active t := fun t ⟨u, v, h1, h2, h3⟩ => (cap_strict ha hi (h1.trans h2)).ne h3
  have e : (fun u : ℝ => if u < 1 then pt (X.η (u / (1 - u)).toNNReal) else pole) = Y.fromTime ∘ chg X := by
    funext u
    by_cases hu : u < 1
    · obtain ⟨h1, -, h3⟩ := chg_lt (X := X) hu
      show ite _ _ _ = Y.fromTime (chg X u)
      unfold Stage.fromTime
      rw [ite_eq_left hu, ite_eq_left h1, h3, he _ (hact _)]
    · show ite _ _ _ = Y.fromTime (chg X u)
      have : chg X u = 1 := by unfold chg; rw [ite_eq_right hu]
      unfold Stage.fromTime Stage.endPoint
      rw [ite_eq_right hu, this, ite_eq_right (lt_irrefl _), ite_eq_left hl]
  unfold hcurve
  rw [e]
  refine StrongMarkov.ofFun_comp' (fromTime_cont hY hl) (fun u hu => ?_) (chg_cont ha ht) (chg_mono ha) ?_ ?_
  · rcases hu.2.lt_or_eq with h | h
    · exact ⟨(chg_lt h).2.1, (chg_lt h).1.le⟩
    · unfold chg; rw [ite_eq_right (by linarith)]; exact ⟨zero_le_one, le_rfl⟩
  · unfold chg; simp [cap_zero ha]
  · unfold chg; rw [ite_eq_right (lt_irrefl _)]

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {J : ℚ → MeasurableSpace Ω}
  {T : Ω → Set ℝ} {Z : Ω → ℝ → ℂ} {f : Ω → HField} {q : ℝ} {w : Word} {W : Ω → ℝ≥0 → ℝ} {M : ℚ → Ω → HField}

/-- **The graph identity for one lens.** -/
theorem Fib.graph [IsProbabilityMeasure P] (h : Fib P J T Z f q w (bR q w) W M) (hw : w.legal) (hq : 0 < q)
    (hh : GFF P f (w.mean q)) : ∀ᵐ ω ∂P, hcurve (pth T Z ω) = graphPath q w (f ω) := by
  obtain ⟨Y, hY, hc⟩ := h.stage hw hq hh
  have h1 := (N15_6.fieldGraph_graphPath hq hw.1).2
  have h2 : ∀ᵐ y ∂coupled q w, graphPath q w y.2 = y.1.path :=
    ae_of_ae_map (N37_3.aemeasurable_pathPair hq hw.1) h1
  rw [← hY.2] at h2
  filter_upwards [ae_of_ae_map hY.1 h2, hc] with ω h3 h4
  rw [hcurve_eq (h.val ω) (pth_inj h.obs ω) h4.1 h4.2]
  exact h3.symm

end IGBlueprint.Lib.N29_8Fin

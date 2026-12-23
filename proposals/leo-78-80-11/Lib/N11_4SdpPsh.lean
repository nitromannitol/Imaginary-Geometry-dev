import IGBlueprint.Lib.N11_4SdpBox

/-!
# Node 11.4, the departure of a walk at a boxed end: the measure part

`push_found`: the data of the departure in the strip from the kernels of the records in the coordinates of the box. The exterior kernel is
set to zero where there is no front.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N11_4Sdp

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Ext
open IGBlueprint.Lib.N11_4Rdp
open IGBlueprint.Lib.N11_4ProtectedStroke (meas_zoom zoom_cancel_neg zoom_neg_cancel)

/-- The part before the crossing, back in the strip. -/
def bkO (e : End) (h : ℝ) (u : OutsideAux) : Curve := zoomEnd e (-h) u.1.rev

/-- A pair of the strip as a record of the box. -/
def lft (e : End) (h : ℝ) (u : Curve × Curve) : BoxRecord := (zoomEnd e h u.1, ((zoomEnd e h u.2).rev, default))

theorem meas_bkO (e : End) (h : ℝ) : Measurable (bkO e h) := (meas_zoom e (-h)).comp (measurable_curveRev.comp measurable_fst)
theorem meas_lft (e : End) (h : ℝ) : Measurable (lft e h) :=
  ((meas_zoom e h).comp measurable_fst).prodMk ((measurable_curveRev.comp ((meas_zoom e h).comp measurable_snd)).prodMk measurable_const)

theorem lft_unz {e : End} {h : ℝ} {r : BoxRecord} (hr : r.2.2 = default) : lft e h (unz e h r) = r := by
  obtain ⟨a, b, c⟩ := r
  change c = default at hr
  subst hr
  show (zoomEnd e h (zoomEnd e (-h) a), ((zoomEnd e h (zoomEnd e (-h) b.rev)).rev, _)) = _
  rw [zoom_neg_cancel, zoom_neg_cancel, N14_1.rev_rev_curve]

/-- What is asked of the kernels at one view. -/
structure FactsAt (κ : Kernel View BoxRecord) (ν : Kernel Key BoxRecord) (key : View → Key) (β₀ : Measure Curve) (M₀ : ℝ) (v : View) : Prop where
  near : Near (2 * M₀) (κ v) (ν (key v))
  up : (ν (key v)).map Prod.fst ≤ ENNReal.ofReal (Real.exp M₀) • β₀
  adm : ∀ᵐ u ∂ν (key v), u.2.2 = default

/-- The outcome for the strip. -/
structure Pushed (e : End) (h : ℝ) (κ : Kernel View BoxRecord) (ν : Kernel Key BoxRecord) (key : View → Key) (β₀ : Measure Curve) (M₀ : ℝ)
    (T : Set View) (Q : DepData) : Prop where
  bdd : ∀ z, |Q.g z| ≤ 3 * M₀
  mass : ∀ z, Q.E z univ ≤ 1
  set : Q.T = T
  law : ∀ v, (κ v ≠ 0 → FactsAt κ ν key β₀ M₀ v) → (κ v).map (unz e h) = weight (Q.ref v) fun u => Real.exp (Q.g (v, u))
  low : ∀ v, FactsAt κ ν key β₀ M₀ v → ∀ c : ℝ, 0 < c → ENNReal.ofReal c • β₀ ≤ (ν (key v)).map Prod.fst →
    ∀ᵐ q ∂Q.β v.1, c * Real.exp (-M₀) ≤ (Q.E (v, q)).real univ
  near : ∀ v v', key v' = key v → (κ v ≠ 0 ↔ κ v' ≠ 0) → (κ v ≠ 0 → FactsAt κ ν key β₀ M₀ v) → (κ v' ≠ 0 → FactsAt κ ν key β₀ M₀ v') →
    ∀ ε : ℝ, (κ v ≠ 0 → Near ε (κ v) (κ v')) →
      Q.β v.1 = Q.β v'.1 ∧ (∀ q, Q.E (v, q) = Q.E (v', q)) ∧ ∀ᵐ u ∂Q.ref v, |Q.g (v, u) - Q.g (v', u)| ≤ ε

theorem push_found (e : End) (h : ℝ) (κ : Kernel View BoxRecord) [IsFiniteKernel κ] (ν : Kernel Key BoxRecord) [IsFiniteKernel ν]
    {key : View → Key} (mk : Measurable key) (β₀ : Measure Curve) [IsFiniteMeasure β₀] {M₀ : ℝ} (hM : 0 < M₀) {T : Set View}
    (mT : MeasurableSet T) : ∃ Q, Pushed e h κ ν key β₀ M₀ T Q := by
  obtain ⟨E, g, fE, E1, mg, bg, hE⟩ := dep_pack κ ν mk β₀ hM.le
  have mz := meas_zoom e h
  have mz' := meas_zoom e (-h)
  have mS : MeasurableSet {q : View × Curve | κ q.1 univ ≠ 0} :=
    ((κ.measurable_coe MeasurableSet.univ).comp measurable_fst) (measurableSet_singleton 0).compl
  have mq : Measurable fun q : View × Curve => (key q.1, zoomEnd e h q.2) := (mk.comp measurable_fst).prodMk (mz.comp measurable_snd)
  have liv : ∀ v, κ v ≠ 0 ↔ κ v univ ≠ 0 := fun v => (Measure.measure_univ_ne_zero).symm
  let E₁ : Kernel (View × Curve) Curve := (cutK (E.comap _ mq) mS).map (bkO e h)
  have E₁in : ∀ v q, κ v ≠ 0 → E₁ (v, q) = (E (key v, zoomEnd e h q)).map (bkO e h) := fun v q hv => by
    show (Kernel.map _ _) _ = _
    rw [Kernel.map_apply _ (meas_bkO e h), cutK_in _ mS (show (v, q) ∈ {q : View × Curve | κ q.1 univ ≠ 0} from (liv v).1 hv)]
    rfl
  have E₁out : ∀ v q, κ v = 0 → E₁ (v, q) = 0 := fun v q hv => by
    show (Kernel.map _ _) _ = _
    rw [Kernel.map_apply _ (meas_bkO e h), cutK_out _ mS (show (v, q) ∉ {q : View × Curve | κ q.1 univ ≠ 0} from fun h => h (by rw [hv]; rfl)),
      Measure.map_zero]
  let Q : DepData := ⟨Kernel.const _ (β₀.map (zoomEnd e (-h))), E₁, fun q => g (q.1, lft e h q.2), T, inferInstance, inferInstance,
    mg.comp (measurable_fst.prodMk ((meas_lft e h).comp measurable_snd)), mT⟩
  -- the reference law
  have refin : ∀ v, κ v ≠ 0 → Q.ref v = (β₀ ⊗ₘ E.comap (Prod.mk (key v)) measurable_prodMk_left).map (unz e h) := fun v hv => by
    show β₀.map (zoomEnd e (-h)) ⊗ₘ E₁.comap (Prod.mk v) measurable_prodMk_left = _
    refine prod_push β₀ _ _ mz' (meas_bkO e h) fun q => ?_
    rw [Kernel.comap_apply, Kernel.comap_apply, E₁in v _ hv, zoom_neg_cancel]
  have refout : ∀ v, κ v = 0 → Q.ref v = 0 := fun v hv => by
    show β₀.map (zoomEnd e (-h)) ⊗ₘ E₁.comap (Prod.mk v) measurable_prodMk_left = _
    have h0 : E₁.comap (Prod.mk v) measurable_prodMk_left = 0 := Kernel.ext fun q => by rw [Kernel.comap_apply, E₁out v q hv]; rfl
    rw [h0, Measure.compProd_zero_right]
  have def0 : ∀ v, FactsAt κ ν key β₀ M₀ v → ∀ᵐ r ∂β₀ ⊗ₘ E.comap (Prod.mk (key v)) measurable_prodMk_left, r.2.2 = default := fun v F => by
    have h1 := F.adm
    rw [(hE v F.up F.near).1] at h1
    exact (Measure.ae_ennreal_smul_measure_iff (ex_ne M₀)).1 h1
  refine ⟨Q, fun z => bg _, fun z => ?_, rfl, fun v hF => ?_, fun v F c hc hl => ?_, fun v v' hk hiff hF hF' ε hn => ?_⟩
  · by_cases hv : κ z.1 = 0
    · show E₁ (z.1, z.2) univ ≤ 1
      rw [E₁out _ _ hv]; exact zero_le
    · show E₁ (z.1, z.2) univ ≤ 1
      rw [E₁in _ _ hv, Measure.map_apply (meas_bkO e h) MeasurableSet.univ, preimage_univ]
      exact E1 _
  · by_cases hv : κ v = 0
    · rw [hv, refout v hv, Measure.map_zero]
      unfold weight; rw [withDensity_zero_left]
    · have F := hF hv
      obtain ⟨-, h2, -⟩ := hE v F.up F.near
      have mG : Measurable fun u : Curve × Curve => Real.exp (Q.g (v, u)) := Real.measurable_exp.comp (Q.meas.comp measurable_prodMk_left)
      rw [refin v hv, weight_map _ (meas_unz e h) mG]
      conv_lhs => rw [h2]
      refine congrArg (Measure.map (unz e h)) (withDensity_congr_ae ((def0 v F).mono fun r hr => ?_))
      show ENNReal.ofReal (Real.exp (g (v, r))) = ENNReal.ofReal (Real.exp (g (v, lft e h (unz e h r))))
      rw [lft_unz hr]
  · obtain ⟨-, -, h3, -⟩ := hE v F.up F.near
    by_cases hv : κ v = 0
    · have h4 : ν (key v) = 0 := by
        have := F.near.2
        rw [hv, smul_zero] at this
        exact Measure.nonpos_iff_eq_zero'.1 this
      rw [h4, Measure.map_zero] at hl
      have h5 : β₀ = 0 := by
        have := Measure.nonpos_iff_eq_zero'.1 hl
        have h6 := congrArg (fun m : Measure Curve => m univ) this
        simp only [Measure.smul_apply, smul_eq_mul, Measure.coe_zero, Pi.zero_apply] at h6
        exact Measure.measure_univ_eq_zero.1 ((mul_eq_zero.1 h6).resolve_left (ENNReal.ofReal_pos.2 hc).ne')
      show ∀ᵐ q ∂β₀.map (zoomEnd e (-h)), _
      rw [h5, Measure.map_zero]
      exact ae_zero ▸ trivial
    · show ∀ᵐ q ∂β₀.map (zoomEnd e (-h)), _
      have ms : MeasurableSet {q : Curve | c * Real.exp (-M₀) ≤ (Q.E (v, q)).real univ} :=
        measurableSet_le measurable_const ((Q.E.measurable_coe MeasurableSet.univ).comp measurable_prodMk_left).ennreal_toReal
      refine (ae_map_iff mz'.aemeasurable ms).2 ((h3 c hl).mono fun q hq => ?_)
      show c * Real.exp (-M₀) ≤ (E₁ (v, zoomEnd e (-h) q)).real univ
      rw [E₁in _ _ hv, zoom_neg_cancel, measureReal_def, Measure.map_apply (meas_bkO e h) MeasurableSet.univ, preimage_univ]
      exact hq
  · refine ⟨rfl, fun q => ?_, ?_⟩
    · show E₁ (v, q) = E₁ (v', q)
      by_cases hv : κ v = 0
      · rw [E₁out _ _ hv, E₁out _ _ (not_not.1 fun h => hiff.2 h hv)]
      · rw [E₁in _ _ hv, E₁in _ _ (hiff.1 hv), hk]
    · by_cases hv : κ v = 0
      · rw [refout v hv]
        exact ae_zero ▸ trivial
      · have F := hF hv
        obtain ⟨-, -, -, h4⟩ := hE v F.up F.near
        have h5 := h4 v' hk (hF' (hiff.1 hv)).near ε (hn hv)
        have mv : Measurable fun u : Curve × Curve => Q.g (v, u) := Q.meas.comp measurable_prodMk_left
        have mv' : Measurable fun u : Curve × Curve => Q.g (v', u) := Q.meas.comp measurable_prodMk_left
        rw [refin v hv]
        refine (ae_map_iff (meas_unz e h).aemeasurable (measurableSet_le (mv.sub mv').abs measurable_const)).2 ?_
        filter_upwards [h5, def0 v F] with r h6 h7
        show |g (v, lft e h (unz e h r)) - g (v', lft e h (unz e h r))| ≤ ε
        rw [lft_unz h7]; exact h6

end IGBlueprint.Lib.N11_4Sdp

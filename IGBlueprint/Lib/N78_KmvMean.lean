import IGBlueprint.Lib.N78_KmvStg
import IGBlueprint.Lib.N7_3FinStop
import IGBlueprint.Lib.N4_5I

/-!
# Node 78.1, the named mean on one stage

For a stage `a` of a legal word without end, the means converge at the closing times (`meanConv`). For the stage stopped
at `T` the Borel mean `meanObs` is, on the part swallowed up to `T`, the mean of the whole stage (`obs_closed`), and on the
rest the mean of the stage at the time `T` (`obs_open`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N78_Kmv

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N18_1Fin IGBlueprint.Lib.N4_5ClosingMean
open IGBlueprint.Lib.N4_5MeanObserve IGBlueprint.Lib.N4_5MeanObserveCorrect IGBlueprint.Lib.N4_5CompactMeanLimit
open IGBlueprint.Lib.N4_5J IGBlueprint.Lib.N4_5L IGBlueprint.Lib.N4_5ZE
open IGBlueprint.Lib.N4_5K (offTr)
open IGBlueprint.Lib.N7_3Fin (Facts)

local notation "QH" => QuantumZipper.H

variable {k : ℝ} {w : Word} {a : Stage} {T : ℝ≥0}

/-- The driver on the real line. -/
abbrev drv (a : Stage) : ℝ → ℝ := fun s => a.W s.toNNReal

theorem cont_drv (hF : Facts w a) : Continuous (drv a) := hF.frozen.1.comp continuous_real_toNNReal

theorem fine_of (hF : Facts w a) (hl : a.life = ⊤) : Fine w a := ⟨hF.frozen, hF.gen, hF.zero, hF.trans, hl⟩

/-! ### The whole stage -/

/-- Every point off the path of an endless stage of a legal word is in an eligible pocket. -/
theorem exists_pocket (hF : Facts w a) (hl : a.life = ⊤) (hw : w.legal) {z : ℂ} (hz : z ∈ offTr a.path) :
    ∃ p : Pocket, p.eligible w a.path ∧ z ∈ points p.dom := by
  have hc := N4_5I.path_good hF.gen hF.simple hl
  obtain ⟨p, hp, he⟩ := N4_5H.all_pocket hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2
    (A := connectedComponentIn (H \ a.path.finiteTrace) z) ⟨z, hz, rfl⟩
  exact ⟨p, ⟨hp, Or.inr (Or.inl hw)⟩, he ▸ mem_connectedComponentIn hz⟩

theorem frozen_of (hF : Facts w a) (hl : a.life = ⊤) {p : Pocket} (hp : p.eligible w a.path) : N4_5ZL.Frozen k w a p :=
  N4_5ZL.frozen_eligible k w hF.gen hF.frozen hF.simple hF.zero hF.trans (fun _ => hl) hp

/-- **The means converge at the closing times.** -/
theorem meanConv (hF : Facts w a) (hl : a.life = ⊤) (hw : w.legal) : MeanConv k w a := by
  intro z hz
  obtain ⟨p, hp, hzp⟩ := exists_pocket hF hl hw hz
  have hFr := frozen_of (k := k) hF hl hp
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (p.dom.isOpen.mem_nhds hzp)
  obtain ⟨u, -, hconv⟩ := hFr.2.2
  have h := N4_5ZM.tendstoUniformlyOn_chart hp.1 hconv (isCompact_closedBall z r) hsub
  refine ⟨r, fun x => u ((pc p).1 x) + chi k * p.arg ((pc p).1 x), hr, ?_⟩
  unfold toClose
  rw [closing_eq hF.gen hF.simple (fun _ => hl) hp hFr hzp]
  exact h.mono Metric.ball_subset_closedBall

/-- The Borel mean of the whole stage has the boundary values of every pocket. -/
theorem pointMean_obs (hF : Facts w a) (hl : a.life = ⊤) {p : Pocket} (hp : p.eligible w a.path) :
    PointMean k w p fun z => meanObs k w (z, a) :=
  (meanObs_spec hF.gen hF.frozen hF.simple hF.trans (fun _ => hl) fun _ h => frozen_of hF hl h).2 p hp

/-! ### The Borel mean as a limit, with any lifetime -/

/-- The Borel mean is the limit of the means at the closing time. -/
theorem obs_lim (hF : Facts w a) {z : ℂ} (hz : z ∈ offTr a.path) (h0 : 0 < closing a z) {v : ℝ}
    (hv : Tendsto (fun s : ℝ≥0 => N4_5W.stageMean k w a s z) (toClose a z) (𝓝 v)) : meanObs k w (z, a) = v := by
  have hstep : ∀ n, meanStep k w n (z, a) = N4_5W.stageMean k w a (approach (closing a z) n) z := fun n => by
    have hlt := approach_lt h0 n
    have hl := hlt.trans_le (min_le_left _ _)
    have hm := mark_order hF.trans hl
    rw [meanStep_eq, closeObs_eq hF.frozen.1 hz.1]
    exact stageMeanObs_eq hF.frozen.1 hl ⟨hz.1, fun h => Set.disjoint_left.1
      (disjoint_hull hF.gen isPreconnected_singleton (singleton_subset_iff.2 hz) (mem_singleton z) hlt) (mem_singleton z) h⟩
      hm.1 hm.2
  have h := hv.comp (approach_tendsto h0)
  unfold meanObs
  rw [show (fun n => meanStep k w n (z, a)) = (fun s : ℝ≥0 => N4_5W.stageMean k w a s z) ∘ approach (closing a z) from
    funext hstep]
  exact h.limsup_eq

/-! ### The stopped stage -/

theorem drv_stop (a : Stage) (T : ℝ≥0) {s : ℝ≥0} (hs : s ≤ T) : EqOn (drv (RootData.stopped a T)) (drv a) (Icc 0 s) := fun r hr => by
  show a.W (min T r.toNNReal) = a.W r.toNNReal
  rw [min_eq_right ((Real.toNNReal_le_iff_le_coe.2 hr.2).trans hs)]

/-- The means of the stopped stage are those of the stage. -/
theorem stageMean_stop (a : Stage) {s : ℝ≥0} (hs : s ≤ T) (z : ℂ) :
    N4_5W.stageMean k w (RootData.stopped a T) s z = N4_5W.stageMean k w a s z := by
  have e : N2_2Integrand.uExt k w (fun _ : Unit => RootData.stopped a T) () s = N2_2Integrand.uExt k w (fun _ : Unit => a) () s := by
    unfold N2_2Integrand.uExt N2_2Integrand.drvL N2_2Integrand.drvR N2_2Integrand.drvW RootData.stopped Drive.stopW Drive.left Drive.right
    simp only [Function.comp, min_eq_right hs]
  unfold N4_5W.stageMean
  rw [e]
  exact InteractingSLE.Restart.StoppedK2.couplingMean_congr_Icc s.coe_nonneg (drv_stop a T hs) _ _ _

theorem hull_stop (hF : Facts w a) {s : ℝ≥0} (hs : s ≤ T) :
    QuantumZipper.fwdHull (drv (RootData.stopped a T)) s = QuantumZipper.fwdHull (drv a) s := by
  refine InteractingSLE.YuanCorollary13.fwdHull_eq_of_eqOn_Icc ?_ (cont_drv hF) s.coe_nonneg (drv_stop a T hs)
  exact (hF.frozen.1.comp (continuous_const.min continuous_id)).comp continuous_real_toNNReal

theorem trace_stop (hF : Facts w a) (hT : (T : ℝ≥0∞) < a.life) :
    (offTr (RootData.stopped a T).path : Set ℂ) = offAt a T := by
  have hc := N4_3Start.eta_continuous hF.gen
  have hg := (stop_facts hF hT).gen
  have e : (RootData.stopped a T).path.finiteTrace = a.track T := by
    ext z
    constructor
    · intro hz
      obtain ⟨t, -, ht⟩ := exists_time hg (q := pt z) hz (OnePoint.coe_ne_infty z)
      exact ⟨min T t, ⟨bot_le, min_le_left _ _⟩, OnePoint.coe_injective ht⟩
    · rintro ⟨t, ht, rfl⟩
      have h := N4_5Q.mem_finiteTrace hg t
      have h1 : (RootData.stopped a T).η t = a.η t := by
        show a.η (min T t) = _
        rw [min_eq_right ht.2]
      rwa [h1] at h
  rw [N4_5ZP.offAt_eq, ENNReal.toNNReal_coe, ← e]
  rfl

/-- The closing times of the stopped stage. -/
theorem closing_stop (hF : Facts w a) {z : ℂ} (hz : z ∈ QH) :
    closing (RootData.stopped a T) z = min (T : ℝ≥0∞) (QuantumZipper.swallowTime (drv a) z) := by
  have key : ∀ s : ℝ≥0, s ≤ T → (QuantumZipper.swallowTime (drv (RootData.stopped a T)) z ≤ s ↔
      QuantumZipper.swallowTime (drv a) z ≤ s) := fun s hs => by
    have h : z ∈ QuantumZipper.fwdHull (drv (RootData.stopped a T)) s ↔ z ∈ QuantumZipper.fwdHull (drv a) s := by
      rw [hull_stop hF hs]
    have e : ∀ W, (z ∈ QuantumZipper.fwdHull W s ↔ QuantumZipper.swallowTime W z ≤ s) := fun W => by
      show z ∈ QH ∧ _ ≤ ENNReal.ofReal (s : ℝ) ↔ _
      rw [ENNReal.ofReal_coe_nnreal]
      exact and_iff_right hz
    rwa [e, e] at h
  show min (T : ℝ≥0∞) (QuantumZipper.swallowTime (drv (RootData.stopped a T)) z) = _
  refine le_antisymm (ENNReal.le_of_forall_nnreal_lt fun s hs => ?_) (ENNReal.le_of_forall_nnreal_lt fun s hs => ?_)
  · have h := lt_min_iff.1 hs
    exact le_min h.1.le (not_le.1 fun h' => absurd ((key s (ENNReal.coe_le_coe.1 h.1.le)).2 h') (not_le.2 h.2)).le
  · have h := lt_min_iff.1 hs
    exact le_min h.1.le (not_le.1 fun h' => absurd ((key s (ENNReal.coe_le_coe.1 h.1.le)).1 h') (not_le.2 h.2)).le

/-- A point swallowed up to `T` and off the path up to `T` is off the whole path. -/
theorem off_of_swallowed (hF : Facts w a) (hl : a.life = ⊤) {z : ℂ} (hz : z ∈ offAt a T)
    (hzK : z ∈ QuantumZipper.fwdHull (drv a) T) : z ∈ offTr a.path := by
  refine ⟨hz.1, fun h => ?_⟩
  obtain ⟨t, -, ht⟩ := exists_time hF.gen (q := pt z) h (OnePoint.coe_ne_infty z)
  obtain ⟨C, -, hC, -, hzC⟩ := N4_5ZP.geo_comp hF.gen hF.frozen.1 hF.zero (t := T) (u := t) (by rw [hl]; exact ENNReal.coe_lt_top)
    (by rw [hl]; exact ENNReal.coe_lt_top) isPreconnected_singleton (singleton_subset_iff.2 hz) (mem_singleton z)
    (by rw [ENNReal.toNNReal_coe]; exact hzK)
  exact (hC (hzC rfl)).2 ⟨hz.1, t, ⟨bot_le, by rw [ENNReal.toNNReal_coe]⟩, OnePoint.coe_injective ht⟩

/-- **On the part swallowed up to `T` the mean of the stopped stage is the mean of the whole stage.** -/
theorem obs_closed (hF : Facts w a) (hl : a.life = ⊤) (hw : w.legal) {z : ℂ} (hz : z ∈ offAt a T)
    (hzK : z ∈ QuantumZipper.fwdHull (drv a) T) :
    meanObs k w (z, RootData.stopped a T) = meanObs k w (z, a) := by
  have hT : (T : ℝ≥0∞) < a.life := by rw [hl]; exact ENNReal.coe_lt_top
  have hzO := off_of_swallowed hF hl hz hzK
  have hle : QuantumZipper.swallowTime (drv a) z ≤ T := by
    have h := hzK.2
    rwa [ENNReal.ofReal_coe_nnreal] at h
  have hcl : closing (RootData.stopped a T) z = closing a z := by
    rw [closing_stop hF hz.1, min_eq_right hle]
    exact (min_eq_right (by rw [hl]; exact le_top)).symm
  have h0 := closing_pos (fine_of hF hl) hzO
  refine obs_lim (stop_facts hF hT) ((trace_stop hF hT).symm.subset hz) (hcl ▸ h0) ?_
  have hlim := (meanConv (k := k) hF hl hw).tendsto (fine_of hF hl) hzO
  unfold toClose at hlim ⊢
  rw [hcl]
  refine hlim.congr' ?_
  filter_upwards [eventually_lt_close (a := a) z] with s hs
  refine (stageMean_stop a ?_ z).symm
  exact ENNReal.coe_le_coe.1 (hs.le.trans ((min_le_right _ _).trans hle))

/-- A point still open at `T` is off the path up to `T`. -/
theorem open_off (hF : Facts w a) (hT : (T : ℝ≥0∞) < a.life) {z : ℂ} (hz : z ∈ QH)
    (hzK : z ∉ QuantumZipper.fwdHull (drv a) T) : z ∈ offAt a T := by
  rw [N4_5ZP.offAt_eq, ENNReal.toNNReal_coe]
  obtain ⟨⟨x, -, hx⟩, -⟩ := hF.gen.1.2.2 T hT
  exact (connectedComponentIn_subset _ x) (hx.symm.subset ⟨hz, hzK⟩)

theorem pair_before {D : Set ℂ} {z : ℂ} (hd : z ∈ D) : Tendsto (fun s : ℝ≥0 => (s, z)) (N7_3Fin.before T)
      (𝓝[Iic T ×ˢ D] (T, z)) := by
    rw [nhdsWithin_prod_eq]
    exact (tendsto_id.mono_left (N7_3Fin.before_le T)).prodMk
      (tendsto_const_pure.mono_right (pure_le_nhdsWithin hd))

theorem lim_before {f : ℝ≥0 → ℂ → ℝ} {D : Set ℂ} {z : ℂ} (hd : z ∈ D)
   (h : ContinuousOn (fun q : ℝ≥0 × ℂ => f q.1 q.2) (Iic T ×ˢ D)) : Tendsto (fun s => f s z) (N7_3Fin.before T) (𝓝 (f T z)) :=
  (h (T, z) ⟨Set.mem_Iic.2 le_rfl, hd⟩).tendsto.comp (pair_before hd)

theorem end_lim {b : Stage} (hF : Facts w b) (hl : b.life = T) (h0 : 0 < T) {z : ℂ}
    (hd : z ∈ N6_4Fin.dom b.toDrive.realDriver T) :
    Tendsto (fun s : ℝ≥0 => N4_5W.stageMean k w b s z) (N7_3Fin.before T) (𝓝 (N4_5W.stageMean k w b T z)) :=
  lim_before (f := N4_5W.stageMean k w b) hd (N7_3Fin.contOn_mean hF hl h0)

theorem open_lim (hF : Facts w a) (hT : (T : ℝ≥0∞) < a.life) (h0 : 0 < T) {z : ℂ} (hz : z ∈ QH)
    (hzK : z ∉ QuantumZipper.fwdHull (drv a) T) :
    Tendsto (fun s : ℝ≥0 => N4_5W.stageMean k w (RootData.stopped a T) s z) (N7_3Fin.before T)
      (𝓝 (N4_5W.stageMean k w (RootData.stopped a T) T z)) := by
  refine end_lim (stop_facts hF hT) rfl h0 ⟨hz, ?_⟩
  have h := hull_stop hF (le_refl T)
  exact fun h' => hzK (h.subset h')

/-- **On the part still open at `T` the mean of the stopped stage is the mean at the time `T`.** -/
theorem obs_open (hF : Facts w a) (hT : (T : ℝ≥0∞) < a.life) (h0 : 0 < T) {z : ℂ} (hz : z ∈ QH)
    (hzK : z ∉ QuantumZipper.fwdHull (drv a) T) :
    meanObs k w (z, RootData.stopped a T) = N4_5W.stageMean k w a T z := by
  have hlt : (T : ℝ≥0∞) < QuantumZipper.swallowTime (drv a) z := by
    by_contra h
    exact hzK ⟨hz, by rw [ENNReal.ofReal_coe_nnreal]; exact not_lt.1 h⟩
  have hcl : closing (RootData.stopped a T) z = T := by rw [closing_stop hF hz, min_eq_left hlt.le]
  refine obs_lim (stop_facts hF hT) ((trace_stop hF hT).symm.subset (open_off hF hT hz hzK))
    (by rw [hcl]; exact_mod_cast h0) ?_
  unfold toClose
  rw [hcl, ← stageMean_stop a le_rfl z]
  exact open_lim hF hT h0 hz hzK

end IGBlueprint.Lib.N78_Kmv

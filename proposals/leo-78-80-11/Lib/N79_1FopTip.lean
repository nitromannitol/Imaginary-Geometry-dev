import IGBlueprint.Lib.N79_1FopDrf
import IGBlueprint.Lib.N10_5Iter
import IGBlueprint.Lib.N27_1DiskCongr
import IGBlueprint.Lib.N20_2Acc
import IGBlueprint.Lib.N6_1Prog

/-!
# Node 79.1, `PathMoveStep`: the stopping times of the tip and the drift process

`hit δ`: the first time at which the tip is at distance at most `δ` from the mark. `th φ`: the drift up to `hit ε`, off a null set; it is progressive.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Fop

open IGBlueprint IGBlueprint.Lib.N79_1F IGBlueprint.Lib.N79_1Fom IGBlueprint.Lib.N21_1Pair IGBlueprint.Lib.N10_5

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {F : Filtration ℝ≥0 mΩ} {X : Ω → Radial} {N : Set Ω} {w v ε δ : ℝ} {T : ℝ≥0} {ω : Ω}

/-- The tip, constant on the exceptional set. -/
def tipP (N : Set Ω) (v : ℝ) (X : Ω → Radial) (t : ℝ≥0) (ω : Ω) : ℂ := if ω ∈ N then cis v else radialTip (X ω).W t

/-- The first time in `[0, T]` at which the tip is at distance at most `δ` from the mark, or `T`. -/
def hit (N : Set Ω) (v w : ℝ) (X : Ω → Radial) (T : ℝ≥0) (δ : ℝ) : Ω → ℝ≥0 := hitAfter (tipP N v X) (closedBall (cis w) δ) (fun _ => 0) T

/-- The regularity of the tip off the exceptional set. -/
structure TipReg (N : Set Ω) (v : ℝ) (X : Ω → Radial) : Prop where
  cont : ∀ ω, Continuous (X ω).W
  gen : ∀ ω ∉ N, ∀ t, diskGenerated (X ω).W t
  tip : ∀ ω ∉ N, Continuous (radialTip (X ω).W)
  start : ∀ ω ∉ N, (X ω).W 0 = v

variable (h : TipReg N v X)

include h

theorem tipP_cont (ω : Ω) : Continuous (tipP N v X · ω) := by
  by_cases hω : ω ∈ N
  · simpa only [tipP, hω, ite_true] using continuous_const
  · simpa only [tipP, hω, ite_false] using h.tip ω hω

theorem tipP_zero (ω : Ω) : tipP N v X 0 ω = cis v := by
  by_cases hω : ω ∈ N
  · simp only [tipP, hω, ite_true]
  · simp only [tipP, hω, ite_false]
    rw [N20_2.radialTip_time_zero (h.gen ω hω 0), h.start ω hω]

theorem tipP_adapted (hN : MeasurableSet[F 0] N) (hX : Adapted F (fun t ω => (X ω).past t)) : Adapted F (tipP N v X) := by
  intro t
  have h1 : tipP N v X t = fun ω => if ω ∈ N then cis v else N20_1T.tipM t ((X ω).past t).1 := by
    funext ω
    by_cases hω : ω ∈ N
    · simp only [tipP, hω, ite_true]
    · simp only [tipP, hω, ite_false]
      exact (N27_1.DiskCongr.tipM_congr ((h.cont ω).comp (continuous_const.min continuous_id))
        (fun s hs => (congrArg (X ω).W (min_eq_right (mem_Iic.1 hs))).symm) (h.gen ω hω t)).symm
  rw [h1]
  exact Measurable.ite ((F.mono (show 0 ≤ t from bot_le)) _ hN) measurable_const ((N20_1T.measurable_tipM t).comp (hX t).fst)

theorem hit_stop (hN : MeasurableSet[F 0] N) (hX : Adapted F (fun t ω => (X ω).past t)) (δ : ℝ) :
    IsStoppingTime F fun ω => (hit N v w X T δ ω : WithTop ℝ≥0) :=
  isStoppingTime_hitAfter (tipP_adapted h hN hX) (tipP_cont h) isClosed_closedBall (isStoppingTime_const F 0) T

omit h in
theorem hit_le (δ : ℝ) (ω : Ω) : hit N v w X T δ ω ≤ T := hittingBtwn_le ω

omit h in
theorem hit_lt_iff {s : ℝ≥0} (hs : s ≤ T) : hit N v w X T δ ω < s ↔ ∃ j < s, tipP N v X j ω ∈ closedBall (cis w) δ := by
  unfold hit hitAfter
  rw [hittingBtwn_lt_iff s hs]
  exact ⟨fun ⟨j, hj, hk⟩ => ⟨j, hj.2, hk⟩, fun ⟨j, hj, hk⟩ => ⟨j, ⟨zero_le, hj⟩, hk⟩⟩

theorem hit_pos (hT : 0 < T) (h0 : cis v ∉ closedBall (cis w) δ) (ω : Ω) : 0 < hit N v w X T δ ω := by
  have h1 : ∀ᶠ t in 𝓝 (0 : ℝ≥0), tipP N v X t ω ∉ closedBall (cis w) δ :=
    (tipP_cont h ω).continuousAt.eventually (isClosed_closedBall.isOpen_compl.mem_nhds (show tipP N v X 0 ω ∈ _ by rw [tipP_zero h]; exact h0))
  obtain ⟨η, hη, h2⟩ := (NNReal.nhds_zero_basis.eventually_iff).1 h1
  refine (lt_min hη hT).trans_le (not_lt.1 fun h3 => ?_)
  obtain ⟨j, hj, hk⟩ := (hit_lt_iff (min_le_right _ _)).1 h3
  exact h2 (hj.trans_le (min_le_left _ _)) hk

/-- Before the hitting time of the disc the tip is off the disc. -/
theorem off_of_lt (hω : ω ∉ N) {t : ℝ≥0} (ht : t < hit N v w X T δ ω) : Off (X ω).W w δ t := by
  intro s hs hmem
  have := (hit_lt_iff (N := N) (v := v) (w := w) (X := X) (T := T) (δ := δ) (ω := ω) (hit_le δ ω)).2 ⟨s, hs.trans_lt ht, by simpa only [tipP, hω, ite_false] using hmem⟩
  exact lt_irrefl _ this

/-- Up to the hitting time of a larger disc the tip is off the smaller one. -/
theorem off_hit (hδ : ε < δ) (h0 : cis v ∉ closedBall (cis w) δ) (hω : ω ∉ N) : Off (X ω).W w ε (hit N v w X T δ ω) := by
  intro s hs hmem
  have hcl : IsClosed {t : ℝ≥0 | δ ≤ dist (radialTip (X ω).W t) (cis w)} := isClosed_le continuous_const ((h.tip ω hω).dist continuous_const)
  have hsub : Iio (hit N v w X T δ ω) ⊆ {t : ℝ≥0 | δ ≤ dist (radialTip (X ω).W t) (cis w)} := fun t ht =>
    (not_le.1 fun hh => off_of_lt h hω ht t le_rfl (mem_closedBall.2 hh)).le
  have h3 : δ ≤ dist (radialTip (X ω).W s) (cis w) := by
    rcases eq_or_ne s 0 with rfl | hs0
    · rw [N20_2.radialTip_time_zero (h.gen ω hω 0), h.start ω hω]
      exact (not_le.1 fun hh => h0 (mem_closedBall.2 hh)).le
    · have hne : (hit N v w X T δ ω) ≠ 0 := fun hh => hs0 (le_antisymm (hh ▸ hs) zero_le)
      have h4 := hcl.closure_subset_iff.2 hsub
      rw [closure_Iio' ⟨0, pos_iff_ne_zero.2 hne⟩] at h4
      exact h4 hs
  exact absurd (mem_closedBall.1 hmem) (not_le.2 (hδ.trans_le h3))

/-- A path whose tip is off the closed disc up to `T` is off a larger one. -/
theorem exists_hit_eq (hω : ω ∉ N) (hoff : Off (X ω).W w ε T) : ∃ η > 0, ∀ δ < ε + η, hit N v w X T δ ω = T := by
  obtain ⟨s, hs, hmin⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_isMinOn ⟨0, le_rfl, zero_le⟩
    ((h.tip ω hω).dist (continuous_const (y := cis w))).continuousOn
  have h1 : ε < dist (radialTip (X ω).W s) (cis w) := not_le.1 fun hh => hoff s hs.2 (mem_closedBall.2 hh)
  refine ⟨dist (radialTip (X ω).W s) (cis w) - ε, sub_pos.2 h1, fun δ hδ => le_antisymm (hit_le δ ω) (not_lt.1 fun hh => ?_)⟩
  obtain ⟨j, hj, hk⟩ := (hit_lt_iff le_rfl).1 hh
  simp only [tipP, hω, ite_false] at hk
  have h2 := hmin (show j ∈ Icc 0 T from ⟨zero_le, hj.le⟩)
  have h3 : dist (radialTip (X ω).W s) (cis w) ≤ dist (radialTip (X ω).W j) (cis w) := h2
  have h4 := mem_closedBall.1 hk
  linarith

omit h in
/-- An earlier time off the disc is before the hitting time. -/
theorem le_hit (hω : ω ∉ N) {s : ℝ≥0} (hs : s ≤ T) (hoff : Off (X ω).W w δ s) : s ≤ hit N v w X T δ ω := by
  refine not_lt.1 fun hh => ?_
  obtain ⟨j, hj, hk⟩ := (hit_lt_iff hs).1 hh
  exact hoff j hj.le (by simpa only [tipP, hω, ite_false] using hk)

/-! ### The drift process -/

/-- The drift up to the hitting time, off the exceptional set. -/
def th (N : Set Ω) (v w ε : ℝ) (φ : ℕ → DiskTest) (X : Ω → Radial) (T t : ℝ≥0) (ω : Ω) : ℝ :=
  if ω ∈ N then 0 else if t ≤ hit N v w X T ε ω then dr φ (X ω) t else 0

omit h in
theorem measurable_min_stop {τ : Ω → ℝ≥0} (hτ : IsStoppingTime F fun ω => (τ ω : WithTop ℝ≥0)) (t : ℝ≥0) :
    Measurable[F t] (fun ω => min (τ ω) t) := by
  apply measurable_of_Iic
  intro s
  by_cases hs : t ≤ s
  · have he : (fun ω => min (τ ω) t) ⁻¹' Iic s = univ := eq_univ_of_forall fun ω => (min_le_right _ _).trans hs
    rw [he]
    exact MeasurableSet.univ
  · have he : (fun ω => min (τ ω) t) ⁻¹' Iic s = {ω | (τ ω : WithTop ℝ≥0) ≤ s} := by
      ext ω
      change min (τ ω) t ≤ s ↔ (τ ω : WithTop ℝ≥0) ≤ (s : WithTop ℝ≥0)
      rw [WithTop.coe_le_coe, min_le_iff]
      simp only [hs, or_false]
    rw [he]
    exact (F.mono (le_of_not_ge hs)) _ (hτ s)

/-- **The drift is progressive.** -/
theorem th_progressive (hN : MeasurableSet[F 0] N) (hX : Adapted F (fun t ω => (X ω).past t)) (φ : ℕ → DiskTest) :
    IsStronglyProgressive F (th N v w ε φ X T) := by
  intro t
  have hNt := (F.mono (show 0 ≤ t from bot_le)) _ hN
  have hm := measurable_min_stop (hit_stop (w := w) (T := T) h hN hX ε) t
  have hp : Measurable[F t] fun ω => InteractingSLE.Sec2.Assembly.enc ((X ω).past t).1 := InteractingSLE.Sec2.Restart.measurable_enc.comp (hX t).fst
  letI : MeasurableSpace Ω := F t
  have e : (fun p : Iic t × Ω => th N v w ε φ X T p.1 p.2) = fun p : Iic t × Ω =>
      if p.2 ∈ N then 0 else if (p.1 : ℝ≥0) ≤ min (hit N v w X T ε p.2) t then
        -limsup (fun n => diskTestPoissonRead (φ n) (InteractingSLE.Sec2.Assembly.enc ((X p.2).past t).1, (p.1 : ℝ≥0))) atTop else 0 := by
    funext p
    have h1 : ((p.1 : ℝ≥0) ≤ min (hit N v w X T ε p.2) t) ↔ (p.1 : ℝ≥0) ≤ hit N v w X T ε p.2 := by
      rw [le_min_iff]; exact and_iff_left p.1.2
    simp only [th, dr, h1, diskTestPoissonRead_past (h.cont p.2) p.1.2]
  rw [e]
  refine Measurable.stronglyMeasurable ?_
  refine Measurable.ite (measurable_snd hNt) measurable_const (Measurable.ite (measurableSet_le measurable_fst.subtype_val (hm.comp measurable_snd)) ?_ measurable_const)
  exact (Measurable.limsup fun n => (measurable_diskTestPoissonRead (φ n)).comp ((hp.comp measurable_snd).prodMk measurable_fst.subtype_val)).neg

omit h in
theorem measurable_dr {r : Radial} (hc : Continuous r.W) (φ : ℕ → DiskTest) : Measurable (dr φ r) := by
  have e : dr φ r = fun t => -limsup (fun n => diskTestPoissonRead (φ n) (InteractingSLE.Sec2.Assembly.enc r.W, t)) atTop := by
    funext t
    simp only [dr, diskTestPoissonRead_eq hc]
  rw [e]
  exact (Measurable.limsup fun n => (measurable_diskTestPoissonRead (φ n)).comp (measurable_const.prodMk measurable_id)).neg

theorem measurable_th (φ : ℕ → DiskTest) (ω : Ω) : Measurable fun u : ℝ => th N v w ε φ X T u.toNNReal ω := by
  unfold th
  by_cases hω : ω ∈ N
  · simp only [hω, ite_true]; exact measurable_const
  · simp only [hω, ite_false]
    exact Measurable.ite (measurableSet_le measurable_real_toNNReal measurable_const)
      ((measurable_dr (h.cont ω) φ).comp measurable_real_toNNReal) measurable_const

end IGBlueprint.Lib.N79_1Fop

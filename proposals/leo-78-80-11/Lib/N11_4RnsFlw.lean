import IGBlueprint.Lib.N11_1RepConvHid
import InteractingSLE.Spec.Sec5.Prop59NodeTreeFlow
import InteractingSLE.WangWu.SideValues
import InteractingSLE.Spec.Sec2.T2426Cert
import InteractingSLE.Spec.Supplement.GW2ScheduleL25

/-! # Node 11.4, `StandStep`: real points and the boundary values of the inverse map

At the time `r` the real line of the chart is cut at `bm W r ≤ 0 ≤ bp W r`. A point off `[bm, bp]` is the image of a real point which is not swallowed; a point in
`[bm, bp]` lands on the trace. `back_R`, `back_L`: a point between `bp` of the flow after `u` and `bp` of the whole flow comes from the same interval at the time `u`. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open QuantumZipper (Hbar fwdHull fwdMap fwdMapInv IsForwardSol)
open QuantumZipper.RS (shiftDrive)
open InteractingSLE InteractingSLE.MartChar.RealFlow
open IGBlueprint.Lib.N11_1Rep

namespace IGBlueprint.Lib.N11_4Rns

variable {W : ℝ → ℝ} {η : ℝ → ℂ} {q r u s : ℝ}

theorem ne_bot (x : ℝ) : (𝓝[QuantumZipper.H] (x : ℂ)).NeBot := Exist.StagedLaw.neBot_nhdsWithin_H_real x

theorem bp_neg (W : ℝ → ℝ) (r : ℝ) : bp (fun s => -W s) r = -bm W r := by unfold bp bm; ring

theorem gap (hW : Continuous W) (hr : 0 < r) : bm W r < bp W r := by
  have h1 := rightImg_add_rightImg_neg_ge hW 0 0 hr.le
  have h2 := Real.sqrt_pos.2 hr
  unfold bm bp; linarith

/-- A point beyond the images of the path is the image of a free real point. -/
theorem alive_R (hW : Continuous W) (hr : 0 ≤ r) (hq : bp W r < q) : ∃ y : ℝ, 0 < y ∧ Alive W y r ∧ cflow W y r = q := by
  have h1 : rightImg W 0 r < q + W r := by unfold bp at hq; linarith
  obtain ⟨y, h2, h3, h4⟩ := ZhanGT4.A2X.P3.exists_alive_gImg_eq_of_rightImg_lt hW hr h1
  refine ⟨y, h2, h3, ?_⟩
  unfold gImg at h4; linarith

theorem sol_R (hW : Continuous W) {y : ℝ} (h : Alive W y r) : IsForwardSol W (y : ℂ) r fun s => (cflow W y s : ℂ) :=
  Certify2426.isForwardSol_ofReal_of_isPosSol (h.isPosSol hW)

theorem free_R (hW : Continuous W) (hr : 0 ≤ r) (hq : bp W r < q) :
    ∃ y : ℝ, 0 < y ∧ ∃ v, IsForwardSol W (y : ℂ) r v ∧ v r = (q : ℂ) := by
  obtain ⟨y, h1, h2, h3⟩ := alive_R hW hr hq
  exact ⟨y, h1, _, sol_R hW h2, by rw [h3]⟩

theorem free_L (hW : Continuous W) (hr : 0 ≤ r) (hq : q < bm W r) :
    ∃ y : ℝ, y < 0 ∧ ∃ v, IsForwardSol W (y : ℂ) r v ∧ v r = (q : ℂ) := by
  obtain ⟨y, h1, h2, h3⟩ := alive_R (W := fun s => -W s) (q := -q) hW.neg hr (by rw [bp_neg]; linarith)
  refine ⟨-y, neg_lt_zero.2 h1, _, by simpa using WangWu.isForwardSol_neg_of_alive hW h2, ?_⟩
  simp only [h3]; push_cast; ring

/-- **The value at the image of a free real point.** -/
theorem value (hη : IsLoewnerTrace W η) (hW : Continuous W) (h0 : W 0 = 0) (hr : 0 ≤ r) {y : ℝ} {v : ℝ → ℂ}
    (hv : IsForwardSol W (y : ℂ) r v) (hq : v r = (q : ℂ)) : Tendsto (fwdMapInv W r) (𝓝[QuantumZipper.H] (q : ℂ)) (𝓝 (y : ℂ)) := by
  have : (𝓝[QuantumZipper.H] (y : ℂ)).NeBot := ne_bot y
  obtain ⟨L, hL⟩ := hη.hasBdryLimits hW h0 hr (q : ℂ) (ofReal_mem_Hbar q)
  obtain ⟨δ, hδ, hlow⟩ := exists_two_mul_le_norm_of_isForwardSol hr hv
  have h1 : ∀ᶠ z in 𝓝[QuantumZipper.H] (y : ℂ), z ∈ QuantumZipper.H \ fwdHull W r := by
    have hc : Tendsto (fun z : ℂ => ‖z - y‖ * Real.exp (2 / δ ^ 2 * r)) (𝓝[QuantumZipper.H] (y : ℂ)) (𝓝 0) := by
      have : Continuous fun z : ℂ => ‖z - y‖ * Real.exp (2 / δ ^ 2 * r) := by fun_prop
      simpa using (this.tendsto (y : ℂ)).mono_left (nhdsWithin_le_nhds (s := QuantumZipper.H))
    filter_upwards [hc.eventually (gt_mem_nhds hδ), self_mem_nhdsWithin] with z hz hzH
    exact ⟨hzH, not_mem_fwdHull_of_isForwardSol hW hv hδ hlow hzH hz⟩
  have h2 : Tendsto (fwdMap W r) (𝓝[QuantumZipper.H] (y : ℂ)) (𝓝[QuantumZipper.H] (q : ℂ)) :=
    tendsto_nhdsWithin_iff.2 ⟨hq ▸ tendsto_fwdMap_of_isForwardSol hW hr hv, h1.mono fun z hz => im_flow_pos hW hz ⟨hr, le_rfl⟩⟩
  have h3 : Tendsto (fun z : ℂ => z) (𝓝[QuantumZipper.H] (y : ℂ)) (𝓝 L) := by
    refine (hL.comp h2).congr' (h1.mono fun z hz => ?_)
    exact QuantumZipper.RS.fwdMapInv_fwdMap hW h0 hr hz
  rwa [← tendsto_nhds_unique h3 (tendsto_id.mono_left nhdsWithin_le_nhds)]

/-- A point of the closed interval lands on the trace. -/
theorem land_cl (hη : IsLoewnerTrace W η) (hW : Continuous W) (h0 : W 0 = 0) (hr : 0 < r) (hq : q ∈ Icc (bm W r) (bp W r)) :
    ∃ t ∈ Icc 0 r, Tendsto (fwdMapInv W r) (𝓝[QuantumZipper.H] (q : ℂ)) (𝓝 (η t)) := by
  have hb := hη.hasBdryLimits hW h0 hr.le
  have h1 : IsClosed (η '' Icc 0 r) := (isCompact_Icc.image_of_continuousOn (hη.2.1.mono fun _ h => h.1)).isClosed
  have h2 : Continuous fun x : ℝ => extendFrom QuantumZipper.H (fwdMapInv W r) (x : ℂ) :=
    hb.continuousOn.comp_continuous Complex.continuous_ofReal fun x => ofReal_mem_Hbar x
  have h3 : q ∈ closure (Ioo (bm W r) (bp W r)) := by rwa [closure_Ioo (gap hW hr).ne]
  have h4 : MapsTo (fun x : ℝ => extendFrom QuantumZipper.H (fwdMapInv W r) (x : ℂ)) (Ioo (bm W r) (bp W r)) (η '' Icc 0 r) :=
    fun x hx => land hη hW h0 hr.le hx
  obtain ⟨t, ht, e⟩ := h1.closure_subset (h4.closure h2 h3)
  exact ⟨t, ht, e ▸ hb.tendsto (ofReal_mem_Hbar q)⟩

/-- **The interval at the time `s` which the flow after `u` leaves free comes from the interval at the time `u`.** -/
theorem back_R (hW : Continuous W) (hu : 0 ≤ u) (hus : u ≤ s) (h1 : bp (shiftDrive W u) (s - u) < q) (h2 : q < bp W s) :
    ∃ y : ℝ, 0 < y ∧ y ≤ bp W u ∧ ∃ v, IsForwardSol (shiftDrive W u) (y : ℂ) (s - u) v ∧ v (s - u) = (q : ℂ) := by
  have hV := QuantumZipper.RS.continuous_shiftDrive hW u
  have hr : 0 ≤ s - u := sub_nonneg.2 hus
  obtain ⟨y, a1, a2, a3⟩ := alive_R hV hr h1
  refine ⟨y, a1, ?_, _, sol_R hV a2, by rw [a3]⟩
  by_contra hy
  have h3 := rightImg_le_gImg hV hr (not_le.1 hy) a2
  have h4 : rightImg (shiftDrive W u) (rightImg W 0 u - W u) (s - u) = rightImg W 0 (u + (s - u)) - W u := Sec5.Prop59NodeTree.rightImg_shiftDrv hW hu hr 0
  rw [add_sub_cancel] at h4
  unfold bp at h3 h2
  rw [h4] at h3
  have h5 : gImg (shiftDrive W u) y (s - u) = W s - W u + q := by
    unfold gImg
    rw [a3]
    show W (u + (s - u)) - W u + q = _
    rw [add_sub_cancel]
  linarith

theorem back_L (hW : Continuous W) (hu : 0 ≤ u) (hus : u ≤ s) (h1 : q < bm (shiftDrive W u) (s - u)) (h2 : bm W s < q) :
    ∃ y : ℝ, y < 0 ∧ bm W u ≤ y ∧ ∃ v, IsForwardSol (shiftDrive W u) (y : ℂ) (s - u) v ∧ v (s - u) = (q : ℂ) := by
  have e : shiftDrive (fun s => -W s) u = fun t => -shiftDrive W u t := by
    funext t
    show -W (u + t) - -W u = -(W (u + t) - W u)
    ring
  obtain ⟨y, a1, a2, v, a3, a4⟩ := back_R (W := fun s => -W s) (q := -q) hW.neg hu hus
    (by rw [e, bp_neg]; linarith) (by rw [bp_neg]; linarith)
  rw [bp_neg] at a2
  rw [e] at a3
  refine ⟨-y, neg_lt_zero.2 a1, by linarith, fun t => -v t, ?_, ?_⟩
  · simpa using QuantumZipper.RS.isForwardSol_neg a3
  · simp only [a4]; push_cast; ring

/-- The value at the time `s` is a value at the time `u`. -/
theorem comb (hη : IsLoewnerTrace W η) (hW : Continuous W) (h0 : W 0 = 0) (hu : 0 ≤ u) (hus : u ≤ s) {y : ℝ} {v : ℝ → ℂ}
    (hy : y ∈ Icc (bm W u) (bp W u)) (hv : IsForwardSol (shiftDrive W u) (y : ℂ) (s - u) v) (hq : v (s - u) = (q : ℂ)) (hy0 : y ≠ 0) :
    ∃ t ∈ Icc 0 u, Tendsto (fwdMapInv W s) (𝓝[QuantumZipper.H] (q : ℂ)) (𝓝 (η t)) := by
  have hV := QuantumZipper.RS.continuous_shiftDrive hW u
  have hV0 := QuantumZipper.RS.shiftDrive_zero W u
  have hr : 0 ≤ s - u := sub_nonneg.2 hus
  have hu0 : 0 < u := by
    refine hu.lt_of_ne fun h => hy0 ?_
    subst h
    have h1 : bp W 0 = 0 := by unfold bp; rw [rightImg_zero hW h0 le_rfl, h0, sub_zero]
    have h2 : bm W 0 = 0 := by unfold bm; rw [rightImg_zero (w := fun s => -W s) hW.neg (by simp [h0]) le_rfl, h0]; simp
    rw [h1, h2] at hy
    exact le_antisymm hy.2 hy.1
  obtain ⟨t, ht, hl⟩ := land_cl hη hW h0 hu0 hy
  refine ⟨t, ht, ?_⟩
  have h1 := value (hη.isLoewnerTrace_shift_and_extendFrom hW h0 hu).1 hV hV0 hr hv hq
  have h2 : Tendsto (fwdMapInv (shiftDrive W u) (s - u)) (𝓝[QuantumZipper.H] (q : ℂ)) (𝓝[QuantumZipper.H] (y : ℂ)) :=
    tendsto_nhdsWithin_iff.2 ⟨h1, eventually_nhdsWithin_of_forall fun w hw => QuantumZipper.RS.fwdMapInv_mem_H hV hV0 hr hw⟩
  refine (hl.comp h2).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  have := QuantumZipper.RS.fwdMapInv_add_shift hW h0 hu hr hw
  rw [add_sub_cancel] at this
  exact this.symm

/-- A free real point is not on the trace. -/
theorem off_trace (hη : IsLoewnerTrace W η) (hW : Continuous W) (h0 : W 0 = 0) (hr : 0 ≤ r) {y : ℝ} (hy0 : y ≠ 0) {v : ℝ → ℂ}
    (hv : IsForwardSol W (y : ℂ) r v) {t : ℝ} (ht : t ∈ Icc 0 r) : η t ≠ (y : ℂ) := fun he => by
  obtain ⟨δ, hδ, hlow⟩ := exists_two_mul_le_norm_of_isForwardSol hr hv
  have ht0 : 0 < t := ht.1.lt_of_ne fun h => hy0 (by
    rw [← h, hη.1] at he
    exact_mod_cast he.symm)
  have hc : Tendsto (fun z : ℝ => ‖η z - y‖ * Real.exp (2 / δ ^ 2 * r)) (𝓝[Ico 0 t] t) (𝓝 0) := by
    have h1 : ContinuousWithinAt η (Ico 0 t) t := (hη.2.1 t ht.1).mono fun x hx => hx.1
    have h2 := ((h1.sub (continuousWithinAt_const (b := (y : ℂ)))).norm).mul_const (Real.exp (2 / δ ^ 2 * r))
    simpa [ContinuousWithinAt, he] using h2
  have hm := hc.eventually (gt_mem_nhds hδ)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hm
  obtain ⟨ε, hε, hm⟩ := hm
  set b := max 0 (t - ε) with hb
  have hbt : b < t := max_lt ht0 (by linarith)
  have hnull := Lemma25.volume_Icc_notMem_H (toLT hη (r + 1)) hW h0 (lt_add_one r)
  have hne : ¬ Ioo b t ⊆ {t | t ∈ Icc 0 r ∧ η t ∉ QuantumZipper.H} := fun hs => by
    have := measure_mono_null hs hnull
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at this
    linarith
  obtain ⟨z, hz, hz2⟩ := not_subset.1 hne
  have hz0 : 0 ≤ z := (le_max_left _ _).trans hz.1.le
  have hzr : z ∈ Icc 0 r := ⟨hz0, hz.2.le.trans ht.2⟩
  have hzH : η z ∈ QuantumZipper.H := by_contra fun h => hz2 ⟨hzr, h⟩
  refine not_mem_fwdHull_of_isForwardSol hW hv hδ hlow hzH (hm ?_ ⟨hz0, hz.2⟩) ?_
  · rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hz.2, (le_max_right _ _).trans_lt hz.1]
  · rw [hη.2.2 r hr]
    exact ⟨hzH, Or.inl (subset_closure ⟨z, hzr, rfl⟩)⟩

end IGBlueprint.Lib.N11_4Rns

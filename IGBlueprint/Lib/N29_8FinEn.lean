import IGBlueprint.Lib.N29_8FinStop
import IGBlueprint.Lib.N29_4FinLast
import InteractingSLE.Spec.Restart.DomainMarkov

/-!
# Node 29.8: the Gaussian character along a simple path

`green_cont`: the exterior Green energy is continuous in time while the test survives.
`chr`: the character of the force mean and the exterior energy, with its right limits (`chr_right`).
`surv_ck`: survival at a rational ray time is known.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N29_8Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_4Fin
open InteractingSLE InteractingSLE.Coupling InteractingSLE.Ito InteractingSLE.Restart InteractingSLE.Restart.DomainMarkov
open QuantumZipper (fwdHull)

variable {a : HalfPath} {u : ℝ → ℝ} {W : ℝ≥0 → ℝ} {T t s : ℝ≥0} {φ : HTest} {q b : ℝ} {w : Word}

theorem rp_hull (hu : Continuous u) (t : ℝ≥0) : fwdHull (rpath fun r : ℝ≥0 => u r) t = fwdHull u t := by
  refine (N29_3.fwdHull_eq_of_eqOn_margin (T' := t + 1) hu t.2 (lt_add_one _) fun r hr => ?_).symm
  show u r = u (r.toNNReal : ℝ)
  rw [Real.coe_toNNReal _ hr.1]

theorem green_eq (h : Drv a u W T) (hs : a.survives φ T) (ht : t ≤ T) :
    greenCov (a.exterior t) φ φ = loewnerGreenEnergy (rpath fun r : ℝ≥0 => u r) (a.cap t) φ := by
  have hc : Continuous (rpath fun r : ℝ≥0 => u r) :=
    (h.c.comp NNReal.continuous_coe).comp continuous_real_toNNReal
  have h0 : (rpath fun r : ℝ≥0 => u r) 0 = 0 := by simp [rpath, h.z]
  have e : a.exterior t = H \ fwdHull (rpath fun r : ℝ≥0 => u r) (a.cap t) := by
    rw [ext_eq h.val, h.hullE t ht, rp_hull h.c]; rfl
  have hs' : tsupport φ ⊆ a.exterior t := by
    have h2 : tsupport φ ⊆ a.exterior T := hs
    rw [ext_eq h.val] at h2 ⊢; exact h2.trans (ext_anti ht)
  rw [e] at hs'
  rw [e]
  exact (loewnerGreenEnergy_eq_zeroGFFTestCov hc h0 (a.cap t).2 φ
    (disjoint_left.2 fun z hz hk => (hs' hz).2 hk)).symm

/-- **The exterior energy is continuous in time.** -/
theorem green_cont (h : Drv a u W T) (hs : a.survives φ T) :
    ContinuousOn (fun t => greenCov (a.exterior t) φ φ) (Iic T) := by
  set v : ℝ≥0 → ℝ := fun r => u r with hv
  have hvc : Continuous v := h.c.comp NNReal.continuous_coe
  have hw : ContinuousOn v {t | (t : ℝ≥0∞) < ⊤} := hvc.continuousOn
  have hsub : tsupport φ ⊆ H \ fwdHull (rpath v) (a.cap T) := by
    have h2 : tsupport φ ⊆ a.exterior T := hs
    rwa [ext_eq h.val, h.hullE T le_rfl, ← rp_hull h.c] at h2
  have hK : tsupport φ ⊆ H := hsub.trans sdiff_subset
  obtain ⟨δ, hδ, hsafe⟩ := exists_isSafeAt_self (ζ := ⊤) hw (by simp [hv, h.z])
    φ.hasCompactSupport.isCompact hK (t := a.cap T) ENNReal.coe_lt_top
    fun z hz => exists_isForwardSol_of_mem (a.cap T).2 (hsub hz)
  have h1 := hsafe.continuousOn_loewnerGreenEnergy φ.contDiff.continuous φ.hasCompactSupport hw hK hδ
  refine (h1.comp (f := a.cap) (s := Iic T) (cap_cont h.val).continuousOn fun t ht => cap_mono h.val ht).congr
    fun t ht => green_eq h hs ht

/-- The character of the force mean and the exterior energy. -/
def chr (a : HalfPath) (q : ℝ) (w : Word) (b : ℝ) (W : ℝ≥0 → ℝ) (φ : HTest) (t : ℝ≥0) : ℂ :=
  charGaussian (∫ z, a.forceMean q w b t (W t) 0 z * φ z) (greenCov (a.exterior t) φ φ)

theorem ext_sub_H (ha : a.valid) (t : ℝ≥0) : a.exterior t ⊆ H := by rw [ext_eq ha]; exact sdiff_subset

theorem ext_open (ha : a.valid) (t : ℝ≥0) : IsOpen (a.exterior t) := by rw [ext_eq ha]; exact (hull ha t).isOpen

theorem green_nonneg {U : Set ℂ} (hU : IsOpen U) (hH : U ⊆ H) (φ : HTest) (hφ : tsupport φ ⊆ U) :
    0 ≤ greenCov U φ φ :=
  LQGMetric.zeroGFFTestCov_self_nonneg (U := ⟨U, hU⟩) (LQGMetric.zbAdmissible_of_subset_H hH)
    ⟨φ, φ.contDiff, φ.hasCompactSupport, hφ⟩

theorem norm_cg (m v : ℝ) : ‖charGaussian m v‖ = Real.exp (-v / 2) := by
  unfold charGaussian
  rw [Complex.norm_exp]
  congr 1
  simp; ring

theorem chr_le (ha : a.valid) (W : ℝ≥0 → ℝ) (hs : a.survives φ t) : ‖chr a q w b W φ t‖ ≤ 1 := by
  unfold chr
  rw [norm_cg, Real.exp_le_one_iff]
  have := green_nonneg (ext_open ha t) (ext_sub_H ha t) φ hs
  linarith

theorem cg_cont : Continuous fun p : ℝ × ℝ => charGaussian p.1 p.2 := by unfold charGaussian; fun_prop

theorem chr_cont (h : Drv a u W T) (hw : w.legal) (hs : a.survives φ T) :
    ContinuousOn (chr a q w b W φ) (Iic T) := by
  have h1 := mean_cont (q := q) (b := b) (e := 0) h hw hs
  have h2 : ContinuousOn (fun t => ∫ z, a.forceMean q w b t (W t) 0 z * φ z) (Iic T) :=
    h1.congr fun t ht => int_eq h.val (surv_anti h.val ht hs) _ _
  exact cg_cont.comp_continuousOn (h2.prodMk (green_cont h hs))

/-- **A surviving compact set survives a little longer.** -/
theorem comp_next (h : Drv a u W (t + 1)) {K : Set ℂ} (hK : IsCompact K) (hs : K ⊆ a.exterior t) :
    ∃ t' > t, t' ≤ t + 1 ∧ K ⊆ a.exterior t' := by
  have ha := h.val
  have hu := h.c
  have ht1 : t ≤ t + 1 := (lt_add_one t).le
  have hsub : K ⊆ QuantumZipper.H \ fwdHull u (a.cap t) := by
    rwa [ext_eq ha, h.hullE t ht1] at hs
  obtain ⟨δ, hδ, hd⟩ := exists_pos_disjoint_fwdHull_cont hu hK (hsub.trans sdiff_subset)
    (disjoint_left.2 fun z hz hk => (hsub hz).2 hk)
  have h1 : ∀ᶠ r in 𝓝[>] t, (a.cap r : ℝ) < a.cap t + δ :=
    (((NNReal.continuous_coe.comp (cap_cont ha)).tendsto t).eventually_lt_const (by simp [hδ])).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨r, hr, hr1, hr2⟩ := (h1.and (Ioo_mem_nhdsGT (lt_add_one t))).exists
  refine ⟨r, hr1, hr2.le, fun z hz => ?_⟩
  rw [ext_eq ha, h.hullE r hr2.le]
  refine ⟨(hsub hz).1, fun hk => disjoint_left.1 hd hz ?_⟩
  exact QuantumZipper.fwdHull_mono.1 hr.le hk

theorem comp_right (h : Drv a u W (t + 1)) {K : Set ℂ} (hK : IsCompact K) (hs : K ⊆ a.exterior t) :
    ∀ᶠ s in 𝓝[>] t, K ⊆ a.exterior s := by
  obtain ⟨t', ht', -, h2⟩ := comp_next h hK hs
  filter_upwards [Ioo_mem_nhdsGT ht'] with s hs'
  rw [ext_eq h.val] at h2 ⊢
  exact h2.trans (ext_anti hs'.2.le)

/-- **A surviving test function survives a little longer.** -/
theorem surv_next' (h : Drv a u W (t + 1)) (hs : a.survives φ t) : ∃ t' > t, t' ≤ t + 1 ∧ a.survives φ t' :=
  comp_next h φ.hasCompactSupport.isCompact hs

theorem surv_right (h : Drv a u W (t + 1)) (hs : a.survives φ t) : ∀ᶠ s in 𝓝[>] t, a.survives φ s := by
  obtain ⟨t', ht', -, h2⟩ := surv_next' h hs
  filter_upwards [Ioo_mem_nhdsGT ht'] with s hs' using surv_anti h.val hs'.2.le h2

/-- **The character has right limits.** -/
theorem chr_right (h : Drv a u W (t + 1)) (hw : w.legal) (hs : a.survives φ t) :
    Tendsto (chr a q w b W φ) (𝓝[>] t) (𝓝 (chr a q w b W φ t)) := by
  obtain ⟨t', ht', h1, h2⟩ := surv_next' h hs
  have h3 : Drv a u W t' := ⟨h.val, h.c, h.z, fun s hs => h.eq s (hs.trans h1), fun s hs => h.hullE s (hs.trans h1),
    fun s hs => h.mapE s (hs.trans h1), fun s hs => h.mem s (hs.trans h1)⟩
  exact ((chr_cont h3 hw h2).continuousAt (Iic_mem_nhds ht')).tendsto.mono_left nhdsWithin_le_nhds

end IGBlueprint.Lib.N29_8Fin

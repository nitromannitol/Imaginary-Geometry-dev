import IGBlueprint.Lib.N29_4FinCollapse
import InteractingSLE.Spec.Sec7.ReverseArcLift
import InteractingSLE.Spec.Exist.StagedLaw3Lim

/-! # Node 29.4: the driven mean is continuous while a test function survives -/

set_option autoImplicit false
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N29_4Fin

open InteractingSLE InteractingSLE.Restart
open QuantumZipper (fwdHull fwdMap logDerivFwd)
local notation "QH" => QuantumZipper.H

variable {a : HalfPath} {u : ℝ → ℝ} {W : ℝ≥0 → ℝ} {T t s : ℝ≥0} {w : Word} {q b e : ℝ} {φ : HTest} {z : ℂ}

theorem small_hull {A : ℝ → ℝ} (hA : Continuous A) (h0 : A 0 = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0, ∀ d, 0 ≤ d → d < ρ → fwdHull A d ⊆ closedBall 0 ε := by
  have h2 : ∀ᶠ x in 𝓝 (0 : ℝ), |A x| < ε / 4 := by
    have := hA.abs.tendsto 0
    simp only [h0, abs_zero] at this
    exact this.eventually_lt_const (by positivity)
  obtain ⟨ρ, hρ, h3⟩ := Metric.eventually_nhds_iff.1 h2
  refine ⟨min ρ ((ε / 12) ^ 2), by positivity, fun d hd0 hd => ?_⟩
  rcases hd0.eq_or_lt with h | h
  · rw [← h, QuantumZipper.RS.fwdHull_zero_eq_empty hA]; exact empty_subset _
  refine (QuantumZipper.CaraR.fwdHull_subset_closedBall hA h (M := ε / 4) fun x hx => (h3 ?_).le).trans
    (closedBall_subset_closedBall ?_)
  · rw [Real.dist_eq, sub_zero, abs_of_nonneg hx.1]
    exact hx.2.trans_lt (hd.trans_le (min_le_left _ _))
  · have h6 : Real.sqrt d ≤ ε / 12 := by
      rw [Real.sqrt_le_left (by positivity)]
      exact hd.le.trans (min_le_right _ _)
    linarith

/-- **A surviving test function survives a little longer.** -/
theorem surv_next (h : ∀ T, Drv a u W T) (hs : a.survives φ t) : ∃ t' > t, a.survives φ t' := by
  have ha := (h t).val
  have hu := (h t).c
  have hc0 : (0 : ℝ) ≤ a.cap t := NNReal.coe_nonneg _
  have hsub : tsupport φ ⊆ QH \ fwdHull u (a.cap t) := by
    have := hs; unfold HalfPath.survives at this
    rwa [ext_eq ha, (h t).hullE t le_rfl] at this
  obtain ⟨δ, hδ, hlow⟩ : ∃ δ > 0, ∀ z ∈ tsupport φ, δ ≤ (fwdMap u (a.cap t) z).im := by
    rcases (tsupport φ).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, by simp [he]⟩
    · have hco : ContinuousOn (fun z => (fwdMap u (a.cap t) z).im) (tsupport φ) :=
        Complex.continuous_im.comp_continuousOn
          ((QuantumZipper.FwdHolo.differentiableOn_fwdMap hu hc0).continuousOn.mono hsub)
      obtain ⟨z₀, hz₀, hmin⟩ := φ.hasCompactSupport.isCompact.exists_isMinOn hne hco
      exact ⟨_, QuantumZipper.FwdHolo.mapsTo_fwdMap hu hc0 (hsub hz₀), fun z hz => hmin hz⟩
  obtain ⟨ρ, hρ, hsmall⟩ := small_hull (A := fun x => u (a.cap t + x) - u (a.cap t)) (by fun_prop) (by simp)
    (half_pos hδ)
  have h1 : ∀ᶠ r in 𝓝 t, (a.cap r : ℝ) < a.cap t + ρ :=
    ((NNReal.continuous_coe.comp (cap_cont ha)).tendsto t).eventually_lt_const (by simp [hρ])
  obtain ⟨t', ht', h2⟩ := exists_Ico_subset_of_mem_nhds h1 ⟨t + 1, lt_add_one t⟩
  obtain ⟨r, hr1, hr2⟩ := exists_between ht'
  refine ⟨r, hr1, fun z hz => ?_⟩
  rw [ext_eq ha, (h r).hullE r le_rfl]
  refine ⟨(hsub hz).1, fun hk => ?_⟩
  have hd0 : (0 : ℝ) ≤ a.cap r - a.cap t := sub_nonneg.2 (by exact_mod_cast cap_mono ha hr1.le)
  have h3 : z ∈ fwdHull u (a.cap t + (a.cap r - a.cap t)) \ fwdHull u (a.cap t) :=
    ⟨by rwa [add_sub_cancel], (hsub hz).2⟩
  rw [QuantumZipper.fwdHull_add_diff hu hc0 hd0] at h3
  have h4 := hsmall _ hd0 (by have : (a.cap r : ℝ) < a.cap t + ρ := h2 ⟨hr1.le, hr2⟩; linarith) h3.2
  have h5 := (im_le_norm (z := fwdMap u (a.cap t) z)).trans (mem_closedBall_zero_iff.1 h4)
  linarith [hlow z hz]

theorem Drv.Lf_eq (h : Drv a u W T) (ht : t ≤ T) (hz : z ∈ QH \ Kf a t) :
    Lf a t z = logDerivFwd u (a.cap t) z := by
  have h1 := Sec7.ReverseArc.isCanonicalDerivLog_logDerivFwd h.c h.z (NNReal.coe_nonneg (a.cap t))
  rw [← h.hullE t ht] at h1
  exact (canon h.val t).eqOn (h1.congr (hull h.val t) (h.mapE t ht).symm) (hull h.val t) (mapOut h.val t) hz

theorem ext_anti (hst : s ≤ t) : QH \ Kf a t ⊆ QH \ Kf a s := fun _ hz => ⟨hz.1, fun h => hz.2 (Kf_mono hst h)⟩

theorem Drv.W_cont (h : Drv a u W T) : ContinuousOn W (Iic T) :=
  (h.c.comp (NNReal.continuous_coe.comp (cap_cont h.val))).continuousOn.congr fun t ht => (h.eq t ht).symm

/-- The mean density is continuous in time at a surviving point. -/
theorem Drv.Nz_cont' (h : Drv a u W T) (hw : w.legal) (hz : z ∈ QH \ Kf a T) :
    ContinuousOn (fun t => Nz a q w b t (W t) e z) (Iic T) := by
  have ha := h.val
  have hcap : ContinuousOn (fun t => (a.cap t : ℝ)) (Iic T) :=
    (NNReal.continuous_coe.comp (cap_cont ha)).continuousOn
  have hmaps : MapsTo (fun t => (a.cap t : ℝ)) (Iic T) (Icc 0 (a.cap T : ℝ)) := fun t ht =>
    ⟨NNReal.coe_nonneg _, by exact_mod_cast cap_mono ha ht⟩
  have hz' : z ∈ QH \ fwdHull u (a.cap T) := by rwa [← h.hullE T le_rfl]
  have hT0 : (0 : ℝ) ≤ a.cap T := NNReal.coe_nonneg _
  have hg : ContinuousOn (fun t => Gf a t z) (Iic T) := by
    have h1 := (QuantumZipper.FwdHolo.continuousOn_fwdMap_time h.c hT0 hz').comp hcap hmaps
    refine (h1.add (Complex.continuous_ofReal.comp (h.c.comp
      (NNReal.continuous_coe.comp (cap_cont ha)))).continuousOn).congr fun t ht => ?_
    exact h.mapE t ht (ext_anti ht hz)
  have hl : ContinuousOn (fun t => Lf a t z) (Iic T) :=
    ((Ito.continuousOn_logDerivFwd h.c hT0 hz').comp hcap hmaps).congr fun t ht => h.Lf_eq ht (ext_anti ht hz)
  have him : ∀ t ∈ Iic T, 0 < (Gf a t z).im := fun t ht => (mapOut ha t).1.2.mapsTo (ext_anti ht hz)
  have harg : ∀ {x : ℝ≥0 → ℝ}, ContinuousOn x (Iic T) →
      ContinuousOn (fun t => Complex.arg (Gf a t z - x t)) (Iic T) := fun {x} hx t ht => by
    refine ContinuousAt.comp_continuousWithinAt (f := fun t => Gf a t z - x t) (g := Complex.arg)
      (Complex.continuousAt_arg (Or.inr ?_))
      ((hg.sub (Complex.continuous_ofReal.comp_continuousOn hx)) t ht)
    simp only [Complex.sub_im, Complex.ofReal_im, sub_zero]
    exact (him t ht).ne'
  unfold Nz NN
  refine (continuousOn_const.sub (continuousOn_const.mul ?_)).sub
    (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn hl))
  refine ((continuousOn_const.mul (harg h.W_cont)).add ?_).add
    (continuousOn_const.mul ((harg (edge_cont ha .right).continuousOn).sub (harg (edge_cont ha .left).continuousOn)))
  exact continuousOn_finsetSum _ fun i _ => continuousOn_const.mul (harg (VV_cont ha hw i).continuousOn)

theorem Nz_bd {t : ℝ≥0} {W L : ℝ} (hL : ‖Lf a t z‖ ≤ L) : |Nz a q w b t W e z| ≤
    |b| + |cc q| * (2 * π + (∑ i, |rr w i|) * π + |e| * (2 * π)) + |chi q| * L := by
  unfold Nz NN
  have hA : ∀ x : ℂ, |Complex.arg x| ≤ π := Complex.abs_arg_le_pi
  have h1 : ∀ v : Ix w → ℝ, |∑ i, rr w i * Complex.arg (Gf a t z - v i)| ≤ (∑ i, |rr w i|) * π := fun v => by
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hA _) (abs_nonneg _)
  refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add le_rfl ?_)) ?_)
  · rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add ?_ (h1 _))) ?_)) (abs_nonneg _)
    · rw [abs_mul, abs_two]; exact mul_le_mul_of_nonneg_left (hA _) zero_le_two
    · rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (abs_nonneg _)
      linarith [hA (Gf a t z - (a.edge .right t : ℂ)), hA (Gf a t z - (a.edge .left t : ℂ))]
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm _).trans hL) (abs_nonneg _)

/-- The mean density is continuous in the point. -/
theorem Nz_space (ha : a.valid) (t : ℝ≥0) (W : ℝ) : ContinuousOn (fun z => Nz a q w b t W e z) (QH \ Kf a t) := by
  have hg : ContinuousOn (Gf a t) (QH \ Kf a t) := (mapOut ha t).1.1.continuousOn
  have hl : ContinuousOn (Lf a t) (QH \ Kf a t) := (canon ha t).1.1.continuousOn
  have harg : ∀ x : ℝ, ContinuousOn (fun z => Complex.arg (Gf a t z - x)) (QH \ Kf a t) := fun x z hz => by
    refine ContinuousAt.comp_continuousWithinAt (f := fun z => Gf a t z - x) (g := Complex.arg)
      (Complex.continuousAt_arg (Or.inr ?_)) ((hg.sub continuousOn_const) z hz)
    simp only [Complex.sub_im, Complex.ofReal_im, sub_zero]
    exact ((mapOut ha t).1.2.mapsTo hz : 0 < (Gf a t z).im).ne'
  unfold Nz NN
  refine (continuousOn_const.sub (continuousOn_const.mul ?_)).sub
    (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn hl))
  refine ((continuousOn_const.mul (harg _)).add ?_).add (continuousOn_const.mul ((harg _).sub (harg _)))
  exact continuousOn_finsetSum _ fun i _ => continuousOn_const.mul (harg _)

/-- **The tested mean is continuous in time** while the test function survives. -/
theorem mean_cont (h : Drv a u W T) (hw : w.legal) (hs : a.survives φ T) :
    ContinuousOn (fun t => ∫ z, Nz a q w b t (W t) e z * φ z) (Iic T) := by
  have ha := h.val
  have hT0 : (0 : ℝ) ≤ a.cap T := NNReal.coe_nonneg _
  have hsub : tsupport φ ⊆ QH \ Kf a T := by
    have := hs; unfold HalfPath.survives at this; rwa [ext_eq ha] at this
  have hsub' : tsupport φ ⊆ QH \ fwdHull u (a.cap T) := by rwa [← h.hullE T le_rfl]
  obtain ⟨δ, hδ, hlow⟩ : ∃ δ > 0, ∀ z ∈ tsupport φ, δ ≤ (fwdMap u (a.cap T) z).im := by
    rcases (tsupport φ).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, by simp [he]⟩
    · have hco : ContinuousOn (fun z => (fwdMap u (a.cap T) z).im) (tsupport φ) :=
        Complex.continuous_im.comp_continuousOn
          ((QuantumZipper.FwdHolo.differentiableOn_fwdMap h.c hT0).continuousOn.mono hsub')
      obtain ⟨z₀, hz₀, hmin⟩ := φ.hasCompactSupport.isCompact.exists_isMinOn hne hco
      exact ⟨_, QuantumZipper.FwdHolo.mapsTo_fwdMap h.c hT0 (hsub' hz₀), fun z hz => hmin hz⟩
  set L : ℝ := 2 / δ ^ 2 * a.cap T with hL
  have hLf : ∀ t ≤ T, ∀ z ∈ tsupport φ, ‖Lf a t z‖ ≤ L := fun t ht z hz => by
    rw [h.Lf_eq ht (ext_anti ht (hsub hz))]
    refine Exist.StagedLaw.norm_logDerivFwd_le hδ (fun s hs => ?_) ⟨NNReal.coe_nonneg _, by exact_mod_cast cap_mono ha ht⟩
    exact (hlow z hz).trans (QuantumZipper.RS.im_fwdMap_le_of_le h.c hs.1 hs.2 (hsub' hz)).1
  set C := |b| + |cc q| * (2 * π + (∑ i, |rr w i|) * π + |e| * (2 * π)) + |chi q| * L with hC
  have h0 : ∀ z ∉ tsupport φ, φ z = 0 := fun z hz => image_eq_zero_of_notMem_tsupport hz
  refine continuousOn_of_dominated (bound := fun z => C * |φ z|) (fun t ht => ?_) (fun t ht => ?_) ?_ ?_
  · have h1 : ContinuousOn (fun z => Nz a q w b t (W t) e z * φ z) (QH \ Kf a t) :=
      (Nz_space ha t _).mul φ.contDiff.continuous.continuousOn
    have hO : IsOpen (QH \ Kf a t) := (hull ha t).isOpen
    have h2 : (fun z => Nz a q w b t (W t) e z * φ z) =
        (QH \ Kf a t).indicator fun z => Nz a q w b t (W t) e z * φ z := by
      funext z
      by_cases hz : z ∈ QH \ Kf a t
      · rw [indicator_of_mem hz]
      · rw [indicator_of_notMem hz, h0 z fun h3 => hz (ext_anti ht (hsub h3)), mul_zero]
    rw [h2]
    refine (aestronglyMeasurable_indicator_iff hO.measurableSet).2 ?_
    exact h1.aestronglyMeasurable hO.measurableSet
  · refine ae_of_all _ fun z => ?_
    rw [Real.norm_eq_abs, abs_mul]
    by_cases hz : z ∈ tsupport φ
    · exact mul_le_mul_of_nonneg_right (Nz_bd (hLf t ht z hz)) (abs_nonneg _)
    · rw [h0 z hz, abs_zero, mul_zero, mul_zero]
  · exact (φ.contDiff.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).abs.const_mul C
  · refine ae_of_all _ fun z => ?_
    by_cases hz : z ∈ tsupport φ
    · exact (h.Nz_cont' hw (hsub hz)).mul continuousOn_const
    · simp only [h0 z hz, mul_zero]; exact continuousOn_const

end IGBlueprint.Lib.N29_4Fin

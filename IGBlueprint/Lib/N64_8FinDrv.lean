import IGBlueprint.Lib.N64_8FinLif
import IGBlueprint.Lib.N1_1Link
import IGBlueprint.Lib.ExtYuan
import InteractingSLE.Spec.Sec7.CounterflowHullBound

/-!
# Node 64.8: the driver of the path in the half-plane

`drv`: the path has a continuous driver, because the later path lifts continuously. `life`: the capacity is unbounded, because the path visits
all of the real line. `near`: the driver is the limit of the images of the next points.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N64_8Fin

open IGBlueprint IGBlueprint.Lib InteractingSLE
open InteractingSLE.Sec7.Lemma71C InteractingSLE.Sec7.PocketTraversal
open IGBlueprint.Lib.N9_4Fin (mem_shut)
open IGBlueprint.Lib.N57_2Fin (Kap)
open IGBlueprint.Lib.N1_1 (drvR trR)
open QuantumZipper (fwdHull)

local notation "I" => unitInterval

namespace Box

variable {u : ℂ} {r : Radial} {κ : ℝ≥0 → ℝ} {X : ℝ → Sph} {U : Region} {F : SphereMap} {a b : ℝ} (h : Box u r X U F a b) (k : Kap r κ)
include h

theorem f_mem (ρ : ℝ≥0) {y : Sph} (hy : y ∈ closure half) : (raw F X a b).f ρ y ∈ closure half := by
  have hv := h.raw_valid
  induction y using OnePoint.rec with
  | infty => rw [show (raw F X a b).f ρ OnePoint.infty = pole from f_pole hv ρ]; exact N17_2Chart.pole_mem
  | coe z => rw [show (raw F X a b).f ρ (z : Sph) = _ from f_eq hv ρ (mem_shut.1 hy)]; exact mem_shut.2 (fx_im hv ρ (mem_shut.1 hy))

/-- A lift in coordinates. -/
theorem lift_val {ρ : ℝ≥0} {y : Sph} {τ : ℝ} (hy : y ∈ closure half) (hτ : τ ∈ Ico a b) (e : F ((raw F X a b).f ρ y) = X τ) :
    y ≠ pole ∧ 0 ≤ (value y).im ∧ fx (raw F X a b) ρ (value y) = et F X τ := by
  have hv := h.raw_valid
  have h1 : y ≠ pole := by
    rintro rfl
    rw [f_pole hv ρ, h.F1] at e
    exact hτ.2.ne (h.leave τ (h.sI ⟨hτ.1, hτ.2.le⟩) e.symm)
  obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 h1
  have hz : 0 ≤ z.im := mem_shut.1 hy
  refine ⟨h1, hz, ?_⟩
  rw [show (raw F X a b).f ρ (z : Sph) = _ from f_eq hv ρ hz] at e
  exact (h.et_of (fx_im hv ρ hz) hτ e).symm

/-- The lift at the end is the pole. -/
theorem lift_end {ρ : ℝ≥0} {y : Sph} (hy : y ∈ closure half) (e : F ((raw F X a b).f ρ y) = X b) : y = pole := by
  have : y ∈ {y ∈ closure half | F ((raw F X a b).f ρ y) = X b} := ⟨hy, e⟩
  rwa [h.pole_only] at this

include k

theorem own (S : ℝ) : YuanCharacterisation.HasContinuousOwnFuture (gm (raw F X a b)) S := by
  intro s hs
  obtain ⟨ρ, rfl⟩ : ∃ ρ : ℝ≥0, (ρ:ℝ) = s := ⟨⟨s, hs.1⟩, rfl⟩
  obtain ⟨v, hv⟩ := h.time_of k (tm_mem h.hab ρ)
  obtain ⟨β, hc, hβ⟩ := h.lift_ex k hv
  have hm : ∀ w ∈ Icc (ρ:ℝ) S, tm a b w.toNNReal ∈ Icc (κ v) b ∧ tm a b w.toNNReal ∈ Ico a b := fun w hw => by
    have := tm_mem h.hab w.toNNReal
    refine ⟨⟨?_, this.2.le⟩, this⟩
    rw [hv]; exact (tm_strict h.hab).monotone (NNReal.le_toNNReal_of_coe_le hw.1)
  have hq := fun w hw => h.lift_val (hβ _ (hm w hw).1).1 (hm w hw).2 (hβ _ (hm w hw).1).2.1
  refine ⟨fun w => value (β (tm a b w.toNNReal)), fun w hw => ?_, fun w hw => (hq w hw).2.1, fun w hw => ?_⟩
  · have h1 : ContinuousWithinAt (fun w : ℝ => β (tm a b w.toNNReal)) (Icc (ρ:ℝ) S) w :=
      (hc _ (hm w hw).1).comp (f := fun w : ℝ => tm a b w.toNNReal) (tm_cont.comp continuous_real_toNNReal).continuousWithinAt fun x hx => (hm x hx).1
    exact ContinuousAt.comp_continuousWithinAt (f := fun w : ℝ => β (tm a b w.toNNReal)) (N59_2Fin.continuousAt_value' (hq w hw).1) h1
  · rw [gm_image]; exact (hq w hw).2.2

theorem fill_mono {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) : fillH (gm (raw F X a b) '' Icc 0 s) < fillH (gm (raw F X a b) '' Icc 0 t) := by
  refine ⟨fillH_mono (image_mono (Icc_subset_Icc_right hst.le)), fun hn => ?_⟩
  obtain ⟨ρ, rfl⟩ : ∃ ρ : ℝ≥0, (ρ:ℝ) = s := ⟨⟨s, hs⟩, rfl⟩
  obtain ⟨σ, rfl⟩ : ∃ σ : ℝ≥0, (σ:ℝ) = t := ⟨⟨t, hs.trans hst.le⟩, rfl⟩
  obtain ⟨v, hv, h1⟩ := h.raw_visit k (show ρ < σ from hst)
  rw [ext_eq h.raw_valid] at h1
  rw [gm_image, gm_image] at hn
  exact h1.2 (hn ⟨h1.1, Or.inl (subset_closure ⟨v, ⟨bot_le, hv.2.le⟩, rfl⟩)⟩)

/-- **The path has a driver.** -/
theorem drv : IsDrivenCurve (gm (raw F X a b)) :=
  N1_1.isDrivenCurve_of_ownFuture (gm_cont h.raw_valid).continuousOn (gm_zero h.raw_valid) (fun t _ => gm_im h.raw_valid t)
    (fun _ _ _ hs _ _ hst => h.fill_mono k hs.1 hst) fun S _ => h.own k S

omit k in
theorem cap_clock (t : ℝ≥0) : ((raw F X a b).cap t : ℝ) = capClock (gm (raw F X a b)) t := by
  have hv := h.raw_valid
  have hK : IsHPHull (fillH ((raw F X a b).track t)) := N29_3.isHPHull hv.1 hv.2.1 t
  have h1 : 2 * ((raw F X a b).cap t : ℝ) = HPHull.hcap ⟨_, hK⟩ := N29_3.two_mul_eq_hcap hv.1 (h.hydro t) hK
  unfold capClock
  rw [gm_image, ConformalImage.hcapSet_eq hK]
  linarith

/-- The height is bounded by the capacity. -/
theorem height (t : ℝ≥0) : ((raw F X a b).η t).im ≤ 2 * √(capClock (gm (raw F X a b)) t) := by
  obtain ⟨W, hW, -, -, -, -, hK⟩ := (h.drv k).localDriver (t + 1) (by positivity)
  obtain ⟨h1, h2⟩ := hK t ⟨t.coe_nonneg, by linarith⟩
  rcases (h.raw_im t).eq_or_lt with h3 | h3
  · rw [← h3]; positivity
  · refine Sec7.im_le_two_mul_sqrt_of_mem_fwdHull hW h1 ?_
    rw [h2, gm_image]
    exact ⟨h3, Or.inl (subset_closure ⟨t, ⟨bot_le, le_rfl⟩, rfl⟩)⟩

omit k in
/-- Every real point is visited. -/
theorem real_visit (y : ℝ) : ∃ v, (raw F X a b).η v = y := by
  have h1 : F (pt (y:ℂ)) ∈ frontier U := by
    rw [h.Ufr]; exact ⟨_, by rw [N17_2Far.isOpen_half.frontier_eq]; exact ⟨mem_shut.2 (by simp), fun ⟨z, hz, e⟩ => by
      rw [OnePoint.coe_injective e] at hz; exact lt_irrefl _ (show (0:ℝ) < ((y:ℂ)).im from hz)⟩, rfl⟩
  obtain ⟨τ, hτ, e⟩ := h.front h1
  have h2 : τ ≠ b := by
    rintro rfl
    rw [← h.F1] at e
    exact absurd (h.strip.2 (mem_shut.2 (by simp)) N17_2Chart.pole_mem e.symm) (OnePoint.coe_ne_infty _)
  have h3 : τ ∈ Ico a b := ⟨hτ.1, lt_of_le_of_ne hτ.2 h2⟩
  obtain ⟨v, rfl⟩ := tm_surj h.hab h3
  exact ⟨v, h.et_of (by simp) h3 e.symm⟩

omit k in
/-- The path is high at late times. -/
theorem high (R : ℝ) : ∃ t, R ≤ ((raw F X a b).η t).im := by
  obtain ⟨T, hT⟩ := (h.raw_lim.eventually_ge_atTop R).exists_forall_of_atTop
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := (0:ℝ≥0)) (b := T)).image h.raw_cont).isBounded.exists_norm_le
  have key : ∀ y : ℝ, M < |y| → ∃ v, T ≤ v ∧ (raw F X a b).η v = y := fun y hy => by
    obtain ⟨v, hv⟩ := h.real_visit y
    refine ⟨v, le_of_not_gt fun hn => ?_, hv⟩
    have := hM _ ⟨v, ⟨bot_le, hn.le⟩, rfl⟩
    rw [hv, Complex.norm_real, Real.norm_eq_abs] at this; linarith
  obtain ⟨v, hv, e⟩ := key (|M| + 1) (by rw [abs_of_nonneg (by positivity)]; linarith [le_abs_self M])
  obtain ⟨w, hw, e'⟩ := key (-(|M| + 1)) (by rw [abs_neg, abs_of_nonneg (by positivity)]; linarith [le_abs_self M])
  have hc : ContinuousOn (fun t => ((raw F X a b).η t).re) (uIcc w v) := (Complex.continuous_re.comp h.raw_cont).continuousOn
  have h0 : (0:ℝ) ∈ uIcc ((raw F X a b).η w).re ((raw F X a b).η v).re := by
    rw [e, e']; refine mem_uIcc.2 (Or.inl ⟨?_, ?_⟩)
    · rw [Complex.ofReal_re]; linarith [abs_nonneg M]
    · rw [Complex.ofReal_re]; positivity
  obtain ⟨t, ht, e0⟩ := intermediate_value_uIcc hc h0
  refine ⟨t, (hT t ((le_inf hw hv).trans ht.1)).trans ?_⟩
  dsimp only at e0
  have h1 : (raw F X a b).η t = (((raw F X a b).η t).im : ℂ) * Complex.I := Complex.ext (by simp [e0]) (by simp)
  rw [h1, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (h.raw_im t)]
  simp

/-- **The capacity is unbounded.** -/
theorem life : capLife (gm (raw F X a b)) = ⊤ := by
  by_contra hn
  set M := (capLife (gm (raw F X a b))).toReal
  have h1 : ∀ t : ℝ≥0, capClock (gm (raw F X a b)) t ≤ M := fun t => by
    have := (h.drv k).ofReal_capClock_lt t.coe_nonneg
    have h2 := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hn).2 this
    rw [ENNReal.toReal_ofReal ((h.drv k).capClock_nonneg t.coe_nonneg)] at h2
    exact h2.le
  obtain ⟨t, ht⟩ := h.high (2 * √M + 1)
  have h2 := h.height k t
  have h3 := Real.sqrt_le_sqrt (h1 t)
  linarith

theorem cap_surj : Function.Surjective (raw F X a b).cap := fun c => by
  obtain ⟨h1, h2⟩ := (h.drv k).capInv_spec c.coe_nonneg (N1_1.lt_capLife_top (h.life k) c)
  exact ⟨⟨_, h1⟩, NNReal.coe_injective ((h.cap_clock ⟨_, h1⟩).trans h2)⟩

/-- The driver at a time of the path. -/
def Wt (F : SphereMap) (X : ℝ → Sph) (a b : ℝ) (ρ : ℝ≥0) : ℝ := segDriver (gm (raw F X a b)) ((raw F X a b).cap ρ)

theorem hull_cap (t : ℝ≥0) : fwdHull (drvR (gm (raw F X a b))) ((raw F X a b).cap t) = fillH ((raw F X a b).track t) := by
  have hd := h.drv k
  have h1 := hd.fwdHull_segDriver (t := (raw F X a b).cap t) (NNReal.coe_nonneg _) (N1_1.lt_capLife_top (h.life k) _)
  rw [show drvR (gm (raw F X a b)) = fun r : ℝ => segDriver (gm (raw F X a b)) r.toNNReal from rfl, h1, h.cap_clock, hd.capInv_eq t.coe_nonneg, gm_image]

theorem driven : Continuous (Wt F X a b) ∧ (raw F X a b).driven (Wt F X a b) := by
  have hd := h.drv k
  have hc := hd.continuous_segDriver_of_capLife_eq_top (h.life k)
  refine ⟨hc.comp h.cap_cont, ?_, ⟨segDriver (gm (raw F X a b)), hc.continuousOn, rfl⟩, segDriver (gm (raw F X a b)), rfl, fun t => ?_⟩
  · show segDriver _ ((raw F X a b).cap 0) = 0
    rw [h.cap_zero]; exact hd.segDriver_spec.1
  · rw [ext_eq h.raw_valid, ← h.hull_cap k t]; rfl

/-- **The images of the next points are close to the driver.** -/
theorem near (ρ : ℝ≥0) {ε : ℝ} (hε : 0 < ε) : ∃ T, ρ < T ∧ ∀ v ∈ Ioc ρ T, (raw F X a b).η v ∈ (raw F X a b).exterior ρ →
    ‖ConformalImage.mapOut (fillH ((raw F X a b).track ρ)) ((raw F X a b).η v) - Wt F X a b ρ‖ < ε := by
  have hd := h.drv k
  have hL := h.life k
  set γ := gm (raw F X a b) with hγ
  have hη := N1_1.isLoewnerTrace_trR hd hL
  obtain ⟨C, hC, hst⟩ := ExtYuan.step
  set s : ℝ := ((raw F X a b).cap ρ : ℝ) with hs
  have hs0 : 0 ≤ s := NNReal.coe_nonneg _
  obtain ⟨R', hR'⟩ := ((isCompact_Icc (a := (0:ℝ)) (b := s + 1)).image_of_continuousOn (hη.2.1.mono Icc_subset_Ici_self)).isBounded.exists_norm_le
  set R := |R'| + 1
  have hR : 0 < R := by positivity
  obtain ⟨d, hd0, hdR, hdε⟩ := ExtYuan.exists_small C R hR hε
  obtain ⟨δ, hδ, h1⟩ := Metric.continuousWithinAt_iff.1 (hη.2.1 s hs0) d hd0
  set t := s + min 1 (δ / 2) with ht
  have h2 : 0 < min 1 (δ / 2) := lt_min one_pos (by positivity)
  have h3 : t ≤ s + 1 := by rw [ht]; linarith [min_le_left 1 (δ / 2)]
  have hst' : s < t := by linarith
  have key := (hst (drvR γ) (trR γ) (N1_1.continuous_drvR hd hL) (N1_1.drvR_zero hd) hη (s + 1) R s t d hs0 hst' h3 hd0 hdR
    (fun w hw => (hR' _ ⟨w, hw, rfl⟩).trans (by linarith [le_abs_self R'])) fun w hw => by
      have := h1 (hs0.trans hw.1) (by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hw.1)]
        linarith [hw.2, min_le_right 1 (δ / 2)])
      rwa [dist_eq_norm] at this).1
  obtain ⟨T, hT⟩ := h.cap_surj k t.toNNReal
  have hT' : ((raw F X a b).cap T : ℝ) = t := by rw [hT, Real.coe_toNNReal _ (hs0.trans hst'.le)]
  refine ⟨T, (h.cap_strict k).lt_iff_lt.1 (NNReal.coe_lt_coe.1 (by rw [hT']; exact hst')), fun v hv he => ?_⟩
  rw [ext_eq h.raw_valid] at he
  have h4 := key ((raw F X a b).η v) ⟨by
    rw [← hT', h.hull_cap k]; exact ⟨he.1, Or.inl (subset_closure ⟨v, ⟨bot_le, hv.2⟩, rfl⟩)⟩, by rw [hs, h.hull_cap k]; exact he.2⟩
  rw [hs, h.hull_cap k, N1_1.drvR_eq] at h4
  have h5 : (0:ℝ) ≤ C * √(d * (R + 1)) := by positivity
  refine h4.trans_lt (lt_of_le_of_lt ?_ hdε)
  linarith

end Box

end IGBlueprint.Lib.N64_8Fin

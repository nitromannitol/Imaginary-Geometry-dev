import IGBlueprint.Lib.N14_1FinTrcRfi
import IGBlueprint.Lib.N15_8FinArc
import IGBlueprint.Lib.N14_1FinOvlEnd
import IGBlueprint.Lib.N5_2P
import IGBlueprint.Lib.N77_3FinThr
import IGBlueprint.Lib.N77_3FinPull

/-!
# Completions of a left record, part 2: the standard ends

`axis_through`: the axis up to a level is a straight ray. `stubs_eq`: if both pictures of a curve begin with this ray, then the curve
has the standard ends.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N14_1FinTrcLfi
open IGBlueprint IGBlueprint.Lib.N14_1FinTst IGBlueprint.Lib.N14_1FinTrc IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N14_1FinOvl
open IGBlueprint.Lib.N14_1FinTrcInn (tm oth)

attribute [-instance] curveTopology

local notation "I" => unitInterval

theorem level_closed (h : ℝ) : IsClosed (atLevel h) := N14_1.isClosed_atLevel h

theorem level_log {h : ℝ} {ζ : ℂ} : logPoint ζ ∈ atLevel h ↔ ζ.re = h := by
  show ¬ high h (logPoint ζ) ∧ ¬ low h (logPoint ζ) ↔ _
  rw [high_log, low_log, not_lt, not_lt]
  exact ⟨fun h => le_antisymm h.1 h.2, fun h => ⟨h.le, h.ge⟩⟩

theorem level_ends (h : ℝ) : pt 0 ∉ atLevel h ∧ pole ∉ atLevel h := ⟨fun h1 => h1.2 (Or.inl rfl), fun h1 => h1.1 (Or.inl rfl)⟩

variable {c c₀ α : ℝ}

/-- A straight ray up to a level. -/
theorem ray_through (h : c₀ ≤ c) : (ray (logPoint ⟨c, α⟩)).through (atLevel c₀) = ray (logPoint ⟨c₀, α⟩) := by
  have hx : Real.exp (c₀ - c) ∈ I := ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by linarith)⟩
  have h1 := hit_up (F := fun s : ℝ => pt ((s : ℂ) * value (logPoint ⟨c, α⟩))) (ray_cont _).continuousOn I0 I1 hx (level_closed c₀)
    (fun t ht h0 h1 h2 => by
      rcases h0.eq_or_lt with h3 | h3
      · rw [← h3] at h2; exact (level_ends c₀).1 (by simpa using h2)
      · rw [ray_val h3, level_log] at h2
        have h2 : Real.log t + c = c₀ := h2
        rw [show c₀ - c = Real.log t by linarith, Real.exp_log h3] at h1
        exact lt_irrefl _ h1)
    (by rw [ray_val (Real.exp_pos _), level_log, Real.log_exp, sub_add_cancel])
  rw [seg_all] at h1
  refine h1.trans (N17_2Chart.ofFun_congr fun u => ?_)
  show pt (((0 + (Real.exp (c₀ - c) - 0) * u : ℝ) : ℂ) * Complex.exp ⟨c, α⟩) = pt ((u : ℂ) * Complex.exp ⟨c₀, α⟩)
  congr 1
  have e : (⟨c₀, α⟩ : ℂ) = ((c₀ - c : ℝ) : ℂ) + ⟨c, α⟩ := Complex.ext (by simp) (by simp)
  rw [e, Complex.exp_add]
  push_cast; ring

theorem lv_mono {s t : ℝ} (h0 : 0 < s) (h1 : s ≤ t) (h2 : t < 1) : lv s ≤ lv t := by
  unfold lv
  refine Real.log_le_log (div_pos h0 (by linarith)) ?_
  exact div_le_div₀ (h0.le.trans h1) h1 (by linarith) (by linarith)

/-- **The axis up to a level is a straight ray.** -/
theorem axis_through (c₀ : ℝ) : N14_1FinTst.axis.through (atLevel c₀) = ray (logPoint ⟨c₀, Real.pi / 2⟩) := by
  have hp : Continuous fun _ : ℝ => Real.pi / 2 := continuous_const
  have hc := gfun_cont hp
  obtain ⟨t₀, t0, t1, ht⟩ := lv_surj c₀
  have hI : t₀ ∈ I := ⟨t0.le, t1.le⟩
  have h1 := hit_up hc I0 I1 hI (level_closed c₀) (fun t ht' h0 h1 h2 => by
      rcases h0.eq_or_lt with h3 | h3
      · rw [← h3, gfun_zero] at h2; exact (level_ends c₀).1 h2
      · rw [gfun_log h3 (h1.trans t1), level_log] at h2
        exact h1.ne (lv_inj h3 (h1.trans t1) t0 t1 (Eq.trans h2 ht.symm)))
    (by rw [gfun_log t0 t1, level_log]; exact ht)
  rw [seg_all] at h1
  have h2 : N14_1FinTst.axis.through (atLevel c₀) = seg (gfun fun _ => Real.pi / 2) 0 t₀ := by rw [axis_eq]; exact h1
  rw [h2]
  refine N15_8Fin.ext_trace ?_ ray_simple ?_ ?_
  · refine simple_ofFun (seg_cont hc I0 hI) fun u hu v hv e => ?_
    have := gfun_inj (mid_mem I0 hI hu) (mid_mem I0 hI hv) e
    exact mul_left_cancel₀ t0.ne' (by linarith)
  · rw [(seg_ends hc I0 hI).1, ray_start, gfun_zero]
  · rw [seg_trace hc I0 hI, uIcc_of_le t0.le]
    ext q
    rw [ray_mem]
    constructor
    · rintro ⟨t, h3, rfl⟩
      rcases h3.1.eq_or_lt with h4 | h4
      · left; rw [← h4, gfun_zero]
      · exact Or.inr ⟨lv t, ht ▸ lv_mono h4 h3.2 t1, gfun_log h4 (h3.2.trans_lt t1)⟩
    · rintro (rfl | ⟨y, hy, rfl⟩)
      · exact ⟨0, ⟨le_rfl, t0.le⟩, gfun_zero⟩
      · obtain ⟨t, h3, h4, rfl⟩ := lv_surj y
        refine ⟨t, ⟨h3.le, ?_⟩, gfun_log h3 h4⟩
        by_contra h5
        have h5 := not_le.1 h5
        have h6 : lv t = lv t₀ := le_antisymm (hy.trans ht.ge) (lv_mono t0 h5.le h4)
        exact h5.ne (lv_inj h3 h4 t0 t1 h6).symm

/-! ### The pictures of the axis -/

variable {n : ℕ} {e : End}

theorem map_two {f g : SphereMap} (hf : Continuous f) (hg : Continuous g) (z : Curve) : (z.map f).map g = z.map (g ∘ f) :=
  N5_2.map_ofFun (hf.comp (N17_2Window.continuous_run z)).continuousOn hg

/-- The curve in the order of the picture. -/
def ord (e : End) (z : Curve) : Curve := match e with
  | .bottom => z
  | .top => z.rev

theorem cen_map (n : ℕ) (e : End) (z : Curve) : cen n e z = (ord e z).map (toP n e) := by
  cases e
  · rfl
  · show ((z.map _).map antiExchange).rev = z.rev.map _
    rw [N77_3Fin.Sup.map_rev continuous_anti.continuousOn, N77_3Fin.Sup.map_rev (F := dilation (Real.exp (-lev n .top))) (dl_ct _).continuousOn]
    exact map_two (dl_ct _) continuous_anti _

theorem level_toP {n : ℕ} {e : End} {b : ℝ} (p : Sph) : p ∈ atLevel (e.sign * (n + b)) ↔ toP n e p ∈ atLevel (-b) := by
  have h0 := toP_ends n
  rcases point_cases p with rfl | rfl | ⟨ζ, rfl⟩
  · cases e
    · rw [h0.1]; exact ⟨fun h => absurd h (level_ends _).1, fun h => absurd h (level_ends _).1⟩
    · rw [h0.2.2.1]; exact ⟨fun h => absurd h (level_ends _).1, fun h => absurd h (level_ends _).2⟩
  · cases e
    · rw [h0.2.1]; exact ⟨fun h => absurd h (level_ends _).2, fun h => absurd h (level_ends _).2⟩
    · rw [h0.2.2.2]; exact ⟨fun h => absurd h (level_ends _).2, fun h => absurd h (level_ends _).1⟩
  · cases e
    · rw [(toP_log n ζ).1, level_log, level_log]
      simp only [End.sign, Complex.add_re, Complex.natCast_re]
      constructor <;> intro h <;> linarith
    · rw [(toP_log n ζ).2, level_log, level_log]
      simp only [End.sign, Complex.sub_re, Complex.natCast_re, Complex.conj_re]
      constructor <;> intro h <;> linarith

theorem cen_through (z : Curve) (b : ℝ) :
    (cen n e z).through (atLevel (-b)) = ((ord e z).through (atLevel (e.sign * (n + b)))).map (toP n e) := by
  rw [cen_map]
  exact N77_3Fin.Sup.through_map (K := univ) (E := univ) (toP_cont n e).continuousOn (subset_univ _) (level_closed _) (level_closed _)
    (fun p _ => level_toP p) (subset_univ _)

theorem through_cen (z : Curve) (b : ℝ) :
    (ord e z).through (atLevel (e.sign * (n + b))) = ((cen n e z).through (atLevel (-b))).map (ofP n e) := by
  rw [cen_through, map_two (toP_cont n e) (ofP_cont n e)]
  have : (ofP n e ∘ toP n e) = id := funext fun p => ofP_toP n e p
  rw [this, N1_1.map_id]

/-- The picture of the axis is the axis. -/
theorem cen_axis (n : ℕ) (e : End) : cen n e N14_1FinTst.axis = N14_1FinTst.axis := by
  have hp : Continuous fun _ : ℝ => Real.pi / 2 := continuous_const
  have hs : N14_1FinTst.axis.Simple := by rw [axis_eq]; exact gph_simple hp
  have ht : N14_1FinTst.axis.trace = {pt 0, pole} ∪ range fun t : ℝ => logPoint ⟨t, Real.pi / 2⟩ := by rw [axis_eq]; exact gph_trace hp
  have h0 : N14_1FinTst.axis.run 0 = pt 0 := by rw [axis_eq]; exact gph_start hp
  have h1 : N14_1FinTst.axis.run 1 = pole := by rw [axis_eq]; exact gph_finish hp
  have c := N17_2Window.continuous_run N14_1FinTst.axis
  have cp : ContinuousOn (picF n e N14_1FinTst.axis.run) I := (picF_cont c).continuousOn
  have e0 := toP_ends n
  have ec : cen n e N14_1FinTst.axis = seg (picF n e N14_1FinTst.axis.run) 0 1 := by
    conv_lhs => rw [seg_run N14_1FinTst.axis]
    exact cen_seg c e
  have tI : (tm e '' I) = I := by
    ext t; constructor
    · rintro ⟨s, hs, rfl⟩; exact tm_mem e hs
    · intro ht
      refine ⟨tm e t, tm_mem e ht, ?_⟩
      cases e <;> simp [tm]
  rw [ec]
  refine N15_8Fin.ext_trace ?_ hs ?_ ?_
  · rw [seg_all]
    refine simple_ofFun cp fun s hs' t ht' he => ?_
    have h2 := congrArg (ofP n e) he
    unfold picF at h2
    rw [ofP_toP, ofP_toP] at h2
    have h3 := hs (tm_mem e hs') (tm_mem e ht') h2
    cases e
    · exact h3
    · simp only [tm] at h3; linarith
  · rw [(seg_ends cp I0 I1).1]
    show toP n e (N14_1FinTst.axis.run (tm e 0)) = N14_1FinTst.axis.run 0
    rw [h0]
    cases e
    · show toP n .bottom (N14_1FinTst.axis.run 0) = _
      rw [h0]; exact e0.1
    · show toP n .top (N14_1FinTst.axis.run (1 - 0)) = _
      rw [sub_zero, h1]; exact e0.2.2.2
  · rw [seg_trace cp I0 I1, uIcc_of_le zero_le_one]
    have : picF n e N14_1FinTst.axis.run '' I = toP n e '' N14_1FinTst.axis.trace := by
      show (fun s => toP n e (N14_1FinTst.axis.run (tm e s))) '' I = toP n e '' (N14_1FinTst.axis.run '' I)
      conv_rhs => rw [← tI]
      rw [image_image, image_image]
    rw [this, ht, image_union, image_pair]
    congr 1
    · cases e
      · rw [e0.1, e0.2.1]
      · rw [e0.2.2.1, e0.2.2.2, pair_comm]
    · rw [← range_comp]
      ext q
      constructor
      · rintro ⟨t, rfl⟩
        cases e
        · exact ⟨t + n, by simp only [Function.comp]; rw [(toP_log n _).1]; congr 1; exact Complex.ext (by simp) (by simp)⟩
        · exact ⟨n - t, by simp only [Function.comp]; rw [(toP_log n _).2]; congr 1; exact Complex.ext (by simp) (by simp)⟩
      · rintro ⟨t, rfl⟩
        cases e
        · exact ⟨t - n, by simp only [Function.comp]; rw [(toP_log n _).1]; congr 1; exact Complex.ext (by simp) (by simp)⟩
        · exact ⟨n - t, by simp only [Function.comp]; rw [(toP_log n _).2]; congr 1; exact Complex.ext (by simp) (by simp)⟩

/-- **The standard ends**, read in the two pictures. -/
theorem stubs_eq {z : Curve} {b : ℝ} (h : ∀ e, (cen n e z).through (atLevel (-b)) = ray (logPoint ⟨-b, Real.pi / 2⟩)) :
    takeStubs (n + b) z = takeStubs (n + b) N14_1FinTst.axis := by
  have key : ∀ e, (ord e z).through (atLevel (e.sign * (n + b))) = (ord e N14_1FinTst.axis).through (atLevel (e.sign * (n + b))) := fun e => by
    rw [through_cen, through_cen, h, cen_axis, axis_through]
  have h1 := key .bottom
  have h2 := key .top
  simp only [End.sign, one_mul, neg_one_mul] at h1 h2
  exact Prod.ext h1 h2

end IGBlueprint.Lib.N14_1FinTrcLfi

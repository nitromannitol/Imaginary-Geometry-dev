import IGBlueprint.Lib.HydroTrack
import IGBlueprint.Lib.N47_2FinRad
import IGBlueprint.Lib.N47_2FinRnd

/-!
# Node 47.2: the target is off the fill, and the common prefix up to the split

At an untouched time an original boundary point `y` is a limit of the component of `0` in the disc less the trace.
* `offStep`: so `0` is joined to `y` and to the outside of the disc off the trace;
* `splitStep`: and `y`, for a rational mark, is available together with `0`, so the split comes later.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N47_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N4_3Rep
open IGBlueprint.Lib.N5_2 (rawOf ofFun_congr ofFun_comp run_Phi)

local notation "I" => unitInterval

variable {r : Radial}

/-- The component of `0`. -/
def dom0 (r : Radial) (t : ℝ≥0) : Set ℂ := connectedComponentIn (D \ r.trace t) 0

theorem Whole.dom_eq (h : Whole r) (t : ℝ≥0) : r.inv t '' D = dom0 r t := by
  rw [show r.inv t '' D = radialInv r.W t '' D from rfl, (h.gen t).2.2.1.image_eq, (h.gen t).2.2.2.2.2]; rfl

theorem Whole.zero_mem (h : Whole r) (t : ℝ≥0) : (0 : ℂ) ∈ D \ r.trace t := by
  by_contra h0
  have h1 : r.inv t 0 ∈ dom0 r t := h.dom_eq t ▸ mem_image_of_mem _ (Metric.mem_ball_self one_pos)
  rw [dom0, connectedComponentIn_eq_empty h0] at h1
  exact h1

/-- Boundary values are limits of the component. -/
theorem Whole.inv_mem_closure (h : Whole r) (t : ℝ≥0) {z : ℂ} (hz : z ∈ closure D) : r.inv t z ∈ closure (dom0 r t) := by
  rw [← h.dom_eq t]
  exact ((h.gen t).1 z hz).mono subset_closure |>.mem_closure_image hz

theorem cis_mem (x : ℝ) : cis x ∈ closure D := by
  rw [show closure D = Metric.closedBall (0 : ℂ) 1 from closure_ball _ one_ne_zero, mem_closedBall_zero_iff]
  exact (Complex.norm_exp_ofReal_mul_I x).le

theorem trace_norm (h : Whole r) (t : ℝ≥0) {z : ℂ} (hz : z ∈ r.trace t) : ‖z‖ ≤ 1 := by
  obtain ⟨s, -, rfl⟩ := hz; exact h.tip_mem s

/-- **`OffStep`**, for one boundary value off the trace. -/
theorem off_of_mem (h : Whole r) (t : ℝ≥0) {y : ℂ} (hy : y ∈ circle \ r.trace t) (hyc : y ∈ closure (dom0 r t)) :
    pt 0 ∈ connectedComponentIn (r.arc t).traceᶜ pole := by
  have hyn : ‖y‖ = 1 := mem_sphere_zero_iff_norm.1 hy.1
  rw [h.arc_trace t]
  -- the part inside the disc
  have c1 : IsPreconnected (pt '' insert y (dom0 r t)) :=
    (isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _) (insert_subset hyc subset_closure)).image _
      OnePoint.continuous_coe.continuousOn
  have s1 : pt '' insert y (dom0 r t) ⊆ (pt '' r.trace t)ᶜ := by
    rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', he⟩
    obtain rfl := OnePoint.coe_injective he
    rcases hz with rfl | hz
    · exact hy.2 hz'
    · exact (connectedComponentIn_subset _ _ hz).2 hz'
  -- the ray to infinity
  have hrc : Continuous fun s : ℝ => pt ((s : ℂ) * y) :=
    OnePoint.continuous_coe.comp (Complex.continuous_ofReal.mul continuous_const)
  set R := (fun s : ℝ => pt ((s : ℂ) * y)) '' Ici 1 with hR
  have hlim : Tendsto (fun s : ℝ => pt ((s : ℂ) * y)) atTop (𝓝 pole) := by
    refine OnePoint.tendsto_coe_infty.comp ?_
    rw [coclosedCompact_eq_cocompact]
    refine tendsto_cocompact_of_tendsto_dist_comp_atTop 0 ?_
    refine tendsto_id.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with s hs
    rw [dist_zero_right, norm_mul, hyn, mul_one, Complex.norm_real, Real.norm_of_nonneg hs]; rfl
  have hpc : pole ∈ closure R := mem_closure_of_tendsto hlim
    (by filter_upwards [eventually_ge_atTop 1] with s hs using ⟨s, hs, rfl⟩)
  have c2 : IsPreconnected (insert pole R) :=
    (isPreconnected_Ici.image _ hrc.continuousOn).subset_closure (subset_insert _ _) (insert_subset hpc subset_closure)
  have s2 : insert pole R ⊆ (pt '' r.trace t)ᶜ := by
    rintro x (rfl | ⟨s, hs, rfl⟩) ⟨z', hz', he⟩
    · exact OnePoint.coe_ne_infty _ he
    · have he' := OnePoint.coe_injective he
      rcases (show (1 : ℝ) ≤ s from hs).eq_or_lt with h1 | h1
      · rw [← h1, Complex.ofReal_one, one_mul] at he'
        exact hy.2 (he' ▸ hz')
      · have := trace_norm h t hz'
        rw [he', norm_mul, hyn, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at this
        linarith
  have hy1 : pt y ∈ pt '' insert y (dom0 r t) := mem_image_of_mem _ (mem_insert _ _)
  have hy2 : pt y ∈ insert pole R := .inr ⟨1, self_mem_Ici, by simp⟩
  have hun := c1.union (pt y) hy1 hy2 c2
  exact hun.subset_connectedComponentIn (.inr (mem_insert _ _)) (union_subset s1 s2)
    (.inl (mem_image_of_mem _ (.inr (mem_connectedComponentIn (h.zero_mem t)))))

/-- **`OffStep`.** -/
theorem offStep : OffStep := by
  intro r a t h hu hin
  obtain ⟨x, hx⟩ := hu.1
  have h1 := hu.2.2.2 x hx
  exact hin (off_of_mem h t h1.1 (h.inv_mem_closure t (cis_mem x)))

/-! ### The split -/

/-- **A prefix of the radial path** is a prefix on the clock of the whole path. -/
theorem Whole.arc_path (h : Whole r) (t : ℝ≥0) : ∃ τ ∈ I, r.arc t = r.path.part 0 τ := by
  have hL : 0 < Curve.clock (rawOf (pathF r)) 1 := by
    obtain ⟨x, hx, hne⟩ := h.moves (zero_lt_one : (0 : ℝ≥0) < 1)
    have hx1 : (0 : ℝ) < 1 + x := by positivity
    have hlt : (x : ℝ) / (1 + x) < 1 := (div_lt_one hx1).2 (by linarith)
    refine N16_1Fin.clock_of_ne h.cont_path (s := x / (1 + x)) (t := 0) ⟨by positivity, hlt.le⟩ N16_1Fin.mem_I0 ?_
    intro he
    have e1 : (x : ℝ) / (1 + x) / (1 - x / (1 + x)) = x := by field_simp; ring
    unfold pathF at he
    rw [ite_eq_left hlt, ite_eq_left (zero_lt_one : (0 : ℝ) < 1), e1, Real.toNNReal_coe] at he
    refine hne ((OnePoint.coe_injective he).trans ?_)
    simp
  have ht1 : (0 : ℝ) < 1 + t := by positivity
  have hU : (t : ℝ) / (1 + t) ∈ I := ⟨by positivity, (div_le_one ht1).2 (by linarith)⟩
  refine ⟨_, (Phi (rawOf (pathF r)) ⟨t / (1 + t), hU⟩).2, ?_⟩
  rw [path_def, part_Phi0 h.cont_path hL, arc_def]
  rcases (zero_le : 0 ≤ t).eq_or_lt with h0 | h0
  · refine ofFun_congr fun x _ => ?_
    simp [← h0, arcF, pathF]
  have h0' : (0 : ℝ) < t := h0
  -- the change of clock
  have hd : ∀ x ∈ I, 0 < 1 + (t : ℝ) - t * x := fun x hx => by nlinarith [hx.2]
  let θ : ℝ → ℝ := fun x => x / (1 + t - t * x)
  have e2 : ∀ x ∈ I, pathF r (t / (1 + t) * x) = arcF r t (θ x) := fun x hx => by
    have hd' := hd x hx
    have hlt : (t : ℝ) / (1 + t) * x < 1 := by
      rw [div_mul_eq_mul_div, div_lt_one ht1]; linarith
    unfold pathF arcF
    rw [ite_eq_left hlt]
    have : (t : ℝ) / (1 + t) * x / (1 - t / (1 + t) * x) = t * θ x := by
      show _ = (t : ℝ) * (x / (1 + t - t * x))
      have : 1 - (t : ℝ) / (1 + t) * x = (1 + t - t * x) / (1 + t) := by field_simp
      rw [this]; field_simp
    rw [this]
  refine Eq.trans ?_ (ofFun_congr (f := arcF r t ∘ θ) fun x hx => (e2 x hx).symm)
  refine (ofFun_comp (h.cont_arc t) ?_ ?_ ?_ ?_ ?_).symm
  · intro x hx
    refine ⟨div_nonneg hx.1 (hd x hx).le, (div_le_one (hd x hx)).2 ?_⟩
    nlinarith [hx.2]
  · exact continuousOn_id.div (by fun_prop) fun x hx => (hd x hx).ne'
  · intro x hx y hy hxy
    show x / _ ≤ y / _
    rw [div_le_div_iff₀ (hd x hx) (hd y hy)]
    nlinarith
  · simp [θ]
  · simp [θ]

/-- **A boundary value off the trace is available together with the target.** -/
theorem Whole.together (h : Whole r) (t : ℝ≥0) {y : ℂ} (hy : y ∈ circle \ r.trace t) (hyc : y ∈ closure (dom0 r t)) {τ : ℝ}
    (he : r.arc t = r.path.part 0 τ) : availableTogether disc (pt y) (pt 0) r.path τ := by
  have hB : (r.path.part 0 τ).trace = pt '' r.trace t := by rw [← he, h.arc_trace]
  have hset : disc \ pt '' r.trace t = pt '' (D \ r.trace t) := (image_sdiff OnePoint.coe_injective _ _).symm
  have hcomp : connectedComponentIn (disc \ pt '' r.trace t) (pt 0) = pt '' dom0 r t := by
    rw [hset]
    exact (HydroTrack.pt_image_connectedComponentIn _ _).symm
  unfold availableTogether
  simp only [hB]
  refine ⟨fun ⟨z, hz, e⟩ => hy.2 (OnePoint.coe_injective e ▸ hz), fun ⟨z, hz, e⟩ => (h.zero_mem t).2 (OnePoint.coe_injective e ▸ hz),
    pt '' dom0 r t, ⟨pt 0, ?_, hcomp.symm⟩, ?_, ?_⟩
  · rw [hset]; exact mem_image_of_mem _ (h.zero_mem t)
  · exact image_closure_subset_closure_image OnePoint.continuous_coe (mem_image_of_mem _ hyc)
  · exact subset_closure (mem_image_of_mem _ (mem_connectedComponentIn (h.zero_mem t)))

/-- **The prefix is a prefix of every curve with the same split.** -/
theorem Whole.prefix_split (h : Whole r) (t : ℝ≥0) {y : ℂ} (hy : y ∈ circle \ r.trace t) (hyc : y ∈ closure (dom0 r t))
    {c : Curve} (hc : agreeToSplit disc (pt y) (pt 0) c r.path) : ∃ τ ∈ Icc (0 : ℝ) 1, r.arc t = c.part 0 τ := by
  obtain ⟨τ₀, hτ₀, he⟩ := h.arc_path t
  have hbd : ∀ b : Curve, BddAbove (insert 0 {t ∈ I | availableTogether disc (pt y) (pt 0) b t}) := fun b =>
    ⟨1, by rintro x (rfl | hx); exacts [zero_le_one, hx.1.2]⟩
  have hsup : ∀ b : Curve, sSup (insert 0 {t ∈ I | availableTogether disc (pt y) (pt 0) b t}) ∈ I := fun b =>
    ⟨le_csSup (hbd b) (mem_insert _ _), csSup_le (insert_nonempty _ _) (by rintro x (rfl | hx); exacts [zero_le_one, hx.1.2])⟩
  have hle := le_csSup (hbd r.path) (.inr ⟨hτ₀, h.together t hy hyc he⟩)
  have hc' : c.part 0 _ = r.path.part 0 _ := hc
  set σ := sSup (insert 0 {t ∈ I | availableTogether disc (pt y) (pt 0) c t})
  set τ := sSup (insert 0 {t ∈ I | availableTogether disc (pt y) (pt 0) r.path t})
  have hσ : σ ∈ I := hsup c
  have hτ : τ ∈ I := hsup r.path
  have hv : τ₀ / τ ∈ I := ⟨div_nonneg hτ₀.1 hτ.1, div_le_one_of_le₀ hle hτ.1⟩
  have hm : τ * (τ₀ / τ) = τ₀ := by
    rcases hτ.1.eq_or_lt with h0 | h0
    · have : τ₀ = 0 := le_antisymm (hle.trans h0.symm.le) hτ₀.1
      rw [this, zero_div, mul_zero]
    · exact mul_div_cancel₀ _ h0.ne'
  refine ⟨σ * (τ₀ / τ), unitInterval.mul_mem hσ hv, ?_⟩
  rw [← N1_1.part_part _ hσ hv, hc', N1_1.part_part _ hτ hv, hm, he]

/-- **A rational mark in an open arc of boundary values.** -/
theorem exists_mark {u : ℂ} (hu : u ∈ H) {S : Set ℝ} (hSo : IsOpen S) (hne : S.Nonempty) {f : ℝ → ℂ}
    (hf : ContinuousOn f S) (hi : InjOn f S) (hc : ∀ x ∈ S, f x ∈ circle) :
    ∃ q : ℚ, q ≠ 0 ∧ ∃ x ∈ S, roundIn u (realPt q) = pt (f x) := by
  have hn : ∀ x ∈ S, ‖f x‖ = 1 := fun x hx => mem_sphere_zero_iff_norm.1 (hc x hx)
  have hcd : ∀ x ∈ S, pt (f x) ∈ closure disc := fun x hx => mem_cdisc.2 (hn x hx).le
  -- an interval on which `f` avoids `1`
  obtain ⟨a, b, hab, habS, h1⟩ : ∃ a b, a < b ∧ Icc a b ⊆ S ∧ ∀ x ∈ Icc a b, f x ≠ 1 := by
    obtain ⟨x₀, hx₀⟩ := hne
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hSo x₀ hx₀
    have hs : ∀ x, |x - x₀| < δ → x ∈ S := fun x hx => hball (by rwa [Metric.mem_ball, Real.dist_eq])
    have s1 : Icc (x₀ - δ / 2) (x₀ - δ / 3) ⊆ S := fun x hx => hs x (abs_lt.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    have s2 : Icc (x₀ + δ / 3) (x₀ + δ / 2) ⊆ S := fun x hx => hs x (abs_lt.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    by_cases hz : ∃ z ∈ Icc (x₀ - δ / 2) (x₀ - δ / 3), f z = 1
    · obtain ⟨z, hz, hz1⟩ := hz
      refine ⟨_, _, by linarith, s2, fun x hx hx1 => ?_⟩
      have := hi (s1 hz) (s2 hx) (hz1.trans hx1.symm)
      linarith [hz.2, hx.1]
    · push Not at hz
      exact ⟨_, _, by linarith, s1, hz⟩
  -- the real coordinate
  let g : ℝ → ℂ := fun x => (u - f x * star u) / (1 - f x)
  have hg : ∀ x ∈ Icc a b, diskToHalf u (pt (f x)) = pt (g x) := fun x hx => by
    show (if f x = 1 then pole else pt (g x)) = _
    rw [ite_eq_right (h1 x hx)]
  have hgi : ∀ x ∈ Icc a b, (g x).im = 0 := fun x hx => by
    have h2 : 0 ≤ (g x).im := mem_chalf.1 (hg x hx ▸ dth_mem hu (hn x (habS hx)).le)
    refine le_antisymm (not_lt.1 fun h3 => ?_) h2
    have h4 := norm_hd_lt hu h3
    have h5 := injOn_dth hu (mem_cdisc.2 h4.le) (hcd x (habS hx)) ((dth_hd hu h2).trans (hg x hx).symm)
    rw [OnePoint.coe_injective h5, hn x (habS hx)] at h4
    exact lt_irrefl _ h4
  have hgr : ∀ x ∈ Icc a b, g x = ((g x).re : ℂ) := fun x hx => Complex.ext (by simp) (by simpa using hgi x hx)
  have hgc : ContinuousOn (fun x => (g x).re) (Icc a b) := by
    have hf' := hf.mono habS
    exact Complex.continuous_re.comp_continuousOn ((continuousOn_const.sub (hf'.mul continuousOn_const)).div
      (continuousOn_const.sub hf') fun x hx => sub_ne_zero.2 (h1 x hx).symm)
  have hma : a ∈ Icc a b := left_mem_Icc.2 hab.le
  have hmb : b ∈ Icc a b := right_mem_Icc.2 hab.le
  have hne' : (g a).re ≠ (g b).re := fun he => by
    have h2 : diskToHalf u (pt (f a)) = diskToHalf u (pt (f b)) := by rw [hg a hma, hg b hmb, hgr a hma, hgr b hmb, he]
    have h3 := OnePoint.coe_injective (injOn_dth hu (hcd a (habS hma)) (hcd b (habS hmb)) h2)
    exact hab.ne (hi (habS hma) (habS hmb) h3)
  obtain ⟨q, hq0, hq⟩ : ∃ q : ℚ, q ≠ 0 ∧ (q : ℝ) ∈ uIcc (g a).re (g b).re := by
    obtain ⟨q, h2, h3⟩ := exists_rat_btwn (inf_lt_sup.2 hne')
    by_cases h0 : q = 0
    · rw [h0, Rat.cast_zero] at h2 h3
      obtain ⟨p, h4, h5⟩ := exists_rat_btwn h3
      exact ⟨p, by rintro rfl; simp at h4, (h2.trans h4).le, h5.le⟩
    · exact ⟨q, h0, h2.le, h3.le⟩
  obtain ⟨x, hx, he⟩ := intermediate_value_uIcc (f := fun x => (g x).re) (a := a) (b := b) (by rwa [uIcc_of_le hab.le]) hq
  rw [uIcc_of_le hab.le] at hx
  refine ⟨q, hq0, x, habS hx, ?_⟩
  have h2 : realPt q = diskToHalf u (pt (f x)) := by
    rw [hg x hx, hgr x hx]; show pt _ = pt _; rw [← he]
  rw [h2, roundIn_dth hu (hcd x (habS hx))]

/-- **`SplitStep`.** -/
theorem splitStep : SplitStep := by
  intro K w u r t hu h hun
  have hcis : Continuous cis := by unfold cis; fun_prop
  have hf : ContinuousOn (r.inv t ∘ cis) (r.spanAt (w.circular K u) t) :=
    (h.gen t).1.comp hcis.continuousOn fun x _ => cis_mem x
  obtain ⟨q, hq, x, hx, he⟩ := exists_mark hu isOpen_Ioo hun.1 hf hun.2.2.1 fun x hx => (hun.2.2.2 x hx).1.1
  refine ⟨q, hq, fun c hc => ?_⟩
  rw [he, roundIn_self hu] at hc
  exact h.prefix_split t (hun.2.2.2 x hx).1 (h.inv_mem_closure t (cis_mem x)) hc

end IGBlueprint.Lib.N47_2Fin

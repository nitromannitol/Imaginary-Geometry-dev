import IGBlueprint.Lib.N29_7Walls
import IGBlueprint.Lib.PrintedP8dArcBdry

/-!
The boundary value of the mean of the ray in a chart along one of its simple arcs. The angle of
the chart is compared with one lift of the chord angles of the whole arc, so the constant is the
same at every point of the arc, at every time at which the point is isolated.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped NNReal Real Classical

namespace IGBlueprint.PrintedIV.P8d
open IGBlueprint IGBlueprint.Lib N27_1 N27_1.Q025 N27_1.Q025.Items N21_3 N29_1 N25_6 N27_5
  N29_7

/-- The lift of the chord angle of the ray which is used by the old line. -/
def oldAngle (e : PlaneRay) (s t : ℝ) : ℝ :=
  logSecants univ e.tipLog s t + expTurn (e.tipLog s) (e.tipLog t)

theorem oldLine_arg_zero {e : PlaneRay} (h : N27_5.GoodRay e) {q s t : ℝ} (hst : s < t)
    (htq : t ≤ q) : (oldLine e q).arg s t = oldAngle e s t := by
  have h0 : e.addIndex 0 = e := by simp [PlaneRay.addIndex]
  have h1 := h.oldLine_arg 0 hst htq
  rw [h0] at h1
  rw [h1, oldAngle, Int.cast_zero, zero_mul, add_zero]

theorem oldLine_pos_zero {e : PlaneRay} (h : N27_5.GoodRay e) (q : ℝ) : (oldLine e q).pos = e.η := by
  have h0 : e.addIndex 0 = e := by simp [PlaneRay.addIndex]
  have h1 := funext (h.oldLine_pos 0 q)
  rwa [h0] at h1

/-- The old angle is continuous and lifts the chord angle near the diagonal. -/
theorem oldAngle_local {e : PlaneRay} (h : N27_5.GoodRay e) (t : ℝ) :
    ∃ d : ℝ, 0 < d ∧ InjOn e.η (Icc (t - d) (t + d)) ∧
      liftedSecants (Icc (t - d) (t + d)) e.η (oldAngle e) := by
  set a : Passage := ⟨univ, e.tipLog, logSecants univ e.tipLog, 0⟩ with ha
  have harc : (a.project 0).localArc t :=
    project_localArc_of_logSecants (a := a) rfl (properLine_tipLog h.log h.cont_tip) rfl 0 t
  obtain ⟨d, hd, _, -, hinj, hsc, hsa⟩ := harc
  have hapos : (a.project 0).pos = e.η := by
    funext u
    show Complex.exp (e.tipLog u) + 0 = e.η u
    rw [add_zero, h.exp_tip]
  rw [hapos] at hinj hsa
  exact ⟨d, hd, hinj, hsc, hsa⟩

/-- Two lifts of the chord angle on a preconnected set of pairs differ by a constant. -/
theorem lift_diff_const {S : Set (ℝ × ℝ)} (hS : IsPreconnected S) {f : ℝ → ℂ} {a b : ℝ → ℝ → ℝ}
    (ha : ContinuousOn (Function.uncurry a) S) (hb : ContinuousOn (Function.uncurry b) S)
    (haa : ∀ p ∈ S, ArgOf (a p.1 p.2) (f p.2 - f p.1))
    (hbb : ∀ p ∈ S, ArgOf (b p.1 p.2) (f p.2 - f p.1)) {p0 : ℝ × ℝ} (hp0 : p0 ∈ S) :
    ∃ m : ℤ, ∀ p ∈ S, a p.1 p.2 = b p.1 p.2 + m * (2 * π) := by
  have hint : ∀ p ∈ S, ∃ m : ℤ, (a p.1 p.2 - b p.1 p.2) / (2 * π) = m := by
    intro p hp
    have h1 := haa p hp
    have h2 := hbb p hp
    have h3 : cis (a p.1 p.2) = cis (b p.1 p.2) := by
      have h4 : (‖f p.2 - f p.1‖ : ℂ) ≠ 0 := by
        exact_mod_cast (norm_pos_iff.2 h1.1).ne'
      exact mul_left_cancel₀ h4 (h1.2.symm.trans h2.2)
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 h3
    refine ⟨m, ?_⟩
    have h5 := congrArg Complex.im hm
    simp at h5
    rw [div_eq_iff Real.two_pi_pos.ne']; linarith
  have hc : ContinuousOn (fun p : ℝ × ℝ => (a p.1 p.2 - b p.1 p.2) / (2 * π)) S :=
    (ha.sub hb).div_const _
  obtain ⟨m, hm⟩ := hint p0 hp0
  refine ⟨m, fun p hp => ?_⟩
  have h1 := int_valued_const hS hc hint hp hp0
  rw [hm, div_eq_iff Real.two_pi_pos.ne'] at h1
  linarith

/-- One lift on a whole simple arc, differing from the old angle by one constant near the
diagonal. -/
theorem arc_angle {e : PlaneRay} (h : N27_5.GoodRay e) {s r : ℝ} (hsr : s < r)
    (hinj : InjOn e.η (Icc s r)) :
    ∃ (α : ℝ → ℝ → ℝ) (K : ℝ), ContinuousOn (Function.uncurry α) (secantDomain (Ioo s r)) ∧
      (∀ p ∈ secantDomain (Ioo s r), ArgOf (α p.1 p.2) (e.η p.2 - e.η p.1)) ∧
      ∀ t ∈ Ioo s r, ∀ᶠ p in 𝓝 (t, t), p.1 < p.2 → oldAngle e p.1 p.2 = α p.1 p.2 + K := by
  have hconv : ∀ a b : ℝ, Convex ℝ (secantDomain (Ioo a b)) := by
    intro a b
    have h1 : secantDomain (Ioo a b) = (Ioo a b ×ˢ Ioo a b) ∩ {p : ℝ × ℝ | p.1 - p.2 < 0} := by
      ext p
      simp only [secantDomain, mem_setOf_eq, mem_inter_iff, mem_prod, sub_neg]
      tauto
    rw [h1]
    exact ((convex_Ioo _ _).prod (convex_Ioo _ _)).inter
      (convex_halfSpace_lt ((LinearMap.fst ℝ ℝ ℝ - LinearMap.snd ℝ ℝ ℝ).isLinear) 0)
  have hopen : ∀ a b : ℝ, IsOpen (secantDomain (Ioo a b)) := by
    intro a b
    have h1 : secantDomain (Ioo a b) = (Ioo a b ×ˢ Ioo a b) ∩ {p : ℝ × ℝ | p.1 < p.2} := by
      ext p
      simp only [secantDomain, mem_setOf_eq, mem_inter_iff, mem_prod]
      tauto
    rw [h1]
    exact (isOpen_Ioo.prod isOpen_Ioo).inter (isOpen_lt continuous_fst continuous_snd)
  have hne : ∀ a b : ℝ, a < b → (secantDomain (Ioo a b)).Nonempty := by
    intro a b hab
    exact ⟨((2 * a + b) / 3, (a + 2 * b) / 3),
      ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
      show (2 * a + b) / 3 < (a + 2 * b) / 3 by linarith⟩
  set g : ℝ × ℝ → ℂ := fun p => e.η p.2 - e.η p.1 with hg
  have hgc : Continuous g :=
    ((continuous_eta h).comp continuous_snd).sub ((continuous_eta h).comp continuous_fst)
  have hg0 : ∀ p ∈ secantDomain (Ioo s r), g p ≠ 0 := by
    intro p hp h0
    have h1 := hinj (Ioo_subset_Icc_self hp.2.1) (Ioo_subset_Icc_self hp.1) (sub_eq_zero.1 h0)
    exact (ne_of_lt hp.2.2) h1.symm
  obtain ⟨l, hlc, hle⟩ := N29_5Fin.exists_log_convex (hconv s r) (hopen s r) (hne s r hsr)
    hgc.continuousOn hg0
  set α : ℝ → ℝ → ℝ := fun a b => (l (a, b)).im with hα
  have hαc : ContinuousOn (Function.uncurry α) (secantDomain (Ioo s r)) :=
    continuous_im.comp_continuousOn hlc
  have hαa : ∀ p ∈ secantDomain (Ioo s r), ArgOf (α p.1 p.2) (e.η p.2 - e.η p.1) := by
    intro p hp
    have h1 : exp (l p) = e.η p.2 - e.η p.1 := hle p hp
    refine ⟨hg0 p hp, ?_⟩
    rw [← h1, norm_exp]
    show exp (l p) = (Real.exp (l p).re : ℂ) * cis (l p).im
    rw [cis, ofReal_exp, ← exp_add, re_add_im]
  have hloc : ∀ t ∈ Ioo s r, ∃ m : ℤ, ∀ᶠ t' in 𝓝 t,
      ∀ᶠ p in 𝓝 (t', t'), p.1 < p.2 → oldAngle e p.1 p.2 = α p.1 p.2 + m * (2 * π) := by
    intro t ht
    obtain ⟨d, hd, -, hsc⟩ := oldAngle_local h t
    set d' : ℝ := min (d / 2) (min (t - s) (r - t)) with hd'
    have hd'0 : 0 < d' := lt_min (half_pos hd) (lt_min (sub_pos.2 ht.1) (sub_pos.2 ht.2))
    have h1 : d' ≤ d / 2 := min_le_left _ _
    have h2 : d' ≤ t - s := (min_le_right _ _).trans (min_le_left _ _)
    have h3 : d' ≤ r - t := (min_le_right _ _).trans (min_le_right _ _)
    set S := secantDomain (Ioo (t - d') (t + d')) with hS
    have hS1 : S ⊆ secantDomain (Ioo s r) := fun p hp =>
      ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩,
        ⟨by linarith [hp.2.1.1], by linarith [hp.2.1.2]⟩, hp.2.2⟩
    have hS2 : S ⊆ secantDomain (Icc (t - d) (t + d)) := fun p hp =>
      ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩,
        ⟨by linarith [hp.2.1.1], by linarith [hp.2.1.2]⟩, hp.2.2⟩
    obtain ⟨p0, hp0⟩ : S.Nonempty := hne _ _ (by linarith)
    obtain ⟨m, hm⟩ := lift_diff_const (hconv _ _).isPreconnected (f := e.η)
      (a := oldAngle e) (b := α) (hsc.1.mono hS2) (hαc.mono hS1)
      (fun p hp => hsc.2 p (hS2 hp)) (fun p hp => hαa p (hS1 hp)) hp0
    refine ⟨m, ?_⟩
    filter_upwards [Ioo_mem_nhds (by linarith : t - d' < t) (by linarith : t < t + d')]
      with t' ht'
    have h4 : Ioo (t - d') (t + d') ×ˢ Ioo (t - d') (t + d') ∈ 𝓝 (t', t') :=
      (isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨ht', ht'⟩
    filter_upwards [h4] with p hp hlt
    exact hm p ⟨hp.1, hp.2, hlt⟩
  choose! m hm using hloc
  have hmc : ContinuousOn (fun t => (m t : ℝ)) (Ioo s r) := by
    intro t ht
    refine (tendsto_const_nhds (x := (m t : ℝ))).congr' ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hm t ht), self_mem_nhdsWithin] with t' h1 h2
    have h3 := hm t' h2
    have h4 := h3.self_of_nhds
    have h5 : ∀ᶠ p in 𝓝 (t', t'), p.1 < p.2 → (m t : ℝ) = m t' := by
      filter_upwards [h1, h4] with p a1 a2 hlt
      have h6 := (a1 hlt).symm.trans (a2 hlt)
      exact mul_right_cancel₀ Real.two_pi_pos.ne' (add_left_cancel h6)
    obtain ⟨ε, hε, h7⟩ := Metric.eventually_nhds_iff.1 h5
    refine h7 (y := (t', t' + ε / 2)) ?_ (show t' < t' + ε / 2 by linarith)
    rw [Prod.dist_eq]
    refine max_lt (by simpa using hε) ?_
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  have ht0 : (s + r) / 2 ∈ Ioo s r := ⟨by linarith, by linarith⟩
  refine ⟨α, m ((s + r) / 2) * (2 * π), hαc, hαa, fun t ht => ?_⟩
  have h1 : (m t : ℝ) = m ((s + r) / 2) := int_valued_const isPreconnected_Ioo hmc
    (fun v _ => ⟨m v, rfl⟩) ht ht0
  rw [← h1]
  exact (hm t ht).self_of_nhds

end IGBlueprint.PrintedIV.P8d

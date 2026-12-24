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

/-- **The boundary value of the ray along one of its simple arcs.** The constant depends on the
chart and the seed, not on the point and not on the time. -/
theorem old_value {e : PlaneRay} (h : N27_5.GoodRay e) {s r : ℝ}
    (hsr : s < r) (hinj : InjOn e.η (Icc s r)) {F : ℂ → ℂ}
    (hFd : DifferentiableOn ℂ F (halfDisk 1)) (hFi : InjOn F (halfDisk 1))
    (hFm : MapsTo F (halfDisk 1) (e.η '' Icc s r)ᶜ) {τ : ℝ → ℝ} {dir : Bool}
    (hτc : ContinuousOn τ (Ioo (-1) 1))
    (hτm : if dir then StrictMonoOn τ (Ioo (-1) 1) else StrictAntiOn τ (Ioo (-1) 1))
    {s0 s1 : ℝ} (hs0 : s < s0) (hs01 : s0 < s1) (hs1 : s1 < r)
    (hτmaps : MapsTo τ (Ioo (-1) 1) (Ioo s0 s1))
    (hlim : ∀ x ∈ Ioo (-1 : ℝ) 1, Tendsto F (𝓝[halfDisk 1] (x : ℂ)) (𝓝 (e.η (τ x))))
    {G Φ : ℂ → ℂ} (hGd : DifferentiableOn ℂ G (halfDisk 1))
    (hG : ∀ w ∈ halfDisk 1, exp (G w) = F w)
    (hGl : ∀ x ∈ Ioo (-1 : ℝ) 1, Tendsto G (𝓝[halfDisk 1] (x : ℂ)) (𝓝 (e.tipLog (τ x))))
    (hΦd : DifferentiableOn ℂ Φ (halfDisk 1)) (hΦ : ∀ w ∈ halfDisk 1, exp (Φ w) = deriv F w) :
    ∃ c : ℝ, ∀ pd : Seed, pd.good → ∀ x0 ∈ Ioo (-1 : ℝ) 1, ∀ q : ℝ, τ x0 < q →
      Single e q (τ x0) →
      (∀ᶠ w in 𝓝[halfDisk 1] (x0 : ℂ), F w ∈ e.exterior q) →
      (∀ ρ ∈ insert q (range ((↑) : ℚ → ℝ)),
        e.inv ρ (cpt (-(e.V ρ))) ≠ pt (e.η (τ x0))) →
      Tendsto (fun w => e.mean pd q (F w) - pd.A * (G w).im - pd.b * (G w).re
        - pd.σ * (Φ w).im) (𝓝[halfDisk 1] (x0 : ℂ))
        (𝓝 ((if dir then -lam pd.q else lam pd.q) + pd.σ * c)) := by
  have h0e : e.addIndex 0 = e := by simp [PlaneRay.addIndex]
  obtain ⟨α, K, hαc, hαa, hαK⟩ := arc_angle h hsr hinj
  -- one chord lift for the whole chart
  set u' : Passage := ⟨Icc s0 s1, e.η, α, 0⟩ with hu'
  have hsub0 : Icc s0 s1 ⊆ Ioo s r := fun t ht => ⟨hs0.trans_le ht.1, ht.2.trans_lt hs1⟩
  have hsec0 : secantDomain (Icc s0 s1) ⊆ secantDomain (Ioo s r) := fun p hp =>
    ⟨hsub0 hp.1, hsub0 hp.2.1, hp.2.2⟩
  have hinj0 : InjOn e.η (Icc s0 s1) := hinj.mono (hsub0.trans Ioo_subset_Icc_self)
  have hiso : ∀ t ∈ Ioo s0 s1, u'.isolatedIn (u'.I ∩ Iic s1) t := by
    intro t ht
    have hI : u'.I ∩ Iic s1 = Icc s0 s1 := inter_eq_left.2 fun _ hu => hu.2
    rw [hI]
    refine ⟨?_, Ioo_subset_Icc_self ht, fun N hN hmem => ?_⟩
    · set d : ℝ := min (t - s0) (s1 - t) / 2 with hd
      have hd0 : 0 < d := half_pos (lt_min (sub_pos.2 ht.1) (sub_pos.2 ht.2))
      have h1 := min_le_left (t - s0) (s1 - t)
      have h2 := min_le_right (t - s0) (s1 - t)
      have hsub : Icc (t - d) (t + d) ⊆ Icc s0 s1 :=
        Icc_subset_Icc (by rw [hd]; linarith [ht.1]) (by rw [hd]; linarith [ht.2])
      have hs2 : secantDomain (Icc (t - d) (t + d)) ⊆ secantDomain (Icc s0 s1) := fun p hp =>
        ⟨hsub hp.1, hsub hp.2.1, hp.2.2⟩
      exact ⟨d, hd0, hsub, (continuous_eta h).continuousOn, hinj0.mono hsub,
        hαc.mono (hs2.trans hsec0), fun p hp => hαa p (hsec0 (hs2 hp))⟩
    · have hC : IsCompact (Icc s0 s1 \ interior N) := isCompact_Icc.diff isOpen_interior
      have h1 : closure (e.η '' (Icc s0 s1 \ N)) ⊆ e.η '' (Icc s0 s1 \ interior N) :=
        closure_minimal (image_mono (diff_subset_diff_right interior_subset))
          (hC.image (continuous_eta h)).isClosed
      obtain ⟨v, hv, hve⟩ := h1 hmem
      have h2 := hinj0 hv.1 (Ioo_subset_Icc_self ht) hve
      exact hv.2 (h2 ▸ mem_interior_iff_mem_nhds.2 hN)
  have harcg : N27_5.OnArc F u' dir s0 s1 s1 τ :=
    ⟨hs01, le_rfl, Subset.rfl, (continuous_eta h).continuousOn, hinj0,
      ⟨hαc.mono hsec0, fun p hp => hαa p (hsec0 hp)⟩, hτc, hτm, hτmaps,
      fun x hx => ⟨hiso _ (hτmaps hx), hlim x hx⟩⟩
  have hAo : IsOpen (e.η '' Icc s r)ᶜ :=
    (isCompact_Icc.image (continuous_eta h)).isClosed.isOpen_compl
  have hbg : ∀ x ∈ Ioo (-1 : ℝ) 1, ∀ L ⊆ (e.η '' Icc s r)ᶜ, IsCompact L →
      ∀ᶠ w in 𝓝[halfDisk 1] (x : ℂ), F w ∉ L := by
    intro x hx L hL hLc
    have h1 : e.η (τ x) ∈ Lᶜ := fun hc =>
      hL hc (mem_image_of_mem _ (Ioo_subset_Icc_self (hsub0 (Ioo_subset_Icc_self (hτmaps hx)))))
    exact hlim x hx (hLc.isClosed.isOpen_compl.mem_nhds h1)
  obtain ⟨Λg, hΛg, hΛgf⟩ := N27_5.exists_chordLift_of_arc hAo hFd hFi hFm hbg harcg
  -- the diagonal of the lift is the argument of the derivative
  have hdiagm : MapsTo (fun w : ℂ => (w, w)) (halfDisk 1) chordDomain := fun w hw =>
    ⟨Or.inl hw, Or.inl hw, fun _ => hw⟩
  have hdc : ContinuousOn (fun w => Λg w w) (halfDisk 1) :=
    hΛg.1.comp (continuous_id.prodMk continuous_id).continuousOn hdiagm
  have hnint : ∀ w ∈ halfDisk 1, ∃ m : ℤ, (Λg w w - (Φ w).im) / (2 * π) = m := by
    intro w hw
    have h1 := hΛg.2 (w, w) (hdiagm hw)
    have h2 : chord F (w, w) = deriv F w := if_pos rfl
    rw [h2, ← hΦ w hw] at h1
    have h3 : cis (Λg w w) = cis (Φ w).im := by
      have h4 := h1.2
      rw [norm_exp] at h4
      have h5 : ((Real.exp (Φ w).re : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
      refine mul_left_cancel₀ h5 (h4.symm.trans ?_)
      rw [cis, ofReal_exp, ← exp_add, re_add_im]
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 h3
    refine ⟨m, ?_⟩
    have h6 := congrArg Complex.im hm
    simp at h6
    rw [div_eq_iff Real.two_pi_pos.ne']; linarith
  obtain ⟨w1, hw1⟩ := nonempty_halfDisk_one
  obtain ⟨j, hj⟩ := hnint w1 hw1
  have hΛd : ∀ w ∈ halfDisk 1, Λg w w = (Φ w).im + j * (2 * π) := by
    intro w hw
    have h1 := int_valued_const convex_halfDisk_one.isPreconnected
      ((hdc.sub (continuous_im.comp_continuousOn hΦd.continuousOn)).div_const (2 * π)) hnint
      hw hw1
    change (Λg w w - (Φ w).im) / (2 * π) = (Λg w1 w1 - (Φ w1).im) / (2 * π) at h1
    rw [hj, div_eq_iff Real.two_pi_pos.ne'] at h1
    linarith
  refine ⟨j * (2 * π) + K, fun pd hp x0 hx0 q htq hsing hext hbad => ?_⟩
  set t := τ x0 with ht
  have htI : t ∈ Ioo s r := hsub0 (Ioo_subset_Icc_self (hτmaps hx0))
  obtain ⟨d, hd0, hdinj, hdsc⟩ := oldAngle_local h t
  obtain ⟨ε, hε, hK⟩ := Metric.eventually_nhds_iff.1 (hαK t htI)
  set d' : ℝ := min (d / 2) (min ((q - t) / 2) (ε / 2)) with hd'
  have hd'0 : 0 < d' := lt_min (half_pos hd0) (lt_min (half_pos (sub_pos.2 htq)) (half_pos hε))
  have hd1 : d' ≤ d / 2 := min_le_left _ _
  have hd2 : d' ≤ (q - t) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hd3 : d' ≤ ε / 2 := (min_le_right _ _).trans (min_le_right _ _)
  -- the small chart about the point
  have hev1 : ∀ᶠ y in 𝓝 x0, y ∈ Ioo (-1 : ℝ) 1 ∧ τ y ∈ Ioo (t - d') (t + d') ∧
      Single e q (τ y) := by
    have hc := hτc.continuousAt (isOpen_Ioo.mem_nhds hx0)
    filter_upwards [isOpen_Ioo.mem_nhds hx0,
      hc (Ioo_mem_nhds (by linarith : t - d' < τ x0) (by linarith : τ x0 < t + d')),
      hc (eventually_single h htq hsing)] with y h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨ρ1, hρ1, h1⟩ := Metric.eventually_nhds_iff.1 hev1
  obtain ⟨ρ2, hρ2, h2⟩ := Metric.mem_nhdsWithin_iff.1 hext
  have hx1 : |x0| < 1 := abs_lt.2 hx0
  set ρ0 : ℝ := min (ρ1 / 2) (min (ρ2 / 2) ((1 - |x0|) / 2)) with hρ0def
  have hρ0 : 0 < ρ0 := lt_min (half_pos hρ1) (lt_min (half_pos hρ2) (by linarith))
  have hρa : ρ0 ≤ ρ1 / 2 := min_le_left _ _
  have hρb : ρ0 ≤ ρ2 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hρc : ρ0 ≤ (1 - |x0|) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  set Z : ℂ → ℂ := fun w => (x0:ℂ) + (ρ0:ℂ) * w with hZ
  have hρ' : (ρ0:ℂ) ≠ 0 := ofReal_ne_zero.2 hρ0.ne'
  have hZreal : ∀ u : ℝ, Z (u:ℂ) = ((x0 + ρ0 * u : ℝ) : ℂ) := fun u => by simp [hZ]
  have huI : ∀ u ∈ Ioo (-1 : ℝ) 1, x0 + ρ0 * u ∈ Ioo (-1 : ℝ) 1 ∧
      τ (x0 + ρ0 * u) ∈ Ioo (t - d') (t + d') ∧ Single e q (τ (x0 + ρ0 * u)) := by
    intro u hu
    refine h1 ?_
    have h3 : |u| < 1 := abs_lt.2 hu
    rw [Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_pos hρ0]
    have h4 := mul_le_of_le_one_right hρ0.le h3.le
    linarith
  have hZball : ∀ w ∈ halfDisk 1, Z w ∈ halfDisk 1 ∧ F (Z w) ∈ e.exterior q := by
    intro w hw
    have hwn : ‖w‖ < 1 := mem_ball_zero_iff.1 hw.2
    have h3 : ‖(ρ0:ℂ) * w‖ ≤ ρ0 := by
      rw [norm_mul, norm_real, Real.norm_of_nonneg hρ0.le]
      exact mul_le_of_le_one_right hρ0.le hwn.le
    have hZH : Z w ∈ halfDisk 1 := by
      refine ⟨?_, ?_⟩
      · show 0 < ((x0:ℂ) + (ρ0:ℂ) * w).im
        have : 0 < w.im := hw.1
        simpa using mul_pos hρ0 this
      · rw [mem_ball_zero_iff]
        have h4 := norm_add_le (x0:ℂ) ((ρ0:ℂ) * w)
        rw [norm_real, Real.norm_eq_abs] at h4
        show ‖(x0:ℂ) + (ρ0:ℂ) * w‖ < 1
        linarith
    refine ⟨hZH, h2 ⟨?_, hZH⟩⟩
    rw [mem_ball, dist_eq_norm]
    show ‖(x0:ℂ) + (ρ0:ℂ) * w - x0‖ < ρ2
    rw [add_sub_cancel_left]
    linarith
  set f0 : ℂ → ℂ := fun w => F (Z w) with hf0
  set τ0 : ℝ → ℝ := fun u => τ (x0 + ρ0 * u) with hτ0
  have hZd : Differentiable ℂ Z := by rw [hZ]; fun_prop
  have hf0d : DifferentiableOn ℂ f0 (halfDisk 1) :=
    hFd.comp hZd.differentiableOn fun w hw => (hZball w hw).1
  have hf0i : InjOn f0 (halfDisk 1) := fun a ha b hb hab =>
    mul_left_cancel₀ hρ' (add_left_cancel (hFi (hZball a ha).1 (hZball b hb).1 hab))
  have hZt : ∀ u : ℝ, u ∈ Ioo (-1 : ℝ) 1 →
      Tendsto Z (𝓝[halfDisk 1] (u:ℂ)) (𝓝[halfDisk 1] ((x0 + ρ0 * u : ℝ) : ℂ)) := by
    intro u _
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h3 := (hZd.continuous.tendsto (u:ℂ))
      rw [hZreal] at h3
      exact h3.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with w hw using (hZball w hw).1
  have hf0l : ∀ u ∈ Ioo (-1 : ℝ) 1,
      Tendsto f0 (𝓝[halfDisk 1] (u:ℂ)) (𝓝 (e.η (τ0 u))) := fun u hu =>
    (hlim _ (huI u hu).1).comp (hZt u hu)
  have hτ0c : ContinuousOn τ0 (Ioo (-1) 1) :=
    hτc.comp (by fun_prop : Continuous fun u : ℝ => x0 + ρ0 * u).continuousOn
      fun u hu => (huI u hu).1
  have hτ0m : if dir then StrictMonoOn τ0 (Ioo (-1) 1) else StrictAntiOn τ0 (Ioo (-1) 1) := by
    have haff : ∀ a b : ℝ, a < b → x0 + ρ0 * a < x0 + ρ0 * b := fun a b hab => by
      have := mul_lt_mul_of_pos_left hab hρ0; linarith
    cases dir
    · simp only [Bool.false_eq_true, if_false] at hτm ⊢
      exact fun a ha b hb hab => hτm (huI a ha).1 (huI b hb).1 (haff a b hab)
    · simp only [if_true] at hτm ⊢
      exact fun a ha b hb hab => hτm (huI a ha).1 (huI b hb).1 (haff a b hab)
  have hτ0q : ∀ u ∈ Ioo (-1 : ℝ) 1, τ0 u < q := fun u hu => by
    have h3 : τ0 u < t + d' := (huI u hu).2.1.2
    linarith
  have hIsub : Icc (t - d') (t + d') ⊆ Icc (t - d) (t + d) :=
    Icc_subset_Icc (by linarith) (by linarith)
  have hIq : Icc (t - d') (t + d') ⊆ Iic q := fun v hv =>
    show v ≤ q by linarith [hv.2]
  have hpos : (oldLine e q).pos = e.η := oldLine_pos_zero h q
  have harc : N27_5.OnArc f0 (oldLine e q) dir (t - d') (t + d') q τ0 := by
    have hsec : secantDomain (Icc (t - d') (t + d')) ⊆ secantDomain (Icc (t - d) (t + d)) :=
      fun p hp => ⟨hIsub hp.1, hIsub hp.2.1, hp.2.2⟩
    have harg : ∀ p ∈ secantDomain (Icc (t - d') (t + d')),
        (oldLine e q).arg p.1 p.2 = oldAngle e p.1 p.2 := fun p hp =>
      oldLine_arg_zero h hp.2.2 (hIq hp.2.1)
    refine ⟨by linarith, show t + d' ≤ q by linarith, hIq, ?_, ?_, ?_, hτ0c, hτ0m,
      fun u hu => (huI u hu).2.1, fun u hu => ⟨?_, ?_⟩⟩
    · rw [hpos]; exact (continuous_eta h).continuousOn
    · rw [hpos]; exact hdinj.mono hIsub
    · rw [hpos]
      refine ⟨(hdsc.1.mono hsec).congr fun p hp => harg p hp, fun p hp => ?_⟩
      rw [harg p hp]
      exact hdsc.2 p (hsec hp)
    · show (oldLine e q).isolatedIn (Iic q ∩ Iic q) (τ0 u)
      rw [inter_self]
      have h3 := isolated_single h 0 (hτ0q u hu) (huI u hu).2.2
      rwa [h0e] at h3
    · rw [hpos]; exact hf0l u hu
  have hA0 : IsOpen (e.trace q)ᶜ := (h.compact_trace q).isClosed.isOpen_compl
  have hm0 : MapsTo f0 (halfDisk 1) (e.trace q)ᶜ := fun w hw =>
    N21_3.exterior_subset_outside (N24_5Ray.atTip_of_generated h.generated q).1 (hZball w hw).2
  have hb0 : ∀ x ∈ Ioo (-1 : ℝ) 1, ∀ L ⊆ (e.trace q)ᶜ, IsCompact L →
      ∀ᶠ w in 𝓝[halfDisk 1] (x : ℂ), f0 w ∉ L := by
    intro x hx L hL hLc
    have h3 : e.η (τ0 x) ∈ Lᶜ := fun hc =>
      hL hc (mem_insert_of_mem _ ⟨τ0 x, (hτ0q x hx).le, rfl⟩)
    exact hf0l x hx (hLc.isClosed.isOpen_compl.mem_nhds h3)
  obtain ⟨Λ0, hΛ0, hΛ0f⟩ := N27_5.exists_chordLift_of_arc hA0 hf0d hf0i hm0 hb0 harc
  -- the two lifts differ by the constant of the arc
  have hZflat : ∀ w ∈ halfDisk 1 ∪ N27_5.flat, Z w ∈ halfDisk 1 ∪ N27_5.flat := by
    rintro w (hw | ⟨u, hu, rfl⟩)
    · exact Or.inl (hZball w hw).1
    · exact Or.inr ⟨_, (huI u hu).1, (hZreal u).symm⟩
  have hZc : MapsTo (fun p : ℂ × ℂ => (Z p.1, Z p.2)) chordDomain chordDomain := by
    intro p hp
    refine ⟨hZflat _ hp.1, hZflat _ hp.2.1, fun heq => (hZball _ (hp.2.2 ?_)).1⟩
    exact mul_left_cancel₀ hρ' (add_left_cancel heq)
  have hext0 : ∀ w ∈ halfDisk 1 ∪ N27_5.flat,
      extendFrom (halfDisk 1) f0 w = extendFrom (halfDisk 1) F (Z w) := by
    rintro w (hw | ⟨u, hu, rfl⟩)
    · rw [extendFrom_eq (subset_closure hw) (hf0d.continuousOn w hw),
        extendFrom_eq (subset_closure (hZball w hw).1)
          (hFd.continuousOn _ (hZball w hw).1)]
    · have h3 : (u:ℂ) ∈ closure (halfDisk 1) := N27_5.flat_subset_closure ⟨u, hu, rfl⟩
      have h4 : Z u ∈ closure (halfDisk 1) := by
        rw [hZreal]; exact N27_5.flat_subset_closure ⟨_, (huI u hu).1, rfl⟩
      rw [extendFrom_eq h3 (hf0l u hu)]
      refine (extendFrom_eq h4 ?_).symm
      rw [hZreal]; exact hlim _ (huI u hu).1
  have hchord : ∀ p ∈ chordDomain, chord f0 p = (ρ0:ℂ) * chord F (Z p.1, Z p.2) := by
    intro p hp
    by_cases hpd : p.1 = p.2
    · have h3 : p.1 ∈ halfDisk 1 := hp.2.2 hpd
      have h4 : chord f0 p = deriv f0 p.1 := if_pos hpd
      have h5 : chord F (Z p.1, Z p.2) = deriv F (Z p.1) := if_pos (by rw [hpd])
      have h6 : HasDerivAt Z (ρ0:ℂ) p.1 := by
        have h8 := ((hasDerivAt_id p.1).const_mul (ρ0:ℂ)).const_add (x0:ℂ)
        rw [mul_one] at h8
        exact h8
      have h7 : HasDerivAt f0 (deriv F (Z p.1) * ρ0) p.1 :=
        (hFd.differentiableAt (isOpen_halfDisk_one.mem_nhds (hZball _ h3).1)).hasDerivAt.comp
          p.1 h6
      rw [h4, h5, h7.deriv, mul_comm]
    · have h3 : Z p.1 ≠ Z p.2 := fun heq =>
        hpd (mul_left_cancel₀ hρ' (add_left_cancel heq))
      have h4 : chord f0 p = (extendFrom (halfDisk 1) f0 p.2
          - extendFrom (halfDisk 1) f0 p.1) / (p.2 - p.1) := if_neg hpd
      have h5 : chord F (Z p.1, Z p.2) = (extendFrom (halfDisk 1) F (Z p.2)
          - extendFrom (halfDisk 1) F (Z p.1)) / (Z p.2 - Z p.1) := if_neg h3
      have h6 : Z p.2 - Z p.1 = (ρ0:ℂ) * (p.2 - p.1) := by rw [hZ]; ring
      have h7 : p.2 - p.1 ≠ 0 := sub_ne_zero.2 (Ne.symm hpd)
      rw [h4, h5, h6, hext0 _ hp.1, hext0 _ hp.2.1]
      field_simp
  set Δ : ℂ × ℂ → ℝ := fun p => (Λ0 p.1 p.2 - Λg (Z p.1) (Z p.2)) / (2 * π) with hΔ
  have hΔc : ContinuousOn Δ chordDomain :=
    ((hΛ0.1.sub (hΛg.1.comp (by
      have := hZd.continuous
      fun_prop : Continuous fun p : ℂ × ℂ => (Z p.1, Z p.2)).continuousOn hZc))).div_const _
  have hΔi : ∀ p ∈ chordDomain, ∃ m : ℤ, Δ p = m := by
    intro p hp
    have h3 := hΛ0.2 p hp
    have h4 := hΛg.2 _ (hZc hp)
    rw [hchord p hp] at h3
    have h5 : cis (Λ0 p.1 p.2) = cis (Λg (Z p.1) (Z p.2)) := by
      have h6 := h3.2
      have h7 : (‖chord F (Z p.1, Z p.2)‖ : ℂ) ≠ 0 := by
        exact_mod_cast (norm_pos_iff.2 h4.1).ne'
      rw [norm_mul, norm_real, Real.norm_of_nonneg hρ0.le, ofReal_mul, mul_assoc] at h6
      have h8 := mul_left_cancel₀ hρ' h6
      exact mul_left_cancel₀ h7 (h8.symm.trans h4.2)
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 h5
    refine ⟨m, ?_⟩
    have h9 := congrArg Complex.im hm
    simp at h9
    rw [hΔ]; dsimp only
    rw [div_eq_iff Real.two_pi_pos.ne']; linarith
  have hpre : IsPreconnected chordDomain := by
    have := N27_5.contractible_chordDomain
    exact isPreconnected_iff_preconnectedSpace.2 inferInstance
  have hflatv : Δ (((-(1/2) : ℝ) : ℂ), (((1/2) : ℝ) : ℂ)) = K / (2 * π) := by
    have hz : (-(1/2) : ℝ) ∈ Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hz' : ((1/2) : ℝ) ∈ Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hzz : (-(1/2) : ℝ) < 1/2 := by norm_num
    have e1 := hΛ0f _ hz _ hz' hzz
    have e2 := hΛgf _ (huI _ hz).1 _ (huI _ hz').1
      (by have := mul_lt_mul_of_pos_left hzz hρ0; linarith)
    have hkey : ∀ a b : ℝ, a ∈ Ioo (t - d') (t + d') → b ∈ Ioo (t - d') (t + d') → a < b →
        (oldLine e q).arg a b = α a b + K := by
      intro a b ha hb hab
      rw [oldLine_arg_zero h hab (hIq (Ioo_subset_Icc_self hb))]
      refine hK (y := (a, b)) ?_ hab
      rw [Prod.dist_eq]
      refine max_lt ?_ ?_ <;> rw [Real.dist_eq, abs_lt] <;> constructor <;>
        linarith [ha.1, ha.2, hb.1, hb.2]
    rw [hΔ]; dsimp only
    rw [hZreal, hZreal, e1, e2]
    congr 1
    have m1 := (huI _ hz).2.1
    have m2 := (huI _ hz').2.1
    revert hτ0m
    unfold N27_5.argSel
    cases dir
    · simp only [Bool.false_eq_true, if_false]
      intro hm
      have h3 : τ0 (1/2) < τ0 (-(1/2)) := hm hz hz' hzz
      have h4 := hkey _ _ m2 m1 h3
      show (oldLine e q).arg (τ0 (1/2)) (τ0 (-(1/2))) - π
        - (α (τ0 (1/2)) (τ0 (-(1/2))) - π) = K
      rw [h4]; ring
    · simp only [if_true]
      intro hm
      have h3 : τ0 (-(1/2)) < τ0 (1/2) := hm hz hz' hzz
      have h4 := hkey _ _ m1 m2 h3
      show (oldLine e q).arg (τ0 (-(1/2))) (τ0 (1/2)) - α (τ0 (-(1/2))) (τ0 (1/2)) = K
      rw [h4]; ring
  have hflatm : (((( -(1/2) : ℝ)) : ℂ), ((((1/2) : ℝ)) : ℂ)) ∈ chordDomain := by
    refine ⟨Or.inr ⟨_, ⟨by norm_num, by norm_num⟩, rfl⟩,
      Or.inr ⟨_, ⟨by norm_num, by norm_num⟩, rfl⟩, fun heq => ?_⟩
    have := ofReal_inj.1 heq
    norm_num at this
  have hΛ0d : ∀ w ∈ halfDisk 1, Λ0 w w = (Φ (Z w)).im + j * (2 * π) + K := by
    intro w hw
    have h3 := int_valued_const hpre hΔc hΔi (v := (w, w))
      ⟨Or.inl hw, Or.inl hw, fun _ => hw⟩ hflatm
    rw [hflatv, hΔ] at h3
    dsimp only at h3
    rw [div_left_inj' Real.two_pi_pos.ne'] at h3
    rw [← hΛd _ (hZball w hw).1]
    linarith
  -- the existing theorem on the boundary of the small chart
  have hreg := h.exitReg 0 q
  rw [h0e] at hreg
  have hisot : (oldLine e q).isolatedIn (Iic q) t := by
    have h3 := isolated_single h 0 htq hsing
    rwa [h0e] at h3
  have hη0 : e.η t ≠ 0 := eta_ne h t
  have hn0 : (oldLine e q).pos t ≠ 0 := by rw [hpos]; exact hη0
  obtain ⟨d1, q', hcl⟩ := cutSlit hreg htq hisot hn0
  have hsq' : t < (q':ℝ) := hcl.2.1
  have hq'q : (q':ℝ) < q := hcl.2.2.1
  obtain ⟨φe, hlx⟩ := exteriorLog hreg hq'q.le
  obtain ⟨cL, rL, gL, pL, hL⟩ := smallFace hreg hcl hisot hlx Side.left
  obtain ⟨cR, rR, gR, pR, hR⟩ := smallFace hreg hcl hisot hlx Side.right
  obtain ⟨Aa, hAa⟩ := attachEdge hreg hq'q.le hlx
  set lg : ℂ → ℂ := fun w => e.tipLog t + log (w / e.η t) with hlgd
  set O : Set ℂ := ball (e.η t) ‖e.η t‖ with hO
  have hslit : ∀ w ∈ O, w / e.η t ∈ slitPlane := by
    intro w hw
    left
    have h3 : ‖w / e.η t - 1‖ < 1 := by
      rw [div_sub_one hη0, norm_div, div_lt_one (norm_pos_iff.2 hη0), ← dist_eq_norm]
      exact hw
    have h4 := (abs_re_le_norm (w / e.η t - 1)).trans_lt h3
    rw [sub_re, one_re, abs_lt] at h4
    linarith [h4.1]
  have hlg : DifferentiableOn ℂ lg O :=
    ((differentiableOn_id.div_const _).clog hslit).const_add _
  have hexp : ∀ w ∈ O, exp (lg w) = w - 0 := by
    intro w hw
    rw [hlgd]; dsimp only
    rw [exp_add, h.exp_tip, exp_log (slitPlane_ne_zero (hslit w hw)), sub_zero,
      mul_div_cancel₀ _ hη0]
  have hz1 : e.η t + 0 ∈ O := by
    rw [add_zero]; exact mem_ball_self (norm_pos_iff.2 hη0)
  have hlgt : lg (e.η t) = e.tipLog t := by
    rw [hlgd]; dsimp only
    rw [div_self hη0, log_one, add_zero]
  have hmark : lg (e.η t + 0) = e.tipLog t + ((0:ℤ):ℂ) * (2 * π * I) := by
    rw [add_zero, hlgt]; simp
  have hfm : ∀ w ∈ halfDisk 1, f0 w - 0 ∈ e.exterior q := by
    intro w hw
    rw [sub_zero]; exact (hZball w hw).2
  have hts : τ0 0 = t := by rw [hτ0]; dsimp only; rw [mul_zero, add_zero]
  have hlim0 : ∀ x ∈ Ioo ((0:ℝ) - 1) (0 + 1),
      Tendsto f0 (𝓝[halfDisk 1] (x : ℂ)) (𝓝 (e.η (τ0 x) + 0)) := by
    intro x hx
    rw [add_zero]
    exact hf0l x (by simpa using hx)
  have hne : ∀ v ∈ Icc (q':ℝ) q, e.η t ≠ e.η v := by
    intro v hv heq
    have h3 : v = t := hsing v hv.2 heq.symm
    linarith [hv.1]
  have hu : ∀ t1 t2 : ℝ, t1 < t2 → t2 ≤ q → (oldLine e q).arg t1 t2
      = (oldLine e q).arg t1 t2 + ((0:ℤ):ℝ) * (2 * π) := by
    intro t1 t2 _ _; simp
  have hmain := N27_5.boundary_limit (U := ⊤) (b := e) (s := t) (q' := q') (q := q) hreg hq'q
    h.generated hlx hAa hL hR (pd := pd) hp (f := f0) (z0 := 0) hf0d hfm (x0 := 0)
    (by norm_num) (τ := τ0) (dir := dir) hτ0c hts hsq' one_pos hlim0 hτ0m hne
    (u := oldLine e q) (m := 0) hu hΛ0 hΛ0f (lg := lg) (O := O) isOpen_ball hlg hexp hz1 hmark
  have h0 := hmain.2 (hbad _ (Or.inr ⟨q', rfl⟩)) (hbad _ (Or.inl rfl))
  -- the logarithm of the chart is the one near the point
  have hZ0 : Z ((0:ℝ):ℂ) = (x0:ℂ) := by rw [hZreal, mul_zero, add_zero]
  have hZt0 : Tendsto Z (𝓝[halfDisk 1] ((0:ℝ):ℂ)) (𝓝[halfDisk 1] (x0:ℂ)) := by
    have h3 := hZt 0 ⟨by norm_num, by norm_num⟩
    rwa [mul_zero, add_zero] at h3
  have hf00 : Tendsto f0 (𝓝[halfDisk 1] ((0:ℝ):ℂ)) (𝓝 (e.η t)) := by
    have h3 := hf0l 0 ⟨by norm_num, by norm_num⟩
    have h4 : τ0 0 = t := hts
    rwa [h4] at h3
  have hGlg : ∀ᶠ w in 𝓝[halfDisk 1] ((0:ℝ):ℂ), lg (f0 w) = G (Z w) := by
    have h3 : Tendsto (fun w => lg (f0 w)) (𝓝[halfDisk 1] ((0:ℝ):ℂ)) (𝓝 (e.tipLog t)) := by
      have h4 : ContinuousAt lg (e.η t) :=
        hlg.continuousOn.continuousAt (isOpen_ball.mem_nhds
          (mem_ball_self (norm_pos_iff.2 hη0)))
      have h5 := h4.tendsto.comp hf00
      rwa [hlgt] at h5
    have h6 := (hGl x0 hx0).comp hZt0
    have h7 := h3.sub h6
    rw [← ht, sub_self] at h7
    have h8 := (tendsto_zero_iff_norm_tendsto_zero.1 h7).eventually
      (gt_mem_nhds Real.two_pi_pos)
    have h9 : ∀ᶠ w in 𝓝[halfDisk 1] ((0:ℝ):ℂ), f0 w ∈ O :=
      hf00.eventually (isOpen_ball.mem_nhds (mem_ball_self (norm_pos_iff.2 hη0)))
    filter_upwards [h8, h9, self_mem_nhdsWithin] with w a1 a2 a3
    have h10 : exp (lg (f0 w)) = exp (G (Z w)) := by
      rw [hexp _ a2, sub_zero, hG _ (hZball w a3).1]
    obtain ⟨m, hm⟩ := exp_eq_exp_iff_exists_int.1 h10
    simp only [Function.comp_apply] at a1
    rw [hm, add_sub_cancel_left, norm_mul, norm_intCast] at a1
    have h11 : ‖(2 * π * I : ℂ)‖ = 2 * π := by
      simp [Real.pi_pos.le, abs_of_pos Real.pi_pos]
    rw [h11] at a1
    have h12 : |(m:ℝ)| < 1 := by
      by_contra hc
      exact absurd a1 (not_lt.2 (le_mul_of_one_le_left Real.two_pi_pos.le (not_lt.1 hc)))
    have h13 : m = 0 := by
      have h14 : |m| < 1 := by exact_mod_cast h12
      exact Int.abs_lt_one_iff.1 h14
    rw [hm, h13, Int.cast_zero, zero_mul, add_zero]
  have h1' : Tendsto (fun w => e.mean pd q (F (Z w)) - pd.A * (G (Z w)).im
      - pd.b * (G (Z w)).re - pd.σ * (Φ (Z w)).im) (𝓝[halfDisk 1] ((0:ℝ):ℂ))
      (𝓝 ((if dir then -lam pd.q else lam pd.q) + pd.σ * (j * (2 * π) + K))) := by
    have h3 := h0.add_const ((if dir then -lam pd.q else lam pd.q) + pd.σ * (j * (2 * π) + K))
    rw [zero_add] at h3
    refine h3.congr' ?_
    filter_upwards [hGlg, self_mem_nhdsWithin] with w a1 a2
    rw [a1, hΛ0d w a2, sub_zero]
    simp only [Int.cast_zero, neg_zero, zero_mul, zero_add, hf0]
    ring
  have hW : Tendsto (fun w : ℂ => (w - x0) / ρ0) (𝓝[halfDisk 1] (x0:ℂ))
      (𝓝[halfDisk 1] ((0:ℝ):ℂ)) := by
    have h3 : Continuous fun w : ℂ => (w - x0) / ρ0 := by fun_prop
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h4 := h3.tendsto (x0:ℂ)
      rw [sub_self, zero_div] at h4
      rw [ofReal_zero]
      exact h4.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (x0:ℂ) hρ0)] with w a1 a2
      refine ⟨?_, ?_⟩
      · show 0 < ((w - x0) / (ρ0:ℂ)).im
        rw [div_ofReal_im, sub_im, ofReal_im, sub_zero]
        exact div_pos a1.1 hρ0
      · rw [mem_ball_zero_iff, norm_div, norm_real, Real.norm_of_nonneg hρ0.le,
          div_lt_one hρ0, ← dist_eq_norm]
        exact a2
  refine (h1'.comp hW).congr fun w => ?_
  have h3 : Z ((w - x0) / ρ0) = w := by
    rw [hZ]; dsimp only; rw [mul_div_cancel₀ _ hρ', add_sub_cancel]
  simp only [Function.comp_apply, h3]

end IGBlueprint.PrintedIV.P8d

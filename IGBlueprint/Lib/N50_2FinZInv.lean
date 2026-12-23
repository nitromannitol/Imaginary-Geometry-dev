import IGBlueprint.Lib.N50_2FinZHrm
import IGBlueprint.Lib.N50_2FinZRay
import IGBlueprint.Lib.N31_1FinN7
import IGBlueprint.Lib.N23_1Approximation

/-!
# Node 50.2, step `LastStep`: the ray from `p` is an ordinary ray

Its multiple points are multiple points of a ray from a near point, and the two traces agree away from `p`. So `null_local` applies.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N50_2Fin.LastZ

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_4Fin (Mat pos Nice)
open IGBlueprint.Lib.N31_1Fin (Joined)
open IGBlueprint.Lib.SphereRiemann (shiftH shiftH_pt)

variable {p : ℂ} {𝒱 : Ultrafilter ℂ} {e : ℂ → PlaneRay} {x : PlaneRay}

/-- The multiple points which are visited before `s` and after `s'`. -/
def Mlt (x : PlaneRay) (s s' T : ℝ) : Set ℂ := x.trace s ∩ x.η '' Icc s' T

theorem exp_nice {x : PlaneRay} (h : Nice x) (t : ℝ) : Complex.exp (x.tipLog t) = x.η t :=
  N29_1.exp_tipLog (N24_5Ray.atTip_of_generated (N29_11Fin.gen_of_nice h) t) ((N29_11Fin.logProps h).ne t)

theorem inj_nice {x : PlaneRay} (h : Nice x) : Function.Injective x.tipLog :=
  N29_1.injective_tipLog (N29_11Fin.logProps h) (N29_1.continuous_tipLog (N29_11Fin.gen_of_nice h) (N29_11Fin.logProps h).ne)

/-- The ray is constant on no interval. -/
theorem not_const' {e : PlaneRay} (h : Nice e) {a b : ℝ} (hab : a < b) : ∃ c ∈ Icc a b, e.η c ≠ e.η a := by
  by_contra! hc
  -- the logarithms differ by a continuous integer multiple of `2πi`
  have h1 : ∀ c ∈ Icc a b, Complex.exp (e.tipLog c - e.tipLog a) = 1 := fun c hh => by
    rw [Complex.exp_sub, exp_nice h, exp_nice h, hc c hh, div_self ((N29_11Fin.logProps h).ne a)]
  have h2 : Tendsto (fun c => e.tipLog c - e.tipLog a) (𝓝[>] a) (𝓝 0) := by
    have := (((N29_1.continuous_tipLog (N29_11Fin.gen_of_nice h) (N29_11Fin.logProps h).ne).sub continuous_const).tendsto (x := a) (f := fun c => e.tipLog c - e.tipLog a))
    simp only [sub_self] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h3 : ∀ᶠ c in 𝓝[>] a, ‖e.tipLog c - e.tipLog a‖ < 1 :=
    (tendsto_zero_iff_norm_tendsto_zero.1 h2).eventually_lt_const one_pos
  obtain ⟨c, hc1, hc2, hc3⟩ := (h3.and (Ioc_mem_nhdsGT hab)).exists
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 (h1 c ⟨hc2.le, hc3⟩)
  have h4 : n = 0 := by
    by_contra h0
    have h5 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs h0
    have h6 : ‖(n : ℂ) * (2 * π * Complex.I)‖ = |(n : ℝ)| * (2 * π) := by
      simp [abs_of_pos Real.pi_pos]
    rw [hn, h6] at hc1
    nlinarith [Real.pi_gt_three]
  rw [h4] at hn
  have h5 : e.tipLog c = e.tipLog a := sub_eq_zero.1 (by simpa using hn)
  exact hc2.ne' ((inj_nice h) h5)

/-- Two visits at different times are two visits of the prefix. -/
theorem visits_of_times' {e : PlaneRay} (h : Nice e) {q r s : ℝ} (hrs : r < s) (hs : s ≤ q) (he : e.η r = e.η s) :
    1 < (e.prefixTo q).visits (pt (e.η s)) := by
  obtain ⟨f, hf, hval⟩ := N23_1.prefix_raw_values (N29_11Fin.gen_of_nice h) q
  have hf0 : f 0 = pt 0 := by rw [hval]; simp [N24_5Ray.arcFun]
  have hf1 : f 1 = pt (e.η q) := by rw [hval]; norm_num [N24_5Ray.arcFun]
  have hL : 0 < Curve.clock f 1 := by
    apply lt_of_le_of_ne (N4_3Rep.clock_nonneg f 1)
    intro h0
    have hh := N4_3Rep.eq_of_clock_eq f (a := 0) (b := 1) (by simp) (by rw [N4_3Rep.clock_zero, ← h0])
    rw [hf0, hf1] at hh
    exact (N29_11Fin.logProps h).ne q (OnePoint.coe_injective hh).symm
  -- the parameter of the time `t`
  let u : ℝ → unitInterval := fun t => projIcc 0 1 zero_le_one (Real.exp (t - q))
  have hu : ∀ t ≤ q, ((u t : unitInterval) : ℝ) = Real.exp (t - q) := fun t ht => by
    simp only [u]
    rw [projIcc_of_mem _ ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by linarith)⟩]
  have hfu : ∀ t ≤ q, f (u t) = pt (e.η t) := fun t ht => by
    rw [hval, N24_5Ray.arcFun, hu t ht, ite_eq_right (not_le.2 (Real.exp_pos _)), Real.log_exp]
    congr 2; ring
  have hum : ∀ {a b : ℝ}, a ≤ b → b ≤ q → u a ≤ u b := fun {a b} hab hb => by
    rw [← Subtype.coe_le_coe, hu a (hab.trans hb), hu b hb]
    exact Real.exp_le_exp.2 (by linarith)
  have hne : N4_3Rep.Phi f (u r) ≠ N4_3Rep.Phi f (u s) := by
    intro hP
    obtain ⟨c, hc, hcr⟩ := not_const' h hrs
    have h1 := N4_3Rep.Phi_mono f (hum hc.1 (hc.2.trans hs))
    have h2 := N4_3Rep.Phi_mono f (hum hc.2 hs)
    have h3 := N4_3Rep.eq_of_Phi_eq f hL (le_antisymm (h2.trans hP.ge) h1)
    rw [hfu c (hc.2.trans hs), hfu r (hrs.le.trans hs)] at h3
    exact hcr (OnePoint.coe_injective h3)
  have hrun : ∀ t ≤ q, (e.prefixTo q).run (N4_3Rep.Phi f (u t) : unitInterval) = pt (e.η t) := fun t ht => by
    rw [hf, N1_2.run_eq_rep, N1_1.rep_ofRaw_Phi hL, hfu t ht]
  refine one_lt_encard_iff.2 ⟨N4_3Rep.Phi f (u r), N4_3Rep.Phi f (u s), ⟨Subtype.property _, ?_⟩,
    ⟨Subtype.property _, hrun s hs⟩, fun h0 => hne (Subtype.ext h0)⟩
  rw [hrun r (hrs.le.trans hs), he]

theorem ext_shift {f : SphereMap} {U : Region} (c : ℂ) (hf : Extended f disc U) : Extended (shiftH c ∘ f) disc (shiftH c '' U) := by
  refine N23_1.extended_postcompose hf fun z _ => ?_
  show DifferentiableAt ℂ (fun z : ℂ => value (shiftH c (pt z))) z
  exact (differentiableAt_id.add_const c).congr_of_eventuallyEq (Eventually.of_forall fun z => rfl)

/-- The multiple points of two separate time sets are null. -/
theorem null_mlt (hx : Rp x) (N : Nb 𝒱 e p (pos x p)) {s s' T : ℝ} (hss : s < s') {f : SphereMap} {V : Region}
    (hV : IsComp (pt '' x.trace T)ᶜ V) (hf : Extended f disc V) :
    volume {θ ∈ Icc (0 : ℝ) fullTurn | f (cpt θ) ∈ pt '' Mlt x s s' T} = 0 := by
  have hη : Continuous x.η := N24_5.continuous_η_of_generated hx.gen
  -- the distance to the start
  obtain ⟨ε, hε, hfar⟩ : ∃ ε > 0, ∀ r ∈ Icc s' T, 2 * ε ≤ ‖x.η r‖ := by
    rcases (Icc s' T).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun r hr => by rw [h] at hr; exact hr.elim⟩
    · obtain ⟨r₀, -, h0⟩ := isCompact_Icc.exists_isMinOn h hη.norm.continuousOn
      exact ⟨‖x.η r₀‖ / 2, half_pos (norm_pos_iff.2 (hx.ne r₀)), fun r hr => by
        have := isMinOn_iff.1 h0 r hr; linarith⟩
  have hcp : IsCompact (pt '' x.trace s) := (N23_1.prefix_continuum hx.gen s (hx.ne s)).1
  have hA : IsCompact (pt '' Mlt x s s' T) := by
    have h1 : pt '' Mlt x s s' T = pt '' x.trace s ∩ pt '' (x.η '' Icc s' T) := image_inter OnePoint.coe_injective
    rw [h1]
    exact hcp.inter_right ((isCompact_Icc.image hη).image OnePoint.continuous_coe).isClosed
  have hAn : ∀ z ∈ Mlt x s s' T, 2 * ε ≤ ‖z‖ := by rintro _ ⟨-, r, hr, rfl⟩; exact hfar r hr
  refine null_local (N := pt '' {z : ℂ | ε < ‖z‖}) hf hA (OnePoint.isOpenMap_coe _ (isOpen_lt continuous_const continuous_norm))
    (image_mono fun z hz => by have := hAn z hz; show ε < ‖z‖; linarith) (by rintro ⟨z, -, hz⟩; exact OnePoint.coe_ne_infty z hz) fun W hW hWV => ?_
  obtain ⟨w, ⟨a, b, ⟨φ, hφ⟩, ha, hb⟩, hw, hn⟩ := ((N.join (ε / 2) (half_pos hε)).and ((show ∀ᶠ w in (𝒱 : Filter ℂ), w ∈ ball p (ε / 2) from N.lim (ball_mem_nhds p (half_pos hε))).and N.nice)).exists
  have F := N29_11Fin.gen_of_nice hn
  have hφ' : ∀ r : Ici a, (e w).η (φ r) + w = x.η r + p := hφ
  have ha' : ∀ r ≤ a, ‖x.η r‖ < ε / 2 := fun r hr => by
    have := ha r hr
    rwa [mem_ball, dist_eq_norm, show pos x p r - p = x.η r by unfold pos; ring] at this
  have hw' : ‖w - p‖ < ε / 2 := by rwa [mem_ball, dist_eq_norm] at hw
  -- the case of an empty set
  rcases le_total T a with hTa | haT
  · have h0 : Mlt x s s' T = ∅ := eq_empty_of_forall_notMem fun z hz => by
      have h1 := hAn z hz
      obtain ⟨-, r, hr, rfl⟩ := hz
      have := ha' r (hr.2.trans hTa); linarith
    refine ⟨V, f, pt 0, hWV.trans inter_subset_left, by rw [h0, image_empty]; exact empty_subset _, fun h => ?_, hf, by rw [h0, image_empty]; simp⟩
    obtain ⟨z, -, rfl⟩ := hV
    exact connectedComponentIn_subset _ _ h ⟨0, mem_insert _ _, rfl⟩
  set T' : ℝ := ((φ ⟨T, haT⟩ : Ici b) : ℝ) with hT'
  -- the domain of the near ray
  obtain ⟨y₀, hy₀⟩ := hW.2.nonempty
  set τ := shiftH (w - p) with hτ
  have key : ∀ y ∈ W, τ.symm y ∈ (pt '' (e w).trace T')ᶜ := by
    rintro y hy ⟨v, hv, ev⟩
    have e1 : y = pt (v + (w - p)) := by rw [← shiftH_pt, ← hτ, ev, τ.apply_symm_apply]
    obtain ⟨h1, z, hz, h2⟩ := hWV hy
    have h3 : z = v + (w - p) := OnePoint.coe_injective (h2.trans e1)
    have hz : ε < ‖v + (w - p)‖ := h3 ▸ hz
    rcases hv with rfl | ⟨r, hr, rfl⟩
    · rw [zero_add] at hz; linarith
    rcases le_total r b with hrb | hrb
    · have := hb r hrb
      rw [mem_ball, dist_eq_norm, show pos (e w) w r - p = (e w).η r + (w - p) by unfold pos; ring] at this
      linarith
    · set r₀ := φ.symm ⟨r, hrb⟩ with hr₀
      have e2 : φ r₀ = ⟨r, hrb⟩ := φ.apply_symm_apply _
      have e3 := hφ' r₀
      rw [e2] at e3
      have h4 : r₀ ≤ ⟨T, haT⟩ := by rw [← φ.le_iff_le, e2]; exact hr
      obtain ⟨y₁, -, rfl⟩ := hV
      refine connectedComponentIn_subset _ _ h1 ⟨x.η r₀, mem_insert_of_mem _ ⟨r₀, h4, rfl⟩, ?_⟩
      rw [e1]
      show pt (x.η r₀) = pt ((e w).η r + (w - p))
      congr 1
      have e3 : (e w).η r + w = x.η r₀ + p := e3
      linear_combination -e3
  have hmul : ∀ z ∈ Mlt x s s' T, 1 < ((e w).prefixTo T').visits (pt (z - (w - p))) := by
    rintro _ ⟨h1, r', hr', rfl⟩
    have h2 := hfar r' hr'
    rcases h1 with h1 | ⟨r, hr, h1⟩
    · rw [h1, norm_zero] at h2; linarith
    have hr : r ≤ s := hr
    have a1 : a ≤ r := by by_contra h; have := ha' r (not_le.1 h).le; rw [h1] at this; linarith
    have a2 : a ≤ r' := a1.trans (hr.trans (hss.le.trans hr'.1))
    have a3 : (φ ⟨r, a1⟩ : ℝ) < φ ⟨r', a2⟩ := φ.strictMono (show r < r' from hr.trans_lt (hss.trans_le hr'.1))
    have a4 : (φ ⟨r', a2⟩ : ℝ) ≤ T' := φ.monotone (show (⟨r', a2⟩ : Ici a) ≤ ⟨T, haT⟩ from hr'.2)
    have a5 := hφ' ⟨r, a1⟩
    have a6 := hφ' ⟨r', a2⟩
    have a5 : (e w).η (φ ⟨r, a1⟩) + w = x.η r + p := a5
    have a6 : (e w).η (φ ⟨r', a2⟩) + w = x.η r' + p := a6
    rw [show x.η r' - (w - p) = (e w).η (φ ⟨r', a2⟩) by linear_combination -a6]
    exact visits_of_times' hn a3 a4 (by rw [h1] at a5; exact add_right_cancel (a5.trans a6.symm))
  set V'' := connectedComponentIn (pt '' (e w).trace T')ᶜ (τ.symm y₀) with hV''
  have hc : IsComp (pt '' (e w).trace T')ᶜ V'' := ⟨_, key _ hy₀, rfl⟩
  have hinv := ((hn.ord T').2.2 T' le_rfl).2 V'' (by rw [N23_1.prefix_trace_eq F]; exact hc)
  obtain ⟨g, hg⟩ := hinv.1
  refine ⟨τ '' V'', τ ∘ g, τ (pt 0), ?_, ?_, ?_, ext_shift _ hg, measure_mono_null ?_ (hinv.2 g hg)⟩
  · have h1 : τ.symm '' W ⊆ V'' := (hW.2.isPreconnected.image _ τ.symm.continuous.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem _ hy₀) (by rintro _ ⟨y, hy, rfl⟩; exact key y hy)
    exact fun y hy => ⟨τ.symm y, h1 (mem_image_of_mem _ hy), τ.apply_symm_apply y⟩
  · rintro _ ⟨z, hz, rfl⟩ ⟨y, hy, e1⟩
    have h1 : y = pt (z - (w - p)) := τ.injective (e1.trans (by rw [hτ, shiftH_pt, sub_add_cancel]))
    have h2 := hmul z hz
    have h3 : (((e w).prefixTo T').times (pt (z - (w - p)))).Nonempty := by
      refine nonempty_iff_ne_empty.2 fun h => ?_
      rw [Curve.visits, h, encard_empty] at h2; exact absurd h2 (by simp)
    obtain ⟨t, ht, e2⟩ := h3
    have h4 : y ∈ ((e w).prefixTo T').trace := ⟨t, ht, e2.trans h1.symm⟩
    rw [N23_1.prefix_trace_eq F] at h4
    exact connectedComponentIn_subset _ _ hy h4
  · rintro ⟨y, hy, e1⟩
    rw [τ.injective e1] at hy
    exact connectedComponentIn_subset _ _ hy ⟨0, mem_insert _ _, rfl⟩
  · rintro θ ⟨hθ, z, hz, e1⟩
    have h1 : g (cpt θ) = pt (z - (w - p)) := τ.injective (e1.symm.trans (by rw [hτ, shiftH_pt, sub_add_cancel]))
    refine ⟨hθ, ?_⟩
    rw [h1]; exact hmul z hz

/-- **The ray from `p` is ordinary.** -/
theorem Rp.ord (hx : Rp x) (N : Nb 𝒱 e p (pos x p)) (T : ℝ) : x.ordinaryTo T := by
  have L := hx.lg N 0
  refine ⟨N23_1.noCross_of_generated hx.gen T, ⟨_, L.prop.cont.continuousOn, L.prop.inj.injOn, fun t _ => by
    rw [L.exp]; unfold pos; ring⟩, fun t _ => ⟨hx.ne t, fun V hV => ?_⟩⟩
  rw [N23_1.prefix_trace_eq hx.gen] at hV
  refine ⟨N23_1.exists_prefix_chart hx.gen t (hx.ne t) hV, fun f hf => ?_⟩
  have h1 : volume (⋃ s : ℚ, ⋃ s' : ℚ, ⋃ (_ : (s : ℝ) < s'), {θ ∈ Icc (0 : ℝ) fullTurn | f (cpt θ) ∈ pt '' Mlt x s s' t}) = 0 :=
    measure_iUnion_null fun s => measure_iUnion_null fun s' => measure_iUnion_null fun h => null_mlt hx N h hV hf
  refine measure_mono_null ?_ h1
  rintro θ ⟨hθ, h2⟩
  obtain ⟨u, v, huv, hv, e1, e2⟩ := N23_1.exists_ordered_repeat hx.gen hx.ne h2
  obtain ⟨s, h3, h4⟩ := exists_rat_btwn huv
  obtain ⟨s', h5, h6⟩ := exists_rat_btwn h4
  refine mem_iUnion.2 ⟨s, mem_iUnion.2 ⟨s', mem_iUnion.2 ⟨h5, hθ, x.η v, ⟨mem_insert_of_mem _ ⟨u, h3.le, OnePoint.coe_injective (e1.trans e2.symm)⟩, v, ⟨h6.le, hv⟩, rfl⟩, e2⟩⟩⟩

/-- **The ray from `p` is a good ray.** -/
theorem Rp.nice (hx : Rp x) (N : Nb 𝒱 e p (pos x p)) : Nice x := by
  refine ⟨N25_1Fin.full_of hx.can hx.st fun V U h => ?_, hx.ord N, hx.top⟩
  have hb : Bornology.IsBounded (points V) := h.1.isBounded.subset subset_closure
  exact (hx.top.eventually (Bornology.isBounded_def.1 hb)).exists

end IGBlueprint.Lib.N50_2Fin.LastZ

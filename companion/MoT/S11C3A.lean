import MoT.S13KC

/-!
# 11.C3, part A: the field in a chart which is close to the identity

`push_tendsto`: if conformal maps `ψ n : ℍ → ℍ` converge to the identity locally uniformly, then `(h ∘ ψ n + Q log |(ψ n)'|, φ) = (h, χ n) + c n`
for every field `h`, with tests `χ n → φ` carried by one compact set and numbers `c n → 0`.
-/

set_option autoImplicit false
noncomputable section

open Set Metric Filter Topology Function MeasureTheory IGBlueprint
open SupercriticalConformalCovariance.GM24
open scoped ContDiff Distributions Classical

namespace MoT.S11C3

/-- A map close to the identity on a disk covers the centre, near the centre. -/
theorem exists_preimage {ψ : ℂ → ℂ} {y : ℂ} {r δ : ℝ} (hr : 0 < r) (hδ : 4 * δ < r) (hd : DifferentiableOn ℂ ψ (closedBall y r))
    (h : ∀ z ∈ closedBall y r, ‖ψ z - z‖ ≤ δ) : ∃ z ∈ closedBall y r, ψ z = y := by
  have hy := h y (mem_closedBall_self hr.le)
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hy
  have hc : DiffContOnCl ℂ ψ (ball y r) :=
    DifferentiableOn.diffContOnCl (by rwa [closure_ball _ hr.ne'])
  have hs : ∀ z ∈ sphere y r, r - 2 * δ ≤ ‖ψ z - ψ y‖ := fun z hz => by
    have h1 := h z (sphere_subset_closedBall hz)
    have h2 : ‖z - y‖ = r := by rw [← dist_eq_norm]; exact hz
    have h3 : z - y = (ψ z - ψ y) - (ψ z - z) + (ψ y - y) := by ring
    have h4 : ‖z - y‖ ≤ ‖ψ z - ψ y‖ + ‖ψ z - z‖ + ‖ψ y - y‖ := by
      rw [h3]; exact (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    linarith
  have hnc : ∃ᶠ z in 𝓝 y, ψ z ≠ ψ y := by
    intro hev
    have hball : closedBall y r ∈ 𝓝 y := closedBall_mem_nhds _ hr
    have han : AnalyticOnNhd ℂ ψ (ball y r) := (hd.mono ball_subset_closedBall).analyticOnNhd isOpen_ball
    have he : EqOn ψ (fun _ => ψ y) (ball y r) :=
      han.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const (convex_ball _ _).isPreconnected (mem_ball_self hr)
        (hev.mono fun z hz => not_not.1 hz)
    have hz : y + ((3 / 4 * r : ℝ) : ℂ) ∈ ball y r := by
      rw [mem_ball_iff_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith
    have h1 := h _ (ball_subset_closedBall hz)
    rw [he hz] at h1
    have h2 : ((3 / 4 * r : ℝ) : ℂ) = (ψ y - y) - (ψ y - (y + ((3 / 4 * r : ℝ) : ℂ))) := by ring
    have h3 : 3 / 4 * r ≤ ‖ψ y - y‖ + ‖ψ y - (y + ((3 / 4 * r : ℝ) : ℂ))‖ := by
      refine le_trans ?_ (norm_sub_le _ _)
      rw [← h2, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  have key := hc.ball_subset_image_closedBall hr hs hnc
  have hy' : y ∈ ball (ψ y) ((r - 2 * δ) / 2) := by
    rw [mem_ball_iff_norm, norm_sub_rev]; linarith
  exact key hy'

/-- **The pushed tests.** -/
theorem push_tendsto (γ : ℝ) (φ : HTest) {O : Set ℂ} (hO : IsOpen O) (hφO : tsupport φ ⊆ O) :
    ∃ K : Set ℂ, IsCompact K ∧ K ⊆ points hWin ∩ O ∧ (∀ x ∉ K, φ x = 0) ∧ ∀ {ψ : ℕ → ℂ → ℂ}, (∀ n, Conf (ψ n) hWin hWin) →
      TendstoLocallyUniformlyOn ψ id atTop (points hWin) → ∃ (χ : ℕ → HTest) (c : ℕ → ℝ),
      (∀ n (h : HField), chg γ hWin (ψ n) h φ = h (χ n) + c n) ∧ (∀ᶠ n in atTop, ∀ x ∉ K, χ n x = 0) ∧
      (∀ k : ℕ, TendstoUniformly (fun n => iteratedFDeriv ℝ k (χ n)) (iteratedFDeriv ℝ k φ) atTop) ∧ Tendsto c atTop (𝓝 0) := by
  -- the supports
  have hL : IsCompact (tsupport φ) := φ.hasCompactSupport
  have hφU : tsupport φ ⊆ points hWin := φ.tsupport_subset
  have hOo : IsOpen (points hWin ∩ O) := hWin.isOpen.inter hO
  obtain ⟨δ, hδ, hδ'⟩ := hL.exists_cthickening_subset_open hOo (subset_inter hφU hφO)
  set K := cthickening (δ / 4) (tsupport φ) with hKdef
  set s := thickening (δ / 2) (tsupport φ) with hsdef
  have hKc : IsCompact K := hL.cthickening
  have hKs : K ⊆ s := cthickening_subset_thickening' (by linarith) (by linarith) _
  have hKO : K ⊆ points hWin ∩ O := (cthickening_mono (by linarith) _).trans hδ'
  have hs : IsOpen s := isOpen_thickening
  have hsupp₀ : ∀ x ∉ K, φ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun hz' => hx (self_subset_cthickening _ hz')
  refine ⟨K, hKc, hKO, hsupp₀, fun {ψ} hψ hc => ?_⟩
  have hψ₀ : Conf (id : ℂ → ℂ) hWin hWin := ⟨differentiableOn_id, injOn_id _, mapsTo_id _⟩
  choose P hP _ hPf using fun n => Lib.PlaneTurn.pullAdd_formula_with_testValues (hψ n).diff (hψ n).inj (hψ n).maps
  have hpair : Tendsto (fun n => ∫ z, corr γ (ψ n) z * φ z) atTop (𝓝 0) := by
    have h0 : ∫ z, corr γ id z * φ z = 0 := by
      have : (fun z => corr γ id z * φ z) = fun _ => 0 := by
        funext z; simp [corr]
      rw [this, integral_zero]
    have := Lib.N29_7Fin.pair_tendsto hWin.isOpen (fun n => (hψ n).corr_cont γ) (S13K.corr_converge γ hψ hψ₀ hc) (φ := asTest ⊤ φ)
      (by have e : ⇑(asTest ⊤ φ) = ⇑φ := funext fun z => Lib.N4_7.asTest_apply le_top φ z
          rw [e]; exact φ.tsupport_subset)
    simp only [Lib.N4_7.asTest_apply le_top] at this
    rwa [h0] at this
  have hcK := (tendstoLocallyUniformlyOn_iff_forall_isCompact hWin.isOpen).1 hc _ (hδ'.trans inter_subset_left) hL.cthickening
  have hsb : ∀ y ∈ s, ∀ r ≤ δ / 2, closedBall y r ⊆ cthickening δ (tsupport φ) := by
    intro y hy r hr z hz
    obtain ⟨x, hx, hxy⟩ := mem_thickening_iff.1 hy
    refine mem_cthickening_of_dist_le z x _ _ hx ?_
    have := mem_closedBall.1 hz
    linarith [dist_triangle z y x]
  -- the inverse maps
  have hback : ∀ r > 0, r ≤ δ / 2 → ∀ᶠ n in atTop, ∀ y ∈ s, y ∈ ψ n '' points hWin ∧ ‖invFunOn (ψ n) (points hWin) y - y‖ ≤ r := by
    intro r hr hr'
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 hcK (r / 5) (by linarith)] with n hn y hy
    have hb := hsb y hy r hr'
    have hb' : closedBall y r ⊆ points hWin := hb.trans (hδ'.trans inter_subset_left)
    obtain ⟨z, hz, e⟩ := exists_preimage (ψ := ψ n) hr (δ := r / 5) (by linarith) ((hψ n).diff.mono hb') fun z hz => by
      have := (hn z (hb hz)).le
      rwa [dist_comm, dist_eq_norm] at this
    refine ⟨⟨z, hb' hz, e⟩, ?_⟩
    rw [← e, (hψ n).inj.leftInvOn_invFunOn (hb' hz), e, ← dist_eq_norm]
    exact hz
  have inv0 : ∀ {f : ℂ → ℂ}, Conf f hWin hWin → DifferentiableOn ℂ (invFunOn f (points hWin)) (f '' points hWin) := by
    rintro f hf _ ⟨z, hz, rfl⟩
    exact (QuantumZipper.CA.Koebe.hasDerivAt_invFunOn_of_injOn hWin.isOpen hf.diff hf.inj hz).differentiableAt.differentiableWithinAt
  have hsub : ∀ᶠ n in atTop, s ⊆ ψ n '' points hWin := (hback (δ / 2) (by linarith) le_rfl).mono fun n hn y hy => (hn y hy).1
  have hsupp : ∀ᶠ n in atTop, ∀ x ∉ K, P n φ x = 0 := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 hcK (δ / 4) (by linarith)] with n hn x hx
    rw [hP]
    by_cases hx' : x ∈ ψ n '' points hWin
    · rw [indicator_of_mem hx']
      obtain ⟨z, hz, rfl⟩ := hx'
      rw [(hψ n).inj.leftInvOn_invFunOn hz]
      have : z ∉ tsupport φ := fun hz' => hx (mem_cthickening_of_dist_le _ _ _ _ hz' (by
        rw [dist_comm]; exact (hn z (self_subset_cthickening _ hz')).le))
      rw [image_eq_zero_of_notMem_tsupport this, mul_zero]
    · exact indicator_of_notMem hx' _
  have hgd : ∀ᶠ n in atTop, DifferentiableOn ℂ (invFunOn (ψ n) (points hWin)) s := hsub.mono fun n hn => (inv0 (hψ n)).mono hn
  have hgc : TendstoLocallyUniformlyOn (fun n => invFunOn (ψ n) (points hWin)) id atTop s := by
    refine TendstoUniformlyOn.tendstoLocallyUniformlyOn (Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_)
    filter_upwards [hback (min (ε / 2) (δ / 2)) (lt_min (by linarith) (by linarith)) (min_le_right _ _)] with n hn y hy
    rw [dist_comm, dist_eq_norm]
    exact ((hn y hy).2.trans (min_le_left _ _)).trans_lt (by linarith)
  have hu : ∀ k, UConv (fun n => ⇑(P n φ)) (⇑φ) s k := fun k => by
    have h1 := S13K.uconv_push hs hgd hgc φ.contDiff k
    refine uconv_congr hs h1 ?_ fun y _ => by simp
    filter_upwards [hsub] with n hn y hy
    simp only [hP]; rw [indicator_of_mem (hn hy)]
  have hz : ∀ {g : ℂ → ℝ}, (∀ x ∉ K, g x = 0) → ∀ k : ℕ, ∀ x ∉ K, iteratedFDeriv ℝ k g x = 0 := by
    intro g hg k x hx
    have he : g =ᶠ[𝓝 x] fun _ => (0 : ℝ) := Filter.eventuallyEq_of_mem (hKc.isClosed.isOpen_compl.mem_nhds hx) fun y hy => hg y hy
    rw [(he.iteratedFDeriv ℝ k).eq_of_nhds, iteratedFDeriv_fun_zero]
    rfl
  refine ⟨fun n => P n φ, fun n => ∫ z, corr γ (ψ n) z * φ z, fun n h => hPf n _ ((hψ n).corr_cont γ) h φ, hsupp, fun k => ?_, hpair⟩
  have hk := hu k K hKc hKs
  rw [Metric.tendstoUniformly_iff]
  rw [Metric.tendstoUniformlyOn_iff] at hk
  intro ε hε
  filter_upwards [hk ε hε, hsupp] with n hn hn' x
  by_cases hx : x ∈ K
  · exact hn x hx
  · rw [hz hsupp₀ k x hx, hz hn' k x hx, dist_self]
    exact hε

/-- **The oscillation events.** The fields `h` for which some chart `ψ` close to the identity changes `(h, φ)` by more than `ε` lie in one
of the events `B n`, which decrease to the empty event and are read from the field on radius `R`. -/
theorem oscillation (γ : ℝ) (φ : HTest) {O : Set ℂ} (hO : IsOpen O) (hφO : tsupport φ ⊆ O) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℕ → Set HField, (∀ n, MeasurableSet (B n)) ∧ Antitone B ∧ ⋂ n, B n = ∅ ∧
      (∀ n (h h' : HField), (∀ g : HTest, tsupport g ⊆ O → h g = h' g) → h ∈ B n → h' ∈ B n) ∧
      ∀ n, ∃ m : ℕ, ∀ ψ : ℂ → ℂ, Conf ψ hWin hWin → (∀ z ∈ H, ‖z‖ ≤ m → ‖ψ z - z‖ ≤ 1 / ((m : ℝ) + 1)) →
        ∀ h : HField, ε < |chg γ hWin ψ h φ - h φ| → h ∈ B n := by
  obtain ⟨K, hK, hKO, hφ0, hpush⟩ := push_tendsto γ φ hO hφO
  let K' : TopologicalSpace.Compacts ℂ := ⟨K, hK⟩
  have hKU : (K' : Set ℂ) ⊆ (hWin : Set ℂ) := hKO.trans inter_subset_left
  let toK : (g : HTest) → (∀ x ∉ K, g x = 0) → 𝓓^{⊤}_{K'}(ℂ, ℝ) := fun g hg =>
    { toFun := g, contDiff' := g.contDiff, zero_on_compl' := fun x hx => hg x hx }
  let ι : 𝓓^{⊤}_{K'}(ℂ, ℝ) → HTest := TestFunction.ofSupportedIn hKU
  have hι : Continuous ι := TestFunction.continuous_ofSupportedIn hKU
  have hιK : ∀ g hg, ι (toK g hg) = g := fun g hg => by ext x; rfl
  let X := 𝓓^{⊤}_{K'}(ℂ, ℝ) × ℝ
  let x₀ : X := (toK φ hφ0, 0)
  let f : HField → X → ℝ := fun h x => |h (ι x.1) + x.2 - h φ|
  have hf : ∀ h, Continuous (f h) := fun h =>
    ((((map_continuous h).comp (hι.comp continuous_fst)).add continuous_snd).sub continuous_const).abs
  have hf0 : ∀ h, f h x₀ = 0 := fun h => by simp only [f, x₀, hιK, add_zero, sub_self, abs_zero]
  obtain ⟨U, hU⟩ := (𝓝 x₀).exists_antitone_basis
  have hx₀ : ∀ n, x₀ ∈ U n := fun n => mem_of_mem_nhds (hU.1.mem_of_mem trivial)
  refine ⟨fun n => {h | ∃ x ∈ U n, ε < f h x}, fun n => ?_, fun n m hnm h => ?_, ?_, fun n h h' he => ?_, fun n => ?_⟩
  · have : Nonempty (U n) := ⟨⟨x₀, hx₀ n⟩⟩
    have e : {h : HField | ∃ x ∈ U n, ε < f h x} = ⋃ k : ℕ, {h | ε < f h (TopologicalSpace.denseSeq (U n) k)} := by
      ext h
      simp only [mem_ofPred_eq, mem_iUnion]
      constructor
      · rintro ⟨x, hx, h1⟩
        have ho : IsOpen {y : U n | ε < f h y} := isOpen_lt continuous_const ((hf h).comp continuous_subtype_val)
        obtain ⟨k, h2⟩ := (TopologicalSpace.denseRange_denseSeq (U n)).exists_mem_open ho ⟨⟨x, hx⟩, h1⟩
        exact ⟨k, h2⟩
      · rintro ⟨k, hk⟩
        exact ⟨_, (TopologicalSpace.denseSeq (U n) k).2, hk⟩
    show MeasurableSet {h : HField | ∃ x ∈ U n, ε < f h x}
    rw [e]
    refine MeasurableSet.iUnion fun k => measurableSet_lt measurable_const ?_
    exact (((Lib.N25_2.measurable_eval _).add_const _).sub (Lib.N25_2.measurable_eval φ)).norm
  · rintro ⟨x, hx, h1⟩; exact ⟨x, hU.2 hnm hx, h1⟩
  · refine eq_empty_of_forall_notMem fun h hh => ?_
    have h1 : {x | f h x < ε} ∈ 𝓝 x₀ := (hf h).continuousAt.eventually_lt continuousAt_const (by rw [hf0]; exact hε)
    obtain ⟨n, -, hn⟩ := hU.1.mem_iff.1 h1
    obtain ⟨x, hx, h2⟩ := mem_iInter.1 hh n
    exact lt_asymm h2 (hn hx)
  · rintro ⟨x, hx, h1⟩
    refine ⟨x, hx, ?_⟩
    have e1 : h (ι x.1) = h' (ι x.1) := by
      refine he _ ((closure_minimal (fun y hy => ?_) hK.isClosed).trans (hKO.trans inter_subset_right))
      by_contra hc
      exact hy (x.1.zero_on_compl hc)
    show ε < |h' (ι x.1) + x.2 - h' φ|
    rw [← e1, ← he φ hφO]; exact h1
  · by_contra hn
    push Not at hn
    choose ψ h1 h2 h h3 h4 using hn
    have hcv : TendstoLocallyUniformlyOn ψ id atTop (points hWin) := by
      refine (tendstoLocallyUniformlyOn_iff_forall_isCompact hWin.isOpen).2 fun L hL hLc => Metric.tendstoUniformlyOn_iff.2 fun e he => ?_
      obtain ⟨C, hC⟩ := hLc.isBounded.exists_norm_le
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop C,
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds he)] with m hm hm' z hz
      rw [dist_comm, dist_eq_norm]
      exact (h2 m z (hL hz) ((hC z hz).trans hm)).trans_lt hm'
    obtain ⟨χ, c, e1, e2, e3, e4⟩ := hpush h1 hcv
    let G : ℕ → 𝓓^{⊤}_{K'}(ℂ, ℝ) := fun m => if hm : ∀ x ∉ K, χ m x = 0 then toK (χ m) hm else 0
    have hG : ∀ᶠ m in atTop, ι (G m) = χ m ∧ ⇑(G m) = ⇑(χ m) := e2.mono fun m hm => by
      simp only [G, dite_eq_left hm]
      exact ⟨hιK _ _, rfl⟩
    have hT : Tendsto G atTop (𝓝 (toK φ hφ0)) := by
      refine tendsto_supportedIn_of_uniform fun i => ?_
      rw [Metric.tendstoUniformly_iff]
      intro e he
      filter_upwards [Metric.tendstoUniformly_iff.1 (e3 i) e he, hG] with m hm hm' x
      rw [hm'.2]
      exact hm x
    have hX : Tendsto (fun m => ((G m, c m) : X)) atTop (𝓝 x₀) := hT.prodMk_nhds e4
    obtain ⟨m, hm, hm'⟩ := ((hX.eventually (hU.1.mem_of_mem (i := n) trivial)).and hG).exists
    refine h4 m ⟨_, hm, ?_⟩
    show ε < |h m (ι (G m)) + c m - h m φ|
    rw [hm'.1, ← e1]; exact h3 m

end MoT.S11C3

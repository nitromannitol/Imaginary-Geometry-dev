import IGBlueprint.Lib.N14_1FinTrcFwdCen
import IGBlueprint.Lib.N9_3FinWalks

/-!
# The gate lemma: an embedding of the half plane with a cut

`Cap m`: the map `m` embeds the closed half plane, the open segment `(-1, 1)` goes into the open half plane and the other real points go to
the boundary. So `m` is the chart of the part of the half plane beyond the crosscut `m [-1, 1]`.

* `Cap.rel`: near a point off the cut the closed half plane is in the image.
* `Cap.stay`: a connected set which meets the image and avoids the cut is in the image.
* `Cap.comp`: the image is a component of the complement of the cut.
* `Cap.reach`: a point outside the image is joined to the cut outside the image.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology
open scoped Real

namespace IGBlueprint.Lib.N14_1FinTrcFwd
open IGBlueprint
open IGBlueprint.Lib.N9_3Fin (Cht)
open QuantumZipper (H)

/-! ### Small connected neighbourhoods in the half plane -/

theorem far_conn (R : ℝ) : IsPreconnected ({z : ℂ | R < ‖z‖} ∩ H) := by
  refine isPreconnected_of_forall (⟨0, |R| + 1⟩ : ℂ) fun z hz => ?_
  have h1 : IsPreconnected {w : ℂ | w.re = z.re ∧ z.im ≤ w.im} :=
    ((convex_hyperplane Complex.reLm.isLinear _).inter (convex_halfSpace_ge Complex.imLm.isLinear _)).isPreconnected
  have h2 : IsPreconnected {w : ℂ | |R| < w.im} := (convex_halfSpace_gt Complex.imLm.isLinear _).isPreconnected
  have hz0 : 0 < z.im := hz.2
  refine ⟨{w : ℂ | w.re = z.re ∧ z.im ≤ w.im} ∪ {w : ℂ | |R| < w.im}, ?_, Or.inr (show |R| < |R| + 1 by linarith), Or.inl ⟨rfl, le_rfl⟩, ?_⟩
  · rintro w (⟨h3, h4⟩ | h3)
    · refine ⟨show R < ‖w‖ from lt_of_lt_of_le hz.1 ?_, hz0.trans_le h4⟩
      rw [Complex.norm_def, Complex.norm_def]
      refine Real.sqrt_le_sqrt ?_
      rw [Complex.normSq_apply, Complex.normSq_apply, h3]; nlinarith
    · have h3' : |R| < w.im := h3
      exact ⟨((le_abs_self R).trans_lt h3').trans_le ((le_abs_self _).trans (Complex.abs_im_le_norm w)), (abs_nonneg R).trans_lt h3'⟩
  · refine IsPreconnected.union (⟨z.re, max z.im (|R| + 1)⟩ : ℂ) ⟨rfl, le_max_left _ _⟩ ?_ h1 h2
    show |R| < max z.im (|R| + 1)
    exact lt_max_of_lt_right (by linarith)

theorem half_conn (x : Sph) {O : Set Sph} (hO : IsOpen O) (hx : x ∈ O) : ∃ V, IsOpen V ∧ x ∈ V ∧ V ⊆ O ∧ IsPreconnected (V ∩ half) := by
  induction x using OnePoint.rec with
  | infty =>
    have hK := ((OnePoint.isOpen_def.1 hO).1 hx).isBounded
    obtain ⟨R, hR⟩ := hK.subset_closedBall 0
    have h1 : IsOpen (pt '' closedBall (0:ℂ) R)ᶜ := (OnePoint.isClosed_image_coe.2 ⟨isClosed_closedBall, isCompact_closedBall 0 R⟩).isOpen_compl
    refine ⟨_, h1, fun ⟨w, _, hw⟩ => OnePoint.coe_ne_infty w hw, fun p hp => ?_, ?_⟩
    · induction p using OnePoint.rec with
      | infty => exact hx
      | coe z =>
        by_contra hn
        exact hp ⟨z, hR hn, rfl⟩
    · have e : (pt '' closedBall (0:ℂ) R)ᶜ ∩ half = pt '' ({z : ℂ | R < ‖z‖} ∩ H) := by
        ext p; constructor
        · rintro ⟨h2, z, hz, rfl⟩
          exact ⟨z, ⟨not_le.1 fun h3 => h2 ⟨z, mem_closedBall_zero_iff.2 h3, rfl⟩, hz⟩, rfl⟩
        · rintro ⟨z, ⟨h2, hz⟩, rfl⟩
          refine ⟨?_, z, hz, rfl⟩
          rintro ⟨w, hw, e⟩
          rw [OnePoint.coe_injective e] at hw
          exact absurd h2 (not_lt.2 (mem_closedBall_zero_iff.1 hw))
      rw [e]
      exact (far_conn R).image _ OnePoint.continuous_coe.continuousOn
  | coe w =>
    obtain ⟨ε, hε, h2⟩ := Metric.isOpen_iff.1 (hO.preimage OnePoint.continuous_coe) w hx
    refine ⟨pt '' ball w ε, OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball, ⟨w, mem_ball_self hε, rfl⟩, image_subset_iff.2 h2, ?_⟩
    have e : pt '' ball w ε ∩ half = pt '' (ball w ε ∩ H) := (image_inter OnePoint.coe_injective).symm
    rw [e]
    exact ((convex_ball w ε).inter (convex_halfSpace_im_gt 0)).isPreconnected.image _ OnePoint.continuous_coe.continuousOn

/-! ### Embeddings with a cut -/

theorem isOpen_half : IsOpen (half : Set Sph) := N1_1.isOpen_half

theorem real_closed (x : ℝ) : realPt x ∈ closure half := N6_1.pt_mem_closure_half' (by simp)

theorem real_not (x : ℝ) : realPt x ∉ half := fun h => by
  have := N17_2Chart.mem_half.1 h
  exact absurd (show 0 < (x : ℂ).im from this) (by simp)

theorem pole_not : pole ∉ half := fun ⟨w, _, hw⟩ => OnePoint.coe_ne_infty w hw

/-- The points of the closed half plane. -/
theorem half_cases {p : Sph} (hp : p ∈ closure half) : p ∈ half ∨ p = pole ∨ ∃ x : ℝ, p = realPt x := by
  induction p using OnePoint.rec with
  | infty => exact .inr (.inl rfl)
  | coe z =>
    have h := N6_3Fin.closure_half_coe hp
    rcases h.lt_or_eq with h1 | h1
    · exact .inl ⟨z, h1, rfl⟩
    · exact .inr (.inr ⟨z.re, congrArg pt (Complex.ext rfl (by simpa using h1.symm))⟩)

/-- The cut in the half plane. -/
def Ct : Set Sph := realPt '' Icc (-1) 1

theorem Ct_compact : IsCompact Ct := isCompact_Icc.image (OnePoint.continuous_coe.comp Complex.continuous_ofReal)

theorem Ct_sub : Ct ⊆ closure half := by rintro _ ⟨x, _, rfl⟩; exact real_closed x

theorem Ct_not {p : Sph} (hp : p ∈ Ct) : p ∉ half := by obtain ⟨x, _, rfl⟩ := hp; exact real_not x

/-- An embedding of the closed half plane with a cut. -/
structure Cap (m : SphereMap) : Prop where
  cht : Cht m
  cut : ∀ x : ℝ, |x| < 1 → m (realPt x) ∈ half
  bank : ∀ x : ℝ, 1 ≤ |x| → m (realPt x) ∉ half
  top : m pole ∉ half

namespace Cap
variable {m : SphereMap}

theorem closed (h : Cap m) : IsClosed (m '' closure half) := (isClosed_closure.isCompact.image_of_continuousOn h.cht.cont).isClosed

theorem cclosed (h : Cap m) : IsClosed (m '' Ct) := (Ct_compact.image_of_continuousOn (h.cht.cont.mono Ct_sub)).isClosed

theorem mem_ct (h : Cap m) {p : Sph} (hp : p ∈ closure half) : m p ∈ m '' Ct ↔ p ∈ Ct :=
  ⟨fun ⟨_, hq, e⟩ => h.cht.inj (Ct_sub hq) hp e ▸ hq, mem_image_of_mem m⟩

/-- The points which go into the open half plane. -/
theorem half_iff (h : Cap m) {p : Sph} (hp : p ∈ closure half) (hc : p ∉ Ct) : m p ∈ half ↔ p ∈ half := by
  refine ⟨fun hm => ?_, fun hm => h.cht.up hm⟩
  rcases half_cases hp with h1 | rfl | ⟨x, rfl⟩
  · exact h1
  · exact absurd hm h.top
  · refine absurd hm (h.bank x (le_of_lt ?_))
    by_contra h2
    exact hc ⟨x, abs_le.1 (not_lt.1 h2), rfl⟩

/-- **Near a point off the cut the closed half plane is in the image.** -/
theorem rel (h : Cap m) {p : Sph} (hp : p ∈ closure half) (hc : p ∉ Ct) : ∀ᶠ q in 𝓝 (m p), q ∈ closure half → q ∈ m '' closure half := by
  obtain ⟨V, hV, hpV, hVO, hVc⟩ := half_conn (m p) h.cclosed.isOpen_compl fun hq => hc ((h.mem_ct hp).1 hq)
  have h1 : (V ∩ m '' half).Nonempty := by
    have : m p ∈ closure (m '' half) := h.cht.cont.image_closure ⟨p, hp, rfl⟩
    exact mem_closure_iff.1 this V hV hpV
  have h2 : V ∩ half ⊆ m '' half ∪ (m '' closure half)ᶜ := by
    rintro q ⟨hq, hq'⟩
    by_cases hm : q ∈ m '' closure half
    · obtain ⟨r, hr, rfl⟩ := hm
      have hrc : r ∉ Ct := fun h3 => hVO hq ⟨r, h3, rfl⟩
      exact .inl ⟨r, (h.half_iff hr hrc).1 hq', rfl⟩
    · exact .inr hm
  have h3 : V ∩ half ⊆ m '' half := by
    refine hVc.subset_left_of_subset_union h.cht.isOpen_image h.closed.isOpen_compl ?_ h2 ?_
    · exact disjoint_left.2 fun q hq hn => hn (image_mono subset_closure hq)
    · obtain ⟨q, hq, hq'⟩ := h1
      exact ⟨q, ⟨hq, h.cht.up.image_subset hq'⟩, hq'⟩
  filter_upwards [hV.mem_nhds hpV] with q hq hq'
  have h4 : q ∈ closure (V ∩ half) := hV.inter_closure ⟨hq, hq'⟩
  exact closure_minimal (h3.trans (image_mono subset_closure)) h.closed h4

/-- **A connected set which avoids the cut stays in the image.** -/
theorem stay (h : Cap m) {K : Set Sph} (hK : IsPreconnected K) (hKc : K ⊆ closure half) (hd : ∀ q ∈ K, q ∉ m '' Ct) {q₀ : Sph} (h0 : q₀ ∈ K)
    (h0' : q₀ ∈ m '' closure half) : K ⊆ m '' closure half := by
  have hG : IsOpen {q : Sph | ∀ᶠ q' in 𝓝 q, q' ∈ closure half → q' ∈ m '' closure half} := isOpen_setOfPred_eventually_nhds
  have h1 : ∀ q ∈ K, q ∈ m '' closure half → q ∈ {q : Sph | ∀ᶠ q' in 𝓝 q, q' ∈ closure half → q' ∈ m '' closure half} := by
    rintro _ hq ⟨p, hp, rfl⟩
    exact h.rel hp fun hc => hd _ hq ⟨p, hc, rfl⟩
  intro q hq
  by_contra hn
  obtain ⟨r, hr, hr1, hr2⟩ := hK _ _ hG h.closed.isOpen_compl (fun x hx => (em (x ∈ m '' closure half)).imp (h1 x hx) id) ⟨q₀, h0, h1 _ h0 h0'⟩ ⟨q, hq, hn⟩
  exact hr2 (hr1.self_of_nhds (hKc hr))

theorem conn (h : Cap m) : IsConnected (m '' half) := by
  refine ⟨⟨_, _, ⟨Complex.I, show (0 : ℝ) < Complex.I.im by simp, rfl⟩, rfl⟩, ?_⟩
  exact ((convex_halfSpace_im_gt 0).isPreconnected.image _ OnePoint.continuous_coe.continuousOn).image m (h.cht.cont.mono subset_closure)

/-- **The image is a component.** -/
theorem comp (h : Cap m) : IsComp (half \ m '' Ct) (m '' half) := by
  have hs : m '' half ⊆ half \ m '' Ct := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨h.cht.up hp, fun hq => Ct_not ((h.mem_ct (subset_closure hp)).1 hq) hp⟩
  obtain ⟨z, hz⟩ := h.conn.1
  refine ⟨z, hs hz, (h.conn.2.subset_connectedComponentIn hz hs).antisymm fun q hq => ?_⟩
  have h1 := connectedComponentIn_subset (half \ m '' Ct) z
  obtain ⟨p, hp, rfl⟩ := h.stay isPreconnected_connectedComponentIn (fun q hq => subset_closure (h1 hq).1) (fun q hq => (h1 hq).2)
    (mem_connectedComponentIn (hs hz)) (image_mono subset_closure hz) hq
  exact ⟨p, (h.half_iff hp fun hc => (h1 hq).2 ⟨p, hc, rfl⟩).1 (h1 hq).1, rfl⟩

theorem chart (h : Cap m) : Extended m half (m '' half) := by
  refine ⟨⟨⟨isOpen_half, ?_⟩, ⟨h.cht.isOpen_image, h.conn⟩, ⟨mapsTo_image _ _, h.cht.inj.mono subset_closure, subset_rfl⟩,
    h.cht.cont.mono subset_closure, fun z hz _ => ?_⟩, h.cht.cont⟩
  · exact ⟨⟨_, Complex.I, show (0 : ℝ) < Complex.I.im by simp, rfl⟩, (convex_halfSpace_im_gt 0).isPreconnected.image _ OnePoint.continuous_coe.continuousOn⟩
  · have hz' : z ∈ H := N17_2Chart.mem_half.1 hz
    exact (h.cht.diff z hz').differentiableAt ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz')

/-- **A path from outside into the image meets the cut first.** -/
theorem reach (h : Cap m) {f : ℝ → Sph} (hf : ContinuousOn f (Icc 0 1)) (hfc : ∀ t ∈ Icc (0 : ℝ) 1, f t ∈ closure half)
    (h0 : f 0 ∉ m '' closure half) (h1 : f 1 ∈ m '' closure half) :
    ∃ t ∈ Ioc (0 : ℝ) 1, (∀ s ∈ Ico 0 t, f s ∉ m '' closure half) ∧ f t ∈ m '' Ct := by
  set T := Icc (0 : ℝ) 1 ∩ f ⁻¹' (m '' closure half) with hT
  have hTc : IsCompact T := isCompact_Icc.of_isClosed_subset (hf.preimage_isClosed_of_isClosed isClosed_Icc h.closed) inter_subset_left
  have hTn : T.Nonempty := ⟨1, ⟨zero_le_one, le_rfl⟩, h1⟩
  have hm := hTc.sInf_mem hTn
  set t := sInf T
  have ht0 : 0 < t := lt_of_le_of_ne hm.1.1 fun e => h0 (e ▸ hm.2)
  have hb : ∀ s ∈ Ico 0 t, f s ∉ m '' closure half := fun s hs hn =>
    absurd (csInf_le hTc.bddBelow (show s ∈ T from ⟨⟨hs.1, hs.2.le.trans hm.1.2⟩, hn⟩)) (not_le.2 hs.2)
  refine ⟨t, ⟨ht0, hm.1.2⟩, hb, ?_⟩
  obtain ⟨p, hp, hpt⟩ := hm.2
  by_contra hn
  have hr := h.rel hp fun hc => hn ⟨p, hc, hpt⟩
  rw [hpt] at hr
  have h2 : ∀ᶠ s in 𝓝[<] t, f s ∈ closure half → f s ∈ m '' closure half := by
    have h3 : Tendsto f (𝓝[<] t) (𝓝 (f t)) := by
      refine (hf t hm.1).mono_left ?_
      rw [← nhdsWithin_Ioo_eq_nhdsLT ht0]
      exact nhdsWithin_mono _ fun s hs => ⟨hs.1.le, hs.2.le.trans hm.1.2⟩
    exact h3.eventually hr
  obtain ⟨s, hs, hs'⟩ := (h2.and (Ioo_mem_nhdsLT ht0)).exists
  exact hb s ⟨hs'.1.le, hs'.2⟩ (hs (hfc s ⟨hs'.1.le, hs'.2.le.trans hm.1.2⟩))

end Cap
end IGBlueprint.Lib.N14_1FinTrcFwd

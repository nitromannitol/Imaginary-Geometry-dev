import IGBlueprint.Lib.N11_4TgdEsc

/-! # Node 11.4, the readings of the alternative chord: the two charts see a point from the same side

`sides`: two charts `f₀`, `f₁` of `V₀`, `V₁` with the same tip and the same goal, a common connected open part `U` next to the tip, and a closed connected set `Q` off the
components `W₀`, `W₁` with `U` which holds the tip and the point `p`, but not the goal. If `U` comes to `p` on the side `s` in the first chart, then not on the other side in the
second one. Otherwise take a way `γ` in `U` from the tip to `p`: one side of it at the tip is joined to the goal in `W₀`, the other in `W₁`, off `γ` and `Q`; so they are joined in `U` off `γ`
(Janiszewski), which is impossible in the first chart. -/

set_option autoImplicit false
open Set Filter Topology Metric Complex

noncomputable section

namespace IGBlueprint.Lib.N11_4Tgd
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4
open IGBlueprint.Lib.N11_4Rch (pt_half)

theorem rp0 : realPt 0 = pt 0 := by simp [realPt]

/-- A property of the points near a real point holds near its real neighbours. -/
theorem ev_ev {P : Sph → Prop} {x : ℝ} (h : ∀ᶠ z in 𝓝[half] (realPt x), P z) : ∀ᶠ r : ℝ in 𝓝 x, ∀ᶠ z in 𝓝[half] (realPt r), P z := by
  obtain ⟨O, hO, hx, hs⟩ := mem_nhdsWithin.1 h
  filter_upwards [rpc.continuousAt.eventually (hO.mem_nhds hx)] with r hr
  exact mem_nhdsWithin.2 ⟨O, hO, hr, hs⟩

theorem opp_sgn (s : Side) (x : ℝ) : s.opp.sign * x = -(s.sign * x) := by cases s <;> simp [Side.sign, Side.opp]

theorem sides {f₀ f₁ ψ : SphereMap} {V₀ V₁ : Region} (h₀ : Extended f₀ half V₀) (h₁ : Extended f₁ half V₁)
    {G W₀ W₁ U Q : Set Sph} {b e : Sph} (hG : IsClosed G) (hW₀ : W₀ = connectedComponentIn (V₀ \ G) b) (hW₁ : W₁ = connectedComponentIn (V₁ \ G) b)
    (oU : IsOpen U) (cU : IsPreconnected U) (uW₀ : U ⊆ W₀) (uW₁ : U ⊆ W₁) (Qc : IsClosed Q) (Qp : IsPreconnected Q) (Q₀ : Disjoint Q W₀) (Q₁ : Disjoint Q W₁)
    (e₀ : f₀ pole = e) (e₁ : f₁ pole = e) (eQ : e ∉ Q) (eU : e ∉ U) (far₀ : ∀ᶠ w in 𝓝[half] pole, f₀ w ∈ W₀) (far₁ : ∀ᶠ w in 𝓝[half] pole, f₁ w ∈ W₁)
    (near₀ : ∀ᶠ z in 𝓝[half] (pt 0), f₀ z ∈ U) (tQ : f₀ (pt 0) ∈ Q) (tG : f₀ (pt 0) ∉ G) (hre : ∀ᶠ r : ℝ in 𝓝 0, f₀ (realPt r) ∉ V₁)
    (c : ContinuousOn ψ (Sg f₀ V₁)) (eψ : ∀ q ∈ Sg f₀ V₁, f₁ (ψ q) = f₀ q) (mS : MapsTo ψ (Sg f₀ V₁) (closure half))
    (m : MapsTo ψ (half ∩ f₀ ⁻¹' V₁) half) (d : ∀ z, pt z ∈ half ∩ f₀ ⁻¹' V₁ → DifferentiableAt ℂ (localCoord ψ) z) (p0 : ψ (pt 0) = pt 0)
    {s : Side} {a y : ℝ} (ha : 0 < a) (hu : ∀ᶠ z in 𝓝[half] (realPt (s.sign * a)), f₀ z ∈ U) (uQ : f₀ (realPt (s.sign * a)) ∈ Q)
    (hy : ψ (realPt (s.sign * a)) = realPt y) : ¬ s.sign * y < 0 := by
  intro hneg
  have W₀V : W₀ ⊆ V₀ \ G := hW₀ ▸ connectedComponentIn_subset _ _
  have W₁V : W₁ ⊆ V₁ \ G := hW₁ ▸ connectedComponentIn_subset _ _
  have UV₁ : U ⊆ V₁ := uW₁.trans (W₁V.trans sdiff_subset)
  have UV₀ : U ⊆ V₀ := uW₀.trans (W₀V.trans sdiff_subset)
  have UQ : Disjoint Q U := Q₀.mono_right uW₀
  rw [← rp0] at near₀ tQ tG p0
  have oŨ : IsOpen (half ∩ f₀ ⁻¹' U) := pre_open h₀ oU
  have hŨ : half ∩ f₀ ⁻¹' U ⊆ Sg f₀ V₁ := fun q hq =>
    ⟨subset_closure hq.1, mem_nhdsWithin_of_mem_nhds (mem_of_superset (oŨ.mem_nhds hq) fun z hz => UV₁ hz.2)⟩
  have S0 : realPt 0 ∈ Sg f₀ V₁ := ⟨real_cl _, near₀.mono fun z hz => UV₁ hz⟩
  have Sa : realPt (s.sign * a) ∈ Sg f₀ V₁ := ⟨real_cl _, hu.mono fun z hz => UV₁ hz⟩
  -- the way from the tip to the point
  obtain ⟨γ, cγ, pγ, γ0, γa, iγ⟩ := join_in (O := half ∩ f₀ ⁻¹' U) oŨ (pre_conn h₀ cU UV₀) inter_subset_left
    (x := 0) (y := s.sign * a) (by filter_upwards [near₀, self_mem_nhdsWithin] with z h1 h2 using ⟨h2, h1⟩)
    (by filter_upwards [hu, self_mem_nhdsWithin] with z h1 h2 using ⟨h2, h1⟩)
  rw [ofReal_zero] at γ0 iγ
  have γS : ∀ z ∈ γ, pt z ∈ Sg f₀ V₁ := fun z hz => by
    rcases iγ z hz with rfl | rfl | h
    · rw [← rp0]; exact S0
    · exact Sa
    · exact hŨ h.2
  -- the points beside the tip
  have real_c : ContinuousAt (fun r : ℝ => f₀ (realPt r)) 0 := (h₀.2.comp_continuous rpc real_cl).continuousAt
  have G0 : ∀ᶠ r : ℝ in 𝓝 0, f₀ (realPt r) ∉ G := real_c.eventually (hG.isOpen_compl.mem_nhds tG)
  obtain ⟨δ, hδ, h, hc, hm, hh⟩ := mono_at h₀ h₁ c eψ mS m d (x₀ := 0) S0 (by rw [p0]; exact OnePoint.coe_ne_infty _) hre
  have I0 : (0 : ℝ) ∈ Ioo (0 - δ) (0 + δ) := ⟨by linarith, by linarith⟩
  have hh0 : h 0 = 0 := rp_inj ((hh 0 I0).2.symm.trans p0)
  obtain ⟨x, hx0, hxδ, hxa, hxU⟩ : ∃ x > 0, x < δ ∧ x < a ∧ ∀ t : ℝ, |t| ≤ x → (∀ᶠ z in 𝓝[half] (realPt t), f₀ z ∈ U) ∧ f₀ (realPt t) ∉ G := by
    obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 ((ev_ev near₀).and G0)
    have h1 : 0 < min ε (min δ a) := lt_min hε (lt_min hδ ha)
    have h2 := min_le_left ε (min δ a)
    have h3 := (min_le_right ε (min δ a)).trans (min_le_left _ _)
    have h4 := (min_le_right ε (min δ a)).trans (min_le_right _ _)
    refine ⟨min ε (min δ a) / 2, by linarith, by linarith, by linarith, fun t ht => hb t ?_⟩
    rw [mem_ball_zero_iff, Real.norm_eq_abs]; linarith
  have abs1 : ∀ t : Side, |t.sign * x| ≤ x := fun t => by rcases sgn t with k | k <;> rw [k] <;> simp [abs_of_pos hx0]
  have mI : ∀ t : Side, t.sign * x ∈ Ioo (0 - δ) (0 + δ) := fun t => by rcases sgn t with k | k <;> rw [k] <;> constructor <;> linarith
  -- its image in the second chart
  set x₁ : ℝ := s.sign * h (s.sign * x) with hx₁
  have hx₁0 : 0 < x₁ := by
    rcases sgn s with k | k
    · have := hm I0 (mI s) (by rw [k]; linarith)
      rw [hx₁, k, one_mul]; rw [k, hh0] at this; exact this
    · have := hm (mI s) I0 (by rw [k]; linarith)
      rw [hx₁, k, neg_one_mul]; rw [k, hh0] at this; exact neg_pos.2 this
  have Sx : realPt (s.sign * x) ∈ Sg f₀ V₁ := (hh _ (mI s)).1
  have ex₁ : ψ (realPt (s.sign * x)) = realPt (s.sign * x₁) := by rw [(hh _ (mI s)).2, hx₁, sgn_sgn]
  -- the way to the goal in the first chart
  have E₀ := escape h₀ hG hW₀ far₀ cγ (fun z hz hi => by
      rcases iγ z hz with rfl | rfl | k
      · exact absurd hi (lt_irrefl _)
      · rw [ofReal_im] at hi; exact absurd hi (lt_irrefl _)
      · exact (W₀V (uW₀ k.2.2)).2) (s := s.opp) (x := x) (x' := x / 2) (by linarith) (fun z hz hr => by
      rcases iγ z hz with rfl | rfl | k
      · rw [zero_re, mul_zero] at hr; linarith
      · rw [ofReal_re, opp_sgn, sgn_sgn] at hr; linarith
      · exact k.1) ((hxU _ (abs1 _)).1.mono fun z hz => uW₀ hz)
  -- the way in the second chart
  have fin : ∀ z ∈ γ, ψ (pt z) ≠ pole := fun z hz => by
    rcases iγ z hz with rfl | rfl | k
    · rw [← rp0, p0]; exact OnePoint.coe_ne_infty _
    · rw [show pt ((s.sign * a : ℝ) : ℂ) = realPt (s.sign * a) from rfl, hy]; exact OnePoint.coe_ne_infty _
    · exact half_fin (m ⟨k.2.1, UV₁ k.2.2⟩)
  set γ₁ : Set ℂ := (fun z => value (ψ (pt z))) '' γ with hγ₁
  have val : ∀ z ∈ γ, pt (value (ψ (pt z))) = ψ (pt z) := fun z hz => N17_2Chart.pt_value (fin z hz)
  have cγ₁ : IsCompact γ₁ := cγ.image_of_continuousOn fun z hz =>
    ContinuousAt.comp_continuousWithinAt (g := value) (N4_5.continuousAt_value (fin z hz)) (c.comp OnePoint.continuous_coe.continuousOn γS z hz)
  have iγ₁ : ∀ w ∈ γ₁, w = 0 ∨ w = (y : ℂ) ∨ 0 < w.im ∧ f₁ (pt w) ∈ U := by
    rintro _ ⟨z, hz, rfl⟩
    rcases iγ z hz with rfl | rfl | k
    · left; show value (ψ (pt 0)) = 0
      rw [← rp0, p0]; simp [realPt, value, pt]
    · right; left; show value (ψ (realPt (s.sign * a))) = y
      rw [hy]; rfl
    · right; right
      refine ⟨pt_half.1 ((val z hz).symm ▸ m ⟨k.2.1, UV₁ k.2.2⟩), ?_⟩
      show f₁ (pt (value (ψ (pt z)))) ∈ U
      rw [val z hz, eψ _ (γS z hz)]; exact k.2.2
  -- near `s x` the change of the chart goes into the half plane
  have T : Tendsto ψ (𝓝[half] (realPt (s.sign * x))) (𝓝[half] (realPt (s.sign * x₁))) := by
    have ev : ∀ᶠ z in 𝓝[half] (realPt (s.sign * x)), z ∈ half ∩ f₀ ⁻¹' V₁ := by
      filter_upwards [Sx.2, self_mem_nhdsWithin] with z h1 h2 using ⟨h2, h1⟩
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ev.mono fun z hz => m hz⟩
    have h1 := (c _ Sx).tendsto
    rw [ex₁] at h1
    refine h1.mono_left (nhdsWithin_le_iff.2 ?_)
    filter_upwards [ev] with z hz using ⟨subset_closure hz.1, mem_nhdsWithin_of_mem_nhds
      (mem_of_superset ((pre_open h₀ h₁.1.2.1.1).mem_nhds hz) fun z hz => hz.2)⟩
  have ne : ∀ t : ℝ, (𝓝[half] (realPt t)).NeBot := fun t => mem_closure_iff_nhdsWithin_neBot.1 (real_cl t)
  have W₁e : ∀ᶠ z in 𝓝[half] (realPt (s.sign * x₁)), f₁ z ∈ W₁ := by
    have cl : IsClosed (closure half ∩ f₁ ⁻¹' G) := h₁.2.preimage_isClosed_of_isClosed isClosed_closure hG
    rw [hW₁]
    refine germ (h₁.2.mono subset_closure) cl (fun k => (hxU _ (abs1 s)).2 ?_) (fun z hz k => ⟨h₁.1.2.2.1.mapsTo hz, fun k' => k ⟨subset_closure hz, k'⟩⟩) ?_
    · have := k.2; rwa [mem_preimage, ← ex₁, eψ _ Sx] at this
    · have := ne (s.sign * x)
      refine mem_closure_of_tendsto (T.mono_right nhdsWithin_le_nhds) ?_
      filter_upwards [(hxU _ (abs1 s)).1, self_mem_nhdsWithin] with z h1 h2
      refine ⟨m ⟨h2, UV₁ h1⟩, ?_⟩
      rw [mem_preimage, eψ _ (hŨ ⟨h2, h1⟩), ← hW₁]; exact uW₁ h1
  have E₁ := T.eventually (escape h₁ hG hW₁ far₁ cγ₁ (fun z hz hi => by
      rcases iγ₁ z hz with rfl | rfl | k
      · exact absurd hi (lt_irrefl _)
      · rw [ofReal_im] at hi; exact absurd hi (lt_irrefl _)
      · exact (W₁V (uW₁ k.2)).2) (s := s) (x := x₁) (x' := x₁ / 2) (by linarith) (fun z hz hr => by
      rcases iγ₁ z hz with rfl | rfl | k
      · rw [zero_re, mul_zero] at hr; linarith
      · rw [ofReal_re] at hr; linarith
      · exact k.1) W₁e)
  -- the way in `U`
  have clΓ : IsClosed (f₀ '' (pt '' γ)) := ((cγ.image OnePoint.continuous_coe).image_of_continuousOn
    (h₀.2.mono (by rintro _ ⟨z, hz, rfl⟩; exact (γS z hz).1))).isClosed
  have cΓ : IsPreconnected (f₀ '' (pt '' γ)) := (pγ.image _ OnePoint.continuous_coe.continuousOn).image _
    (h₀.2.mono (by rintro _ ⟨z, hz, rfl⟩; exact (γS z hz).1))
  have iΓ : ∀ z ∈ γ, f₀ (pt z) ∈ Q ∨ 0 < z.im ∧ pt z ∈ half ∩ f₀ ⁻¹' U := fun z hz => by
    rcases iγ z hz with rfl | rfl | k
    · left; rw [← rp0]; exact tQ
    · left; exact uQ
    · exact Or.inr k
  have clo : ∀ {f : SphereMap} {V : Region}, Extended f half V → f pole = e → ∀ {E : Set Sph}, E ⊆ half → pole ∈ closure E → e ∈ closure (f '' E) := by
    intro f V hf he E hE hp
    rw [← he]
    exact (hf.2.mono (closure_mono hE)).image_closure ⟨_, hp, rfl⟩
  have link : ∀ᶠ z in 𝓝[half] (realPt (s.opp.sign * x)), ∀ᶠ z' in 𝓝[half] (realPt (s.sign * x)),
      ∃ E, IsPreconnected E ∧ z ∈ E ∧ z' ∈ E ∧ E ⊆ (half ∩ f₀ ⁻¹' U) \ pt '' γ := by
    filter_upwards [E₀, (hxU _ (abs1 s.opp)).1, self_mem_nhdsWithin] with z hz zU zh
    filter_upwards [E₁, (hxU _ (abs1 s)).1, self_mem_nhdsWithin] with z' hz' zU' zh'
    obtain ⟨E, e1, e2, e3, e4, e5, e6⟩ := hz
    obtain ⟨E', k1, k2, k3, k4, k5, k6⟩ := hz'
    have eAB : Uᶜ ∩ (Q ∪ f₀ '' (pt '' γ)) = Q := by
      refine Subset.antisymm ?_ fun q hq => ⟨disjoint_left.1 UQ hq, Or.inl hq⟩
      rintro q ⟨h1, h2 | ⟨_, ⟨w, hw, rfl⟩, rfl⟩⟩
      · exact h2
      · exact (iΓ w hw).elim id fun k => absurd k.2.2 h1
    have c1 : IsPreconnected (insert e (f₀ '' E)) :=
      (e1.image _ (h₀.2.mono (e3.trans subset_closure))).subset_closure (subset_insert _ _) (insert_subset (clo h₀ e₀ e3 e6) subset_closure)
    have c2 : IsPreconnected (insert e (f₁ '' E')) :=
      (k1.image _ (h₁.2.mono (k3.trans subset_closure))).subset_closure (subset_insert _ _) (insert_subset (clo h₁ e₁ k3 k6) subset_closure)
    have zz : f₁ (ψ z') = f₀ z' := eψ _ (hŨ ⟨zh', zU'⟩)
    have eB : e ∉ Q ∪ f₀ '' (pt '' γ) := by
      rintro (k | ⟨_, ⟨w, hw, rfl⟩, k⟩)
      · exact eQ k
      · rcases iΓ w hw with k' | k'
        · exact eQ (k ▸ k')
        · exact eU (k ▸ k'.2.2)
    have d1 : ∀ q ∈ f₀ '' E, q ∉ Q ∪ f₀ '' (pt '' γ) := by
      rintro _ ⟨w, hw, rfl⟩ (k | ⟨_, ⟨w', hw', rfl⟩, k⟩)
      · exact disjoint_left.1 Q₀ k (e5 hw)
      · rcases iΓ w' hw' with k' | k'
        · exact disjoint_left.1 Q₀ (k ▸ k') (e5 hw)
        · exact e4 w hw ⟨w', hw', h₀.1.2.2.1.injOn k'.2.1 (e3 hw) k⟩
    have d2 : ∀ q ∈ f₁ '' E', q ∉ Q ∪ f₀ '' (pt '' γ) := by
      rintro _ ⟨w, hw, rfl⟩ (k | ⟨_, ⟨w', hw', rfl⟩, k⟩)
      · exact disjoint_left.1 Q₁ k (k5 hw)
      · rcases iΓ w' hw' with k' | k'
        · exact disjoint_left.1 Q₁ (k ▸ k') (k5 hw)
        · rw [← eψ _ (γS w' hw')] at k
          exact k4 w hw ⟨_, ⟨w', hw', rfl⟩, (val w' hw').trans (h₁.1.2.2.1.injOn (m ⟨k'.2.1, UV₁ k'.2.2⟩) (k3 hw) k)⟩
    obtain ⟨X, x1, x2, x3, x4⟩ := N11_4Rba.jan_join oU.isClosed_compl (Qc.union clΓ) (eAB.symm ▸ Qp) (P := U) (Q := insert e (f₀ '' E) ∪ insert e (f₁ '' E'))
      cU (c1.union e (mem_insert _ _) (mem_insert _ _) c2) (disjoint_left.2 fun q hq k => k hq)
      (disjoint_left.2 (by
        rintro q ((rfl | hq) | (rfl | hq))
        exacts [eB, d1 q hq, eB, d2 q hq])) (a := f₀ z) (b := f₀ z') zU zU' (Or.inl (Or.inr ⟨z, e2, rfl⟩)) (Or.inr (Or.inr ⟨_, k2, zz⟩))
    have XU : X ⊆ U := fun q hq => by_contra fun k => disjoint_left.1 x4 hq (Or.inl k)
    refine ⟨half ∩ f₀ ⁻¹' X, pre_conn h₀ x1 (XU.trans UV₀), ⟨zh, x2⟩, ⟨zh', x3⟩, fun q hq => ⟨⟨hq.1, XU hq.2⟩, fun k => ?_⟩⟩
    exact disjoint_left.1 x4 hq.2 (Or.inr (Or.inr ⟨q, k, rfl⟩))
  -- the way crosses the first one
  have oX : IsOpen ((half ∩ f₀ ⁻¹' U) \ pt '' γ) := oŨ.sdiff (cγ.image OnePoint.continuous_coe).isClosed
  have n1 := ne (s.opp.sign * x)
  have n2 := ne (s.sign * x)
  obtain ⟨z₀, hz₀⟩ := link.exists
  obtain ⟨z₁, E, e1, e2, e3, e4⟩ := hz₀.exists
  set O := connectedComponentIn ((half ∩ f₀ ⁻¹' U) \ pt '' γ) z₀ with hO
  have OX : O ⊆ (half ∩ f₀ ⁻¹' U) \ pt '' γ := connectedComponentIn_subset _ _
  have a1 : ∀ᶠ z in 𝓝[half] (realPt (s.sign * x)), z ∈ O := hz₀.mono fun z ⟨E, e1, e2, e3, e4⟩ => e1.subset_connectedComponentIn e2 e4 e3
  have a2 : ∀ᶠ z in 𝓝[half] (realPt (s.opp.sign * x)), z ∈ O := link.mono fun z hz => by
    obtain ⟨z', ⟨E, e1, e2, e3, e4⟩, hz'⟩ := (hz.and a1).exists
    rw [hO, connectedComponentIn_eq hz']
    exact e1.subset_connectedComponentIn e3 e4 e2
  have both : (∀ᶠ z in 𝓝[half] (realPt x), z ∈ O) ∧ ∀ᶠ z in 𝓝[half] (realPt (-x)), z ∈ O := by
    rcases sgn s with k | k
    · rw [opp_sgn, k, one_mul] at a2; rw [k, one_mul] at a1; exact ⟨a1, a2⟩
    · rw [opp_sgn, k, neg_one_mul, neg_neg] at a2; rw [k, neg_one_mul] at a1; exact ⟨a2, a1⟩
  obtain ⟨Z, c1, c2, c3, c4, c5⟩ := join_in oX.connectedComponentIn isPreconnected_connectedComponentIn (OX.trans fun q hq => hq.1.1) both.1 both.2
  obtain ⟨z, hz, hz'⟩ := cross_ray (s := s) hx0 hxa cγ pγ γ0 γa (fun z hz => (iγ z hz).imp id fun k => k.imp id fun k => k.1) c1 c2 c3 c4
    fun z hz => (c5 z hz).imp id fun k => k.imp id fun k => k.1
  rcases c5 z hz with rfl | rfl | k
  · rcases iγ _ hz' with k | k | k
    · exact hx0.ne' (by exact_mod_cast k)
    · have k : x = s.sign * a := by exact_mod_cast k
      rcases sgn s with l | l <;> rw [l] at k <;> linarith
    · exact absurd k.1 (by rw [ofReal_im]; exact lt_irrefl _)
  · rcases iγ _ hz' with k | k | k
    · exact hx0.ne' (by have k : -x = 0 := by exact_mod_cast k
                        linarith)
    · have k : -x = s.sign * a := by exact_mod_cast k
      rcases sgn s with l | l <;> rw [l] at k <;> linarith
    · exact absurd k.1 (by rw [ofReal_im]; exact lt_irrefl _)
  · exact (OX k.2).2 ⟨z, hz', rfl⟩

end IGBlueprint.Lib.N11_4Tgd

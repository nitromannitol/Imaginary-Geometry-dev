import IGBlueprint.Lib.RingGrowthGrow

/-!
# Ring growth: the filled hulls of a curve in the disc

For `A` compact in the unit disc, the outer part of the disc is the component which holds a collar of the circle. From this
come the facts of `GoalFill`: the filled hulls are compact and connected with a ring as complement, grow with the curve, and
nothing is lost on either side of a time except closed pockets.
-/

set_option autoImplicit false

open Set Filter Topology Metric
open IGBlueprint.Lib.N30_1FinKoebe (Ann)

namespace IGBlueprint.Lib.RingGrowth

theorem outer_anti {D A B : Set ℂ} (h : A ⊆ B) : outer D B ⊆ outer D A := by
  intro x hx
  have hsub : D \ B ⊆ D \ A := sdiff_subset_sdiff_right h
  exact ⟨hsub hx.1, fun C hC hCD hc => hx.2 C hC hCD ((connectedComponentIn_mono x hsub).trans hc)⟩

theorem subset_fill {D A : Set ℂ} (h : A ⊆ D) : A ⊆ fill D A := fun _ hx => ⟨h hx, fun h' => h'.1.2 hx⟩

theorem collar_subset_outer {A : Set ℂ} {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) (hA : A ⊆ closedBall 0 r) :
    Ann r 1 ⊆ outer (ball 0 1) A := by
  have hsub : Ann r 1 ⊆ ball (0 : ℂ) 1 \ A := fun z hz =>
    ⟨mem_ball_zero_iff.2 hz.2, fun h => not_le.2 hz.1 (mem_closedBall_zero_iff.1 (hA h))⟩
  intro x hx
  refine ⟨hsub hx, fun C hC hCD hc => ?_⟩
  have hN : Ann r 1 ⊆ C := ((isPreconnected_ann hr0).subset_connectedComponentIn hx hsub).trans hc
  obtain ⟨w, hw, hmax⟩ := hC.exists_isMaxOn ⟨x, hN hx⟩ continuous_norm.continuousOn
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.1 (hCD hw)
  have hm : max r ‖w‖ < 1 := max_lt hr hw1
  obtain ⟨t, ht1, ht2⟩ := exists_between hm
  have ht0 : 0 ≤ t := hr0.trans ((le_max_left _ _).trans ht1.le)
  have hn : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_of_nonneg ht0]
  have htA : (t : ℂ) ∈ Ann r 1 := by
    show r < ‖(t : ℂ)‖ ∧ ‖(t : ℂ)‖ < 1
    rw [hn]
    exact ⟨(le_max_left _ _).trans_lt ht1, ht2⟩
  have h : ‖(t : ℂ)‖ ≤ ‖w‖ := hmax (hN htA)
  rw [hn] at h
  exact absurd ((le_max_right r ‖w‖).trans_lt ht1) (not_lt.2 h)

theorem outer_eq_component {A : Set ℂ} {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) (hA : A ⊆ closedBall 0 r) {p : ℂ}
    (hp : p ∈ Ann r 1) : outer (ball 0 1) A = connectedComponentIn (ball 0 1 \ A) p := by
  have hN := collar_subset_outer hr0 hr hA
  have hNsub : Ann r 1 ⊆ ball (0 : ℂ) 1 \ A := hN.trans outer_subset
  have hNp : Ann r 1 ⊆ connectedComponentIn (ball 0 1 \ A) p :=
    (isPreconnected_ann hr0).subset_connectedComponentIn hp hNsub
  ext x
  constructor
  · intro hx
    have h := hx.2 (closedBall 0 r) (isCompact_closedBall _ _) (closedBall_subset_ball hr)
    obtain ⟨y, hy, hyr⟩ := not_subset.1 h
    have hy1 := connectedComponentIn_subset _ _ hy
    have hyN : y ∈ Ann r 1 :=
      ⟨not_le.1 fun h' => hyr (mem_closedBall_zero_iff.2 h'), mem_ball_zero_iff.1 hy1.1⟩
    rw [connectedComponentIn_eq (hNp hyN), ← connectedComponentIn_eq hy]
    exact mem_connectedComponentIn hx.1
  · intro hx
    have hp' := hN hp
    refine ⟨connectedComponentIn_subset _ _ hx, fun C hC hCD hc => hp'.2 C hC hCD ?_⟩
    rwa [connectedComponentIn_eq hx]

theorem exists_radius {A : Set ℂ} (hA : IsCompact A) (hsub : A ⊆ ball 0 1) :
    ∃ r, 0 ≤ r ∧ r < 1 ∧ A ⊆ closedBall (0 : ℂ) r := by
  rcases A.eq_empty_or_nonempty with h | h
  · exact ⟨0, le_rfl, one_pos, h ▸ empty_subset _⟩
  obtain ⟨w, hw, hmax⟩ := hA.exists_isMaxOn h continuous_norm.continuousOn
  exact ⟨‖w‖, norm_nonneg _, mem_ball_zero_iff.1 (hsub hw), fun y hy => mem_closedBall_zero_iff.2 (hmax hy)⟩

theorem hull_fill {A : Set ℂ} (hA : IsCompact A) (hAc : IsConnected A) (hsub : A ⊆ ball 0 1) (hnt : A.Nontrivial)
    (h0 : (0 : ℂ) ∈ A) : Hull (fill (ball 0 1) A) := by
  obtain ⟨r, hr0, hr, hAr⟩ := exists_radius hA hsub
  obtain ⟨t, ht1, ht2⟩ := exists_between hr
  have ht0 : 0 ≤ t := hr0.trans ht1.le
  have hp : (t : ℂ) ∈ Ann r 1 := by
    show r < ‖(t : ℂ)‖ ∧ ‖(t : ℂ)‖ < 1
    rw [Complex.norm_real, Real.norm_of_nonneg ht0]
    exact ⟨ht1, ht2⟩
  have hO := outer_eq_component hr0 hr hAr hp
  have hOo : IsOpen (outer (ball 0 1) A) := isOpen_outer isOpen_ball hA.isClosed
  have hAK : A ⊆ fill (ball 0 1) A := subset_fill hsub
  have hKr : fill (ball 0 1) A ⊆ closedBall 0 r := by
    intro z hz
    refine mem_closedBall_zero_iff.2 (not_lt.1 fun h => hz.2 ?_)
    exact collar_subset_outer hr0 hr hAr ⟨h, mem_ball_zero_iff.1 hz.1⟩
  have hKeq : fill (ball 0 1) A = closedBall 0 r \ outer (ball 0 1) A :=
    Subset.antisymm (fun z hz => ⟨hKr hz, hz.2⟩) fun z hz => ⟨closedBall_subset_ball hr hz.1, hz.2⟩
  have hKc : IsCompact (fill (ball 0 1) A) := hKeq ▸ (isCompact_closedBall _ _).diff hOo
  have hcompl : ball 0 1 \ fill (ball 0 1) A = outer (ball 0 1) A :=
    sdiff_sdiff_cancel_left (outer_subset.trans sdiff_subset)
  have hconn : IsPreconnected (fill (ball 0 1) A) := by
    obtain ⟨a, ha⟩ := hAc.nonempty
    refine isPreconnected_of_forall a fun y hy => ?_
    by_cases hyA : y ∈ A
    · exact ⟨A, hAK, ha, hyA, hAc.isPreconnected⟩
    set W := connectedComponentIn (ball (0 : ℂ) 1 \ A) y with hW
    have hyW : y ∈ ball (0 : ℂ) 1 \ A := ⟨hy.1, hyA⟩
    have hWo : IsOpen W := (isOpen_ball.sdiff hA.isClosed).connectedComponentIn
    have hWK : W ⊆ fill (ball 0 1) A := by
      intro z hz
      refine ⟨(connectedComponentIn_subset _ _ hz).1, fun hzO => hy.2 ?_⟩
      refine ⟨hyW, fun C hC hCD hc => hzO.2 C hC hCD ?_⟩
      rwa [← connectedComponentIn_eq hz]
    have hclK : closure W ⊆ fill (ball 0 1) A := closure_minimal hWK hKc.isClosed
    obtain ⟨b, hbW, hbn⟩ : ∃ b ∈ closure W, b ∉ W := by
      by_contra h
      push Not at h
      have hcl : IsClopen W := ⟨closure_subset_iff_isClosed.1 h, hWo⟩
      have hu := hcl.eq_univ ⟨y, mem_connectedComponentIn hyW⟩
      have h2 : (2 : ℂ) ∈ W := hu ▸ mem_univ _
      have := mem_ball_zero_iff.1 (connectedComponentIn_subset _ _ h2).1
      norm_num at this
    have hbA : b ∈ A := by
      by_contra h
      have hb : b ∈ ball (0 : ℂ) 1 \ A := ⟨(hclK hbW).1, h⟩
      obtain ⟨z, hz1, hz2⟩ := mem_closure_iff.1 hbW _ (isOpen_ball.sdiff hA.isClosed).connectedComponentIn
        (mem_connectedComponentIn hb)
      refine hbn ?_
      rw [hW, connectedComponentIn_eq hz2, ← connectedComponentIn_eq hz1]
      exact mem_connectedComponentIn hb
    refine ⟨A ∪ closure W, union_subset hAK hclK, Or.inl ha,
      Or.inr (subset_closure (mem_connectedComponentIn hyW)), ?_⟩
    exact hAc.isPreconnected.union b hbA hbW isPreconnected_connectedComponentIn.closure
  refine ⟨hKc, ⟨⟨0, hAK h0⟩, hconn⟩, hnt.mono hAK, hKr.trans (closedBall_subset_ball hr), hAK h0, ?_⟩
  rw [hcompl, hO]
  exact isConnected_connectedComponentIn_iff.2 (collar_subset_outer hr0 hr hAr hp).1

/-- A compact part of a component lies in a compact connected part of it which holds a given point. -/
theorem exists_compact_preconnected {U C : Set ℂ} (hU : IsOpen U) (hUc : IsConnected U) (hC : IsCompact C)
    (hCU : C ⊆ U) {p : ℂ} (hp : p ∈ U) : ∃ C' ⊆ U, IsCompact C' ∧ IsPreconnected C' ∧ p ∈ C' ∧ C ⊆ C' := by
  have hpc : IsPathConnected U := hU.isConnected_iff_isPathConnected.1 hUc
  have h : ∀ x ∈ C, ∃ E ⊆ U, IsCompact E ∧ IsPreconnected E ∧ p ∈ E ∧ E ∈ 𝓝 x := by
    intro x hx
    obtain ⟨ε, hε, hball⟩ := nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds (hCU hx))
    have hj := hpc.joinedIn p hp x (hCU hx)
    refine ⟨range hj.somePath ∪ closedBall x ε, union_subset (range_subset_iff.2 hj.somePath_mem) hball,
      (isCompact_range hj.somePath.continuous).union (isCompact_closedBall _ _), ?_,
      Or.inl ⟨0, hj.somePath.source⟩, mem_of_superset (closedBall_mem_nhds x hε) subset_union_right⟩
    refine (isPreconnected_range hj.somePath.continuous).union x ⟨1, hj.somePath.target⟩
      (mem_closedBall_self hε.le) (convex_closedBall x ε).isPreconnected
  choose! E hEU hEc hEp hpE hEn using h
  obtain ⟨t, htC, ht⟩ := hC.elim_nhds_subcover E hEn
  refine ⟨{p} ∪ ⋃ x ∈ t, E x, union_subset (singleton_subset_iff.2 hp) (iUnion₂_subset fun x hx => hEU x (htC x hx)),
    isCompact_singleton.union (t.isCompact_biUnion fun x hx => hEc x (htC x hx)), ?_, Or.inl rfl,
    ht.trans subset_union_right⟩
  refine isPreconnected_of_forall p fun y hy => ?_
  rcases hy with hy | hy
  · exact ⟨{p}, subset_union_left, rfl, hy, isPreconnected_singleton⟩
  · obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 hy
    exact ⟨E x, (subset_biUnion_of_mem (u := E) hx).trans subset_union_right, hpE x (htC x hx), hyx,
      hEp x (htC x hx)⟩

theorem goalFill : GoalFill := by
  intro K0 γ K hK0c hK0conn hK0nt hK0sub h0 hγc hγm hγ0 hK
  have hIcc : ∀ t ∈ Ico (0 : ℝ) 1, Icc 0 t ⊆ Ico (0 : ℝ) 1 := fun t ht s hs => ⟨hs.1, hs.2.trans_lt ht.2⟩
  set A : ℝ → Set ℂ := fun t => K0 ∪ γ '' Icc 0 t with hA
  have hAc : ∀ t ∈ Ico (0 : ℝ) 1, IsCompact (A t) := fun t ht =>
    hK0c.union (isCompact_Icc.image_of_continuousOn (hγc.mono (hIcc t ht)))
  have hAsub : ∀ t ∈ Ico (0 : ℝ) 1, A t ⊆ ball 0 1 := fun t ht =>
    union_subset hK0sub ((image_mono (hIcc t ht)).trans hγm.image_subset)
  have hAconn : ∀ t ∈ Ico (0 : ℝ) 1, IsConnected (A t) := fun t ht =>
    IsConnected.union ⟨γ 0, hγ0, mem_image_of_mem γ (left_mem_Icc.2 ht.1)⟩ hK0conn
      ((isConnected_Icc ht.1).image γ (hγc.mono (hIcc t ht)))
  have hAmono : ∀ s t : ℝ, s ≤ t → A s ⊆ A t := fun s t h =>
    union_subset_union_right _ (image_mono (Icc_subset_Icc_right h))
  refine ⟨fun t ht => ?_, fun s _ t _ hst => ?_, fun t ht V hVo hVc hVsub hVK hdisj => ?_,
    fun t ht C hC hCsub => ?_⟩
  · rw [hK t]
    exact ⟨hull_fill (hAc t ht) (hAconn t ht) (hAsub t ht) (hK0nt.mono subset_union_left) (Or.inl h0),
      subset_fill (hAsub t ht) (Or.inr (mem_image_of_mem γ (right_mem_Icc.2 ht.1)))⟩
  · rw [hK s, hK t]
    exact sdiff_subset_sdiff_right (outer_anti (hAmono s t hst))
  · have htI : t ∈ Ico (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
    have hVs : ∀ s ∈ Ico (0 : ℝ) t, Disjoint V (A s) := fun s hs =>
      (hdisj s hs).mono_right ((hK s).symm ▸ subset_fill (hAsub s ⟨hs.1, hs.2.trans ht.2⟩))
    have hVA : V ⊆ ball 0 1 \ A t := by
      intro z hz
      refine ⟨hVsub hz, ?_⟩
      rintro (hzK | ⟨u, hu, rfl⟩)
      · exact (hVs 0 (left_mem_Ico.2 ht.1)).le_bot ⟨hz, Or.inl hzK⟩
      rcases hu.2.lt_or_eq with h | h
      · exact (hVs u ⟨hu.1, h⟩).le_bot ⟨hz, Or.inr (mem_image_of_mem γ (right_mem_Icc.2 hu.1))⟩
      rw [h] at hz
      have hcl : γ t ∈ closure (γ '' Ico 0 t) := by
        have hc : ContinuousWithinAt γ (Ico 0 t) t :=
          (hγc t htI).mono fun x hx => ⟨hx.1, hx.2.trans ht.2⟩
        exact hc.mem_closure_image (by rw [closure_Ico ht.1.ne]; exact right_mem_Icc.2 ht.1.le)
      obtain ⟨w, hw, v, hv, rfl⟩ := mem_closure_iff.1 hcl V hVo hz
      exact (hVs v hv).le_bot ⟨hw, Or.inr (mem_image_of_mem γ (right_mem_Icc.2 hv.1))⟩
    obtain ⟨x, hxV, hxK⟩ := hVK
    have hxO : x ∈ outer (ball 0 1) (A t) := by
      by_contra h
      exact hxK ((hK t).symm ▸ ⟨hVsub hxV, h⟩)
    have hVO : V ⊆ outer (ball 0 1) (A t) := by
      intro z hz
      have hzx : z ∈ connectedComponentIn (ball 0 1 \ A t) x := hVc.subset_connectedComponentIn hxV hVA hz
      refine ⟨hVA hz, fun C hC hCD hc => hxO.2 C hC hCD ?_⟩
      rwa [connectedComponentIn_eq hzx]
    refine disjoint_left.2 fun z hz hzK => ?_
    rw [hK t] at hzK
    exact hzK.2 (hVO hz)
  · obtain ⟨r, hr0, hr, hAr⟩ := exists_radius (hAc t ht) (hAsub t ht)
    set r' := (1 + r) / 2 with hr'
    have hrr' : r < r' := by rw [hr']; linarith
    have hr'1 : r' < 1 := by rw [hr']; linarith
    have hr'0 : 0 ≤ r' := hr0.trans hrr'.le
    obtain ⟨q, hq1, hq2⟩ := exists_between hr'1
    have hq0 : 0 ≤ q := hr'0.trans hq1.le
    have hn : ‖(q : ℂ)‖ = q := by rw [Complex.norm_real, Real.norm_of_nonneg hq0]
    have hp : (q : ℂ) ∈ Ann r 1 := by
      show r < ‖(q : ℂ)‖ ∧ ‖(q : ℂ)‖ < 1
      rw [hn]
      exact ⟨hrr'.trans hq1, hq2⟩
    have hp' : (q : ℂ) ∈ Ann r' 1 := by
      show r' < ‖(q : ℂ)‖ ∧ ‖(q : ℂ)‖ < 1
      rw [hn]
      exact ⟨hq1, hq2⟩
    have hO := outer_eq_component hr0 hr hAr hp
    have hCO : C ⊆ outer (ball 0 1) (A t) := fun z hz => by
      have h := hCsub hz
      rw [hK t] at h
      by_contra h'
      exact h.2 ⟨h.1, h'⟩
    have hpO := collar_subset_outer hr0 hr hAr hp
    obtain ⟨C', hC'O, hC'c, hC'p, hpC', hCC'⟩ := exists_compact_preconnected
      (isOpen_outer isOpen_ball (hAc t ht).isClosed)
      (hO ▸ isConnected_connectedComponentIn_iff.2 hpO.1) hC hCO hpO
    have htA : γ t ∈ A t := Or.inr (mem_image_of_mem γ (right_mem_Icc.2 ht.1))
    have hev : ∀ᶠ u in 𝓝[Ico (0 : ℝ) 1] t, γ u ∈ C'ᶜ ∩ ball 0 r' := by
      refine (hγc t ht).eventually_mem (inter_mem (hC'c.isClosed.isOpen_compl.mem_nhds fun h => ?_)
        (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 ?_)))
      · exact (outer_subset (hC'O h)).2 htA
      · exact (mem_closedBall_zero_iff.1 (hAr htA)).trans_lt hrr'
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 hev
    filter_upwards [Ioo_mem_nhdsGT (lt_min (lt_add_of_pos_right t hδ) ht.2)] with s hs
    have hsI : s ∈ Ico (0 : ℝ) 1 := ⟨ht.1.trans hs.1.le, hs.2.trans_le (min_le_right _ _)⟩
    have hnew : ∀ u ∈ Icc (0 : ℝ) s, t < u → γ u ∈ C'ᶜ ∩ ball 0 r' := by
      intro u hu htu
      refine hball ⟨?_, hIcc s hsI hu⟩
      rw [mem_ball, Real.dist_eq, abs_of_pos (sub_pos.2 htu)]
      have := hs.2.trans_le (min_le_left _ _)
      linarith [hu.2]
    have hsplit : ∀ z ∈ A s, z ∈ A t ∨ z ∈ C'ᶜ ∩ ball 0 r' := by
      rintro z (hz | ⟨u, hu, rfl⟩)
      · exact Or.inl (Or.inl hz)
      rcases le_or_gt u t with h | h
      · exact Or.inl (Or.inr (mem_image_of_mem γ ⟨hu.1, h⟩))
      · exact Or.inr (hnew u hu h)
    have hAsr : A s ⊆ closedBall 0 r' := fun z hz => by
      rcases hsplit z hz with h | h
      · exact closedBall_subset_closedBall hrr'.le (hAr h)
      · exact ball_subset_closedBall h.2
    have hC's : C' ⊆ ball 0 1 \ A s := by
      intro z hz
      refine ⟨(outer_subset (hC'O hz)).1, fun h => ?_⟩
      rcases hsplit z h with h' | h'
      · exact (outer_subset (hC'O hz)).2 h'
      · exact h'.1 hz
    have hC'Os : C' ⊆ outer (ball 0 1) (A s) := by
      rw [outer_eq_component hr'0 hr'1 hAsr hp']
      exact hC'p.subset_connectedComponentIn hpC' hC's
    refine disjoint_left.2 fun z hz hzK => ?_
    rw [hK s] at hzK
    exact hzK.2 (hC'Os (hCC' hz))

end IGBlueprint.Lib.RingGrowth

import IGBlueprint.Lib.N30_1FinKoebeLimitDiscs

/-!
# The limit of the Koebe iteration is a circular uniformization

`LimData.onto`: the image of the limit map is relatively closed in the complement of the limit discs
(normal families for the inverse maps and Hurwitz), which is connected, so the image is all of it.
`LimData.rad_pos`: a limit disc is not a point, since the inverse map would extend over it to a map
whose value is an isolated point of a hole. `goalLimit` collects the results.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.Lib.N30_1FinKoebe

variable {n : ℕ} [NeZero n] {K : ℕ → Fin n → Set ℂ} {q R : ℝ} {ψ : Fin n → ℂ → ℂ} {c : ℕ → ℂ}
  {r : ℕ → ℝ} {h : ℕ → ℂ → ℂ}

/-- A holomorphic inverse of a univalent map. -/
theorem lim_inverse {D : Set ℂ} (hD : IsOpen D) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f D)
    (hi : InjOn f D) : ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (f '' D) ∧
      (∀ w ∈ f '' D, g w ∈ D ∧ f (g w) = w) ∧ ∀ x ∈ D, g (f x) = x := by
  refine ⟨(QuantumZipper.CA.univalentOPH hD hf hi).symm,
    QuantumZipper.CA.differentiableOn_univalentOPH_symm hD hf hi, fun w hw => ⟨?_, ?_⟩, fun x hx => ?_⟩
  · exact (QuantumZipper.CA.univalentOPH hD hf hi).map_target hw
  · exact QuantumZipper.CA.univalentOPH_apply_symm_apply hD hf hi hw
  · exact QuantumZipper.CA.univalentOPH_symm_apply_apply hD hf hi hx

variable {u : ℕ → ℕ} {F : ℂ → ℂ} {C : Fin n → ℂ} {ρ : Fin n → ℝ}

omit [NeZero n] in
theorem lim_compl_open (C : Fin n → ℂ) (ρ : Fin n → ℝ) :
    IsOpen (dom fun j => closedBall (C j) (ρ j)) :=
  (isClosed_iUnion_of_finite fun _ => isClosed_closedBall).isOpen_compl

theorem LimData.maps (hd : LimData K R c r h u F C ρ) (hs : Setup K q R ψ c r h) :
    F '' dom (K 0) ⊆ dom fun j => closedBall (C j) (ρ j) := by
  rintro _ ⟨x, hx, rfl⟩ hc
  obtain ⟨j, hj⟩ := mem_iUnion.1 hc
  exact hd.omits hs hx j hj

/-- A ball around a point off the limit discs is, after a full cycle, off all holes. -/
theorem LimData.ball_dom (hd : LimData K R c r h u F C ρ) (hs : Setup K q R ψ c r h) {w : ℂ}
    (hw : w ∈ dom fun j => closedBall (C j) (ρ j)) :
    ∃ e > 0, ∀ᶠ k in atTop, ball w e ⊆ dom (K (u k + n)) := by
  obtain ⟨e, he, hball⟩ := Metric.isOpen_iff.1 (lim_compl_open C ρ) w hw
  refine ⟨e / 2, half_pos he, ?_⟩
  filter_upwards [eventually_all.2 fun j => hd.near hs j (half_pos he)] with k hk v hv hc
  obtain ⟨j, hj⟩ := mem_iUnion.1 hc
  have h1 := hk j hj
  have h2 : Disjoint (closedBall (C j) (ρ j)) (ball w e) := by
    rw [disjoint_left]
    exact fun z hz hz' => hball hz' (mem_iUnion.2 ⟨j, hz⟩)
  rw [disjoint_closedBall_ball_iff (hd.rad_nonneg hs j) he] at h2
  rw [mem_closedBall] at h1
  rw [mem_ball] at hv
  linarith [dist_triangle_left (C j) w v]

/-- **The image of the limit map** is the complement of the limit discs. -/
theorem LimData.onto (hd : LimData K R c r h u F C ρ) (hs : Setup K q R ψ c r h) :
    F '' dom (K 0) = dom fun j => closedBall (C j) (ρ j) := by
  have hDo := lim_dom_open (hs.cfg 0)
  have hinj := hd.inj hs
  have hFo : IsOpen (F '' dom (K 0)) := QuantumZipper.CA.isOpen_image_of_injOn' hDo hd.diff hinj
  refine (hd.maps hs).antisymm ?_
  have hne : (F '' dom (K 0)).Nonempty := (hs.cfg 0).dom.nonempty.image F
  refine (lim_discs_conn C ρ (hd.rad_nonneg hs) fun i j => hd.disj hs).subset_of_closure_inter_subset
    hFo (by rwa [inter_eq_right.2 (hd.maps hs)]) ?_
  rintro w ⟨hwc, hwU⟩
  obtain ⟨e, he, hev⟩ := hd.ball_dom hs hwU
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 hev
  -- the inverse maps on the ball
  choose G hGd hGm hGi using fun i =>
    lim_inverse hDo (lim_it_diff hs i) (hs.tot i).inj
  have him : ∀ i, it h i '' dom (K 0) = dom (K i) := fun i => (hs.onto i).image_eq
  simp only [him] at hGd hGm
  have hsub : ∀ k, ball w e ⊆ dom (K (u (k + k₀) + n)) := fun k => hk₀ _ (Nat.le_add_left _ _)
  have hB : ∀ L ⊆ ball w e, IsCompact L → ∃ M, ∀ k, ∀ z ∈ L, ‖G (u (k + k₀) + n) z‖ ≤ M := by
    intro L hL _
    refine ⟨R + (‖w‖ + e), fun k z hz => ?_⟩
    have h1 := hGm _ z (hsub k (hL hz))
    have h2 := hs.bd (u (k + k₀) + n) _ h1.1
    rw [h1.2, norm_sub_rev] at h2
    have h3 := mem_ball.1 (hL hz)
    rw [dist_eq_norm] at h3
    have h4 := norm_sub_norm_le z w
    have h5 := norm_sub_norm_le (G (u (k + k₀) + n) z) z
    linarith
  obtain ⟨v, g, hv, hgd, hg⟩ := QuantumZipper.CA.montel (F := fun k => G (u (k + k₀) + n)) isOpen_ball
    (fun k => (hGd _).mono (hsub k)) hB
  have hv' : Tendsto (fun k => v k + k₀) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_add_right _ k₀) hv.tendsto_atTop
  have hF : TendstoLocallyUniformlyOn (fun k => it h (u (v k + k₀) + n)) F atTop (dom (K 0)) :=
    lim_sub (hd.conv n le_rfl) hv'
  have hww : w ∈ ball w e := mem_ball_self he
  -- it is enough that the limit of the preimages of `w` lies in the domain
  suffices hgw : g w ∈ dom (K 0) by
    refine ⟨g w, hgw, ?_⟩
    have h1 : Tendsto (fun k => G (u (v k + k₀) + n) w) atTop (𝓝[dom (K 0)] (g w)) :=
      tendsto_nhdsWithin_iff.2 ⟨hg.tendsto_at hww, Eventually.of_forall fun k =>
        (hGm _ w (hsub _ hww)).1⟩
    have h2 := hF.tendsto_comp (hd.diff.continuousOn _ hgw) hgw h1
    refine tendsto_nhds_unique h2 ?_
    refine tendsto_const_nhds.congr fun k => ((hGm _ w (hsub _ hww)).2).symm
  by_contra hgw
  -- otherwise the limit of the inverse maps is constant, by Hurwitz
  have hconst : ∀ᶠ z in 𝓝 w, g z = g w := by
    by_contra hc
    obtain ⟨k, z, hz, -, hzp⟩ := (QuantumZipper.CA.hurwitz_eventually_exists_eq isOpen_ball
      (fun k => (hGd _).mono (hsub (v k))) hg hww rfl hc one_pos).exists
    exact hgw (hzp ▸ (hGm _ z (hsub _ hz)).1)
  have hgc : EqOn g (fun _ => g w) (ball w e) :=
    lim_ident isOpen_ball isPreconnected_ball hgd (differentiableOn_const _) hww hconst
  -- but near a point of the image the inverse maps converge to the preimage
  obtain ⟨_, hx', ⟨x, hx, rfl⟩⟩ := mem_closure_iff.1 hwc _ isOpen_ball hww
  have h1 : Tendsto (fun k => G (u (v k + k₀) + n) (F x)) atTop (𝓝 x) := by
    rw [Metric.tendsto_nhds]
    intro d hd'
    filter_upwards [QuantumZipper.CA.hurwitz_eventually_exists_eq hDo
      (fun k => lim_it_diff hs (u (v k + k₀) + n)) hF hx rfl
      (QuantumZipper.CA.not_eventually_eq_of_injOn hDo hinj hx) hd'] with k ⟨z, hz, hzd, hzF⟩
    rw [← hzF, hGi _ z hz]
    exact hzd
  have h2 := tendsto_nhds_unique (hg.tendsto_at hx') h1
  have h3 : g (F x) = g w := hgc hx'
  exact hgw (by rw [← h3, h2]; exact hx)

/-- **The limit discs have positive radii.** -/
theorem LimData.rad_pos (hd : LimData K R c r h u F C ρ) (hs : Setup K q R ψ c r h) (j : Fin n) :
    0 < ρ j := by
  refine (hd.rad_nonneg hs j).lt_of_ne fun h0 => ?_
  have hDo := lim_dom_open (hs.cfg 0)
  have honto := hd.onto hs
  obtain ⟨g, hgd, hgm, hgi⟩ := lim_inverse hDo hd.diff (hd.inj hs)
  rw [honto] at hgd hgm
  set p := C j with hp
  -- a punctured ball around the point `p`
  have hpn : p ∉ dom fun j => closedBall (C j) (ρ j) := fun hc =>
    hc (mem_iUnion.2 ⟨j, mem_closedBall_self (hd.rad_nonneg hs j)⟩)
  obtain ⟨e, he, hball⟩ : ∃ e > 0, ball p e \ {p} ⊆ dom fun j => closedBall (C j) (ρ j) := by
    have h1 : IsClosed (⋃ l : {l : Fin n // l ≠ j}, closedBall (C l) (ρ l)) :=
      isClosed_iUnion_of_finite fun _ => isClosed_closedBall
    have h2 : p ∉ ⋃ l : {l : Fin n // l ≠ j}, closedBall (C l) (ρ l) := fun hc => by
      obtain ⟨l, hl⟩ := mem_iUnion.1 hc
      exact disjoint_left.1 (hd.disj hs l.2) hl (mem_closedBall_self (hd.rad_nonneg hs j))
    obtain ⟨e, he, hb⟩ := Metric.isOpen_iff.1 h1.isOpen_compl p h2
    refine ⟨e, he, fun w hw hc => ?_⟩
    obtain ⟨l, hl⟩ := mem_iUnion.1 hc
    by_cases hlj : l = j
    · subst hlj
      rw [← h0, closedBall_zero] at hl
      exact hw.2 hl
    · exact hb hw.1 (mem_iUnion.2 ⟨⟨l, hlj⟩, hl⟩)
  -- the inverse map extends over `p`
  have hbdd : BddAbove (norm ∘ g '' (ball p e \ {p})) := by
    refine ⟨R + (‖p‖ + e), ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    have h1 := hgm w (hball hw)
    have h2 := hd.bd _ h1.1
    rw [h1.2, norm_sub_rev] at h2
    have h3 := mem_ball.1 hw.1
    rw [dist_eq_norm] at h3
    have h4 := norm_sub_norm_le w p
    have h5 := norm_sub_norm_le (g w) w
    simp only [Function.comp]
    linarith
  have hGd := differentiableOn_update_limUnder_of_bddAbove (ball_mem_nhds p he) (hgd.mono hball) hbdd
  set y := limUnder (𝓝[≠] p) g
  set G := Function.update g p y
  have hGp : G p = y := Function.update_self _ _ _
  have hGne : ∀ w, w ≠ p → G w = g w := fun w hw => Function.update_of_ne hw _ _
  have hmap : 𝓝 y ≤ map G (𝓝 p) := by
    have h1 : AnalyticAt ℂ G p := hGd.analyticAt (ball_mem_nhds p he)
    rw [← hGp]
    refine h1.eventually_constant_or_nhds_le_map_nhds.resolve_left fun hc => ?_
    -- `g` is injective, so `G` is not constant near `p`
    obtain ⟨d, hd0, hdb⟩ := Metric.eventually_nhds_iff_ball.1 (hc.and (ball_mem_nhds p he))
    have hin : ∀ t : ℝ, 0 < t → t < d → p + (t : ℂ) ∈ ball p d ∧ p + (t : ℂ) ≠ p := by
      intro t ht htd
      refine ⟨?_, ?_⟩
      · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos ht]
        exact htd
      · simpa using ht.ne'
    obtain ⟨a1, a2⟩ := hin (d / 2) (by linarith) (by linarith)
    obtain ⟨b1, b2⟩ := hin (d / 3) (by linarith) (by linarith)
    have h2 := hdb _ a1
    have h3 := hdb _ b1
    have h4 : g (p + ((d / 2 : ℝ) : ℂ)) = g (p + ((d / 3 : ℝ) : ℂ)) := by
      rw [← hGne _ a2, ← hGne _ b2, h2.1, h3.1]
    have h5 := congrArg F h4
    rw [(hgm _ (hball ⟨h2.2, a2⟩)).2, (hgm _ (hball ⟨h3.2, b2⟩)).2] at h5
    have h6 := Complex.ofReal_injective (add_left_cancel h5)
    linarith
  -- near `y`, all points except `y` are preimages of points near `p`
  have hnear : ∀ N ∈ 𝓝 p, ∀ᶠ y' in 𝓝 y, y' ≠ y → ∃ w ∈ N, y' ∈ dom (K 0) ∧ F y' = w := by
    intro N hN
    have h1 : G '' (N ∩ ball p e) ∈ 𝓝 y := hmap (image_mem_map (inter_mem hN (ball_mem_nhds p he)))
    filter_upwards [h1]
    rintro _ ⟨w, hw, rfl⟩ hne
    have hwp : w ≠ p := by
      rintro rfl
      exact hne hGp
    have h2 := hgm w (hball ⟨hw.2, hwp⟩)
    rw [hGne w hwp]
    exact ⟨w, hw.1, h2⟩
  by_cases hy : y ∈ dom (K 0)
  · -- then `F` is continuous at `y`, with value different from `p`
    have h1 : F y ≠ p := fun h2 => hpn (h2 ▸ hd.maps hs ⟨y, hy, rfl⟩)
    obtain ⟨N₁, N₂, hN₁, hN₂, hy1, hp2, hdis⟩ := t2_separation h1
    have hcont : ContinuousAt F y := (hd.diff.differentiableAt (hDo.mem_nhds hy)).continuousAt
    have h2 : ∀ᶠ y' in 𝓝[≠] y, False := by
      filter_upwards [nhdsWithin_le_nhds (hnear N₂ (hN₂.mem_nhds hp2)),
        nhdsWithin_le_nhds (hcont (hN₁.mem_nhds hy1)), self_mem_nhdsWithin] with y' h3 h4 h5
      obtain ⟨w, hw, -, hw'⟩ := h3 h5
      exact disjoint_left.1 hdis h4 (hw' ▸ hw)
    exact h2.exists.elim fun _ => id
  · -- then `y` is an isolated point of a hole
    obtain ⟨l, hl⟩ := mem_iUnion.1 (not_not.1 hy)
    have h1 := ((hs.cfg 0).conn l).isPreconnected.preperfect_of_nontrivial ((hs.cfg 0).nt l) y hl
    obtain ⟨y', h2, h4⟩ := (accPt_iff_frequently.1 h1).and_eventually
      (hnear univ univ_mem) |>.exists
    obtain ⟨_, -, h5, -⟩ := h4 h2.1
    exact h5 (mem_iUnion.2 ⟨l, h2.2⟩)

/-- **The limit of the Koebe iteration.** -/
theorem goalLimit : GoalLimit := by
  intro n _ K q R ψ c r h hs hdec
  obtain ⟨u, F, C, ρ, hd⟩ := lim_data hs hdec
  refine ⟨C, ρ, F, hd.rad_pos hs, fun i j => hd.disj hs, hd.diff,
    ⟨fun x hx => hd.maps hs ⟨x, hx, rfl⟩, hd.inj hs, (hd.onto hs).symm.subset⟩, ?_⟩
  rw [← tendsto_norm_atTop_iff_cobounded]
  refine tendsto_atTop_mono' _ ?_
    (tendsto_atTop_add_const_right _ (-R) (tendsto_norm_cobounded_atTop (E := ℂ)))
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop R] with x hx
  have h1 := hd.bd x (lim_far hs hx)
  rw [norm_sub_rev] at h1
  linarith [norm_sub_norm_le x (F x)]

end IGBlueprint.Lib.N30_1FinKoebe

import IGBlueprint.Lib.N30_2FinBank

/-!
# Node 30.4, banks: the bank comparison read through any conformal chart

`tendsto_of_conf`: the countable family of charts of node 30.2 reaches every bank point also from the side of a conformal
map of a half disc which is continuous and injective on the closed half disc (no extension to the plane is asked).
`bank_conf`: the bank comparison of node 25.5 in all these maps at once.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Function
open InteractingSLE
open SupercriticalConformalCovariance (IsConformalBijection)

namespace IGBlueprint.Lib.N30_4Fin

open IGBlueprint IGBlueprint.Lib.N30_2Fin

/-- A conformal map of a half disc, continuous and injective up to the boundary. -/
structure Chart (f : ℂ → ℂ) (R : ℝ) : Prop where
  pos : 0 < R
  cont : ContinuousOn f (closure (halfDisk R))
  inj : InjOn f (closure (halfDisk R))
  diff : DifferentiableOn ℂ f (halfDisk R)

theorem real_mem_closure {R y : ℝ} (hy : y ∈ Ioo (-R) R) : (y : ℂ) ∈ closure (halfDisk R) := by
  rw [mem_closure_iff_nhdsWithin_neBot]
  have h1 : 𝓝[H] (y : ℂ) ≤ 𝓝[halfDisk R] (y : ℂ) := nhdsWithin_le_iff.2 (halfDisk_mem_nhdsWithin hy)
  have hnb : NeBot (𝓝[H] (y : ℂ)) := by
    rw [← mem_closure_iff_nhdsWithin_neBot]
    have : closure (H : Set ℂ) = {z | 0 ≤ z.im} := Complex.closure_setOfPred_lt_im 0
    rw [this]
    exact le_refl (0:ℝ)
  exact hnb.mono h1

/-- Translation along the reals at a point of the diameter. -/
theorem tendsto_add_real (x y : ℝ) : Tendsto (fun w : ℂ => y + w) (𝓝[H] (x : ℂ)) (𝓝[H] ((y + x : ℝ) : ℂ)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have : Tendsto (fun w : ℂ => (y : ℂ) + w) (𝓝 (x : ℂ)) (𝓝 ((y : ℂ) + x)) :=
      (continuous_const.add continuous_id).tendsto _
    rw [show ((y + x : ℝ) : ℂ) = (y : ℂ) + x by push_cast; rfl]
    exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with w hw
    have : 0 < w.im := hw
    show 0 < ((y : ℂ) + w).im
    simpa using this

/-- The value at a bank point is a limit from the half disc. -/
theorem Chart.tendsto {f : ℂ → ℂ} {R : ℝ} (hf : Chart f R) {y : ℝ} (hy : y ∈ Ioo (-R) R) :
    Tendsto f (𝓝[H] (y : ℂ)) (𝓝 (f y)) :=
  (hf.cont _ (real_mem_closure hy)).tendsto.mono_left
    ((nhdsWithin_le_iff.2 (halfDisk_mem_nhdsWithin hy)).trans (nhdsWithin_mono _ subset_closure))

/-- **Detection of a bank in a conformal chart.** -/
theorem tendsto_of_conf {O K B : Set ℂ} (hOo : IsOpen O) (hKO : K ⊆ O) {Gs : ℕ → ℕ → ℂ → ℂ}
    (hGs : CellMaps K Gs) {f : ℂ → ℂ} {R : ℝ} (hf : Chart f R) (hbank : ∀ y ∈ Ioo (-R) R, f (y : ℂ) ∈ K)
    (hT : MapsTo f (halfDisk R) B) (hB : Disjoint B K) {g : ℂ → ℝ}
    (hg : ∀ j : ChartIdx, j.ok O K Gs → MapsTo (j.map Gs) (halfDisk j.radius) B →
      ∀ u ∈ Ioo 0 (j.radius : ℝ), oddAcross u (g ∘ j.map Gs))
    {y : ℝ} (hy : y ∈ Ioo (-R) R) : Tendsto (fun w => g (f w)) (𝓝[H] (y : ℂ)) (𝓝 0) := by
  set p := f y with hp
  have hpK : p ∈ K := hbank y hy
  obtain ⟨y', hy', hne⟩ : ∃ y' ∈ Ioo (-R) R, y' ≠ y := by
    obtain ⟨y', h1, h2⟩ := exists_between hy.2
    exact ⟨y', ⟨hy.1.trans h1, h2⟩, h1.ne'⟩
  have hO : IsOpen (O \ {f y'}) := hOo.sdiff isClosed_singleton
  have hpO : p ∈ O \ {f y'} := by
    refine ⟨hKO hpK, fun h => hne ?_⟩
    exact_mod_cast (hf.inj (real_mem_closure hy) (real_mem_closure hy') h).symm
  obtain ⟨k, hpk, hk⟩ := exists_ratDisc hO hpO
  obtain ⟨k', hpk', hk'⟩ := exists_ratDisc isOpen_ball hpk
  have hKout : ¬ K ⊆ closedBall (ratDiscCenter k) (ratDiscRadius k) := fun h =>
    (hk (h (hbank y' hy'))).2 rfl
  -- the small half disc at the point
  have hev : ∀ᶠ w in 𝓝[H] (y : ℂ), w ∈ halfDisk R ∧ f w ∈ ball (ratDiscCenter k') (ratDiscRadius k') :=
    Filter.Eventually.and (halfDisk_mem_nhdsWithin hy) ((hf.tendsto hy).eventually (isOpen_ball.mem_nhds hpk'))
  obtain ⟨η₀, hη₀, hη₀b⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hev)
  obtain ⟨η₁, hη₁, hη₁b⟩ : ∃ η₁ > 0, ∀ x : ℝ, |x| < η₁ → y + x ∈ Ioo (-R) R := by
    have := (isOpen_Ioo (a := -R) (b := R)).mem_nhds hy
    obtain ⟨a, ha, hb⟩ := Metric.mem_nhds_iff.1 this
    exact ⟨a, ha, fun x hx => hb (by rw [mem_ball, Real.dist_eq]; simpa using hx)⟩
  set η := min η₀ η₁ with hη
  have hη0 : 0 < η := lt_min hη₀ hη₁
  let F : ℂ → ℂ := fun w => f (y + w)
  have hsh : ∀ w ∈ halfDisk η, (y : ℂ) + w ∈ halfDisk R ∧ F w ∈ ball (ratDiscCenter k') (ratDiscRadius k') := fun w hw => by
    obtain ⟨h1, h2⟩ := mem_halfDisk.1 hw
    refine hη₀b ?_ ?_
    · rw [dist_eq_norm, add_sub_cancel_left]; exact h2.trans_le (min_le_left _ _)
    · show 0 < ((y : ℂ) + w).im
      simpa using h1
  have hFd : DifferentiableOn ℂ F (halfDisk η) :=
    hf.diff.comp ((differentiable_const _).add differentiable_id).differentiableOn fun w hw => (hsh w hw).1
  have hFi : InjOn F (halfDisk η) := fun a ha b hb h =>
    add_left_cancel (hf.inj (subset_closure (hsh a ha).1) (subset_closure (hsh b hb).1) h)
  set J := F '' halfDisk η with hJ
  have hJk' : J ⊆ ball (ratDiscCenter k') (ratDiscRadius k') := by
    rintro _ ⟨z, hz, rfl⟩; exact (hsh z hz).2
  have hJB : J ⊆ B := by
    rintro _ ⟨z, hz, rfl⟩; exact hT (hsh z hz).1
  have hJo : IsOpen J := SmallGammaGeodesics.CC.isOpen_image_conf (isOpen_halfDisk η) hFd hFi
  obtain ⟨x₁, hx₁⟩ : J.Nonempty := (halfDisk_nonempty hη0).image _
  obtain ⟨c, hcx, hc⟩ := exists_ratDisc hJo hx₁
  have hcJ : ratDiscCenter c ∈ J := hc (mem_closedBall_self (ratDisc_radius_pos hcx).le)
  have hJW : J ⊆ ball (ratDiscCenter k) (ratDiscRadius k) \ K := fun z hz =>
    ⟨hk' (ball_subset_closedBall (hJk' hz)), fun h => Set.disjoint_left.1 hB (hJB hz) h⟩
  have hcW := hJW hcJ
  set V := cell (ratDiscCenter k) (ratDiscRadius k) (ratDiscCenter c) K with hV
  have hJV : J ⊆ V := ((isPreconnected_halfDisk η).image F hFd.continuousOn).subset_connectedComponentIn hcJ hJW
  have hG := hGs k c hcW hKout
  have hinv := InteractingSLE.isConformalBijection_invFunOn isOpen_ball hG
  -- the change of chart
  let Θ : ℂ → ℂ := fun w => invFunOn (Gs k c) (ball 0 1) (F w)
  have hΘd : DifferentiableOn ℂ Θ (halfDisk η) := hinv.1.comp hFd fun w hw => hJV ⟨w, hw, rfl⟩
  have hΘm : MapsTo Θ (halfDisk η) (ball 0 1) := fun w hw => hinv.2.mapsTo (hJV ⟨w, hw, rfl⟩)
  have hΘ1 : ∀ x ∈ Ioo (-η) η, Tendsto (fun z => ‖Θ z‖) (𝓝[H] (x:ℂ)) (𝓝 1) := fun x hx => by
    have hx' : y + x ∈ Ioo (-R) R := hη₁b x ((abs_lt.2 hx).trans_le (min_le_right _ _))
    refine norm_inv_tendsto hG (z := F) (p := f ((y + x : ℝ) : ℂ)) ?_ ?_ ?_
    · filter_upwards [halfDisk_mem_nhdsWithin hx] with w hw using hJV ⟨w, hw, rfl⟩
    · exact fun h => (cell_subset _ _ _ _ h).2 (hbank _ hx')
    · exact (hf.tendsto hx').comp (tendsto_add_real x y)
  obtain ⟨ω, hω, hTω, hcov⟩ := boundary_value hη0 hΘd hΘm hΘ1
  obtain ⟨δ, hδ, hsub⟩ := hcov η hη0
  obtain ⟨a, ρ, w₀, hw₀, haω, hmaps⟩ := exists_discChart hω hδ
  let j : ChartIdx := ⟨k, k', c, a, ρ⟩
  have hjJ : MapsTo (j.map Gs) (halfDisk j.radius) J := fun v hv => by
    obtain ⟨w, hw, he⟩ := hsub (hmaps hv)
    refine ⟨w, hw.1, ?_⟩
    show F w = Gs k c (discChart a v)
    rw [← he]
    exact (invFunOn_eq (hG.2.surjOn (hJV ⟨w, hw.1, rfl⟩))).symm
  have hρ : (0:ℝ) < ρ := (abs_nonneg _).trans_lt hw₀
  have hj : j.ok O K Gs := ⟨by exact_mod_cast hρ, fun v hv => (hk (ball_subset_closedBall (hk' hv))).1, hk', hcW, hKout, fun v hv =>
    ball_subset_closedBall (hJk' (hjJ hv))⟩
  obtain ⟨u, hu1, hu2⟩ := exists_between hw₀
  obtain ⟨U, hUh, hUg, hUo⟩ := hg j hj (hjJ.mono_right hJB) u ⟨(abs_nonneg _).trans_lt hu1, hu2⟩
  have hw₀u : (w₀:ℂ) ∈ ball (0:ℂ) u := by
    rw [mem_ball, dist_zero_right, Complex.norm_real]; exact hu1
  have hU0 : U w₀ = 0 := by
    have := hUo w₀ hw₀u
    rw [show star (w₀:ℂ) = w₀ from Complex.conj_ofReal w₀] at this
    linarith
  have hUc : ContinuousAt U w₀ := (hUh w₀ hw₀u).1.continuousAt
  -- the inverse chart
  have hden : 1 + cay w₀ ≠ 0 := cay_ne (by simp)
  have hωcis : ω * cis (-a) = cay w₀ := by
    rw [← haω, discChart, mul_right_comm, cis, cis, ← Complex.exp_add]; simp
  have hinvc : ContinuousAt (fun y => cayInv (y * cis (-a))) ω := by
    have h1 : ContinuousAt cayInv (ω * cis (-a)) := by
      rw [hωcis]; unfold cayInv
      exact (continuousAt_const.mul (continuousAt_const.sub continuousAt_id)).div
        (continuousAt_const.add continuousAt_id) hden
    exact ContinuousAt.comp (f := fun y : ℂ => y * cis (-a)) h1 (by fun_prop)
  have hinv0 : cayInv (ω * cis (-a)) = w₀ := by rw [hωcis, cayInv_cay (by simp)]
  have hTw : Tendsto (fun x => cayInv (Θ x * cis (-a))) (𝓝[H] 0) (𝓝 (w₀:ℂ)) := by
    have := hinvc.tendsto.comp hTω
    rwa [hinv0] at this
  have hlim : Tendsto (fun x => g (F x)) (𝓝[H] 0) (𝓝 0) := by
    have h1 : Tendsto (fun x => U (cayInv (Θ x * cis (-a)))) (𝓝[H] 0) (𝓝 0) := by
      have := hUc.tendsto.comp hTw
      rwa [hU0] at this
    have h0 : halfDisk η ∈ 𝓝[H] (0:ℂ) := by
      have := halfDisk_mem_nhdsWithin (r := η) (x := 0) ⟨by linarith, hη0⟩
      rwa [Complex.ofReal_zero] at this
    refine h1.congr' ?_
    filter_upwards [h0, hTw.eventually (isOpen_ball.mem_nhds hw₀u)] with x hx hxu
    have hxV : F x ∈ V := hJV ⟨x, hx, rfl⟩
    have hyn : ‖Θ x * cis (-a)‖ < 1 := by
      rw [norm_mul, norm_cis, mul_one]; simpa using hΘm hx
    rw [hUg ⟨cayInv_im hyn, hxu⟩]
    change g (Gs k c (cis a * cay (cayInv (Θ x * cis (-a))))) = _
    rw [cay_cayInv (one_add_ne hyn), mul_left_comm, show cis a * cis (-a) = 1 by
      rw [cis, cis, ← Complex.exp_add]; simp, mul_one]
    exact congrArg g (invFunOn_eq (hG.2.surjOn hxV))
  have hback := tendsto_add_real y (-y)
  rw [neg_add_cancel, Complex.ofReal_zero] at hback
  refine (hlim.comp hback).congr fun w => ?_
  show g (f (y + (((-y : ℝ) : ℂ) + w))) = _
  congr 2; push_cast; ring

section Prob

variable {Ω : Type} {G₁ G mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- **Bank vanishing in every conformal chart.** The mean after a union, minus the mean after the first wall, tends to
zero at every bank point, from the side of every conformal half disc which the union leaves open. -/
theorem bank_conf (H : Input25_5) [IsProbabilityMeasure P] (hg : G₁ ≤ G) (ha : G ≤ mΩ)
    {b : Background} {h M₁ M : Ω → Fld b.U} {A B : Ω → Window}
    (hh : AEMeasurable h P)
    (hs : ∀ᵐ x ∂P, B x ≤ A x ∧ A x ≤ b.U)
    (hm₁ : letI := mΩ; SplitMean b P G₁ h A M₁) (hm : letI := mΩ; SplitMean b P G h B M)
    {K : Ω → Set ℂ} (hKcl : ∀ x, IsClosed (K x)) (hKc : ∀ x, IsPreconnected (K x))
    (hKm : ∀ (a : ℂ) (t : ℝ), MeasurableSet[G₁] {x | Disjoint (closedBall a t) (K x)})
    (hKA : ∀ᵐ x ∂P, b.wall (A x) = K x) :
    ∀ᵐ x ∂P, ∀ (f : ℂ → ℂ) (R : ℝ), Chart f R → (∀ y ∈ Ioo (-R) R, f (y : ℂ) ∈ K x) →
      MapsTo f (halfDisk R) (points (B x)) → ∀ y ∈ Ioo (-R) R,
        Tendsto (fun w => hvalue (M x - M₁ x) (f w)) (𝓝[IGBlueprint.H] (y : ℂ)) (𝓝 0) := by
  have hex : ∀ k c : ℕ, ∃ F : Ω → ℂ → ℂ, (∀ z ∈ ball (0 : ℂ) 1, Measurable[G₁] fun x => F x z) ∧
      ∀ x ∈ cellOK (ratDiscCenter k) (ratDiscRadius k) (ratDiscCenter c) K,
        IsConformalBijection (F x) (ball 0 1) (cell (ratDiscCenter k) (ratDiscRadius k) (ratDiscCenter c) (K x)) := by
    intro k c
    obtain ⟨F, h1, h2⟩ := @exists_cell_map Ω G₁ K hKcl hKc hKm (ratDiscCenter k) (ratDiscRadius k) (ratDiscCenter c)
    exact ⟨F, h1, fun x hx => (h2 x hx).1⟩
  choose Fm hFm hFb using hex
  let Gs : Ω → ℕ → ℕ → ℂ → ℂ := fun x k c => Fm k c x
  have hGs : ∀ x, CellMaps (K x) (Gs x) := fun x k c h1 h2 => hFb k c x ⟨h1, h2⟩
  have hone : ∀ j : ChartIdx, ∀ᵐ x ∂P, j.ok (points b.U) (K x) (Gs x) →
      MapsTo (cutChart (Gs x) j) (halfDisk j.radius) (points (B x)) →
        ∀ u ∈ Ioo 0 (j.radius : ℝ), oddAcross u (hvalue (M x - M₁ x) ∘ cutChart (Gs x) j) := by
    intro j
    refine one_chart H hg ha hh hs hm₁ hm (@measurable_cutChart Ω G₁ Gs hFm j)
      (@measurableSet_ok Ω G₁ (points b.U) K Gs hKcl hKm hFm hGs j) ?_
    filter_upwards [hKA, hs] with x hxK hxs hx
    have hAeq : points (A x) = points b.U \ K x := by
      rw [← hxK, Background.wall, sdiff_sdiff_right_self]
      exact (inter_eq_self_of_subset_right hxs.2).symm
    obtain ⟨h1, h2, h3, h4, h5⟩ := bankChart_of_ok (hKcl x) hAeq (hGs x) hx
    have hfeq := cutChart_eqOn (Gs x) j
    refine ⟨h1, h2.congr hfeq, h3.congr hfeq.symm, h4.congr hfeq.symm, fun t ht L hL hLc => ?_⟩
    filter_upwards [h5 t ht L hL hLc, self_mem_nhdsWithin] with w hw hwr
    rwa [hfeq hwr]
  filter_upwards [ae_all_iff.2 hone, hKA, hs] with x hx hxK hxs f R hf hF1 hF2 t ht
  refine tendsto_of_conf b.U.isOpen ?_ (hGs x) hf hF1 hF2 ?_ (g := hvalue (M x - M₁ x))
    (fun j hj hjB u hu => ?_) ht
  · rw [← hxK]; exact sdiff_subset
  · rw [← hxK, Set.disjoint_left]
    exact fun z hz hzK => hzK.2 (hxs.1 hz)
  · refine oddAcross_congr (fun w hw => ?_) (hx j hj (hjB.congr (cutChart_eqOn _ j).symm) u hu)
    change hvalue _ (cutChart (Gs x) j w) = hvalue _ (j.map (Gs x) w)
    rw [cutChart_eqOn _ j (halfDisk_mono hu.2.le hw)]

end Prob

end IGBlueprint.Lib.N30_4Fin

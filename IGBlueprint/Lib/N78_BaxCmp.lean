import IGBlueprint.Lib.N78_BdsEdg
import IGBlueprint.Lib.N78_BdsRef
import IGBlueprint.Lib.N78_RingDepth
import IGBlueprint.Lib.N37_4FinGeqViw

/-!
# 78.1, `AuxReads`: the boundary of the region and the exterior of a cut ray

`K` is a cut ray (seed at 0), `u` its seed in the half plane and `π` the chart of the lens. Where the boundary of the region of the two lines lies on
`π (K + u)`, it is read in the exterior chart of `K`, along a continuous strictly increasing angle.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N78_Bax

open IGBlueprint IGBlueprint.E3 N78_Dec N78_Bds
open IGBlueprint.Lib.N24_3Fin (F J ext Hull)

/-- The complement of the half plane lies in the exterior. -/
theorem outer_mem {K : Set ℂ} {u : ℂ} (hK : Hull K) (hKH : ∀ k ∈ K, k + u ∈ H) {c : Sph} (hc : pole ∉ connectedComponentIn (pt '' K)ᶜ c) :
    ∀ z : ℂ, pt z ∈ connectedComponentIn (pt '' K)ᶜ c → z + u ∈ H := by
  intro z hz
  by_contra hzu
  set S : Set ℂ := {w | ¬ w + u ∈ H} with hS
  have hSe : S = {w : ℂ | w.im ≤ -u.im} := by
    ext w
    show ¬ (0 < (w + u).im) ↔ w.im ≤ -u.im
    rw [Complex.add_im, not_lt]; constructor <;> intro h <;> linarith
  have hSc : IsPreconnected (pt '' S) := by
    rw [hSe]
    exact (convex_halfSpace_im_le (-u.im)).isPreconnected.image _ OnePoint.continuous_coe.continuousOn
  have hp : pole ∈ closure (pt '' S) := by
    have h1 : Tendsto (fun n : ℕ => pt (-((n:ℂ) + |u.im|) * Complex.I)) atTop (𝓝 pole) := by
      refine (OnePoint.tendsto_coe_infty).comp ?_
      rw [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
      refine tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop
      have : (-((n:ℂ) + |u.im|) * Complex.I) = ((-((n:ℝ) + |u.im|) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_neg]
      exact (le_add_of_nonneg_right (abs_nonneg _)).trans (le_abs_self _)
    refine mem_closure_of_tendsto h1 (Eventually.of_forall fun n => ⟨_, ?_, rfl⟩)
    rw [hSe]
    show (-((n:ℂ) + |u.im|) * Complex.I).im ≤ -u.im
    have : (-((n:ℂ) + |u.im|) * Complex.I).im = -((n:ℝ) + |u.im|) := by simp
    rw [this]
    have h1 := le_abs_self u.im
    have h2 : (0:ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hL : IsPreconnected (insert pole (pt '' S)) :=
    hSc.subset_closure (subset_insert _ _) (insert_subset hp subset_closure)
  have hLs : insert pole (pt '' S) ⊆ (pt '' K)ᶜ := by
    rintro _ (rfl | ⟨w, hw, rfl⟩) ⟨k, hk, he⟩
    · exact OnePoint.coe_ne_infty _ he
    · exact hw (OnePoint.coe_injective he ▸ hKH k hk)
  have h1 := hL.subset_connectedComponentIn (Or.inr ⟨z, hzu, rfl⟩) hLs (Or.inl rfl)
  rw [← connectedComponentIn_eq hz] at h1
  exact hc h1

variable {e : Exp} {m : Curve × Curve} {K : Set ℂ} {u : ℂ} {π : ℂ → ℂ}

/-- A point of the region of the two lines comes from the exterior. -/
theorem region_ext (h : Fine e m) (hK : Hull K) (hKH : ∀ k ∈ K, k + u ∈ H) (hπ : DifferentiableOn ℂ π H) (hi : InjOn π H)
    (h0 : ∀ z ∈ H, π z ≠ 0) (hsub : ∀ k ∈ K, pt (π (k + u)) ∈ m.1.trace ∪ m.2.trace) {w : ℂ} (hw : w + u ∈ H) (hR : pt (π (w + u)) ∈ Rg m) :
    w ∈ ext K := by
  have hwK : w ∉ K := fun hk => Set.disjoint_left.1 (Rg_off m) hR (hsub w hk)
  have hw' : pt w ∈ (pt '' K)ᶜ := fun ⟨k, hk, he⟩ => hwK (OnePoint.coe_injective he ▸ hk)
  set C := connectedComponentIn (pt '' K)ᶜ (pt w) with hC
  by_contra hne
  have hp : pole ∉ C := fun hp => hne (by
    show pt w ∈ connectedComponentIn (pt '' K)ᶜ pole
    rw [← connectedComponentIn_eq hp]; exact mem_connectedComponentIn hw')
  have hCH := outer_mem hK hKH hp
  have hCo : IsOpen C := hK.isClosed_pt.isOpen_compl.connectedComponentIn
  -- the image of the component is open
  set Q : Sph → Sph := fun q => pt (π (value q + u)) with hQ
  set A : Set ℂ := {z | pt (z - u) ∈ C} with hA
  have hAH : A ⊆ H := fun z hz => by have := hCH _ hz; rwa [sub_add_cancel] at this
  have hAo : IsOpen A := hCo.preimage (OnePoint.continuous_coe.comp (continuous_id.sub continuous_const))
  have hRo : IsOpen (pt '' (π '' A)) :=
    OnePoint.isOpenEmbedding_coe.isOpenMap _ (N79_1Ring.isOpen_image_of_injOn QuantumZipper.isOpen_H hπ hi hAo hAH)
  -- its closure
  have hcl : IsClosed (C ∪ pt '' K) := by
    have h1 : closure C ⊆ C ∪ pt '' K := fun q hq => by
      by_contra h2
      rw [mem_union, not_or] at h2
      have h3 : IsOpen (connectedComponentIn (pt '' K)ᶜ q) := hK.isClosed_pt.isOpen_compl.connectedComponentIn
      obtain ⟨z, hz1, hz2⟩ := mem_closure_iff.1 hq _ h3 (mem_connectedComponentIn h2.2)
      have h4 : C = connectedComponentIn (pt '' K)ᶜ q := (connectedComponentIn_eq hz2).trans (connectedComponentIn_eq hz1).symm
      exact h2.1 (h4 ▸ mem_connectedComponentIn h2.2)
    refine isClosed_of_closure_subset ?_
    rw [closure_union, hK.isClosed_pt.closure_eq]
    exact union_subset h1 subset_union_right
  have hCK : ∀ q ∈ C ∪ pt '' K, q ≠ pole ∧ value q + u ∈ H := by
    rintro q (hq | ⟨k, hk, rfl⟩)
    · have h1 : q ≠ pole := fun h => hp (h ▸ hq)
      exact ⟨h1, hCH _ (by rwa [pt_value h1])⟩
    · exact ⟨OnePoint.coe_ne_infty _, hKH k hk⟩
  have hQc : ContinuousOn Q (C ∪ pt '' K) := fun q hq => by
    obtain ⟨h1, h2⟩ := hCK q hq
    have h3 : ContinuousAt π (value q + u) := (hπ.differentiableAt (QuantumZipper.isOpen_H.mem_nhds h2)).continuousAt
    have h4 : ContinuousAt (fun q => value q + u) q := (value_cont h1).add continuousAt_const
    exact (OnePoint.continuous_coe.continuousAt.comp (ContinuousAt.comp (f := fun q => value q + u) h3 h4)).continuousWithinAt
  have hM : IsClosed (Q '' (C ∪ pt '' K)) := (hcl.isCompact.image_of_continuousOn hQc).isClosed
  have hRM : pt '' (π '' A) = Q '' C := by
    ext q
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨pt (z - u), hz, by show pt (π (z - u + u)) = _; rw [sub_add_cancel]⟩
    · rintro ⟨c, hc, rfl⟩
      refine ⟨_, ⟨value c + u, ?_, rfl⟩, rfl⟩
      show pt (value c + u - u) ∈ C
      rwa [add_sub_cancel_right, pt_value (hCK c (Or.inl hc)).1]
  have hsubR : Rg m ⊆ pt '' (π '' A) := by
    refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hRo ⟨pt (π (w + u)), hR, _, ⟨w + u, ?_, rfl⟩, rfl⟩ ?_
    · show pt (w + u - u) ∈ C
      rw [add_sub_cancel_right]; exact mem_connectedComponentIn hw'
    · rintro q ⟨hq1, hq2⟩
      have h1 : q ∈ Q '' (C ∪ pt '' K) := closure_minimal (hRM ▸ image_mono subset_union_left) hM hq1
      obtain ⟨c, hc | ⟨k, hk, rfl⟩, rfl⟩ := h1
      · rw [hRM]; exact ⟨c, hc, rfl⟩
      · exact absurd (hsub k hk) (Set.disjoint_left.1 (Rg_off m) hq2)
  obtain ⟨_, ⟨z, hz, rfl⟩, hz0⟩ := hsubR (mem_connectedComponentIn h.off)
  exact h0 z (hAH hz) (OnePoint.coe_injective hz0)

/-- **The boundary of the region is read in the exterior chart.** -/
theorem compare (h : Fine e m) (hK : Hull K) (hKH : ∀ k ∈ K, k + u ∈ H) (hπ : DifferentiableOn ℂ π H) (hi : InjOn π H)
    (h0 : ∀ z ∈ H, π z ≠ 0) (hsub : ∀ k ∈ K, pt (π (k + u)) ∈ m.1.trace ∪ m.2.trace) {y r : ℝ} (hr : 0 < r)
    (hed : ∀ s ∈ Ioo (y - r) (y + r), ∃ k ∈ K, Datum.edge e m s = pt (π (k + u))) :
    ∃ ε > 0, ∃ θ : ℝ → ℝ, ContinuousOn θ (Ioo (y - ε) (y + ε)) ∧ StrictMonoOn θ (Ioo (y - ε) (y + ε)) ∧
      ∀ s ∈ Ioo (y - ε) (y + ε), Datum.edge e m s = pt (π (F K (cis (θ s)) + u)) ∧ F K (cis (θ s)) ∈ K := by
  have hHp : IsPreconnected H := (convex_halfSpace_im_gt (0:ℝ)).isPreconnected
  obtain ⟨hVo, hgd⟩ := N78_RingDepth.inverse_diff QuantumZipper.isOpen_H hHp hπ (hi.bijOn_image)
  set g := Function.invFunOn π H with hg
  have hgπ : ∀ z ∈ H, g (π z) = z := fun z hz => hi.leftInvOn_invFunOn hz
  have hπg : ∀ v ∈ π '' H, g v ∈ H ∧ π (g v) = v := fun v hv => ⟨Function.invFunOn_mem hv, Function.invFunOn_eq hv⟩
  -- a half disk whose values are in the lens
  obtain ⟨δ, hδ, hδr, hδ1, hδV⟩ : ∃ δ > 0, δ ≤ r ∧ δ ≤ 1 ∧ ∀ z : ℂ, 0 ≤ z.im → z ∈ ball (y : ℂ) δ → up e m z ∈ pt '' (π '' H) := by
    have h1 : IsOpen (pt '' (π '' H)) := OnePoint.isOpenEmbedding_coe.isOpenMap _ hVo
    obtain ⟨k, hk, he⟩ := hed y ⟨by linarith, by linarith⟩
    have h2 : up e m (y : ℂ) ∈ pt '' (π '' H) := by rw [up_real, he]; exact ⟨_, ⟨_, hKH k hk, rfl⟩, rfl⟩
    obtain ⟨δ, h3, h4⟩ := Metric.mem_nhdsWithin_iff.1 ((cont_up h) (y : ℂ) (by simp) (h1.mem_nhds h2))
    exact ⟨min δ (min r 1), lt_min h3 (lt_min hr one_pos), (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _),
      fun z hz hz' => h4 ⟨ball_subset_ball (min_le_left _ _) hz', hz⟩⟩
  set W : ℂ → ℂ := fun z => g (value (up e m z)) - u with hW
  have hWs : ∀ z : ℂ, 0 ≤ z.im → z ∈ ball (y : ℂ) δ → value (up e m z) ∈ π '' H ∧ W z + u ∈ H ∧ up e m z = pt (π (W z + u)) := fun z hz hz' => by
    obtain ⟨v, hv, he⟩ := hδV z hz hz'
    have h1 : value (up e m z) = v := by rw [← he]; rfl
    obtain ⟨h2, h3⟩ := hπg v hv
    have h4 : W z + u = g v := by rw [hW]; simp only; rw [h1, sub_add_cancel]
    exact ⟨h1 ▸ hv, h4 ▸ h2, by rw [h4, h3, he]⟩
  set O := H ∩ ball (y : ℂ) δ with hO
  have hOe : ∀ z ∈ O, W z ∈ ext K := fun z hz => by
    obtain ⟨-, h2, h3⟩ := hWs z (le_of_lt hz.1) hz.2
    exact region_ext h hK hKH hπ hi h0 hsub h2 (h3 ▸ up_mem h hz.1)
  obtain ⟨u1, u2⟩ := up_holo h y
  have hO1 : O ⊆ H ∩ ball (y : ℂ) 1 := inter_subset_inter_right _ (ball_subset_ball hδ1)
  have hWd : DifferentiableOn ℂ W O := (hgd.comp (u1.mono hO1) fun z hz => (hWs z (le_of_lt hz.1) hz.2).1).sub_const u
  have hWi : InjOn W O := fun a ha b hb hab => u2 (hO1 ha) (hO1 hb) (by
    rw [(hWs a (le_of_lt ha.1) ha.2).2.2, (hWs b (le_of_lt hb.1) hb.2).2.2, hab])
  -- the boundary values
  have hreal : ∀ s ∈ Ioo (y - δ) (y + δ), (s : ℂ) ∈ ball (y : ℂ) δ := fun s hs => mem_ball_real.2 hs
  have hWK : ∀ s ∈ Ioo (y - δ) (y + δ), W s ∈ K := fun s hs => by
    obtain ⟨k, hk, he⟩ := hed s ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have : W s = k := by
      show g (value (up e m s)) - u = k
      rw [up_real, he]
      show g (π (k + u)) - u = k
      rw [hgπ _ (hKH k hk), add_sub_cancel_right]
    rw [this]; exact hk
  have hnear : ∀ s ∈ Ioo (y - δ) (y + δ), O ∈ 𝓝[H] (s : ℂ) := fun s hs =>
    inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds (hreal s hs)))
  have hWt : ∀ s ∈ Ioo (y - δ) (y + δ), Tendsto W (𝓝[H] (s : ℂ)) (𝓝 (W s)) := fun s hs => by
    have h1 := tendsto_up h s
    obtain ⟨h2, -, h3⟩ := hWs s (by simp) (hreal s hs)
    rw [up_real] at h2 h3
    have h4 : Datum.edge e m s ≠ pole := by rw [h3]; exact OnePoint.coe_ne_infty _
    have h5 : ContinuousAt g (value (Datum.edge e m s)) := (hgd.differentiableAt (hVo.mem_nhds h2)).continuousAt
    have h6 := (h5.tendsto.comp ((value_cont h4).tendsto.comp h1)).sub_const u
    have h7 : W s = g (value (Datum.edge e m s)) - u := by rw [hW]; simp only; rw [up_real]
    rw [h7]; exact h6
  -- the exterior coordinate
  set G : ℂ → ℂ := fun z => J K (W z) with hG
  have hGd : DifferentiableOn ℂ G O := hK.J_diff.comp hWd hOe
  have hGi : InjOn G O := fun a ha b hb hab => hWi ha hb (by
    rw [← hK.F_J (hOe a ha), ← hK.F_J (hOe b hb)]; exact congrArg _ hab)
  have hGp : ∀ z ∈ O, ‖G z‖ < 1 ∧ G z ≠ 0 := fun z hz => N24_3Fin.mem_punc.1 (hK.J_mem (hOe z hz))
  have hG1 : ∀ s ∈ Ioo (y - δ) (y + δ), Tendsto (fun z => ‖G z‖) (𝓝[H] (s : ℂ)) (𝓝 1) := fun s hs =>
    (N37_4Fin.J_one hK (hWK s hs)).comp (tendsto_nhdsWithin_iff.2 ⟨hWt s hs, mem_of_superset (hnear s hs) hOe⟩)
  obtain ⟨ε, hε, hεδ, θ, t1, t2, t3⟩ := turn_near hδ hGd hGi (fun z hz => (hGp z hz).1) hG1
  refine ⟨ε, hε, θ, t1, t2, fun s hs => ?_⟩
  have hs' : s ∈ Ioo (y - δ) (y + δ) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hn1 : ‖cis (θ s)‖ = 1 := by unfold cis; exact Complex.norm_exp_ofReal_mul_I _
  have hn0 : cis (θ s) ≠ 0 := fun h => by rw [h, norm_zero] at hn1; exact zero_ne_one hn1
  have key : F K (cis (θ s)) = W s := by
    have h1 : Tendsto (fun z => F K (G z)) (𝓝[H] (s : ℂ)) (𝓝 (F K (cis (θ s)))) := by
      refine (hK.F_cont _ ⟨mem_closedBall_zero_iff.2 hn1.le, hn0⟩).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨t3 s hs, ?_⟩)
      filter_upwards [hnear s hs'] with z hz using ⟨mem_closedBall_zero_iff.2 (hGp z hz).1.le, (hGp z hz).2⟩
    have : NeBot (𝓝[H] (s : ℂ)) := N28_2P2b.neBot_real s
    refine tendsto_nhds_unique h1 ((hWt s hs').congr' ?_)
    filter_upwards [hnear s hs'] with z hz using (hK.F_J (hOe z hz)).symm
  refine ⟨?_, by rw [key]; exact hWK s hs'⟩
  rw [key, ← (hWs s (by simp) (hreal s hs')).2.2, up_real]

end IGBlueprint.Lib.N78_Bax

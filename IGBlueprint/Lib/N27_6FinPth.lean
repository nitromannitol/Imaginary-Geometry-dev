import IGBlueprint.Lib.N27_6FinCut
import IGBlueprint.Lib.N43_1FinTip

/-!
# Node 27.6: the rest of the ray in the corridor

`Cut.point`: the rest of the ray in the half-plane of the opening. `Cut.tip_comp`: a neighbourhood of the tip is in the
component next to the landing point. `Cut.path`: the rest of the ray as a path of the corridor from the origin.
`CorW.land`: this path tends to the real point which corresponds to the landing point.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N27_6Fin

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N28_2Fin
open IGBlueprint.Lib.N24_3Fin hiding back
open IGBlueprint.Lib.N25_6Fin (Alive posAt)
open IGBlueprint.Lib.N27_1Fin hiding argOf_diff argOf_arg argOf_im Wall nst mem_H Rig

variable {W : WallCollar} {U : Window} {γ : Ray} {s x : ℝ} {o : Opening} {n₀ : ℕ}

/-- The past of the ray. -/
theorem trace_past_eq (h : Fine U γ) (hs : s ≤ Ray.endTime U γ n₀) :
    (γ n₀).trace s = insert 0 (posAt U γ '' Iic s) := by
  show insert 0 _ = insert 0 _
  congr 1
  exact image_congr fun u hu => ((h.walks.read ((mem_Iic.1 hu).trans hs)).2).symm

/-- The rest of the ray in the half-plane of the opening. -/
theorem Cut.point (C : Cut W U γ s x) (h : Fine U γ) (hs : s < Ray.endTime U γ n₀) (hz : 0 < o.z.im)
    {t : ℝ} (ht : t ∈ Alive U γ) (hst : s < t) :
    posAt U γ t ∈ ext ((γ n₀).trace s) ∧ o.inv (J ((γ n₀).trace s) (posAt U γ t)) ∈ H ∧
      o.f (o.inv (J ((γ n₀).trace s) (posAt U γ t))) = J ((γ n₀).trace s) (posAt U γ t) ∧
      phys ((γ n₀).trace s) o (o.inv (J ((γ n₀).trace s) (posAt U γ t))) = posAt U γ t := by
  have hw := h.walks
  have hK := hull_trace (hw.geo n₀) hs.le
  obtain ⟨n, hn⟩ := hw.level ht
  have htr : (γ n).trace s = (γ n₀).trace s := by
    rw [trace_past_eq h hs.le, trace_past_eq h (hst.trans hn).le]
  have hle : s + ((t - s).toNNReal : ℝ) ≤ Ray.endTime U γ n := by
    rw [Real.coe_toNNReal _ (sub_nonneg.2 hst.le)]; linarith
  obtain ⟨i1, i2, i3⟩ := inward_tip_spec (hw.geo n) hle
  rw [htr, Real.coe_toNNReal _ (sub_nonneg.2 hst.le), add_sub_cancel, ← (hw.read hn.le).2] at i3
  set ζ := ((γ n).inward s).tip (t - s).toNNReal with hζ
  have h1 : ‖ζ‖ < 1 := lt_of_le_of_ne i1 fun h4 => by
    have h5 : posAt U γ t ∈ (γ n₀).trace s := i3 ▸ hK.F_circle h4
    rw [trace_past_eq h hs.le] at h5
    rcases h5 with h6 | ⟨u, hu, h6⟩
    · exact h.ne_zero ht h6
    · exact C.off t ht hst u hu h6
  have h2 : ζ ∈ (N21_3.puncDisc : Set ℂ) := mem_punc.2 ⟨h1, i2⟩
  have h3 : posAt U γ t ∈ ext ((γ n₀).trace s) := i3 ▸ hK.F_mem h2
  have h4 := N24_1Fin.f_inv_D hz (hK.J_mem h3).1
  refine ⟨h3, h4.2, h4.1, ?_⟩
  show F _ (o.f _) = _
  rw [h4.1, hK.F_J h3]

/-- It starts at the origin. -/
theorem Cut.point_lim (C : Cut W U γ s x) (h : Fine U γ) (hs : s < Ray.endTime U γ n₀) (hz : 0 < o.z.im)
    (how : o.a.w = -(γ n₀).U s) :
    Tendsto (fun t => o.inv (J ((γ n₀).trace s) (posAt U γ t))) (𝓝[>] s) (𝓝 0) := by
  have hw := h.walks
  have hg := hw.geo n₀
  have hK := hull_trace hg hs.le
  have h1 := (hg.2.2.2 s hs.le).2.2.1
  have h0 : ((γ n₀).inward s).tip 0 = o.f 0 := by
    have h1 := N28_1Fin.inward_W0 (γ n₀) s
    have h2 : radialTip ((γ n₀).inward s).W 0 = cis (((γ n₀).inward s).W 0) :=
      N23_1.radialTip_at_zero ((hg.2.2.2 s hs.le).2.2.2 0 (by simpa using hs.le)).1
    show radialTip _ 0 = _
    rw [h2, N24_3Fin.cis_inward, N24_1Fin.f_zero hz, how]
    simp
  have h2 : ContinuousWithinAt ((γ n₀).inward s).tip {t : ℝ≥0 | s + t ≤ Ray.endTime U γ n₀} 0 := h1 0 (by
    show s + ((0 : ℝ≥0) : ℝ) ≤ _
    simpa using hs.le)
  have h3 : Tendsto (fun t : ℝ => (t - s).toNNReal) (𝓝[>] s) (𝓝[{t : ℝ≥0 | s + t ≤ Ray.endTime U γ n₀}] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun t : ℝ => (t - s).toNNReal) (𝓝 s) (𝓝 (s - s).toNNReal) :=
        (continuous_real_toNNReal.comp (continuous_id.sub continuous_const)).tendsto s
      rw [sub_self, Real.toNNReal_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT hs] with t ht
      show s + ((t - s).toNNReal : ℝ) ≤ _
      rw [Real.coe_toNNReal _ (sub_nonneg.2 ht.1.le)]; linarith [ht.2]
  have h4 := h2.tendsto.comp h3
  rw [h0] at h4
  have hpi : o.f 0 ≠ o.poleImage := N24_1Fin.f_ne_pole hz (by simp)
  have h5 := (N27_1Fin.continuousAt_inv hpi).tendsto.comp h4
  rw [N24_1Fin.inv_f hz (by simp)] at h5
  refine h5.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hs] with t ht
  have hta : t ∈ Alive U γ := ⟨n₀, ht.2.le⟩
  have hle : s + ((t - s).toNNReal : ℝ) ≤ Ray.endTime U γ n₀ := by
    rw [Real.coe_toNNReal _ (sub_nonneg.2 ht.1.le)]; linarith [ht.2]
  obtain ⟨i1, i2, i3⟩ := inward_tip_spec hg hle
  rw [Real.coe_toNNReal _ (sub_nonneg.2 ht.1.le), add_sub_cancel, ← (hw.read ht.2.le).2] at i3
  have h6 := (C.point (o := o) h hs hz hta ht.1).1
  have h7 : ‖((γ n₀).inward s).tip (t - s).toNNReal‖ < 1 := lt_of_le_of_ne i1 fun h8 =>
    Hull.ext_disjoint h6 (i3 ▸ hK.F_circle h8)
  show o.inv _ = o.inv _
  rw [← i3, hK.J_F (mem_punc.2 ⟨h7, i2⟩)]
  rfl

/-- **A neighbourhood of the tip is in the component of the ray.** -/
theorem Cut.tip_comp (C : Cut W U γ s x) (h : Fine U γ) (hs : s < Ray.endTime U γ n₀) (hz : 0 < o.z.im)
    (how : o.a.w = -(γ n₀).U s) (hW : bankChart (points U) W.r W.f) {q : ℂ}
    (hq : ∀ t ∈ Alive U γ, s < t → posAt U γ t ∈ connectedComponentIn (W.f '' halfDisk W.r \ (γ n₀).trace s) q) :
    ∃ ε > 0, ∀ p ∈ H ∩ ball (0 : ℂ) ε, phys ((γ n₀).trace s) o p ∈
      connectedComponentIn (W.f '' halfDisk W.r \ (γ n₀).trace s) q := by
  have hw := h.walks
  have hg := hw.geo n₀
  have hK := hull_trace hg hs.le
  have h1 : F ((γ n₀).trace s) (o.f 0) ∈ W.f '' halfDisk W.r := by
    rw [N43_1Fin.tip_eq hg hs.le hz how, ← (hw.read hs.le).2]
    exact C.inn s C.mem le_rfl
  obtain ⟨r, hr, h2⟩ := N43_1Fin.phys_near hK hz (isOpen_coll hW) h1
  set ε := min r o.z.im with hε
  have hε0 : 0 < ε := lt_min hr hz
  have hpd : ∀ p ∈ H ∩ ball (0 : ℂ) ε, o.f p ∈ (N21_3.puncDisc : Set ℂ) := fun p hp => by
    have h3 : 0 < p.im := hp.1
    refine mem_punc.2 ⟨mem_ball_zero_iff.1 (N24_1Fin.f_mem_D hz h3), fun h0 => ?_⟩
    have h4 : p = o.z := by
      have e1 := N24_1Fin.inv_f hz h3.le
      rw [h0, inv_zero o hz] at e1; exact e1.symm
    have h5 := mem_ball_zero_iff.1 hp.2
    have h6 := (le_abs_self _).trans (Complex.abs_im_le_norm p)
    rw [h4] at h5 h6
    linarith [min_le_right r o.z.im]
  have h3 : ∀ p ∈ H ∩ ball (0 : ℂ) ε, phys ((γ n₀).trace s) o p ∈ W.f '' halfDisk W.r \ (γ n₀).trace s := fun p hp =>
    ⟨h2 p (le_of_lt (show 0 < p.im from hp.1)) ((mem_ball_zero_iff.1 hp.2).trans_le (min_le_left _ _)),
      Hull.ext_disjoint (hK.F_mem (hpd p hp))⟩
  have hfc : ContinuousOn (phys ((γ n₀).trace s) o) (H ∩ ball (0 : ℂ) ε) :=
    hK.F_diff.continuousOn.comp ((N24_1Fin.continuousOn_f hz).mono fun p hp => le_of_lt (show 0 < p.im from hp.1)) hpd
  have h4 : IsPreconnected (phys ((γ n₀).trace s) o '' (H ∩ ball (0 : ℂ) ε)) :=
    ((N27_1Fin.convex_H.inter (convex_ball _ _)).isPreconnected).image _ hfc
  have h5 := C.point_lim h hs hz how
  obtain ⟨t, h6, h7⟩ := ((h5.eventually (ball_mem_nhds (0 : ℂ) hε0)).and (Ioo_mem_nhdsGT hs)).exists
  have hta : t ∈ Alive U γ := ⟨n₀, h7.2.le⟩
  obtain ⟨-, j1, -, j2⟩ := C.point (o := o) h hs hz hta h7.1
  have h8 := hq t hta h7.1
  refine ⟨ε, hε0, fun p hp => ?_⟩
  have h9 := h4.subset_connectedComponentIn ⟨_, ⟨j1, h6⟩, j2⟩ (by rintro _ ⟨p, hp, rfl⟩; exact h3 p hp)
  rw [← connectedComponentIn_eq h8] at h9
  exact h9 ⟨p, hp, rfl⟩

variable {A : Set ℂ} {G k₀ Q : ℂ → ℂ} {δ x₀ : ℝ}

/-- **The rest of the ray as a path of the corridor.** -/
theorem Cut.path (C : Cut W U γ s x) (h : Fine U γ) (hs : s < Ray.endTime U γ n₀) (how : o.a.w = -(γ n₀).U s)
    (D : CorW ((γ n₀).trace s) o W x₀ A G k₀ Q δ) (hA : ∀ t ∈ Alive U γ, s < t → posAt U γ t ∈ A) :
    ∃ v : ℝ → ℂ, ContinuousOn v (Alive U γ ∩ Ici s) ∧ v s = 0 ∧
      ∀ t ∈ Alive U γ, s < t → v t ∈ H ∧ phys ((γ n₀).trace s) o (G (v t)) = posAt U γ t := by
  classical
  have hz := D.tip.hz
  have hw := h.walks
  have ho := isOpen_alive hw
  set Φ : ℂ → ℂ := fun u => phys ((γ n₀).trace s) o (G u) with hΦ
  have hΦd : DifferentiableOn ℂ Φ H := D.tip.phys_diff
  have hΦi : InjOn Φ H := D.tip.phys_inj
  let g : ℂ → ℂ := Function.invFunOn Φ H
  have hg : ∀ w ∈ A, g w ∈ H ∧ Φ (g w) = w := fun w hw =>
    ⟨Function.invFunOn_mem (D.bij.surjOn hw), Function.invFunOn_eq (D.bij.surjOn hw)⟩
  have hAo : IsOpen A := by
    rw [← D.bij.image_eq]; exact SmallGammaGeodesics.CC.isOpen_image_conf N27_1Fin.isOpen_H hΦd hΦi
  have hgc : ContinuousOn g A := by
    have := SmallGammaGeodesics.CC.differentiableOn_leftInv N27_1Fin.isOpen_H hΦd hΦi
      (fun u hu => hΦi.leftInvOn_invFunOn hu)
    rw [D.bij.image_eq] at this
    exact this.continuousOn
  let v : ℝ → ℂ := fun t => if t ≤ s then 0 else g (posAt U γ t)
  have hv0 : v s = 0 := ite_eq_left le_rfl
  have hv1 : ∀ t, s < t → v t = g (posAt U γ t) := fun t ht => ite_eq_right (not_le.2 ht)
  have hvH : ∀ t ∈ Alive U γ, s < t → v t ∈ H ∧ Φ (v t) = posAt U γ t := fun t ht hst => by
    rw [hv1 t hst]; exact hg _ (hA t ht hst)
  refine ⟨v, fun t ht => ?_, hv0, hvH⟩
  rcases eq_or_lt_of_le (mem_Ici.1 ht.2) with h1 | h1
  · subst h1
    have h2 : Tendsto v (𝓝[>] s) (𝓝 0) := by
      have h3 := C.point_lim h hs hz how
      have h4 := (D.tip.chart.cont_back (zero_mem_S0 D.tip.chart.pos)).tendsto
      have hb0 : back G k₀ δ (hat G k₀ 0) = 0 := D.tip.chart.back_hat (zero_mem_S0 D.tip.chart.pos)
      rw [hb0, D.tip.chart.hat_zero] at h4
      refine (h4.comp h3).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hs] with t ht
      have hta : t ∈ Alive U γ := ⟨n₀, ht.2.le⟩
      obtain ⟨j0, j1, j2, j3⟩ := C.point (o := o) h hs hz hta ht.1
      obtain ⟨k1, k2⟩ := hvH t hta ht.1
      have h5 : o.f (G (v t)) = J ((γ n₀).trace s) (posAt U γ t) := by
        refine D.tip.hull.F_inj (D.tip.punc_mem k1) (D.tip.hull.J_mem j0) ?_
        rw [D.tip.hull.F_J j0]; exact k2
      have h6 : G (v t) = o.inv (J ((γ n₀).trace s) (posAt U γ t)) := by
        rw [← h5, N24_1Fin.inv_f hz (le_of_lt (show 0 < (G (v t)).im from D.tip.chart.maps k1))]
      show back G k₀ δ (o.inv (J ((γ n₀).trace s) (posAt U γ t))) = v t
      rw [← h6, ← hat_up k1 (g := G) (k := k₀), D.tip.chart.back_hat (Or.inl k1)]
    have h3 : ContinuousWithinAt v (Ici s) s := by
      rw [← Ioi_insert]
      refine continuousWithinAt_insert_self.2 ?_
      show Tendsto _ _ _
      rw [hv0]; exact h2
    exact h3.mono inter_subset_right
  · have h2 : ContinuousAt (fun t => g (posAt U γ t)) t :=
      ContinuousAt.comp (g := g) (hgc.continuousAt (hAo.mem_nhds (hA t ht.1 h1))) (hw.continuousAt_pos ht.1)
    refine (h2.congr ?_).continuousWithinAt
    filter_upwards [Ioi_mem_nhds h1] with y hy using (hv1 y hy).symm

/-- **The end of the path.** -/
theorem CorW.land {K : Set ℂ} (D : CorW K o W x₀ A G k₀ Q δ) {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ η > 0, ∀ x : ℝ, |x - x₀| < η → ∃ y₁ ∈ Ioo (1 - ζ) (1 + ζ), y₁ ∈ Ioo (1 - δ) (1 + δ) ∧ Q y₁ = x ∧
      ∀ {l : Filter ℝ} {v g : ℝ → ℂ}, (∀ᶠ t in l, v t ∈ H ∧ phys K o (G (v t)) = g t ∧ g t ∈ W.f '' halfDisk W.r) →
        Tendsto (fun t => W.inv (g t)) l (𝓝 (x : ℂ)) → Tendsto v l (𝓝 (y₁ : ℂ)) := by
  have hδ := D.tip.chart.pos
  obtain ⟨r', hr', k, hk, hkm, hkQ, hk1⟩ := FlatAt.inverse (x := 1) (by simpa using D.flat1) hδ
  have hQx : (Q ((1 : ℝ) : ℂ)).re = x₀ := by rw [Complex.ofReal_one, D.Qs]; simp
  rw [hQx] at hk hkm hkQ
  rw [Complex.ofReal_one, D.Qs] at hk1
  rw [Complex.ofReal_one] at hkm
  have hkc : ∀ z ∈ ball (x₀ : ℂ) r', ContinuousAt k z := fun z hz =>
    hk.diff.continuousOn.continuousAt (isOpen_ball.mem_nhds hz)
  obtain ⟨η, hη, h1⟩ := Metric.continuousAt_iff.1 (hkc _ (mem_ball_self hr')) ζ hζ
  refine ⟨min η r', lt_min hη hr', fun x hx => ?_⟩
  have hxd : dist (x : ℂ) x₀ = |x - x₀| := by rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real]; rfl
  have hxb : (x : ℂ) ∈ ball (x₀ : ℂ) r' := by rw [mem_ball, hxd]; exact hx.trans_le (min_le_right _ _)
  have h2 : k x = ((k x).re : ℂ) := Complex.ext rfl (hk.real _ hxb (Complex.ofReal_im x))
  have key : ∀ {a : ℝ}, dist (k x) 1 < a → (k x).re ∈ Ioo (1 - a) (1 + a) := fun {a} h3 => by
    rw [h2, dist_eq_norm, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt] at h3
    exact ⟨by linarith [h3.1], by linarith [h3.2]⟩
  refine ⟨(k x).re, key ?_, key (hkm hxb), by rw [← h2, hkQ _ hxb], fun {l v g} hv hl => ?_⟩
  · have := h1 (x := (x : ℂ)) (by rw [hxd]; exact hx.trans_le (min_le_left _ _))
    rwa [hk1] at this
  rw [← h2]
  refine ((hkc _ hxb).tendsto.comp hl).congr' ?_
  filter_upwards [hv, hl.eventually (isOpen_ball.mem_nhds hxb)] with t ⟨i1, i2, i3⟩ h3
  have h4 := winv_mem i3
  have h5 : k (W.inv (g t)) ∈ H := hk.up _ h3 h4.1.1
  have h6 : phys K o (G (k (W.inv (g t)))) = W.f (Q (k (W.inv (g t)))) := D.eq1 ⟨h5, hkm h3⟩
  rw [hkQ _ h3, h4.2] at h6
  exact D.tip.phys_inj h5 i1 (h6.trans i2.symm)

end IGBlueprint.Lib.N27_6Fin

import IGBlueprint.Lib.N47_2FinLawWid
import IGBlueprint.Lib.N47_2FinLawPal
import IGBlueprint.Lib.N27_4FinClock
import IGBlueprint.Lib.N47_2FinPasClk

/-!
# Node 47.2, step `LawStep`: the secants of the image of a walk

`walk_sec`: the arguments of the secants of a walk are `br`, jointly continuous. `escape`: the secants of the image of a walk under the map
of a hull, with the lift `Wide` plus the arguments along the walk, end in the closed half-plane. `escape_curve`: the same for the curve.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology
open scoped Real

namespace IGBlueprint.Lib.N47_2FinLaw

open IGBlueprint IGBlueprint.Lib

variable {G : ℂ → ℂ} {l : ℂ → ℝ} {L : ℂ → ℂ → ℝ} {W : ℝ → ℂ}

theorem ar0_eq_arg {w : ℂ} (hw : 0 ≤ w.im) (h0 : w ≠ 0) : ar0 w = w.arg := by
  obtain ⟨n, hn⟩ := N27_1Fin.argOf_diff (ar0_argOf h0) (N27_1Fin.argOf_arg h0)
  have h1 := ar0_mem hw
  have h2 : w.arg ∈ Icc 0 π := ⟨Complex.arg_nonneg_iff.2 hw, Complex.arg_le_pi _⟩
  have hn' : ar0 w - w.arg = n * (2 * π) := hn
  have h3 : n = 0 := by
    have hp := Real.pi_pos
    have h4 : -π ≤ n * (2 * π) := by rw [← hn']; linarith [h1.1, h2.2]
    have h5 : (n : ℝ) * (2 * π) ≤ π := by rw [← hn']; linarith [h1.2, h2.1]
    have h6 : (-1 : ℝ) < n := by by_contra h; nlinarith [not_lt.1 h]
    have h7 : (n : ℝ) < 1 := by by_contra h; nlinarith [not_lt.1 h]
    have h8 : -1 < n := by exact_mod_cast h6
    have h9 : n < 1 := by exact_mod_cast h7
    omega
  rw [h3, Int.cast_zero, zero_mul] at hn'
  linarith

theorem br_zero (z : ℂ) : br W 0 z = ar0 (z - W 0) := by
  unfold br N29_5Fin.turn
  split_ifs <;> simp

/-- **The secants of a walk.** -/
theorem walk_sec (hW : Path01 W) : ∃ a : ℝ → ℝ → ℝ, liftedSecants (Ico 0 1) W a ∧ ∀ s t, 0 ≤ s → s < t → t < 1 → a s t = br W s (W t) := by
  obtain ⟨a, ha, h0⟩ := N27_4Fin.exists_secants hW.cont hW.inj fun t ht => by rw [Complex.sub_im, hW.zero, sub_zero]; exact hW.up t ht
  refine ⟨a, ha, fun s t hs hst ht => ?_⟩
  have hseg := hW.seg (hst.trans ht)
  have hne := hW.ne hst ht hs
  have hp : ∀ r ∈ Icc 0 s, (r, t) ∈ secantDomain (Ico (0 : ℝ) 1) := fun r hr =>
    ⟨⟨hr.1, (hr.2.trans_lt hst).trans ht⟩, ⟨hs.trans hst.le, ht⟩, hr.2.trans_lt hst⟩
  refine N27_1Fin.lift_unique (X := ℝ) (S := Icc 0 s) (a := fun r => a r t) (b := fun r => br W r (W t)) (w := fun r => W t - W r)
    isPreconnected_Icc (ha.1.comp (f := fun r : ℝ => (r, t)) (by fun_prop) hp) (br_time hs hseg hne) (fun r hr => ha.2 _ (hp r hr))
    (fun r hr => br_argOf hr.1 (hseg.mono (Icc_subset_Icc le_rfl hr.2)) fun q hq => hne q ⟨hq.1, hq.2.trans hr.2⟩)
    (x₀ := 0) ⟨le_rfl, hs⟩ ?_ s ⟨hs, le_rfl⟩
  have ht0 : t ∈ Ioo (0 : ℝ) 1 := ⟨hs.trans_lt hst, ht⟩
  show a 0 t = br W 0 (W t)
  rw [h0 t ht0, br_zero, ar0_eq_arg]
  · rw [Complex.sub_im, hW.zero, sub_zero]; exact hW.up t ⟨ht0.1.le, ht⟩
  · exact sub_ne_zero.2 fun e => ht0.1.ne' (hW.inj ⟨ht0.1.le, ht⟩ ⟨le_rfl, one_pos⟩ e)

/-- **The secants of the image of a walk.** -/
theorem escape (hL : Wide G l L) (hW : Path01 W) (hinf : Tendsto W (𝓝[<] (1 : ℝ)) (cobounded ℂ))
    (hd : ∀ s t, 0 ≤ s → s < t → t < 1 → G (W s) ≠ G (W t)) :
    ∃ A : ℝ → ℝ → ℝ, liftedSecants (Ico 0 1) (G ∘ W) A ∧ (∀ s ∈ Ico (0 : ℝ) 1, ∀ᶠ t in 𝓝[<] (1 : ℝ), A s t ∈ Ioo (-(π/2)) (3*π/2)) ∧
      ∀ s t, 0 ≤ s → s < t → t < 1 → A s t = L (W s) (W t) + br W s (W t) := by
  obtain ⟨a, ha, hab⟩ := walk_sec hW
  have hD : ∀ p ∈ secantDomain (Ico (0 : ℝ) 1), (W p.1, W p.2) ∈ Dif G := fun p hp =>
    ⟨⟨cl_iff.2 (hW.up _ hp.1), cl_iff.2 (hW.up _ hp.2.1)⟩, fun e => hp.2.2.ne (hW.inj hp.1 hp.2.1 e), hd _ _ hp.1.1 hp.2.2 hp.2.1.2⟩
  have hc : ContinuousOn (fun p : ℝ × ℝ => (W p.1, W p.2)) (secantDomain (Ico (0 : ℝ) 1)) :=
    (hW.cont.comp continuousOn_fst fun p hp => hp.1).prodMk (hW.cont.comp continuousOn_snd fun p hp => hp.2.1)
  refine ⟨fun s t => L (W s) (W t) + a s t, ⟨?_, fun p hp => ?_⟩, fun s hs => ?_, fun s t h1 h2 h3 => congrArg (L (W s) (W t) + ·) (hab s t h1 h2 h3)⟩
  · exact (hL.cont.comp hc hD).add ha.1
  · have h1 := argMul (hL.arg _ _ (hD p hp)).1 (ha.2 p hp)
    rwa [div_mul_cancel₀ _ (ha.2 p hp).1] at h1
  · have h1 : Tendsto W (𝓝[<] (1 : ℝ)) (cobounded ℂ ⊓ 𝓟 (closure H)) := tendsto_inf.2 ⟨hinf, tendsto_principal.2 (by
      filter_upwards [Ico_mem_nhdsLT (show (0 : ℝ) < 1 from one_pos)] with r hr using cl_iff.2 (hW.up r hr))⟩
    have h2 := ((hL.far (W s) (cl_iff.2 (hW.up s hs))).comp h1).eventually (Metric.ball_mem_nhds 0 (show (0 : ℝ) < 1 / 2 by norm_num))
    have h3 := hinf.eventually (br_far hs.1 (hW.seg hs.2) (show (0 : ℝ) < 1 / 2 by norm_num))
    filter_upwards [h2, h3, Ioo_mem_nhdsLT hs.2] with t h4 h5 h6
    show L (W s) (W t) + a s t ∈ _
    rw [hab s t hs.1 h6.1 h6.2]
    have h7 := ar0_mem (w := W t - W 0) (by rw [Complex.sub_im, hW.zero, sub_zero]; exact hW.up t ⟨hs.1.trans h6.1.le, h6.2⟩)
    rw [Real.dist_eq, sub_zero] at h4
    have h8 := abs_lt.1 (show |L (W s) (W t)| < 1 / 2 from h4)
    have h9 := abs_lt.1 h5
    have hp := Real.pi_gt_three
    constructor <;> linarith [h7.1, h7.2, h8.1, h8.2, h9.1, h9.2]

theorem inv_cont {K : Set ℝ} (hK : IsCompact K) {F : ℝ → ℝ} (hF : ContinuousOn F K) (hinj : InjOn F K) :
    ContinuousOn (Function.invFunOn F K) (F '' K) := by
  rw [continuousOn_iff_isClosed]
  intro t ht
  refine ⟨F '' (t ∩ K), ((hK.inter_left ht).image_of_continuousOn (hF.mono inter_subset_right)).isClosed, ?_⟩
  ext y
  constructor
  · rintro ⟨hyt, x, hx, rfl⟩
    have hgx : Function.invFunOn F K (F x) = x := hinj.leftInvOn_invFunOn hx
    refine ⟨⟨x, ⟨?_, hx⟩, rfl⟩, x, hx, rfl⟩
    rw [mem_preimage, hgx] at hyt
    exact hyt
  · rintro ⟨⟨x, hx, rfl⟩, -⟩
    have hgx : Function.invFunOn F K (F x) = x := hinj.leftInvOn_invFunOn hx.2
    exact ⟨by rw [mem_preimage, hgx]; exact hx.1, x, hx.2, rfl⟩

/-- **The secants of the curve.** -/
theorem escape_curve {c d : Curve} {F : SphereMap} {σ : ℝ → ℝ} (h : N47_2Fin.Seen c d F σ) {v : ℝ → ℂ}
    (hv : ∀ r ∈ Ico (0 : ℝ) 1, value (F (c.run r)) = v r) {A : ℝ → ℝ → ℝ} (hA : liftedSecants (Ico 0 1) v A)
    (he : ∀ s ∈ Ico (0 : ℝ) 1, ∀ᶠ t in 𝓝[<] (1 : ℝ), A s t ∈ Ioo (-(π/2)) (3*π/2)) :
    ∃ a, escapingSecants d a ∧ ∀ s ∈ Ico (0 : ℝ) 1, ∀ t ∈ Ico (0 : ℝ) 1, a (σ s) (σ t) = A s t := by
  set I : Set ℝ := Icc 0 1 with hI
  have hinj : InjOn σ I := h.mono.injOn
  have him : σ '' I = I := Subset.antisymm (image_subset_iff.2 fun t ht => h.mem ht) fun y hy => h.surj hy
  set τ := Function.invFunOn σ I with hτ
  have hτc : ContinuousOn τ I := by
    have := inv_cont (K := I) isCompact_Icc h.cont.continuousOn hinj
    rwa [him] at this
  have hτm : ∀ y ∈ I, τ y ∈ I ∧ σ (τ y) = y := fun y hy => ⟨Function.invFunOn_mem (h.surj hy), Function.invFunOn_eq (h.surj hy)⟩
  have hτσ : ∀ x ∈ I, τ (σ x) = x := fun x hx => hinj (hτm _ (h.mem hx)).1 hx (hτm _ (h.mem hx)).2
  have hτ' : ∀ {x y}, x ∈ I → y ∈ I → x < y → τ x < τ y := fun {x y} hx hy hxy => by
    by_contra hn
    have h1 := h.mono.monotoneOn (hτm y hy).1 (hτm x hx).1 (not_lt.1 hn)
    rw [(hτm y hy).2, (hτm x hx).2] at h1
    exact absurd hxy (not_lt.2 h1)
  have h01 : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  have hτ1 : τ 1 = 1 := by have := hτσ 1 h01; rwa [h.one] at this
  have hIco : ∀ y ∈ Ico (0 : ℝ) 1, τ y ∈ Ico (0 : ℝ) 1 := fun y hy =>
    ⟨(hτm y (Ico_subset_Icc_self hy)).1.1, by rw [← hτ1]; exact hτ' (Ico_subset_Icc_self hy) h01 hy.2⟩
  have hrun : ∀ y ∈ Ico (0 : ℝ) 1, (value ∘ d.run) y = v (τ y) := fun y hy => by
    have h1 := h.run (τ y) (hτm y (Ico_subset_Icc_self hy)).1
    rw [(hτm y (Ico_subset_Icc_self hy)).2] at h1
    rw [Function.comp_apply, h1, hv _ (hIco y hy)]
  have hdom : MapsTo (fun p : ℝ × ℝ => (τ p.1, τ p.2)) (secantDomain (Ico (0 : ℝ) 1)) (secantDomain (Ico (0 : ℝ) 1)) := fun p hp =>
    ⟨hIco _ hp.1, hIco _ hp.2.1, hτ' (Ico_subset_Icc_self hp.1) (Ico_subset_Icc_self hp.2.1) hp.2.2⟩
  refine ⟨fun s t => A (τ s) (τ t), ⟨⟨?_, fun p hp => ?_⟩, fun s hs => ?_⟩, fun s hs t ht => ?_⟩
  · have h1 : ContinuousOn (fun p : ℝ × ℝ => (τ p.1, τ p.2)) (secantDomain (Ico (0 : ℝ) 1)) :=
      (hτc.comp continuousOn_fst fun p hp => Ico_subset_Icc_self hp.1).prodMk
        (hτc.comp continuousOn_snd fun p hp => Ico_subset_Icc_self hp.2.1)
    exact hA.1.comp h1 hdom
  · rw [hrun _ hp.1, hrun _ hp.2.1]
    exact hA.2 _ (hdom hp)
  · have h1 : Tendsto τ (𝓝[<] (1 : ℝ)) (𝓝[<] (1 : ℝ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h2 := (hτc 1 h01).tendsto
        rw [hτ1] at h2
        refine h2.mono_left (nhdsWithin_le_iff.2 ?_)
        filter_upwards [Ico_mem_nhdsLT (show (0 : ℝ) < 1 from one_pos)] with r hr using Ico_subset_Icc_self hr
      · filter_upwards [Ico_mem_nhdsLT (show (0 : ℝ) < 1 from one_pos)] with r hr using (hIco r hr).2
    exact h1.eventually (he (τ s) (hIco s hs))
  · show A (τ (σ s)) (τ (σ t)) = _
    rw [hτσ s (Ico_subset_Icc_self hs), hτσ t (Ico_subset_Icc_self ht)]

end IGBlueprint.Lib.N47_2FinLaw

import IGBlueprint.Lib.N79_1FedSrpPts
import IGBlueprint.Lib.N27_3FinSide
import IGBlueprint.Lib.N79_1FedStyGlu

/-!
# `follows_edge` of node 79.1, the stay at a repeated contact: the plane topology

`arc_low`: a simple arc through a point `Y` of the edge. Each of its points shortly after `Y` is a limit of points which are joined to the half-plane behind the
edge, near `Y` and off the arc. `rest_in`: so if the path is not low for the line and the line is not low for the path, then the line stays on the path.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N79_1Fed

open IGBlueprint

theorem arc_low {w : ℝ → ℂ} (hwc : ContinuousOn w (Icc 0 1)) (hwi : InjOn w (Icc 0 1)) {τ : ℝ} (hτ : τ ∈ Ioo (0:ℝ) 1) (h0 : (w τ).re = 0)
    (hre : ∀ u ∈ Icc (0:ℝ) 1, 0 ≤ (w u).re) {r : ℝ} (hr : 0 < r) :
    ∃ δ > 0, ∀ σ ∈ Ioo τ (τ + δ), ∀ ρ > 0, ∃ q ∈ ball (w σ) ρ, Low (w '' Icc 0 1) (w τ) r q := by
  obtain ⟨F, -, -, hm, him⟩ := N27_3Fin.exists_flat_arc hwc hwi
  -- the coordinate on the arc
  set g : ℝ → ℝ := fun u => (F (w u)).re with hg
  have hgF : ∀ u ∈ Ioo (0:ℝ) 1, F (w u) = (g u : ℂ) := fun u hu => Complex.ext (by simp [hg]) (by simp [him u hu])
  have hgc : ContinuousOn g (Ioo 0 1) := Complex.continuous_re.comp_continuousOn (F.continuous.comp_continuousOn (hwc.mono Ioo_subset_Icc_self))
  set u₁ := τ / 2 with hu₁
  set u₂ := (τ + 1) / 2 with hu₂
  have i1 : u₁ ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hτ.1], by linarith [hτ.1, hτ.2]⟩
  have i2 : u₂ ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have i3 : u₁ < τ := by linarith [hτ.1]
  have i4 : τ < u₂ := by linarith [hτ.2]
  -- the rest of the arc is away from the point
  set K : Set ℂ := w '' (Icc 0 u₁ ∪ Icc u₂ 1) with hK
  have hsub : Icc 0 u₁ ∪ Icc u₂ 1 ⊆ Icc (0:ℝ) 1 := union_subset (Icc_subset_Icc_right i1.2.le) (Icc_subset_Icc_left i2.1.le)
  have hKc : IsCompact K := (isCompact_Icc.union isCompact_Icc).image_of_continuousOn (hwc.mono hsub)
  have hτK : w τ ∉ K := by
    rintro ⟨u, hu, e⟩
    have := hwi (hsub hu) (Ioo_subset_Icc_self hτ) e
    rcases hu with hu | hu
    · linarith [hu.2]
    · linarith [hu.1]
  have hO : IsOpen (F.symm ⁻¹' (Kᶜ ∩ ball (w τ) r)) := (hKc.isClosed.isOpen_compl.inter isOpen_ball).preimage F.symm.continuous
  obtain ⟨ρ₀, hρ₀, hb⟩ := Metric.isOpen_iff.1 hO (g τ : ℂ) (by
    show F.symm (g τ : ℂ) ∈ Kᶜ ∩ ball (w τ) r
    rw [← hgF τ hτ, F.symm_apply_apply]; exact ⟨hτK, mem_ball_self hr⟩)
  set ρ := min ρ₀ (min (g τ - g u₁) (g u₂ - g τ)) with hρ
  have hρp : 0 < ρ := lt_min hρ₀ (lt_min (sub_pos.2 (hm i1 hτ i3)) (sub_pos.2 (hm hτ i2 i4)))
  have hin : ∀ z ∈ ball (g τ : ℂ) ρ, F.symm z ∈ ball (w τ) r ∧ (z.im ≠ 0 → F.symm z ∉ w '' Icc 0 1) := fun z hz => by
    have h1 := hb (ball_subset_ball (min_le_left _ _) hz)
    refine ⟨h1.2, ?_⟩
    rintro hz0 ⟨u, hu, e⟩
    by_cases h2 : u ∈ Icc 0 u₁ ∪ Icc u₂ 1
    · exact h1.1 ⟨u, h2, e⟩
    · have h3 : u ∈ Ioo (0:ℝ) 1 := by
        rw [mem_union, not_or] at h2
        refine ⟨lt_of_not_ge fun h => h2.1 ⟨hu.1, h.trans i1.1.le⟩, lt_of_not_ge fun h => h2.2 ⟨i2.2.le.trans h, hu.2⟩⟩
      have h4 := hgF u h3
      rw [e, F.apply_symm_apply] at h4
      exact hz0 (by rw [h4]; exact Complex.ofReal_im _)
  -- a real point near `g τ` is on the arc
  have hreal : ∀ z ∈ ball (g τ : ℂ) ρ, z.im = 0 → F.symm z ∈ w '' Icc 0 1 := fun z hz hz0 => by
    have e : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [hz0])
    have h1 : |z.re - g τ| < ρ := by
      rw [mem_ball_iff_norm, e, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hz; exact hz
    have h2 := abs_lt.1 h1
    have h3 : ρ ≤ g τ - g u₁ := (min_le_right _ _).trans (min_le_left _ _)
    have h4 : ρ ≤ g u₂ - g τ := (min_le_right _ _).trans (min_le_right _ _)
    obtain ⟨u, hu, e1⟩ := intermediate_value_Icc (i3.trans i4).le (hgc.mono fun v hv => ⟨i1.1.trans_le hv.1, hv.2.trans_lt i2.2⟩)
      (show z.re ∈ Icc (g u₁) (g u₂) from ⟨by linarith, by linarith⟩)
    have hu' : u ∈ Ioo (0:ℝ) 1 := ⟨i1.1.trans_le hu.1, hu.2.trans_lt i2.2⟩
    exact ⟨u, Ioo_subset_Icc_self hu', by rw [e, ← e1, ← hgF u hu', F.symm_apply_apply]⟩
  -- a point behind the edge
  obtain ⟨v, hv0, hvb⟩ : ∃ v : ℂ, v.re < 0 ∧ F v ∈ ball (g τ : ℂ) ρ := by
    have h1 : F ⁻¹' ball (g τ : ℂ) ρ ∈ 𝓝 (w τ) := F.continuous.continuousAt.preimage_mem_nhds (by
      rw [hgF τ hτ]; exact ball_mem_nhds _ hρp)
    obtain ⟨d, hd, hd'⟩ := Metric.mem_nhds_iff.1 h1
    refine ⟨w τ - ((d / 2 : ℝ) : ℂ), by rw [Complex.sub_re, h0, Complex.ofReal_re]; linarith, hd' ?_⟩
    rw [mem_ball_iff_norm, sub_sub_cancel_left, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith
  have hvi : (F v).im ≠ 0 := fun h => by
    obtain ⟨u, hu, e⟩ := hreal _ hvb h
    rw [F.symm_apply_apply] at e
    exact absurd (hre u hu) (not_le.2 (e ▸ hv0))
  obtain ⟨e, he, hev⟩ : ∃ e : ℝ, |e| = 1 ∧ 0 < e * (F v).im := by
    rcases lt_or_gt_of_ne hvi with h | h
    · exact ⟨-1, by simp, by linarith⟩
    · exact ⟨1, by simp, by linarith⟩
  set S : Set ℂ := ball (g τ : ℂ) ρ ∩ {z | 0 < e * z.im} with hS
  have hSc : Convex ℝ S := (convex_ball _ _).inter (by
    have : {z : ℂ | 0 < e * z.im} = (e • Complex.imLm) ⁻¹' Ioi 0 := by ext z; simp
    rw [this]; exact (convex_Ioi 0).linear_preimage _)
  have hlow : ∀ z ∈ S, Low (w '' Icc 0 1) (w τ) r (F.symm z) := fun z hz => by
    refine ⟨v, hv0, ?_⟩
    have h1 : JoinedIn S z (F v) := (hSc.isPathConnected ⟨z, hz⟩).joinedIn _ hz _ ⟨hvb, hev⟩
    have h2 := h1.map F.symm.continuous.continuousOn
    rw [F.symm_apply_apply] at h2
    refine h2.mono ?_
    rintro _ ⟨z', hz', rfl⟩
    exact ⟨(hin z' hz'.1).1, (hin z' hz'.1).2 fun h => by have := hz'.2; rw [mem_ofPred_eq, h, mul_zero] at this; exact this.false⟩
  -- the times shortly after
  have h1 : ∀ᶠ u in 𝓝 τ, u ∈ Ioo (0:ℝ) 1 ∧ F (w u) ∈ ball (g τ : ℂ) ρ := by
    have h2 : ContinuousAt (fun u => F (w u)) τ := F.continuous.continuousAt.comp (hwc.continuousAt (Icc_mem_nhds hτ.1 hτ.2))
    exact Filter.Eventually.and (Ioo_mem_nhds hτ.1 hτ.2) (h2.eventually_mem (by rw [hgF τ hτ]; exact ball_mem_nhds _ hρp))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 h1
  refine ⟨δ, hδ, fun σ hσ ρ' hρ' => ?_⟩
  obtain ⟨hσ1, hσ2⟩ := hball (show dist σ τ < δ by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hσ.1, hσ.2])
  have h2 : Tendsto (fun η : ℝ => (F (w σ)) + ((e * η : ℝ) : ℂ) * Complex.I) (𝓝[>] 0) (𝓝 (F (w σ))) := by
    have h3 : Continuous fun η : ℝ => (F (w σ)) + ((e * η : ℝ) : ℂ) * Complex.I := by fun_prop
    have h4 := (h3.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
    simpa using h4
  have h3 : Tendsto (fun η : ℝ => F.symm ((F (w σ)) + ((e * η : ℝ) : ℂ) * Complex.I)) (𝓝[>] 0) (𝓝 (w σ)) := by
    have := (F.symm.continuous.tendsto (F (w σ))).comp h2
    rwa [F.symm_apply_apply] at this
  obtain ⟨η, ⟨h4, h5⟩, h6⟩ := ((h2.eventually_mem (isOpen_ball.mem_nhds hσ2)).and (h3.eventually_mem (ball_mem_nhds _ hρ'))
    |>.and self_mem_nhdsWithin).exists
  refine ⟨_, h5, hlow _ ⟨h4, ?_⟩⟩
  have h7 : 0 < η := h6
  have h8 : e * e = 1 := by rw [← abs_mul_abs_self, he, mul_one]
  have h9 : (F (w σ) + ((e * η : ℝ) : ℂ) * Complex.I).im = e * η := by
    rw [hgF σ hσ1]; simp
  rw [mem_ofPred_eq, h9, ← mul_assoc, h8, one_mul]; exact h7

/-- **The line stays on the path**, if the path is not low for the line and the line is not low for the path. -/
theorem rest_in {A E : ℝ → ℂ} (hAc : ContinuousOn A (Icc 0 1)) (hAi : InjOn A (Icc 0 1)) (hEc : ContinuousOn E (Icc 0 1)) (hEi : InjOn E (Icc 0 1))
    {a t τ : ℝ} (ha : 0 < a) (hat : a < t) (ht : t < 1) (hτ : τ ∈ Ioo (0:ℝ) 1) (hY : E τ = A t) (h0 : (A t).re = 0) (hre : ∀ u ∈ Icc (0:ℝ) 1, 0 ≤ (E u).re)
    (hAE : ∀ u ∈ Icc a t, A u ∈ E '' Icc 0 1)
    (hR : ∃ r > 0, ∃ δ > 0, ∀ u ∈ Ioo t (t + δ), u < 1 → ¬ Low (E '' Icc 0 1) (A t) r (A u))
    (hP : ∃ r > 0, ∃ δ > 0, ∀ σ ∈ Ioo τ (τ + δ), σ < 1 → ¬ Low (A '' Icc 0 1) (A t) r (E σ)) :
    ∃ δ > 0, ∀ σ ∈ Ioo τ (τ + δ), E σ ∈ A '' Icc 0 1 := by
  obtain ⟨r₁, hr₁, δ₁, hδ₁, h1⟩ := hR
  obtain ⟨r₂, hr₂, δ₂, hδ₂, h2⟩ := hP
  have mt : t ∈ Icc (0:ℝ) 1 := ⟨(ha.trans hat).le, ht.le⟩
  -- the path is near the point only at times near `t`
  set K : Set ℂ := A '' (Icc 0 1 ∩ (Ioo a (min (t + δ₁) 1))ᶜ) with hK
  have hKc : IsCompact K := (isCompact_Icc.inter_right isOpen_Ioo.isClosed_compl).image_of_continuousOn (hAc.mono inter_subset_left)
  have hYK : A t ∉ K := by
    rintro ⟨u, hu, e⟩
    exact hu.2 ((hAi hu.1 mt e).symm ▸ ⟨hat, lt_min (by linarith) ht⟩)
  obtain ⟨r₃, hr₃, hb⟩ := Metric.isOpen_iff.1 hKc.isClosed.isOpen_compl _ hYK
  set r := min r₃ (min r₁ r₂) with hr
  have hrp : 0 < r := lt_min hr₃ (lt_min hr₁ hr₂)
  obtain ⟨δ₃, hδ₃, h3⟩ := arc_low hEc hEi hτ (by rw [hY]; exact h0) hre hrp
  rw [hY] at h3
  obtain ⟨δ₄, hδ₄, h4⟩ := Metric.continuousAt_iff.1 (hEc.continuousAt (Icc_mem_nhds hτ.1 hτ.2)) r hrp
  refine ⟨min (min δ₂ (1 - τ)) (min δ₃ δ₄), lt_min (lt_min hδ₂ (by linarith [hτ.2])) (lt_min hδ₃ hδ₄), fun σ hσ => ?_⟩
  have hσ' := hσ.2
  have q1 : σ < τ + δ₂ := hσ'.trans_le (by linarith [(min_le_left (min δ₂ (1 - τ)) (min δ₃ δ₄)).trans (min_le_left _ _)])
  have q2 : σ < 1 := hσ'.trans_le (by linarith [(min_le_left (min δ₂ (1 - τ)) (min δ₃ δ₄)).trans (min_le_right _ _)])
  have q3 : σ < τ + δ₃ := hσ'.trans_le (by linarith [(min_le_right (min δ₂ (1 - τ)) (min δ₃ δ₄)).trans (min_le_left _ _)])
  have q4 : σ < τ + δ₄ := hσ'.trans_le (by linarith [(min_le_right (min δ₂ (1 - τ)) (min δ₃ δ₄)).trans (min_le_right _ _)])
  by_contra hn
  have q5 : E σ ∈ ball (A t) r := by
    have := h4 (show dist σ τ < δ₄ by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hσ.1])
    rwa [hY] at this
  have hAcl : IsClosed (A '' Icc 0 1) := (isCompact_Icc.image_of_continuousOn hAc).isClosed
  obtain ⟨ρ, hρ, hρb⟩ := Metric.isOpen_iff.1 (isOpen_ball.inter hAcl.isOpen_compl) _ ⟨q5, hn⟩
  obtain ⟨q, hq, v, hv, hj⟩ := h3 σ ⟨hσ.1, q3⟩ ρ hρ
  -- the way from the point near the line to the half-plane behind the edge is off the path
  have hoff : JoinedIn {z | z ∈ ball (A t) r ∧ z ∉ A '' Icc 0 1} q v := by
    refine ⟨hj.somePath, fun s => ⟨(hj.somePath_mem s).1, ?_⟩⟩
    rintro ⟨u, hu, e⟩
    have hs := hj.somePath_mem s
    have hu' : u ∈ Ioo a (min (t + δ₁) 1) := by
      by_contra h'
      exact hb (ball_subset_ball (min_le_left _ _) hs.1) (e ▸ ⟨u, ⟨hu, h'⟩, rfl⟩)
    rcases le_or_gt u t with h5 | h5
    · exact hs.2 (e ▸ hAE u ⟨hu'.1.le, h5⟩)
    · refine h1 u ⟨h5, hu'.2.trans_le (min_le_left _ _)⟩ (hu'.2.trans_le (min_le_right _ _)) ⟨v, hv, ?_⟩
      rw [e]
      have := isPathConnected_iff_pathConnectedSpace.1 ((convex_Icc (0:ℝ) 1).isPathConnected ⟨0, le_rfl, zero_le_one⟩)
      have h8 : JoinedIn (univ : Set unitInterval) s 1 := isPathConnected_univ.joinedIn _ (mem_univ _) _ (mem_univ _)
      have h9 := h8.map hj.somePath.continuous.continuousOn
      rw [hj.somePath.target] at h9
      refine h9.mono ?_
      rintro _ ⟨s', -, rfl⟩
      exact ⟨ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) (hj.somePath_mem s').1, (hj.somePath_mem s').2⟩
  refine h2 σ ⟨hσ.1, q1⟩ q2 ⟨v, hv, ?_⟩
  have h6 : JoinedIn (ball (E σ) ρ) (E σ) q := ((convex_ball _ _).isPathConnected ⟨_, mem_ball_self hρ⟩).joinedIn _ (mem_ball_self hρ) _ hq
  have h7 : ball (A t) r ⊆ ball (A t) r₂ := ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _))
  have h8 : JoinedIn {z | z ∈ ball (A t) r₂ ∧ z ∉ A '' Icc 0 1} (E σ) q := h6.mono fun z hz => ⟨h7 (hρb hz).1, (hρb hz).2⟩
  exact h8.trans (hoff.mono fun z hz => ⟨h7 hz.1, hz.2⟩)

/-- **A curve runs along `E` if `E` stays on it.** -/
theorem goes_of_in {A E : Curve} (hA : A.Simple) (hE : E.Simple) {a t p τ : ℝ} (ha : 0 ≤ a) (hat : a < t) (ht : t < 1) (hp : 0 ≤ p) (hpτ : p < τ) (hτ : τ < 1)
    (he : E.part p τ = A.part a t) (h : ∃ δ > 0, ∀ σ ∈ Ioo τ (τ + δ), E.run σ ∈ A.trace) :
    ∃ b, t < b ∧ b < 1 ∧ (A.part a b).subarc E := by
  obtain ⟨δ, hδ, h⟩ := h
  set τ₁ := min (τ + δ / 2) 1 with hτ₁
  have h1 : τ < τ₁ := lt_min (by linarith) hτ
  have h11 : τ₁ ≤ 1 := min_le_right _ _
  have e0 : E.run p = A.run a := by
    have := congrArg Curve.start he
    rwa [N1_1J.part_start, N1_1J.part_start] at this
  have e1 : E.run τ = A.run t := by
    have := congrArg Curve.finish he
    rwa [N31_6.finish_part, N31_6.finish_part] at this
  have e2 : E.run '' Icc p τ = A.run '' Icc a t := by
    rw [← N15_1.trace_part E hp hpτ.le hτ.le, ← N15_1.trace_part A ha hat.le ht.le, he]
  have hin : ∀ σ ∈ Icc p τ₁, ∃ u ∈ Icc (0:ℝ) 1, A.run u = E.run σ := fun σ hσ => by
    rcases le_or_gt σ τ with h2 | h2
    · obtain ⟨u, hu, e⟩ : E.run σ ∈ A.run '' Icc a t := e2 ▸ ⟨σ, ⟨hσ.1, h2⟩, rfl⟩
      exact ⟨u, ⟨ha.trans hu.1, hu.2.trans ht.le⟩, e⟩
    · exact h σ ⟨h2, by linarith [hσ.2.trans (min_le_left (τ + δ / 2) 1)]⟩
  choose! k hk0 hk using hin
  have hI : ∀ σ ∈ Icc p τ₁, σ ∈ Icc (0:ℝ) 1 := fun σ hσ => ⟨hp.trans hσ.1, hσ.2.trans h11⟩
  have mp : p ∈ Icc p τ₁ := ⟨le_rfl, (hpτ.trans h1).le⟩
  have mτ : τ ∈ Icc p τ₁ := ⟨hpτ.le, h1.le⟩
  have ka : k p = a := hA (hk0 p mp) ⟨ha, (hat.trans ht).le⟩ ((hk p mp).trans e0)
  have kt : k τ = t := hA (hk0 τ mτ) ⟨ha.trans hat.le, ht.le⟩ ((hk τ mτ).trans e1)
  have kc : ContinuousOn k (Icc p τ₁) := by
    have hem : IsClosedEmbedding ((Icc (0:ℝ) 1).domRestrict A.run) := by
      have hc : Continuous ((Icc (0:ℝ) 1).domRestrict A.run) := (N17_2Window.continuous_run A).comp continuous_subtype_val
      exact hc.isClosedEmbedding (injOn_iff_injective.1 hA)
    have h2 : Continuous fun σ : Icc p τ₁ => (⟨k σ, hk0 σ σ.2⟩ : Icc (0:ℝ) 1) := by
      rw [hem.isInducing.continuous_iff]
      have h3 : ((Icc (0:ℝ) 1).domRestrict A.run ∘ fun σ : Icc p τ₁ => (⟨k σ, hk0 σ σ.2⟩ : Icc (0:ℝ) 1)) = fun σ : Icc p τ₁ => E.run σ :=
        funext fun σ => hk σ σ.2
      rw [h3]
      exact (N17_2Window.continuous_run E).comp continuous_subtype_val
    exact continuousOn_iff_continuous_domRestrict.2 (continuous_subtype_val.comp h2)
  have ki : InjOn k (Icc p τ₁) := fun σ hσ σ' hσ' e => hE (hI σ hσ) (hI σ' hσ') (by rw [← hk σ hσ, ← hk σ' hσ', e])
  have km : StrictMonoOn k (Icc p τ₁) := by
    rcases kc.strictMonoOn_of_injOn_Icc' (hpτ.trans h1).le ki with h2 | h2
    · exact h2
    · have := h2 mp mτ hpτ
      rw [ka, kt] at this
      linarith
  -- a time shortly after
  set q := (τ + τ₁) / 2 with hq
  have q1 : τ < q := by linarith
  have q2 : q < τ₁ := by linarith
  have mq : q ∈ Icc p τ₁ := ⟨by linarith, q2.le⟩
  have m1 : τ₁ ∈ Icc p τ₁ := ⟨(hpτ.trans h1).le, le_rfl⟩
  have b1 : t < k q := kt ▸ km mτ mq q1
  have b2 : k q < 1 := (km mq m1 q2).trans_le (hk0 τ₁ m1).2
  refine ⟨k q, b1, b2, p, ⟨hp, by linarith [hτ]⟩, q, ⟨by linarith, by linarith⟩, ?_⟩
  have hpq : p < q := hpτ.trans q1
  have hsub : Icc p q ⊆ Icc p τ₁ := Icc_subset_Icc_right q2.le
  have e3 : k '' Icc p q = Icc a (k q) := by
    rw [(kc.mono hsub).image_Icc_of_monotoneOn hpq.le (km.monotoneOn.mono hsub), ka]
  have e4 : E.run '' Icc p q = A.run '' Icc a (k q) := by
    rw [← e3, image_image]
    exact (image_congr fun σ hσ => hk σ (hsub hσ)).symm
  have s1 := N4_5B.simple_part hE hp hpq (q2.le.trans h11)
  have s2 := N4_5B.simple_part hA ha (hat.trans b1) b2.le
  have e5 : (E.part p q).run '' Icc 0 1 = (A.part a (k q)).run '' Icc 0 1 := by
    have t1 := N15_1.trace_part E hp hpq.le (q2.le.trans h11)
    have t2 := N15_1.trace_part A ha (hat.trans b1).le b2.le
    exact (t1.trans e4).trans t2.symm
  have e6 : (E.part p q).run 0 = (A.part a (k q)).run 0 := by
    have t1 := N1_1J.part_start E p q
    have t2 := N1_1J.part_start A a (k q)
    exact t1.trans (e0.trans t2.symm)
  have := N79_1Nest.part_eq_part s1 s2 (s := 1) (t := 1) ⟨one_pos, le_rfl⟩ ⟨one_pos, le_rfl⟩ e5 e6
  rwa [N79_1Nest.part_one, N79_1Nest.part_one] at this

end IGBlueprint.Lib.N79_1Fed

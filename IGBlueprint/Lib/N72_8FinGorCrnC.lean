import IGBlueprint.Lib.N72_8FinGorCrnB

/-!
# Node 72.8, `GoCorner`: two corner charts with a common past

`near_img`: near `-1` the image of the second chart is in the image of the first, the line goes to the line and the half-plane to the half-plane. The frontier of the first image near
the corner is the arc, which the second chart avoids since its image is over the open half-plane, and the wall, which is a piece of the common past and so is in the frontier of the second
image too. Both images are on the same side since both contain the upper side of the arc.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real ComplexConjugate

namespace IGBlueprint.Lib.N72_8Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_8Fin (Sample)
open IGBlueprint.Lib.N72_7Fin (real_inj)

variable {C : Set Sample} {p : ConeProfile} {x : DiskPair} {X : Curve} {t t₀ h : ℝ} {f : SphereMap} {a : ℂ → ℝ} {A : Curve} {G : HField} {l v₀ w r : ℝ}
  {y : DiskPair} {Y : Curve} {v t₁ h' : ℝ} {f' : SphereMap} {a' : ℂ → ℝ} {A' : Curve} {G' : HField} {l' v₁ w' r' : ℝ}

namespace Edge

theorem line_cl (E : Edge C p x X t t₀ h f a A G l v₀ w r) : (linePiece 0 (-1)).trace ⊆ closure half := by
  rw [N62_7Fin.Slit.line_trace]; rintro _ ⟨u, -, rfl⟩; exact cl_real u

/-- The wall. -/
theorem wall_eq (E : Edge C p x X t t₀ h f a A G l v₀ w r) (ht : t < 1) : X.run '' Icc l t = (fun u : ℝ => f (realPt u)) '' Icc (-1) 0 := by
  rw [← N15_1.trace_part X E.hl.1.le E.hl.2.le ht.le, ← E.before, E.line, (N7_4Fin.map_facts' (E.cont.mono E.line_cl)).2.2, N62_7Fin.Slit.line_trace, image_image,
    uIcc_of_ge (by norm_num)]

/-- The corner. -/
theorem corner (E : Edge C p x X t t₀ h f a A G l v₀ w r) : X.run t = realPt t₀ := by
  rw [← N60_4Fin.part_finish X l t, ← E.before, E.line]
  refine (N7_4Fin.map_facts' (E.cont.mono E.line_cl)).2.1.trans ?_
  rw [show (linePiece 0 (-1)).run 1 = realPt (-1) from N72_7Fin.line_finish _ _, E.at_]

/-- **The wall of the first chart is near the corner in the wall of the second.** -/
theorem wall_swap (E : Edge C p x X t t₀ h f a A G l v₀ w r) (E' : Edge C p y Y v t₁ h' f' a' A' G' l' v₁ w' r') (hY : Y.Simple) (ht : t < 1) (hv : v < 1)
    (hm : X.part 0 t = Y.part 0 v) : ∀ᶠ q in 𝓝 (realPt t₀), q ∈ X.run '' Icc l t → ∃ u ∈ Icc (-1 : ℝ) 0, f' (realPt u) = q := by
  have hv0 : 0 < v := E'.hl.1.trans E'.hl.2
  have ht0 : 0 < t := E.hl.1.trans E.hl.2
  have h1 : IsClosed (Y.run '' Icc 0 l') := (isCompact_Icc.image (N17_2Window.continuous_run Y)).isClosed
  have h2 : realPt t₀ ∉ Y.run '' Icc 0 l' := by
    rintro ⟨s, hs, e⟩
    have h3 : Y.run v = realPt t₀ := by rw [← E.corner, (N59_1Fin.arc_run hm).2]
    have := hY ⟨hs.1, hs.2.trans (E'.hl.2.le.trans hv.le)⟩ ⟨hv0.le, hv.le⟩ (e.trans h3.symm)
    linarith [hs.2, E'.hl.2]
  filter_upwards [h1.isOpen_compl.mem_nhds h2] with q hq hqX
  have h3 : q ∈ Y.run '' Icc 0 v := by
    rw [← N15_1.trace_part Y le_rfl hv0.le hv.le, ← hm, N15_1.trace_part X le_rfl ht0.le ht.le]
    exact image_mono (Icc_subset_Icc E.hl.1.le le_rfl) hqX
  obtain ⟨s, hs, rfl⟩ := h3
  have h4 : l' ≤ s := not_lt.1 fun h => hq ⟨s, ⟨hs.1, h.le⟩, rfl⟩
  have h5 : Y.run s ∈ Y.run '' Icc l' v := ⟨s, ⟨h4, hs.2⟩, rfl⟩
  rw [E'.wall_eq hv] at h5
  exact h5

/-- **The image of the second chart near the corner.** -/
theorem near_img (E : Edge C p x X t t₀ h f a A G l v₀ w r) (E' : Edge C p y Y v t₀ h' f' a' A' G' l' v₁ w' r') (hX : X.Simple) (hY : Y.Simple) (ht : t < 1) (hv : v < 1)
    (hm : X.part 0 t = Y.part 0 v) : ∃ ρ > 0, ∀ z ∈ ball ((-1 : ℝ) : ℂ) ρ, 0 ≤ z.im → ∃ k ∈ closure half, f k = f' (pt z) ∧ (z ∈ H → k ∈ half) ∧
      (z.im = 0 → ∃ u : ℝ, k = realPt u) := by
  obtain ⟨q₀, hq₀, on, into⟩ := E.arc_onto (y := -2) (by norm_num)
  have hval : ∀ᶠ q in 𝓝 (realPt t₀), ∀ q' : ℝ, q = realPt q' → q₀ < q' := by
    have h1 : ContinuousAt (fun q => (value q).re) (realPt t₀) := Complex.continuous_re.continuousAt.comp (N59_2Fin.continuousAt_value' (OnePoint.coe_ne_infty _))
    filter_upwards [h1.eventually (lt_mem_nhds (show q₀ < (value (realPt t₀)).re from hq₀))] with q hq q' e
    rw [e] at hq; exact hq
  have hN := (E.front_near one_pos).and ((E.wall_swap E' hY ht hv hm).and ((E'.wall_swap E hX hv ht hm.symm).and hval))
  have hc : ContinuousWithinAt (fun z : ℂ => f' (pt z)) {z | 0 ≤ z.im} ((-1 : ℝ) : ℂ) :=
    (E'.cont (pt ((-1 : ℝ) : ℂ)) (cl_real (-1))).comp (f := fun z : ℂ => pt z) OnePoint.continuous_coe.continuousWithinAt fun _ hw => cl_up hw
  have hc' : Tendsto (fun z : ℂ => f' (pt z)) (𝓝[{z | 0 ≤ z.im}] ((-1 : ℝ) : ℂ)) (𝓝 (realPt t₀)) := by
    have h1 : f' (pt ((-1 : ℝ) : ℂ)) = realPt t₀ := E'.at_
    rw [← h1]; exact hc
  have hN' := eventually_nhdsWithin_iff.1 (hc'.eventually hN)
  obtain ⟨ρ₀, hρ₀, key⟩ := Metric.eventually_nhds_iff_ball.1 hN'
  have hρ : 0 < min ρ₀ 1 := lt_min hρ₀ one_pos
  set ρ := min ρ₀ 1
  have hsub : ball ((-1 : ℝ) : ℂ) ρ ⊆ ball ((-1 : ℝ) : ℂ) ρ₀ := ball_subset_ball (min_le_left _ _)
  have hρ1 : ρ ≤ 1 := min_le_right _ _
  have hbl : ∀ u : ℝ, (u : ℂ) ∈ ball ((-1 : ℝ) : ℂ) ρ ↔ |u + 1| < ρ := fun u => by
    rw [mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sub_neg_eq_add]
  -- over the half-plane
  set S : Set Sph := (fun z : ℂ => f' (pt z)) '' (ball ((-1 : ℝ) : ℂ) ρ ∩ H) with hS
  have hSc : IsPreconnected S := ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected.image _
    ((E'.cont.comp OnePoint.continuous_coe.continuousOn fun z (hz : 0 ≤ z.im) => cl_up hz).mono fun z hz => by exact le_of_lt (show (0 : ℝ) < z.im from hz.2))
  have hSf : ∀ q ∈ S, q ∉ frontier (f '' half) := by
    rintro _ ⟨z, ⟨hz, hzH⟩, rfl⟩ hf
    have h0 : (0 : ℝ) < z.im := hzH
    obtain ⟨k1, k2, -, -⟩ := key z (hsub hz) h0.le
    obtain ⟨u, hu, e⟩ := k1 hf
    rcases lt_or_ge u (-1) with h1 | h1
    · obtain ⟨q, e1, -⟩ := E.arc u h1
      have h2 : f' (pt z) ∈ half := E'.sub ⟨pt z, ⟨z, hzH, rfl⟩, rfl⟩
      rw [← e, e1] at h2
      exact N7_3Fin.realPt_not_half _ h2
    · obtain ⟨u', -, e1⟩ := k2 (by rw [E.wall_eq ht]; exact ⟨u, ⟨h1, by linarith [(abs_lt.1 hu).2]⟩, e⟩)
      have e2 : pt ((u' : ℝ) : ℂ) = pt z := E'.inj (cl_real u') (cl_up h0.le) e1
      have := congrArg Complex.im (OnePoint.coe_injective e2)
      rw [Complex.ofReal_im] at this; linarith
  have hSn : (S ∩ f '' half).Nonempty := by
    obtain ⟨q₁, hq₁, on', -⟩ := E'.arc_onto (y := -1 - ρ / 2) (by linarith)
    obtain ⟨q, h1, h2⟩ := exists_between (max_lt hq₀ hq₁)
    obtain ⟨u, hu, e⟩ := on q ⟨(le_max_left _ _).trans_lt h1, h2⟩
    obtain ⟨u', hu', e'⟩ := on' q ⟨(le_max_right _ _).trans_lt h1, h2⟩
    have hne : (𝓝[H] (q : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (N47_2FinLaw.cl_iff.2 (by simp))
    obtain ⟨s, ⟨k1, k2⟩, hsH⟩ := ((eventually_nhdsWithin_of_eventually_nhds ((E.half_onto hu.2 e one_pos).and (E'.half_onto hu'.2 e' (half_pos hρ)))).and
      (self_mem_nhdsWithin (s := H))).exists
    obtain ⟨z, hz, -, e1⟩ := k1 hsH
    obtain ⟨z', hz', hb, e2⟩ := k2 hsH
    refine ⟨pt s, ⟨z', ⟨?_, hz'⟩, e2⟩, ⟨pt z, ⟨z, hz, rfl⟩, e1⟩⟩
    have h3 : dist ((u' : ℝ) : ℂ) ((-1 : ℝ) : ℂ) < ρ / 2 := by
      rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]; constructor <;> linarith [hu'.1, hu'.2]
    have h4 := dist_triangle z' (u' : ℂ) ((-1 : ℝ) : ℂ)
    rw [mem_ball] at hb ⊢; linarith
  have hSU : S ⊆ f '' half := by
    refine hSc.subset_left_of_subset_union E.op isClosed_closure.isOpen_compl (disjoint_compl_right.mono_left subset_closure) (fun q hq => ?_) hSn
    by_cases h1 : q ∈ closure (f '' half)
    · left
      by_contra h2
      exact hSf q hq ⟨h1, by rwa [E.op.interior_eq]⟩
    · exact Or.inr h1
  refine ⟨ρ, hρ, fun z hz hz0 => ?_⟩
  rcases hz0.lt_or_eq with h0 | h0
  · obtain ⟨k, hk, e⟩ := hSU ⟨z, ⟨hz, h0⟩, rfl⟩
    exact ⟨k, subset_closure hk, e, fun _ => hk, fun h => absurd h h0.ne'⟩
  · have ez : z = ((z.re : ℝ) : ℂ) := Complex.ext rfl (by rw [← h0]; simp)
    generalize z.re = u at ez
    subst ez
    have hu := abs_lt.1 ((hbl u).1 hz)
    have hn : ((u : ℝ) : ℂ) ∉ H := fun h => by
      have h : (0 : ℝ) < ((u : ℝ) : ℂ).im := h
      rw [Complex.ofReal_im] at h; exact lt_irrefl _ h
    obtain ⟨-, -, k3, k4⟩ := key _ (hsub hz) hz0
    suffices h1 : ∃ u' : ℝ, f (realPt u') = f' (realPt u) by
      obtain ⟨u', e⟩ := h1
      exact ⟨realPt u', cl_real u', e, fun h => absurd h hn, fun _ => ⟨u', rfl⟩⟩
    rcases lt_or_ge u (-1) with h1 | h1
    · obtain ⟨q₁, hq₁, -, into'⟩ := E'.arc_onto (y := -2) (by norm_num)
      obtain ⟨q, hq, e⟩ := into' u ⟨by linarith [hu.1], h1⟩
      obtain ⟨u', -, e'⟩ := on q ⟨k4 q e, hq.2⟩
      exact ⟨u', e'.trans e.symm⟩
    · obtain ⟨u', -, e⟩ := k3 (by rw [E'.wall_eq hv]; exact ⟨u, ⟨h1, by linarith [hu.2]⟩, rfl⟩)
      exact ⟨u', e⟩

end Edge

end IGBlueprint.Lib.N72_8Fin

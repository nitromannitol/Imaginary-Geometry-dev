/-
Copyright (c) 2026 InteractingSLE contributors. All rights reserved.
-/
import IGBlueprint.Lib.PrintedArcPocket

/-!
# A component between two arcs of the disc

The disc form of the statement on the components between two lines. Each arc is replaced by an arc
which begins along the other one, so that it stays off one side of the other, and the lemma on two
arcs which do not cross applies. A component which is a component of the complement of one arc
alone is treated directly.
-/

set_option autoImplicit false

noncomputable section

open Set Metric Filter Topology Bornology Complex
open InteractingSLE.Foundations.ThetaCurve
open InteractingSLE.WangWu (jordanIn jordanOut)
open LQGMetric.JordanMap (IsJordanCurve)
open IGBlueprint.PrintedIV.ArcPocket (DiscArc arc_pocket two_arc_pocket exists_ball_subset_arc)

namespace IGBlueprint.PrintedIV.P8a

/-- The outside of a Jordan curve is locally connected at the points of the curve. -/
theorem exists_join_jordanOut {J : Set ℂ} (hJ : IsJordanCurve J) {p : ℂ} (hp : p ∈ J) {ε : ℝ}
    (hε : 0 < ε) : ∃ δ > 0, ∀ a ∈ jordanOut J ∩ ball p δ, ∀ b ∈ jordanOut J ∩ ball p δ,
      ∃ S, IsPreconnected S ∧ S ⊆ jordanOut J ∩ ball p ε ∧ a ∈ S ∧ b ∈ S := by
  obtain ⟨h, hs, hb⟩ := InteractingSLE.WangWu.exists_homeomorph_jordanIn hJ
  have hout : jordanOut J = h '' (closedBall 0 1)ᶜ := by
    rw [image_compl_eq h.bijective, ← ball_union_sphere, image_union, hb, hs]
    ext w
    constructor
    · rintro hw (h' | h')
      · exact disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut J) h' hw
      · exact InteractingSLE.WangWu.jordanOut_subset_compl J hw h'
    · intro hw
      have hwJ : w ∈ Jᶜ := fun h' => hw (Or.inr h')
      rw [InteractingSLE.WangWu.compl_eq_jordanIn_union_jordanOut] at hwJ
      exact hwJ.resolve_left fun h' => hw (Or.inl h')
  set q := h.symm p with hq
  have hqp : h q = p := h.apply_symm_apply p
  have hqs : q ∈ sphere (0 : ℂ) 1 := by
    rw [← hs] at hp
    obtain ⟨y, hy, rfl⟩ := hp
    simpa [hq] using hy
  have hq1 : ‖q‖ = 1 := mem_sphere_zero_iff_norm.1 hqs
  have hqe : exp (arg q * I) = q := by
    simpa [hq1] using norm_mul_exp_arg_mul_I q
  have hqq : q * (starRingEnd ℂ) q = 1 := by
    rw [mul_conj, normSq_eq_norm_sq, hq1]
    simp
  set f : ℝ × ℝ → ℂ := fun x => (x.1 : ℂ) * exp (x.2 * I) with hf
  set g : ℂ → ℝ × ℝ := fun v => (‖v‖, arg q + arg (v * (starRingEnd ℂ) q)) with hg
  have hfg : ∀ v : ℂ, f (g v) = v := by
    intro v
    have h1 : ‖v * (starRingEnd ℂ) q‖ = ‖v‖ := by rw [norm_mul, RCLike.norm_conj, hq1, mul_one]
    have h2 := norm_mul_exp_arg_mul_I (v * (starRingEnd ℂ) q)
    rw [h1] at h2
    calc f (g v) = q * ((‖v‖ : ℂ) * exp (arg (v * (starRingEnd ℂ) q) * I)) := by
          simp only [hf, hg, ofReal_add, add_mul, exp_add, hqe]
          ring
      _ = q * (v * (starRingEnd ℂ) q) := by rw [h2]
      _ = v := by rw [mul_left_comm, hqq, mul_one]
  have hfc : Continuous fun x => h (f x) := h.continuous.comp (by fun_prop)
  have hf0 : h (f (1, arg q)) = p := by simp [hf, hqe, hqp]
  obtain ⟨ρ, hρ, hρs⟩ := Metric.isOpen_iff.1 (isOpen_ball.preimage hfc) (1, arg q)
    (show h (f (1, arg q)) ∈ ball p ε by rw [hf0]; exact mem_ball_self hε)
  have hgc : ContinuousAt g q := by
    refine continuous_norm.continuousAt.prodMk (continuousAt_const.add ?_)
    refine ContinuousAt.comp (g := arg) ?_ (by fun_prop)
    rw [hqq]
    exact continuousAt_arg one_mem_slitPlane
  have hg0 : g q = (1, arg q) := by simp [hg, hq1, hqq]
  have hgh : ContinuousAt (fun w => g (h.symm w)) p :=
    ContinuousAt.comp (g := g) hgc h.symm.continuous.continuousAt
  have hev : ∀ᶠ w in 𝓝 p, g (h.symm w) ∈ ball (1, arg q) ρ :=
    hgh.eventually_mem (by rw [← hq, hg0]; exact ball_mem_nhds _ hρ)
  obtain ⟨δ, hδ, hδs⟩ := Metric.eventually_nhds_iff_ball.1 hev
  set Q : Set (ℝ × ℝ) := Ioo 1 (1 + ρ) ×ˢ ball (arg q) ρ with hQ
  have hQp : IsPreconnected Q :=
    ((convex_Ioo _ _).prod (convex_ball _ _)).isPreconnected
  have hsub : (fun x => h (f x)) '' Q ⊆ jordanOut J ∩ ball p ε := by
    rintro _ ⟨x, hx, rfl⟩
    have hx1 : (1 : ℝ) < x.1 := hx.1.1
    refine ⟨?_, hρs ?_⟩
    · rw [hout]
      refine mem_image_of_mem _ fun hc => ?_
      have : ‖f x‖ = x.1 := by
        simp [hf, norm_exp_ofReal_mul_I, abs_of_pos (zero_lt_one.trans hx1)]
      rw [mem_closedBall_zero_iff, this] at hc
      exact absurd hc (not_le.2 hx1)
    · rw [← ball_prod_same]
      refine ⟨?_, hx.2⟩
      rw [mem_ball, Real.dist_eq, abs_of_pos (by linarith)]
      linarith [hx.1.2]
  have hmem : ∀ a ∈ jordanOut J ∩ ball p δ, a ∈ (fun x => h (f x)) '' Q := by
    intro a ha
    have h1 := hδs a ha.2
    rw [← ball_prod_same] at h1
    have h2 : 1 < ‖h.symm a‖ := by
      have h3 := ha.1
      rw [hout] at h3
      obtain ⟨v, hv, rfl⟩ := h3
      rw [h.symm_apply_apply]
      exact not_le.1 fun hc => hv (mem_closedBall_zero_iff.2 hc)
    refine ⟨g (h.symm a), ⟨⟨h2, ?_⟩, h1.2⟩, ?_⟩
    · have h3 := h1.1
      rw [mem_ball, Real.dist_eq] at h3
      have h4 := (abs_lt.1 h3).2
      simp only [hg] at h4 ⊢
      linarith
    · change h (f (g (h.symm a))) = a
      rw [hfg, h.apply_symm_apply]
  exact ⟨δ, hδ, fun a ha b hb' =>
    ⟨_, hQp.image _ hfc.continuousOn, hsub, hmem a ha, hmem b hb'⟩⟩

/-- **A component on one side of an arc.** Let the inside of a Jordan curve lie on the side `LA` of
an arc, and let the curve and the arc agree in a ball about a point of the curve, up to the circle.
Then every point of that side in the ball is inside the curve. -/
theorem side_inter_ball_subset {A : ℝ → ℂ} {LA RA : Set ℂ} (hLo : IsOpen LA) (hRo : IsOpen RA)
    (hLR : Disjoint LA RA) (hu : LA ∪ RA = ball 0 1 \ arc A)
    (hAR : arc A ∩ ball 0 1 ⊆ closure RA) {J : Set ℂ} (hJ : IsJordanCurve J)
    (hCL : jordanIn J ⊆ LA) {p : ℂ} (hp : p ∈ J) {ε : ℝ} (hε : 0 < ε)
    (hJA : J ∩ ball p ε ∩ ball 0 1 ⊆ arc A) (hAJ : arc A ∩ ball p ε ⊆ J) :
    LA ∩ ball p ε ⊆ jordanIn J := by
  rintro b ⟨hbL, hbε⟩
  by_contra hbC
  have hb1 : b ∈ ball (0 : ℂ) 1 \ arc A := hu ▸ Or.inl hbL
  have hbJ : b ∉ J := fun h => hb1.2 (hJA ⟨⟨h, hbε⟩, hb1.1⟩)
  have hbO : b ∈ jordanOut J := by
    have h : b ∈ Jᶜ := hbJ
    rw [InteractingSLE.WangWu.compl_eq_jordanIn_union_jordanOut] at h
    exact h.resolve_left hbC
  obtain ⟨c₀, hc₀ε, hc₀⟩ := mem_closure_iff.1
    (InteractingSLE.WangWu.mem_closure_jordanIn hJ hp) _ isOpen_ball (mem_ball_self hε)
  have hc₀1 : c₀ ∈ ball (0 : ℂ) 1 := (hu ▸ Or.inl (hCL hc₀) : c₀ ∈ ball 0 1 \ arc A).1
  set γ : ℝ → ℂ := fun t => AffineMap.lineMap b c₀ t with hγ
  have hγc : Continuous γ := AffineMap.lineMap_continuous
  have hγm : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ ball p ε ∩ ball 0 1 := fun t ht =>
    ⟨(convex_ball p ε).lineMap_mem hbε hc₀ε ht, (convex_ball 0 1).lineMap_mem hb1.1 hc₀1 ht⟩
  have hγ0 : γ 0 = b := by simp [hγ]
  have hγ1 : γ 1 = c₀ := by simp [hγ]
  set K : Set ℝ := Icc 0 1 ∩ γ ⁻¹' J with hK
  have hKc : IsClosed K :=
    isClosed_Icc.inter ((InteractingSLE.WangWu.isClosed_of_isJordanCurve hJ).preimage hγc)
  have hKn : K.Nonempty := by
    by_contra h
    have h1 : γ '' Icc 0 1 ⊆ jordanOut J := by
      refine InteractingSLE.WangWu.IsPreconnected.subset_jordanOut hJ
        (isPreconnected_Icc.image _ hγc.continuousOn) (disjoint_left.2 ?_)
        ⟨b, ⟨0, by simp, hγ0⟩, hbO⟩
      rintro _ ⟨t, ht, rfl⟩ htJ
      exact h ⟨t, ht, htJ⟩
    exact disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut J) hc₀
      (h1 ⟨1, by simp, hγ1⟩)
  have hKb : BddBelow K := ⟨0, fun t ht => ht.1.1⟩
  set τ := sInf K with hτ
  have hτK : τ ∈ K := hKc.csInf_mem hKn hKb
  have hτ0 : 0 < τ := by
    refine lt_of_le_of_ne hτK.1.1 fun h => hbJ ?_
    have := hτK.2
    rwa [mem_preimage, ← h, hγ0] at this
  set a := γ τ with ha
  have haε := hγm τ hτK.1
  have haA : a ∈ arc A := hJA ⟨⟨hτK.2, haε.1⟩, haε.2⟩
  have hI : Ico 0 τ ⊆ Icc (0 : ℝ) 1 := fun t ht => ⟨ht.1, ht.2.le.trans hτK.1.2⟩
  have hgO : γ '' Ico 0 τ ⊆ jordanOut J := by
    refine InteractingSLE.WangWu.IsPreconnected.subset_jordanOut hJ
      (isPreconnected_Ico.image _ hγc.continuousOn) (disjoint_left.2 ?_)
      ⟨b, ⟨0, ⟨le_rfl, hτ0⟩, hγ0⟩, hbO⟩
    rintro _ ⟨t, ht, rfl⟩ htJ
    exact absurd (csInf_le hKb ⟨hI ht, htJ⟩) (not_le.2 ht.2)
  have hgL : γ '' Ico 0 τ ⊆ LA := by
    have h1 : γ '' Ico 0 τ ⊆ LA ∪ RA := by
      rintro x hx
      have hxO := hgO hx
      obtain ⟨t, ht, rfl⟩ := hx
      have h2 := hγm t (hI ht)
      rw [hu]
      exact ⟨h2.2, fun h => InteractingSLE.WangWu.jordanOut_subset_compl J hxO (hAJ ⟨h, h2.1⟩)⟩
    rcases (isPreconnected_Ico.image _ hγc.continuousOn).subset_or_subset hLo hRo hLR h1
      with h | h
    · exact h
    · exact absurd (h ⟨0, ⟨le_rfl, hτ0⟩, hγ0⟩) (hLR.notMem_of_mem_left hbL)
  obtain ⟨ε', hε', hsub⟩ := Metric.isOpen_iff.1 (isOpen_ball.inter isOpen_ball) a haε
  obtain ⟨δ, hδ, hjoin⟩ := exists_join_jordanOut hJ hτK.2 hε'
  have hcl : a ∈ closure (γ '' Ico 0 τ) := by
    refine image_closure_subset_closure_image hγc ⟨τ, ?_, rfl⟩
    rw [closure_Ico hτ0.ne]
    exact ⟨hτ0.le, le_rfl⟩
  have hm : 0 < min δ ε' := lt_min hδ hε'
  obtain ⟨b₁, hb₁, hb₁g⟩ := mem_closure_iff.1 hcl _ isOpen_ball (mem_ball_self hm)
  obtain ⟨w, hw, hwR⟩ := mem_closure_iff.1 (hAR ⟨haA, haε.2⟩) _ isOpen_ball (mem_ball_self hm)
  have hwε := hsub (ball_subset_ball (min_le_right _ _) hw)
  have hwA : w ∉ arc A := (hu ▸ Or.inr hwR : w ∈ ball 0 1 \ arc A).2
  have hwO : w ∈ jordanOut J := by
    have h : w ∈ Jᶜ := fun h => hwA (hJA ⟨⟨h, hwε.1⟩, hwε.2⟩)
    rw [InteractingSLE.WangWu.compl_eq_jordanIn_union_jordanOut] at h
    exact h.resolve_left fun h => hLR.notMem_of_mem_left (hCL h) hwR
  obtain ⟨S, hS, hSs, h1, h2⟩ := hjoin b₁ ⟨hgO hb₁g, ball_subset_ball (min_le_left _ _) hb₁⟩
    w ⟨hwO, ball_subset_ball (min_le_left _ _) hw⟩
  have hSLR : S ⊆ LA ∪ RA := by
    intro x hx
    have h3 := hsub (hSs hx).2
    rw [hu]
    exact ⟨h3.2, fun h => InteractingSLE.WangWu.jordanOut_subset_compl J (hSs hx).1
      (hAJ ⟨h, h3.1⟩)⟩
  rcases hS.subset_or_subset hLo hRo hLR hSLR with h | h
  · exact hLR.notMem_of_mem_left (h h2) hwR
  · exact hLR.notMem_of_mem_left (hgL hb₁g) (h h1)

/-- **A component of the complement of one arc.** At a point of its frontier inside the subarc which
bounds it, the other arc is part of that one, if it stays off the other side there. -/
theorem other_arc_subset_of_pocket {A B : ℝ → ℂ} (hA : DiscArc A) {LA RA : Set ℂ}
    (hLo : IsOpen LA) (hRo : IsOpen RA) (hLR : Disjoint LA RA) (hu : LA ∪ RA = ball 0 1 \ arc A)
    (hAR : arc A ∩ ball 0 1 ⊆ closure RA) (hBc : arc B ⊆ closure (arc B ∩ ball 0 1))
    {c d n : ℝ} {k : ℝ → ℂ} (hc : 0 ≤ c) (hd : d ≤ 1) (_hks : arc k ⊆ sphere 0 1)
    (hJ : IsJordanCurve (A '' Icc c d ∪ arc k))
    (hCL : jordanIn (A '' Icc c d ∪ arc k) ⊆ LA)
    (hCB : Disjoint (jordanIn (A '' Icc c d ∪ arc k)) (arc B)) (hn : n ∈ Ioo c d) {r : ℝ}
    (hr : 0 < r) (hBR : ∀ x ∈ ball (A n) r, x ∈ arc B → x ∉ RA) :
    ∃ s > 0, arc B ∩ ball (A n) s ⊆ arc A := by
  set J := A '' Icc c d ∪ arc k with hJd
  have hsub : Icc c d ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hc hd
  obtain ⟨r₁, hr₁, hr₁s⟩ := exists_ball_subset_arc hJ (hA.cont.mono hsub) (hA.inj.mono hsub)
    subset_union_left hn
  have hK : IsClosed (A '' (Icc 0 1 \ Ioo c d)) :=
    (((isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).diff isOpen_Ioo).image_of_continuousOn
      (hA.cont.mono sdiff_subset)).isClosed
  have hpK : A n ∉ A '' (Icc 0 1 \ Ioo c d) := by
    rintro ⟨x, hx, h⟩
    have := hA.inj hx.1 (hsub (Ioo_subset_Icc_self hn)) h
    exact hx.2 (this ▸ hn)
  obtain ⟨r₂, hr₂, hr₂s⟩ := Metric.isOpen_iff.1 hK.isOpen_compl _ hpK
  set ε := min r (min r₁ r₂) with hε
  have hε0 : 0 < ε := lt_min hr (lt_min hr₁ hr₂)
  have hε1 : ε ≤ r₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hε2 : ε ≤ r₂ := (min_le_right _ _).trans (min_le_right _ _)
  have hAJ : arc A ∩ ball (A n) ε ⊆ J := by
    rintro x ⟨⟨u, hu', rfl⟩, hx⟩
    refine Or.inl ⟨u, ?_, rfl⟩
    by_contra h
    exact hr₂s (ball_subset_ball hε2 hx) ⟨u, ⟨hu', fun h' => h (Ioo_subset_Icc_self h')⟩, rfl⟩
  have hJA : J ∩ ball (A n) ε ∩ ball 0 1 ⊆ arc A := fun x hx =>
    image_mono hsub (hr₁s ⟨hx.1.1, ball_subset_ball hε1 hx.1.2⟩)
  have hpJ : A n ∈ J := Or.inl ⟨n, Ioo_subset_Icc_self hn, rfl⟩
  have key := side_inter_ball_subset hLo hRo hLR hu hAR hJ hCL hpJ hε0 hJA hAJ
  refine ⟨ε, hε0, fun x hx => ?_⟩
  by_contra hxA
  obtain ⟨y, ⟨hyε, hyA⟩, hyB, hy1⟩ := mem_closure_iff.1 (hBc hx.1) _
    (isOpen_ball.inter hA.isClosed.isOpen_compl) ⟨hx.2, hxA⟩
  have hyu : y ∈ LA ∪ RA := by rw [hu]; exact ⟨hy1, hyA⟩
  rcases hyu with h | h
  · exact disjoint_left.1 hCB (key ⟨h, hyε⟩) hyB
  · exact hBR y (ball_subset_ball (min_le_left _ _) hyε) hyB h

/-- **The components between two arcs.** `LA`, `RA` are the sides of `A` and `LB`, `RB` those of
`B`. The arc `B'` is made of pieces of the two arcs, contains the part of `B` in `LA`, and stays off
`RA`; the arc `A'` likewise. Away from the point `p₀` the four arcs agree near the common points of
`A` and `B`. Then a component in `LA` and in `RB` of the complement of `A` and `B` is a Jordan
domain, and every point of its frontier, with finitely many exceptions, is on one arc or the circle
and has a neighbourhood in which the other arc is part of that one. -/
theorem exists_finite_exceptional_between {A B A' B' : ℝ → ℂ} (hA : DiscArc A) (hB : DiscArc B)
    (hA' : DiscArc A') (hB' : DiscArc B')
    {LA RA : Set ℂ} (hLAo : IsOpen LA) (hRAo : IsOpen RA) (hLRA : Disjoint LA RA)
    (hLRAu : LA ∪ RA = ball 0 1 \ arc A) (hAR : arc A ∩ ball 0 1 ⊆ closure RA)
    {LB RB : Set ℂ} (hLBo : IsOpen LB) (hRBo : IsOpen RB) (hLRB : Disjoint LB RB)
    (hLRBu : LB ∪ RB = ball 0 1 \ arc B) (hBL : arc B ∩ ball 0 1 ⊆ closure LB)
    (hAc : arc A ⊆ closure (arc A ∩ ball 0 1)) (hBc : arc B ⊆ closure (arc B ∩ ball 0 1))
    (hB's : arc B' ⊆ arc A ∪ arc B) (hB'R : closure RA ∩ arc B' ⊆ arc A)
    (hB'L : arc B ∩ LA ⊆ arc B')
    (hA's : arc A' ⊆ arc A ∪ arc B) (hA'L : closure LB ∩ arc A' ⊆ arc B)
    (hA'R : arc A ∩ RB ⊆ arc A') {p₀ : ℂ}
    (hloc : ∀ p ∈ arc A, p ∈ arc B → p ≠ p₀ → ∃ r > 0, ∀ x ∈ ball p r,
      (x ∈ arc A' ↔ x ∈ arc A) ∧ (x ∈ arc B' ↔ x ∈ arc B) ∧ (x ∈ arc B → x ∉ RA) ∧
        (x ∈ arc A → x ∉ LB))
    {z : ℂ} (hz : z ∈ ball 0 1 \ (arc A ∪ arc B)) (hzA : z ∈ LA) (hzB : z ∈ RB) :
    ∃ J : Set ℂ, IsJordanCurve J ∧
      connectedComponentIn (ball 0 1 \ (arc A ∪ arc B)) z = jordanIn J ∧
      ∃ F : Set ℂ, F.Finite ∧ ∀ p ∈ J, p ∉ F →
        (p ∈ arc B ∪ sphere 0 1 ∧ ∃ r > 0, arc A ∩ ball p r ⊆ arc B) ∨
          (p ∈ arc A ∪ sphere 0 1 ∧ ∃ r > 0, arc B ∩ ball p r ⊆ arc A) := by
  set C := connectedComponentIn (ball 0 1 \ (arc A ∪ arc B)) z with hC
  have hzC : z ∈ C := mem_connectedComponentIn hz
  have hCs : C ⊆ ball 0 1 \ (arc A ∪ arc B) := connectedComponentIn_subset _ _
  -- a connected set of the disc off one arc stays on one side of it
  have hside : ∀ {g : ℝ → ℂ} {L R S : Set ℂ}, IsOpen L → IsOpen R → Disjoint L R →
      L ∪ R = ball 0 1 \ arc g → IsPreconnected S → S ⊆ ball 0 1 \ arc g → z ∈ S → z ∈ L →
      S ⊆ L := by
    intro g L R S hL hR hd hun hS hSs hzS hzL
    rcases hS.subset_or_subset hL hR hd (hun.symm ▸ hSs) with h | h
    · exact h
    · exact absurd (h hzS) (hd.notMem_of_mem_left hzL)
  have hCA' : C ⊆ LA := hside hLAo hRAo hLRA hLRAu isPreconnected_connectedComponentIn
    (hCs.trans (sdiff_subset_sdiff_right subset_union_left)) hzC hzA
  have hCB' : C ⊆ RB := hside hRBo hLBo hLRB.symm ((union_comm _ _).trans hLRBu)
    isPreconnected_connectedComponentIn
    (hCs.trans (sdiff_subset_sdiff_right subset_union_right)) hzC hzB
  have hCoffA : Disjoint C (arc A) := disjoint_left.2 fun x hx h => (hCs hx).2 (Or.inl h)
  have hCoffB : Disjoint C (arc B) := disjoint_left.2 fun x hx h => (hCs hx).2 (Or.inr h)
  by_cases h1 : C = connectedComponentIn (ball 0 1 \ arc A) z
  · have hzA1 : z ∉ arc A := fun h => hz.2 (Or.inl h)
    obtain ⟨c, d, k, hc, hcd, hd, hk, hks, hkA, hJ, hD⟩ := arc_pocket hA hz.1 hzA1
    rw [← h1] at hD
    refine ⟨_, hJ, hD, {A c, A d, p₀}, by simp, fun p hp hpF => ?_⟩
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hpF
    by_cases hpA : p ∈ arc A
    swap
    · refine Or.inl ⟨Or.inr ?_, ?_⟩
      · rcases hp with ⟨u, hu', rfl⟩ | h
        · exact absurd ⟨u, Icc_subset_Icc hc hd hu', rfl⟩ hpA
        · exact hks h
      · obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hA.isClosed.isOpen_compl p hpA
        exact ⟨r, hr, fun x hx => absurd hx.1 (hsub hx.2)⟩
    refine Or.inr ⟨Or.inl hpA, ?_⟩
    by_cases hpB : p ∈ arc B
    swap
    · obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hB.isClosed.isOpen_compl p hpB
      exact ⟨r, hr, fun x hx => absurd hx.1 (hsub hx.2)⟩
    have hpc : p ∈ A '' Icc c d := by
      rcases hp with h | h
      · exact h
      · have hkint : p ∈ arcInt k := by
          obtain ⟨u, hu', rfl⟩ := h
          refine ⟨u, ⟨lt_of_le_of_ne hu'.1 fun e => hpF.1 ?_,
            lt_of_le_of_ne hu'.2 fun e => hpF.2.1 ?_⟩, rfl⟩
          · rw [← e]; exact hk.2.2.1
          · rw [e]; exact hk.2.2.2
        exact absurd hpA (disjoint_left.1 hkA hkint)
    obtain ⟨n, hn, rfl⟩ := hpc
    have hnI : n ∈ Ioo c d :=
      ⟨lt_of_le_of_ne hn.1 fun h => hpF.1 (h ▸ rfl), lt_of_le_of_ne hn.2 fun h => hpF.2.1 (h ▸ rfl)⟩
    obtain ⟨r, hr, hrs⟩ := hloc _ hpA hpB hpF.2.2
    exact other_arc_subset_of_pocket hA hLAo hRAo hLRA hLRAu hAR hBc hc hd hks hJ (hD ▸ hCA')
      (hD ▸ hCoffB) hnI hr fun x hx hxB => (hrs x hx).2.2.1 hxB
  by_cases h2 : C = connectedComponentIn (ball 0 1 \ arc B) z
  · have hzB1 : z ∉ arc B := fun h => hz.2 (Or.inr h)
    obtain ⟨c, d, k, hc, hcd, hd, hk, hks, hkB, hJ, hD⟩ := arc_pocket hB hz.1 hzB1
    rw [← h2] at hD
    refine ⟨_, hJ, hD, {B c, B d, p₀}, by simp, fun p hp hpF => ?_⟩
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hpF
    by_cases hpB : p ∈ arc B
    swap
    · refine Or.inr ⟨Or.inr ?_, ?_⟩
      · rcases hp with ⟨u, hu', rfl⟩ | h
        · exact absurd ⟨u, Icc_subset_Icc hc hd hu', rfl⟩ hpB
        · exact hks h
      · obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hB.isClosed.isOpen_compl p hpB
        exact ⟨r, hr, fun x hx => absurd hx.1 (hsub hx.2)⟩
    refine Or.inl ⟨Or.inl hpB, ?_⟩
    by_cases hpA : p ∈ arc A
    swap
    · obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hA.isClosed.isOpen_compl p hpA
      exact ⟨r, hr, fun x hx => absurd hx.1 (hsub hx.2)⟩
    have hpc : p ∈ B '' Icc c d := by
      rcases hp with h | h
      · exact h
      · have hkint : p ∈ arcInt k := by
          obtain ⟨u, hu', rfl⟩ := h
          refine ⟨u, ⟨lt_of_le_of_ne hu'.1 fun e => hpF.1 ?_,
            lt_of_le_of_ne hu'.2 fun e => hpF.2.1 ?_⟩, rfl⟩
          · rw [← e]; exact hk.2.2.1
          · rw [e]; exact hk.2.2.2
        exact absurd hpB (disjoint_left.1 hkB hkint)
    obtain ⟨n, hn, rfl⟩ := hpc
    have hnI : n ∈ Ioo c d :=
      ⟨lt_of_le_of_ne hn.1 fun h => hpF.1 (h ▸ rfl), lt_of_le_of_ne hn.2 fun h => hpF.2.1 (h ▸ rfl)⟩
    obtain ⟨r, hr, hrs⟩ := hloc _ hpA hpB hpF.2.2
    exact other_arc_subset_of_pocket hB hRBo hLBo hLRB.symm ((union_comm _ _).trans hLRBu) hBL
      hAc hc hd hks hJ (hD ▸ hCB') (hD ▸ hCoffA) hnI hr fun x hx hxA => (hrs x hx).2.2.2 hxA
  -- neither arc alone cuts out the component
  have hCB1 : connectedComponentIn (ball 0 1 \ (arc A ∪ arc B')) z = C := by
    set C₁ := connectedComponentIn (ball 0 1 \ (arc A ∪ arc B')) z with hC₁
    have hsub : ball 0 1 \ (arc A ∪ arc B) ⊆ ball 0 1 \ (arc A ∪ arc B') :=
      sdiff_subset_sdiff_right (union_subset subset_union_left hB's)
    have hzC₁ : z ∈ C₁ := mem_connectedComponentIn (hsub hz)
    have hC₁s : C₁ ⊆ ball 0 1 \ (arc A ∪ arc B') := connectedComponentIn_subset _ _
    have hC₁L : C₁ ⊆ LA := hside hLAo hRAo hLRA hLRAu isPreconnected_connectedComponentIn
      (hC₁s.trans (sdiff_subset_sdiff_right subset_union_left)) hzC₁ hzA
    refine Subset.antisymm (isPreconnected_connectedComponentIn.subset_connectedComponentIn hzC₁
      fun x hx => ⟨(hC₁s hx).1, ?_⟩)
        (isPreconnected_connectedComponentIn.subset_connectedComponentIn hzC (hCs.trans hsub))
    rintro (h | h)
    · exact (hC₁s hx).2 (Or.inl h)
    · exact (hC₁s hx).2 (Or.inr (hB'L ⟨h, hC₁L hx⟩))
  have hCA1 : connectedComponentIn (ball 0 1 \ (arc B ∪ arc A')) z = C := by
    set C₁ := connectedComponentIn (ball 0 1 \ (arc B ∪ arc A')) z with hC₁
    have hsub : ball 0 1 \ (arc A ∪ arc B) ⊆ ball 0 1 \ (arc B ∪ arc A') :=
      sdiff_subset_sdiff_right (union_subset subset_union_right hA's)
    have hzC₁ : z ∈ C₁ := mem_connectedComponentIn (hsub hz)
    have hC₁s : C₁ ⊆ ball 0 1 \ (arc B ∪ arc A') := connectedComponentIn_subset _ _
    have hC₁R : C₁ ⊆ RB := hside hRBo hLBo hLRB.symm ((union_comm _ _).trans hLRBu)
      isPreconnected_connectedComponentIn
      (hC₁s.trans (sdiff_subset_sdiff_right subset_union_left)) hzC₁ hzB
    refine Subset.antisymm (isPreconnected_connectedComponentIn.subset_connectedComponentIn hzC₁
      fun x hx => ⟨(hC₁s hx).1, ?_⟩)
        (isPreconnected_connectedComponentIn.subset_connectedComponentIn hzC (hCs.trans hsub))
    rintro (h | h)
    · exact (hC₁s hx).2 (Or.inr (hA'R ⟨h, hC₁R hx⟩))
    · exact (hC₁s hx).2 (Or.inl h)
  obtain ⟨J, hJ, hD, hJs, c, d, hc, hd, hcd, hJB⟩ :=
    two_arc_pocket hA hB' hRAo hLAo hLRA.symm ((union_comm _ _).trans hLRAu) hAR hB'R (z := z)
      ⟨hz.1, fun h => h.elim (fun h => hz.2 (Or.inl h)) fun h => hz.2 (hB's h)⟩
      (by rw [hCB1]; exact h1)
  obtain ⟨J₂, hJ₂, hD₂, -, e, f, he, hf, hef, hJA⟩ :=
    two_arc_pocket hB hA' hLBo hRBo hLRB hLRBu hBL hA'L (z := z)
      ⟨hz.1, fun h => h.elim (fun h => hz.2 (Or.inr h))
        fun h => hz.2 ((hA's h).elim Or.inl Or.inr)⟩
      (by rw [hCA1]; exact h2)
  rw [hCB1] at hD
  rw [hCA1] at hD₂
  have hJJ : J₂ = J := by
    rw [← InteractingSLE.WangWu.frontier_jordanIn hJ₂, ← InteractingSLE.WangWu.frontier_jordanIn hJ,
      ← hD₂, ← hD]
  rw [hJJ] at hJA
  refine ⟨J, hJ, hD, {A' e, A' f, B' c, B' d, p₀}, by simp, fun p hp hpF => ?_⟩
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hpF
  have hJU : p ∈ arc A ∨ p ∈ arc B ∨ p ∈ sphere (0 : ℂ) 1 := by
    rcases hJs hp with (h | h) | h
    · exact Or.inl h
    · exact (hB's h).elim Or.inl fun h => Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  by_cases hpB : p ∈ arc B
  swap
  · refine Or.inr ⟨?_, ?_⟩
    · rcases hJU with h | h | h
      · exact Or.inl h
      · exact absurd h hpB
      · exact Or.inr h
    · obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hB.isClosed.isOpen_compl p hpB
      exact ⟨r, hr, fun x hx => absurd hx.1 (hsub hx.2)⟩
  by_cases hpA : p ∈ arc A
  swap
  · refine Or.inl ⟨Or.inl hpB, ?_⟩
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hA.isClosed.isOpen_compl p hpA
    exact ⟨r, hr, fun x hx => absurd hx.1 (hsub hx.2)⟩
  refine Or.inl ⟨Or.inl hpB, ?_⟩
  obtain ⟨r₀, hr₀, hr₀s⟩ := hloc p hpA hpB hpF.2.2.2.2
  have hp0 := hr₀s p (mem_ball_self hr₀)
  obtain ⟨n, hn, hBn⟩ : p ∈ B' '' Icc c d := hJB ▸ ⟨hp, hp0.2.1.2 hpB⟩
  obtain ⟨m, hm, hAm⟩ : p ∈ A' '' Icc e f := hJA ▸ ⟨hp, hp0.1.2 hpA⟩
  have hnI : n ∈ Ioo c d := by
    refine ⟨lt_of_le_of_ne hn.1 fun h => hpF.2.2.1 ?_,
      lt_of_le_of_ne hn.2 fun h => hpF.2.2.2.1 ?_⟩
    · rw [← hBn, ← h]
    · rw [← hBn, h]
  have hmI : m ∈ Ioo e f := by
    refine ⟨lt_of_le_of_ne hm.1 fun h => hpF.1 ?_, lt_of_le_of_ne hm.2 fun h => hpF.2.1 ?_⟩
    · rw [← hAm, ← h]
    · rw [← hAm, h]
  have hsubB : Icc c d ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hc.1 hd.2
  have hsubA : Icc e f ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc he.1 hf.2
  obtain ⟨r₁, hr₁, hr₁s⟩ := exists_ball_subset_arc hJ (hB'.cont.mono hsubB) (hB'.inj.mono hsubB)
    (hJB ▸ inter_subset_left) hnI
  rw [hBn] at hr₁s
  have hK : IsClosed (A' '' (Icc 0 1 \ Ioo e f)) :=
    (((isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).diff isOpen_Ioo).image_of_continuousOn
      (hA'.cont.mono sdiff_subset)).isClosed
  have hpK : p ∉ A' '' (Icc 0 1 \ Ioo e f) := by
    rintro ⟨x, hx, h⟩
    have := hA'.inj hx.1 (hsubA hm) (h.trans hAm.symm)
    exact hx.2 (this ▸ hmI)
  obtain ⟨r₂, hr₂, hr₂s⟩ := Metric.isOpen_iff.1 hK.isOpen_compl p hpK
  refine ⟨min r₀ (min r₁ r₂), lt_min hr₀ (lt_min hr₁ hr₂), ?_⟩
  rintro x ⟨hxA, hx⟩
  have hx0 := hr₀s x (ball_subset_ball (min_le_left _ _) hx)
  have hx1 : x ∈ ball p r₁ :=
    ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hx
  have hx2 : x ∈ ball p r₂ :=
    ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hx
  obtain ⟨u, hu', rfl⟩ := hx0.1.2 hxA
  have huI : u ∈ Ioo e f := by
    by_contra h
    exact hr₂s hx2 ⟨u, ⟨hu', h⟩, rfl⟩
  have huJ : A' u ∈ J := by
    have : A' u ∈ J ∩ arc A' := hJA ▸ ⟨u, Ioo_subset_Icc_self huI, rfl⟩
    exact this.1
  exact hx0.2.1.1 (image_mono hsubB (hr₁s ⟨huJ, hx1⟩))

end IGBlueprint.PrintedIV.P8a

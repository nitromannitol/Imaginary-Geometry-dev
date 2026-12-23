import IGBlueprint.Lib.N68_2FinGen

/-!
# Node 68.2: the chart at a generic point of the frontier

`exists_disc`: at a generic point the frontier of the component is the real line of a flattening of an arm, and each passage of the banks through this point has
the colour of this arm and runs along the real line in the direction of the arm.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N68_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_2Fin (LocArc Co Fol neg)
open IGBlueprint.Lib.N28_4Fin (pass exists_flat)
open IGBlueprint.Lib.N31_8Fin (side_preconnected side_near)

variable {γ : Side → ℝ → ℂ} {τ : Side → ℝ} {u : ℂ} {D : Set ℂ}

theorem isOpen_dsc (f : Flattening) (R : ℝ) : IsOpen {v | ‖f.F v‖ < R} := isOpen_lt f.F.continuous.norm continuous_const

/-- The real line of the chart is covered by the path. -/
theorem seg_cover {x : ℝ → ℂ} {f : Flattening} {t : ℝ} {N : Set ℝ} (hx : ContinuousOn x N) (hN : N ∈ 𝓝 t) (h0 : f.F (x t) = 0)
    (hm : StrictMonoOn (fun r => (f.F (x r)).re) N) (hre : ∀ r ∈ N, (f.F (x r)).im = 0) :
    ∃ R > 0, ∀ v, ‖f.F v‖ < R → (f.F v).im = 0 → ∃ r ∈ N, x r = v := by
  obtain ⟨ε, hε, h1⟩ := Metric.mem_nhds_iff.1 hN
  have hD : Icc (t - ε / 2) (t + ε / 2) ⊆ N := fun r hr => h1 (by
    rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2])
  have m0 := hD (show t ∈ _ from ⟨by linarith, by linarith⟩)
  have m1 := hD (show t - ε / 2 ∈ _ from ⟨le_rfl, by linarith⟩)
  have m2 := hD (show t + ε / 2 ∈ _ from ⟨by linarith, le_rfl⟩)
  have f1 := hm m1 m0 (by linarith)
  have f2 := hm m0 m2 (by linarith)
  simp only [h0, Complex.zero_re] at f1 f2
  refine ⟨min (-(f.F (x (t - ε / 2))).re) (f.F (x (t + ε / 2))).re, lt_min (by linarith) f2, fun v hv him => ?_⟩
  have h4 := abs_le.1 ((Complex.abs_re_le_norm (f.F v)).trans hv.le)
  have h5 : (f.F v).re ∈ Icc (f.F (x (t - ε / 2))).re (f.F (x (t + ε / 2))).re :=
    ⟨by linarith [h4.1, min_le_left (-(f.F (x (t - ε / 2))).re) (f.F (x (t + ε / 2))).re], h4.2.trans (min_le_right _ _)⟩
  obtain ⟨r, hr, hr'⟩ := intermediate_value_Icc (f := fun r => (f.F (x r)).re) (by linarith)
    (Complex.continuous_re.comp_continuousOn (f.F.continuous.comp_continuousOn (hx.mono hD))) h5
  exact ⟨r, hD hr, f.F.injective (Complex.ext hr' ((hre r (hD hr)).trans him.symm))⟩

/-- **The frontier in the chart.** -/
theorem frontier_real {f : Flattening} {z : ℂ} (h0 : f.F z = 0) (hz : z ∈ frontier D) (hD : IsOpen D) {R : ℝ}
    (h1 : ∀ v ∈ frontier D, ‖f.F v‖ < R → (f.F v).im = 0) (h2 : ∀ v, ‖f.F v‖ < R → (f.F v).im = 0 → v ∉ D) {v : ℂ} (hv : ‖f.F v‖ < R)
    (him : (f.F v).im = 0) : v ∈ frontier D := by
  by_contra hn
  have hR : 0 < R := (norm_nonneg _).trans_lt hv
  set Q : Set ℂ := {v | ‖f.F v‖ < R ∧ (f.F v).im = 0 ∧ v ∉ frontier D} with hQ
  have hs : ∀ e, incidentSide f e R ∩ frontier D = ∅ := fun e => by
    refine eq_empty_of_forall_notMem fun p hp => ?_
    have h3 : e.sign * (f.F p).im < 0 := hp.1.2
    rw [h1 p hp.2 hp.1.1, mul_zero] at h3; exact lt_irrefl _ h3
  have hc : ∀ e, IsPreconnected (incidentSide f e R ∪ Q) := fun e =>
    (side_preconnected f e R).subset_closure subset_union_left (union_subset subset_closure fun p hp =>
      mem_closure_iff.2 fun W hW hpW => side_near f e hp.1 hp.2.1 hW hpW)
  have hA := (hc .left).union v (Or.inr ⟨hv, him, hn⟩) (Or.inr ⟨hv, him, hn⟩) (hc .right)
  have hall : ∀ p, ‖f.F p‖ < R → p ∉ frontier D → p ∈ incidentSide f .left R ∪ Q ∪ (incidentSide f .right R ∪ Q) := fun p h3 h4 => by
    rcases lt_trichotomy (f.F p).im 0 with h5 | h5 | h5
    · exact Or.inr (Or.inl ⟨h3, by simpa [Side.sign] using h5⟩)
    · exact Or.inl (Or.inr ⟨h3, h5, h4⟩)
    · exact Or.inl (Or.inl ⟨h3, by simpa [Side.sign] using h5⟩)
  obtain ⟨p, p1, p2⟩ := mem_closure_iff.1 hz.1 _ (isOpen_dsc f R) (show ‖f.F z‖ < R by rw [h0, norm_zero]; exact hR)
  have hpf : p ∉ frontier D := fun h => h.2 (by rwa [hD.interior_eq])
  refine h2 v hv him (conn_sub hA ⟨p, hall p p1 hpf, p2⟩ hD ?_ (Or.inl (Or.inr ⟨hv, him, hn⟩)))
  refine disjoint_left.2 ?_
  rintro q ((h3 | h3) | (h3 | h3)) h4
  · exact (hs .left).subset ⟨h3, h4⟩
  · exact h3.2.2 h4
  · exact (hs .right).subset ⟨h3, h4⟩
  · exact h3.2.2 h4

theorem inv_cont {y : ℝ → ℂ} {S : Set ℝ} (hS : IsCompact S) (hc : ContinuousOn y S) (hi : InjOn y S) : ContinuousOn (Function.invFunOn y S) (y '' S) := by
  refine continuousOn_iff_isClosed.2 fun K hK => ⟨y '' (S ∩ K), ((hS.inter_right hK).image_of_continuousOn (hc.mono inter_subset_left)).isClosed, ?_⟩
  ext v; constructor
  · rintro ⟨h1, x, hx, rfl⟩
    rw [mem_preimage, hi.leftInvOn_invFunOn hx] at h1
    exact ⟨⟨x, ⟨hx, h1⟩, rfl⟩, x, hx, rfl⟩
  · rintro ⟨⟨x, ⟨hx, h1⟩, rfl⟩, h2⟩
    exact ⟨by rw [mem_preimage, hi.leftInvOn_invFunOn hx]; exact h1, h2⟩

/-- **Another passage along the same arc.** -/
theorem same_run (h : Arcs γ) {s s' : Side} {t t' p q : ℝ} {f : Flattening} (ht : t ∈ Ioo (0 : ℝ) 1) (ht' : t' ∈ Ioo (0 : ℝ) 1) (hH : γ s t ∈ H)
    (he : γ s t = γ s' t') {N : Set ℝ} (hN : N ∈ 𝓝 t) (hm : StrictMonoOn (fun r => (f.F (γ s r)).re) N) (hre : ∀ r ∈ N, (f.F (γ s r)).im = 0)
    (htp : t' ∈ Icc p q) (hc : ContinuousOn (γ s') (Icc p q)) (hi : InjOn (γ s') (Icc p q)) (hsub : ∀ᶠ r in 𝓝 t, γ s r ∈ γ s' '' Icc p q) :
    s' = s ∧ Crs (γ s') f t' := by
  obtain ⟨d, hd0, hcx, hix⟩ := h.loc s t ht hH
  obtain ⟨ε, hε, h1⟩ := Metric.mem_nhds_iff.1 (inter_mem (inter_mem hN hsub) (Icc_mem_nhds (show t - d < t by linarith) (show t < t + d by linarith)))
  set δ := ε / 2 with hδ
  have hδ0 : 0 < δ := half_pos hε
  have hD : ∀ r ∈ Icc (t - δ) (t + δ), (r ∈ N ∧ γ s r ∈ γ s' '' Icc p q) ∧ r ∈ Icc (t - d) (t + d) := fun r hr => h1 (by
    rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2])
  have m0 : t ∈ Icc (t - δ) (t + δ) := ⟨by linarith, by linarith⟩
  set k := Function.invFunOn (γ s') (Icc p q)
  have hkc : ContinuousOn k (γ s' '' Icc p q) := inv_cont isCompact_Icc hc hi
  have hkf : ∀ x ∈ Icc p q, k (γ s' x) = x := fun x hx => hi.leftInvOn_invFunOn hx
  set σ : ℝ → ℝ := fun r => k (γ s r) with hσ
  have hσ1 : ∀ r ∈ Icc (t - δ) (t + δ), σ r ∈ Icc p q ∧ γ s' (σ r) = γ s r := fun r hr => by
    obtain ⟨y, hy, e⟩ := (hD r hr).1.2
    have h2 : σ r = y := by show k (γ s r) = y; rw [← e]; exact hkf y hy
    rw [h2]; exact ⟨hy, e⟩
  have hσc : ContinuousOn σ (Icc (t - δ) (t + δ)) :=
    hkc.comp (hcx.mono fun r hr => (hD r hr).2) fun r hr => (hD r hr).1.2
  have hσi : InjOn σ (Icc (t - δ) (t + δ)) := fun a ha b hb e => hix (hD a ha).2 (hD b hb).2 (by rw [← (hσ1 a ha).2, ← (hσ1 b hb).2, e])
  have hσt : σ t = t' := by rw [hσ]; simp only [he]; exact hkf t' htp
  have hR : Icc t (t + δ) ⊆ Icc (t - δ) (t + δ) := Icc_subset_Icc_left (by linarith)
  rcases hσc.strictMonoOn_of_injOn_Icc' (by linarith) hσi with hs | hs
  · refine ⟨(h.same s s' t ht t' ht' hH he ⟨t + δ, by linarith, σ, hσt, hσc.mono hR, hs.mono hR, fun r hr => (hσ1 r (hR hr)).2⟩).symm, ?_⟩
    have m1 : t - δ ∈ Icc (t - δ) (t + δ) := ⟨le_rfl, by linarith⟩
    have m2 : t + δ ∈ Icc (t - δ) (t + δ) := ⟨by linarith, le_rfl⟩
    have hback : ∀ r ∈ Icc (σ (t - δ)) (σ (t + δ)), ∃ x ∈ Icc (t - δ) (t + δ), σ x = r := fun r hr => intermediate_value_Icc (by linarith) hσc hr
    refine ⟨Icc (σ (t - δ)) (σ (t + δ)), Icc_mem_nhds (by rw [← hσt]; exact hs m1 m0 (by linarith)) (by rw [← hσt]; exact hs m0 m2 (by linarith)), ?_, ?_⟩
    · intro a ha b hb hab
      obtain ⟨x, hx, rfl⟩ := hback a ha
      obtain ⟨y, hy, rfl⟩ := hback b hb
      simp only [(hσ1 x hx).2, (hσ1 y hy).2]
      exact hm (hD x hx).1.1 (hD y hy).1.1 ((hs.lt_iff_lt hx hy).1 hab)
    · intro a ha
      obtain ⟨x, hx, rfl⟩ := hback a ha
      rw [(hσ1 x hx).2]; exact hre x (hD x hx).1.1
  · refine absurd ?_ (h.dir s s' t ht t' ht' hH he)
    refine ⟨t + δ, by linarith, fun r => -σ r, congrArg Neg.neg hσt, (hσc.mono hR).neg, fun a ha b hb hab => neg_lt_neg (hs (hR ha) (hR hb) hab), fun r hr => ?_⟩
    show γ s' (- -σ r) = _
    rw [neg_neg]; exact (hσ1 r (hR hr)).2

/-- The chart at a generic point of the frontier. -/
structure Dsc (γ : Side → ℝ → ℂ) (u : ℂ) (D : Set ℂ) (f : Flattening) (s : Side) (z : ℂ) (R : ℝ) : Prop where
  lift : PairLift univ f.F f.L
  base : f.F z = 0
  pos : 0 < R
  room : ∀ v, ‖f.F v‖ < R → v ∈ H ∧ v ≠ u
  line : ∀ v, ‖f.F v‖ < R → (v ∈ frontier D ↔ (f.F v).im = 0)
  runs : ∀ s', ∀ t ∈ Icc (0 : ℝ) 1, γ s' t = z → s' = s ∧ Crs (γ s') f t

theorem exists_disc (h : Two γ u) (r : Room γ τ u D) : ∃ z f s R, Dsc γ u D f s z R ∧ ∃ t ∈ Ioo 0 (τ s), γ s t = z := by
  obtain ⟨z, hz, hg⟩ := exists_generic h r
  obtain ⟨s, t, ht, e⟩ := r.visit h hz
  have ht1 : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, ht.2.trans (r.time s).2⟩
  have hH : γ s t ∈ H := e ▸ hz.2.1
  obtain ⟨f, hl, h0, N, hN, hm, hre⟩ := exists_flat (h.arcs.loc s t ht1 hH)
  change f.F (γ s t) = 0 at h0
  change StrictMonoOn (fun r => (f.F (γ s r)).re) N at hm
  change ∀ r ∈ N, (f.F (γ s r)).im = 0 at hre
  have hN' : N ∩ Ioo 0 (τ s) ∈ 𝓝 t := inter_mem hN (Ioo_mem_nhds ht.1 ht.2)
  obtain ⟨p, q, -, hpq, -, -, W, hW, hWs⟩ := hg s t ht1 e _ hN'
  obtain ⟨R₁, hR₁, k1⟩ := seg_cover (x := γ s) (N := N ∩ Ioo 0 (τ s)) ((h.cont s).mono fun r' hr => ⟨hr.2.1.le, (hr.2.2.trans (r.time s).2).le⟩)
    hN' h0 (hm.mono inter_subset_left) fun r' hr => hre r' hr.1
  have hz0 : f.F z = 0 := e ▸ h0
  obtain ⟨R₂, hR₂, k2⟩ := chart_small f hz0 (inter_mem hW ((isOpen_H.sdiff isClosed_singleton).mem_nhds hz.2))
  set R := min R₁ R₂
  have hR : 0 < R := lt_min hR₁ hR₂
  have hline : ∀ v, ‖f.F v‖ < R → (v ∈ frontier D ↔ (f.F v).im = 0) := fun v hv => by
    have a1 : ∀ v ∈ frontier D, ‖f.F v‖ < R → (f.F v).im = 0 := fun v h1 h2 => by
      obtain ⟨h3, h4⟩ := k2 v (h2.trans_le (min_le_right _ _))
      obtain ⟨r', hr, rfl⟩ := hWs ⟨⟨h1, h4⟩, h3⟩
      exact hre r' (hpq hr).1.1
    refine ⟨fun h1 => a1 v h1 hv, frontier_real hz0 hz.1 r.opn a1 (fun v h1 h2 h3 => ?_) hv⟩
    obtain ⟨r', hr, rfl⟩ := k1 v (h1.trans_le (min_le_left _ _)) h2
    exact r.off s r' (Ioo_subset_Icc_self hr.2) h3
  refine ⟨z, f, s, R, ⟨hl, hz0, hR, fun v hv => (k2 v (hv.trans_le (min_le_right _ _))).2, hline, fun s' t' ht' e' => ?_⟩, t, ht, e⟩
  have ht2 := h.ne_end ht' (e' ▸ hz.2.1) (e' ▸ hz.2.2)
  obtain ⟨p', q', b1, b2, b3, b4, W', hW', b5⟩ := hg s' t' ht2 e' univ univ_mem
  refine same_run h.arcs ht1 ht2 hH (e.trans e'.symm) hN hm hre b1 b3 b4 ?_
  have hct : ContinuousAt (γ s) t := (h.cont s).continuousAt (Icc_mem_nhds ht1.1 ht1.2)
  have hO : W' ∩ {v | ‖f.F v‖ < R} ∈ 𝓝 (γ s t) := by
    rw [e]; exact inter_mem hW' ((isOpen_dsc f R).mem_nhds (by show ‖f.F z‖ < R; rw [hz0, norm_zero]; exact hR))
  filter_upwards [hct hO, hN] with r' h1 h2
  obtain ⟨h3, h4⟩ := h1
  exact b5 ⟨⟨(hline _ h4).2 (hre r' h2), (k2 _ (lt_of_lt_of_le h4 (min_le_right _ _))).2⟩, h3⟩

end IGBlueprint.Lib.N68_2Fin

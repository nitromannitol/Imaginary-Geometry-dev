import IGBlueprint.Lib.S2_N11_4FrWArc

/-!
# Node 11.4: the path at the tip of a cut

`access`: a short simple arc from the tip into what is left (the image of a radial segment of the chart).
`dom_absorb`: a connected set off the cut which meets what is left is in it.
`tip_route`: a route which starts near the tip of an arc is changed, in a small disc about the tip, into a route from
the tip.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex OnePoint MeasureTheory
open scoped Real NNReal ENNReal ComplexConjugate

namespace IGBlueprint.Lib.N11_4FrW

open IGBlueprint.Lib.N11_4 InteractingSLE InteractingSLE.MartChar.RealFlow
open IGBlueprint.Lib.N10_7Fin (Zp zp_stage)
open QuantumZipper (H fwdHull fwdMap fwdMapInv IsForwardSol)

variable {d : ChordData} {a : Stage} {t : ℝ≥0}

/-- **A short arc from the tip.** -/
theorem access (hd : d.good) (hs : SlitMap a t) (htip : pt (a.η t) ∈ half) {κ : ℝ} (hκ : 0 < κ) :
    ∃ α : ℝ → ℂ, ContinuousOn α (Icc 0 1) ∧ InjOn α (Icc 0 1) ∧ α 0 = mob I (d.f (pt (a.η t))) ∧
      (∀ u ∈ Ioc (0:ℝ) 1, α u ∈ dom d a t) ∧ ∀ u ∈ Icc (0:ℝ) 1, α u ∈ ball (α 0) κ := by
  obtain ⟨b, hb, hbt, hzc, hbη, -⟩ := stage_cut hs
  have ht0 : 0 < t := hs.2.2.1
  obtain ⟨hZ, hZ0, -, -, -, -⟩ := zp_stage hb ht0 hbt
  obtain ⟨hΦc, hΦm, -, -⟩ := N4_6PostPhys.zipChart_geom hb.1 hb.2.1 hb.2.2 ht0 hbt
  rw [hbη t le_rfl] at hZ0
  rw [hzc] at hZ hZ0 hΦc hΦm
  set Φ := a.zipChart t with hΦ
  set F : ℝ → ℂ := fun u => mob I (d.f (Φ (pt ((u : ℂ) * I)))) with hF
  have m : ∀ u : ℝ, 0 ≤ u → pt ((u : ℂ) * I) ∈ closure half := fun u hu => mem_closure_pt.2 (by simpa using hu)
  have mi : ∀ u : ℝ, 0 < u → pt ((u : ℂ) * I) ∈ half := fun u hu => mem_half.2 (by simpa using hu)
  have hFc : ContinuousOn F (Ici 0) := by
    refine dsc_cont.comp (hd.2.1.2.comp (hΦc.comp ?_ fun u hu => m u hu) fun u hu => hΦm (m u hu))
      fun u hu => f_closure hd (hΦm (m u hu))
    exact (OnePoint.continuous_coe.comp (by fun_prop : Continuous fun u : ℝ => (u : ℂ) * I)).continuousOn
  have hF0 : F 0 = mob I (d.f (pt (a.η t))) := by
    show mob I (d.f (Φ (pt (((0:ℝ) : ℂ) * I)))) = _
    rw [Complex.ofReal_zero, zero_mul, hZ0]
  have hFd : ∀ u : ℝ, 0 < u → F u ∈ dom d a t := fun u hu => ⟨_, ⟨_, ⟨_, mi u hu, rfl⟩, rfl⟩, rfl⟩
  have hFn : F 0 ∉ dom d a t := by
    rintro ⟨p, hp, e⟩
    rw [hF0] at e
    have h1 : p ∈ closure half := subset_closure (hd.2.2 (left_sub hs hp))
    have h2 := dsc_inj h1 (f_closure hd (subset_closure htip)) e
    refine disjoint_left.1 (left_disj hd hs) hp ?_
    rw [cut_trace hd hs, h2]
    refine mem_image_of_mem _ ?_
    rw [← seg_finish hs.1 hs.2.1]
    exact ⟨1, unitInterval.one_mem, rfl⟩
  have hFi : InjOn F (Ici 0) := by
    intro x hx y hy e
    rcases (show (0:ℝ) ≤ x from hx).eq_or_lt with hx0 | hx0 <;> rcases (show (0:ℝ) ≤ y from hy).eq_or_lt with hy0 | hy0
    · rw [← hx0, ← hy0]
    · exact (hFn (by rw [hx0, e]; exact hFd y hy0)).elim
    · exact (hFn (by rw [hy0, ← e]; exact hFd x hx0)).elim
    · have e1 := dsc_inj (f_closure hd (hΦm (m x hx))) (f_closure hd (hΦm (m y hy))) e
      have e2 := hZ.injh (mi x hx0) (mi y hy0) (hd.2.1.1.2.2.1.injOn (hZ.up (mi x hx0)) (hZ.up (mi y hy0)) e1)
      have e3 := mul_right_cancel₀ Complex.I_ne_zero (pt_inj e2)
      exact Complex.ofReal_injective e3
  obtain ⟨τ, hτ, hτb⟩ := Metric.continuousWithinAt_iff.1 (hFc 0 (mem_Ici.2 le_rfl)) κ hκ
  have hτ2 : 0 < τ / 2 := by positivity
  have mt : ∀ u ∈ Icc (0:ℝ) 1, u * (τ / 2) ∈ Ici (0:ℝ) := fun u hu => mul_nonneg hu.1 hτ2.le
  refine ⟨fun u => F (u * (τ / 2)), hFc.comp (by fun_prop) mt,
    fun x hx y hy e => mul_right_cancel₀ hτ2.ne' (hFi (mt x hx) (mt y hy) e), ?_,
    fun u hu => hFd _ (mul_pos hu.1 hτ2), fun u hu => ?_⟩
  · simpa using hF0
  · have := hτb (mt u hu) (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mt u hu)]
      nlinarith [hu.2])
    simpa using this

/-- What is connected, in the region and off the cut, and meets what is left, is left. -/
theorem dom_absorb (hd : d.good) (hs : SlitMap a t) {A : Set ℂ} (hA : IsPreconnected A)
    (hr : A ⊆ mob I '' d.region) (hc : Disjoint A (mob I '' ((a.segment t).map d.f).trace))
    (hm : (A ∩ dom d a t).Nonempty) : A ⊆ dom d a t := by
  have hback : ∀ x ∈ A, ∃ p ∈ d.region, mob I p = x ∧ Ez I x = p := fun x hx => by
    obtain ⟨p, hp, e⟩ := hr hx
    exact ⟨p, hp, e, by rw [← e, Ez_mob I_im_pos (subset_closure (hd.2.2 hp))]⟩
  have h1 : Ez I '' A ⊆ left d a t := by
    refine left_absorb hd hs (hA.image _ (Ez_cont I_im_pos).continuousOn) ?_ ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨p, hp, -, e⟩ := hback x hx
      exact e ▸ hp
    · refine disjoint_left.2 ?_
      rintro _ ⟨x, hx, rfl⟩ h
      exact disjoint_left.1 hc hx ⟨_, h, mob_Ez I_im_pos x⟩
    · obtain ⟨x, hx, p, hp, e⟩ := hm
      refine ⟨_, ⟨x, hx, rfl⟩, ?_⟩
      rw [← e, Ez_mob I_im_pos (subset_closure (hd.2.2 (left_sub hs hp)))]
      exact hp
  exact fun x hx => ⟨_, h1 ⟨x, hx, rfl⟩, mob_Ez I_im_pos x⟩

/-- **The route from the tip.** `γ` is the arc, `α` the short arc from its start, `β` the given route. -/
theorem tip_route {γ α β : ℝ → ℂ} {κ₁ κ s s₁ : ℝ} (hγ : ContinuousOn γ (Icc 0 1)) (hγi : InjOn γ (Icc 0 1))
    (hs : s ∈ Icc (0:ℝ) 1) (hκ : κ₁ ≤ κ) (h1 : ∀ u ∈ Icc 0 s, ‖γ u - γ 0‖ < κ) (h2 : ∀ u ∈ Icc s 1, κ₁ ≤ ‖γ u - γ 0‖)
    (hα : ContinuousOn α (Icc 0 1)) (hαi : InjOn α (Icc 0 1)) (hα0 : α 0 = γ 0) (hαγ : ∀ u ∈ Ioc (0:ℝ) 1, α u ∉ γ '' Icc 0 1)
    (hαb : ∀ u ∈ Icc (0:ℝ) 1, α u ∈ ball (γ 0) κ₁) (hs0 : 0 < s₁) (hs1 : s₁ ≤ 1)
    (hβ : ContinuousOn β (Icc s₁ 1)) (hβi : InjOn β (Icc s₁ 1)) (hβb : β s₁ ∈ ball (γ 0) κ₁)
    (hβγ : ∀ u ∈ Icc s₁ 1, β u ∉ γ '' Icc 0 1) (hβ1 : β 1 ∉ ball (γ 0) κ) :
    ∃ (lam : ℝ → ℂ) (s₂ : ℝ) (Q : Set ℂ), s₂ ∈ Ico s₁ 1 ∧ ContinuousOn lam (Icc 0 1) ∧ InjOn lam (Icc 0 1) ∧ lam 0 = γ 0 ∧
      (∀ u ∈ Icc s₂ 1, lam u = β u) ∧ (∀ u ∈ Icc 0 s₂, lam u ∈ ball (γ 0) κ) ∧ IsPreconnected Q ∧ α 1 ∈ Q ∧
      (∀ u ∈ Ioo (0:ℝ) 1, lam u ∈ Q) ∧ Disjoint Q (γ '' Icc 0 1) ∧ Q ⊆ ball (γ 0) κ ∪ β '' Ico s₁ 1 := by
  have i0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have i1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hsub : ball (γ 0) κ₁ ⊆ ball (γ 0) κ := ball_subset_ball hκ
  obtain ⟨E, -, hEo⟩ : ∃ E : Set ℂ, True ∧ IsOpen E ∧ IsPreconnected E ∧ α 1 ∈ E ∧ β s₁ ∈ E ∧ E ⊆ ball (γ 0) κ ∧
      Disjoint E (γ '' Icc 0 1) := by
    obtain ⟨E, h⟩ := near_arc hγ hγi hs hκ h1 h2 (hαb 1 i1) hβb (hαγ 1 ⟨one_pos, le_rfl⟩) (hβγ s₁ ⟨le_rfl, hs1⟩)
    exact ⟨E, trivial, h⟩
  obtain ⟨hEo, hEp, hE1, hE2, hEb, hEγ⟩ := hEo
  have ne0 : ∀ u ∈ Icc s₁ 1, β u ≠ γ 0 := fun u hu e => hβγ u hu (e ▸ mem_image_of_mem _ i0)
  -- a simple arc from the tip to `β s₁`
  have hG : Arc (α '' Icc 0 1 ∪ E) (γ 0) (β s₁) := by
    have h3 : Arc (α '' Icc 0 1) (γ 0) (α 1) := ⟨α, hα, hαi, hα0, rfl, fun u hu => mem_image_of_mem _ hu⟩
    by_cases e : α 1 = β s₁
    · obtain ⟨g, g1, g2, g3, g4, g5⟩ := h3
      exact ⟨g, g1, g2, g3, g4.trans e, fun u hu => Or.inl (g5 hu)⟩
    · exact h3.trans (arc_open hEo hEp hE1 hE2 e) (ne0 s₁ ⟨le_rfl, hs1⟩).symm
  obtain ⟨g, g1, g2, g3, g4, g5⟩ := hG
  have gb : ∀ u ∈ Icc (0:ℝ) 1, g u ∈ ball (γ 0) κ := fun u hu => by
    rcases g5 hu with ⟨v, hv, e⟩ | h
    · exact e ▸ hsub (hαb v hv)
    · exact hEb h
  have gE : ∀ u ∈ Ioc (0:ℝ) 1, g u ∈ α '' Ioc 0 1 ∪ E := fun u hu => by
    rcases g5 (Ioc_subset_Icc_self hu) with ⟨v, hv, e⟩ | h
    · refine Or.inl ⟨v, ⟨lt_of_le_of_ne hv.1 fun h0 => ?_, hv.2⟩, e⟩
      have := g2 i0 (Ioc_subset_Icc_self hu) (by rw [g3, ← e, ← h0, hα0])
      exact hu.1.ne this
    · exact Or.inr h
  obtain ⟨lam, s₂, hs2, c1, c2, c3, c4, c5⟩ := splice g1 g2 hs0 hs1 hβ hβi g4.symm (fun u hu => by rw [g3]; exact ne0 u hu)
    (by rintro ⟨u, hu, e⟩; exact hβ1 (e ▸ gb u hu))
  have hαQ : IsPreconnected (α '' Ioc 0 1) := isPreconnected_Ioc.image _ (hα.mono Ioc_subset_Icc_self)
  have hβQ : IsPreconnected (β '' Ico s₁ 1) := isPreconnected_Ico.image _ (hβ.mono Ico_subset_Icc_self)
  have hs11 : s₁ < 1 := hs2.1.trans_lt hs2.2
  refine ⟨lam, s₂, (α '' Ioc 0 1 ∪ E) ∪ β '' Ico s₁ 1, hs2, c1, c2, c3.trans g3, c4, fun u hu => ?_, ?_,
    Or.inl (Or.inr hE1), fun u hu => ?_, ?_, ?_⟩
  · rcases hu.1.eq_or_lt with rfl | h
    · rw [c3]; exact gb 0 i0
    · obtain ⟨v, hv, e⟩ := c5 u ⟨h, hu.2⟩
      exact e ▸ gb v (Ioc_subset_Icc_self hv)
  · exact (hαQ.union (α 1) (mem_image_of_mem α (show (1:ℝ) ∈ Ioc 0 1 from ⟨one_pos, le_rfl⟩)) hE1 hEp).union (β s₁) (Or.inr hE2) (mem_image_of_mem β (show s₁ ∈ Ico s₁ 1 from ⟨le_rfl, hs11⟩)) hβQ
  · rcases le_or_gt u s₂ with h | h
    · obtain ⟨v, hv, e⟩ := c5 u ⟨hu.1, h⟩
      exact Or.inl (e ▸ gE v hv)
    · rw [c4 u ⟨h.le, hu.2.le⟩]
      exact Or.inr ⟨u, ⟨hs2.1.trans h.le, hu.2⟩, rfl⟩
  · refine disjoint_left.2 ?_
    rintro x ((⟨u, hu, rfl⟩ | h) | ⟨u, hu, rfl⟩) hx
    · exact hαγ u hu hx
    · exact disjoint_left.1 hEγ h hx
    · exact hβγ u (Ico_subset_Icc_self hu) hx
  · refine union_subset (union_subset ?_ (hEb.trans subset_union_left)) subset_union_right
    rintro _ ⟨u, hu, rfl⟩
    exact Or.inl (hsub (hαb u (Ioc_subset_Icc_self hu)))

end IGBlueprint.Lib.N11_4FrW

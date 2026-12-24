import IGBlueprint.Lib.N11_4TgkLog
import IGBlueprint.Lib.N28_2BaseTop
import IGBlueprint.Lib.N14_1FinTrcFwdEmb

/-! # Node 11.4, `LaneAgree`: separation on the sphere by logarithms

* `log_sep`: if `rat P Q` has a continuous logarithm on a closed set, then `P` and `Q` lie in one connected set off it (the converse of `N11_4Tgk.sep_log`).
* `fiber_conn`: a compact set of the plane with connected fibres over a connected set is connected.
* `one_comp`: a connected set of the closed half plane off a closed set `Q` lies along one component of `half \ Q`. -/

set_option autoImplicit false
open Set Filter Topology Metric

noncomputable section

namespace IGBlueprint.Lib.N11_4Tgl
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Tgk

/-- The inverse of `iv z₀`. -/
def back (z₀ : ℂ) (u : ℂ) : Sph := if u = 0 then pole else pt (z₀ + u⁻¹)

theorem back_iv {z₀ : ℂ} {w : Sph} (h : w ≠ pt z₀) : back z₀ (iv z₀ w) = w := by
  induction w using OnePoint.rec with
  | infty => exact (congrArg _ (iv_pole z₀)).trans (ite_eq_left rfl)
  | coe z =>
    have h1 : z - z₀ ≠ 0 := sub_ne_zero.2 fun e => h (e ▸ rfl)
    refine (congrArg _ (iv_pt z₀ z)).trans ?_
    rw [back, ite_eq_right (inv_ne_zero h1), inv_inv, add_sub_cancel]; rfl

theorem iv_back (z₀ u : ℂ) : iv z₀ (back z₀ u) = u := by
  by_cases h : u = 0
  · rw [back, ite_eq_left h, iv_pole, h]
  · rw [back, ite_eq_right h, iv_pt, add_sub_cancel_left, inv_inv]

theorem back_cont (z₀ : ℂ) : Continuous (back z₀) := by
  refine continuous_iff_continuousAt.2 fun u => ?_
  by_cases h : u = 0
  · subst h
    have h0 : back z₀ 0 = pole := ite_eq_left rfl
    have h1 : Tendsto (fun u : ℂ => pt (z₀ + u⁻¹)) (𝓝[≠] 0) (𝓝 pole) := by
      have h2 : Tendsto (fun u : ℂ => z₀ + u⁻¹) (𝓝[≠] 0) (Bornology.cobounded ℂ) :=
        (tendsto_const_add_cobounded z₀).comp tendsto_inv₀_nhdsNE_zero
      rw [Metric.cobounded_eq_cocompact, ← coclosedCompact_eq_cocompact] at h2
      exact OnePoint.tendsto_coe_infty.comp h2
    rw [ContinuousAt, h0, ← nhdsNE_sup_pure, tendsto_sup]
    refine ⟨h1.congr' ?_, ?_⟩
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact (ite_eq_right hu).symm
    · rw [tendsto_pure_left]; intro s hs; rw [h0]; exact mem_of_mem_nhds hs
  · have h1 : ContinuousAt (fun u : ℂ => pt (z₀ + u⁻¹)) u :=
      (OnePoint.continuous_coe : Continuous pt).continuousAt.comp (continuousAt_const.add (continuousAt_id.inv₀ h))
    refine h1.congr ?_
    filter_upwards [isOpen_ne.mem_nhds h] with v hv
    exact (ite_eq_right hv).symm

/-- **A logarithm: the two points are not separated.** -/
theorem log_sep {X : Set Sph} (hX : IsClosed X) {P Q : ℂ} (hP : pt P ∉ X) (hQ : pt Q ∉ X) {l : Sph → ℂ} (hl : ContinuousOn l X)
    (he : ∀ w ∈ X, Complex.exp (l w) = rat P Q w) : ∃ C : Set Sph, IsPreconnected C ∧ pt P ∈ C ∧ pt Q ∈ C ∧ Disjoint C X := by
  have cpt : Continuous pt := OnePoint.continuous_coe
  obtain ⟨z₀, hz, hzP, hzQ⟩ : ∃ z₀ : ℂ, pt z₀ ∉ X ∧ z₀ ≠ P ∧ z₀ ≠ Q := by
    have h1 : pt ⁻¹' Xᶜ ∈ 𝓝[≠] P := nhdsWithin_le_nhds ((hX.isOpen_compl.preimage cpt).mem_nhds hP)
    have h2 : ∀ᶠ z in 𝓝[≠] P, z ≠ Q := by
      by_cases e : P = Q
      · subst e; exact eventually_mem_nhdsWithin
      · exact nhdsWithin_le_nhds (isOpen_ne.mem_nhds e)
    obtain ⟨z, h3, h4, h5⟩ := ((eventually_mem_set.2 h1).and (h2.and eventually_mem_nhdsWithin)).exists
    exact ⟨z, h3, h5, h4⟩
  have offX : ∀ w ∈ X, w ≠ pt z₀ := fun w hw e => hz (e ▸ hw)
  have hPz : pt P ≠ pt z₀ := fun e => hzP (OnePoint.coe_injective e).symm
  have hQz : pt Q ≠ pt z₀ := fun e => hzQ (OnePoint.coe_injective e).symm
  have cX : ContinuousOn (iv z₀) X := fun w hw => (iv_cont (offX w hw)).continuousWithinAt
  set F := iv z₀ '' X with hF
  have hFc : IsCompact F := hX.isCompact.image_of_continuousOn cX
  have bF : ∀ u ∈ F, back z₀ u ∈ X := by rintro _ ⟨w, hw, rfl⟩; rw [back_iv (offX w hw)]; exact hw
  have offF : ∀ w : Sph, w ≠ pt z₀ → w ∉ X → iv z₀ w ∉ F := fun w hw h k => h (by have := bF _ k; rwa [back_iv hw] at this)
  have hP0 : P - z₀ ≠ 0 := sub_ne_zero.2 hzP.symm
  have hQ0 : Q - z₀ ≠ 0 := sub_ne_zero.2 hzQ.symm
  have key := _root_.IGBlueprint.Lib.N28_2.BaseTop.same_comp_of_log hFc (offF _ hPz hP) (offF _ hQz hQ) (g := fun u => l (back z₀ u) + Complex.log ((Q - z₀) / (P - z₀)))
    ((hl.comp (back_cont z₀).continuousOn bF).add continuousOn_const) (by
      rintro _ ⟨w, hw, rfl⟩
      rw [back_iv (offX w hw), Complex.exp_add, he w hw, Complex.exp_log (div_ne_zero hQ0 hP0)]
      have hwQ : w ≠ pt Q := fun e => hQ (e ▸ hw)
      have hwz := offX w hw
      induction w using OnePoint.rec with
      | infty =>
        show rat P Q pole * _ = (iv z₀ pole - iv z₀ (pt P)) / (iv z₀ pole - iv z₀ (pt Q))
        rw [iv_pole, iv_pt, iv_pt, rat_pole]; field_simp; simp
      | coe z =>
        have h1 : z ≠ Q := fun e => hwQ (e ▸ rfl)
        have h2 : z - z₀ ≠ 0 := sub_ne_zero.2 fun e => hwz (e ▸ rfl)
        have h3 : z - Q ≠ 0 := sub_ne_zero.2 h1
        have h4 : (z - z₀)⁻¹ - (Q - z₀)⁻¹ ≠ 0 := fun e => h1 (sub_left_inj.1 (inv_injective (sub_eq_zero.1 e)))
        show rat P Q (pt z) * _ = (iv z₀ (pt z) - iv z₀ (pt P)) / (iv z₀ (pt z) - iv z₀ (pt Q))
        rw [iv_pt, iv_pt, iv_pt, rat_pt P h1, div_mul_div_comm, div_eq_div_iff (mul_ne_zero h3 hP0) h4]
        field_simp
        ring)
  refine ⟨back z₀ '' connectedComponentIn Fᶜ (iv z₀ (pt P)), isPreconnected_connectedComponentIn.image _ (back_cont z₀).continuousOn,
    ⟨_, mem_connectedComponentIn (offF _ hPz hP), back_iv hPz⟩, ⟨_, key, back_iv hQz⟩, disjoint_left.2 ?_⟩
  rintro _ ⟨u, hu, rfl⟩ h
  exact connectedComponentIn_subset _ _ hu ⟨_, h, iv_back z₀ u⟩

/-- A compact set with connected fibres over a connected set. -/
theorem fiber_conn {G : Set (ℝ × ℝ)} (hG : IsCompact G) (h1 : IsPreconnected (Prod.snd '' G)) (h2 : ∀ t, IsPreconnected {s : ℝ | (s, t) ∈ G}) :
    IsPreconnected G := by
  refine isPreconnected_closed_iff.2 fun u v hu hv huv hGu hGv => ?_
  have cu : IsClosed (Prod.snd '' (G ∩ u)) := ((hG.inter_right hu).image continuous_snd).isClosed
  have cv : IsClosed (Prod.snd '' (G ∩ v)) := ((hG.inter_right hv).image continuous_snd).isClosed
  obtain ⟨t, -, ⟨⟨s, t₁⟩, ⟨g1, s1⟩, e1⟩, ⟨⟨s', t₂⟩, ⟨g2, s2⟩, e2⟩⟩ := isPreconnected_closed_iff.1 h1 _ _ cu cv
    (by rintro _ ⟨p, hp, rfl⟩; exact (huv hp).imp (fun h => ⟨p, ⟨hp, h⟩, rfl⟩) fun h => ⟨p, ⟨hp, h⟩, rfl⟩)
    (by obtain ⟨p, hp, h⟩ := hGu; exact ⟨p.2, ⟨p, hp, rfl⟩, ⟨p, ⟨hp, h⟩, rfl⟩⟩) (by obtain ⟨p, hp, h⟩ := hGv; exact ⟨p.2, ⟨p, hp, rfl⟩, ⟨p, ⟨hp, h⟩, rfl⟩⟩)
  obtain rfl : t₁ = t := e1
  obtain rfl : t₂ = t₁ := e2
  have hc : Continuous fun s : ℝ => (s, t₂) := by fun_prop
  obtain ⟨r, hr, hr1, hr2⟩ := isPreconnected_closed_iff.1 (h2 t₂) _ _ (hu.preimage hc) (hv.preimage hc) (fun r hr => huv hr) ⟨s, g1, s1⟩ ⟨s', g2, s2⟩
  exact ⟨_, hr, hr1, hr2⟩

/-- **A connected set of the closed half plane lies along one component.** -/
theorem one_comp {J Q : Set Sph} (hJ : IsPreconnected J) (hJn : J.Nonempty) (hJh : J ⊆ closure half) (hQ : IsClosed Q) (hd : Disjoint J Q) :
    ∃ O : Set Sph, IsOpen O ∧ IsPreconnected O ∧ O ⊆ half \ Q ∧ ∀ q ∈ J, ∃ V, IsOpen V ∧ q ∈ V ∧ V ∩ half ⊆ O := by
  have : LocallyConnectedSpace Sph := inferInstance
  have oh : IsOpen (half \ Q) := N17_2Far.isOpen_half.sdiff hQ
  have loc : ∀ q ∈ J, ∃ V, IsOpen V ∧ q ∈ V ∧ V ∩ half ⊆ half \ Q ∧ IsPreconnected (V ∩ half) ∧ (V ∩ half).Nonempty := fun q hq => by
    obtain ⟨V, h1, h2, h3, h4⟩ := N14_1FinTrcFwd.half_conn q hQ.isOpen_compl (disjoint_left.1 hd hq)
    exact ⟨V, h1, h2, fun x hx => ⟨hx.2, h3 hx.1⟩, h4, mem_closure_iff.1 (hJh hq) V h1 h2⟩
  obtain ⟨q₀, h0⟩ := hJn
  obtain ⟨V₀, v1, v2, v3, v4, p₀, v5⟩ := loc q₀ h0
  set O := connectedComponentIn (half \ Q) p₀ with hO
  have oO : IsOpen O := oh.connectedComponentIn
  refine ⟨O, oO, isPreconnected_connectedComponentIn, connectedComponentIn_subset _ _, ?_⟩
  set A : Set Sph := ⋃₀ {V | IsOpen V ∧ V ∩ half ⊆ O} with hA
  set B : Set Sph := ⋃₀ {V | IsOpen V ∧ Disjoint (V ∩ half) O} with hB
  have oA : IsOpen A := isOpen_sUnion fun V h => h.1
  have oB : IsOpen B := isOpen_sUnion fun V h => h.1
  have hs : J ⊆ A ∪ B := fun q hq => by
    obtain ⟨V, h1, h2, h3, h4, -⟩ := loc q hq
    by_cases h : Disjoint (V ∩ half) O
    · exact Or.inr ⟨V, ⟨h1, h⟩, h2⟩
    · obtain ⟨x, hx, hxO⟩ := not_disjoint_iff.1 h
      refine Or.inl ⟨V, ⟨h1, ?_⟩, h2⟩
      rw [hO, connectedComponentIn_eq hxO]
      exact h4.subset_connectedComponentIn hx h3
  have hdis : J ∩ (A ∩ B) = ∅ := by
    refine eq_empty_of_forall_notMem ?_
    rintro q ⟨hq, ⟨V, ⟨h1, h2⟩, h3⟩, ⟨W, ⟨h4, h5⟩, h6⟩⟩
    obtain ⟨x, hx, hxh⟩ := mem_closure_iff.1 (hJh hq) _ (h1.inter h4) ⟨h3, h6⟩
    exact disjoint_left.1 h5 ⟨hx.2, hxh⟩ (h2 ⟨hx.1, hxh⟩)
  have hJA : J ⊆ A := by
    rcases isPreconnected_iff_subset_of_disjoint.1 hJ A B oA oB hs hdis with h | h
    · exact h
    · obtain ⟨W, ⟨h4, h5⟩, h6⟩ := h h0
      have : q₀ ∈ J ∩ (A ∩ B) := ⟨h0, ⟨V₀, ⟨v1, v4.subset_connectedComponentIn v5 v3⟩, v2⟩, h h0⟩
      exact absurd this (hdis ▸ notMem_empty _)
  intro q hq
  obtain ⟨V, ⟨h1, h2⟩, h3⟩ := hJA hq
  exact ⟨V, h1, h3, h2⟩

end IGBlueprint.Lib.N11_4Tgl

import IGBlueprint.Lib.N11_4TgdWlk
import IGBlueprint.Lib.N11_4SqqPln

/-! # Node 11.4, the readings of the alternative chord: two charts with the same gates

`Two`: the charts `f₀`, `f₁` with the same gates, the same visible part, the same tip and the same goal. Both gates are visible (`Two.both`), and at each visible boundary point
the two charts see the point from the same side (`Two.side`, `Two.rail`). -/

set_option autoImplicit false
open Set Filter Topology Metric Complex

noncomputable section

namespace IGBlueprint.Lib.N11_4Tgd
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Tfr
open IGBlueprint.Lib.N11_4Rch (pt_half)

theorem side_of {y : ℝ} (hy : y ≠ 0) : ∃ s : Side, ∃ r > 0, y = s.sign * r := by
  rcases lt_or_gt_of_ne hy with k | k
  · exact ⟨.left, -y, by linarith, by simp [Side.sign]⟩
  · exact ⟨.right, y, k, by simp [Side.sign]⟩

theorem side_inj {s t : Side} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : 0 < (s.sign * a) * (t.sign * b)) : s = t := by
  have := mul_pos ha hb
  cases s <;> cases t <;> first | rfl | (simp [Side.sign] at h; linarith)

/-- Two charts with the same gates. -/
structure Two (f₀ f₁ : SphereMap) (V₀ V₁ : Region) (P g₀ g₁ : Fin 2 → ℂ → Sph) (H C : Set Sph) (T : Side → Set Sph) (e : Sph) : Prop where
  c₀ : Ch f₀ V₀ P g₀ H C e
  c₁ : Ch f₁ V₁ P g₁ H C e
  same : Up V₁ P H = Up V₀ P H
  tips : f₀ (pt 0) = f₁ (pt 0)
  clC : IsClosed C
  cnC : IsPreconnected C
  clT : ∀ s, IsClosed (T s)
  cnT : ∀ s, IsPreconnected (T s)
  CH : Disjoint C H
  CT : ∀ s, Disjoint C (T s)
  eT : ∀ s, e ∉ T s
  off₀ : Disjoint (C ∪ ⋃ s, T s) V₀
  off₁ : Disjoint (C ∪ ⋃ s, T s) V₁
  rl : ∀ i, ∀ z ∈ withRails \ rect, P i z ∈ C ∪ ⋃ s, T s
  see : ∀ s : Side, ∀ r : ℝ, 0 < r → f₀ (realPt (s.sign * r)) ∈ closure (Up V₀ P H) → f₀ (realPt (s.sign * r)) ∈ C ∪ T s ∪ H

namespace Two
variable {f₀ f₁ : SphereMap} {V₀ V₁ : Region} {P g₀ g₁ : Fin 2 → ℂ → Sph} {H C : Set Sph} {T : Side → Set Sph} {e : Sph} (h : Two f₀ f₁ V₀ V₁ P g₀ g₁ H C T e)
include h

theorem link (s : Side) : ∃ i, P i '' Lo ⊆ Up V₀ P H ∧ (∃ w ∈ transverse \ rect, ∃ r > 0, g₀ i w = realPt (s.sign * r) ∧ P i w ∈ C) ∧
      ∃ w ∈ transverse \ rect, ∃ r > 0, g₀ i w = realPt (s.sign * r) ∧ P i w ∈ T s :=
  h.c₀.link h.clC (h.clT s) h.CH (h.CT s) (h.see s)

/-- Both gates are visible. -/
theorem both (i : Fin 2) : P i '' Lo ⊆ Up V₀ P H := by
  obtain ⟨i₁, u₁, ⟨w₁, hw₁, r₁, r₁0, e₁, p₁⟩, w₁', hw₁', r₁', r₁0', e₁', p₁'⟩ := h.link .left
  obtain ⟨i₂, u₂, ⟨w₂, hw₂, r₂, r₂0, e₂, p₂⟩, -⟩ := h.link .right
  have hne : i₁ ≠ i₂ := by
    rintro rfl
    have n1 : w₁ ≠ w₁' := fun k => disjoint_left.1 (h.CT _) p₁ (k ▸ p₁')
    have n2 : w₂ ≠ w₁ := fun k => by
      have k := rp_inj (e₂.symm.trans (k ▸ e₁)); simp [Side.sign] at k; linarith
    have n3 : w₂ ≠ w₁' := fun k => by
      have k := rp_inj (e₂.symm.trans (k ▸ e₁')); simp [Side.sign] at k; linarith
    rcases trans_end hw₁.1 hw₁.2 with a | a <;> rcases trans_end hw₁'.1 hw₁'.2 with b | b <;> rcases trans_end hw₂.1 hw₂.2 with c | c
    exacts [n1 (a.trans b.symm), n1 (a.trans b.symm), n2 (c.trans a.symm), n3 (c.trans b.symm), n3 (c.trans b.symm), n2 (c.trans a.symm),
      n1 (a.trans b.symm), n1 (a.trans b.symm)]
  have : i = i₁ ∨ i = i₂ := by omega
  rcases this with rfl | rfl <;> assumption

theorem upV₁ : Up V₀ P H ⊆ V₁ := h.same ▸ (Ch.up_sub (V := V₁) (P := P) (H := H)).trans sdiff_subset

theorem c_rl {i : Fin 2} {z : ℂ} (hz : z ∈ withRails \ rect) : P i z ∉ V₁ := fun k => disjoint_left.1 h.off₁ (h.rl i z hz) k

/-- What is seen at a visible real point off the hull. -/
theorem seen {y : ℝ} (hy : realPt y ∈ closure (half ∩ f₀ ⁻¹' Up V₀ P H)) (hH : f₀ (realPt y) ∉ H) : f₀ (realPt y) ∈ C ∪ ⋃ s, T s := by
  by_cases k : y = 0
  · subst k; rw [rp0]; exact Or.inl h.c₀.tip
  · obtain ⟨s, r, r0, rfl⟩ := side_of k
    rcases h.see s r r0 (h.c₀.f_vis hy) with (k | k) | k
    · exact Or.inl k
    · exact Or.inr (mem_iUnion.2 ⟨s, k⟩)
    · exact absurd k hH

/-- The visible points next to a point with a germ in the visible part. -/
theorem germ_ev {y : ℝ} (hg : ∀ᶠ z in 𝓝[half] (realPt y), f₀ z ∈ Up V₀ P H) (hH : f₀ (realPt y) ∉ H) :
    ∀ᶠ r : ℝ in 𝓝 y, f₀ (realPt r) ∈ closure (Up V₀ P H) ∧ f₀ (realPt r) ∉ H ∧ f₀ (realPt r) ∈ C ∪ ⋃ s, T s := by
  have c : Continuous fun r : ℝ => f₀ (realPt r) := h.c₀.ext.2.comp_continuous rpc real_cl
  filter_upwards [ev_ev hg, c.continuousAt.eventually (h.c₀.clH.isOpen_compl.mem_nhds hH)] with r h1 h2
  have h3 : realPt r ∈ closure (half ∩ f₀ ⁻¹' Up V₀ P H) := by
    have : (𝓝[half] (realPt r)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (real_cl _)
    rw [mem_closure_iff_frequently]
    exact ((h1.and self_mem_nhdsWithin).mono fun z hz => (⟨hz.2, hz.1⟩ : z ∈ half ∩ f₀ ⁻¹' Up V₀ P H)).frequently.filter_mono nhdsWithin_le_nhds
  exact ⟨h.c₀.f_vis h3, h2, h.seen h3 h2⟩

variable {ψ : SphereMap} (c : ContinuousOn ψ (Sg f₀ V₁)) (eψ : ∀ q ∈ Sg f₀ V₁, f₁ (ψ q) = f₀ q) (mS : MapsTo ψ (Sg f₀ V₁) (closure half))
    (m : MapsTo ψ (half ∩ f₀ ⁻¹' V₁) half) (d : ∀ z, pt z ∈ half ∩ f₀ ⁻¹' V₁ → DifferentiableAt ℂ (localCoord ψ) z)

include eψ mS in
/-- The change of charts sends the tip to the tip. -/
theorem psi0 (S : pt 0 ∈ Sg f₀ V₁) : ψ (pt 0) = pt 0 :=
  h.c₁.uniq _ (mS S) ((eψ _ S).trans h.tips)

include eψ mS in
/-- At a visible point the change of charts has a real value. -/
theorem real_val {y : ℝ} (S : realPt y ∈ Sg f₀ V₁) (hH : f₀ (realPt y) ∉ H) (hC : f₀ (realPt y) ∈ C ∪ ⋃ s, T s) : ∃ y', ψ (realPt y) = realPt y' := by
  refine (N11_4Sqq.two_cases (mS S) fun k => ?_).resolve_left fun k => hH ?_
  · exact disjoint_left.1 h.off₁ (eψ _ S ▸ hC) (h.c₁.ext.1.2.2.1.mapsTo k)
  · rw [← eψ _ S, k, h.c₁.pol]; exact h.c₁.eH

include c eψ mS m d in
/-- **The side**, at a point with a germ in the visible part. -/
theorem side {s : Side} {a : ℝ} (ha : 0 < a) (hg : ∀ᶠ z in 𝓝[half] (realPt (s.sign * a)), f₀ z ∈ Up V₀ P H)
    (hH : f₀ (realPt (s.sign * a)) ∉ H) : ∃ b > 0, ψ (realPt (s.sign * a)) = realPt (s.sign * b) := by
  have S : realPt (s.sign * a) ∈ Sg f₀ V₁ := ⟨real_cl _, hg.mono fun z hz => h.upV₁ hz⟩
  have S0 : pt 0 ∈ Sg f₀ V₁ := ⟨rp0 ▸ real_cl 0, h.c₀.near.mono fun z hz => h.upV₁ hz⟩
  have sn := (h.germ_ev hg hH).self_of_nhds
  obtain ⟨y, ey⟩ := h.real_val eψ mS S hH sn.2.2
  have p0 := h.psi0 eψ mS S0
  have y0 : y ≠ 0 := by
    rintro rfl
    have h1 : f₀ (realPt (s.sign * a)) = f₀ (pt 0) := by rw [← eψ _ S, ey, rp0, h.tips]
    have h2 := h.c₀.uniq _ (real_cl _) h1
    rw [← rp0] at h2
    have := rp_inj h2
    rcases sgn s with k | k <;> rw [k] at this <;> linarith
  refine ⟨s.sign * y, ?_, by rw [ey, sgn_sgn]⟩
  -- the set which joins the tip and the point
  obtain ⟨Q, Qc, Qp, tQ, uQ, Q₀, Q₁, eQ⟩ : ∃ Q : Set Sph, IsClosed Q ∧ IsPreconnected Q ∧ f₀ (pt 0) ∈ Q ∧ f₀ (realPt (s.sign * a)) ∈ Q ∧
      Disjoint Q (Wp V₀ P) ∧ Disjoint Q (Wp V₁ P) ∧ e ∉ Q := by
    obtain ⟨i, -, ⟨w, hw, -, -, -, pw⟩, w', hw', -, -, -, pw'⟩ := h.link s
    have cc : IsClosed (P i '' transverse) := (isCompact_transverse.image_of_continuousOn ((h.c₀.P_cont i).mono trans_sub)).isClosed
    have cp : IsPreconnected (P i '' transverse) := by
      have e1 : transverse = (fun t : ℝ => (t : ℂ) * I) '' Icc 0 1 := by
        ext v; constructor
        · intro hv; exact ⟨v.im, hv.1.2, Complex.ext (by simp [hv.2]) (by simp)⟩
        · rintro ⟨t, ht, rfl⟩; exact ⟨⟨by simp, by simpa using ht⟩, by simp⟩
      have cr : IsPreconnected transverse := by
        rw [e1]; exact isPreconnected_Icc.image _ (Complex.continuous_ofReal.mul continuous_const).continuousOn
      exact cr.image _ ((h.c₀.P_cont i).mono trans_sub)
    have dis : ∀ {V : Region}, Disjoint (C ∪ ⋃ s, T s) V → Disjoint (C ∪ P i '' transverse ∪ T s) (Wp V P) := fun {V} hV => disjoint_left.2 fun q hq hq' => by
      have h1 := connectedComponentIn_subset _ _ hq'
      rcases hq with (k | k) | k
      · exact disjoint_left.1 hV (Or.inl k) h1.1
      · exact h1.2 (mem_iUnion.2 ⟨i, k⟩)
      · exact disjoint_left.1 hV (Or.inr (mem_iUnion.2 ⟨s, k⟩)) h1.1
    have jc : IsPreconnected (C ∪ P i '' transverse) := h.cnC.union _ pw (mem_image_of_mem _ hw.1) cp
    have jt : P i w' ∈ C ∪ P i '' transverse := Or.inr (mem_image_of_mem _ hw'.1)
    refine ⟨C ∪ P i '' transverse ∪ T s, (h.clC.union cc).union (h.clT s), jc.union _ jt pw' (h.cnT s),
      Or.inl (Or.inl h.c₀.tip), ?_, dis h.off₀, dis h.off₁, ?_⟩
    · exact (h.see s a ha sn.1).elim (fun k => k.elim (fun k => Or.inl (Or.inl k)) Or.inr) fun k => absurd k hH
    · rintro ((k | ⟨v, hv, k⟩) | k)
      · exact disjoint_left.1 h.CH k h.c₀.eH
      · exact disjoint_left.1 (h.c₀.offH i) ⟨v, trans_sub hv, k⟩ h.c₀.eH
      · exact h.eT s k
  have hre : ∀ᶠ r : ℝ in 𝓝 0, f₀ (realPt r) ∉ V₁ :=
    (h.germ_ev (y := 0) (by rw [rp0]; exact h.c₀.near) (by rw [rp0]; exact disjoint_left.1 h.CH h.c₀.tip)).mono fun r k k' => disjoint_left.1 h.off₁ k.2.2 k'
  have tG : f₀ (pt 0) ∉ cut P := fun k => by
    obtain ⟨j, v, hv, ev⟩ := mem_iUnion.1 k
    have h1 := h.c₀.uniq _ (h.c₀.g_cl (i := j) (trans_sub hv)) ((h.c₀.eq j v (trans_sub hv)).trans ev)
    by_cases hr : v ∈ rect
    · exact real_off 0 (rp0 ▸ h1 ▸ h.c₀.maps j hr)
    · obtain ⟨y, k0, k1⟩ := h.c₀.rails j v ⟨trans_sub hv, hr⟩
      exact k0 (rp_inj (k1.symm.trans (h1.trans rp0.symm)))
  have key := sides h.c₀.ext h.c₁.ext h.c₀.cut_closed (W₀ := Wp V₀ P) (W₁ := Wp V₁ P) (U := Up V₀ P H) (b := P 0 ⟨-2, 1/2⟩) rfl rfl
    h.c₀.up_open isPreconnected_connectedComponentIn Ch.up_wp (h.same ▸ Ch.up_wp (V := V₁)) Qc Qp Q₀ Q₁ h.c₀.pol h.c₁.pol eQ
    (fun k => (Ch.up_sub k).2 (Or.inr h.c₀.eH)) h.c₀.far h.c₁.far h.c₀.near tQ tG hre c eψ mS m d p0 ha hg uQ ey
  exact lt_of_le_of_ne (not_lt.1 key) fun k => y0 (by rw [← sgn_sgn s y, ← k, mul_zero])

/-- The points of the gates have germs in `V₁`. -/
theorem gate_sg {i : Fin 2} {z : ℂ} (hz : z ∈ withRails) : g₀ i z ∈ Sg f₀ V₁ := by
  refine ⟨h.c₀.g_cl hz, mem_of_superset (gate_nbr (h.c₀.cont i) (h.c₀.inj i) (h.c₀.maps i) (h.c₀.gr i) hz).1 ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  show f₀ (g₀ i w) ∈ V₁
  rw [h.c₀.eq i w (rect_sub hw)]; exact h.c₁.P_rect hw

include c eψ m in
/-- The change of charts sends the lifts to the lifts. -/
theorem gate_psi {i : Fin 2} {z : ℂ} (hz : z ∈ withRails) : ψ (g₀ i z) = g₁ i z := by
  have E : EqOn (ψ ∘ g₀ i) (g₁ i) rect := fun w hw => by
    have h1 : f₀ (g₀ i w) ∈ V₁ := by rw [h.c₀.eq i w (rect_sub hw)]; exact h.c₁.P_rect hw
    refine h.c₁.ext.1.2.2.1.injOn (m ⟨h.c₀.maps i hw, h1⟩) (h.c₁.maps i hw) ?_
    show f₁ (ψ (g₀ i w)) = _
    rw [eψ _ (h.gate_sg (rect_sub hw)), h.c₀.eq i w (rect_sub hw), h.c₁.eq i w (rect_sub hw)]
  exact E.of_subset_closure (c.comp (h.c₀.cont i) fun w hw => h.gate_sg hw) (h.c₁.cont i) rect_sub N11_4Scw.withRails_closure hz

include c eψ mS m d in
/-- **The side**, along the rails. -/
theorem rail {i : Fin 2} {z : ℂ} (hz : z ∈ withRails \ rect) :
    ∃ s : Side, ∃ a > 0, ∃ b > 0, g₀ i z = realPt (s.sign * a) ∧ g₁ i z = realPt (s.sign * b) := by
  set w : ℂ := ⟨-1, z.im⟩ with hw
  have w1 : w ∈ withRails \ rect := ⟨⟨by show |(-1 : ℝ)| < 4; norm_num, hz.1.2⟩, fun k => hz.2 ⟨hz.1.1, k.2⟩⟩
  have w0 : w.re < 0 := by show (-1 : ℝ) < 0; norm_num
  obtain ⟨y, y0, ey⟩ := h.c₀.rails i w w1
  obtain ⟨s, a, a0, rfl⟩ := side_of y0
  have hH : f₀ (g₀ i w) ∉ H := by
    rw [h.c₀.eq i w w1.1]; exact disjoint_left.1 (h.c₀.offH i) ⟨w, w1.1, rfl⟩
  have hg := h.c₀.vis (h.c₀.vis_lo (h.both i) w1.1 w0.le) (fun j => h.c₀.off_lift w1.1 w0.ne j) hH
  rw [ey] at hg hH
  obtain ⟨b, b0, eb⟩ := h.side c eψ mS m d a0 hg hH
  rw [← ey, h.gate_psi c eψ m w1.1] at eb
  obtain ⟨y₀, h0, e0⟩ := h.c₀.rails i z hz
  obtain ⟨y₁, h1, e1⟩ := h.c₁.rails i z hz
  obtain ⟨s₀, a₀, a₀0, rfl⟩ := side_of h0
  obtain ⟨s₁, a₁, a₁0, rfl⟩ := side_of h1
  have k0 := side_inj a₀0 a0 (h.c₀.rail_sgn hz w1.1 rfl e0 ey)
  have k1 := side_inj a₁0 b0 (h.c₁.rail_sgn hz w1.1 rfl e1 eb)
  rw [k0] at e0; rw [k1] at e1
  exact ⟨s, a₀, a₀0, a₁, a₁0, e0, e1⟩

end Two

end IGBlueprint.Lib.N11_4Tgd

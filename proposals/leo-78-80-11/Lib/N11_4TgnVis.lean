import IGBlueprint.Lib.N11_4TgdTwo

/-! # Node 11.4, the banks of the alternative chord: one seen point in two charts

`lift_vis`: a boundary point of the visible part comes from a visible real point of the chart. `hub`: the crossing and the flank of one side lie in a closed connected set off both
components, through the gate which links them if they do not meet. `carry`: a point seen on the side `s` in the first chart is seen on the side `s` in the second one (`N11_4Tgd.sides`).
In `N11_4Tgd.Two` the crossing misses both flanks; here this is not asked. -/

set_option autoImplicit false
open Set Filter Topology Metric Complex

noncomputable section

namespace IGBlueprint.Lib.N11_4Tgn
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Tfr IGBlueprint.Lib.N11_4Tgd

variable {f f₁ : SphereMap} {V V₁ : Region} {P g g₁ : Fin 2 → ℂ → Sph} {H C C₁ : Set Sph} {e : Sph}

/-- **The lift** of a boundary point of the visible part. -/
theorem lift_vis (h : Ch f V P g H C e) {p : Sph} (hp : p ∈ closure (Up V P H)) (hV : p ∉ V) (he : p ≠ e) :
    ∃ y : ℝ, realPt y ∈ closure (half ∩ f ⁻¹' Up V P H) ∧ f (realPt y) = p := by
  have sub : closure (half ∩ f ⁻¹' Up V P H) ⊆ closure half := closure_mono inter_subset_left
  have cl : IsClosed (f '' closure (half ∩ f ⁻¹' Up V P H)) := (isClosed_closure.isCompact.image_of_continuousOn (h.ext.2.mono sub)).isClosed
  have h1 : Up V P H ⊆ f '' closure (half ∩ f ⁻¹' Up V P H) := fun q hq => by
    obtain ⟨z, hz, rfl⟩ := h.ext.1.2.2.1.surjOn (Ch.up_sub hq).1
    exact ⟨z, subset_closure ⟨hz, hq⟩, rfl⟩
  obtain ⟨q, hq, rfl⟩ := closure_minimal h1 cl hp
  rcases N11_4Sqq.two_cases (sub hq) fun k => hV (h.ext.1.2.2.1.mapsTo k) with rfl | ⟨y, rfl⟩
  · exact absurd h.pol he
  · exact ⟨y, hq, rfl⟩

/-- The visible points next to a point with a germ in the visible part. -/
theorem germ_near (h : Ch f V P g H C e) {y : ℝ} (hg : ∀ᶠ z in 𝓝[half] (realPt y), f z ∈ Up V P H) (hH : f (realPt y) ∉ H) :
    ∀ᶠ r : ℝ in 𝓝 y, f (realPt r) ∈ closure (Up V P H) ∧ f (realPt r) ∉ H := by
  have c : Continuous fun r : ℝ => f (realPt r) := h.ext.2.comp_continuous rpc real_cl
  filter_upwards [ev_ev hg, c.continuousAt.eventually (h.clH.isOpen_compl.mem_nhds hH)] with r h1 h2
  have h3 : realPt r ∈ closure (half ∩ f ⁻¹' Up V P H) := by
    have : (𝓝[half] (realPt r)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (real_cl _)
    rw [mem_closure_iff_frequently]
    exact ((h1.and self_mem_nhdsWithin).mono fun z hz => (⟨hz.2, hz.1⟩ : z ∈ half ∩ f ⁻¹' Up V P H)).frequently.filter_mono nhdsWithin_le_nhds
  exact ⟨h.f_vis h3, h2⟩

theorem trans_conn : IsPreconnected transverse := by
  have e1 : transverse = (fun t : ℝ => (t : ℂ) * I) '' Icc 0 1 := by
    ext v; constructor
    · intro hv; exact ⟨v.im, hv.1.2, Complex.ext (by simp [hv.2]) (by simp)⟩
    · rintro ⟨t, ht, rfl⟩; exact ⟨⟨by simp, by simpa using ht⟩, by simp⟩
  rw [e1]; exact isPreconnected_Icc.image _ (Complex.continuous_ofReal.mul continuous_const).continuousOn

/-- **The set which joins the crossing and the flank** of the side `s`. -/
theorem joined (h : Ch f V P g H C e) {T : Set Sph} {s : Side} (hC : IsClosed C) (cC : IsPreconnected C) (hT : IsClosed T) (cT : IsPreconnected T)
    (CH : Disjoint C H) (eT : e ∉ T) (o₀ : Disjoint (C ∪ T) V) (o₁ : Disjoint (C ∪ T) V₁)
    (see : ∀ r : ℝ, 0 < r → f (realPt (s.sign * r)) ∈ closure (Up V P H) → f (realPt (s.sign * r)) ∈ C ∪ T ∪ H) :
    ∃ Q : Set Sph, IsClosed Q ∧ IsPreconnected Q ∧ C ∪ T ⊆ Q ∧ Disjoint Q (Wp V P) ∧ Disjoint Q (Wp V₁ P) ∧ e ∉ Q := by
  have eC : e ∉ C := fun k => disjoint_left.1 CH k h.eH
  by_cases CT : Disjoint C T
  · obtain ⟨i, -, ⟨w, hw, -, -, -, pw⟩, w', hw', -, -, -, pw'⟩ := h.link hC hT CH CT see
    have cc : IsClosed (P i '' transverse) := (isCompact_transverse.image_of_continuousOn ((h.P_cont i).mono trans_sub)).isClosed
    have cp : IsPreconnected (P i '' transverse) := trans_conn.image _ ((h.P_cont i).mono trans_sub)
    have dis : ∀ {U : Region}, Disjoint (C ∪ T) U → Disjoint (C ∪ P i '' transverse ∪ T) (Wp U P) := fun {U} hU => disjoint_left.2 fun q hq hq' => by
      have h1 := connectedComponentIn_subset _ _ hq'
      rcases hq with (k | k) | k
      · exact disjoint_left.1 hU (Or.inl k) h1.1
      · exact h1.2 (mem_iUnion.2 ⟨i, k⟩)
      · exact disjoint_left.1 hU (Or.inr k) h1.1
    have jc : IsPreconnected (C ∪ P i '' transverse) := cC.union _ pw (mem_image_of_mem _ hw.1) cp
    have jt : P i w' ∈ C ∪ P i '' transverse := Or.inr (mem_image_of_mem _ hw'.1)
    refine ⟨C ∪ P i '' transverse ∪ T, (hC.union cc).union hT, jc.union _ jt pw' cT, union_subset_union_left _ subset_union_left, dis o₀, dis o₁, ?_⟩
    rintro ((k | ⟨v, hv, k⟩) | k)
    · exact eC k
    · exact disjoint_left.1 (h.offH i) ⟨v, trans_sub hv, k⟩ h.eH
    · exact eT k
  · obtain ⟨q, h1, h2⟩ := not_disjoint_iff.1 CT
    have dis : ∀ {U : Region}, Disjoint (C ∪ T) U → Disjoint (C ∪ T) (Wp U P) := fun hU => hU.mono_right ((connectedComponentIn_subset _ _).trans sdiff_subset)
    exact ⟨C ∪ T, hC.union hT, cC.union q h1 h2 cT, subset_rfl, dis o₀, dis o₁, fun k => k.elim eC eT⟩

/-- **A point seen on the side `s` in the first chart is seen on the side `s` in the second one.** -/
theorem carry (h : Ch f V P g H C e) (h₁ : Ch f₁ V₁ P g₁ H C₁ e) (same : Up V₁ P H = Up V P H) (tips : f (pt 0) = f₁ (pt 0))
    {Q : Set Sph} (Qc : IsClosed Q) (Qp : IsPreconnected Q) (tQ : f (pt 0) ∈ Q) (Q₀ : Disjoint Q (Wp V P)) (Q₁ : Disjoint Q (Wp V₁ P)) (eQ : e ∉ Q)
    (hre : ∀ᶠ r : ℝ in 𝓝 0, f (realPt r) ∉ V₁) {s : Side} {a : ℝ} (ha : 0 < a) (hg : ∀ᶠ z in 𝓝[half] (realPt (s.sign * a)), f z ∈ Up V P H)
    (uQ : f (realPt (s.sign * a)) ∈ Q) (uV : f (realPt (s.sign * a)) ∉ V₁) : ∃ b > 0, f₁ (realPt (s.sign * b)) = f (realPt (s.sign * a)) := by
  obtain ⟨ψ, c, eψ, mS, m, -, d⟩ := chg h.ext h.sub h₁.ext h₁.sub
  have UV : Up V P H ⊆ V₁ := same ▸ (Ch.up_sub (V := V₁) (P := P) (H := H)).trans sdiff_subset
  have S : realPt (s.sign * a) ∈ Sg f V₁ := ⟨real_cl _, hg.mono fun z hz => UV hz⟩
  have S0 : pt 0 ∈ Sg f V₁ := ⟨rp0 ▸ real_cl 0, h.near.mono fun z hz => UV hz⟩
  have p0 : ψ (pt 0) = pt 0 := h₁.uniq _ (mS S0) ((eψ _ S0).trans tips)
  obtain ⟨y, ey⟩ : ∃ y, ψ (realPt (s.sign * a)) = realPt y := by
    refine (N11_4Sqq.two_cases (mS S) fun k => ?_).resolve_left fun k => eQ ?_
    · exact uV (eψ _ S ▸ h₁.ext.1.2.2.1.mapsTo k)
    · rw [← h₁.pol, ← k, eψ _ S]; exact uQ
  have y0 : y ≠ 0 := by
    rintro rfl
    have h2 := h.uniq _ (real_cl _) (show f (realPt (s.sign * a)) = f (pt 0) by rw [← eψ _ S, ey, rp0, tips])
    rw [← rp0] at h2
    have := rp_inj h2
    rcases sgn s with k | k <;> rw [k] at this <;> linarith
  have tG : f (pt 0) ∉ cut P := fun k => by
    obtain ⟨j, v, hv, ev⟩ := mem_iUnion.1 k
    have h1 := h.uniq _ (h.g_cl (i := j) (trans_sub hv)) ((h.eq j v (trans_sub hv)).trans ev)
    by_cases hr : v ∈ rect
    · exact N11_4Tfr.real_off 0 (rp0 ▸ h1 ▸ h.maps j hr)
    · obtain ⟨y, k0, k1⟩ := h.rails j v ⟨trans_sub hv, hr⟩
      exact k0 (rp_inj (k1.symm.trans (h1.trans rp0.symm)))
  have key := sides h.ext h₁.ext h.cut_closed (W₀ := Wp V P) (W₁ := Wp V₁ P) (U := Up V P H) (b := P 0 ⟨-2, 1/2⟩) rfl rfl
    h.up_open isPreconnected_connectedComponentIn Ch.up_wp (same ▸ Ch.up_wp (V := V₁)) Qc Qp Q₀ Q₁ h.pol h₁.pol eQ
    (fun k => (Ch.up_sub k).2 (Or.inr h.eH)) h.far h₁.far h.near tQ tG hre c eψ mS m d p0 ha hg uQ ey
  refine ⟨s.sign * y, lt_of_le_of_ne (not_lt.1 key) fun k => y0 (by rw [← sgn_sgn s y, ← k, mul_zero]), ?_⟩
  rw [sgn_sgn, ← ey, eψ _ S]

end IGBlueprint.Lib.N11_4Tgn

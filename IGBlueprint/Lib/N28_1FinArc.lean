import IGBlueprint.Lib.N28_1FinTopo

/-! A simple path in the closed disk whose contacts with the circle have
their logarithms in one arc leaves the complementary arc on the boundary of
the component of zero. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N28_1Fin
open IGBlueprint IGBlueprint.Lib QuantumZipper.CA.Topo

/-- The logarithm along a simple path is a continuous function of the
point. -/
theorem arc_log {γ l : ℝ → ℂ} {d : ℝ} (hd : 0 < d) (hγ : ContinuousOn γ (Icc 0 d)) (hi : InjOn γ (Icc 0 d))
    (hl : ContinuousOn l (Icc 0 d)) (he : ∀ t ∈ Icc 0 d, Complex.exp (l t) = γ t) :
    ∃ L : ℂ → ℂ, ContinuousOn L (γ '' Icc 0 d) ∧ ∀ t ∈ Icc 0 d, L (γ t) = l t := by
  have hm : MapsTo (fun s : ℝ => d*s) (Icc 0 1) (Icc 0 d) := fun s hs =>
    ⟨mul_nonneg hd.le hs.1,by nlinarith [hs.2]⟩
  have himg : (fun s : ℝ => γ (d*s)) '' Icc 0 1 = γ '' Icc 0 d := by
    apply Subset.antisymm
    · rintro _ ⟨s,hs,rfl⟩; exact ⟨d*s,hm hs,rfl⟩
    · rintro _ ⟨t,ht,rfl⟩
      exact ⟨t/d,⟨div_nonneg ht.1 hd.le,(div_le_one hd).2 ht.2⟩,by simp only [mul_div_cancel₀ t hd.ne']⟩
  have h0 : ∀ z ∈ γ '' Icc 0 d, z ≠ 0 := by
    rintro _ ⟨t,ht,rfl⟩
    rw [←he t ht]
    exact Complex.exp_ne_zero _
  obtain ⟨L,hLc,hL⟩ := hasLogOn_of_arc (γ := fun s : ℝ => γ (d*s)) (g := id)
    (hγ.comp (continuous_const.mul continuous_id).continuousOn hm)
    (fun s hs t ht h => mul_left_cancel₀ hd.ne' (hi (hm hs) (hm ht) h)) continuousOn_id
    (by rw [himg]; exact h0)
  rw [himg] at hLc hL
  have hmem {t : ℝ} (ht : t ∈ Icc 0 d) : γ t ∈ γ '' Icc 0 d := mem_image_of_mem _ ht
  refine ⟨fun z => L z-(L (γ 0)-l 0),hLc.sub continuousOn_const,fun t ht => ?_⟩
  have hsub : Icc 0 t ⊆ Icc 0 d := Icc_subset_Icc_right ht.2
  have h := N23_1Fin.const_of_exp_eq_one (h := fun s => L (γ s)-l s) ht.1
    ((hLc.comp (hγ.mono hsub) fun s hs => hmem (hsub hs)).sub (hl.mono hsub)) (fun s hs => by
      rw [Complex.exp_sub,hL _ (hmem (hsub hs)),he s (hsub hs)]
      exact div_self (h0 _ (hmem (hsub hs))))
  linear_combination -h

theorem cis_eq_exp (θ : ℝ) : cis θ = Complex.exp (θ*Complex.I) := rfl

theorem cis_injOn {α β : ℝ} (h : β < α+2*π) : InjOn cis (Icc α β) := by
  intro x hx y hy hxy
  obtain ⟨n,hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 hxy
  have him := congrArg Complex.im hn
  simp only [Complex.mul_im,Complex.ofReal_re,Complex.I_im,mul_one,Complex.ofReal_im,Complex.I_re,mul_zero,
    add_zero,Complex.add_im,Complex.intCast_re,Complex.intCast_im,zero_mul,Complex.mul_re,Complex.re_ofNat,
    Complex.im_ofNat,sub_zero] at him
  have hpi := Real.pi_pos
  have h1 : (n : ℝ) < 1 := by by_contra! hn; nlinarith [hx.2,hy.1]
  have h2 : (-1 : ℝ) < n := by by_contra! hn; nlinarith [hx.1,hy.2]
  have h1' : n < 1 := by exact_mod_cast h1
  have h2' : -1 < n := by exact_mod_cast h2
  have : n = 0 := by omega
  rw [this] at him
  simpa using him

theorem cis_mem_circle (θ : ℝ) : cis θ ∈ circle := by
  rw [circle,mem_sphere_zero_iff_norm,cis_eq_exp,Complex.norm_exp_ofReal_mul_I]

/-- Every circle point is an angle in a prescribed half-open turn. -/
theorem exists_angle (α : ℝ) {p : ℂ} (hp : p ∈ circle) : ∃ θ ∈ Ico α (α+2*π), cis θ = p := by
  have hpi : (0 : ℝ) < 2*π := by positivity
  refine ⟨toIcoMod hpi α p.arg,toIcoMod_mem_Ico hpi α p.arg,?_⟩
  have h1 : cis p.arg = p := by
    have h := Complex.norm_mul_exp_arg_mul_I p
    rwa [mem_sphere_zero_iff_norm.1 hp,Complex.ofReal_one,one_mul] at h
  have h2 : toIcoMod hpi α p.arg = p.arg-toIcoDiv hpi α p.arg*(2*π) := by
    rw [toIcoMod,zsmul_eq_mul]
  rw [h2,cis_eq_exp]
  push_cast
  rw [sub_mul,Complex.exp_sub,show (toIcoDiv hpi α p.arg : ℂ)*(2*π)*Complex.I =
    (toIcoDiv hpi α p.arg : ℂ)*(2*π*Complex.I) by ring,Complex.exp_int_mul_two_pi_mul_I,div_one]
  exact h1

/-- The component of zero of the disk without a compact set is closed in the
disk without that set. -/
theorem mem_component_of_closure {K : Set ℂ} (hK : IsCompact K) {z : ℂ}
    (hz : z ∈ closure (connectedComponentIn (D \ K) 0)) (hzD : z ∈ D \ K) :
    z ∈ connectedComponentIn (D \ K) 0 := by
  have hO : IsOpen (D \ K) := isOpen_ball.sdiff hK.isClosed
  obtain ⟨q,hq1,hq2⟩ := mem_closure_iff.1 hz _ hO.connectedComponentIn (mem_connectedComponentIn hzD)
  rw [connectedComponentIn_eq hq2,←connectedComponentIn_eq hq1]
  exact mem_connectedComponentIn hzD

/-- **The free arc stays on the boundary.** -/
theorem free_arc_mem_closure {γ l : ℝ → ℂ} {d : ℝ} (hd : 0 < d) (hγ : ContinuousOn γ (Icc 0 d))
    (hi : InjOn γ (Icc 0 d)) (hl : ContinuousOn l (Icc 0 d)) (he : ∀ t ∈ Icc 0 d, Complex.exp (l t) = γ t)
    (hD : ∀ t ∈ Icc 0 d, γ t ∈ closure D) {α β : ℝ} (hαβ : α ≤ β)
    (hcon : ∀ t ∈ Icc 0 d, γ t ∈ circle → ∃ θ ∈ Icc α β, l t = θ*Complex.I) {θ₀ : ℝ}
    (hθ : θ₀ ∈ Ioo β (α+2*π)) : cis θ₀ ∈ closure (connectedComponentIn (D \ γ '' Icc 0 d) 0) := by
  obtain ⟨b,hb1,hb2⟩ := exists_between hθ.1
  have hαb : 0 < b-α := by linarith
  let K := γ '' Icc 0 d
  let A := K ∪ cis '' Icc α b
  have hcis : Continuous cis := by unfold cis; fun_prop
  have hK : IsCompact K := isCompact_Icc.image_of_continuousOn hγ
  have hI : IsCompact (cis '' Icc α b) := isCompact_Icc.image hcis
  have hA : IsCompact A := hK.union hI
  have hcisi : InjOn cis (Icc α b) := cis_injOn (by linarith [hθ.2])
  obtain ⟨L₁,hL₁c,hL₁⟩ := arc_log hd hγ hi hl he
  obtain ⟨L₂,hL₂c,hL₂⟩ := arc_log (γ := fun t => cis (α+t)) (l := fun t : ℝ => ((α+t : ℝ) : ℂ)*Complex.I) hαb
    (hcis.comp (continuous_const.add continuous_id)).continuousOn
    (fun x hx y hy h => add_left_cancel (hcisi (show α+x ∈ Icc α b from ⟨by linarith [hx.1],by linarith [hx.2]⟩)
      (show α+y ∈ Icc α b from ⟨by linarith [hy.1],by linarith [hy.2]⟩) h))
    (by fun_prop) (fun t _ => rfl)
  have himg : (fun t => cis (α+t)) '' Icc 0 (b-α) = cis '' Icc α b := by
    apply Subset.antisymm
    · rintro _ ⟨s,hs,rfl⟩; exact ⟨α+s,⟨by linarith [hs.1],by linarith [hs.2]⟩,rfl⟩
    · rintro _ ⟨t,ht,rfl⟩
      exact ⟨t-α,⟨by linarith [ht.1],by linarith [ht.2]⟩,by simp only [add_sub_cancel]⟩
  rw [himg] at hL₂c
  have hL₂' : ∀ θ ∈ Icc α b, L₂ (cis θ) = θ*Complex.I := by
    intro θ h
    have h1 := hL₂ (θ-α) ⟨by linarith [h.1],by linarith [h.2]⟩
    simp only [add_sub_cancel] at h1
    exact h1
  classical
  let L : ℂ → ℂ := fun z => if z ∈ K then L₁ z else L₂ z
  have hLK : EqOn L L₁ K := fun z hz => ite_eq_left hz
  have hLI : EqOn L L₂ (cis '' Icc α b) := by
    rintro _ ⟨θ,h,rfl⟩
    by_cases hzK : cis θ ∈ K
    · obtain ⟨t,ht,htz⟩ := hzK
      rw [←htz,hLK (mem_image_of_mem _ ht),hL₁ t ht,htz,hL₂' θ h]
      obtain ⟨θ',hθ',hlt⟩ := hcon t ht (htz ▸ cis_mem_circle θ)
      have h2 : cis θ' = cis θ := by rw [←htz,←he t ht,hlt]; rfl
      rw [hlt,hcisi ⟨hθ'.1,by linarith [hθ'.2]⟩ h h2]
    · exact ite_eq_right hzK
  have hLc : ContinuousOn L A := (hL₁c.congr hLK).union_of_isClosed (hL₂c.congr hLI) hK.isClosed hI.isClosed
  have hLe : ∀ z ∈ A, Complex.exp (L z) = z := by
    rintro z (⟨t,ht,rfl⟩ | ⟨θ,h,rfl⟩)
    · rw [hLK (mem_image_of_mem _ ht),hL₁ t ht,he t ht]
    · rw [hLI (mem_image_of_mem _ h),hL₂' θ h]
      rfl
  have hAn : ∀ z ∈ A, ‖z‖ < ‖(2 : ℂ)‖ := by
    have h2 : ‖(2 : ℂ)‖ = 2 := by simp
    rw [h2]
    rintro z (⟨t,ht,rfl⟩ | ⟨θ,h,rfl⟩)
    · have h1 := hD t ht
      rw [D,closure_ball _ one_ne_zero,mem_closedBall_zero_iff] at h1
      linarith
    · rw [mem_sphere_zero_iff_norm.1 (cis_mem_circle θ)]
      norm_num
  have hfar := unsep_of_log hA hLc hLe hAn
  let U := connectedComponentIn (D \ K) (0 : ℂ)
  let J := cis '' Ioo b (α+2*π)
  have hJK : ∀ z ∈ J, z ∉ K := by
    rintro _ ⟨θ,h,rfl⟩ ⟨t,ht,htz⟩
    obtain ⟨θ',hθ',hlt⟩ := hcon t ht (htz ▸ cis_mem_circle θ)
    have h2 : cis θ' = cis θ := by rw [←htz,←he t ht,hlt]; rfl
    have h3 := cis_injOn (α := α) (β := θ) h.2 ⟨hθ'.1,by linarith [hθ'.2,h.1]⟩ ⟨by linarith [h.1],le_rfl⟩ h2
    linarith [hθ'.2,h.1]
  have hO : IsOpen (D \ K) := isOpen_ball.sdiff hK.isClosed
  have h0A : (0 : ℂ) ∉ A := fun h => Complex.exp_ne_zero _ (hLe 0 h)
  have h0 : (0 : ℂ) ∈ D \ K := ⟨mem_ball_self one_pos,fun h => h0A (Or.inl h)⟩
  -- some free circle point is a boundary point
  have hsome : (J ∩ closure U).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    let V := connectedComponentIn Aᶜ (0 : ℂ)
    have hVA : V ⊆ Aᶜ := connectedComponentIn_subset _ _
    have hcov : V ⊆ U ∪ (closure U)ᶜ := by
      intro z hz
      by_cases hzU : z ∈ closure U
      · left
        have hzcl : z ∈ closure D := closure_mono (fun x hx => (connectedComponentIn_subset _ _ hx).1) hzU
        have hzA := hVA hz
        by_cases hzD : z ∈ D
        · exact mem_component_of_closure hK hzU ⟨hzD,fun h => hzA (Or.inl h)⟩
        · exfalso
          have hzc : z ∈ circle := by
            rw [D,closure_ball _ one_ne_zero,mem_closedBall_zero_iff] at hzcl
            exact mem_sphere_zero_iff_norm.2 (le_antisymm hzcl (not_lt.1 fun h => hzD (mem_ball_zero_iff.2 h)))
          obtain ⟨θ,h,rfl⟩ := exists_angle α hzc
          have hbθ : b < θ := by
            by_contra! hn
            exact hzA (Or.inr ⟨θ,⟨h.1,hn⟩,rfl⟩)
          have : cis θ ∈ J ∩ closure U := ⟨⟨θ,⟨hbθ,h.2⟩,rfl⟩,hzU⟩
          rw [hemp] at this
          exact this
      · exact Or.inr hzU
    have h0V : (0 : ℂ) ∈ V := mem_connectedComponentIn h0A
    obtain ⟨x,-,hx1,hx2⟩ := (isPreconnected_connectedComponentIn : IsPreconnected V) _ _ hO.connectedComponentIn
      isClosed_closure.isOpen_compl hcov ⟨0,h0V,mem_connectedComponentIn h0⟩ ⟨2,hfar,fun h => by
        have h1 := closure_mono (fun x hx => (connectedComponentIn_subset (D \ K) (0 : ℂ) hx).1) h
        rw [D,closure_ball _ one_ne_zero,mem_closedBall_zero_iff] at h1
        norm_num at h1⟩
    exact hx2 (subset_closure hx1)
  -- the boundary points are open in the free arc
  have hlocal : ∀ p ∈ J, p ∈ closure U → ∃ r > 0, ∀ p' ∈ circle, p' ∈ ball p r → p' ∈ closure U := by
    intro p hpJ hpU
    obtain ⟨r,hr,hrK⟩ := Metric.isOpen_iff.1 hK.isClosed.isOpen_compl p (hJK p hpJ)
    refine ⟨r,hr,fun p' hp' hp'r => ?_⟩
    obtain ⟨q,hq,hqU⟩ := mem_closure_iff.1 hpU _ isOpen_ball (mem_ball_self hr)
    have hqD := (connectedComponentIn_subset _ _ hqU).1
    have hS : IsPreconnected (ball p r ∩ D) := ((convex_ball p r).inter (convex_ball 0 1)).isPreconnected
    have hsub : ball p r ∩ D ⊆ U := by
      have h1 := hS.subset_connectedComponentIn (x := q) ⟨hq,hqD⟩ (F := D \ K) fun z hz => ⟨hz.2,hrK hz.1⟩
      rwa [←connectedComponentIn_eq hqU] at h1
    apply closure_mono hsub
    apply isOpen_ball.inter_closure
    refine ⟨hp'r,?_⟩
    rw [D,closure_ball _ one_ne_zero,mem_closedBall_zero_iff,mem_sphere_zero_iff_norm.1 hp']
  have hJc : IsPreconnected (Ioo b (α+2*π)) := isPreconnected_Ioo
  let P : Set ℝ := {θ | cis θ ∈ closure U}
  have hPc : IsClosed P := isClosed_closure.preimage hcis
  by_contra hn
  have hcov : Ioo b (α+2*π) ⊆ interior P ∪ Pᶜ := by
    intro θ h
    by_cases hP : cis θ ∈ closure U
    · left
      obtain ⟨r,hr,hrp⟩ := hlocal _ ⟨θ,h,rfl⟩ hP
      rw [mem_interior_iff_mem_nhds]
      filter_upwards [hcis.continuousAt.preimage_mem_nhds (ball_mem_nhds (cis θ) hr)] with x hx
      exact hrp _ (cis_mem_circle x) hx
    · exact Or.inr hP
  obtain ⟨_,⟨θ₁,h₁,rfl⟩,h₁U⟩ := hsome
  have h₁' : θ₁ ∈ interior P := by
    rcases hcov h₁ with h | h
    · exact h
    · exact (h h₁U).elim
  obtain ⟨x,-,hx1,hx2⟩ := hJc _ _ isOpen_interior hPc.isOpen_compl hcov ⟨θ₁,h₁,h₁'⟩ ⟨θ₀,⟨hb2,hθ.2⟩,hn⟩
  exact hx2 (interior_subset hx1)

end IGBlueprint.Lib.N28_1Fin

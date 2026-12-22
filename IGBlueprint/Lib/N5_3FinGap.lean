import IGBlueprint.Lib.N5_3FinOrder
import IGBlueprint.Lib.N6_6Compose
import IGBlueprint.Lib.PocketExist

/-! Points of a pocket on and off the pasted curve, and the pockets of its branch. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
namespace IGBlueprint.Lib.N5_3Fin
open IGBlueprint N6_6Region

variable {σ : Side} {c y : Curve} {p q : Pocket}

theorem zero_half : pt 0 ∈ closure half := N6_6.pt_zero_mem_closure_half


theorem half_cases {z : Sph} (hz : z ∈ closure half) :
    z ∈ half ∨ z = pole ∨ ∃ x : ℝ, z = realPt x := by
  rcases closed_half_cases hz with h|⟨w,hw,rfl⟩
  · exact Or.inr (Or.inl h)
  rcases hw.lt_or_eq with h|h
  · exact Or.inl (N4_5.pt_mem_half h)
  · exact Or.inr (Or.inr ⟨w.re,congrArg pt (Complex.ext (by simp) (by simp [← h]))⟩)

/-- Every point off a good chord is in a pocket. -/
theorem exists_pocket_at (hc : Good c) {z : Sph} (hz : z ∈ half \ c.trace) :
    ∃ p : Pocket, p.ofChord c ∧ z ∈ onSphere p.dom := by
  obtain ⟨⟨w,hw,rfl⟩,hn⟩ := hz
  have hA : w ∈ IGBlueprint.H \ c.finiteTrace := ⟨hw,hn⟩
  obtain ⟨x,hx,hnear⟩ := N4_5D.first_contact hc.1 hc.2.2.1 hc.2.2.2 hA
  obtain ⟨p,hp⟩ := N6_6Pocket.exists_ispec hc.1 hc.2.1 hc.2.2.1 hc.2.2.2 hx
  refine ⟨p,hp.1,?_⟩
  have hxp : realPt x ∈ closure (onSphere p.dom) := base_closure hp.1 hp.2.1
  obtain ⟨U,ho,hu,hsub⟩ := half_near (dom_region hp.1).1 (dom_closed hp.1) hx hxp
    ((dom_in hp.1).trans sdiff_subset)
  have hU : pt ⁻¹' U ∈ 𝓝 (x:ℂ) := (ho.preimage OnePoint.continuous_coe).mem_nhds hu
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨v,hv,hvi,hvc⟩ := hnear r hr
  obtain ⟨v',hv',e⟩ := hsub ⟨hball hv,N4_5.pt_mem_half hvi⟩
  have e' : v' = v := OnePoint.coe_injective e
  subst e'
  obtain ⟨w₀,hw₀,hd⟩ := hp.1.2.2.2.1
  change v' ∈ points p.dom at hv'
  rw [hd] at hv'
  have h1 := connectedComponentIn_eq hv'
  have h2 := connectedComponentIn_eq hvc
  refine ⟨w,?_,rfl⟩
  change w ∈ points p.dom
  rw [hd,h1,← h2]
  exact mem_connectedComponentIn hA

theorem branch_run (h : Pasted c y σ) (hp : p.ofChord c) (hs : p.side = σ) :
    p.chart '' (p.branch y).trace = y.run '' Icc (clk y p.entry) (clk y p.exit) := by
  rw [(N6_6Branch.branch_geometry hp h.2.1 (h.2.2.2.1 p hp hs)).2.2.2.2,between_trace h hp hs]

/-- Off its branch the closed pocket does not meet the pasted curve. -/
theorem avoid_closed (hc : Good c) (h : Pasted c y σ) (hp : p.ofChord c) (hs : p.side = σ)
    {z : Sph} (hz : z ∈ closure half) (hn : z ∉ (p.branch y).trace) : p.chart z ∉ y.trace := by
  have hy := good_pasted h
  have hf := h.2.2.2.1 p hp hs
  have hl := pasted_local hp hc.1 (hs ▸ h)
  have hb := branch_good h hp hs
  intro hm
  rcases half_cases hz with h1|rfl|⟨x,rfl⟩
  · refine N6_6Compose.chart_avoids hp h.2.1 hf hl hz hn (Or.inl ?_) hm
    rw [← N9_8.image_half hp]; exact mem_image_of_mem _ h1
  · exact hn (hb.2.2.1 ▸ N9_8.run_mem_trace _ 1)
  · rcases lt_trichotomy (p.side.sign * x) 0 with hx|hx|hx
    · have hx' : x ∈ p.side.opp.ray := by
        change 0 < p.side.opp.sign * x; rw [N6_6.opp_sign]; linarith
      have hmem : p.chart (realPt x) ∈ (p.arc c).openTrace := by
        rw [← hp.2.2.2.2.2.2.2.1]; exact mem_image_of_mem _ ⟨x,hx',rfl⟩
      change _ ∈ (c.part p.first p.last).openTrace at hmem
      rw [N4_5B.openTrace_part hc.1 hp.1 hp.2.1 hp.2.2.1] at hmem
      obtain ⟨u,hu,e⟩ := hmem
      have hd := sub_pos.2 hp.2.1
      have ht : p.first+(p.last-p.first)*u ∈ Ioo p.first p.last :=
        ⟨lt_add_of_pos_right _ (mul_pos hd hu.1),by nlinarith [mul_lt_mul_of_pos_left hu.2 hd]⟩
      obtain ⟨v,hv,ev⟩ := hm
      have hv' := visit_pocket hc h hp hs ht hv (e.trans ev.symm)
      have hmem' : p.chart (realPt x) ∈ p.chart '' (p.branch y).trace := by
        rw [branch_run h hp hs,← ev]; exact mem_image_of_mem _ hv'
      obtain ⟨w,hw,he⟩ := hmem'
      exact hn (chart_inj hp (hb.2.2.2 hw) hz he ▸ hw)
    · have h0 : x = 0 := (mul_eq_zero.1 hx).resolve_left (N6_6Pocket.sign_ne_zero _)
      subst h0
      refine hn ?_
      rw [show realPt 0 = pt 0 by simp [realPt],← hb.2.1]
      exact N9_8.run_mem_trace _ 0
    · exact N6_6Compose.chart_avoids hp h.2.1 hf hl hz hn (Or.inr (mem_image_of_mem _ ⟨x,hx,rfl⟩)) hm

/-- Times on the branch and on the pasted curve increase together. -/
theorem branch_clock (h : Pasted c y σ) (hp : p.ofChord c) (hs : p.side = σ)
    {u₁ u₂ v₁ v₂ : ℝ} (hu₁ : u₁ ∈ unitInterval) (hu₂ : u₂ ∈ unitInterval)
    (hv₁ : v₁ ∈ unitInterval) (hv₂ : v₂ ∈ unitInterval)
    (e₁ : p.chart ((p.branch y).run u₁) = y.run v₁) (e₂ : p.chart ((p.branch y).run u₂) = y.run v₂)
    (hlt : u₁ < u₂) : v₁ < v₂ := by
  have hy := good_pasted h
  obtain ⟨⟨h1,h2,hle⟩,hsub⟩ := h.2.2.2.1 p hp hs
  obtain ⟨i1,r1⟩ := N17_2Step.firstTime_spec h1
  obtain ⟨i2,r2⟩ := N17_2Step.firstTime_spec h2
  have hb := branch_good h hp hs
  set A := clk y p.entry
  set B := clk y p.exit
  have hAB : A < B := by
    refine hle.lt_of_ne fun e => ?_
    have h3 : p.entry = p.exit := by rw [← r1,← r2]; exact congrArg y.run e
    exact OnePoint.coe_ne_infty _ (chart_inj hp zero_half N17_2Chart.pole_mem h3)
  have hsub' : (y.between p.entry p.exit).trace ⊆ closure (onSphere p.dom) := hsub
  have htr : ∀ u : unitInterval, N4_5B.partP y A B u ∈ closure (onSphere p.dom) := fun u => by
    refine hsub' ?_
    rw [between_trace h hp hs]
    refine ⟨A+(B-A)*u,⟨?_,?_⟩,rfl⟩ <;> nlinarith [u.2.1,u.2.2]
  have hbr : p.branch y = Curve.ofRaw (N17_2Chart.comp (InverseOn p.chart (closure half))
      (N4_5B.partP y A B) (N6_6Branch.inverse_continuous hp) htr) := by
    unfold Pocket.branch Curve.between
    rw [N4_5B.part_eq]
    exact N17_2Chart.map_ofRaw isClosed_closure.isCompact htr (N6_6Branch.inverse_continuous hp)
  set r := N17_2Chart.comp (InverseOn p.chart (closure half))
      (N4_5B.partP y A B) (N6_6Branch.inverse_continuous hp) htr with hr
  have hri : Function.Injective r := by
    intro s t hst
    refine N4_5B.partP_inj hy.1 i1.1 hAB i2.2 ?_
    have hst' : InverseOn p.chart (closure half) (N4_5B.partP y A B s) =
      InverseOn p.chart (closure half) (N4_5B.partP y A B t) := hst
    rw [← (inverse_mem hp (htr s)).2,hst',(inverse_mem hp (htr t)).2]
  have key {u v : ℝ} (hu : u ∈ unitInterval) (hv : v ∈ unitInterval)
      (he : p.chart ((p.branch y).run u) = y.run v) :
      ∃ s : unitInterval, A+(B-A)*s = v ∧ (N4_3Rep.Phi r s : ℝ) = u := by
    have hm : y.run v ∈ y.run '' Icc A B := by
      rw [← branch_run h hp hs,← he]
      exact mem_image_of_mem _ (N9_8.run_mem_trace _ _)
    obtain ⟨v',hv',e⟩ := hm
    have e' : v' = v := hy.1 ⟨i1.1.trans hv'.1,hv'.2.trans i2.2⟩ hv e
    subst e'
    have hd := sub_pos.2 hAB
    refine ⟨⟨(v'-A)/(B-A),div_nonneg (sub_nonneg.2 hv'.1) hd.le,
      (div_le_one hd).2 (sub_le_sub_right hv'.2 _)⟩,by field_simp; ring,?_⟩
    refine hb.1 (N4_3Rep.Phi r _).2 hu ?_
    have e2 := N4_5B.run_Phi hri ⟨(v'-A)/(B-A),div_nonneg (sub_nonneg.2 hv'.1) hd.le,
      (div_le_one hd).2 (sub_le_sub_right hv'.2 _)⟩
    rw [← hbr] at e2
    rw [e2]
    change InverseOn p.chart (closure half) (y.run (A+(B-A)*((v'-A)/(B-A)))) = _
    rw [show A+(B-A)*((v'-A)/(B-A)) = v' by field_simp; ring,← he]
    exact N6_6Branch.inverse_at hp (hb.2.2.2 (N9_8.run_mem_trace _ _))
  obtain ⟨s₁,q₁,w₁⟩ := key hu₁ hv₁ e₁
  obtain ⟨s₂,q₂,w₂⟩ := key hu₂ hv₂ e₂
  have hs' : s₁ < s₂ := by
    by_contra hn
    have := N4_3Rep.Phi_mono r (not_lt.1 hn)
    have : (N4_3Rep.Phi r s₂ : ℝ) ≤ N4_3Rep.Phi r s₁ := this
    rw [w₁,w₂] at this
    exact hlt.not_ge this
  rw [← q₁,← q₂]
  have : (s₁:ℝ) < s₂ := hs'
  linarith [mul_lt_mul_of_pos_left this (sub_pos.2 hAB)]

/-- The open holder arc of a pocket does not touch the shore of that pocket. -/
theorem arc_off_shore (hc : Good c) (hp : p.ofChord c) {x : ℝ} (hx : x ∈ p.side.opp.ray) :
    p.chart (realPt x) ∈ c.trace ∧ p.chart (realPt x) ∉ shore p.side := by
  have hmem : p.chart (realPt x) ∈ (p.arc c).openTrace := by
    rw [← hp.2.2.2.2.2.2.2.1]; exact mem_image_of_mem _ ⟨x,hx,rfl⟩
  change _ ∈ (c.part p.first p.last).openTrace at hmem
  rw [N4_5B.openTrace_part hc.1 hp.1 hp.2.1 hp.2.2.1] at hmem
  obtain ⟨u,hu,e⟩ := hmem
  have hd := sub_pos.2 hp.2.1
  have ht : p.first+(p.last-p.first)*u ∈ Ioo p.first p.last :=
    ⟨lt_add_of_pos_right _ (mul_pos hd hu.1),by nlinarith [mul_lt_mul_of_pos_left hu.2 hd]⟩
  rw [← e]
  exact ⟨N9_8.run_mem_trace _ _,fun h => disjoint_left.1 (gap_left hc hp rfl) ht
    ⟨⟨hp.1.trans ht.1.le,ht.2.le.trans hp.2.2.1⟩,h⟩⟩

end IGBlueprint.Lib.N5_3Fin

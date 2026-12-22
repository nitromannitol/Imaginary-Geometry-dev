import IGBlueprint.Lib.N13_1FinChr
import IGBlueprint.Lib.N13_1FinRevExt

/-!
# Node 13.2: boundary values of a transition

`cluster`: a map of the half-plane which becomes convergent after a chart with finite fibers converges at
the boundary. `trans_lim`: the transition from one chart to another has limits at the boundary.
`slit_fib`: the chart of the half-plane slit by a simple arc has finite fibers.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N13_2Fin

open IGBlueprint IGBlueprint.Lib.N13_1Fin
open IGBlueprint.Lib.N17_2Chart (mem_half aff aff_pt pole_mem pt_zero_mem)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

/-! ### Connected neighbourhoods in the half-plane -/

theorem conn_pt {z : ℂ} {S : Set Sph} (hS : S ∈ 𝓝[half] (pt z)) :
    ∃ C ∈ 𝓝[half] (pt z), IsPreconnected C ∧ C ⊆ S ∧ C ⊆ half := by
  obtain ⟨U, hU, hzU, hUS⟩ := mem_nhdsWithin.1 hS
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 (hU.preimage OnePoint.continuous_coe) z hzU
  have ho : IsOpen (pt '' ball z ε) := OnePoint.isOpenMap_coe _ isOpen_ball
  refine ⟨pt '' ball z ε ∩ half, mem_nhdsWithin.2 ⟨_, ho, ⟨z, mem_ball_self hε, rfl⟩, Subset.rfl⟩, ?_, ?_,
    inter_subset_right⟩
  · have heq : pt '' ball z ε ∩ half = pt '' (ball z ε ∩ H) :=
      (Set.image_inter (show Function.Injective pt from OnePoint.coe_injective)).symm
    rw [heq]
    exact ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected.image pt
      OnePoint.continuous_coe.continuousOn
  · rintro _ ⟨⟨w, hw, rfl⟩, hh⟩
    exact hUS ⟨hb hw, hh⟩

theorem exch_tend {p : Sph} : Tendsto exchange (𝓝[half] p) (𝓝[half] (exchange p)) :=
  tendsto_nhdsWithin_iff.2 ⟨(N17_2Rev.continuous_exchange.tendsto p).mono_left nhdsWithin_le_nhds, by
    filter_upwards [self_mem_nhdsWithin] with q hq using N17_2Raw.mapsTo_exchange_half hq⟩

theorem conn_nhds (w : Sph) {S : Set Sph} (hS : S ∈ 𝓝[half] w) :
    ∃ C ∈ 𝓝[half] w, IsPreconnected C ∧ C ⊆ S ∧ C ⊆ half := by
  induction w using OnePoint.rec with
  | coe z => exact conn_pt hS
  | infty =>
    have h1 := exch_tend (p := pt 0)
    rw [N17_2Ends.exchange_pt_zero] at h1
    obtain ⟨C, hC, hc, hs, hh⟩ := conn_pt (z := 0) (h1 hS)
    have h2 := exch_tend (p := pole)
    rw [N17_2Ends.exchange_pole] at h2
    have e : exchange '' C = exchange ⁻¹' C :=
      congrFun (Function.Involutive.image_eq_preimage_symm (f := exchange) N3_2.exchange_exchange) C
    refine ⟨exchange '' C, ?_, hc.image _ N17_2Rev.continuous_exchange.continuousOn, ?_, ?_⟩
    · rw [e]; exact h2 hC
    · rintro _ ⟨p, hp, rfl⟩
      exact hs hp
    · rintro _ ⟨p, hp, rfl⟩
      exact N17_2Raw.mapsTo_exchange_half (hh hp)

/-! ### Cluster sets -/

/-- **Convergence after a map with finite fibers.** -/
theorem cluster {g φ : SphereMap} {N : Set Sph} {w p : Sph} (hw : w ∈ closure half) (hN : N ∈ 𝓝[half] w)
    (hg : ContinuousOn g (half ∩ N)) (hgm : MapsTo g (half ∩ N) (closure half))
    (hφ : ContinuousOn φ (closure half)) (ht : Tendsto (φ ∘ g) (𝓝[half] w) (𝓝 p))
    (hf : {x ∈ closure half | φ x = p}.Finite) :
    ∃ x ∈ closure half, φ x = p ∧ Tendsto g (𝓝[half] w) (𝓝 x) := by
  have hne : (𝓝[half] w).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hw
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hNh : half ∩ N ∈ 𝓝[half] w := inter_mem self_mem_nhdsWithin hN
  set Γ := map g (𝓝[half] w) with hΓ
  have hΓK : Γ ≤ 𝓟 (closure half) := by
    rw [le_principal_iff, hΓ, mem_map]
    filter_upwards [hNh] with z hz using hgm hz
  have ht' : Tendsto φ Γ (𝓝 p) := by rw [hΓ, tendsto_map'_iff]; exact ht
  -- every cluster point lies in the fiber
  have hcl : ∀ x ∈ closure half, ∀ Λ : Filter Sph, Λ ≤ Γ → ClusterPt x Λ → φ x = p := by
    intro x hx Λ hΛ hc
    have h1 : (𝓝[closure half] x ⊓ Λ).NeBot := by
      refine NeBot.mono hc ?_
      unfold nhdsWithin
      rw [inf_assoc]
      exact le_inf inf_le_left (le_inf (inf_le_right.trans (hΛ.trans hΓK)) inf_le_right)
    have h2 : Tendsto φ (𝓝[closure half] x ⊓ Λ) (𝓝 (φ x)) := (hφ x hx).mono_left inf_le_left
    have h3 : Tendsto φ (𝓝[closure half] x ⊓ Λ) (𝓝 p) := ht'.mono_left (inf_le_right.trans hΛ)
    exact tendsto_nhds_unique h2 h3
  obtain ⟨x, hx, hxc⟩ := hK hΓK
  have hxp := hcl x hx Γ le_rfl hxc
  refine ⟨x, hx, hxp, ?_⟩
  intro V hV
  -- separate the point from the rest of the fiber
  have hf' : ({x' ∈ closure half | φ x' = p} \ {x}).Finite := hf.subset sdiff_subset
  obtain ⟨O₁, O₂, o1, o2, m1', m2, hd⟩ := SeparatedNhds.of_isCompact_isCompact
    (isCompact_singleton (x := x)) hf'.isCompact (disjoint_singleton_left.2 fun h => h.2 rfl)
  have m1 : x ∈ O₁ := m1' rfl
  have hO1 : O₁ ∩ interior V ∈ 𝓝 x :=
    inter_mem (o1.mem_nhds m1) (interior_mem_nhds.2 hV)
  set O₃ := O₁ ∩ interior V
  have o3 : IsOpen O₃ := o1.inter isOpen_interior
  have hev : O₃ ∪ O₂ ∈ Γ := by
    by_contra hn
    have h1 : (Γ ⊓ 𝓟 (O₃ ∪ O₂)ᶜ).NeBot := ⟨fun h => hn (mem_iff_inf_principal_compl.2 h)⟩
    have hKc : IsCompact (closure half ∩ (O₃ ∪ O₂)ᶜ) := hK.inter_right (o3.union o2).isClosed_compl
    obtain ⟨y, hy, hyc⟩ := hKc (f := Γ ⊓ 𝓟 (O₃ ∪ O₂)ᶜ) (by
      rw [← inf_principal]
      exact inf_le_inf_right _ hΓK)
    have h2 := hcl y hy.1 _ inf_le_left hyc
    by_cases e : y = x
    · exact hy.2 (.inl (e ▸ ⟨m1, mem_interior_iff_mem_nhds.2 hV⟩))
    · exact hy.2 (.inr (m2 ⟨⟨hy.1, h2⟩, e⟩))
  obtain ⟨C, hC, hcon, hCs, hCh⟩ := conn_nhds w (inter_mem hN (mem_map.1 hev))
  have hgC : IsPreconnected (g '' C) := hcon.image g (hg.mono fun z hz => ⟨hCh hz, (hCs hz).1⟩)
  have hsub : g '' C ⊆ O₃ := by
    refine hgC.subset_left_of_subset_union o3 o2 (hd.mono_left inter_subset_left) ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      exact (hCs hz).2
    · have h1 : g '' C ∈ Γ := image_mem_map hC
      obtain ⟨y, hy1, hy2⟩ := (clusterPt_iff_nonempty.1 hxc) hO1 h1
      exact ⟨y, hy2, hy1⟩
  show g ⁻¹' V ∈ 𝓝[half] w
  filter_upwards [hC] with z hz
  exact (interior_subset : interior V ⊆ V) (hsub ⟨z, hz, rfl⟩).2

/-! ### Transitions -/

/-- The transition from the chart `g` to the chart `f`. -/
def trn (f g : SphereMap) : SphereMap := fun z => InverseOn f half (g z)

theorem trn_spec {f g : SphereMap} {z : Sph} (h : g z ∈ f '' half) :
    trn f g z ∈ half ∧ f (trn f g z) = g z :=
  Classical.epsilon_spec (p := fun x => x ∈ half ∧ f x = g z) h

theorem trn_eq {f g : SphereMap} (hf : InjOn f half) {z x : Sph} (hx : x ∈ half) (h : f x = g z) :
    trn f g z = x := by
  have h1 := trn_spec (f := f) (g := g) (z := z) ⟨x, hx, h⟩
  exact hf h1.1 hx (h1.2.trans h.symm)

/-- The inverse of a chart in the plane. -/
theorem sem_inv {f : SphereMap} (hf : Fine f) : ∃ I : ℂ → ℂ, DifferentiableOn ℂ I {w | pt w ∈ f '' half} ∧
    ∀ z ∈ H, I (localCoord f z) = z := by
  have hU : pole ∉ f '' half := by
    rintro ⟨p, hp, e⟩
    exact pole_half (e ▸ hf.up hp)
  have hc := cc_conformal hU hf.cht
  have hi := InteractingSLE.isConformalBijection_invFunOn QuantumZipper.isOpen_H hc
  refine ⟨_, hi.1, fun z hz => ?_⟩
  exact hc.2.injOn (Function.invFunOn_mem ⟨z, hz, rfl⟩) hz (Function.invFunOn_eq ⟨z, hz, rfl⟩)

theorem trn_pt {f g : SphereMap} (hf : Fine f) (hg : Fine g) {I : ℂ → ℂ}
    (hI : ∀ z ∈ H, I (localCoord f z) = z) {z : ℂ} (hz : z ∈ H) (h : g (pt z) ∈ f '' half) :
    trn f g (pt z) = pt (I (localCoord g z)) := by
  obtain ⟨_, ⟨w, hw, rfl⟩, e⟩ := h
  have h1 : localCoord f w = localCoord g z := by
    rw [hf.pt_eq hw, hg.pt_eq hz] at e
    exact OnePoint.coe_injective e
  rw [← h1, hI w hw]
  exact trn_eq hf.injh ⟨w, hw, rfl⟩ e

theorem trn_diff {f g : SphereMap} (hf : Fine f) (hg : Fine g) {D : Set ℂ} (hD : D ⊆ H)
    (h : ∀ z ∈ D, g (pt z) ∈ f '' half) : DifferentiableOn ℂ (localCoord (trn f g)) D := by
  obtain ⟨I, h1, h2⟩ := sem_inv hf
  refine (h1.comp (hg.diff.mono hD) fun z hz => ?_).congr fun z hz => ?_
  · show pt (localCoord g z) ∈ f '' half
    rw [← hg.pt_eq (hD hz)]
    exact h z hz
  · show value (trn f g (pt z)) = _
    rw [trn_pt hf hg h2 (hD hz) (h z hz)]
    rfl

theorem trn_cont {f g : SphereMap} (hf : Fine f) (hg : Fine g) {N : Set Sph}
    (h : ∀ z ∈ half ∩ N, g z ∈ f '' half) : ContinuousOn (trn f g) (half ∩ N) := by
  have h1 := (trn_diff hf hg (D := {z | z ∈ H ∧ pt z ∈ N}) (fun z hz => hz.1)
    fun z hz => h _ ⟨⟨z, hz.1, rfl⟩, hz.2⟩).continuousOn
  rintro _ ⟨⟨z, hz, rfl⟩, hzN⟩
  have h2 := h1 z ⟨hz, hzN⟩
  have h3 : 𝓝[half ∩ N] (pt z) = map pt (𝓝[{z | z ∈ H ∧ pt z ∈ N}] z) := by
    have e : 𝓝 (pt z) = map pt (𝓝 z) := OnePoint.nhds_coe_eq z
    have hs : half ∩ N = pt '' {z | z ∈ H ∧ pt z ∈ N} := by
      ext p; constructor
      · rintro ⟨⟨w, hw, rfl⟩, hwN⟩
        exact ⟨w, ⟨hw, hwN⟩, rfl⟩
      · rintro ⟨w, hw, rfl⟩
        exact ⟨⟨w, hw.1, rfl⟩, hw.2⟩
    unfold nhdsWithin
    rw [e, hs, Filter.map_inf (show Function.Injective pt from OnePoint.coe_injective), map_principal]
  have h4 : ∀ w ∈ {z | z ∈ H ∧ pt z ∈ N}, trn f g (pt w) = pt (localCoord (trn f g) w) := by
    intro w hw
    obtain ⟨⟨y, -, e⟩, -⟩ := trn_spec (h (pt w) ⟨⟨w, hw.1, rfl⟩, hw.2⟩)
    show _ = pt (value (trn f g (pt w)))
    rw [← e]; rfl
  show Tendsto (trn f g) _ _
  rw [h3, tendsto_map'_iff, h4 z ⟨hz, hzN⟩]
  refine ((OnePoint.continuous_coe.tendsto _).comp h2).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw using (h4 w hw).symm

/-- **Limits of a transition.** -/
theorem trans_lim {f g : SphereMap} (hf : Fine f) (hg : Fine g)
    (hfib : ∀ p, {x ∈ closure half | f x = p}.Finite) {w : Sph} (hw : w ∈ closure half) {N : Set Sph}
    (hN : N ∈ 𝓝[half] w) (h : ∀ z ∈ half ∩ N, g z ∈ f '' half) :
    ∃ x ∈ closure half, f x = g w ∧ Tendsto (trn f g) (𝓝[half] w) (𝓝 x) := by
  refine cluster hw hN (trn_cont hf hg h) (fun z hz => subset_closure (trn_spec (h z hz)).1) hf.cont ?_
    (hfib _)
  refine ((hg.cont w hw).mono subset_closure).congr' ?_
  filter_upwards [hN, self_mem_nhdsWithin] with z hz hz'
  exact (trn_spec (h z ⟨hz', hz⟩)).2.symm

/-! ### Fibers of a slit chart -/

theorem ext_fib {γ : ℝ → ℂ} {F : ℂ → ℂ} {A B : ℝ} (h : Ext γ F A B) (c : ℂ) :
    {z : ℂ | 0 ≤ z.im ∧ F z = c}.Finite := by
  have s1 : {z : ℂ | z ∈ H ∧ F z = c}.Subsingleton := fun z hz w hw =>
    h.bij.injOn hz.1 hw.1 (hz.2.trans hw.2.symm)
  have s2 : {x : ℝ | x ∈ Icc A 0 ∧ F x = c}.Subsingleton := fun x hx y hy =>
    h.injL hx.1 hy.1 (hx.2.trans hy.2.symm)
  have s3 : {x : ℝ | x ∈ Icc 0 B ∧ F x = c}.Subsingleton := fun x hx y hy =>
    h.injR hx.1 hy.1 (hx.2.trans hy.2.symm)
  have s4 : {x : ℝ | (x < A ∨ B < x) ∧ F x = c}.Subsingleton := by
    rintro x ⟨hx, e⟩ y ⟨-, e'⟩
    have h1 : (F x).im = 0 ∧ F x ≠ 0 := by
      rcases hx with hx | hx
      · obtain ⟨h1, h2⟩ := h.low x hx
        exact ⟨h1, fun h3 => by rw [h3] at h2; exact lt_irrefl _ h2⟩
      · obtain ⟨h1, h2⟩ := h.high x hx
        exact ⟨h1, fun h3 => by rw [h3] at h2; exact lt_irrefl _ h2⟩
    exact h.injO (F x) h1.1 h1.2 x y rfl (e'.trans e.symm)
  have hfin := s1.finite.union ((s2.finite.image fun x : ℝ => (x : ℂ)).union
    ((s3.finite.image fun x : ℝ => (x : ℂ)).union (s4.finite.image fun x : ℝ => (x : ℂ))))
  refine hfin.subset ?_
  rintro z ⟨hz, e⟩
  rcases hz.eq_or_lt with h0 | h0
  · have ez : ((z.re : ℝ) : ℂ) = z := Complex.ext (by simp) (by simp [← h0])
    right
    by_cases h1 : z.re < A ∨ B < z.re
    · exact .inr (.inr ⟨z.re, ⟨h1, by rw [ez]; exact e⟩, ez⟩)
    · rw [not_or, not_lt, not_lt] at h1
      rcases le_total z.re 0 with h2 | h2
      · exact .inl ⟨z.re, ⟨⟨h1.1, h2⟩, by rw [ez]; exact e⟩, ez⟩
      · exact .inr (.inl ⟨z.re, ⟨⟨h2, h1.2⟩, by rw [ez]; exact e⟩, ez⟩)
  · exact .inl ⟨h0, e⟩

/-- **A slit chart has finite fibers.** -/
theorem slit_fib {a : Curve} (ha : Stub a) {h : SphereMap} {r : Side → ℝ → ℝ} (hs : Slit a h r) (p : Sph) :
    {x ∈ closure half | h x = p}.Finite := by
  set γ : ℝ → ℂ := fun u => value (a.run u) with hγ
  have hc : ContinuousOn γ (Icc 0 1) := by
    intro u hu
    have h1 : Tendsto a.run (𝓝[Icc 0 1] u) (𝓝 (pt (γ u))) := by
      rw [ha.pt_val hu]
      exact ((N17_2Window.continuous_run a).tendsto u).mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun v => pt (γ v)) (𝓝[Icc 0 1] u) (𝓝 (pt (γ u))) :=
      h1.congr' (by filter_upwards [self_mem_nhdsWithin] with v hv using (ha.pt_val hv).symm)
    exact OnePoint.isOpenEmbedding_coe.isInducing.tendsto_nhds_iff.2 h2
  have hi : InjOn γ (Icc 0 1) := fun u hu v hv e => by
    refine ha.simple hu hv ?_
    rw [← ha.pt_val hu, ← ha.pt_val hv]
    exact congrArg pt e
  have h0 : γ 0 = 0 := by
    show value a.start = 0
    rw [ha.start]; rfl
  have hH : ∀ u ∈ Ioc (0 : ℝ) 1, γ u ∈ H := fun u hu => by
    have := ha.sub ⟨u, hu, rfl⟩
    rw [← ha.pt_val ⟨hu.1.le, hu.2⟩] at this
    exact mem_half.1 this
  obtain ⟨F, A, B, hF⟩ := exists_ext hc hi h0 hH
  set f := atInfinity F with hf
  have hcont : ContinuousOn f (closure half) := lift_cont hF.cont hF.inf
  have hbij : BijOn f half (half \ a.trace) := by
    rw [ha.diff_eq]
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨F z, hF.bij.mapsTo hz, rfl⟩
    · rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ e
      exact congrArg pt (hF.bij.injOn hz hw (pt_injective e))
    · rintro _ ⟨w, hw, rfl⟩
      obtain ⟨z, hz, e⟩ := hF.bij.surjOn hw
      exact ⟨pt z, ⟨z, hz, rfl⟩, congrArg pt e⟩
  have hreg : IsRegion (half \ a.trace) := by
    refine ⟨N1_1.isOpen_half.sdiff (Stub.closed a), ?_⟩
    rw [← hbij.image_eq]
    exact N1_2.isRegion_half.2.image f (hcont.mono subset_closure)
  have hch : ChordChart f (half \ a.trace) a.finish pole := by
    refine ⟨⟨⟨N1_2.isRegion_half, hreg, hbij, hcont.mono subset_closure, ?_⟩, hcont⟩, ?_, rfl⟩
    · intro z hz _
      replace hz : z ∈ H := mem_half.1 hz
      exact (hF.diff z hz).differentiableAt (N1_1.isOpen_H.mem_nhds hz)
    · show pt (F 0) = a.finish
      rw [hF.tip]
      exact ha.pt_val ⟨zero_le_one, le_rfl⟩
  obtain ⟨α, hα, he⟩ := hs.unique ha hch
  have e1 : ∀ x : Sph, aff α 0 (aff α⁻¹ 0 x) = x := fun x => by
    have := congrFun (aff_inv' (a := α) hα.ne') x
    exact this
  have hsub : {x ∈ closure half | h x = p} ⊆ aff α 0 '' {x ∈ closure half | f x = p} := by
    rintro x ⟨hx, hxp⟩
    have h1 := N17_2Chart.mapsTo_aff (inv_pos.2 hα) 0 hx
    refine ⟨aff α⁻¹ 0 x, ⟨h1, ?_⟩, e1 x⟩
    rw [he h1, Function.comp_apply, e1, hxp]
  refine Finite.subset (Finite.image _ ?_) hsub
  induction p using OnePoint.rec with
  | infty =>
    refine (finite_singleton pole).subset ?_
    rintro x ⟨hx, e⟩
    rcases N1_1.mem_cl_cases hx with h1 | ⟨z, hz, rfl⟩
    · exact h1
    · exact absurd e (OnePoint.coe_ne_infty _)
  | coe c =>
    refine ((ext_fib hF c).image pt).subset ?_
    rintro x ⟨hx, e⟩
    rcases N1_1.mem_cl_cases hx with rfl | ⟨z, hz, rfl⟩
    · exact absurd e (OnePoint.infty_ne_coe _)
    · exact ⟨z, ⟨hz, OnePoint.coe_injective e⟩, rfl⟩

end IGBlueprint.Lib.N13_2Fin

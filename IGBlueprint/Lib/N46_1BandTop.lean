import IGBlueprint.Lenses
import IGBlueprint.RegularPair
import IGBlueprint.SectorGaps
import IGBlueprint.Walk
import IGBlueprint.Lib.N3_2
import IGBlueprint.Lib.N29_5Jordan
import IGBlueprint.Lib.N29_5Diamond
import IGBlueprint.Lib.N30_2Trace
import IGBlueprint.Lib.N34_3_LensShift

/-! # The topological pieces of the band order of node 46.1 -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open LQGMetric.JordanMap (IsJordanCurve)

namespace IGBlueprint.Lib.N46_1

open IGBlueprint

/-- A Jordan curve on the sphere. -/
def IsLoop (C : Set Sph) : Prop :=
  ∃ f : ℂ → Sph, ContinuousOn f (Metric.sphere 0 1) ∧ InjOn f (Metric.sphere 0 1) ∧
    f '' Metric.sphere 0 1 = C

private lemma pt_emb : IsOpenEmbedding pt := OnePoint.isOpenEmbedding_coe

private lemma pt_inj : Function.Injective pt := pt_emb.injective

private lemma pt_cont : Continuous pt := pt_emb.continuous

private lemma clos_disc : closure disc = pt '' closedBall (0 : ℂ) 1 := by
  have hD : closure D = closedBall (0 : ℂ) 1 := closure_ball _ one_ne_zero
  have h := image_closure_of_isCompact (s := D) (f := pt) (by rw [hD]; exact isCompact_closedBall _ _)
    pt_cont.continuousOn
  rw [hD] at h
  exact h.symm

/-- The rim of a Jordan disk is the image of the circle by the chart. -/
private lemma rim_of (f : SphereMap) (G : Region) (hf : Extended f disc G) (hfi : InjOn f (closure disc)) :
    IsOpen G ∧ closure G = f '' closure disc ∧ frontier G = (f ∘ pt) '' sphere (0 : ℂ) 1 ∧
      ContinuousOn (f ∘ pt) (sphere (0 : ℂ) 1) ∧ InjOn (f ∘ pt) (sphere (0 : ℂ) 1) := by
  have hGo : IsOpen G := hf.1.2.1.1
  have hb : BijOn f disc G := hf.1.2.2.1
  have hcl : closure G = f '' closure disc := by
    rw [image_closure_of_isCompact isClosed_closure.isCompact hf.2, hb.image_eq]
  have hsub : MapsTo pt (sphere (0 : ℂ) 1) (closure disc) := fun z hz => by
    rw [clos_disc]; exact mem_image_of_mem _ (sphere_subset_closedBall hz)
  refine ⟨hGo, hcl, ?_, hf.2.comp pt_cont.continuousOn hsub, hfi.comp pt_inj.injOn hsub⟩
  have e : closure disc \ disc = pt '' sphere (0 : ℂ) 1 := by
    rw [clos_disc]
    show pt '' closedBall (0 : ℂ) 1 \ pt '' ball (0 : ℂ) 1 = _
    rw [← image_diff pt_inj, closedBall_diff_ball]
  rw [hGo.frontier_eq, hcl, ← hb.image_eq, ← hfi.image_diff_subset subset_closure, e, image_comp]

/-- B2. The frontier of a Jordan disk is a Jordan curve, and the disk is open. -/
theorem disk_rim (G : Region) (hG : JordanDisk G) : IsOpen G ∧ IsLoop (frontier G) := by
  obtain ⟨f, hf, hfi⟩ := hG
  obtain ⟨hGo, -, hfr, hc, hi⟩ := rim_of f G hf hfi
  exact ⟨hGo, f ∘ pt, hc, hi, hfr.symm⟩

/-- There is no continuous injective real function on the circle. -/
private lemma circle_real (φ : ℂ → ℝ) (hc : ContinuousOn φ (sphere (0 : ℂ) 1))
    (hi : InjOn φ (sphere (0 : ℂ) 1)) : False := by
  have hm : ∀ t : ℝ, Complex.exp (t * Complex.I) ∈ sphere (0 : ℂ) 1 := fun t => by
    simp [Complex.norm_exp_ofReal_mul_I]
  have hm' : ∀ t : ℝ, -Complex.exp (t * Complex.I) ∈ sphere (0 : ℂ) 1 := fun t => by
    simp [Complex.norm_exp_ofReal_mul_I]
  set g : ℝ → ℝ := fun t => φ (Complex.exp (t * Complex.I)) - φ (-Complex.exp (t * Complex.I)) with hg
  have hgc : Continuous g :=
    (hc.comp_continuous (by fun_prop) hm).sub (hc.comp_continuous (by fun_prop) hm')
  have h0 : g Real.pi = -g 0 := by
    simp [hg, Complex.exp_pi_mul_I]
  have h1 : (0 : ℝ) ∈ uIcc (g 0) (g Real.pi) := by
    rw [h0, mem_uIcc]
    rcases le_total 0 (g 0) with h | h
    · right; constructor <;> linarith
    · left; constructor <;> linarith
  obtain ⟨t, -, ht⟩ := intermediate_value_uIcc (a := (0 : ℝ)) (b := Real.pi) hgc.continuousOn h1
  have e := hi (hm t) (hm' t) (sub_eq_zero.1 ht)
  exact Complex.exp_ne_zero (t * Complex.I) (by linear_combination e / 2)

/-- B3. A Jordan curve inside a Jordan curve is all of it. -/
theorem loop_sub (C D : Set Sph) (hC : IsLoop C) (hD : IsLoop D) (h : C ⊆ D) : C = D := by
  obtain ⟨f, hfc, hfi, rfl⟩ := hC
  obtain ⟨g, hgc, hgi, rfl⟩ := hD
  refine h.antisymm ?_
  rintro y ⟨q, hq, rfl⟩
  by_contra hy
  set S := sphere (0 : ℂ) 1 with hS
  have : CompactSpace S := isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  have hcont : Continuous (Equiv.Set.imageOfInjOn g S hgi) :=
    (continuousOn_iff_continuous_restrict.1 hgc).subtype_mk _
  let e : S ≃ₜ (g '' S) := hcont.homeoOfEquivCompactToT2
  have hfm : ∀ x : S, f x ∈ g '' S := fun x => h (mem_image_of_mem f x.2)
  let k : S → S := fun x => e.symm ⟨f x, hfm x⟩
  have hk : Continuous k :=
    e.symm.continuous.comp ((continuousOn_iff_continuous_restrict.1 hfc).subtype_mk _)
  have hgk : ∀ x : S, g (k x) = f x := fun x => by
    have := congrArg Subtype.val (e.apply_symm_apply ⟨f x, hfm x⟩)
    exact this
  have hkq : ∀ x : S, (k x : ℂ) ≠ q := fun x hx => hy ⟨x, x.2, by rw [← hgk x, hx]⟩
  have hq1 : ‖q‖ = 1 := mem_sphere_zero_iff_norm.1 hq
  have hq0 : q ≠ 0 := norm_ne_zero_iff.1 (by rw [hq1]; norm_num)
  have hn : ∀ x : S, ‖(k x : ℂ) / -q‖ = 1 := fun x => by
    rw [norm_div, norm_neg, hq1, mem_sphere_zero_iff_norm.1 (k x).2, div_one]
  have hslit : ∀ x : S, (k x : ℂ) / -q ∈ Complex.slitPlane := fun x => by
    rw [Complex.mem_slitPlane_iff_arg]
    refine ⟨fun ha => ?_, fun h0 => by have := hn x; rw [h0, norm_zero] at this; norm_num at this⟩
    have e1 := Complex.norm_mul_exp_arg_mul_I ((k x : ℂ) / -q)
    rw [hn x, ha, Complex.ofReal_one, one_mul, Complex.exp_pi_mul_I,
      eq_div_iff (neg_ne_zero.2 hq0)] at e1
    exact hkq x (by linear_combination -e1)
  let ψ : S → ℝ := fun x => Complex.arg ((k x : ℂ) / -q)
  have hψ : Continuous ψ := continuous_iff_continuousAt.2 fun x =>
    (Complex.continuousAt_arg (hslit x)).comp (f := fun x : S => (k x : ℂ) / -q)
      (((continuous_subtype_val.comp hk).div_const _).continuousAt)
  have hψi : Function.Injective ψ := fun a b hab => by
    have h1 : (k a : ℂ) / -q = (k b : ℂ) / -q := by
      rw [← Complex.norm_mul_exp_arg_mul_I ((k a : ℂ) / -q),
        ← Complex.norm_mul_exp_arg_mul_I ((k b : ℂ) / -q), hn a, hn b]
      exact congrArg (fun t : ℝ => ((1 : ℝ) : ℂ) * Complex.exp (t * Complex.I)) hab
    rw [div_left_inj' (neg_ne_zero.2 hq0)] at h1
    have h2 : k a = k b := Subtype.ext h1
    have h3 : f a = f b := by rw [← hgk a, ← hgk b, h2]
    exact Subtype.ext (hfi a.2 b.2 h3)
  classical
  let φ : ℂ → ℝ := fun z => if hz : z ∈ S then ψ ⟨z, hz⟩ else 0
  have hφ : ∀ x : S, φ x = ψ x := fun x => dif_pos x.2
  refine circle_real φ ?_ ?_
  · rw [continuousOn_iff_continuous_restrict]
    exact hψ.congr fun x => (hφ x).symm
  · intro a ha b hb hab
    have := hψi (show ψ ⟨a, ha⟩ = ψ ⟨b, hb⟩ by rw [← hφ, ← hφ]; exact hab)
    exact congrArg Subtype.val this

/-- B1. A valid lens carries the half plane to its room and Jordan disks of the half plane to Jordan disks,
with their closures and frontiers. -/
theorem push_disk (l : Lens) (hl : l.valid) :
    ContinuousOn (l.chart ∘ exchange) (closure half) ∧ InjOn (l.chart ∘ exchange) (closure half) ∧
      (l.chart ∘ exchange) '' half = l.room ∧
      ∀ A : Region, JordanDisk A → A ⊆ half →
        JordanDisk ((l.chart ∘ exchange) '' A) ∧
          closure ((l.chart ∘ exchange) '' A) = (l.chart ∘ exchange) '' closure A ∧
          frontier ((l.chart ∘ exchange) '' A) = (l.chart ∘ exchange) '' frontier A := by
  set Φ := l.chart ∘ exchange with hΦ
  have hex : MapsTo exchange (closure half) (closure half) := N3_2.mapsTo_exchange
  have hinvol : Function.Involutive exchange := N3_2.exchange_exchange
  have hcont : ContinuousOn Φ (closure half) :=
    hl.2.2.1.comp N17_2Rev.continuous_exchange.continuousOn hex
  have hinj : InjOn Φ (closure half) := hl.2.2.2.1.injOn.comp hinvol.injective.injOn hex
  have hhalf : MapsTo exchange half half := by
    rintro _ ⟨z, hz, rfl⟩
    have hz' : 0 < z.im := hz
    have hz0 : z ≠ 0 := fun h => by rw [h] at hz'; simp at hz'
    rw [N6_3.exchange_pt hz0]
    refine mem_image_of_mem pt (show 0 < (-z⁻¹).im from ?_)
    simp only [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
    exact div_pos hz' (Complex.normSq_pos.2 hz0)
  have hexi : exchange '' half = half :=
    hhalf.image_subset.antisymm fun x hx => ⟨exchange x, hhalf hx, hinvol x⟩
  have hroom : l.chart '' half = l.room := by
    refine hl.2.1.image_subset.antisymm ?_
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨x, hx, hxw⟩ := hl.1.2.2.1.surjOn (mem_image_of_mem pt hw)
    obtain ⟨w', hw', hx'⟩ := hl.2.1 hx
    have h2 : unpack (l.chart x) = w := pt_inj hxw
    rw [← hx', N29_5.unpack_packed] at h2
    exact ⟨x, hx, by rw [← hx', h2]⟩
  have himg : Φ '' half = l.room := by rw [hΦ, image_comp, hexi, hroom]
  refine ⟨hcont, hinj, himg, fun A hA hAH => ?_⟩
  obtain ⟨f, hf, hfi⟩ := hA
  obtain ⟨hAo, hAcl, hAfr, hrc, hri⟩ := rim_of f A hf hfi
  have hAcH : closure A ⊆ closure half := closure_mono hAH
  have hclB : closure (Φ '' A) = Φ '' closure A :=
    (image_closure_of_isCompact isClosed_closure.isCompact (hcont.mono hAcH)).symm
  have hdo : IsOpen (points l.dom) := by
    have h : IsOpen (pt ⁻¹' (pt '' points l.dom)) := (hl.1.2.1.1).preimage pt_cont
    rwa [preimage_image_eq _ pt_inj] at h
  have hroomo : IsOpen l.room := by
    have e : l.room = pt '' (N29_5.dia '' points l.dom) := by
      rw [image_image]
      exact image_congr fun w _ => N29_5.packed_eq w
    rw [e]
    exact pt_emb.isOpenMap _ (N29_5.isOpen_image_dia hdo)
  have hBo : IsOpen (Φ '' A) := by
    have hK : IsClosed (Φ '' (closure half \ A)) :=
      ((isClosed_closure.sdiff hAo).isCompact.image_of_continuousOn (hcont.mono diff_subset)).isClosed
    have e : Φ '' A = l.room ∩ (Φ '' (closure half \ A))ᶜ := by
      apply Subset.antisymm
      · rintro _ ⟨a, ha, rfl⟩
        refine ⟨himg ▸ mem_image_of_mem Φ (hAH ha), ?_⟩
        rintro ⟨b, hb, hab⟩
        exact hb.2 (hinj hb.1 (subset_closure (hAH ha)) hab ▸ ha)
      · rintro y ⟨hy, hyn⟩
        rw [← himg] at hy
        obtain ⟨x, hx, rfl⟩ := hy
        by_cases hxA : x ∈ A
        · exact mem_image_of_mem Φ hxA
        · exact absurd (mem_image_of_mem Φ (show x ∈ closure half \ A from ⟨subset_closure hx, hxA⟩)) hyn
    rw [e]
    exact hroomo.inter hK.isOpen_compl
  have hfrB : frontier (Φ '' A) = Φ '' frontier A := by
    rw [hBo.frontier_eq, hAo.frontier_eq, hclB, ← (hinj.mono hAcH).image_diff_subset subset_closure]
  have hroomb : l.room ⊆ pt '' closedBall (0 : ℂ) 1 := by
    rintro _ ⟨w, -, rfl⟩
    rw [N29_5.packed_eq]
    exact mem_image_of_mem pt
      (mem_closedBall_zero_iff.2 (N29_5.norm_le_of_diamond (N29_5.dia_mem w)))
  have hclb : closure (Φ '' A) ⊆ pt '' closedBall (0 : ℂ) 1 :=
    closure_minimal (((image_mono hAH).trans himg.subset).trans hroomb)
      ((isCompact_closedBall _ _).image pt_cont).isClosed
  have hBr : Φ '' A ⊆ range pt := (subset_closure.trans hclb).trans (image_subset_range _ _)
  set U := pt ⁻¹' (Φ '' A) with hU
  have hUB : pt '' U = Φ '' A := image_preimage_eq_of_subset hBr
  have hUo : IsOpen U := hBo.preimage pt_cont
  have hUc : IsConnected U := by
    have hBc : IsConnected (Φ '' A) := by
      have hAc : IsConnected A := hf.1.2.1.2
      exact hAc.image Φ (hcont.mono (hAH.trans subset_closure))
    rw [← hUB] at hBc
    exact ⟨hBc.nonempty.of_image, pt_emb.isInducing.isPreconnected_image.1 hBc.isPreconnected⟩
  have hUb : U ⊆ ball (0 : ℂ) 1 := by
    rw [← interior_closedBall (0 : ℂ) one_ne_zero]
    refine interior_maximal (fun z hz => ?_) hUo
    obtain ⟨y, hy, e⟩ := hclb (subset_closure hz)
    exact pt_inj e ▸ hy
  set γ : ℂ → Sph := Φ ∘ (f ∘ pt) with hγ
  have hγm : MapsTo (f ∘ pt) (sphere (0 : ℂ) 1) (closure half) := fun z hz => by
    have : (f ∘ pt) z ∈ frontier A := hAfr ▸ mem_image_of_mem _ hz
    exact hAcH (frontier_subset_closure this)
  have hγc : ContinuousOn γ (sphere (0 : ℂ) 1) := hcont.comp hrc hγm
  have hγi : InjOn γ (sphere (0 : ℂ) 1) := hinj.comp hri hγm
  have hγB : γ '' sphere (0 : ℂ) 1 = frontier (Φ '' A) := by
    rw [hfrB, hAfr, hγ, image_comp]
  have hγr : MapsTo γ (sphere (0 : ℂ) 1) (range pt) := fun z hz => by
    have h1 : γ z ∈ frontier (Φ '' A) := hγB ▸ mem_image_of_mem _ hz
    exact image_subset_range _ _ (hclb (frontier_subset_closure h1))
  have hpv : ∀ x ∈ range pt, pt (value x) = x := by
    rintro _ ⟨z, rfl⟩; rfl
  have hval : ContinuousOn value (range pt) := by
    rintro _ ⟨z, rfl⟩
    refine ContinuousAt.continuousWithinAt ?_
    exact (pt_emb.continuousAt_iff (g := value) (x := z)).1 continuousAt_id
  have hΓ : IsJordanCurve (frontier U) := by
    refine ⟨value ∘ γ, hval.comp hγc hγr, fun a ha b hb e => hγi ha hb ?_, ?_⟩
    · have := congrArg pt e
      rwa [Function.comp_apply, Function.comp_apply, hpv _ (hγr ha), hpv _ (hγr hb)] at this
    · have e : frontier U = pt ⁻¹' frontier (Φ '' A) :=
        (pt_emb.isOpenMap.preimage_frontier_eq_frontier_preimage pt_cont _).symm
      rw [e, ← hγB]
      apply Subset.antisymm
      · rintro _ ⟨z, hz, rfl⟩
        show pt (value (γ z)) ∈ γ '' sphere (0 : ℂ) 1
        rw [hpv _ (hγr hz)]
        exact mem_image_of_mem _ hz
      · rintro w ⟨z, hz, hzw⟩
        refine ⟨z, hz, ?_⟩
        show value (γ z) = w
        rw [hzw]; rfl
  have hJ := (N29_5.jordan_domain hΓ hUo hUc hUb rfl).1
  rw [hUB] at hJ
  exact ⟨hJ, hclB, hfrB⟩

/-- B7. The packed arc of a continuous arm which goes to infinity. -/
theorem arc_trace (a : OffRay) (hc : Continuous a.u) (hi : a.toInfinity) :
    a.packedArc.trace ⊆ insert (pt 1) (packed '' (a.u '' Ici 0)) := by
  set f : ℝ → Sph := fun t => if t < 1 then packed (a.u (t / (1 - t))) else pt 1 with hf
  have hlt : ∀ t < (1 : ℝ), ContinuousAt f t := fun t ht => by
    have h1 : ContinuousAt (fun s : ℝ => packed (a.u (s / (1 - s)))) t :=
      (N34_3.continuous_packed.comp hc).continuousAt.comp (f := fun s : ℝ => s / (1 - s))
        (continuousAt_id.div (continuousAt_const.sub continuousAt_id) (by simp; linarith))
    refine h1.congr ?_
    filter_upwards [Iio_mem_nhds ht] with s hs
    exact (if_pos hs).symm
  have h1 : ContinuousWithinAt f (Iic 1) 1 := by
    rw [← continuousWithinAt_Iio_iff_Iic]
    have hsub : Tendsto (fun t : ℝ => 1 - t) (𝓝[<] 1) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun t : ℝ => 1 - t) (𝓝 1) (𝓝 (1 - 1)) := tendsto_const_nhds.sub tendsto_id
        rw [sub_self] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact sub_pos.2 (show t < 1 from ht)
    have hinf : Tendsto (fun t : ℝ => t / (1 - t)) (𝓝[<] 1) atTop := by
      have h2 : Tendsto (fun t : ℝ => (1 - t)⁻¹) (𝓝[<] 1) atTop := tendsto_inv_nhdsGT_zero.comp hsub
      exact (tendsto_id.mono_left nhdsWithin_le_nhds).pos_mul_atTop one_pos h2
    have h3 := N34_3.tendsto_packed (w := fun t : ℝ => a.u (t / (1 - t))) (s := 1) (by simp)
      N34_3.tendsto_squeeze_atTop (hi.comp hinf)
    have h4 : f 1 = pt ((1 : ℝ) : ℂ) := by simp [hf]
    show Tendsto f (𝓝[<] 1) (𝓝 (f 1))
    rw [h4]
    refine h3.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (if_pos (show t < 1 from ht)).symm
  have hfc : ContinuousOn f unitInterval := fun t ht => by
    rcases ht.2.lt_or_eq with h | rfl
    · exact (hlt t h).continuousWithinAt
    · exact h1.mono fun s hs => hs.2
  have e : a.packedArc = Curve.ofFun f := rfl
  rw [e, N30_2Trace.trace_ofFun hfc]
  rintro _ ⟨t, ht, rfl⟩
  by_cases h : t < 1
  · refine Or.inr ⟨a.u (t / (1 - t)), ⟨_, ?_, rfl⟩, (if_pos h).symm⟩
    exact div_nonneg ht.1 (by linarith)
  · exact Or.inl (if_neg h)

/-- A connected set on a wall line which holds a point of the wall and the far end holds the whole tail. -/
private lemma wall_tail {a : Passage} (ha : N34_3.ProperLine a) {A : Set Sph} (hA : IsPreconnected A)
    (hsub : A ⊆ N34_3.lineFun a '' unitInterval) {s₁ : ℝ} (hs : packed (a.pos s₁) ∈ A) (h1 : pt 1 ∈ A) :
    packed '' (a.pos '' Ici s₁) ⊆ A := by
  set g : unitInterval → Sph := fun t => N34_3.lineFun a t with hg
  have hgc : Continuous g := continuousOn_iff_continuous_restrict.1 (N34_3.continuousOn_lineFun ha)
  have hgi : Function.Injective g := fun u v h => N34_3.lineRaw_injective ha (by
    rw [N34_3.lineRaw_apply, N34_3.lineRaw_apply]; exact h)
  have hr : A ⊆ range g := fun x hx => by
    obtain ⟨t, ht, e⟩ := hsub hx
    exact ⟨⟨t, ht⟩, e⟩
  have hB : IsPreconnected (g ⁻¹' A) := by
    rw [← (hgc.isClosedEmbedding hgi).isInducing.isPreconnected_image, image_preimage_eq_of_subset hr]
    exact hA
  rintro _ ⟨_, ⟨s, hs', rfl⟩, rfl⟩
  obtain ⟨t₁, ht₁, e₁⟩ := N34_3.logit_surj s₁
  obtain ⟨t, ht, e⟩ := N34_3.logit_surj s
  have m1 : (⟨t₁, Ioo_subset_Icc_self ht₁⟩ : unitInterval) ∈ g ⁻¹' A := by
    show N34_3.lineFun a t₁ ∈ A
    rw [N34_3.lineFun_mid a ht₁, e₁]; exact hs
  have m2 : (1 : unitInterval) ∈ g ⁻¹' A := by
    show N34_3.lineFun a 1 ∈ A
    rw [N34_3.lineFun_one]; exact h1
  have htt : t₁ ≤ t := by
    by_contra h
    have hlt : t < t₁ := not_le.1 h
    have h2 : (0 : ℝ) < 1 - t := by linarith [ht.2]
    have h3 : (0 : ℝ) < 1 - t₁ := by linarith [ht₁.2]
    have : N34_3.logit t < N34_3.logit t₁ := by
      refine Real.log_lt_log (div_pos ht.1 h2) ?_
      rw [div_lt_div_iff₀ h2 h3]; nlinarith
    rw [e, e₁] at this
    exact absurd hs' (not_le.2 this)
  have h4 : (⟨t, Ioo_subset_Icc_self ht⟩ : unitInterval) ∈ g ⁻¹' A :=
    hB.Icc_subset m1 m2 ⟨htt, ht.2.le⟩
  have h5 : N34_3.lineFun a t ∈ A := h4
  rwa [N34_3.lineFun_mid a ht, e] at h5

/-- B6. From the point of a bank over the wall point `s` to the exit, the lens runs through the tail of that
wall, and the far end. -/
theorem bank_tail (K : ℝ) (p : Seed) (hK : 8 ≤ K) (d : Walls) (hs : sectorShape K p d) (l : Lens)
    (hl : l.occupied p d) (x y s₁ s₂ : ℝ) (hx : x < 0) (hy : 0 < y)
    (h1 : s₁ ∈ (wallLines p d).1.I) (h2 : s₂ ∈ (wallLines p d).2.I)
    (e1 : (l.chart ∘ exchange) (realPt x) = packed ((wallLines p d).1.pos s₁))
    (e2 : (l.chart ∘ exchange) (realPt y) = packed ((wallLines p d).2.pos s₂)) :
    insert (pt 1) (packed '' ((wallLines p d).1.pos '' ((wallLines p d).1.I ∩ Ici s₁)) ∪
        packed '' ((wallLines p d).2.pos '' ((wallLines p d).2.I ∩ Ici s₂))) ⊆
      (l.chart ∘ exchange) '' (linePiece x y).trace := by
  have ha : N34_3.ProperLine (wallLines p d).1 :=
    ⟨hs.1.2.1, hs.1.2.2.1, hs.1.2.2.2.1, hs.1.2.2.2.2⟩
  have hc : N34_3.ProperLine (wallLines p d).2 :=
    ⟨hs.2.1.2.1, hs.2.1.2.2.1, hs.2.1.2.2.2.1, hs.2.1.2.2.2.2⟩
  have hd : Disjoint (range (wallLines p d).1.pos) (range (wallLines p d).2.pos) :=
    disjoint_iff_inter_eq_empty.2 (hs.2.2.2.2.2.1 hK).1
  have hv : l.valid := hl.1.1
  have hw := hl.1.2.2
  obtain ⟨he, hex⟩ := N34_3.entry_exit ha hc hd hv hw
  obtain ⟨b1, b2⟩ := (N34_3.walls_iff_banks ha hc he hex).1 hw
  obtain ⟨hcont, -, -, -⟩ := push_disk l hv
  set Φ := l.chart ∘ exchange with hΦ
  have hrc : Continuous realPt := pt_cont.comp Complex.continuous_ofReal
  have hcl : ∀ r : ℝ, realPt r ∈ closure half := fun r => N1_1.pt_mem_cl (by simp)
  have hA : ∀ u v : ℝ, IsPreconnected (Φ '' (realPt '' Icc u v)) := fun u v =>
    (isPreconnected_Icc.image _ hrc.continuousOn).image _
      (hcont.mono (by rintro _ ⟨r, -, rfl⟩; exact hcl r))
  have h0 : Φ (realPt 0) = pt 1 := by
    have : exchange (realPt 0) = pole := by
      show exchange (pt ((0 : ℝ) : ℂ)) = pole
      rw [Complex.ofReal_zero]; exact N6_3.exchange_zero
    rw [hΦ, Function.comp_apply, this]; exact hex
  have hne : ∀ r : ℝ, r ≠ 0 → exchange (realPt r) = realPt (-r⁻¹) := fun r hr => by
    show exchange (pt (r : ℂ)) = pt ((-r⁻¹ : ℝ) : ℂ)
    rw [N6_3.exchange_pt (Complex.ofReal_ne_zero.2 hr)]; push_cast; rfl
  have hline : ∀ (a : Passage) (s : Side), packed '' range a.pos = bank l.chart s →
      ∀ r : ℝ, r ≠ 0 → 0 < s.sign * -r⁻¹ → Φ (realPt r) ∈ N34_3.lineFun a '' unitInterval := by
    intro a s hb r hr hpos
    have : Φ (realPt r) ∈ packed '' range a.pos := by
      rw [hb, hΦ, Function.comp_apply, hne r hr]
      exact mem_image_of_mem _ (mem_image_of_mem _ hpos)
    obtain ⟨_, ⟨T, rfl⟩, e⟩ := this
    obtain ⟨t, ht, et⟩ := N34_3.logit_surj T
    exact ⟨t, Ioo_subset_Icc_self ht, by rw [N34_3.lineFun_mid a ht, et, e]⟩
  have hend : ∀ a : Passage, Φ (realPt 0) ∈ N34_3.lineFun a '' unitInterval := fun a =>
    ⟨1, ⟨zero_le_one, le_rfl⟩, by rw [N34_3.lineFun_one, h0]⟩
  have s1 : Φ '' (realPt '' Icc x 0) ⊆ N34_3.lineFun (wallLines p d).1 '' unitInterval := by
    rintro _ ⟨_, ⟨r, hr, rfl⟩, rfl⟩
    rcases hr.2.lt_or_eq with h | rfl
    · refine hline _ .right b1 r h.ne ?_
      simpa [Side.sign] using inv_lt_zero.2 h
    · exact hend _
  have s2 : Φ '' (realPt '' Icc 0 y) ⊆ N34_3.lineFun (wallLines p d).2 '' unitInterval := by
    rintro _ ⟨_, ⟨r, hr, rfl⟩, rfl⟩
    rcases hr.1.lt_or_eq with h | rfl
    · refine hline _ .left b2 r h.ne' ?_
      simpa [Side.sign] using inv_pos.2 h
    · exact hend _
  have t1 := wall_tail ha (hA x 0) s1 (s₁ := s₁)
    (e1 ▸ mem_image_of_mem _ (mem_image_of_mem _ (left_mem_Icc.2 hx.le)))
    (h0 ▸ mem_image_of_mem _ (mem_image_of_mem _ (right_mem_Icc.2 hx.le)))
  have t2 := wall_tail hc (hA 0 y) s2 (s₁ := s₂)
    (e2 ▸ mem_image_of_mem _ (mem_image_of_mem _ (right_mem_Icc.2 hy.le)))
    (h0 ▸ mem_image_of_mem _ (mem_image_of_mem _ (left_mem_Icc.2 hy.le)))
  have htr : (linePiece x y).trace = realPt '' Icc x y := by
    have hf : Continuous fun t : ℝ => realPt (x + t * (y - x)) := hrc.comp (by fun_prop)
    have e : linePiece x y = Curve.ofFun fun t : ℝ => realPt (x + t * (y - x)) := rfl
    rw [e, N30_2Trace.trace_ofFun hf.continuousOn]
    have h01 : (fun t : ℝ => x + t * (y - x)) '' unitInterval = Icc x y := by
      have h := image_affine_Icc' (sub_pos.2 (hx.trans hy)) x 0 1
      simp only [mul_zero, mul_one, zero_add, sub_add_cancel] at h
      simpa [mul_comm, add_comm] using h
    rw [← h01, image_image]
  rw [htr]
  have i1 : Φ '' (realPt '' Icc x 0) ⊆ Φ '' (realPt '' Icc x y) :=
    image_mono (image_mono (Icc_subset_Icc le_rfl hy.le))
  have i2 : Φ '' (realPt '' Icc 0 y) ⊆ Φ '' (realPt '' Icc x y) :=
    image_mono (image_mono (Icc_subset_Icc hx.le le_rfl))
  refine insert_subset (i1 (h0 ▸ mem_image_of_mem _ (mem_image_of_mem _ (right_mem_Icc.2 hx.le))))
    (union_subset ?_ ?_)
  · exact (image_mono (image_mono inter_subset_right)).trans (t1.trans i1)
  · exact (image_mono (image_mono inter_subset_right)).trans (t2.trans i2)

end IGBlueprint.Lib.N46_1

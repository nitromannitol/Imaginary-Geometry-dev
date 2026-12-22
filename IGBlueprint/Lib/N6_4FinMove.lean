import IGBlueprint.Lib.N6_4FinCut
import InteractingSLE.Spec.RealContact.TermChart

/-!
# Node 6.4: a stopped chain seen through an inclusion

Two stopped chains `Cut W t A Z` and `Cut W' s A' Z'` with `A' = F(A)`, where `F` is an inclusion with
missing interval `[a, b]` and the first chain lands at `x > b` without visiting `[a, b]`. Then `F` maps the
remaining domain onto the remaining domain (`Moved.dom_eq`), the two charts differ by a dilation
(`Moved.exists_dil`), and the images of the force points on the left are dilated.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Bornology
open scoped Classical Real

namespace IGBlueprint.Lib.N6_4Fin

open IGBlueprint InteractingSLE MartChar.RealFlow
open QuantumZipper (fwdHull fwdMap fwdMapInv IsForwardSol)
open SupercriticalConformalCovariance (IsConformalBijection)

theorem cl_pt {S : Set ℂ} {z : ℂ} : pt z ∈ closure (pt '' S) ↔ z ∈ closure S := by
  rw [OnePoint.isOpenEmbedding_coe.isInducing.closure_eq_preimage_closure_image S]
  rfl

theorem tendsto_of_near {S : Set ℂ} {f : ℂ → ℂ} {C : ℝ} (h : ∀ z ∈ S, ‖f z - z‖ ≤ C) :
    Tendsto f (cobounded ℂ ⊓ 𝓟 S) (cobounded ℂ) := by
  rw [← tendsto_norm_atTop_iff_cobounded]
  have h1 : Tendsto (fun z : ℂ => ‖z‖ + -C) (cobounded ℂ ⊓ 𝓟 S) atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_norm_cobounded_atTop.mono_left inf_le_left)
  refine tendsto_atTop_mono' _ ?_ h1
  filter_upwards [mem_inf_of_right (mem_principal_self S)] with z hz
  have h2 := h z hz
  have h3 := norm_sub_norm_le z (f z)
  rw [norm_sub_rev] at h3
  linarith

theorem pole_nhds : comap pt (𝓝 pole) = cobounded ℂ := by
  rw [Metric.cobounded_eq_cocompact, ← Filter.coclosedCompact_eq_cocompact]
  exact OnePoint.comap_coe_nhds_infty

theorem coord_far {F : SphereMap} {a b : ℝ} (I : Incl F a b) :
    Tendsto (localCoord F) (cobounded ℂ ⊓ 𝓟 H) (cobounded ℂ) := by
  rw [← pole_nhds]
  refine tendsto_comap_iff.2 ?_
  have h1 : Tendsto pt (cobounded ℂ ⊓ 𝓟 H) (𝓝[closure half] pole) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · rw [← pole_nhds]
      exact tendsto_comap.mono_left inf_le_left
    · filter_upwards [mem_inf_of_right (mem_principal_self H)] with z hz
      exact subset_closure ⟨z, hz, rfl⟩
  have h2 := (I.cont pole pole_mem).tendsto.comp h1
  rw [I.top] at h2
  rw [pole_nhds]
  refine h2.congr' ?_
  filter_upwards [mem_inf_of_right (mem_principal_self H)] with z hz
  exact coord_pt I hz

/-- The two chains and the inclusion between them. -/
structure Moved (F : SphereMap) (a b x : ℝ) (W : ℝ → ℝ) (t : ℝ) (A : Set ℂ) (Z : SphereMap)
    (W' : ℝ → ℝ) (s : ℝ) (A' : Set ℂ) (Z' : SphereMap) : Prop where
  I : Incl F a b
  one : Cut W t A Z
  two : Cut W' s A' Z'
  land : Lands W t x
  land' : Lands W' s (rl F x)
  beyond : b < x
  eq : pt '' A' = F '' (pt '' A)
  miss : ∀ y ∈ Icc a b, (y : ℂ) ∉ A

namespace Moved

variable {F : SphereMap} {a b x : ℝ} {W W' : ℝ → ℝ} {t s : ℝ} {A A' : Set ℂ} {Z Z' : SphereMap}

theorem mem_iff (M : Moved F a b x W t A Z W' s A' Z') {p : Sph} (hp : p ∈ closure half) :
    F p ∈ pt '' A' ↔ p ∈ pt '' A := by
  rw [M.eq]
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, h⟩
    rw [← M.I.inj (N4_5.pt_mem_closure_half (M.one.up z hz)) hp h]
    exact ⟨z, hz, rfl⟩
  · exact fun h => ⟨p, h, rfl⟩

theorem pt_mem {S : Set ℂ} {z : ℂ} : pt z ∈ pt '' S ↔ z ∈ S :=
  OnePoint.coe_injective.mem_set_image

theorem sub (M : Moved F a b x W t A Z W' s A' Z') :
    localCoord F '' dom W t ⊆ H \ A' := by
  rintro _ ⟨z, hz, rfl⟩
  refine ⟨coord_maps M.I hz.1, fun h => ?_⟩
  have h1 : F (pt z) ∈ pt '' A' := by rw [coord_pt M.I hz.1]; exact ⟨_, h, rfl⟩
  exact (M.one.dom_sub hz).2 (pt_mem.1 ((M.mem_iff (subset_closure ⟨z, hz.1, rfl⟩)).1 h1))

theorem far_dom {W : ℝ → ℝ} {t : ℝ} {A : Set ℂ} {Z : SphereMap} (h : Cut W t A Z) :
    ∀ᶠ z in cobounded ℂ ⊓ 𝓟 H, z ∈ dom W t := by
  have h1 : IsBounded (fwdHull W t) := (isHPHull_fwdHull h.cont h.pos.le).2.1
  filter_upwards [mem_inf_of_right (mem_principal_self H),
    mem_inf_of_left (isBounded_def.1 h1)] with z hz hz'
  exact ⟨hz, hz'⟩

theorem coord_cont (I : Incl F a b) : ContinuousOn (localCoord F) H := I.diff.continuousOn

theorem sub_dom (M : Moved F a b x W t A Z W' s A' Z') :
    localCoord F '' dom W t ⊆ dom W' s := by
  have hH : dom W t ⊆ H := sdiff_subset
  refine M.two.absorb (M.one.conn.image _ ((coord_cont M.I).mono hH)) M.sub ?_
  have := N1_1.neBot_cobounded_H
  have h1 := far_dom M.one
  have h2 : ∀ᶠ z in cobounded ℂ ⊓ 𝓟 H, localCoord F z ∈ dom W' s := by
    have h3 : Tendsto (localCoord F) (cobounded ℂ ⊓ 𝓟 H) (cobounded ℂ ⊓ 𝓟 H) :=
      tendsto_inf.2 ⟨coord_far M.I, tendsto_principal.2 (by
        filter_upwards [mem_inf_of_right (mem_principal_self H)] with z hz using coord_maps M.I hz)⟩
    exact h3.eventually (far_dom M.two)
  obtain ⟨z, hz, hz'⟩ := (h1.and h2).exists
  exact ⟨_, ⟨z, hz, rfl⟩, hz'⟩

/-- A real point of `[a, b]` is not on the boundary of the remaining domain. -/
theorem gap_off (M : Moved F a b x W t A Z W' s A' Z') {y : ℝ} (hy : y ∈ Icc a b) :
    (y : ℂ) ∉ closure (dom W t) := fun h =>
  M.land.dead M.one (M.I.apos.trans_le hy.1) (hy.2.trans M.beyond.le)
    (M.one.live (M.I.apos.trans_le hy.1).ne' (M.miss y hy) h)

theorem dom_eq (M : Moved F a b x W t A Z W' s A' Z') :
    localCoord F '' dom W t = dom W' s := by
  have hH : dom W t ⊆ H := sdiff_subset
  refine Subset.antisymm M.sub_dom ?_
  have hinj : InjOn (localCoord F) H := fun z hz w hw h => by
    have h1 : F (pt z) = F (pt w) := by rw [coord_pt M.I hz, coord_pt M.I hw, h]
    exact OnePoint.coe_injective (M.I.inj (subset_closure ⟨z, hz, rfl⟩)
      (subset_closure ⟨w, hw, rfl⟩) h1)
  have hopen : IsOpen (localCoord F '' dom W t) :=
    SmallGammaGeodesics.CC.isOpen_image_conf M.one.open_dom (M.I.diff.mono hH) (hinj.mono hH)
  obtain ⟨z₀, hz₀, -⟩ := M.one.comp
  refine M.two.conn.subset_of_closure_inter_subset hopen
    ⟨_, M.sub_dom ⟨z₀, hz₀, rfl⟩, ⟨z₀, hz₀, rfl⟩⟩ ?_
  rintro p ⟨hp, hpd⟩
  have hpH : p ∈ H := hpd.1
  have hpA := (M.two.dom_sub hpd).2
  have hcl : closure (pt '' dom W t) ⊆ closure half := closure_mono (image_mono hH)
  have hK : IsCompact (F '' closure (pt '' dom W t)) :=
    isClosed_closure.isCompact.image_of_continuousOn (M.I.cont.mono hcl)
  have h1 : pt p ∈ F '' closure (pt '' dom W t) := by
    refine closure_minimal ?_ hK.isClosed (cl_pt.2 hp)
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨pt z, subset_closure ⟨z, hz, rfl⟩, coord_pt M.I (hH hz)⟩
  obtain ⟨q, hq, hqe⟩ := h1
  have hqA : q ∉ pt '' A := fun h => hpA (pt_mem.1 (hqe ▸ (M.mem_iff (hcl hq)).2 h))
  rcases N5_2Fin.closure_half_cases' (hcl hq) with ⟨z, hz, rfl⟩ | rfl | ⟨y, rfl⟩
  · have hz' : z ∈ dom W t := M.one.mem_dom_of_closure hz (fun h => hqA ⟨z, h, rfl⟩) (cl_pt.1 hq)
    refine ⟨z, hz', ?_⟩
    rw [coord_pt M.I hz] at hqe
    exact OnePoint.coe_injective hqe
  · rw [M.I.top] at hqe
    exact absurd hqe.symm (OnePoint.coe_ne_infty _)
  · exfalso
    by_cases hy : y ∈ Icc a b
    · exact M.gap_off hy (cl_pt.1 hq)
    · rw [rl_spec M.I hy] at hqe
      exact real_notMem _ (show realPt (rl F y) ∈ half by rw [hqe]; exact ⟨p, hpH, rfl⟩)

theorem chart_mapsCl {W : ℝ → ℝ} {t : ℝ} {A : Set ℂ} {Z : SphereMap} (h : Cut W t A Z) :
    MapsTo Z (closure half) (closure half) := by
  refine MapsTo.closure_of_continuousOn ?_ h.chart
  rintro _ ⟨z, hz, rfl⟩
  rw [h.inv z hz]
  exact ⟨_, (QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull h.cont h.zero h.pos.le hz).1, rfl⟩

/-- **The two charts differ by an affine map.** -/
theorem exists_aff (M : Moved F a b x W t A Z W' s A' Z') :
    ∃ r c : ℝ, 0 < r ∧ EqOn (Z' ∘ N17_2Chart.aff r c) (F ∘ Z) (closure half) := by
  have hH : dom W t ⊆ H := sdiff_subset
  have hinj : InjOn (localCoord F) H := fun z hz w hw h => by
    have h1 : F (pt z) = F (pt w) := by rw [coord_pt M.I hz, coord_pt M.I hw, h]
    exact OnePoint.coe_injective (M.I.inj (subset_closure ⟨z, hz, rfl⟩)
      (subset_closure ⟨w, hw, rfl⟩) h1)
  have c1 : IsConformalBijection (fwdMapInv W t) H (dom W t) :=
    isConformalBijection_fwdMapInv M.one.cont M.one.zero M.one.pos.le
  have c2 : IsConformalBijection (localCoord F) (dom W t) (dom W' s) :=
    ⟨M.I.diff.mono hH, M.dom_eq ▸ (hinj.mono hH).bijOn_image⟩
  have c3 : IsConformalBijection (fwdMap W' s) (dom W' s) H :=
    Aux10.isConformalBijection_fwdMap M.two.cont M.two.zero M.two.pos.le
  have c := isConformalBijection_comp c3 (isConformalBijection_comp c2 c1)
  have t1 : Tendsto (fwdMapInv W t) (cobounded ℂ ⊓ 𝓟 H) (cobounded ℂ ⊓ 𝓟 H) := by
    obtain ⟨C, hC⟩ := RealContact.Term.exists_norm_fwdMap_sub_le M.one.cont M.one.zero M.one.pos.le
    refine tendsto_inf.2 ⟨tendsto_of_near (C := C) fun w hw => ?_, tendsto_principal.2 ?_⟩
    · have h1 := hC _ (c1.2.mapsTo hw)
      rwa [QuantumZipper.RS.fwdMap_fwdMapInv M.one.cont M.one.zero M.one.pos.le hw,
        norm_sub_rev] at h1
    · filter_upwards [mem_inf_of_right (mem_principal_self H)] with z hz using hH (c1.2.mapsTo hz)
  have t3 : Tendsto (fwdMap W' s) (cobounded ℂ ⊓ 𝓟 (dom W' s)) (cobounded ℂ) := by
    obtain ⟨C, hC⟩ := RealContact.Term.exists_norm_fwdMap_sub_le M.two.cont M.two.zero M.two.pos.le
    exact tendsto_of_near hC
  have t2 : Tendsto (localCoord F ∘ fwdMapInv W t) (cobounded ℂ ⊓ 𝓟 H)
      (cobounded ℂ ⊓ 𝓟 (dom W' s)) := by
    refine tendsto_inf.2 ⟨(coord_far M.I).comp t1, tendsto_principal.2 ?_⟩
    filter_upwards [mem_inf_of_right (mem_principal_self H)] with z hz
    exact c2.2.mapsTo (c1.2.mapsTo hz)
  obtain ⟨r, d, hr, hrd⟩ := N1_1.affine_of_aut_H c (t3.comp t2)
  refine ⟨r, d, hr, ?_⟩
  have hhalf : EqOn (Z' ∘ N17_2Chart.aff r d) (F ∘ Z) half := by
    rintro _ ⟨z, hz, rfl⟩
    show Z' (N17_2Chart.aff r d (pt z)) = F (Z (pt z))
    have h1 := c1.2.mapsTo hz
    have h2 := c2.2.mapsTo h1
    rw [N17_2Chart.aff_pt, ← hrd z hz, M.one.inv z hz, coord_pt M.I (hH h1)]
    show Z' (pt (fwdMap W' s (localCoord F (fwdMapInv W t z)))) = _
    rw [M.two.inv _ (c3.2.mapsTo h2),
      QuantumZipper.RS.fwdMapInv_fwdMap M.two.cont M.two.zero M.two.pos.le h2]
  exact hhalf.of_subset_closure
    (M.two.chart.comp (N17_2Chart.continuous_aff hr d).continuousOn (N17_2Chart.mapsTo_aff hr d))
    (M.I.cont.comp M.one.chart (chart_mapsCl M.one)) subset_closure subset_rfl

theorem mem_real (M : Moved F a b x W t A Z W' s A' Z') {y : ℝ} (hy : y ∉ Icc a b) :
    ((rl F y : ℝ) : ℂ) ∈ A' ↔ (y : ℂ) ∈ A := by
  have h := M.mem_iff (realPt_mem y)
  rw [rl_spec M.I hy] at h
  exact pt_mem.symm.trans (h.trans pt_mem)

theorem cl_real (M : Moved F a b x W t A Z W' s A' Z') {y : ℝ} (hy : y ∉ Icc a b) :
    ((rl F y : ℝ) : ℂ) ∈ closure (dom W' s) ↔ (y : ℂ) ∈ closure (dom W t) := by
  have hH : dom W t ⊆ H := sdiff_subset
  have hcl : closure (pt '' dom W t) ⊆ closure half := closure_mono (image_mono hH)
  have hcont := M.I.cont.mono hcl
  have himg : F '' (pt '' dom W t) = pt '' dom W' s := by
    rw [← M.dom_eq, image_image, image_image]
    exact image_congr fun z hz => coord_pt M.I (hH hz)
  have hK : IsCompact (F '' closure (pt '' dom W t)) :=
    isClosed_closure.isCompact.image_of_continuousOn hcont
  have hE : F '' closure (pt '' dom W t) = closure (pt '' dom W' s) := by
    rw [← himg]
    exact Subset.antisymm hcont.image_closure
      (closure_minimal (image_mono subset_closure) hK.isClosed)
  rw [← cl_pt, ← cl_pt, ← hE]
  constructor
  · rintro ⟨q, hq, h⟩
    have h1 : F q = F (realPt y) := h.trans (rl_spec M.I hy).symm
    have h2 := M.I.inj (hcl hq) (realPt_mem y) h1
    rw [h2] at hq
    exact hq
  · intro h
    exact ⟨_, h, rl_spec M.I hy⟩

theorem rl_ne (I : Incl F a b) {y : ℝ} (hy : y ∉ Icc a b) (hy0 : y ≠ 0) : rl F y ≠ 0 := by
  intro h
  have h0 : (0 : ℝ) ∉ Icc a b := fun h => absurd h.1 (not_le.2 I.apos)
  have h1 : F (realPt y) = F (realPt 0) := by rw [rl_spec I hy, rl_spec I h0, h, rl_zero I]
  exact hy0 (realPt_inj (I.inj (realPt_mem _) (realPt_mem _) h1))

theorem al_iff (M : Moved F a b x W t A Z W' s A' Z') {y : ℝ} (hy : y ∉ Icc a b) (hy0 : y ≠ 0) :
    Al W' s (rl F y) ↔ Al W t y := by
  constructor
  · intro h
    exact M.one.live hy0 (fun hA => M.two.hit _ ((M.mem_real hy).2 hA) h)
      ((M.cl_real hy).1 (M.two.live_closure h))
  · intro h
    exact M.two.live (rl_ne M.I hy hy0) (fun hA => M.one.hit _ ((M.mem_real hy).1 hA) h)
      ((M.cl_real hy).2 (M.one.live_closure h))

/-- **The images of alive points are related by the affine map.** -/
theorem img_eq (M : Moved F a b x W t A Z W' s A' Z') {r c : ℝ}
    (h : EqOn (Z' ∘ N17_2Chart.aff r c) (F ∘ Z) (closure half)) {y : ℝ} (hy : y ∉ Icc a b)
    (hy0 : y ≠ 0) (ha : Al W t y) : img W' s (rl F y) = r * img W t y + c := by
  refine M.two.img_of_zip ((M.al_iff hy hy0).2 ha) ?_
  have h1 := h (realPt_mem (img W t y))
  have h2 : N17_2Chart.aff r c (realPt (img W t y)) = realPt (r * img W t y + c) := by
    show pt _ = pt _
    push_cast
    rfl
  rw [Function.comp_apply, h2, Function.comp_apply, M.one.zip ha, rl_spec M.I hy] at h1
  exact h1

theorem rl_cont (I : Incl F a b) : ContinuousOn (rl F) (Icc a b)ᶜ := by
  intro y hy
  have h1 : ContinuousWithinAt (fun y : ℝ => F (realPt y)) (Icc a b)ᶜ y :=
    (I.cont _ (realPt_mem y)).comp (OnePoint.continuous_coe.comp
      Complex.continuous_ofReal).continuousWithinAt fun z _ => realPt_mem z
  have hne : F (realPt y) ≠ pole := by rw [rl_spec I hy]; exact OnePoint.coe_ne_infty _
  exact (Complex.continuous_re.tendsto _).comp ((N4_5.continuousAt_value hne).tendsto.comp h1)

theorem exists_dil (M : Moved F a b x W t A Z W' s A' Z') :
    ∃ r : ℝ, 0 < r ∧ EqOn (Z' ∘ dilation r) (F ∘ Z) (closure half) := by
  obtain ⟨r, c, hr, h⟩ := M.exists_aff
  have hxi : ∀ y, x ≤ y → y ∉ Icc a b := fun y hy hh =>
    absurd hh.2 (not_le.2 (M.beyond.trans_le hy))
  have hy0 : ∀ y, x ≤ y → y ≠ 0 := fun y hy => (M.land.1.trans_le hy).ne'
  have h1 : Tendsto (fun y => r * img W t y + c) (𝓝[>] x) (𝓝 c) := by
    have := ((M.land.lim M.one).const_mul r).add_const c
    simpa using this
  have hc : Tendsto (rl F) (𝓝[>] x) (𝓝 (rl F x)) :=
    ((rl_cont M.I x (hxi x le_rfl)).tendsto).mono_left
      (nhdsWithin_mono _ fun y hy => hxi y (le_of_lt hy))
  have hal : ∀ᶠ y in 𝓝[>] x, Al W' s (rl F y) ∧ img W' s (rl F y) = r * img W t y + c := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    have ha := M.land.alive M.one hy
    have hy' : x ≤ y := le_of_lt hy
    exact ⟨(M.al_iff (hxi y hy') (hy0 y hy')).2 ha, M.img_eq h (hxi y hy') (hy0 y hy') ha⟩
  have h2 : Tendsto (rl F) (𝓝[>] x) (𝓝[>] (rl F x)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨hc, ?_⟩
    filter_upwards [hal, hc.eventually (lt_mem_nhds M.land'.1)] with y hy hy1
    by_contra hle
    exact M.land'.dead M.two hy1 (not_lt.1 hle) hy.1
  have h3 : Tendsto (fun y => r * img W t y + c) (𝓝[>] x) (𝓝 0) :=
    ((M.land'.lim M.two).comp h2).congr' (hal.mono fun y hy => hy.2)
  have hc0 : c = 0 := tendsto_nhds_unique h1 h3
  subst hc0
  refine ⟨r, hr, ?_⟩
  rw [N17_2Chart.dilation_eq]
  exact h

theorem rl_onto (I : Incl F a b) {y y' : ℝ} (hy : y ≤ 0) (hy' : y' < rl F y) :
    ∃ z < y, rl F z = y' := by
  have hneg : ∀ z ≤ 0, z ∉ Icc a b := fun z hz h => absurd (I.apos.trans_le h.1) (not_lt.2 hz)
  obtain ⟨z₁, hz₁, hz₁'⟩ : ∃ z < y, rl F z < y' := by
    have h1 : Tendsto (fun z : ℝ => F (realPt z)) atBot (𝓝 pole) := by
      have h2 : Tendsto (fun z : ℝ => realPt z) atBot (𝓝[closure half] pole) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun z => realPt_mem z⟩
        have h3 : Tendsto (fun z : ℝ => (z : ℂ)) atBot (cobounded ℂ) := by
          rw [← tendsto_norm_atTop_iff_cobounded]
          simpa using tendsto_abs_atBot_atTop
        have h4 : Tendsto pt (cobounded ℂ) (𝓝 pole) := by
          rw [← pole_nhds]
          exact tendsto_comap
        exact h4.comp h3
      have h5 := (I.cont pole pole_mem).tendsto.comp h2
      rwa [I.top] at h5
    have h6 : Tendsto (fun z : ℝ => ((rl F z : ℝ) : ℂ)) atBot (cobounded ℂ) := by
      rw [← pole_nhds]
      refine tendsto_comap_iff.2 (h1.congr' ?_)
      filter_upwards [eventually_le_atBot 0] with z hz
      exact rl_spec I (hneg z hz)
    have h7 : Tendsto (fun z : ℝ => |rl F z|) atBot atTop := by
      have := tendsto_norm_atTop_iff_cobounded.2 h6
      simpa using this
    obtain ⟨z, hz, hz'⟩ := ((h7.eventually_gt_atTop |y'|).and (eventually_lt_atBot y)).exists
    refine ⟨z, hz', ?_⟩
    have h8 : rl F z < rl F y := rl_mono I (show z < a from (hz'.trans_le hy).trans I.apos)
      (show y < a from hy.trans_lt I.apos) hz'
    have h9 : rl F z ≤ 0 := rl_nonpos I (hz'.le.trans hy)
    have h10 : y' ≤ 0 := hy'.le.trans (rl_nonpos I hy)
    rw [abs_of_nonpos h9, abs_of_nonpos h10] at hz
    linarith
  have hsub : Icc z₁ y ⊆ (Icc a b)ᶜ := fun z hz => hneg z (hz.2.trans hy)
  obtain ⟨z, hz, he⟩ := intermediate_value_Icc hz₁.le ((rl_cont I).mono hsub) ⟨hz₁'.le, hy'.le⟩
  refine ⟨z, lt_of_le_of_ne hz.2 fun h => ?_, he⟩
  rw [h] at he
  exact hy'.ne he.symm

/-- **The images of the left force points are dilated.** -/
theorem posL_eq (M : Moved F a b x W t A Z W' s A' Z') {r : ℝ} (hr : 0 < r)
    (h : EqOn (Z' ∘ dilation r) (F ∘ Z) (closure half)) {y : ℝ} (hy : y ≤ 0) :
    posL W' s (rl F y) = r * posL W t y := by
  rw [N17_2Chart.dilation_eq] at h
  have hneg : ∀ z ≤ 0, z ∉ Icc a b := fun z hz h => absurd (M.I.apos.trans_le h.1) (not_lt.2 hz)
  have h1 := M.one.posL_lub hy
  have h2 := M.two.posL_lub (rl_nonpos M.I hy)
  have h3 : img W' s '' {z | z < rl F y ∧ Al W' s z} =
      (fun u => r * u) '' (img W t '' {z | z < y ∧ Al W t z}) := by
    ext u
    constructor
    · rintro ⟨z', ⟨hz', ha'⟩, rfl⟩
      obtain ⟨z, hz, rfl⟩ := rl_onto M.I hy hz'
      have hz0 := hz.trans_le hy
      have ha := (M.al_iff (hneg z hz0.le) hz0.ne).1 ha'
      refine ⟨_, ⟨z, ⟨hz, ha⟩, rfl⟩, ?_⟩
      rw [M.img_eq h (hneg z hz0.le) hz0.ne ha, add_zero]
    · rintro ⟨_, ⟨z, ⟨hz, ha⟩, rfl⟩, rfl⟩
      have hz0 := hz.trans_le hy
      refine ⟨rl F z, ⟨rl_mono M.I (show z < a from hz0.trans M.I.apos)
        (show y < a from hy.trans_lt M.I.apos) hz, (M.al_iff (hneg z hz0.le) hz0.ne).2 ha⟩, ?_⟩
      rw [M.img_eq h (hneg z hz0.le) hz0.ne ha, add_zero]
  rw [h3] at h2
  exact h2.unique ((OrderIso.mulLeft₀ r hr).isLUB_image'.2 h1)

end Moved

end IGBlueprint.Lib.N6_4Fin

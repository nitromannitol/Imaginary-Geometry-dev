import IGBlueprint.Lib.N5_3FinComp
import IGBlueprint.Lib.N5_3FinArms
import IGBlueprint.Lib.N5_3FinArg

/-! The total argument on a gap does not depend on the choice of the two charts. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
namespace IGBlueprint.Lib.N5_3Fin
open IGBlueprint N6_6Region

variable {σ : Side} {c d y : Curve} {p q p' q' : Pocket}

theorem dil_H {s : ℝ} (hs : 0 < s) {ζ : ℂ} (hζ : ζ ∈ QuantumZipper.H) : (s:ℂ) * ζ ∈ QuantumZipper.H := by
  show 0 < ((s:ℂ) * ζ).im
  rw [Complex.im_ofReal_mul]
  exact mul_pos hs hζ

/-- Positive scalings of the source and of the target do not change the calibrated argument. -/
theorem arg_transfer (hq : q.ofChord c) (hq' : q'.ofChord d) (hs : q'.side = q.side) {a s : ℝ}
    (ha : 0 < a) (hs0 : 0 < s)
    (he : ∀ ζ ∈ QuantumZipper.H, (a:ℂ) * localCoord q'.chart ζ = localCoord q.chart ((s:ℂ) * ζ))
    {ζ : ℂ} (hζ : ζ ∈ QuantumZipper.H) : q'.arg ζ = q.arg ((s:ℂ) * ζ) := by
  have fq := N4_5J.pocket_facts hq
  have fr := N4_5J.pocket_facts hq'
  have cq := hq.2.2.2.2.2.2.2.2.2
  have cr := hq'.2.2.2.2.2.2.2.2.2
  have hop : IsOpen QuantumZipper.H := QuantumZipper.isOpen_H
  have hconv : IsPreconnected QuantumZipper.H := (convex_halfSpace_im_gt 0).isPreconnected
  have hsc : Continuous fun z : ℂ => (s:ℂ) * z := by fun_prop
  have hd : ∀ z ∈ QuantumZipper.H, ArgOf (q.arg ((s:ℂ) * z)) (deriv (localCoord q'.chart) z) := by
    intro z hz
    have hz' := dil_H hs0 hz
    have h1 := ((fq.1.differentiableAt (hop.mem_nhds hz')).hasDerivAt).scomp z
      ((hasDerivAt_id z).const_mul (s:ℂ))
    have h2 := ((fr.1.differentiableAt (hop.mem_nhds hz)).hasDerivAt).const_mul (a:ℂ)
    have hev : (fun z => (a:ℂ) * localCoord q'.chart z) =ᶠ[𝓝 z]
        localCoord q.chart ∘ fun z => (s:ℂ) * id z := by
      filter_upwards [hop.mem_nhds hz] with w hw using he w hw
    have h3 := h2.unique (h1.congr_of_eventuallyEq hev)
    have ha0 : (a:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    have h4 : deriv (localCoord q'.chart) z =
        ((s / a : ℝ) : ℂ) * deriv (localCoord q.chart) ((s:ℂ) * z) := by
      simp only [smul_eq_mul, mul_one] at h3
      push_cast
      field_simp
      linear_combination h3
    rw [h4]
    have := N4_5X.argOf_mul (N4_5X.argOf_pos (div_pos hs0 ha)) (cq.1.2 _ hz')
    rwa [zero_add] at this
  have hcont : ContinuousOn (fun z => q.arg ((s:ℂ) * z)) QuantumZipper.H :=
    fq.2.2.2.2.comp hsc.continuousOn fun z hz => dil_H hs0 hz
  set x := q'.side.sign
  have hx : x ∈ q'.side.ray := sign_mem_ray _
  have hx' : s * x ∈ q.side.ray := by
    rw [← hs]
    show 0 < q'.side.sign * (s * x)
    rw [mul_left_comm]
    exact mul_pos hs0 hx
  have hne : (𝓝[QuantumZipper.H] (x : ℂ)).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.1 ?_
    rw [show closure QuantumZipper.H = {z : ℂ | 0 ≤ z.im} from Complex.closure_setOfPred_lt_im 0]
    simp
  have hsx : Tendsto (fun z : ℂ => (s:ℂ) * z) (𝓝[QuantumZipper.H] (x : ℂ))
      (𝓝[QuantumZipper.H] ((s * x : ℝ) : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun z hz => dil_H hs0 hz⟩
    push_cast
    exact (hsc.tendsto (x:ℂ)).mono_left nhdsWithin_le_nhds
  have h3 := (cr.2 x hx).sub ((cq.2 _ hx').comp hsx)
  rw [sub_zero] at h3
  have hconst := fun z (hz : z ∈ QuantumZipper.H) => N29_1.arg_lifts_sub_const hconv fr.2.2.2.2 hcont
    (fun t ht => ⟨cr.1.2 t ht, hd t ht⟩) hz hζ
  have h4 : q'.arg ζ - q.arg ((s:ℂ) * ζ) = 0 :=
    tendsto_nhds_unique (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall
      fun z hz => (hconst z hz).symm)) h3
  linarith

theorem ray_dil {t : Side} {x a : ℝ} (ha : 0 < a) (hx : x ∈ t.ray) : a * x ∈ t.ray := by
  show 0 < t.sign * (a * x)
  rw [mul_left_comm]
  exact mul_pos ha hx

/-- **The gap charts do not depend on the choices, up to a scaling.** -/
theorem gap_transfer_chart (hc : Good c) (h : Pasted c y σ) (hp : p.ofChord c) (hs : p.side = σ)
    (hq : q.ofChord (p.branch y)) (hqs : q.side = σ.opp) (hp' : p'.ofChord c) (hs' : p'.side = σ)
    (hq' : q'.ofChord (p'.branch y)) (hqs' : q'.side = σ.opp) (hcell : cell p' q' = cell p q) :
    ∃ s : ℝ, 0 < s ∧ EqOn (p.chart ∘ q.chart ∘ dilation s) (p'.chart ∘ q'.chart) (closure half) := by
  have hf := h.2.2.2.1 p hp hs
  have hf' := h.2.2.2.1 p' hp' hs'
  have hray := sign_mem_ray σ.opp
  have hoff : ∀ t ∈ q'.side.ray, p'.chart (q'.chart (realPt t)) ∉ y.trace := fun t ht =>
    avoid_closed hc h hp' hs' (chart_closed hq' (N9_8.realPt_mem_closure_half _))
      (Set.disjoint_left.1 hq'.2.2.2.2.2.2.1 ⟨_, ⟨_, ht, rfl⟩, rfl⟩)
  have hoffq : ∀ t ∈ q.side.ray, p.chart (q.chart (realPt t)) ∉ y.trace := fun t ht =>
    avoid_closed hc h hp hs (chart_closed hq (N9_8.realPt_mem_closure_half _))
      (Set.disjoint_left.1 hq.2.2.2.2.2.2.1 ⟨_, ⟨_, ht, rfl⟩, rfl⟩)
  have hsub' : onSphere q'.dom ⊆ half := (dom_in hq').trans sdiff_subset
  have hsub : onSphere q.dom ⊆ half := (dom_in hq).trans sdiff_subset
  set w := p'.chart (q'.chart (realPt σ.opp.sign)) with hw
  have hb' : q'.chart (realPt σ.opp.sign) ∈ q'.base := ⟨_, ⟨_, hqs'.symm ▸ hray, rfl⟩, rfl⟩
  have hwy : w ∉ y.trace := hoff _ (hqs'.symm ▸ hray)
  have hwc : w ∈ c.trace := by
    refine shore_image hp' (subset_closure ?_)
    have := hq'.2.2.2.2.2.1 hb'
    rw [hqs'] at this
    rwa [hs']
  have hwcl : w ∈ closure (cell p q) := by
    rw [← hcell]
    exact ((chart_cont hp').mono (closure_mono hsub')).image_closure
      (mem_image_of_mem _ (base_closure hq' hb'))
  have hcl : closure (cell p q) ⊆ p.chart '' closure (onSphere q.dom) :=
    closure_minimal (image_mono subset_closure)
      (isClosed_closure.isCompact.image_of_continuousOn
        ((chart_cont hp).mono (closure_mono hsub))).isClosed
  obtain ⟨u, hu, hue⟩ := hcl hwcl
  obtain ⟨x, hx, hxe⟩ : ∃ x ∈ σ.opp.ray, p.chart (q.chart (realPt x)) = w := by
    rcases closed_cases hq hu with h1 | h1 | ⟨t, -, h1⟩
    · exact ((cell_off hc h hp hs hq (mem_image_of_mem _ h1)).2 (Or.inl (hue.symm ▸ hwc))).elim
    · obtain ⟨_, ⟨x, hx, rfl⟩, e⟩ := h1
      exact ⟨x, hqs ▸ hx, by rw [e, hue]⟩
    · exact (hwy (hue ▸ h1 ▸ N6_6Compose.map_branch hp h.2.1 hf (N9_8.run_mem_trace _ t))).elim
  obtain ⟨hx1, hx2⟩ := ray_eq _ hx
  refine ⟨|x|, hx2, ?_⟩
  have hc1 := PocketExist.stripChart_dil (cell_chart (y := y) hp hq) hx2
  have hc2 := cell_chart (y := y) hp' hq'
  rw [hcell] at hc2
  have hmap : ∀ t : ℝ, PocketExist.dilChart (p.chart ∘ q.chart) |x| (realPt t) =
      p.chart (q.chart (realPt (|x| * t))) := fun t => by
    rw [PocketExist.dilChart_of (N9_8.realPt_mem_closure_half _), N61_1.dilation_realPt]
    rfl
  refine EqOn.trans (f₂ := PocketExist.dilChart (p.chart ∘ q.chart) |x|)
    (fun z hz => (PocketExist.dilChart_of (f := p.chart ∘ q.chart) hz).symm) ?_
  refine N6_6.eqOn_of_signs (f := PocketExist.dilChart (p.chart ∘ q.chart) |x|) (σ := σ.opp.sign)
    (T := y.trace) (N6_6.sign_mul_self _)
    hc1.1.1 hc2.1.1 hc2.2 (fun u hu => by
      rintro rfl; exact N17_2Comp.pole_not_mem_half (cell_off hc h hp hs hq hu).1)
    (fun t ht => ?_) (fun t ht => ?_) (fun t ht => ?_) (fun t ht => ?_) ?_ ?_
  · rw [hmap]; exact hoffq _ (hqs.symm ▸ ray_dil hx2 ht)
  · rw [hmap]
    refine N6_6Compose.map_branch hp h.2.1 hf (N6_6Compose.opp_mem hq ?_)
    rw [hqs, mul_left_comm]
    exact mul_neg_of_pos_of_neg hx2 ht
  · exact hoff _ (hqs'.symm ▸ ht)
  · exact N6_6Compose.map_branch hp' h.2.1 hf' (N6_6Compose.opp_mem hq' (by rwa [hqs']))
  · show p'.chart (q'.chart (pt 0)) ∈ y.trace
    rw [chart_zero hq']
    exact N6_6Compose.map_branch hp' h.2.1 hf' (N9_8.run_mem_trace _ _)
  · rw [hmap, mul_comm, ← hx1, hxe]
    rfl

/-- **The gap readings do not depend on the charts.** -/
theorem gap_transfer (hc : Good c) (h : Pasted c y σ) (hp : p.ofChord c) (hs : p.side = σ)
    (hq : q.ofChord (p.branch y)) (hqs : q.side = σ.opp) (hp' : p'.ofChord c) (hs' : p'.side = σ)
    (hq' : q'.ofChord (p'.branch y)) (hqs' : q'.side = σ.opp) {ζ ζ' : ℂ} (hζ : ζ ∈ QuantumZipper.H)
    (hζ' : ζ' ∈ QuantumZipper.H) (e : p.chart (q.chart (pt ζ)) = p'.chart (q'.chart (pt ζ'))) :
    (∃ s : ℝ, 0 < s ∧ ζ = s * ζ') ∧ p.arg (localCoord q.chart ζ) + q.arg ζ =
      p'.arg (localCoord q'.chart ζ') + q'.arg ζ' := by
  have hcm : p.chart (q.chart (pt ζ)) ∈ cell p q :=
    mem_image_of_mem _ (dom_image hq (N4_5.pt_mem_half hζ))
  have hcm' : p.chart (q.chart (pt ζ)) ∈ cell p' q' := by
    rw [e]; exact mem_image_of_mem _ (dom_image hq' (N4_5.pt_mem_half hζ'))
  have hcell : cell p' q' = cell p q := Subset.antisymm
    (cell_max h hp hs hq (cell_region hp' hq').2.isPreconnected (cell_off hc h hp' hs' hq')
      ⟨_, hcm', hcm⟩)
    (cell_max h hp' hs' hq' (cell_region hp hq).2.isPreconnected (cell_off hc h hp hs hq)
      ⟨_, hcm, hcm'⟩)
  have hd : p'.dom = p.dom := by
    have := region_eq (dom_region hp') (dom_region hp) (dom_in hp') (dom_in hp) (dom_closed hp')
      (dom_closed hp) ⟨_, cell_sub hp' hq' hcm', cell_sub hp hq hcm⟩
    exact SetLike.coe_injective (Set.image_injective.mpr OnePoint.coe_injective this)
  obtain ⟨a, ha, hea⟩ := same_disk hc hp' hp hd
  obtain ⟨s, hs0, hes⟩ := gap_transfer_chart hc h hp hs hq hqs hp' hs' hq' hqs' hcell
  have dcl : ∀ {r : ℝ}, 0 < r → ∀ {z}, z ∈ closure half → dilation r z ∈ closure half :=
    fun {r} hr {z} hz => PocketExist.mapsTo_dil_closure hr hz
  have hqq : EqOn (q.chart ∘ dilation s) (dilation a ∘ q'.chart) (closure half) := fun z hz =>
    chart_inj hp (chart_closed hq (dcl hs0 hz)) (dcl ha (chart_closed hq' hz))
      ((hes hz).trans (hea (chart_closed hq' hz)))
  have hqa : ∀ z ∈ QuantumZipper.H, (a:ℂ) * localCoord q'.chart z = localCoord q.chart ((s:ℂ) * z) := by
    intro z hz
    have h1 := hqq (N6_1.pt_mem_closure_half' (le_of_lt hz))
    have h2 := congrArg value h1
    have h3 : q'.chart (pt z) = pt (localCoord q'.chart z) := (N17_2Chart.pt_value (upper_finite hq' hz)).symm
    change value (q.chart (pt ((s:ℂ) * z))) = value (dilation a (q'.chart (pt z))) at h2
    rw [h3] at h2
    exact h2.symm
  have hpa : ∀ z ∈ QuantumZipper.H, ((1:ℝ):ℂ) * localCoord p'.chart z = localCoord p.chart ((a:ℂ) * z) := by
    intro z hz
    rw [Complex.ofReal_one, one_mul]
    exact congrArg value (hea (N6_1.pt_mem_closure_half' (le_of_lt hz)))
  have hζe : ζ = s * ζ' := by
    have h1 : p.chart (q.chart (pt ζ)) = p.chart (q.chart (dilation s (pt ζ'))) :=
      e.trans (hes (N6_1.pt_mem_closure_half' (le_of_lt hζ'))).symm
    have hz := N6_1.pt_mem_closure_half' (le_of_lt hζ)
    have hz' := dcl hs0 (N6_1.pt_mem_closure_half' (le_of_lt hζ'))
    exact OnePoint.coe_injective
      (chart_inj hq hz hz' (chart_inj hp (chart_closed hq hz) (chart_closed hq hz') h1))
  refine ⟨⟨s, hs0, hζe⟩, ?_⟩
  have h1 := arg_transfer hq hq' (hqs'.trans hqs.symm) ha hs0 hqa hζ'
  have h2 := arg_transfer hp hp' (hs'.trans hs.symm) one_pos ha hpa ((N4_5J.pocket_facts hq').2.1 hζ')
  rw [h1, h2, hqa _ hζ', hζe]

end IGBlueprint.Lib.N5_3Fin

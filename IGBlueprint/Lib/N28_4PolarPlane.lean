import IGBlueprint.Lib.N29_1InteriorEvent
import IGBlueprint.Lib.ArcNonconstancy
import IGBlueprint.Lib.N21_3Adm
import IGBlueprint.Lib.RadSewB

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal Real Classical

/-! Zero area of the radial tips passes to the plane ray. -/

namespace IGBlueprint.Lib.N28_4.PolarPieces

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1

/-- Points of the window images, read through the measurable tip. -/
def tipNear (m : ℕ) : Set (Angle × ℂ) :=
  ⋂ n : ℕ, ⋃ q : ℚ, ⋃ (_ : (q : ℝ) ∈ Icc (1 / ((m : ℝ) + 2)) ((m : ℝ) + 2)),
    {x : Angle × ℂ | ‖N20_1T.tipM (q : ℝ).toNNReal x.1 - x.2‖ < 1 / ((n : ℝ) + 1)}

theorem measurableSet_tipNear (m : ℕ) : MeasurableSet (tipNear m) := by
  refine MeasurableSet.iInter fun n => MeasurableSet.iUnion fun q =>
    MeasurableSet.iUnion fun _ => ?_
  exact measurableSet_lt
    (((N20_1T.measurable_tipM _).comp measurable_fst).sub measurable_snd).norm measurable_const

def AreaDriverEvent : Set Angle := {g | ∀ m : ℕ, volume (Prod.mk g ⁻¹' tipNear m) = 0}

theorem measurableSet_areaDriverEvent : MeasurableSet AreaDriverEvent := by
  have he : AreaDriverEvent = ⋂ m : ℕ, {g | volume (Prod.mk g ⁻¹' tipNear m) = 0} := by
    ext g
    simp [AreaDriverEvent]
  rw [he]
  exact MeasurableSet.iInter fun m =>
    measurable_measure_prodMk_left (measurableSet_tipNear m) (measurableSet_singleton 0)

theorem areaEvent_iff {r : Radial} (hW : Continuous r.W) (hv : r.valid) (hl : r.life = ⊤) :
    r.W ∈ AreaDriverEvent ↔ volume (r.tip '' Ioi 0) = 0 := by
  have hc : Continuous r.tip := by
    have he : {t : ℝ≥0 | (t : ℝ≥0∞) < r.life} = univ := by ext t; simp [hl]
    exact continuousOn_univ.1 (he ▸ hv.1)
  let f := fun x : ℝ => r.tip x.toNNReal
  have hf : Continuous f := hc.comp continuous_real_toNNReal
  have htip : ∀ q : ℚ, N20_1T.tipM (q : ℝ).toNNReal r.W = f q := fun q =>
    N20_1T.tipM_eq hW (hv.2 _ (by rw [hl]; exact ENNReal.coe_lt_top))
  have hsec : ∀ m : ℕ, Prod.mk r.W ⁻¹' tipNear m =
      f '' Icc (1 / ((m : ℝ) + 2)) ((m : ℝ) + 2) := by
    intro m
    set L : ℝ := 1 / ((m : ℝ) + 2) with hL
    set U : ℝ := (m : ℝ) + 2 with hU
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hLU : L < U := by
      have h1 : L < 1 := by
        rw [hL, div_lt_one (by positivity)]
        linarith
      have h2 : 1 ≤ U := by rw [hU]; linarith
      exact h1.trans_le h2
    ext z
    simp only [tipNear, preimage_iInter, preimage_iUnion, mem_iInter, mem_iUnion, mem_preimage,
      mem_setOf_eq, exists_prop]
    constructor
    · intro h
      have hcl : IsClosed (f '' Icc L U) := (isCompact_Icc.image hf).isClosed
      rw [← hcl.closure_eq, Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      obtain ⟨q, hq, hlt⟩ := h n
      refine ⟨f q, mem_image_of_mem f hq, ?_⟩
      rw [dist_comm, dist_eq_norm, ← htip q]
      exact hlt.trans hn
    · rintro ⟨x, hx, rfl⟩ n
      let V := {y : ℝ | ‖f y - f x‖ < 1 / ((n : ℝ) + 1)}
      have hVo : IsOpen V := isOpen_lt (hf.sub continuous_const).norm continuous_const
      have hxV : x ∈ V := by
        change ‖f x - f x‖ < 1 / ((n : ℝ) + 1)
        rw [sub_self, norm_zero]
        positivity
      have hxc : x ∈ closure (Ioo L U) := by
        rw [closure_Ioo hLU.ne]
        exact hx
      have hne : (V ∩ Ioo L U).Nonempty := mem_closure_iff.1 hxc V hVo hxV
      obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_mem_open (hVo.inter isOpen_Ioo) hne
      refine ⟨q, Ioo_subset_Icc_self hq.2, ?_⟩
      rw [htip q]
      exact hq.1
  have hcover : r.tip '' Ioi 0 = ⋃ m : ℕ, f '' Icc (1 / ((m : ℝ) + 2)) ((m : ℝ) + 2) := by
    ext z
    simp only [mem_iUnion]
    constructor
    · rintro ⟨t, ht, rfl⟩
      have ht' : 0 < (t : ℝ) := ht
      obtain ⟨m, hm⟩ := exists_nat_gt (max (t : ℝ) (1 / (t : ℝ)))
      refine ⟨m, (t : ℝ), ⟨?_, ?_⟩, ?_⟩
      · have h1 : 1 / (t : ℝ) < (m : ℝ) + 2 := by
          linarith [le_max_right (t : ℝ) (1 / (t : ℝ))]
        rw [div_le_iff₀ (by positivity)]
        have := (div_lt_iff₀ ht').1 h1
        nlinarith
      · linarith [le_max_left (t : ℝ) (1 / (t : ℝ))]
      · change r.tip (t : ℝ).toNNReal = r.tip t
        rw [Real.toNNReal_coe]
    · rintro ⟨m, x, hx, rfl⟩
      have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx.1
      exact ⟨x.toNNReal, Real.toNNReal_pos.2 hx0, rfl⟩
  rw [hcover, measure_iUnion_null_iff]
  change (∀ m : ℕ, volume (Prod.mk r.W ⁻¹' tipNear m) = 0) ↔ _
  simp only [hsec]

theorem recip_area_null {q ρ μ : ℝ} (hq : 0 < q) (hρ : -2 < ρ)
    (hdisk : ∀ w x, x ∈ Icc (0 : ℝ) (2*Real.pi) →
      ∀ᵐ r ∂OneRadial q ρ (-μ) w x, volume (r.tip '' Ioi 0) = 0)
    {w v : ℝ} (hx : v+2*Real.pi-w ∈ Icc 0 (2*Real.pi)) :
    radial q (-μ) (CircleWord.reciprocal w v ρ)
      ((fun r : Radial => r.W) ⁻¹' AreaDriverEventᶜ) = 0 := by
  have hm := N20_1R.measurable_W
  have hS := measurableSet_areaDriverEvent.compl
  calc
    _ = ((radial q (-μ) (CircleWord.reciprocal w v ρ)).map Radial.W) AreaDriverEventᶜ :=
      (Measure.map_apply hm hS).symm
    _ = ((OneRadial q ρ (-μ) w (v+2*Real.pi-w)).map Radial.W) AreaDriverEventᶜ := by
      rw [N20_1R.REC q ρ (-μ) w v hρ hx]
    _ = OneRadial q ρ (-μ) w (v+2*Real.pi-w) (Radial.W ⁻¹' AreaDriverEventᶜ) :=
      Measure.map_apply hm hS
    _ = 0 := by
      refine measure_eq_zero_iff_ae_notMem.2 ?_
      filter_upwards [hdisk w _ hx, N20_1G.good hq hρ hx] with r hr hg
      exact fun h => h ((areaEvent_iff hg.2.2.1 hg.2.1 hg.1).2 hr)

/-- A stationary whole-plane law whose disk tips have zero area has null radial tips
at every rational cut. -/
theorem ae_inward_area {q ρ μ : ℝ} (hq : 0 < q) (hρ : -2 < ρ) {P : Measure PlaneRay}
    (hP : PlaneLaw q ρ μ P)
    (hdisk : ∀ w x, x ∈ Icc (0 : ℝ) (2*Real.pi) →
      ∀ᵐ r ∂OneRadial q ρ (-μ) w x, volume (r.tip '' Ioi 0) = 0) :
    ∀ᵐ a ∂P, ∀ s : ℚ, volume ((a.inward (s : ℝ)).tip '' Ioi 0) = 0 := by
  obtain ⟨-, hgen, hall⟩ := hP
  refine ae_all_iff.2 fun s => ?_
  obtain ⟨-, -, hR⟩ := hall (s : ℝ)
  obtain ⟨-, -, -, -, hK⟩ := hR
  let B : Set Radial := Radial.W ⁻¹' AreaDriverEventᶜ
  have hBm : MeasurableSet B := N20_1R.measurable_W measurableSet_areaDriverEvent.compl
  have h1 := hK univ B MeasurableSet.univ hBm
  have hnull : P {a | a.inward (s : ℝ) ∈ B} = 0 := by
    have he : {a : PlaneRay | a.inward (s : ℝ) ∈ B} =
        {a | a.record ρ (s : ℝ) ∈ univ ∧ a.inward (s : ℝ) ∈ B} := by ext a; simp
    rw [he]
    refine h1.trans ?_
    rw [preimage_univ, Measure.restrict_univ, lintegral_congr_ae (g := fun _ => 0) ?_, lintegral_zero]
    filter_upwards [hgen] with a ha
    obtain ⟨-, -, -, hs⟩ := ha.1 (s : ℝ)
    have hX := (hs (s : ℝ) le_rfl).1
    have hx : a.v (s : ℝ) + 2*Real.pi - a.w (s : ℝ) ∈ Icc 0 (2*Real.pi) := by
      unfold PlaneRay.v
      unfold fullTurn at hX
      constructor <;> linarith [hX.1, hX.2]
    exact recip_area_null hq hρ hdisk hx
  have hae : ∀ᵐ a ∂P, a.inward (s : ℝ) ∉ B := measure_eq_zero_iff_ae_notMem.1 hnull
  filter_upwards [hae, hgen] with a ha hg
  obtain ⟨hc, hv, hl⟩ := inward_good_at hg.1 (s : ℝ)
  refine (areaEvent_iff hc hv hl).1 ?_
  by_contra hn
  exact ha hn

/-- The part of the ray after time `s` outside the past trace is a conformal image of
disk tips. -/
theorem area_after {a : PlaneRay} (hg : a.generated) (s : ℝ)
    (h0 : volume ((a.inward s).tip '' Ioi 0) = 0) :
    volume (a.η '' Ioi s \ a.trace s) = 0 := by
  set f := a.inv s with hfdef
  set r := a.inward s with hrdef
  have hat : a.atTip s := by
    obtain ⟨-, -, -, hs⟩ := hg s
    exact (hs s le_rfl).2.1
  have hE : Extended f disc (unboundedComp (a.trace s)) := hat.1.1
  have hpole : f (pt 0) = pole := hat.1.2.1
  have hK : IsCompact (a.trace s) := by
    obtain ⟨-, -, hη, -⟩ := hg s
    have hcl : IsClosed (a.trace s) := N21_3.isClosed_trace a s (hg s).1 hη
    have h1 : Tendsto a.η atBot (𝓝 0) := (hg s).1
    obtain ⟨S, hS⟩ := (atBot_basis.tendsto_iff Metric.nhds_basis_ball).1 h1 1 one_pos
    have hc : IsCompact (a.η '' Icc (min S s) s) :=
      isCompact_Icc.image_of_continuousOn (hη.mono Icc_subset_Iic_self)
    refine ((isCompact_closedBall (0 : ℂ) 1).union hc).of_isClosed_subset hcl ?_
    rintro y (rfl | ⟨u, hu, rfl⟩)
    · exact Or.inl (mem_closedBall_self zero_le_one)
    by_cases huS : u ≤ min S s
    · exact Or.inl (ball_subset_closedBall (hS.2 u (huS.trans (min_le_left _ _))))
    · exact Or.inr ⟨u, ⟨(not_le.1 huS).le, hu⟩, rfl⟩
  have hfront : ∀ z ∈ closure D, z ∉ D → f (pt z) ∈ pt '' a.trace s := by
    intro z hz hzD
    have hz1 : ‖z‖ = 1 := by
      rw [D, closure_ball _ one_ne_zero, mem_closedBall_zero_iff] at hz
      exact hz.antisymm (not_lt.1 fun h => hzD (mem_ball_zero_iff.2 h))
    have hzc : pt z ∈ unitCircle := ⟨z, mem_sphere_zero_iff_norm.2 hz1, rfl⟩
    have h1 := ArcNonconstancy.mapsTo_frontier hE hzc
    have hO : IsOpen ((pt '' a.trace s)ᶜ : Set Sph) :=
      (hK.image OnePoint.continuous_coe).isClosed.isOpen_compl
    by_contra hn
    have hn' : f (pt z) ∈ (pt '' a.trace s)ᶜ := hn
    have hCo : IsOpen (connectedComponentIn (pt '' a.trace s)ᶜ (f (pt z))) :=
      hO.connectedComponentIn
    have hmem := mem_connectedComponentIn hn'
    obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.1 h1.1 _ hCo hmem
    have heq : unboundedComp (a.trace s) =
        connectedComponentIn (pt '' a.trace s)ᶜ (f (pt z)) := by
      unfold unboundedComp at hy2 ⊢
      rw [connectedComponentIn_eq hy2, ← connectedComponentIn_eq hy1]
    apply h1.2
    have ho : IsOpen (unboundedComp (a.trace s)) := by
      unfold unboundedComp
      exact hO.connectedComponentIn
    rw [ho.interior_eq, heq]
    exact hmem
  obtain ⟨hW, -, -⟩ := inward_good_at hg s
  let g : ℂ → ℂ := fun z => value (f (pt z))
  set M : Set ℂ := r.tip '' Ioi 0 ∩ (D \ {0}) with hM
  have hne : ∀ z ∈ D, z ≠ 0 → f (pt z) ≠ pole := by
    intro z hz hz0 h
    have h2 := hE.1.2.2.1.injOn (mem_image_of_mem pt hz)
      (mem_image_of_mem pt (mem_ball_self one_pos)) (h.trans hpole.symm)
    exact hz0 (OnePoint.coe_injective h2)
  have hd : DifferentiableOn ℝ g M := by
    intro z hz
    have h : DifferentiableAt ℂ g z :=
      hE.1.2.2.2.2 z (mem_image_of_mem pt hz.2.1) (hne z hz.2.1 hz.2.2)
    exact (h.restrictScalars ℝ).differentiableWithinAt
  have hnull : volume (g '' M) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hd
      (measure_mono_null inter_subset_left h0)
  refine measure_mono_null ?_ hnull
  rintro y ⟨⟨u, hu, rfl⟩, hy⟩
  have hsu : s < u := hu
  set t : ℝ≥0 := (u - s).toNNReal with ht
  have htpos : 0 < t := Real.toNNReal_pos.2 (sub_pos.2 hsu)
  have hst : s + (t : ℝ) = u := by
    rw [ht, Real.coe_toNNReal _ (sub_pos.2 hsu).le]
    ring
  obtain ⟨-, -, -, hs⟩ := hg u
  have hstep := (hs s hsu.le).2.2.2 t hst.le
  have htipval : f (pt (r.tip t)) = pt (a.η u) := by
    rw [← hst]
    exact hstep.2.1
  have htipc : r.tip t ∈ closure D :=
    RadSew.radialInv_mem_closure hW hstep.1.1 (RadSew.mem_closure_D_cis _)
  have htipD : r.tip t ∈ D := by
    by_contra hn
    obtain ⟨x, hx, hxy⟩ := hfront _ htipc hn
    rw [htipval] at hxy
    exact hy (OnePoint.coe_injective hxy ▸ hx)
  have htip0 : r.tip t ≠ 0 := by
    intro h
    rw [h, hpole] at htipval
    exact OnePoint.infty_ne_coe _ htipval
  refine ⟨r.tip t, ⟨mem_image_of_mem _ htpos, htipD, htip0⟩, ?_⟩
  change value (f (pt (r.tip t))) = a.η u
  rw [htipval]
  rfl

/-- (B) Restarts carry zero area to the plane ray. -/
theorem plane_area {q ρ μ : ℝ} (hq : 0 < q) (hρ : -2 < ρ) {P : Measure PlaneRay}
    (hP : PlaneLaw q ρ μ P)
    (hdisk : ∀ w x, x ∈ Icc (0 : ℝ) (2*Real.pi) →
      ∀ᵐ r ∂OneRadial q ρ (-μ) w x, volume (r.tip '' Ioi 0) = 0) :
    ∀ᵐ a ∂P, volume (range a.η) = 0 := by
  filter_upwards [hP.2.1, ae_inward_area hq hρ hP hdisk] with a ha h0
  have hg := ha.1
  have hsub : range a.η ⊆ {0} ∪ ⋃ s : ℚ, (a.η '' Ioi (s : ℝ) \ a.trace s) := by
    rintro y ⟨u, rfl⟩
    by_cases hy : a.η u = 0
    · exact Or.inl hy
    refine Or.inr (mem_iUnion.2 ?_)
    have h1 : Tendsto a.η atBot (𝓝 0) := (hg 0).1
    obtain ⟨S, hS⟩ := (atBot_basis.tendsto_iff Metric.nhds_basis_ball).1 h1 ‖a.η u‖
      (norm_pos_iff.2 hy)
    obtain ⟨s, hs⟩ := exists_rat_lt (min S u)
    refine ⟨s, ⟨u, hs.trans_le (min_le_right _ _), rfl⟩, ?_⟩
    rintro (h | ⟨v, hv, hvu⟩)
    · exact hy h
    have h2 := hS.2 v (le_trans hv (hs.le.trans (min_le_left _ _)))
    rw [mem_ball_zero_iff, hvu] at h2
    exact lt_irrefl _ h2
  refine measure_mono_null hsub (measure_union_null (measure_singleton _) ?_)
  exact measure_iUnion_null fun s => area_after hg s (h0 s)

end IGBlueprint.Lib.N28_4.PolarPieces

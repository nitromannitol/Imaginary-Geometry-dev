import IGBlueprint.Lib.N11_4TrimFirstSep
import IGBlueprint.Lib.N11_4TrimLine
import IGBlueprint.Lib.N11_4ChartChange
import IGBlueprint.Lib.N11_4MiddleDomain
import IGBlueprint.Lib.N11_4TrimAltParts
import IGBlueprint.Lib.N16_1FinMob
import IGBlueprint.Lib.N14_2FinReturn

/-!
# Node 11.4, part (A) of the common chart: the chart of the capped part

The capped part is the component of the base point in the half plane without the path, the two flanks,
the two gate segments and the closed cap.  All of these, together with the image of the line under the
chord's own chart, form one compact, connected, locally connected set which meets the outside of the
half plane, so the component has a chart with continuous boundary values.  The image of the line joins
the tip of the path to the goal, hence nothing is asked about the start of the path.

The changes of chart from it to the chord's chart and to the alternative chord's chart are continuous on
the closed half plane; a preimage of the tip is moved to `0` and a point of the cap to infinity.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N11_4

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg IGBlueprint.Lib.N11_4W IGBlueprint.Lib.N11_4F

/-! ## Compact connected locally connected sets -/

private structure Lump (T : Set Sph) : Prop where
  compact : IsCompact T
  connected : IsConnected T
  locConn : SphereRiemann.LocConn T

private theorem Lump.union {A B : Set Sph} (hA : Lump A) (hB : Lump B) (h : (A ∩ B).Nonempty) :
    Lump (A ∪ B) :=
  ⟨hA.compact.union hB.compact, hA.connected.union h hB.connected,
    HydroTrack.locConn_union hA.compact.isClosed hB.compact.isClosed hA.locConn hB.locConn⟩

private theorem lump_interval {f : unitInterval → Sph} (hf : Continuous f) : Lump (range f) :=
  ⟨isCompact_range hf, isConnected_range hf, locConn_range hf⟩

private theorem lump_curve (c : Curve) : Lump c.trace := by
  have e : c.trace = range fun t : unitInterval => c.run t := image_eq_range _ _
  rw [e]
  exact lump_interval ((N17_2Window.continuous_run c).comp continuous_subtype_val)

private theorem lump_disc (e : End) {r : ℝ} (hr : 0 < r) :
    Lump (e.turn '' (pt '' closedBall (0 : ℂ) r)) := by
  set B := closedBall (0 : ℂ) r with hB
  have : CompactSpace B := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have : LocallyPathConnectedSpace B := (convex_closedBall (0 : ℂ) r).locallyPathConnectedSpace
  have : ConnectedSpace B :=
    Subtype.connectedSpace ((convex_closedBall (0 : ℂ) r).isConnected (nonempty_closedBall.2 hr.le))
  set f : B → Sph := fun w => e.turn (pt w.1) with hf
  have hfc : Continuous f :=
    (continuous_turn e).comp (OnePoint.continuous_coe.comp continuous_subtype_val)
  have himg : e.turn '' (pt '' B) = range f := by
    rw [image_image]
    exact image_eq_range _ _
  rw [himg]
  refine ⟨isCompact_range hfc, isConnected_range hfc, ?_⟩
  have hq : IsQuotientMap (rangeFactorization f) :=
    IsQuotientMap.of_surjective_continuous rangeFactorization_surjective hfc.rangeFactorization
  have := hq.locallyConnectedSpace
  exact SphereRiemann.locConn_of_locallyConnectedSpace _

/-! ## The closed cap -/

private theorem closure_low (h : ℝ) :
    closure {p : Sph | low h p} = pt '' closedBall (0 : ℂ) (Real.exp h) := by
  have hr := Real.exp_pos h
  have hpt : Continuous pt := OnePoint.continuous_coe
  refine Subset.antisymm (closure_minimal ?_ ((isCompact_closedBall _ _).image hpt).isClosed) ?_
  · rintro p (rfl | ⟨hp, hl⟩)
    · exact ⟨0, mem_closedBall_self hr.le, rfl⟩
    · obtain ⟨w, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hp
      refine ⟨w, mem_closedBall_zero_iff.2 ?_, rfl⟩
      by_cases hw : w = 0
      · rw [hw, norm_zero]; exact hr.le
      have hn : 0 < ‖w‖ := norm_pos_iff.2 hw
      have h' : Real.log ‖w‖ < h := hl
      exact ((Real.log_lt_iff_lt_exp hn).1 h').le
  · rw [← closure_ball (0 : ℂ) hr.ne']
    refine (image_closure_subset_closure_image hpt).trans (closure_mono ?_)
    rintro _ ⟨w, hw, rfl⟩
    by_cases h0 : w = 0
    · exact Or.inl (by rw [h0])
    refine Or.inr ⟨OnePoint.coe_ne_infty w, ?_⟩
    change Real.log ‖w‖ < h
    exact (Real.log_lt_iff_lt_exp (norm_pos_iff.2 h0)).2 (mem_ball_zero_iff.1 hw)

private theorem closure_near_eq (e : End) (d : ℝ) :
    closure (e.near d) = e.turn '' (pt '' closedBall (0 : ℂ) (Real.exp (-d))) := by
  let T : Sph ≃ₜ Sph :=
    { toFun := e.turn
      invFun := e.turn
      left_inv := fun p => turn_turn_end e p
      right_inv := fun p => turn_turn_end e p
      continuous_toFun := continuous_turn e
      continuous_invFun := continuous_turn e }
  have h1 : e.near d = T ⁻¹' {p : Sph | low (-d) p} := rfl
  rw [h1, ← T.preimage_closure, closure_low]
  ext p
  constructor
  · intro hp
    exact ⟨e.turn p, hp, turn_turn_end e p⟩
  · rintro ⟨q, hq, rfl⟩
    show e.turn (e.turn q) ∈ pt '' closedBall (0 : ℂ) (Real.exp (-d))
    rwa [turn_turn_end]

/-! ## The boundary of the half plane and its automorphisms -/

private theorem bline_mem (t : ℝ) : realPt t ∈ closure half \ half := by
  refine ⟨Lib.N4_5.pt_mem_closure_half (by simp), ?_⟩
  rintro ⟨w, hw, h⟩
  have h' : w = (t : ℂ) := OnePoint.coe_injective h
  rw [h'] at hw
  have h0 : (0 : ℝ) < (t : ℂ).im := hw
  simp at h0

private theorem line_cases {p : Sph} (hp : p ∈ closure half \ half) :
    p = pole ∨ ∃ a : ℝ, p = realPt a := by
  by_cases h : p = pole
  · exact Or.inl h
  obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 h
  have him : 0 ≤ z.im := IGBlueprint.Lib.N10_7.im_nonneg_of_mem_closure_half hp.1
  have h0 : z.im = 0 := le_antisymm (not_lt.1 fun k => hp.2 ⟨z, k, rfl⟩) him
  exact Or.inr ⟨z.re, congrArg pt (Complex.ext (by simp) (by simpa using h0))⟩

private theorem exists_mob {q r : Sph} (hq : q ∈ closure half \ half) (hr : r ∈ closure half \ half)
    (h : q ≠ r) : ∃ m : SphereMap, IGBlueprint.Lib.N16_1Fin.Mob m ∧ m (pt 0) = q ∧ m pole = r := by
  have ex0 : exchange (pt 0) = pole := by
    show dilation (-1) (invert (pt 0)) = pole
    have h' : invert (pt 0) = pole := by
      show (if (0 : ℂ) = 0 then pole else pt (0 : ℂ)⁻¹) = pole
      exact if_pos rfl
    rw [h']; rfl
  have ex1 : exchange pole = pt 0 := by
    have := N3_2.exchange_exchange (pt 0)
    rwa [ex0] at this
  have tz : ∀ a : ℝ, translate (a : ℂ) (pt 0) = realPt a := fun a => by
    rw [IGBlueprint.Lib.N16_1Fin.translate_pt, zero_add]; rfl
  rcases line_cases hr with rfl | ⟨b, rfl⟩
  · rcases line_cases hq with rfl | ⟨a, rfl⟩
    · exact absurd rfl h
    exact ⟨translate a, IGBlueprint.Lib.N16_1Fin.mob_translate a, tz a, rfl⟩
  have mb := IGBlueprint.Lib.N16_1Fin.mob_translate b
  have me := IGBlueprint.Lib.N16_1Fin.mob_exchange
  rcases line_cases hq with rfl | ⟨a, rfl⟩
  · refine ⟨translate b ∘ exchange, mb.comp me, ?_, ?_⟩
    · show translate (b : ℂ) (exchange (pt 0)) = pole
      rw [ex0]; rfl
    · show translate (b : ℂ) (exchange pole) = realPt b
      rw [ex1]; exact tz b
  have hab : b - a ≠ 0 := fun k => h (by rw [sub_eq_zero.1 k])
  set k : ℝ := (b - a)⁻¹ with hk
  have hk0 : k ≠ 0 := inv_ne_zero hab
  refine ⟨translate b ∘ exchange ∘ translate k, mb.comp (me.comp
    (IGBlueprint.Lib.N16_1Fin.mob_translate k)), ?_, ?_⟩
  · have e1 : exchange (pt (k : ℂ)) = pt (((-k⁻¹ : ℝ)) : ℂ) := by
      show dilation (-1) (invert (pt (k : ℂ))) = _
      have h' : invert (pt (k : ℂ)) = pt ((k : ℂ)⁻¹) := by
        have hkc : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hk0
        show (if (k : ℂ) = 0 then pole else pt (k : ℂ)⁻¹) = _
        exact if_neg hkc
      rw [h', IGBlueprint.Lib.N16_1Fin.dilation_pt']
      push_cast
      rw [neg_one_mul]
    show translate (b : ℂ) (exchange (translate (k : ℂ) (pt 0))) = realPt a
    rw [IGBlueprint.Lib.N16_1Fin.translate_pt, zero_add, e1, IGBlueprint.Lib.N16_1Fin.translate_pt]
    refine congrArg pt ?_
    rw [hk, inv_inv]
    push_cast
    ring
  · show translate (b : ℂ) (exchange (translate (k : ℂ) pole)) = realPt b
    rw [IGBlueprint.Lib.N16_1Fin.translate_pole, ex1]
    exact tz b

/-! ## Changes of chart -/

private theorem inv_eq {f : SphereMap} (hf : InjOn f half) {z : Sph} (hz : z ∈ half) :
    InverseOn f half (f z) = z := by
  have h := Classical.epsilon_spec (p := fun x => x ∈ half ∧ f x = f z) ⟨z, hz, rfl⟩
  exact hf h.1 hz h.2

private theorem line_notMem {f : SphereMap} {U : Region} (hf : Extended f half U) (hU : U ⊆ half)
    (t : ℝ) : f (realPt t) ∉ U := by
  by_cases h : f (realPt t) = pole
  · rw [h]; exact fun k => pole_off (hU k)
  · exact IGBlueprint.Lib.N14_2Fin.boundary_notMem (fun k => pole_off (hU k)) hf h

private theorem seen_of {b c ψ : SphereMap} (hb : InjOn b half) (hψc : ContinuousOn ψ (closure half))
    (hψm : MapsTo ψ half half) (he : ∀ z ∈ closure half, b (ψ z) = c z) {t y : ℝ}
    (h : ψ (realPt t) = realPt y) : Seen c b t y := by
  have h1 : Tendsto ψ (𝓝[half] (realPt t)) (𝓝 (realPt y)) :=
    h ▸ (hψc _ (bline_mem t).1).mono subset_closure
  refine h1.congr' (eventually_nhdsWithin_of_forall fun z hz => ?_)
  show ψ z = InverseOn b half (c z)
  rw [← he z (subset_closure hz), inv_eq hb (hψm hz)]

/-- On the side `σ` of the tip the chart `b` is reached on the same side. -/
private theorem side_points {b c ψ : SphereMap} {U V : Region} (hc : Extended c half V)
    (hVh : V ⊆ half) (hb : Extended b half U) (hUh : U ⊆ half) (hVU : V ⊆ U)
    (hψc : ContinuousOn ψ (closure half)) (hψm : MapsTo ψ half half)
    (hψl : MapsTo ψ (closure half) (closure half)) (he : ∀ z ∈ closure half, b (ψ z) = c z)
    (h0 : ψ (pt 0) = pt 0) (hnear : ∀ᶠ w in 𝓝[half] (pt 0), b w ∈ V)
    (hgoal : ∀ t : ℝ, c (realPt t) ≠ b pole) :
    Seen c b 0 0 ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∀ t ∈ Ioo 0 ε,
      ∃ y : ℝ, 0 < y ∧ Seen c b (σ * t) (σ * y) := by
  have hbinj : InjOn b half := hb.1.2.2.1.injOn
  have hrl : Continuous realPt := OnePoint.continuous_coe.comp Complex.continuous_ofReal
  have r0 : realPt 0 = pt 0 := rfl
  have seen0 : Seen c b 0 0 := seen_of hbinj hψc hψm he (by rw [r0, h0])
  refine ⟨seen0, ?_⟩
  have hψr : Continuous fun t : ℝ => ψ (realPt t) :=
    hψc.comp_continuous hrl fun t => (bline_mem t).1
  have hψ0 : Tendsto (fun t : ℝ => ψ (realPt t)) (𝓝 0) (𝓝 (pt 0)) := by
    have := hψr.tendsto 0
    rwa [r0, h0] at this
  have h1 : ∀ᶠ t : ℝ in 𝓝 0, ψ (realPt t) ∈ half → b (ψ (realPt t)) ∈ V :=
    hψ0.eventually (eventually_nhdsWithin_iff.1 hnear)
  have h2 : ∀ᶠ t : ℝ in 𝓝 0, ψ (realPt t) ≠ pole :=
    hψ0.eventually (isOpen_compl_singleton.mem_nhds fun k => OnePoint.coe_ne_infty 0 k)
  have hI : ∀ᶠ t : ℝ in 𝓝 0, c (realPt t) ∉ U := by
    filter_upwards [h1, h2] with t ht1 ht2
    have hcl := (bline_mem t).1
    have hout : ψ (realPt t) ∉ half := fun k =>
      line_notMem hc hVh t (he _ hcl ▸ ht1 k)
    rcases line_cases ⟨hψl hcl, hout⟩ with k | ⟨y, hy⟩
    · exact absurd k ht2
    rw [← he _ hcl, hy]
    exact line_notMem hb hUh y
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hI
  obtain ⟨χ, hmono, hχ⟩ := bdry_line (a := c) (b := b) (U := V) (V := U) hc hVh hb hUh hgoal
    (α := -ε) (β := ε) fun t ht => by
      refine ⟨eventually_nhdsWithin_of_forall fun z hz => ?_, hball ?_⟩
      · exact hVU (hc.1.2.2.1.mapsTo hz)
      · rw [Real.dist_eq, sub_zero]; exact abs_lt.2 ⟨ht.1, ht.2⟩
  have h00 : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith, hε⟩
  have hχ0 : χ 0 = 0 := by
    have : (𝓝[half] (realPt 0)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (bline_mem 0).1
    have k := tendsto_nhds_unique (hχ 0 h00).2 seen0
    exact Complex.ofReal_injective (OnePoint.coe_injective k)
  refine ⟨ε, hε, fun σ hσ t ht => ?_⟩
  have hmem : σ * t ∈ Ioo (-ε) ε := by
    rcases hσ with rfl | rfl
    · exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
  refine ⟨σ * χ (σ * t), ?_, ?_⟩
  · rcases hσ with rfl | rfl
    · have := hmono h00 hmem (show (0 : ℝ) < 1 * t by linarith [ht.1])
      rw [hχ0] at this
      linarith
    · have := hmono hmem h00 (show -1 * t < (0 : ℝ) by linarith [ht.1])
      rw [hχ0] at this
      linarith
  · have e : σ * (σ * χ (σ * t)) = χ (σ * t) := by
      rcases hσ with rfl | rfl <;> ring
    rw [e]
    exact (hχ _ hmem).2

/-! ## The chart -/

theorem trimFirstChart (κ : Shape) : TrimFirstChartStep κ := by
  intro J₀ J₁ E hκ₀ hκ₁ r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀ hroom phys W x₀ R Φ setup x ok hs s
  have g := setup.gates x ok hs
  have hL := E.ok₁.pos
  set a := midF J₁ κ Φ (trim J₀ J₁ κ x) with ha
  set u := basePt J₀ J₁ κ phys x with hu0
  set G := ⋃ i, phys (x.key J₀ J₁ κ) i '' transverse with hG
  set F := ⋃ t, (x.c t).trace with hF
  set P := x.P.trace with hP
  set K := closure (J₁.e.near (x.D₁ - 9 / 2 * J₁.L)) with hK
  set N := closure (J₁.e.near (x.D₁ - 8 * J₁.L)) with hN
  set o := J₁.e.turn (pt 0) with ho
  have hKN : K ⊆ N := (closure_near_sub J₁.e (by linarith : x.D₁ - 8 * J₁.L < x.D₁ - 9 / 2 * J₁.L)).trans
    subset_closure
  have hKw : K ⊆ window J₁ x.D₁ := closure_near_sub _ (by linarith)
  have huF : u ∈ firstPart J₀ J₁ κ phys x := g.first 0
  have hfirst : firstPart J₀ J₁ κ phys x ⊆ x.d.region \ (G ∪ hull J₁ κ x.D₁) :=
    connectedComponentIn_subset _ _
  have huR : u ∈ x.d.region := (hfirst huF).1
  have huG : u ∉ G := fun h => (hfirst huF).2 (Or.inl h)
  have huK : u ∉ K := by
    intro h
    have hm : u ∈ phys (x.key J₀ J₁ κ) 0 '' withRails := by
      refine ⟨⟨-2, 1/2⟩, ⟨?_, ?_⟩, rfl⟩
      · show |(-2 : ℝ)| < 4
        norm_num
      · show (1/2 : ℝ) ∈ Icc (0 : ℝ) 1
        constructor <;> norm_num
    exact disjoint_left.1 (g.away 0) hm (hKw h)
  -- the domain of the chord
  have hxE : Extended x.d.f half x.d.region := ok.good.2.1
  have hRh : x.d.region ⊆ half := ok.good.2.2
  have hRopen : IsOpen x.d.region := hxE.1.2.1.1
  obtain ⟨hFPd, hRcl⟩ : x.d.region ⊆ half \ (F ∪ P) ∧
      closure x.d.region ∩ (half \ (F ∪ P)) ⊆ x.d.region := by
    obtain ⟨z, -, h⟩ := ok.region
    have hFcl : IsClosed F := isClosed_iUnion_of_finite fun t => (lump_curve _).compact.isClosed
    have hopen : IsOpen (half \ (F ∪ P)) :=
      isOpen_half'.sdiff (hFcl.union (lump_curve _).compact.isClosed)
    refine ⟨h ▸ connectedComponentIn_subset _ _, ?_⟩
    rintro p ⟨hp, hpA⟩
    obtain ⟨q, hqp, hqR⟩ := mem_closure_iff.1 hp _ (hopen.connectedComponentIn (x := p))
      (mem_connectedComponentIn hpA)
    rw [h] at hqR ⊢
    rw [connectedComponentIn_eq hqR, ← connectedComponentIn_eq hqp]
    exact mem_connectedComponentIn hpA
  have hRu : x.d.region = connectedComponentIn (half \ (F ∪ P)) u := by
    obtain ⟨z, -, h⟩ := ok.region
    have hu' := huR
    rw [h] at hu'
    rw [h]
    exact connectedComponentIn_eq hu'
  -- the image of the line
  have hgoaloff : x.d.goal ∉ half := by
    rw [ok.goal]; exact turn_pt0_off _
  obtain ⟨hΓh, hΓR, hRΓ, hΓcl, hgoalΓ⟩ := rim_facts ok.good hgoaloff
  set Γ := range (rim x.d) with hΓ
  have hΓFP : ∀ p ∈ Γ, p ∈ half → p ∈ F ∪ P := by
    intro p hp hph
    by_contra h
    exact disjoint_left.1 hΓR hp (hRcl ⟨hΓcl hp, hph, h⟩)
  have hlaunchP : x.d.launch ∈ P := by
    rw [ok.tip]
    exact ⟨1, unitInterval.one_mem, rfl⟩
  have hlaunchΓ : x.d.launch ∈ Γ := by
    obtain ⟨t, ht⟩ := range_lineLoop ▸ (show pt 0 ∈ closure half \ half from
      ⟨zero_mem_closure_half, zero_off⟩)
    exact ⟨t, congrArg x.d.f ht⟩
  -- the hanging set
  have hgoal : o = x.d.goal := ok.goal.symm
  have LΓ : Lump Γ := lump_interval (continuous_rim ok.good)
  have LP : Lump P := lump_curve _
  have Lc : ∀ t, Lump (x.c t).trace := fun t => lump_curve _
  have hoc : ∀ t, o ∈ (x.c t).trace := by
    intro t
    have h := (hs t).1
    rw [ho]
    cases J₁.e
    · exact ⟨0, unitInterval.zero_mem, h.1⟩
    · refine ⟨1, unitInterval.one_mem, h.2.1.trans ?_⟩
      show pole = dilation (-1) (invert (pt 0))
      have h' : invert (pt 0) = pole := by
        show (if (0 : ℂ) = 0 then pole else pt (0 : ℂ)⁻¹) = pole
        exact if_pos rfl
      rw [h']; rfl
  set S : Set Sph := ((Γ ∪ P) ∪ (x.c .left).trace) ∪ (x.c .right).trace with hS
  have hoΓ : o ∈ Γ := hgoal ▸ hgoalΓ
  have LS : Lump S :=
    ((LΓ.union LP ⟨_, hlaunchΓ, hlaunchP⟩).union (Lc .left) ⟨o, Or.inl hoΓ, hoc _⟩).union (Lc .right)
      ⟨o, Or.inl (Or.inl hoΓ), hoc _⟩
  have hFS : F ⊆ S := iUnion_subset fun t => by
    cases t
    · exact fun q hq => Or.inl (Or.inr hq)
    · exact fun q hq => Or.inr hq
  have hPS : P ⊆ S := fun q hq => Or.inl (Or.inl (Or.inr hq))
  have hΓS : Γ ⊆ S := fun q hq => Or.inl (Or.inl (Or.inl hq))
  have hcrossP := cross_subset_path E.ok₀ hκ₀ ok
  have Lg : ∀ i, Lump (phys (x.key J₀ J₁ κ) i '' transverse) ∧
      (phys (x.key J₀ J₁ κ) i '' transverse ∩ S).Nonempty := by
    intro i
    set f : unitInterval → Sph := fun t => phys (x.key J₀ J₁ κ) i ⟨0, t.1⟩ with hf
    have hmem : ∀ t : unitInterval, (⟨0, t.1⟩ : ℂ) ∈ withRails := fun t =>
      ⟨show |(0 : ℝ)| < 4 by norm_num, t.2⟩
    have hfc : Continuous f :=
      (g.clear i).cont.comp_continuous
        (show Continuous fun t : unitInterval => (⟨0, t.1⟩ : ℂ) by
          have : (fun t : unitInterval => (⟨0, t.1⟩ : ℂ)) = fun t => ((t.1 : ℝ) : ℂ) * Complex.I := by
            funext t
            exact Complex.ext (by simp) (by simp)
          rw [this]
          fun_prop) hmem
    have himg : phys (x.key J₀ J₁ κ) i '' transverse = range f := by
      ext q
      constructor
      · rintro ⟨z, ⟨⟨-, h1⟩, h2⟩, rfl⟩
        exact ⟨⟨z.im, h1⟩, congrArg (phys (x.key J₀ J₁ κ) i) (Complex.ext (by simpa using h2.symm) rfl)⟩
      · rintro ⟨t, rfl⟩
        exact ⟨⟨0, t.1⟩, ⟨hmem t, rfl⟩, rfl⟩
    refine ⟨himg ▸ lump_interval hfc, f 0, himg ▸ mem_range_self _, ?_⟩
    have h0 : (⟨0, 0⟩ : ℂ) ∈ withRails \ rect := by
      refine ⟨⟨show |(0 : ℝ)| < 4 by norm_num, show (0 : ℝ) ∈ Icc (0 : ℝ) 1 by simp⟩, fun h => ?_⟩
      have h' : (0 : ℝ) ∈ Ioo (0 : ℝ) 1 := h.2
      exact lt_irrefl 0 h'.1
    rcases g.rails i _ h0 with h | h
    · obtain ⟨t, ht⟩ := mem_iUnion.1 h
      exact hFS (mem_iUnion_of_mem t (trim_flank_subset t ht))
    · have h2 := Set.mem_union_right (dilation (Real.exp (J₀.e.sign * x.height₀ J₀ κ)) ''
        ((J₀.box κ).F.box.toV (x.past J₀ κ)).trace) h
      rw [← hcrossP] at h2
      exact hPS h2
  have hKeq : K = J₁.e.turn '' (pt '' closedBall (0 : ℂ) (Real.exp (-(x.D₁ - 9 / 2 * J₁.L)))) :=
    closure_near_eq _ _
  have hoK : o ∈ K := subset_closure (turn_pt0_near _ _)
  have LK : Lump K := hKeq ▸ lump_disc J₁.e (Real.exp_pos _)
  set T : Set Sph := ((S ∪ phys (x.key J₀ J₁ κ) 0 '' transverse) ∪
    phys (x.key J₀ J₁ κ) 1 '' transverse) ∪ K with hT
  have LT : Lump T := by
    refine ((LS.union (Lg 0).1 ?_).union (Lg 1).1 ?_).union LK ⟨o, Or.inl (Or.inl (hΓS hoΓ)), hoK⟩
    · rw [inter_comm]; exact (Lg 0).2
    · obtain ⟨q, hq1, hq2⟩ := (Lg 1).2
      exact ⟨q, Or.inl hq2, hq1⟩
  have hHang : Hangs T := by
    refine ⟨LT.compact, LT.connected, LT.locConn, o, Or.inr hoK, ?_⟩
    exact turn_pt0_off _
  have hGT : G ⊆ T := iUnion_subset fun i => by
    revert i
    rw [Fin.forall_fin_two]
    exact ⟨fun q hq => Or.inl (Or.inl (Or.inr hq)), fun q hq => Or.inl (Or.inr hq)⟩
  have hTeq : half \ T = (half \ (F ∪ P)) \ (G ∪ K) := by
    ext p
    constructor
    · rintro ⟨hph, hp⟩
      refine ⟨⟨hph, fun h => hp (Or.inl (Or.inl (Or.inl (h.elim (fun k => hFS k) fun k => hPS k))))⟩,
        fun h => h.elim (fun k => hp (hGT k)) fun k => hp (Or.inr k)⟩
    · rintro ⟨⟨hph, hFP⟩, hGK⟩
      refine ⟨hph, fun h => ?_⟩
      have hF' : ∀ t, p ∉ (x.c t).trace := fun t k => hFP (Or.inl (mem_iUnion_of_mem t k))
      rcases h with ((h | h) | h) | h
      · rcases h with ((h | h) | h) | h
        · exact hFP (hΓFP p h hph)
        · exact hFP (Or.inr h)
        · exact hF' _ h
        · exact hF' _ h
      · exact hGK (Or.inl (mem_iUnion_of_mem 0 h))
      · exact hGK (Or.inl (mem_iUnion_of_mem 1 h))
      · exact hGK (Or.inr h)
  -- the capped part is the component of the complement
  have hcc : ∀ {A B : Set Sph}, u ∈ A → u ∉ B →
      connectedComponentIn (connectedComponentIn A u \ B) u = connectedComponentIn (A \ B) u := by
    intro A B hA hB
    refine Subset.antisymm
      (connectedComponentIn_mono _ (diff_subset_diff_left (connectedComponentIn_subset _ _))) ?_
    refine isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn ⟨hA, hB⟩) fun q hq => ⟨?_, (connectedComponentIn_subset _ _ hq).2⟩
    exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn (F := A \ B) ⟨hA, hB⟩)
      ((connectedComponentIn_subset _ _).trans diff_subset) hq
  have huFP : u ∈ half \ (F ∪ P) := hFPd huR
  have huGK : u ∉ G ∪ K := fun h => h.elim huG huK
  have hcap : capPart J₀ J₁ κ phys x = connectedComponentIn (half \ T) u := by
    show connectedComponentIn (x.d.region \ (G ∪ K)) u = _
    rw [hTeq, hRu]
    exact hcc huFP huGK
  obtain ⟨w, -, hw⟩ := huFP.1
  have hcompl : (halfᶜ ∪ ⋃ _ : Unit, T)ᶜ = half \ T := by
    rw [iUnion_const, compl_union, compl_compl]
    rfl
  have huT : u ∈ half \ T := by
    rw [hTeq]; exact ⟨huFP, huGK⟩
  obtain ⟨c₀, hc₀⟩ := exists_hanging_chart (fun _ : Unit => T) (fun _ => hHang) (u := w) (by
    rw [hw]
    intro h
    rw [← hcompl] at huT
    exact huT h)
  have hc₀' : Extended c₀ half (capPart J₀ J₁ κ phys x) := by
    change Extended c₀ half (connectedComponentIn (halfᶜ ∪ ⋃ _ : Unit, T)ᶜ (pt w)) at hc₀
    rwa [hcompl, hw, ← hcap] at hc₀
  clear hc₀
  set C := capPart J₀ J₁ κ phys x with hC
  have hCeq : C = connectedComponentIn (x.d.region \ (G ∪ K)) u := rfl
  have hCR : C ⊆ x.d.region := fun q hq => (connectedComponentIn_subset _ _ (hCeq ▸ hq)).1
  have hCK : ∀ q ∈ C, q ∉ K := fun q hq h => (connectedComponentIn_subset _ _ (hCeq ▸ hq)).2 (Or.inr h)
  have hCh : C ⊆ half := hCR.trans hRh
  have huC : u ∈ C := mem_connectedComponentIn ⟨huR, huGK⟩
  have himg : c₀ '' half = C := hc₀'.1.2.2.1.image_eq
  have hclC : closure C ⊆ c₀ '' closure half := by
    refine closure_minimal ?_ (isClosed_closure.isCompact.image_of_continuousOn hc₀'.2).isClosed
    rw [← himg]; exact image_mono subset_closure
  -- the tip
  have hxc : ContinuousOn x.d.f (closure half) := hxE.2
  have hnb0 : (𝓝[half] (pt 0)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 zero_mem_closure_half
  have htendx : Tendsto x.d.f (𝓝[half] (pt 0)) (𝓝 x.d.launch) :=
    (hxc _ zero_mem_closure_half).mono subset_closure
  have hlaunchcl : x.d.launch ∈ closure (firstPart J₀ J₁ κ phys x) :=
    mem_closure_of_tendsto htendx g.near₀
  have hlh : x.d.launch ∈ half := by
    obtain ⟨p, hp, hpq⟩ := g.pathOnly ⟨hlaunchcl, hlaunchP⟩
    obtain ⟨-, -, hbox, -, -, hv, -, -⟩ := box_facts E.ok₀ hκ₀
    have hbv : (J₀.box κ).F.box.valid := hv.1
    have harea : p ∈ (J₀.box κ).F.box.area := by
      obtain ⟨z, hz, e⟩ := (cross_crosses E.ok₀ hκ₀ ok).2.2.2 hp
      exact ⟨z, hz.1.1, e⟩
    rw [← hpq]
    exact (dilation_exp_mem_half _ _).2 (hbv.2.2 harea)
  have hlN : x.d.launch ∉ N := path_off E hκ₀ ok hlaunchP hlh
  have hlK : x.d.launch ∉ K := fun h => hlN (hKN h)
  have hlC : x.d.launch ∉ C := fun h => (hFPd (hCR h)).2 (Or.inr hlaunchP)
  have tip : ∀ b : SphereMap, ContinuousOn b (closure half) → b (pt 0) = x.d.launch →
      (∀ᶠ z in 𝓝[half] (pt 0), b z ∈ firstPart J₀ J₁ κ phys x) → ∀ᶠ z in 𝓝[half] (pt 0), b z ∈ C := by
    intro b hbc hb0 hbf
    have ht : Tendsto b (𝓝[half] (pt 0)) (𝓝 x.d.launch) :=
      hb0 ▸ (hbc _ zero_mem_closure_half).mono subset_closure
    filter_upwards [hbf, ht.eventually (isClosed_closure.isOpen_compl.mem_nhds hlN)] with z h1 h2
    exact firstPart_far E hκ₀ ok hs g h1 h2
  -- the alternative chord
  obtain ⟨har, -, hafp, hanear⟩ := trimRegion_base E hκ₀ hroom setup ok hs 0
  have hn := setup.normal x ok hs
  have haE : Extended a half (dilation (Real.exp (-midS J₁ κ (trim J₀ J₁ κ x))) ''
      trimU J₀ J₁ κ x₀ (R (trim J₀ J₁ κ x)) (trim J₀ J₁ κ x)) :=
    extended_dilation (Real.exp_pos _) (trimU_subset J₀ J₁ κ x₀ _ _) hn.1
      (isRegion_dilation (Real.exp_pos _) hn.1.1.2.1)
  set V := dilation (Real.exp (-midS J₁ κ (trim J₀ J₁ κ x))) ''
      trimU J₀ J₁ κ x₀ (R (trim J₀ J₁ κ x)) (trim J₀ J₁ κ x) with hV
  have hVh : V ⊆ half := by
    rintro _ ⟨p, hp, rfl⟩
    exact (dilation_exp_mem_half _ _).2 (trimU_subset J₀ J₁ κ x₀ _ _ hp)
  have haV : (farAlt J₀ J₁ κ ρ r₀ r₁ 0 Φ (trim J₀ J₁ κ x)).region = V := haE.1.2.2.1.image_eq
  have hCfirst : C ⊆ firstPart J₀ J₁ κ phys x := capPart_sub_firstPart E
  have hCV : C ⊆ V := by
    refine hCfirst.trans fun q hq => ?_
    rw [← hafp] at hq
    exact haV ▸ (connectedComponentIn_subset _ _ hq).1
  have hsg := farAlt_start_goal (J₀ := J₀) (J₁ := J₁) (κ := κ) (ρ := ρ) (q₀ := r₀) (r₁ := r₁) (N := 0)
    (Φ := Φ) (x₀ := x₀) (R := R (trim J₀ J₁ κ x)) ok hn
  have ha0 : a (pt 0) = x.d.launch := hsg.1
  have hagoal : a pole = o := hsg.2
  have fib : ∀ v ∈ closure half, a v = x.d.launch → v = pt 0 := by
    intro v hv h
    have htip := launch_trim (J₀ := J₀) (J₁ := J₁) (κ := κ) ok
    have e : Φ (trim J₀ J₁ κ x) v = midTip J₀ J₁ κ (trim J₀ J₁ κ x) :=
      (N14_2.dilationHomeo (Real.exp_pos (-midS J₁ κ (trim J₀ J₁ κ x)))).injective
        (show _ = dilation (Real.exp (-midS J₁ κ (trim J₀ J₁ κ x))) _ from
          (show _ = x.d.launch from h).trans htip.symm)
    exact fibre_unique_of_local hn.1 (trimU_subset J₀ J₁ κ x₀ _ _) (setup.done x ok hs).geom.tip hv
      zero_mem_closure_half e hn.2.1
  have hxtip := tip x.d.f hxc rfl g.near₀
  have hatip := tip a haE.2 ha0 hanear
  -- the changes of chart
  have chg : ∀ (b : SphereMap) (U : Region), Extended b half U → U ⊆ half → C ⊆ U →
      ∃ φ : SphereMap, ContinuousOn φ (closure half) ∧ (∀ z ∈ closure half, b (φ z) = c₀ z) ∧
        MapsTo φ half half ∧ MapsTo φ (closure half) (closure half) := by
    intro b U hb hU hCU
    have hin : half ∩ c₀ ⁻¹' U = half :=
      inter_eq_left.2 fun z hz => hCU (hc₀'.1.2.2.1.mapsTo hz)
    obtain ⟨φ, h1, h2, h3, h4, -⟩ := chart_change hb hU (g := c₀) hc₀'.2
      (fun z hz => hc₀'.1.2.2.2.2 z hz.1 fun k =>
        pole_off (k ▸ hCh (hc₀'.1.2.2.1.mapsTo hz.1)))
      (S := closure half) Subset.rfl
      (fun q _ => eventually_nhdsWithin_of_forall fun z hz => hCU (hc₀'.1.2.2.1.mapsTo hz))
    rw [hin] at h1 h2 h3
    exact ⟨φ, h1.mono subset_union_left, fun z hz => h2 (Or.inl hz), h3, h4⟩
  obtain ⟨φx, xc, xe, xm, xl⟩ := chg x.d.f x.d.region hxE hRh hCR
  obtain ⟨φa, ac, ae, am, al⟩ := chg a V haE hVh hCV
  -- a preimage of the tip
  obtain ⟨q, hqcl, hqc, hqx⟩ : ∃ q ∈ closure half, c₀ q = x.d.launch ∧ φx q = pt 0 := by
    set 𝒰 := Ultrafilter.of (𝓝[half] (pt 0)) with h𝒰
    have h𝒰le : (𝒰 : Filter Sph) ≤ 𝓝[half] (pt 0) := Ultrafilter.of_le _
    set v : Sph → Sph := fun z => InverseOn c₀ half (x.d.f z) with hv
    have hev : ∀ᶠ z in (𝒰 : Filter Sph), z ∈ half ∧ v z ∈ half ∧ c₀ (v z) = x.d.f z := by
      refine h𝒰le ?_
      filter_upwards [hxtip, self_mem_nhdsWithin] with z h1 h2
      rw [← himg] at h1
      obtain ⟨y, hy, e⟩ := h1
      have h := Classical.epsilon_spec (p := fun p => p ∈ half ∧ c₀ p = x.d.f z) ⟨y, hy, e⟩
      exact ⟨h2, h.1, h.2⟩
    have hmap : (𝒰.map v : Filter Sph) ≤ 𝓟 (closure half) := by
      rw [Ultrafilter.coe_map]
      exact tendsto_principal.2 (hev.mono fun z hz => subset_closure hz.2.1)
    obtain ⟨q, hq, hlim⟩ := (isClosed_closure (s := half)).isCompact.ultrafilter_le_nhds _ hmap
    rw [Ultrafilter.coe_map] at hlim
    have hlim' : Tendsto v (𝒰 : Filter Sph) (𝓝[closure half] q) :=
      tendsto_nhdsWithin_iff.2 ⟨hlim, hev.mono fun z hz => subset_closure hz.2.1⟩
    have hz0 : Tendsto (fun z : Sph => z) (𝒰 : Filter Sph) (𝓝 (pt 0)) :=
      tendsto_id'.2 (h𝒰le.trans nhdsWithin_le_nhds)
    refine ⟨q, hq, ?_, ?_⟩
    · have h1 : Tendsto (fun z => c₀ (v z)) (𝒰 : Filter Sph) (𝓝 (c₀ q)) :=
        (hc₀'.2 q hq).tendsto.comp hlim'
      have h2 : Tendsto (fun z => c₀ (v z)) (𝒰 : Filter Sph) (𝓝 x.d.launch) :=
        (htendx.mono_left h𝒰le).congr' (hev.mono fun z hz => hz.2.2.symm)
      exact tendsto_nhds_unique h1 h2
    · have h1 : Tendsto (fun z => φx (v z)) (𝒰 : Filter Sph) (𝓝 (φx q)) :=
        (xc q hq).tendsto.comp hlim'
      have h2 : Tendsto (fun z => φx (v z)) (𝒰 : Filter Sph) (𝓝 (pt 0)) := by
        refine hz0.congr' (hev.mono fun z hz => ?_)
        refine hxE.1.2.2.1.injOn hz.1 (xm hz.2.1) ?_
        rw [xe _ (subset_closure hz.2.1), hz.2.2]
      exact tendsto_nhds_unique h1 h2
  have hqline : q ∈ closure half \ half := ⟨hqcl, fun h => hlC (hqc ▸ hc₀'.1.2.2.1.mapsTo h)⟩
  have hqa : φa q = pt 0 := fib _ (al hqcl) ((ae q hqcl).trans hqc)
  -- a point of the cap
  have hgoalx : x.d.f pole = o := hgoal.symm
  obtain ⟨p, hpcl, hpK, hpC⟩ : ∃ p, p ∈ closure C ∧ p ∈ K ∧ p ∉ C := by
    set Ω := connectedComponentIn (x.d.region \ G) u with hΩ
    have hGcl : IsClosed G := isClosed_iUnion_of_finite fun i => (Lg i).1.compact.isClosed
    have hΩopen : IsOpen Ω := (hRopen.sdiff hGcl).connectedComponentIn
    have huΩ : u ∈ Ω := mem_connectedComponentIn ⟨huR, huG⟩
    have hCΩ : C = connectedComponentIn (Ω \ K) u := by
      rw [hΩ, hcc (A := x.d.region \ G) ⟨huR, huG⟩ huK, diff_diff, hCeq]
    have hΩK : (Ω ∩ K).Nonempty := by
      have : (𝓝[half] (pole : Sph)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 N17_2Chart.pole_mem
      have ht : Tendsto x.d.f (𝓝[half] pole) (𝓝 o) :=
        hgoalx ▸ (hxc _ N17_2Chart.pole_mem).mono subset_closure
      obtain ⟨z, h1, h2⟩ := (g.far₀.and (ht.eventually
        ((isOpen_endNear J₁.e (x.D₁ - 9 / 2 * J₁.L)).mem_nhds (turn_pt0_near _ _)))).exists
      exact ⟨_, h1, subset_closure h2⟩
    by_contra hcon
    push_neg at hcon
    have hsub : Ω ⊆ C := by
      refine (isPreconnected_connectedComponentIn : IsPreconnected Ω).subset_left_of_subset_union
        (u := C) (v := (closure C)ᶜ) ?_ isClosed_closure.isOpen_compl
        (disjoint_compl_right_iff_subset.2 subset_closure) (fun p hp => ?_) ⟨u, huΩ, huC⟩
      · rw [hCΩ]; exact (hΩopen.sdiff LK.compact.isClosed).connectedComponentIn
      · by_cases h : p ∈ closure C
        · refine Or.inl ?_
          by_cases hpK : p ∈ K
          · exact hcon p h hpK
          have hpA : p ∈ Ω \ K := ⟨hp, hpK⟩
          obtain ⟨z, hz1, hz2⟩ := mem_closure_iff.1 h _
            ((hΩopen.sdiff LK.compact.isClosed).connectedComponentIn (x := p))
            (mem_connectedComponentIn hpA)
          rw [hCΩ] at hz2 ⊢
          rw [connectedComponentIn_eq hz2, ← connectedComponentIn_eq hz1]
          exact mem_connectedComponentIn hpA
        · exact Or.inr h
    obtain ⟨z, hz, hzK⟩ := hΩK
    exact hCK z (hsub hz) hzK
  obtain ⟨r, hrcl, hrc⟩ := hclC hpcl
  have hrline : r ∈ closure half \ half := ⟨hrcl, fun h => hpC (hrc ▸ hc₀'.1.2.2.1.mapsTo h)⟩
  have hqr : q ≠ r := fun h => hlK (by rw [← hqc, h, hrc]; exact hpK)
  obtain ⟨m, hm, hm0, hm1⟩ := exists_mob hqline hrline hqr
  set c := c₀ ∘ m with hc
  have hcE : Extended c half C := hm.pre hc₀'
  have hcpole : c pole ∈ K := by
    show c₀ (m pole) ∈ K
    rw [hm1, hrc]; exact hpK
  have hgo : ∀ t : ℝ, c (realPt t) ≠ o := by
    intro t h
    have h1 : c (realPt t) ∈ closure C := by
      have : (𝓝[half] (realPt t)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (bline_mem t).1
      exact mem_closure_of_tendsto ((hcE.2 _ (bline_mem t).1).mono subset_closure)
        (eventually_nhdsWithin_of_forall fun z hz => hcE.1.2.2.1.mapsTo hz)
    rw [h] at h1
    obtain ⟨z, hz1, hz2⟩ := mem_closure_iff.1 h1 _ (isOpen_endNear J₁.e (x.D₁ - 9 / 2 * J₁.L))
      (turn_pt0_near _ _)
    exact hCK z hz2 (subset_closure hz1)
  have side : ∀ (b : SphereMap) (U : Region) (φ : SphereMap), Extended b half U → U ⊆ half → C ⊆ U →
      ContinuousOn φ (closure half) → (∀ z ∈ closure half, b (φ z) = c₀ z) → MapsTo φ half half →
      MapsTo φ (closure half) (closure half) → φ q = pt 0 →
      (∀ᶠ z in 𝓝[half] (pt 0), b z ∈ C) → b pole = o →
      Seen c b 0 0 ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∀ t ∈ Ioo 0 ε,
        ∃ y : ℝ, 0 < y ∧ Seen c b (σ * t) (σ * y) := by
    intro b U φ hb hU hCU h1 h2 h3 h4 h5 h6 h7
    refine side_points (ψ := φ ∘ m) hcE hCh hb hU hCU (h1.comp hm.cont.continuousOn hm.closed)
      (h3.comp hm.half.mapsTo) (h4.comp hm.closed) (fun z hz => h2 _ (hm.closed hz)) ?_ h6
      fun t => h7.symm ▸ hgo t
    show φ (m (pt 0)) = pt 0
    rw [hm0]; exact h5
  obtain ⟨xs0, εx, hεx, xside⟩ := side x.d.f _ φx hxE hRh hCR xc xe xm xl hqx hxtip hgoalx
  obtain ⟨as0, εa, hεa, aside⟩ := side a V φa haE hVh hCV ac ae am al hqa hatip hagoal
  have hσ : -s.sign = 1 ∨ -s.sign = -1 := by
    cases s
    · exact Or.inl (by show -(-1 : ℝ) = 1; norm_num)
    · exact Or.inr rfl
  set t' := min εx εa / 2 with ht'
  have ht'0 : 0 < t' := half_pos (lt_min hεx hεa)
  have htx : t' ∈ Ioo 0 εx := ⟨ht'0, (half_lt_self (lt_min hεx hεa)).trans_le (min_le_left _ _)⟩
  have hta : t' ∈ Ioo 0 εa := ⟨ht'0, (half_lt_self (lt_min hεx hεa)).trans_le (min_le_right _ _)⟩
  obtain ⟨y', hy', ya⟩ := aside _ hσ t' hta
  obtain ⟨w', hw', wx⟩ := xside _ hσ t' htx
  rw [neg_mul, neg_mul] at ya wx
  exact ⟨c, V, hcE, hcpole, haE, hVh, hCV, as0, xs0, t', y', w', ht'0, hy', hw', ya, wx⟩

end IGBlueprint.Lib.N11_4

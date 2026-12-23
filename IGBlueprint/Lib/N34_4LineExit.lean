import IGBlueprint.Lib.N28_4Least
import IGBlueprint.Lib.N34_4LastIn
import IGBlueprint.Lib.N29_11LiftRules
import IGBlueprint.Lib.N28_4Polarity
import IGBlueprint.Lib.N28_4TwoSeedDefs
import IGBlueprint.Lib.N34_4RoomLines
import IGBlueprint.Lib.N34_4RoomGap
import IGBlueprint.Lib.N34_4NoCross
import IGBlueprint.Lib.N34_4LineStays
import IGBlueprint.Lib.N34_4LineRun
import IGBlueprint.Lib.N34_4SideLocal
import IGBlueprint.Lib.N27_5BankOpen
import IGBlueprint.Lib.N27_1TurnShift

/-! # Node 34.4: a flow line leaves its room at a pinch

A flow line from a point of one room reaches another room only after passing a point which lies on
both walls of its room, at the last time up to which it has a continuous logarithm about the pole
which stays in the closure of the lens domain. The interaction rule at every common point of two lines
with different seeds is a hypothesis. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Bornology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_4

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet SidePair)
open IGBlueprint.Lib.N28_4 (TwoSeedRule MeetRuleAt)
open IGBlueprint.Lib.N24_5Ray (pathFun)

variable {Ω : Type} [MeasurableSpace Ω]

/-- A continuous logarithm on the line with a given limit at the past end. -/
theorem exists_log_lim {g : ℝ → ℂ} (hg : Continuous g) (h0 : ∀ v, g v ≠ 0) {l0 : ℂ}
    (hlim : Tendsto g atBot (𝓝 (Complex.exp l0))) :
    ∃ β : ℝ → ℂ, Continuous β ∧ (∀ v, Complex.exp (β v) = g v) ∧ Tendsto β atBot (𝓝 l0) := by
  obtain ⟨β₀, hβ₀, hexp⟩ := N27_5.exists_continuous_log g hg h0
  have hq : Tendsto (fun v => g v / Complex.exp l0) atBot (𝓝 1) := by
    have := hlim.div_const (Complex.exp l0)
    rwa [div_self (Complex.exp_ne_zero _)] at this
  have hlog : Tendsto (fun v => Complex.log (g v / Complex.exp l0)) atBot (𝓝 0) := by
    have := (continuousAt_clog (Complex.one_mem_slitPlane)).tendsto.comp hq
    simpa only [Complex.log_one, Function.comp_def] using this
  obtain ⟨V, hV⟩ := eventually_atBot.1
    (hq.eventually (Complex.isOpen_slitPlane.mem_nhds Complex.one_mem_slitPlane))
  set c : ℝ → ℂ := fun v => β₀ v - Complex.log (g v / Complex.exp l0) - l0 with hc
  have hcont : ContinuousOn c (Iic V) := by
    refine (hβ₀.continuousOn.sub ?_).sub continuousOn_const
    exact (hg.continuousOn.div_const _).clog fun v hv => hV v hv
  have hcexp : ∀ v, Complex.exp (c v) = 1 := fun v => by
    rw [hc]
    simp only
    rw [Complex.exp_sub, Complex.exp_sub, hexp,
      Complex.exp_log (div_ne_zero (h0 v) (Complex.exp_ne_zero _))]
    field_simp [h0 v, Complex.exp_ne_zero l0]
  have hmem : ∀ v, ∃ n : ℤ, c v = n * (2 * π * Complex.I) := fun v =>
    Complex.exp_eq_one_iff.1 (hcexp v)
  -- a continuous function with values in `2πiℤ` is constant
  have hconst : ∀ v ≤ V, c v = c V := by
    intro v hv
    have him : ContinuousOn (fun u => (c u).im / (2 * π)) (Iic V) :=
      (Complex.continuous_im.comp_continuousOn hcont).div_const _
    have hval : ∀ u (n : ℤ), c u = n * (2 * π * Complex.I) → (c u).im / (2 * π) = n := by
      intro u n hn
      rw [hn]
      have : ((n : ℂ) * (2 * π * Complex.I)).im = n * (2 * π) := by
        simp [Complex.mul_im]
      rw [this]
      field_simp
    have hpre : IsPreconnected ((fun u => (c u).im / (2 * π)) '' Iic V) :=
      isPreconnected_Iic.image _ him
    have hsub : (fun u => (c u).im / (2 * π)) '' Iic V ⊆ range (Int.cast : ℤ → ℝ) := by
      rintro _ ⟨u, -, rfl⟩
      obtain ⟨n, hn⟩ := hmem u
      exact ⟨n, (hval u n hn).symm⟩
    obtain ⟨n, hn⟩ := hmem v
    obtain ⟨m, hm⟩ := hmem V
    have hnm : n = m := by
      by_contra hne
      have h1 : ((n : ℝ)) ∈ (fun u => (c u).im / (2 * π)) '' Iic V := ⟨v, hv, hval v n hn⟩
      have h2 : ((m : ℝ)) ∈ (fun u => (c u).im / (2 * π)) '' Iic V :=
        ⟨V, self_mem_Iic, hval V m hm⟩
      have key : ∀ a b : ℤ, a < b → ((a:ℝ)) ∈ (fun u => (c u).im / (2 * π)) '' Iic V →
          ((b:ℝ)) ∈ (fun u => (c u).im / (2 * π)) '' Iic V → False := by
        intro a b hab ha hb
        have hab' : (a:ℝ) + 1 ≤ b := by exact_mod_cast hab
        have hmid : (a:ℝ) + 1/2 ∈ (fun u => (c u).im / (2 * π)) '' Iic V :=
          hpre.Icc_subset ha hb ⟨by linarith, by linarith⟩
        obtain ⟨j, hj⟩ := hsub hmid
        have h3 : ((2 * j : ℤ) : ℝ) = ((2 * a + 1 : ℤ) : ℝ) := by push_cast; linarith
        have h4 : 2 * j = 2 * a + 1 := by exact_mod_cast h3
        omega
      rcases lt_or_gt_of_ne hne with h | h
      exacts [key n m h h1 h2, key m n h h2 h1]
    rw [hn, hm, hnm]
  obtain ⟨n, hn⟩ := hmem V
  refine ⟨fun v => β₀ v - c V, hβ₀.sub continuous_const, fun v => ?_, ?_⟩
  · rw [Complex.exp_sub, hcexp V, div_one, hexp]
  · have h1 : Tendsto (fun v => l0 + Complex.log (g v / Complex.exp l0)) atBot (𝓝 l0) := by
      simpa only [add_zero] using tendsto_const_nhds.add hlog
    refine h1.congr' ?_
    filter_upwards [eventually_le_atBot V] with v hv
    have := hconst v hv
    rw [hc] at this ⊢
    simp only at this ⊢
    linear_combination -this

/-- Near a point of the closure of a component of `U ∩ W` which lies inside `W` and at which `U`
is locally connected, the closure of `U` stays in the closure of the component. -/
theorem near_closure {U W : Set ℂ} {q u0 : ℂ}
    (hloc : ∀ B ∈ 𝓝 q, ∃ M ∈ 𝓝 q, ∃ T : Set ℂ, IsPreconnected T ∧ U ∩ M ⊆ T ∧ T ⊆ U ∩ B)
    (hW : W ∈ 𝓝 q) (hq : q ∈ closure (connectedComponentIn (U ∩ W) u0)) :
    ∃ N ∈ 𝓝 q, N ∩ closure U ⊆ closure (connectedComponentIn (U ∩ W) u0) := by
  obtain ⟨M, hM, T, hT, h1, h2⟩ := hloc W hW
  obtain ⟨p, hpM, hpD⟩ := mem_closure_iff_nhds.1 hq M hM
  have hpU : p ∈ U := (connectedComponentIn_subset _ _ hpD).1
  have hpT : p ∈ T := h1 ⟨hpU, hpM⟩
  have hTD : T ⊆ connectedComponentIn (U ∩ W) u0 := by
    rw [connectedComponentIn_eq hpD]
    exact hT.subset_connectedComponentIn hpT h2
  refine ⟨interior M, interior_mem_nhds.2 hM, ?_⟩
  refine (isOpen_interior.inter_closure).trans (closure_mono ?_)
  exact fun x hx => hTD (h1 ⟨hx.2, interior_subset hx.1⟩)

/-- **A continuous path in the closed strip between two proper lines, starting in a component of
the gap and ending outside its closure, is at a point of both lines at the last time of its initial
stretch in the closure.** -/
theorem path_pinch {f₁ f₂ : ℝ → ℂ} (h1 : ProperLine f₁) (h2 : ProperLine f₂) {u0 : ℂ}
    {ℓ : ℝ → ℂ} {t : ℝ} (ht : 0 ≤ t) (hℓ : ContinuousOn ℓ (Icc 0 t))
    (h0 : ℓ 0 ∈ connectedComponentIn (upSet f₁ ∩ downSet f₂) u0)
    (hC : ∀ r ∈ Icc 0 t, ℓ r ∈ closure (upSet f₁) ∩ closure (downSet f₂))
    (hend : ℓ t ∉ closure (connectedComponentIn (upSet f₁ ∩ downSet f₂) u0)) :
    ∃ s ∈ Icc 0 t, s < t ∧ (∀ r ∈ Icc 0 s,
        ℓ r ∈ closure (connectedComponentIn (upSet f₁ ∩ downSet f₂) u0)) ∧
      ℓ s ∈ range f₁ ∧ ℓ s ∈ range f₂ ∧
      ∀ s' ∈ Ioc s t, ¬ ∀ r ∈ Icc 0 s',
        ℓ r ∈ closure (connectedComponentIn (upSet f₁ ∩ downSet f₂) u0) := by
  set D := connectedComponentIn (upSet f₁ ∩ downSet f₂) u0 with hD
  obtain ⟨hU1, hD1, hdis1, hcov1, -, -, -, -, -⟩ := h1.sides'
  obtain ⟨hU2, hD2, hdis2, hcov2, -, -, -, -, -⟩ := h2.sides'
  -- the local step
  have hstep : ∀ q, q ∈ closure D → q ∈ closure (upSet f₁) → q ∈ closure (downSet f₂) →
      ¬ (q ∈ range f₁ ∧ q ∈ range f₂) →
      ∃ N ∈ 𝓝 q, N ∩ (closure (upSet f₁) ∩ closure (downSet f₂)) ⊆ closure D := by
    intro q hqD hqu hqd hq
    have hside : ∀ {f : ℝ → ℂ}, ProperLine f → ∀ {S S' : Set ℂ}, SidePair f S S' →
        IsOpen S' → Disjoint S S' → S ∪ S' = (range f)ᶜ → IsOpen S → q ∈ closure S →
        ∀ B ∈ 𝓝 q, ∃ M ∈ 𝓝 q, ∃ T : Set ℂ, IsPreconnected T ∧ S ∩ M ⊆ T ∧ T ⊆ S ∩ B := by
      intro f hf S S' hS hS' hdis hcov hSo hqS B hB
      by_cases hqf : q ∈ range f
      · obtain ⟨a, ha⟩ := hqf
        subst ha
        exact side_locally hf hS a hB
      · have h3 : q ∈ S ∪ S' := by rw [hcov]; exact hqf
        have h4 : q ∈ S := h3.resolve_right fun h =>
          Set.disjoint_left.1 (hdis.closure_left hS') hqS h
        obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem hB (hSo.mem_nhds h4))
        refine ⟨Metric.ball q ε, Metric.ball_mem_nhds _ hε, Metric.ball q ε,
          (convex_ball q ε).isPreconnected, inter_subset_right, fun x hx => ?_⟩
        exact ⟨(hball hx).2, (hball hx).1⟩
    by_cases hq2 : q ∈ range f₂
    · have hq1 : q ∉ range f₁ := fun h => hq ⟨h, hq2⟩
      have hW : upSet f₁ ∈ 𝓝 q := by
        have h3 : q ∈ upSet f₁ ∪ downSet f₁ := by rw [hcov1]; exact hq1
        exact hU1.mem_nhds (h3.resolve_right fun h =>
          Set.disjoint_left.1 (hdis1.closure_left hD1) hqu h)
      have hD' : D = connectedComponentIn (downSet f₂ ∩ upSet f₁) u0 := by
        rw [hD, inter_comm]
      rw [hD'] at hqD ⊢
      obtain ⟨N, hN, h⟩ := near_closure
        (hside h2 (S := downSet f₂) (S' := upSet f₂) (Or.inr ⟨rfl, rfl⟩) hU2 hdis2.symm
          (by rw [union_comm]; exact hcov2) hD2 hqd) hW hqD
      exact ⟨N, hN, fun x hx => h ⟨hx.1, hx.2.2⟩⟩
    · have hW : downSet f₂ ∈ 𝓝 q := by
        have h3 : q ∈ upSet f₂ ∪ downSet f₂ := by rw [hcov2]; exact hq2
        exact hD2.mem_nhds (h3.resolve_left fun h =>
          Set.disjoint_left.1 (hdis2.symm.closure_left hU2) hqd h)
      obtain ⟨N, hN, h⟩ := near_closure
        (hside h1 (S := upSet f₁) (S' := downSet f₁) (Or.inl ⟨rfl, rfl⟩) hD1 hdis1 hcov1 hU1 hqu)
        hW hqD
      exact ⟨N, hN, fun x hx => h ⟨hx.1, hx.2.1⟩⟩
  -- the last time of the initial stretch in the closure of the component
  set A : Set ℝ := {s | s ∈ Icc 0 t ∧ ∀ r ∈ Icc 0 s, ℓ r ∈ closure D} with hA
  have h0A : (0:ℝ) ∈ A := ⟨⟨le_rfl, ht⟩, fun r hr => by
    rw [le_antisymm hr.2 hr.1]
    exact subset_closure h0⟩
  have hAne : A.Nonempty := ⟨0, h0A⟩
  have hAb : BddAbove A := ⟨t, fun s hs => hs.1.2⟩
  set σ := sSup A with hσ
  have hσ0 : 0 ≤ σ := le_csSup hAb h0A
  have hσt : σ ≤ t := csSup_le hAne fun s hs => hs.1.2
  have hlt : ∀ r ∈ Ico 0 σ, ℓ r ∈ closure D := by
    intro r hr
    obtain ⟨s, hs, hrs⟩ := exists_lt_of_lt_csSup hAne hr.2
    exact hs.2 r ⟨hr.1, hrs.le⟩
  have hσD : ℓ σ ∈ closure D := by
    rcases hσ0.eq_or_lt with h | h
    · rw [← h]
      exact subset_closure h0
    · have hT : Tendsto ℓ (𝓝[Ico 0 σ] σ) (𝓝 (ℓ σ)) :=
        (hℓ σ ⟨hσ0, hσt⟩).mono_left (nhdsWithin_mono _ fun r hr => ⟨hr.1, hr.2.le.trans hσt⟩)
      have : (𝓝[Ico 0 σ] σ).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico h.ne]
        exact right_mem_Icc.2 hσ0
      exact isClosed_closure.mem_of_tendsto hT (eventually_nhdsWithin_of_forall hlt)
  have hσA : ∀ r ∈ Icc 0 σ, ℓ r ∈ closure D := fun r hr => by
    rcases hr.2.eq_or_lt with h | h
    · rw [h]
      exact hσD
    · exact hlt r ⟨hr.1, h⟩
  have hσt' : σ < t := hσt.lt_of_ne fun h => hend (h ▸ hσD)
  have hmax : ∀ s' ∈ Ioc σ t, ¬ ∀ r ∈ Icc 0 s', ℓ r ∈ closure D := fun s' hs' h =>
    absurd (le_csSup hAb (show s' ∈ A from ⟨⟨hσ0.trans hs'.1.le, hs'.2⟩, h⟩)) (not_le.2 hs'.1)
  have hboth : ℓ σ ∈ range f₁ ∧ ℓ σ ∈ range f₂ := by
    by_contra hno
    obtain ⟨N, hN, hN'⟩ := hstep (ℓ σ) hσD (hC σ ⟨hσ0, hσt⟩).1 (hC σ ⟨hσ0, hσt⟩).2 hno
    have h3 : ∀ᶠ r in 𝓝[>] σ, r ∈ Icc 0 t := by
      filter_upwards [Ioo_mem_nhdsGT hσt'] with r hr
      exact ⟨hσ0.trans hr.1.le, hr.2.le⟩
    have h4 : Tendsto ℓ (𝓝[>] σ) (𝓝 (ℓ σ)) :=
      (hℓ σ ⟨hσ0, hσt⟩).mono_left (nhdsWithin_le_of_mem h3)
    have h5 : ∀ᶠ r in 𝓝[>] σ, ℓ r ∈ closure D := by
      filter_upwards [h4.eventually_mem hN, h3] with r hr hr'
      exact hN' ⟨hr, hC r hr'⟩
    obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 (inter_mem h5 h3)
    refine hmax u ⟨hu, (hsub ⟨hu, le_rfl⟩).2.2⟩ fun r hr => ?_
    rcases le_or_gt r σ with h | h
    · exact hσA r ⟨hr.1, h⟩
    · exact (hsub ⟨h, hr.2⟩).1
  exact ⟨σ, ⟨hσ0, hσt⟩, hσt', hσA, hboth.1, hboth.2, hmax⟩

/-- **A flow line from another room reaches a room only after a pinch of its own room.** -/
theorem line_exit (h28_3 : type_of% @IGBlueprint.n28_3)
    (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (hk : 2 < k) (hu : k < 4) (hp : IsProbabilityMeasure P)
    (hl : ordinarySample P (.plane (period k)) k z (π/2) h L)
    (hr : ordinarySample P (.plane (period k)) k z (-π/2) h R)
    (hg : ∀ᵐ x ∂P, ∀ e, BandRooms k z (wallData L R x) (ordinaryContour k (h x)) e)
    (h2 : ∀ θ φ : ℝ, (θ = π/2 ∨ θ = -π/2) → (φ = π/2 ∨ φ = -π/2) → TwoSeedRule k θ φ)
    (θ : ℝ) (hθ : θ = π/2 ∨ θ = -π/2) (w : ℂ) (Lθ : Ω → Ray)
    (hLθ : ordinarySample P (.plane (period k)) k w θ h Lθ) :
    ∀ᵐ x ∂P, ∀ (e : Side) (m : Lens), m.atWalls k (wallData L R x) e →
      w ∈ points (m.window z) →
      IsComp (points ((ordinaryContour k (h x)).openSide z e)) (points (m.window z)) →
      ∀ V, IsComp (points ((ordinaryContour k (h x)).openSide z e)) V → w ∉ V →
      ∀ t ∈ Icc (0:ℝ) 1, (planeBranch w (Lθ x)).run t ∈ pt '' V →
      ∃ s ∈ Icc 0 t, ∃ l : ℝ → ℂ, ContinuousOn l (Icc 0 s) ∧
        (∀ r ∈ Icc 0 s, l r ∈ closure (points m.dom) ∧
          (planeBranch w (Lθ x)).run r = pt (z + Complex.exp (l r))) ∧
        l s ∈ range (incidentPair k (wallData L R x) e).1.pos ∧
        l s ∈ range (incidentPair k (wallData L R x) e).2.pos ∧
        LastIn z (planeBranch w (Lθ x)) m s l := by
  have hk0 : 0 < k := by linarith
  have hk' : flowing k := ⟨hk0, hu⟩
  by_cases hwz : w = z
  · filter_upwards [hg] with x hx e m _ hw hmc
    exfalso
    obtain ⟨y, -, hy⟩ := hmc
    have h1 : w ∈ points ((ordinaryContour k (h x)).openSide z e) := by
      rw [hy] at hw
      exact connectedComponentIn_subset _ _ hw
    obtain ⟨u, -, hu⟩ := (hx e).1.surjOn h1
    rw [hwz] at hu
    exact Complex.exp_ne_zero u (by simpa using hu)
  have hzw : z ≠ w := Ne.symm hwz
  obtain ⟨hflow, -, -⟩ := band_parameters k hk0 hu
  have hgood : (Seed.flow k 0 0).good := PlaneTurn.flow_good hflow
  have hfits : (Background.plane (period k)).fits (.flow k 0 0) := hl.1
  have hU : (Background.plane (period k)).U = ⊤ := rfl
  have hpol := N28_4.polarity (Seed.flow k 0 0) hgood hk'.2 (sub_ne_zero.2 hzw)
  have hany : ∀ᵐ e ∂(Seed.flow k 0 0).rayLaw, True := Eventually.of_forall fun _ => trivial
  have hθ' : (π/2 : ℝ) = π/2 ∨ (π/2 : ℝ) = -π/2 := Or.inl rfl
  have hθ'' : (-π/2 : ℝ) = π/2 ∨ (-π/2 : ℝ) = -π/2 := Or.inr rfl
  filter_upwards [hg, cellLines k P z h L R h28_3 hk0 hu hp hl hr,
    N28_4.ae_ray_rep hk' hU hLθ.2.2 hpol, N28_4.ae_ray_rep hk' hU hl.2.2 hany,
    N28_4.ae_ray_rep hk' hU hr.2.2 hany,
    h2 (π/2) θ hθ' hθ (.plane (period k)) P h hfits hU hp hl.2.1 z w L Lθ hzw hl.2.2 hLθ.2.2,
    h2 (-π/2) θ hθ'' hθ (.plane (period k)) P h hfits hU hp hl.2.1 z w R Lθ hzw hr.2.2 hLθ.2.2]
    with x hx hcell hrep hrepL hrepR hruleL hruleR
  intro e m hm hw hmc V hV hwV t ht hrun
  obtain ⟨γ, hmiss0, hgen, hcob, hLog, hcont, ⟨i, hi⟩, hpath⟩ := hrep
  obtain ⟨γL, -, hgenL, hcobL, hLogL, hcontL, ⟨iL, hiL⟩, -⟩ := hrepL
  obtain ⟨γR, -, hgenR, hcobR, hLogR, hcontR, ⟨iR, hiR⟩, -⟩ := hrepR
  set c := ordinaryContour k (h x) with hc
  -- the two walls
  set b := incidentPair k (wallData L R x) e with hb
  have hcell' : b.1.line ∧ b.2.line ∧ N29_1.Above b.1.pos b.2.pos ∧
      N29_1.Above b.2.pos (N29_5.deckLine b.1 1) := hcell e
  have hP1 : ProperLine b.1.pos := N29_5.properLine_of_line hcell'.1
  have hP2 : ProperLine b.2.pos := N29_5.properLine_of_line hcell'.2.1
  obtain ⟨hgapo, hgapi⟩ := gap_facts k (wallData L R x) e (hcell e)
  have hgap : b.1.gapRegion b.2 = upSet b.1.pos ∩ downSet b.2.pos := rfl
  -- the line from `w`
  set bw : Passage := Passage.ray ⊤ w (Lθ x) k θ with hbw
  obtain ⟨hbwpos, -, hbwlim⟩ := N28_4.ray_passage hgen hcob hLog hcont hi w k θ
  have hmiss : ∀ v, γ.η v + w ≠ z := fun v hv => by
    apply hmiss0
    exact ⟨v, by rw [← hv]; ring⟩
  -- the room of `w` and its logarithm
  have hwside : w ∈ points (c.openSide z e) := by
    obtain ⟨y, -, hy⟩ := hmc
    rw [hy] at hw
    exact connectedComponentIn_subset _ _ hw
  obtain ⟨l0, hl0gap, hl0e⟩ := (hx e).1.surjOn hwside
  simp only at hl0gap hl0e
  have hinc : m.incident b.1 b.2 := hm.1
  obtain ⟨-, ⟨u0, hu0, hdom⟩, -⟩ := hinc
  have hDsub : points m.dom ⊆ b.1.gapRegion b.2 := by
    rw [hdom]
    exact connectedComponentIn_subset _ _
  have hDo : IsOpen (points m.dom) := m.dom.2
  have himg : IsOpen ((fun x => x + z) '' m.physical) := by
    refine (Homeomorph.addRight z).isOpenMap _ ?_
    unfold Lens.physical
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨d, hd, rfl⟩
    have h3 := (Complex.hasStrictDerivAt_exp d).map_nhds_eq (Complex.exp_ne_zero d)
    rw [← h3]
    exact image_mem_map (hDo.mem_nhds hd)
  have hwin : points (m.window z) = (fun x => x + z) '' (Complex.exp '' points m.dom) :=
    himg.interior_eq
  have hl0D : l0 ∈ points m.dom := by
    rw [hwin] at hw
    obtain ⟨_, ⟨d, hd, rfl⟩, hdw⟩ := hw
    have h3 : Complex.exp d = Complex.exp l0 := by
      have h4 : Complex.exp d + z = Complex.exp l0 + z := by
        rw [hl0e]; exact hdw
      exact add_right_cancel h4
    rwa [hgapi (hDsub hd) hl0gap h3] at hd
  have hη : Continuous γ.η := by
    have h3 : γ.η = fun t => Complex.exp (γ.tipLog t) :=
      funext fun t => (N29_1.exp_tipLog (hLog.tip t) (hLog.ne t)).symm
    rw [h3]
    exact Complex.continuous_exp.comp hcont
  have hglim : Tendsto (fun v => γ.η v + w - z) atBot (𝓝 (Complex.exp l0)) := by
    rw [hbwpos] at hbwlim
    have h3 := hbwlim.sub_const z
    rwa [show w - z = Complex.exp l0 by rw [← hl0e]; ring] at h3
  obtain ⟨β, hβc, hβe, hβlim⟩ := exists_log_lim
    (g := fun v => γ.η v + w - z) ((hη.add continuous_const).sub continuous_const)
    (fun v => sub_ne_zero.2 (hmiss v)) hglim
  have hbpos : bw.pos = fun v => Complex.exp (β v) + z := by
    rw [hbwpos]
    funext v
    rw [hβe]
    ring
  have hβexp : ∀ v, Complex.exp (β v) + z = γ.η v + w := fun v => by
    rw [hβe]
    ring
  have hl0o : l0 ∈ upSet b.1.pos ∩ downSet b.2.pos := hgap ▸ hl0gap
  have hβ0 : ∀ᶠ v in atBot, β v ∈ upSet b.1.pos ∩ downSet b.2.pos :=
    hβlim.eventually_mem ((hgap ▸ hgapo).mem_nhds hl0o)
  -- the line stays between the walls
  have hstay : ∀ (ψ : ℝ), (ψ = π/2 ∨ ψ = -π/2) → ∀ (Y : Ray) (f : ℝ → ℂ), ProperLine f →
      (∀ u, Complex.exp (f u) + z = (Passage.ray ⊤ z Y k ψ).pos u) →
      MeetRuleAt k (Passage.ray ⊤ z Y k ψ) bw → ∀ {S S' : Set ℂ}, SidePair f S S' →
      (∀ᶠ v in atBot, β v ∈ S) → ∀ v, β v ∈ closure S := by
    intro ψ hψ Y f hf hpos hrule S S' hS h0
    refine line_stays hf hβc (Passage.ray ⊤ z Y k ψ) bw z (funext fun u => (hpos u).symm)
      hbpos hk' hrule ?_ hS h0
    exact offset_sub_ray (⊤ : Window) z w Y (Lθ x) k ψ θ hψ hθ
  have hβC : ∀ v, β v ∈ closure (upSet b.1.pos) ∩ closure (downSet b.2.pos) := by
    have hpair : (∀ (u : ℝ), Complex.exp (b.1.pos u) + z
          = (Passage.ray ⊤ z (e.select (L x) (R x)) k (e.select (π/2) (-π/2))).pos u) ∧
        (∀ (u : ℝ), Complex.exp (b.2.pos u) + z
          = (Passage.ray ⊤ z (e.select (R x) (L x)) k (e.select (-π/2) (π/2))).pos u) := by
      have hposW : ∀ (γW : PlaneRay) (iW : ℤ) (Y : Ray) (ψ : ℝ), γW.generated →
          Tendsto γW.η atTop (cobounded ℂ) → N29_1.LogProps γW → Continuous γW.tipLog →
          Y = (γW.addIndex iW).sequence → ∀ (j i' : ℤ) (u : ℝ),
          Complex.exp (deck j (Ray.logPath ⊤ (Y.addIndex i') u)) + z
            = (Passage.ray ⊤ z Y k ψ).pos u := by
        intro γW iW Y ψ hgW hcW hLW hcoW hY j i' u
        rw [(N28_4.ray_passage hgW hcW hLW hcoW hY z k ψ).1]
        have hdeck : ∀ (j : ℤ) (y : ℂ), Complex.exp (deck j y) = Complex.exp y := fun j y =>
          Complex.exp_eq_exp_iff_exists_int.2 ⟨j, by unfold deck fullTurn; push_cast; ring⟩
        rw [hdeck, N27_1.TurnShift.logPath_addIndex, hdeck, hY,
          N29_1.logPath_sequence hLW.toTipProps iW u, hdeck,
          N29_1.exp_tipLog (hLW.tip u) (hLW.ne u)]
      have hL' := hposW γL iL (L x) (π/2) hgenL hcobL hLogL hcontL hiL
      have hR' := hposW γR iR (R x) (-π/2) hgenR hcobR hLogR hcontR hiR
      rw [hb]
      cases e
      · exact ⟨fun u => hL' _ _ u, fun u => hR' _ _ u⟩
      · exact ⟨fun u => hR' _ _ u, fun u => hL' _ _ u⟩
    intro v
    obtain ⟨hp1, hp2⟩ := hpair
    have hrule : ∀ (e' : Side),
        MeetRuleAt k (Passage.ray ⊤ z (e'.select (L x) (R x)) k (e'.select (π/2) (-π/2))) bw := by
      intro e'
      cases e'
      · exact hruleL.2.2
      · exact hruleR.2.2
    have hrule' : ∀ (e' : Side),
        MeetRuleAt k (Passage.ray ⊤ z (e'.select (R x) (L x)) k (e'.select (-π/2) (π/2))) bw := by
      intro e'
      cases e'
      · exact hruleR.2.2
      · exact hruleL.2.2
    have hψ1 : ∀ e' : Side, e'.select (π/2) (-π/2) = π/2 ∨ e'.select (π/2) (-π/2) = -π/2 := by
      intro e'; cases e'
      exacts [Or.inl rfl, Or.inr rfl]
    have hψ2 : ∀ e' : Side, e'.select (-π/2) (π/2) = π/2 ∨ e'.select (-π/2) (π/2) = -π/2 := by
      intro e'; cases e'
      exacts [Or.inr rfl, Or.inl rfl]
    refine ⟨?_, ?_⟩
    · exact hstay _ (hψ1 e) _ _ hP1 hp1 (hrule e) (S := upSet b.1.pos) (S' := downSet b.1.pos)
        (Or.inl ⟨rfl, rfl⟩) (hβ0.mono fun _ h => h.1) v
    · exact hstay _ (hψ2 e) _ _ hP2 hp2 (hrule' e) (S := downSet b.2.pos) (S' := upSet b.2.pos)
        (Or.inr ⟨rfl, rfl⟩) (hβ0.mono fun _ h => h.2) v
  -- the logarithm in the clock of the curve
  have hcurve : planeBranch w (Lθ x) = Curve.ofFun (fun u => translate w (pathFun γ u)) := hpath
  have hrunV : (planeBranch w (Lθ x)).run t ∈ pt '' V := hrun
  have htp : (Curve.ofFun (fun u => translate w (pathFun γ u))).run t ≠ pole := by
    rw [← hcurve]
    obtain ⟨y, -, hy⟩ := hrunV
    rw [← hy]
    exact OnePoint.coe_ne_infty y
  obtain ⟨ℓ, hℓc, hℓ0, hℓrun, hℓr⟩ :=
    run_log hgen hcob hmiss hwz hβc hβexp hβlim hl0e ht htp
  have hC : ∀ r ∈ Icc 0 t, ℓ r ∈ closure (upSet b.1.pos) ∩ closure (downSet b.2.pos) := by
    intro r hr
    rcases hℓr r hr with h3 | ⟨v, hv⟩
    · rw [h3]
      exact ⟨subset_closure hl0o.1, subset_closure hl0o.2⟩
    · rw [← hv]
      exact hβC v
  have hDeq : points m.dom = connectedComponentIn (upSet b.1.pos ∩ downSet b.2.pos) u0 := by
    rw [hdom, hgap]
  have hend : ℓ t ∉ closure (points m.dom) := by
    intro hcl
    obtain ⟨y, hyV, hy⟩ := hrunV
    have hrt : (planeBranch w (Lθ x)).run t = pt (z + Complex.exp (ℓ t)) := by
      rw [hcurve]
      exact hℓrun t ⟨ht.1, le_rfl⟩
    have hyeq : y = z + Complex.exp (ℓ t) := OnePoint.coe_injective (hy.trans hrt)
    have hVo : IsOpen V := by
      obtain ⟨y', -, hy'⟩ := hV
      rw [hy']
      exact (c.openSide z e).2.connectedComponentIn
    have hycl : y ∈ closure (points (m.window z)) := by
      have h3 : Continuous (fun u : ℂ => Complex.exp u + z) :=
        Complex.continuous_exp.add continuous_const
      have h4 := image_closure_subset_closure_image (s := points m.dom) h3 ⟨ℓ t, hcl, rfl⟩
      rw [hyeq, add_comm, hwin, image_image]
      exact h4
    obtain ⟨p, hpV, hpW⟩ := mem_closure_iff.1 hycl V hVo hyV
    apply hwV
    obtain ⟨y1, -, hy1⟩ := hV
    obtain ⟨y2, -, hy2⟩ := hmc
    rw [hy1] at hpV ⊢
    rw [hy2] at hpW hw
    rwa [connectedComponentIn_eq hpV, ← connectedComponentIn_eq hpW]
  rw [hDeq] at hend
  obtain ⟨s, hs, hst, hsD, hs1, hs2, hmax⟩ := path_pinch hP1 hP2 (u0 := u0) ht.1 hℓc
    (by rw [hℓ0, ← hDeq]; exact hl0D) hC hend
  refine ⟨s, hs, ℓ, hℓc.mono (Icc_subset_Icc_right hs.2), fun r hr => ⟨?_, ?_⟩, hs1, hs2, ?_⟩
  · rw [hDeq]
    exact hsD r hr
  · rw [hcurve]
    exact hℓrun r ⟨hr.1, hr.2.trans hs.2⟩
  · intro s' hs' _ l' hl'c heq hall
    have hsu : s < min s' t := lt_min hs' hst
    have hus : min s' t ≤ s' := min_le_left _ _
    have hut : min s' t ≤ t := min_le_right _ _
    have he : EqOn l' ℓ (Icc 0 (min s' t)) := by
      refine N29_11.eqOn_of_exp_eq (c := 0) (hl'c.mono (Icc_subset_Icc_right hus))
        (hℓc.mono (Icc_subset_Icc_right hut)) (fun r hr => ?_) ⟨le_rfl, hs.1.trans hsu.le⟩
        (heq ⟨le_rfl, hs.1⟩)
      have h1 := (hall r ⟨hr.1, hr.2.trans hus⟩).2
      rw [hcurve, hℓrun r ⟨hr.1, hr.2.trans hut⟩] at h1
      exact (add_left_cancel (OnePoint.coe_injective h1)).symm
    refine hmax (min s' t) ⟨hsu, hut⟩ fun r hr => ?_
    rw [← hDeq, ← he hr]
    exact (hall r ⟨hr.1, hr.2.trans hus⟩).1

end IGBlueprint.Lib.N34_4

import IGBlueprint.Lib.N14_2FinNoReturn
import IGBlueprint.Lib.RationalBallCover
import IGBlueprint.Lib.N3_2FreeLaw
import IGBlueprint.Lib.N14_2Null

/-! A measurable test for the accessibility of one curve from infinity off another, and its
validity for a curve read in a chart of a complementary component. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric

namespace IGBlueprint.Lib.N14_2Fin

open IGBlueprint IGBlueprint.Lib.N3_2 IGBlueprint.Lib.N15_3P IGBlueprint.Lib.SphereTopology
open IGBlueprint.Lib.N14_1 (ctr exists_rat_ball)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

local notation "I'" => unitInterval

/-- The families of rational disks with connected union reaching beyond radius `n`. -/
def Fam (n : ℕ) : Set (Finset (ℚ × ℚ × ℚ)) :=
  {s | IsPreconnected (rUnion s) ∧ ∃ q ∈ rUnion s, (n : ℝ) < ‖q‖}

/-- The point `x` is far-connected off the trace of `A`. -/
def FarS (A : Curve) (x : Sph) : Prop :=
  ∀ n : ℕ, ∃ s ∈ Fam n, (∀ b ∈ s, Disjoint A.trace (pt '' rball b)) ∧ x ∈ pt '' rUnion s

/-- An open rational disk on the sphere. -/
def odisk (b : ℚ × ℚ × ℚ) : Set Sph := pt '' ball (ctr b) (b.2.2 : ℝ)

theorem isOpen_odisk (b : ℚ × ℚ × ℚ) : IsOpen (odisk b) :=
  OnePoint.isOpenMap_coe _ isOpen_ball

/-- At rational times the second curve is densely far-connected off the first. -/
def Reach (p : Curve × Curve) : Prop :=
  ∀ b : ℚ × ℚ × ℚ, (∃ t : ℚ, (t : ℝ) ∈ Icc (0 : ℝ) 1 ∧ p.2.run t ∈ odisk b) →
    ∃ t : ℚ, (t : ℝ) ∈ Icc (0 : ℝ) 1 ∧ p.2.run t ∈ odisk b ∧ FarS p.1 (p.2.run t)

theorem isCompact_rUnion (s : Finset (ℚ × ℚ × ℚ)) : IsCompact (rUnion s) :=
  s.isCompact_biUnion fun _ _ => isCompact_closedBall _ _

theorem measurableSet_farS (t : ℝ) : MeasurableSet {p : Curve × Curve | FarS p.1 (p.2.run t)} := by
  have e : {p : Curve × Curve | FarS p.1 (p.2.run t)} =
      ⋂ n : ℕ, ⋃ s ∈ Fam n, (⋂ b ∈ s, {p : Curve × Curve | Disjoint p.1.trace (pt '' rball b)}) ∩
        {p : Curve × Curve | p.2.run t ∈ pt '' rUnion s} := by
    ext p
    simp only [FarS, mem_ofPred_eq, mem_iInter, mem_iUnion, mem_inter_iff, exists_prop]
  rw [e]
  refine MeasurableSet.iInter fun n => MeasurableSet.biUnion (Set.to_countable _) fun s _ =>
    MeasurableSet.inter ?_ ?_
  · exact Finset.measurableSet_biInter s fun b _ =>
      measurable_fst (measurableSet_disjoint (isCompact_rball b))
  · exact (N1_1.measurable_run t).comp measurable_snd
      (((isCompact_rUnion s).image OnePoint.continuous_coe).isClosed).measurableSet

theorem measurableSet_reach : MeasurableSet {p : Curve × Curve | Reach p} := by
  have hd (t : ℚ) (b : ℚ × ℚ × ℚ) :
      MeasurableSet {p : Curve × Curve | (t : ℝ) ∈ Icc (0 : ℝ) 1 ∧ p.2.run t ∈ odisk b} :=
    (MeasurableSet.const _).inter ((N1_1.measurable_run t).comp measurable_snd
      (isOpen_odisk b).measurableSet)
  have e : {p : Curve × Curve | Reach p} = ⋂ b : ℚ × ℚ × ℚ,
      (⋃ t : ℚ, {p : Curve × Curve | (t : ℝ) ∈ Icc (0 : ℝ) 1 ∧ p.2.run t ∈ odisk b})ᶜ ∪
      ⋃ t : ℚ, {p : Curve × Curve | (t : ℝ) ∈ Icc (0 : ℝ) 1 ∧ p.2.run t ∈ odisk b} ∩
        {p : Curve × Curve | FarS p.1 (p.2.run t)} := by
    ext p
    simp only [Reach, mem_ofPred_eq, mem_iInter, mem_union, mem_compl_iff, mem_iUnion,
      mem_inter_iff, and_assoc]
    exact forall_congr' fun b => imp_iff_not_or
  rw [e]
  exact MeasurableSet.iInter fun b => (MeasurableSet.iUnion fun t => hd t b).compl.union
    (MeasurableSet.iUnion fun t => (hd t b).inter (measurableSet_farS t))

/-- A curve in an open set at some time of `[0,1]` is there at a rational time. -/
theorem exists_rat_time {c : Curve} {O : Set Sph} (hO : IsOpen O) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (h : c.run t ∈ O) : ∃ q : ℚ, (q : ℝ) ∈ Icc (0 : ℝ) 1 ∧ c.run q ∈ O := by
  have hW : IsOpen (c.run ⁻¹' O) := hO.preimage (N17_2Window.continuous_run c)
  have hcl : t ∈ closure (Ioo (0 : ℝ) 1) := by rwa [closure_Ioo zero_ne_one]
  obtain ⟨y, hy, hy'⟩ := mem_closure_iff.1 hcl _ hW h
  obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_mem_open (hW.inter isOpen_Ioo) ⟨y, hy, hy'⟩
  exact ⟨q, Ioo_subset_Icc_self hq.2, hq.1⟩

/-- The test gives nearby far-connected points at every finite point of the second trace. -/
theorem dense_of_reach {A C : Curve} (h : Reach (A, C)) (p : ℂ) (hp : pt p ∈ C.trace)
    (ε : ℝ) (hε : 0 < ε) : ∃ p' : ℂ, pt p' ∈ C.trace ∧ ‖p' - p‖ < ε ∧ Far A p' := by
  obtain ⟨b, -, hb, hpb⟩ := exists_rat_ball (Ω := ball p ε) isOpen_ball (mem_ball_self hε)
  obtain ⟨t, ht, htp⟩ := hp
  obtain ⟨q, hq, hqb⟩ := exists_rat_time (c := C) (isOpen_odisk b) ht (by rw [htp]; exact ⟨p, hpb, rfl⟩)
  obtain ⟨q', hq', ⟨p', hp', he⟩, hfar⟩ := h b ⟨q, hq, hqb⟩
  refine ⟨p', he ▸ ⟨q', hq', rfl⟩, ?_, fun n => ?_⟩
  · rw [← dist_eq_norm]; exact hb (ball_subset_closedBall hp')
  · obtain ⟨s, hs, hsA, w, hw, hwe⟩ := hfar n
    have : w = p' := OnePoint.coe_injective (hwe.trans he.symm)
    exact ⟨s, hs, hsA, this ▸ hw⟩

/-- A simple half-plane chord with null real trace is in the open half-plane at a dense set of
times. -/
theorem dense_half {γ : Curve} (hs : γ.Simple) (hγ : halfChord γ) (h0 : volume γ.realTrace = 0)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {O : Set ℝ} (hO : IsOpen O) (htO : t ∈ O) :
    ∃ s ∈ O ∩ Ioo 0 1, γ.run s ∈ half := by
  by_contra! hno
  have hcl : t ∈ closure (Ioo (0 : ℝ) 1) := by rwa [closure_Ioo zero_ne_one]
  obtain ⟨y, hy, hy'⟩ := mem_closure_iff.1 hcl _ hO htO
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (hO.inter isOpen_Ioo) y ⟨hy, hy'⟩
  rw [Real.ball_eq_Ioo] at hball
  set J := Ioo (y - δ) (y + δ) with hJ
  have hJI : J ⊆ Icc 0 1 := fun s hs => Ioo_subset_Icc_self (hball hs).2
  have hne (s : ℝ) (hsJ : s ∈ J) : γ.run s ≠ pole := fun h => by
    have := hs (hJI hsJ) mem1 (h.trans hγ.2.1.symm)
    exact (hball hsJ).2.2.ne this
  have hreal (s : ℝ) (hsJ : s ∈ J) : realPt (value (γ.run s)).re = γ.run s := by
    obtain ⟨x, hx⟩ := N4_5B.frontier_real
      ⟨hγ.2.2 ⟨s, hJI hsJ, rfl⟩, hno s (hball hsJ)⟩ (hne s hsJ)
    rw [hx]
    rfl
  let r : ℝ → ℝ := fun s => (value (γ.run s)).re
  have hrc : ContinuousOn r J := fun s hsJ =>
    (Complex.continuous_re.continuousAt.comp ((N4_5.continuousAt_value (hne s hsJ)).comp
      (N17_2Window.continuous_run γ).continuousAt)).continuousWithinAt
  have hri : InjOn r J := fun s hsJ s' hsJ' he => hs (hJI hsJ) (hJI hsJ') (by
    rw [← hreal s hsJ, ← hreal s' hsJ']
    exact congrArg realPt he)
  have hrt : r '' J ⊆ γ.realTrace := by
    rintro _ ⟨s, hsJ, rfl⟩
    show realPt (value (γ.run s)).re ∈ γ.trace
    rw [hreal s hsJ]
    exact ⟨s, hJI hsJ, rfl⟩
  have hoc : (r '' J).OrdConnected := (isPreconnected_Ioo.image r hrc).ordConnected
  have hy1 : y ∈ J := ⟨by linarith, by linarith⟩
  have hy2 : y + δ / 2 ∈ J := ⟨by linarith, by linarith⟩
  have hdiff : r y ≠ r (y + δ / 2) := fun he => by
    have := hri hy1 hy2 he
    linarith
  have hsub : uIcc (r y) (r (y + δ / 2)) ⊆ γ.realTrace :=
    (hoc.uIcc_subset ⟨y, hy1, rfl⟩ ⟨_, hy2, rfl⟩).trans hrt
  have hv := measure_mono_null hsub h0
  rw [Real.volume_interval, ENNReal.ofReal_eq_zero] at hv
  exact absurd hv (not_le.2 (abs_pos.2 (sub_ne_zero.2 hdiff.symm)))

/-- Points of a complementary component reaching the pole are far-connected. -/
theorem farS_of_mem {A : Curve} {V : Region} (hV : IsComp A.traceᶜ V) (hp : pole ∈ A.trace)
    (hcl : pole ∈ closure V) {x : Sph} (hx : x ∈ V) : FarS A x := by
  have hVA : V ⊆ A.traceᶜ := isComp_subset hV
  have hVp : pole ∉ V := fun h => hVA h hp
  have hreg := isRegion_of_isComp_compl (N37_3.isCompact_trace A) hV
  have hVo : IsOpen (pt ⁻¹' V) := isOpen_preimage_pt hreg.1
  have hVc := isConnected_preimage_pt hreg.2 hVp
  intro n
  have hN : IsOpen ((pt '' closedBall (0 : ℂ) n)ᶜ : Set Sph) :=
    OnePoint.isOpen_compl_image_coe.2 ⟨isClosed_closedBall, isCompact_closedBall 0 (n : ℝ)⟩
  have hpN : pole ∈ ((pt '' closedBall (0 : ℂ) n)ᶜ : Set Sph) := by
    rintro ⟨y, -, hy⟩
    exact OnePoint.coe_ne_infty y hy
  obtain ⟨q, hqN, hqV⟩ := mem_closure_iff.1 hcl _ hN hpN
  have hqp : pt (value q) = q := pt_value_eq fun h => hVp (h ▸ hqV)
  have hxp : pt (value x) = x := pt_value_eq fun h => hVp (h ▸ hx)
  obtain ⟨s, h1, h2, h3, h4⟩ := chain_of_open hVo hVc.isPreconnected
    (show value x ∈ pt ⁻¹' V by show pt (value x) ∈ V; rwa [hxp])
    (show value q ∈ pt ⁻¹' V by show pt (value q) ∈ V; rwa [hqp])
  refine ⟨s, ⟨h1, value q, h4, ?_⟩, fun b hb => ?_, value x, h3, hxp⟩
  · by_contra! hle
    exact hqN ⟨value q, by rwa [mem_closedBall, dist_zero_right], hqp⟩
  · rw [Set.disjoint_left]
    rintro _ hyA ⟨z, hz, rfl⟩
    exact hVA (h2 (mem_iUnion₂.2 ⟨b, hb, hz⟩)) hyA

/-- **The test holds for a chord read in a chart of a complementary component.** -/
theorem reach_of_chart {A γ : Curve} {V : Region} {g : SphereMap} (hV : IsComp A.traceᶜ V)
    (hg : ChordChart g V (pt 0) pole) (hp : pole ∈ A.trace) (hs : γ.Simple) (hγ : halfChord γ)
    (h0 : volume γ.realTrace = 0) : Reach (A, γ.map g) := by
  have hgc := hg.1.2
  have hbij := hg.1.1.2.2.1
  obtain ⟨φ, -, -, -, hsurj, hφ⟩ := map_time hγ.2.2 hgc
    (by rw [hγ.1, hγ.2.1, hg.2.1, hg.2.2]; exact OnePoint.coe_ne_infty _)
  have hcl : pole ∈ closure V := by
    have h := hgc.image_closure (mem_image_of_mem g N17_2Chart.pole_mem)
    rwa [hbij.image_eq, hg.2.2] at h
  rintro b ⟨t, ht, htb⟩
  obtain ⟨τ, hτ⟩ := hsurj ⟨t, ht⟩
  have hτb : g (γ.run τ) ∈ odisk b := by
    rw [← hφ, hτ]; exact htb
  -- a neighbourhood of the time is carried into the disk
  have hcont : ContinuousOn (fun s : ℝ => g (γ.run s)) (Icc 0 1) :=
    hgc.comp (N17_2Window.continuous_run γ).continuousOn fun s hs => hγ.2.2 ⟨s, hs, rfl⟩
  obtain ⟨O, hO, hOe⟩ := (_root_.continuousOn_iff'.1 hcont) _ (isOpen_odisk b)
  have hτO : (τ : ℝ) ∈ O := by
    have h : (τ : ℝ) ∈ (fun s : ℝ => g (γ.run s)) ⁻¹' odisk b ∩ Icc 0 1 := ⟨hτb, τ.2⟩
    rw [hOe] at h
    exact h.1
  obtain ⟨σ, ⟨hσO, hσI⟩, hσ⟩ := dense_half hs hγ h0 τ.2 hO hτO
  have hσI' : σ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hσI
  have hσb : g (γ.run σ) ∈ odisk b := by
    have h : σ ∈ O ∩ Icc 0 1 := ⟨hσO, hσI'⟩
    rw [← hOe] at h
    exact h.1
  have hreg := isRegion_of_isComp_compl (N37_3.isCompact_trace A) hV
  have hrun : (γ.map g).run (φ ⟨σ, hσI'⟩) ∈ odisk b ∩ V := by
    rw [hφ]; exact ⟨hσb, hbij.mapsTo hσ⟩
  obtain ⟨q, hq, hqb, hqV⟩ := exists_rat_time ((isOpen_odisk b).inter hreg.1) (φ ⟨σ, hσI'⟩).2 hrun
  exact ⟨q, hq, hqb, farS_of_mem hV hp hcl hqV⟩

/-- The almost sure facts on an ordinary adjacent chord. -/
theorem ae_good {k a b : ℝ} (hk : ordinary k) (ha : -2 < a) (hb : -2 < b) :
    ∀ᵐ c ∂adjLaw k a b, c.Simple ∧ halfChord c ∧ volume c.realTrace = 0 := by
  have hl : (Word.adjacent a b).legal := by
    refine ⟨ordered_adj a b, fun s r hr => ?_⟩
    rw [cum_adjacent_side _ _ _ hr]
    cases s
    · exact ha
    · exact hb
  filter_upwards [good_adjacent hk ha hb, N14_2.ordinary_null hk hl] with c h1 h2
  exact ⟨h1.1, h1.2, h2⟩

end IGBlueprint.Lib.N14_2Fin

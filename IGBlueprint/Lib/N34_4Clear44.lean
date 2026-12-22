import IGBlueprint.Lib.N34_4SlotDefs
import IGBlueprint.Lib.N27_4TwoSlitCutActive

/-!
# Node 34.4: the clear events

`clear44` is null measurable, and every small box at a captured contact is clear.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_4

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N27_3 IGBlueprint.Lib.N27_4

/-- An injective holomorphic function on the half plane maps open subsets to open sets. -/
theorem isOpen_image_of_injOn44 {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f IGBlueprint.H)
    (hi : InjOn f IGBlueprint.H) {U : Set ℂ} (hU : IsOpen U) (hUH : U ⊆ IGBlueprint.H) :
    IsOpen (f '' U) := by
  have hH : IsOpen IGBlueprint.H := isOpen_lt continuous_const Complex.continuous_im
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨z, hz, rfl⟩
  have han : AnalyticAt ℂ f z := hd.analyticAt (hH.mem_nhds (hUH hz))
  rcases han.eventually_constant_or_nhds_le_map_nhds with h | h
  · have h0 : ∀ᶠ x in 𝓝[≠] z, x ∈ IGBlueprint.H :=
      mem_nhdsWithin_of_mem_nhds (hH.mem_nhds (hUH hz))
    have h1 : ∀ᶠ x in 𝓝[≠] z, f x = f z ∧ x ∈ IGBlueprint.H ∧ x ≠ z :=
      (h.filter_mono nhdsWithin_le_nhds).and (h0.and self_mem_nhdsWithin)
    obtain ⟨x, hx1, hx2, hx3⟩ := h1.exists
    exact absurd (hi hx2 (hUH hz) hx1) hx3
  · exact h (image_mem_map (hU.mem_nhds hz))

/-- Points of the receiver near a point of its visible part lie on the visible part. -/
theorem near_visible44 {f : ℂ → ℂ} {S : Stage} {s : ℝ≥0} {c : ℝ → ℂ} {τ : ℝ → ℝ}
    (hV : VisibleRead f S s c τ) (hS : InnerStage S)
    (hd : DifferentiableOn ℂ f IGBlueprint.H) (hi : InjOn f IGBlueprint.H)
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    ∃ r > 0, ∀ z ∈ IGBlueprint.H, z ∈ ball (c u) r → ∀ t : ℝ≥0, S.η t = f z →
      z ∈ c '' Icc 0 1 := by
  obtain ⟨hg, -, -, hl, hsimple, -, -⟩ := hS
  have hH : IsOpen IGBlueprint.H := isOpen_lt continuous_const Complex.continuous_im
  have hcu : c u ∈ IGBlueprint.H := hV.mem ⟨hu.1, hu.2.le⟩
  by_contra hcon
  have hbad : ∀ n : ℕ, ∃ z ∈ IGBlueprint.H, z ∈ ball (c u) (1 / ((n : ℝ) + 1)) ∧
      ∃ t : ℝ≥0, S.η t = f z ∧ z ∉ c '' Icc 0 1 := by
    intro n
    by_contra h
    refine hcon ⟨1 / ((n : ℝ) + 1), by positivity, fun z hz hzb t ht => ?_⟩
    by_contra hz'
    exact h ⟨z, hz, hzb, t, ht, hz'⟩
  choose z hzH hzb t hzt hzc using hbad
  have hzlim : Tendsto z atTop (𝓝 (c u)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => (mem_ball.1 (hzb n)).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hrun : ∀ n, S.path.run (StrongMarkov.cl S (t n)) = pt (f (z n)) := fun n => by
    rw [run_cl_eq_pt_eta hg hl, hzt n]
  obtain ⟨σ, hσ, ms, hms, hlim⟩ := isCompact_Icc.tendsto_subseq
    (x := fun n => StrongMarkov.cl S (t n)) fun n => StrongMarkov.cl_mem S (t n)
  have hmid : τ u ∈ Icc (0 : ℝ) 1 := by
    have h := hV.clock_mem ⟨hu.1.le, hu.2.le⟩
    exact ⟨h.1.le, h.2.le⟩
  have h1 : Tendsto (fun n => S.path.run (StrongMarkov.cl S (t (ms n)))) atTop
      (𝓝 (S.path.run σ)) := ((N17_2Window.continuous_run _).tendsto σ).comp hlim
  have h2 : Tendsto (fun n => S.path.run (StrongMarkov.cl S (t (ms n)))) atTop
      (𝓝 (pt (f (c u)))) := by
    have h3 : ContinuousAt f (c u) := (hd.differentiableAt (hH.mem_nhds hcu)).continuousAt
    have h4 : Tendsto (fun n => pt (f (z (ms n)))) atTop (𝓝 (pt (f (c u)))) :=
      (OnePoint.continuous_coe.tendsto _).comp (h3.tendsto.comp (hzlim.comp hms.tendsto_atTop))
    exact h4.congr fun n => (hrun (ms n)).symm
  have hσ' : σ = τ u := by
    refine hsimple hσ hmid ?_
    rw [← hV.read u ⟨hu.1, hu.2.le⟩]
    exact tendsto_nhds_unique h1 h2
  have h01 : τ 0 < τ u := hV.clock_mono ⟨le_rfl, zero_le_one⟩ ⟨hu.1.le, hu.2.le⟩ hu.1
  have h11 : τ u < τ 1 := hV.clock_mono ⟨hu.1.le, hu.2.le⟩ ⟨zero_le_one, le_rfl⟩ hu.2
  have hev : ∀ᶠ n in atTop, StrongMarkov.cl S (t (ms n)) ∈ Ioo (τ 0) (τ 1) :=
    hlim.eventually (Ioo_mem_nhds (hσ' ▸ h01) (hσ' ▸ h11))
  obtain ⟨n, hn⟩ := hev.exists
  obtain ⟨v, hv, hτv⟩ := intermediate_value_Icc zero_le_one hV.clock_cont ⟨hn.1.le, hn.2.le⟩
  have hv0 : 0 < v := by
    refine hv.1.lt_of_ne fun h => ?_
    rw [← h] at hτv
    exact hn.1.ne hτv
  have h5 : pt (f (c v)) = pt (f (z (ms n))) := by
    rw [hV.read v ⟨hv0, hv.2⟩, hτv, hrun]
  have h6 : c v = z (ms n) :=
    hi (hV.mem ⟨hv0, hv.2⟩) (hzH _) (OnePoint.coe_injective h5)
  exact hzc (ms n) ⟨v, hv, h6⟩

/-- A point is taken by `F` on a compact disk away from the set `K` if approximate solutions stay
away from `K`. -/
theorem measurableSet_hit_away44 {X : Type*} [MeasurableSpace X] {w : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    {F : X → ℂ → ℂ} {p : X → ℂ} {D : X → ℂ → ℝ}
    (hF : ∀ z ∈ closedBall w ρ, Measurable fun x => F x z) (hp : Measurable p)
    (hD : ∀ z, Measurable fun x => D x z) :
    ∃ A : Set X, MeasurableSet A ∧ ∀ x, ContinuousOn (F x) (closedBall w ρ) →
      Continuous (D x) →
      (x ∈ A ↔ ∃ z ∈ closedBall w ρ, F x z = p x ∧ 0 < D x z) := by
  have hne : Nonempty (closedBall w ρ) := ⟨⟨w, mem_closedBall_self hρ.le⟩⟩
  set d : ℕ → closedBall w ρ := TopologicalSpace.denseSeq (closedBall w ρ) with hd_def
  have hd : DenseRange d := TopologicalSpace.denseRange_denseSeq _
  refine ⟨⋃ m : ℕ, ⋂ j : ℕ, ⋃ i : ℕ,
    {x | ‖F x (d i) - p x‖ < 1 / ((j : ℝ) + 1)} ∩ {x | 1 / ((m : ℝ) + 1) < D x (d i)}, ?_, ?_⟩
  · refine MeasurableSet.iUnion fun m => MeasurableSet.iInter fun j =>
      MeasurableSet.iUnion fun i => ?_
    exact (measurableSet_lt ((hF _ (d i).2).sub hp).norm measurable_const).inter
      (measurableSet_lt measurable_const (hD _))
  intro x hFc hDc
  have hFc' : Continuous fun z : closedBall w ρ => F x z := hFc.restrict
  have hDc' : Continuous fun z : closedBall w ρ => D x z := hDc.comp continuous_subtype_val
  simp only [mem_iUnion, mem_iInter, mem_inter_iff, mem_setOf_eq]
  constructor
  · rintro ⟨m, hm⟩
    choose i hi using hm
    haveI : CompactSpace (closedBall w ρ) :=
      isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
    obtain ⟨z, -, ms, hms, hlim⟩ := isCompact_univ.tendsto_subseq
      (x := fun j => d (i j)) fun _ => mem_univ _
    refine ⟨z, z.2, ?_, ?_⟩
    · have h1 : Tendsto (fun j => ‖F x (d (i (ms j))) - p x‖) atTop (𝓝 ‖F x z - p x‖) :=
        ((hFc'.sub continuous_const).norm.tendsto z).comp hlim
      have h2 : Tendsto (fun j => ‖F x (d (i (ms j))) - p x‖) atTop (𝓝 0) :=
        squeeze_zero (fun _ => norm_nonneg _) (fun j => (hi (ms j)).1.le)
          (tendsto_one_div_add_atTop_nhds_zero_nat.comp hms.tendsto_atTop)
      have h3 := tendsto_nhds_unique h1 h2
      rwa [norm_eq_zero, sub_eq_zero] at h3
    · have h1 : Tendsto (fun j => D x (d (i (ms j)))) atTop (𝓝 (D x z)) :=
        (hDc'.tendsto z).comp hlim
      exact lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / ((m : ℝ) + 1))
        (ge_of_tendsto' h1 fun j => (hi (ms j)).2.le)
  · rintro ⟨z, hz, hFz, hDz⟩
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hDz
    refine ⟨m, fun j => ?_⟩
    have hopen : IsOpen {y : closedBall w ρ | ‖F x y - p x‖ < 1 / ((j : ℝ) + 1) ∧
        1 / ((m : ℝ) + 1) < D x y} :=
      (isOpen_lt (hFc'.sub continuous_const).norm continuous_const).inter
        (isOpen_lt continuous_const hDc')
    obtain ⟨i, hi⟩ := hd.exists_mem_open hopen ⟨⟨z, hz⟩, by
      refine ⟨?_, hm⟩
      change ‖F x z - p x‖ < _
      rw [hFz, sub_self, norm_zero]
      positivity⟩
    exact ⟨i, hi⟩

/-- The clear events: measurable up to null sets, and every small box at a captured contact is
clear. -/
theorem clear44_facts {k δ_col : ℝ} {e : Side} {g : GatePair} (_hk : flowing k)
    (hg : g.ordered k e) {p : CorridorNestSpec g δ_col} {Ψ : Fld p.obsWin → Curve × Curve}
    {t_L t_R : ℚ} {E : Set HField} {f₀ : HField → ℂ → ℂ} {a₀ : HField → ℂ → ℝ}
    {uL_of uR_of : HField → ℝ}
    (I : ClearInputs k e g p Ψ t_L t_R E f₀ a₀ uL_of uR_of) :
    (∀ M : Set ℂ, Box44 M → NullMeasurableSet (clear44 k e g p Ψ f₀ a₀ M) (refLaw k e g E)) ∧
    ∀ᵐ h ∂refLaw k e g E,
      let a := boundaryPassage k g.α (Ψ (refVisible k e g p f₀ a₀ h)).1
      let b := boundaryPassage k g.β (Ψ (refVisible k e g p f₀ a₀ h)).2
      ∀ q ∈ a.gateContacts b, p.captures a b q →
        ∃ r > 0, ∀ M : Set ℂ, Box44 M → M ⊆ ball (a.pos q.1) r →
          h ∈ clear44 k e g p Ψ f₀ a₀ M := by
  have hsample := ae_refSample hg I.geom I.graph
  have hsx := (refTimes_pos I).1
  constructor
  · rintro M ⟨u, v, ρ, hρ, rfl⟩
    have hρ' : (0 : ℝ) < ρ := by exact_mod_cast hρ
    set w : ℂ := ⟨u, v⟩ with hw
    by_cases hM : closedBall w (ρ : ℝ) ⊆ points p.obsWin
    swap
    · have h0 : clear44 k e g p Ψ f₀ a₀ (closedBall w (ρ : ℝ)) = ∅ :=
        eq_empty_of_forall_notMem fun h hh => hM hh.1
      rw [h0]
      exact MeasurableSet.empty.nullMeasurableSet
    have hMH : closedBall w (ρ : ℝ) ⊆ IGBlueprint.H := hM.trans p.obsWin_sub_H
    -- measurable versions of the chart, the visible curve and the receiver
    let F : HField → ℂ → ℂ := fun h z => E.indicator (fun h' => f₀ h' z) h
    let V : HField → Fld p.obsWin := I.hT.mk _
    let c : HField → Curve := fun h => (Ψ (V h)).1
    have hVm : Measurable V := I.hT.measurable_mk
    have hcm : Measurable c := measurable_fst.comp (I.hΨ.comp hVm)
    have hRm : Measurable fun h => refReceiver k e g h := by
      unfold refReceiver
      cases e
      · exact N62_4.measurable_uniformStageGraph.comp
          (measurable_const.prodMk (N25_2.measurable_add_fld _))
      · exact N62_4.measurable_uniformStageGraph.comp
          (measurable_const.prodMk measurable_id)
    have hFm : ∀ z ∈ IGBlueprint.H, Measurable fun h => F h z := fun z hz => I.hf₀ z hz
    -- the distance to the visible arc
    let D : HField → ℂ → ℝ := fun h z =>
      ⨅ r : ℚ, ‖z - value ((c h).run (max 0 (min (r : ℝ) 1)))‖
    have hDm : ∀ z, Measurable fun h => D h z := fun z => by
      refine Measurable.iInf fun r => (measurable_const.sub ?_).norm
      exact N1_1.measurable_value.comp ((N1_1.measurable_run _).comp hcm)
    -- the bad events at rational times
    have hbad : ∀ (n : ℕ) (q : ℚ), ∃ A : Set HField, MeasurableSet A ∧ ∀ h,
        ContinuousOn (F h) (closedBall w ((ρ : ℝ) * (1 - 1 / ((n : ℝ) + 2)))) → Continuous (D h) →
        (h ∈ A ↔ ∃ z ∈ closedBall w ((ρ : ℝ) * (1 - 1 / ((n : ℝ) + 2))),
          F h z = (refReceiver k e g h).η (q : ℝ).toNNReal ∧ 0 < D h z) := by
      intro n q
      have h1 : (0 : ℝ) < 1 - 1 / ((n : ℝ) + 2) := by
        have h2 : 1 / ((n : ℝ) + 2) < 1 := by
          rw [div_lt_one (by positivity)]
          have := n.cast_nonneg (α := ℝ)
          linarith
        linarith
      have h3 : closedBall w ((ρ : ℝ) * (1 - 1 / ((n : ℝ) + 2))) ⊆ closedBall w ρ := by
        refine closedBall_subset_closedBall (mul_le_of_le_one_right hρ'.le ?_)
        have : 0 ≤ 1 / ((n : ℝ) + 2) := by positivity
        linarith
      exact measurableSet_hit_away44 (mul_pos hρ' h1) (fun z hz => hFm z (hMH (h3 hz)))
        ((N2_8Transfer.measurable_eta_at _).comp hRm) hDm
    choose A hAm hA using hbad
    refine ⟨(⋃ n, ⋃ q, A n q)ᶜ,
      (MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun q => hAm n q).compl, ?_⟩
    have hE : ∀ᵐ h ∂refLaw k e g E, h ∈ E := ae_restrict_mem I.hE
    refine Filter.eventuallyEq_set.2 ?_
    filter_upwards [hsample, I.hT.ae_eq_mk, hE] with h hs hV hE
    have hFf : F h = f₀ h := funext fun z => indicator_of_mem hE _
    have hcv : (Ψ (refVisible k e g p f₀ a₀ h)).1 = c h := by
      change _ = (Ψ (I.hT.mk _ h)).1
      rw [← hV]
    obtain ⟨-, -, -, τ, hR⟩ := hs.read_x hsx
    rw [hcv] at hR
    set γ : ℝ → ℂ := fun x => value ((c h).run x) with hγ
    have hγc : ContinuousOn γ (Icc 0 1) := hR.cont
    have hK : IsCompact (γ '' Icc 0 1) := isCompact_Icc.image_of_continuousOn hγc
    have hKne : (γ '' Icc 0 1).Nonempty := (nonempty_Icc.2 zero_le_one).image _
    have hDeq : D h = fun z => infDist z (γ '' Icc 0 1) := by
      funext z
      have hbdd : BddBelow (range fun r : ℚ => ‖z - value ((c h).run (max 0 (min (r : ℝ) 1)))‖) :=
        ⟨0, by rintro _ ⟨r, rfl⟩; exact norm_nonneg _⟩
      refine le_antisymm ?_ (le_ciInf fun r => ?_)
      · refine (le_infDist hKne).2 fun y hy => ?_
        obtain ⟨x, hx, rfl⟩ := hy
        have hclamp : Continuous fun x : ℝ => max (0 : ℝ) (min x 1) :=
          continuous_const.max (continuous_id.min continuous_const)
        have hcont : Continuous fun x : ℝ => ‖z - γ (max 0 (min x 1))‖ :=
          (continuous_const.sub (hγc.comp_continuous hclamp fun x =>
            ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩)).norm
        have hle : ∀ x : ℝ, D h z ≤ ‖z - γ (max 0 (min x 1))‖ := by
          intro x
          have hd : DenseRange ((↑) : ℚ → ℝ) := Rat.denseRange_cast
          exact hd.induction_on (p := fun x => D h z ≤ ‖z - γ (max 0 (min x 1))‖) x
            (isClosed_le continuous_const hcont) fun r => ciInf_le hbdd r
        have h1 := hle x
        rwa [min_eq_left hx.2, max_eq_right hx.1, ← dist_eq_norm] at h1
      · rw [← dist_eq_norm]
        exact infDist_le_dist_of_mem
          ⟨_, ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩, rfl⟩
    have hDc : Continuous (D h) := by
      rw [hDeq]
      exact continuous_infDist_pt _
    have hDpos : ∀ z, 0 < D h z ↔ z ∉ γ '' Icc 0 1 := by
      intro z
      rw [hDeq]
      exact (hK.isClosed.notMem_iff_infDist_pos hKne).symm
    have hFc : ∀ n : ℕ,
        ContinuousOn (F h) (closedBall w ((ρ : ℝ) * (1 - 1 / ((n : ℝ) + 2)))) := by
      intro n
      rw [hFf]
      refine hs.diff.continuousOn.mono ((closedBall_subset_closedBall
        (mul_le_of_le_one_right hρ'.le ?_)).trans hMH)
      have : 0 ≤ 1 / ((n : ℝ) + 2) := by positivity
      linarith
    have hinj : InjOn (f₀ h) IGBlueprint.H := hs.bij.injOn
    have hηc : Continuous (refReceiver k e g h).η := N4_3Start.eta_continuous hs.receiver.1
    have hint : interior (closedBall w (ρ : ℝ)) = ball w ρ := interior_closedBall _ hρ'.ne'
    have hsmall : ∀ n : ℕ,
        closedBall w ((ρ : ℝ) * (1 - 1 / ((n : ℝ) + 2))) ⊆ ball w ρ := by
      intro n
      refine closedBall_subset_ball ?_
      have : 0 < 1 / ((n : ℝ) + 2) := by positivity
      exact mul_lt_of_lt_one_right hρ' (by linarith)
    have hetai : Function.Injective (refReceiver k e g h).η := by
      obtain ⟨hgen, hWc, hW0, hl, hsimp, -, -⟩ := hs.receiver
      exact eta_injective_of_simple hgen hWc hW0 hl hsimp
    have hcont : Continuous fun x : ℝ => (refReceiver k e g h).η x.toNNReal :=
      hηc.comp continuous_real_toNNReal
    have hopen : ∀ U : Set ℂ, IsOpen U → U ⊆ ball w (ρ : ℝ) →
        IsOpen ((fun x : ℝ => (refReceiver k e g h).η x.toNNReal) ⁻¹' (f₀ h '' U)) :=
      fun U hU hUb => (isOpen_image_of_injOn44 hs.diff hinj hU fun y hy =>
        hMH (ball_subset_closedBall (hUb hy))).preimage hcont
    have hclear : h ∈ clear44 k e g p Ψ f₀ a₀ (closedBall w ρ) ↔
        ∀ t : ℝ≥0, ∀ z ∈ ball w (ρ : ℝ), (refReceiver k e g h).η t = f₀ h z →
          z ∈ γ '' Icc 0 1 := by
      have hpos : (boundaryPassage k g.α (Ψ (refVisible k e g p f₀ a₀ h)).1).pos = γ := by
        rw [hcv]
        rfl
      change (_ ∧ _) ↔ _
      rw [hint, hpos]
      constructor
      · rintro ⟨-, hcl⟩ t z hz ht
        by_contra hzK
        -- away from the arc, only the image of its starting point can be read on it
        have hstart : ∀ s : ℝ≥0, ∀ y ∈ ball w (ρ : ℝ) \ γ '' Icc 0 1,
            (refReceiver k e g h).η s = f₀ h y → (refReceiver k e g h).η s = f₀ h (γ 0) := by
          intro s y hy hsy
          obtain ⟨v, ⟨x, hx, rfl⟩, hfv⟩ := hcl s ⟨y, hy.1, hsy.symm⟩
          rcases hx.1.lt_or_eq with h0 | h0
          · have h1 : γ x = y := hinj (hR.mem ⟨h0, hx.2⟩)
              (hMH (ball_subset_closedBall hy.1)) (hfv.trans hsy)
            exact absurd ⟨x, hx, h1⟩ hy.2
          · rw [← hfv, ← h0]
        have hU : IsOpen (ball w (ρ : ℝ) \ γ '' Icc 0 1) := isOpen_ball.sdiff hK.isClosed
        have hmem : (t : ℝ) ∈ (fun x : ℝ => (refReceiver k e g h).η x.toNNReal) ⁻¹'
            (f₀ h '' (ball w (ρ : ℝ) \ γ '' Icc 0 1)) := by
          refine ⟨z, ⟨hz, hzK⟩, ?_⟩
          simp only [Real.toNNReal_coe]
          exact ht.symm
        obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.1 (hopen _ hU sdiff_subset) _ hmem
        have hmem' : (t : ℝ) + δ / 2 ∈ ball (t : ℝ) δ := by
          rw [mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ)]
          exact half_lt_self hδ
        obtain ⟨z', hz', hz't⟩ := hsub hmem'
        have h1 := hstart t z ⟨hz, hzK⟩ ht
        have h2 := hstart _ z' hz' hz't.symm
        have h3 := congrArg (fun x : ℝ≥0 => (x : ℝ)) (hetai (h1.trans h2.symm))
        have h4 : (0 : ℝ) ≤ (t : ℝ) + δ / 2 := add_nonneg t.coe_nonneg (half_pos hδ).le
        simp only [Real.coe_toNNReal _ h4] at h3
        linarith
      · intro hcl
        refine ⟨hM, fun t ht => ?_⟩
        obtain ⟨z, hz, hzt⟩ := ht
        exact ⟨z, hcl t z hz hzt.symm, hzt⟩
    rw [hclear]
    simp only [mem_compl_iff, mem_iUnion, not_exists]
    constructor
    · intro hcl n q hmem
      obtain ⟨z, hz, hFz, hDz⟩ := (hA n q h (hFc n) hDc).1 hmem
      rw [hFf] at hFz
      exact (hDpos z).1 hDz (hcl _ z (hsmall n hz) hFz.symm)
    · intro hcl t z hz ht
      by_contra hzK
      have hU : IsOpen (ball w (ρ : ℝ) \ γ '' Icc 0 1) := isOpen_ball.sdiff hK.isClosed
      have hmem : (t : ℝ) ∈ (fun x : ℝ => (refReceiver k e g h).η x.toNNReal) ⁻¹'
          (f₀ h '' (ball w (ρ : ℝ) \ γ '' Icc 0 1)) := by
        refine ⟨z, ⟨hz, hzK⟩, ?_⟩
        simp only [Real.toNNReal_coe]
        exact ht.symm
      obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_mem_open (hopen _ hU sdiff_subset) ⟨_, hmem⟩
      obtain ⟨z', ⟨hz', hzK'⟩, hz't⟩ := hq
      obtain ⟨n, hn⟩ : ∃ n : ℕ, z' ∈ closedBall w ((ρ : ℝ) * (1 - 1 / ((n : ℝ) + 2))) := by
        have h1 : dist z' w < ρ := mem_ball.1 hz'
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt
          (show (0 : ℝ) < (ρ - dist z' w) / ρ from div_pos (sub_pos.2 h1) hρ')
        refine ⟨n, mem_closedBall.2 ?_⟩
        have h2 : 1 / ((n : ℝ) + 2) ≤ 1 / ((n : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
        have h3 := h2.trans_lt hn
        rw [lt_div_iff₀ hρ'] at h3
        nlinarith
      exact hcl n q ((hA n q h (hFc n) hDc).2 ⟨z', hn, by rw [hFf]; exact hz't,
        (hDpos z').2 hzK'⟩)
  · filter_upwards [hsample] with h hs
    intro a b q hq hcap
    obtain ⟨-, -, -, τ, hR⟩ := hs.read_x hsx
    have hq1 : q.1 ∈ Ioo (0 : ℝ) 1 := ⟨hq.1.1, hq.1.2.1⟩
    obtain ⟨r₁, hr₁, hnear⟩ := near_visible44 hR hs.receiver hs.diff hs.bij.injOn hq1
    have hin : a.pos q.1 ∈ points p.obsWin := captured_mem hq hcap
    have hopen : IsOpen (points p.obsWin) := isOpen_interior
    obtain ⟨r₂, hr₂, hball⟩ := Metric.isOpen_iff.1 hopen _ hin
    refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun M _ hM => ?_⟩
    have hMW : M ⊆ points p.obsWin :=
      hM.trans ((ball_subset_ball (min_le_right _ _)).trans hball)
    refine ⟨hMW, fun t ht => ?_⟩
    obtain ⟨z, hz, hzt⟩ := ht
    have hzM : z ∈ M := interior_subset hz
    refine ⟨z, ?_, hzt⟩
    exact hnear z (p.obsWin_sub_H (hMW hzM)) (ball_subset_ball (min_le_left _ _) (hM hzM)) t
      hzt.symm

end IGBlueprint.Lib.N34_4

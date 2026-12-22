import IGBlueprint.Lib.N7_4WallCode

/-!
# Node 7.4: the two buffered walks of one side, as a measurable kernel

From the exact statements `N7_2At k` and `N7_3At k`:

* `downWalkCode`: a jointly Borel Markov kernel for the downward walk given `(u, M, U)`;
* `bufferedWalks_characterization`: for a valid wall `u` and a simple chord `M` avoiding `s.ray`,
  the walks are safe, the wall seen past the upward walk is described by `physRemaining`, and the
  joint law is the composition of the upward and the downward kernels. The endpoint heights of the
  remaining wall vanish when the endpoint heights of `u` are nonnegative;
* `sideKernel_ok_of_n7_2_n7_3`: the measurability field of the exchange interface.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical BigOperators

namespace IGBlueprint.Lib.N7_4

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N3_2

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

local instance : CompactSpace N42_1ChartRead.K := isCompact_iff_compactSpace.1 isClosed_closure.isCompact
local instance : Nonempty N42_1ChartRead.K := ⟨⟨pole, N1_1.pole_mem_closure_half⟩⟩

/-! ### 1. The downward kernel -/

/-- Jointly Borel Markov kernel for `V | (u, M, U)` in physical coordinates. -/
def downWalkCode (k : ℝ) (hk : 0 < k) (s : Side) (u : Wall) (M U : Curve) : Measure Curve :=
  (upWalkCode k hk s.opp (flipCode (remCode s (u, U)), revEx (pocketPullback s U M))).map
    fun V' => downTransport s U V'

theorem measurable_downInput (s : Side) :
    Measurable (fun q : (Wall × Curve) × Curve =>
      (flipCode (remCode s (q.1.1, q.2)), revEx (pocketPullback s q.2 q.1.2))) :=
  (measurable_flipCode.comp ((measurable_remCode s).comp
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd))).prodMk
    (measurable_revEx.comp ((measurable_pocketPullback s).comp
      (measurable_snd.prodMk (measurable_snd.comp measurable_fst))))

theorem measurable_downWalkCode {k : ℝ} (hk : 0 < k) (s : Side) (hsamp : Sampler sampleStage) :
    Measurable (fun q : (Wall × Curve) × Curve => downWalkCode k hk s q.1.1 q.1.2 q.2) := by
  let κ : Kernel ((Wall × Curve) × Curve) Curve :=
    ⟨fun q => upWalkCode k hk s.opp
        (flipCode (remCode s (q.1.1, q.2)), revEx (pocketPullback s q.2 q.1.2)),
      (measurable_upWalkCode hk s.opp hsamp).comp (measurable_downInput s)⟩
  haveI : IsMarkovKernel κ := ⟨fun q => isProbabilityMeasure_upWalkCode hk s.opp hsamp _⟩
  have hΦ : Measurable (fun z : ((Wall × Curve) × Curve) × Curve => downTransport s z.1.2 z.2) :=
    measurable_curry_comp (f := downTransport s) (measurable_downTransport s)
      (measurable_snd.comp measurable_fst) measurable_snd
  refine Measure.measurable_of_measurable_coe _ fun E hE => ?_
  have heq : (fun q : (Wall × Curve) × Curve => downWalkCode k hk s q.1.1 q.1.2 q.2 E) =
      fun q => κ q (Prod.mk q ⁻¹'
        ((fun z : ((Wall × Curve) × Curve) × Curve => downTransport s z.1.2 z.2) ⁻¹' E)) :=
    funext fun q => Measure.map_apply (hΦ.comp measurable_prodMk_left) hE
  rw [heq]
  exact Kernel.measurable_kernel_prodMk_left (hΦ hE)

theorem isProbabilityMeasure_downWalkCode {k : ℝ} (hk : 0 < k) (s : Side)
    (hsamp : Sampler sampleStage) (u : Wall) (M U : Curve) :
    IsProbabilityMeasure (downWalkCode k hk s u M U) := by
  haveI := isProbabilityMeasure_upWalkCode hk s.opp hsamp
    (flipCode (remCode s (u, U)), revEx (pocketPullback s U M))
  have hm : Measurable (fun V' : Curve => downTransport s U V') :=
    measurable_curry_comp (f := downTransport s) (measurable_downTransport s)
      measurable_const measurable_id
  exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance

theorem measurable_downInput_right (s : Side) (u : Wall) (M : Curve) :
    Measurable fun U : Curve =>
      (flipCode (remCode s (u, U)), revEx (pocketPullback s U M)) := by
  have h := (measurable_downInput s).comp (measurable_prodMk_left (x := (u, M)))
  exact h

theorem measurable_downWalkCode_pair {k : ℝ} (hk : 0 < k) (s : Side)
    (hsamp : Sampler sampleStage) (u : Wall) :
    Measurable fun MU : Curve × Curve => downWalkCode k hk s u MU.1 MU.2 := by
  have hin : Measurable fun MU : Curve × Curve => ((u, MU.1), MU.2) :=
    (measurable_const.prodMk measurable_fst).prodMk measurable_snd
  have h := (measurable_downWalkCode hk s hsamp).comp hin
  exact h

theorem measurable_downWalkCode_right {k : ℝ} (hk : 0 < k) (s : Side)
    (hsamp : Sampler sampleStage) (u : Wall) (M : Curve) :
    Measurable fun U : Curve => downWalkCode k hk s u M U := by
  have h := (measurable_downWalkCode_pair hk s hsamp u).comp (measurable_prodMk_left (x := M))
  exact h

/-! ### 2. Generic measure and wall lemmas -/

theorem measurableSet_imp {α : Type*} [MeasurableSpace α] {p : Prop} {S : Set α}
    (hS : MeasurableSet S) : MeasurableSet {x | p → x ∈ S} := by
  by_cases hp : p
  · simpa [hp] using hS
  · simp [hp]

theorem measurable_sInf_nat {α : Type*} [MeasurableSpace α] {p : ℕ → α → Prop}
    (hp : ∀ m, MeasurableSet {x | p m x}) : Measurable fun x => sInf {m : ℕ | p m x} := by
  refine measurable_to_countable' fun n => ?_
  have he : (fun x => sInf {m : ℕ | p m x}) ⁻¹' {n} =
      ({x | p n x} ∩ ⋂ m : ℕ, {x | m < n → ¬ p m x}) ∪
        ({x | n = 0} ∩ ⋂ m : ℕ, {x | ¬ p m x}) := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, mem_union, mem_inter_iff, mem_iInter, mem_setOf_eq]
    constructor
    · intro hn
      by_cases hne : {m : ℕ | p m x}.Nonempty
      · left
        have h1 : sInf {m : ℕ | p m x} ∈ {m : ℕ | p m x} := Nat.sInf_mem hne
        rw [hn] at h1
        refine ⟨h1, fun m hm hpm => ?_⟩
        have h2 : sInf {m : ℕ | p m x} ≤ m := Nat.sInf_le hpm
        omega
      · right
        refine ⟨?_, fun m hm => hne ⟨m, hm⟩⟩
        rw [← hn, Set.not_nonempty_iff_eq_empty.1 hne, Nat.sInf_empty]
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · refine le_antisymm (Nat.sInf_le h1) (le_csInf ⟨n, h1⟩ fun m hm => ?_)
        by_contra hlt
        exact h2 m (not_le.1 hlt) hm
      · have h3 : {m : ℕ | p m x} = ∅ := eq_empty_of_forall_notMem h2
        rw [h3, Nat.sInf_empty, h1]
  rw [he]
  exact ((hp n).inter (MeasurableSet.iInter fun m =>
      measurableSet_imp (p := m < n) (S := {x | p m x}ᶜ) (hp m).compl)).union
    ((MeasurableSet.const _).inter (MeasurableSet.iInter fun m => (hp m).compl))

theorem given_map_aem {Ω X A C : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace A] [MeasurableSpace C] {P : Measure Ω} {R : Ω → X} {F : X → A} {G : X → C}
    {K : A → Measure C} (hR : AEMeasurable R P) (hF : Measurable F) (hG : Measurable G)
    (hK : Measurable K) (h : Given P (F ∘ R) (G ∘ R) K) : Given (P.map R) F G K := by
  have he : R =ᵐ[P] hR.mk R := hR.ae_eq_mk
  rw [Measure.map_congr he]
  exact N20_0.given_map_of_comp hR.measurable_mk hF.aemeasurable hG.aemeasurable hK
    (RMk.given_congr h (he.fun_comp F) (he.fun_comp G))

/-- Push a conditional law through a jointly measurable map of the condition and the variable. -/
theorem given_transport {Ω X Y A B : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace A] [MeasurableSpace B] [Nonempty Y] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → X} {G : Ω → Y} {K : X → Measure Y} (hG : Given P Z G K)
    {Ψ : X × Y → B} (hΨ : Measurable Ψ) {g : X → A} (hg : Measurable g) {L : A → Measure B}
    (hL : Measurable L) (hLp : ∀ a, IsProbabilityMeasure (L a))
    (h : ∀ᵐ x ∂P, (K (Z x)).map (fun y => Ψ (Z x, y)) = L (g (Z x))) :
    Given P (fun x => g (Z x)) (fun x => Ψ (Z x, G x)) L := by
  obtain ⟨κ, hκM, hκae, hpair⟩ := N1_1.map_pair_eq_compProd hG
  haveI := hκM
  have hZ := hG.1
  have hZG : AEMeasurable (fun x => (Z x, G x)) P := hZ.prodMk hG.2.1
  haveI : IsProbabilityMeasure (P.map Z) := (Measure.isProbabilityMeasure_map_iff hZ).2 inferInstance
  refine ⟨hg.comp_aemeasurable hZ, hΨ.comp_aemeasurable hZG, hL.aemeasurable,
    Filter.Eventually.of_forall hLp, fun S B hS hB => ?_⟩
  have hE : MeasurableSet {q : X × Y | g q.1 ∈ S ∧ Ψ q ∈ B} :=
    ((hg.comp measurable_fst) hS).inter (hΨ hB)
  have h1 : P {x | g (Z x) ∈ S ∧ Ψ (Z x, G x) ∈ B} =
      ∫⁻ x, κ (Z x) (Prod.mk (Z x) ⁻¹' {q : X × Y | g q.1 ∈ S ∧ Ψ q ∈ B}) ∂P := by
    have h2 : P {x | g (Z x) ∈ S ∧ Ψ (Z x, G x) ∈ B} =
        (P.map fun x => (Z x, G x)) {q : X × Y | g q.1 ∈ S ∧ Ψ q ∈ B} :=
      (Measure.map_apply_of_aemeasurable hZG hE).symm
    rw [h2, hpair, Measure.compProd_apply hE,
      lintegral_map' (Kernel.measurable_kernel_prodMk_left hE).aemeasurable hZ]
  have hnull : NullMeasurableSet ((fun x => g (Z x)) ⁻¹' S) P :=
    (hg.comp_aemeasurable hZ).nullMeasurable hS
  rw [h1, ← lintegral_indicator₀ hnull]
  refine lintegral_congr_ae ?_
  filter_upwards [h, ae_of_ae_map hZ hκae] with x hx hκx
  have hΨx : Measurable fun y => Ψ (Z x, y) := hΨ.comp measurable_prodMk_left
  by_cases hxS : g (Z x) ∈ S
  · rw [indicator_of_mem (show x ∈ (fun x => g (Z x)) ⁻¹' S from hxS), ← hx, hκx,
      Measure.map_apply hΨx hB]
    congr 1
    ext y; simp [hxS]
  · rw [indicator_of_notMem (show x ∉ (fun x => g (Z x)) ⁻¹' S from hxS)]
    have he : Prod.mk (Z x) ⁻¹' {q : X × Y | g q.1 ∈ S ∧ Ψ q ∈ B} = ∅ := by ext y; simp [hxS]
    rw [he, measure_empty]

/-- An almost-everywhere property is met just to the right of any point, at the same height. -/
theorem exists_right_of_ae {w : Wall} (hw : w.valid) {p : ℝ → Prop}
    (hp : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), p r) {x : ℝ} (hx : 0 ≤ x) :
    ∃ y, x < y ∧ p y ∧ w.val y = w.val x := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1
    (Filter.eventually_iff.1 (wall_val_eventually_eq_right hw x))
  by_contra h
  push_neg at h
  have hsub : Ioo x (x + δ) ⊆ {y | ¬ p y} := fun y hy hpy => by
    refine h y hy.1 hpy (hball ⟨?_, hy.1.le⟩)
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.2 hy.1)]; linarith [hy.2]
  have h0 : volume.restrict (Ioi (0 : ℝ)) (Ioo x (x + δ)) = 0 :=
    measure_mono_null hsub (ae_iff.1 hp)
  have hsubI : Ioo x (x + δ) ⊆ Ioi (0 : ℝ) := fun r hr => lt_of_le_of_lt hx hr.1
  rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.2 hsubI, Real.volume_Ioo] at h0
  have h1 := ENNReal.ofReal_eq_zero.1 h0
  linarith

theorem exists_rat_right {w : Wall} (hw : w.valid) (x : ℝ) :
    ∃ q : ℚ, x < (q : ℝ) ∧ w.val q = w.val x := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1
    (Filter.eventually_iff.1 (wall_val_eventually_eq_right hw x))
  obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (show x < x + δ by linarith)
  refine ⟨q, hq, hball ⟨?_, hq.le⟩⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.2 hq)]; linarith

theorem Wall.flip_val_nonneg {u : Wall} (hu : u.valid) (hle : ∀ x : ℝ, 0 ≤ x → u.val x ≤ 0)
    {r : ℝ} (hr : 0 < r) : 0 ≤ u.flip.val r := by
  obtain ⟨y, hry, hy, hval⟩ := exists_right_of_ae (Wall.valid_flip hu)
    (p := fun y => y ∉ Set.range fun i : u.Idx => (u.pos i)⁻¹)
    (ae_restrict_of_ae ((Set.finite_range _).countable.ae_notMem volume)) hr.le
  have hy0 : 0 < y := hr.trans hry
  have h1 := Wall.flip_val_of_ne hu (inv_pos.2 hy0) fun i hi => hy ⟨i, by
    show (u.pos i)⁻¹ = y
    rw [hi, inv_inv]⟩
  rw [inv_inv] at h1
  rw [← hval, h1]
  have h2 := hle y⁻¹ (inv_pos.2 hy0).le
  linarith

theorem Wall.inSide_top_eq (u : Wall) (q : Pocket) : (u.inSide q).top = u.top := by
  rw [Wall.top_eq_sum, Wall.top_eq_sum u]
  simp [Wall.inSide, List.map_map, Function.comp_def]

theorem Wall.dil_top_eq (u : Wall) (a : ℝ) : (u.dil a).top = u.top := by
  rw [Wall.top_eq_sum, Wall.top_eq_sum u]
  simp [Wall.dil, List.map_map, Function.comp_def]

/-! ### 3. One good pass read in the pocket of `M` -/

theorem pass_dilation {k : ℝ} {s : Side} {v : Wall} {M : Curve} {h : HField}
    (hMs : M.Simple) (hMh : halfChord M) (hMfree : Disjoint M.realTrace s.ray)
    (hg : (upPass k s v h).good) :
    ∃ a : ℝ, 0 < a ∧ EqOn
      (exchange ∘ InverseOn (incident ((upPass k s v h).arc.map (incident M s.sign).chart)
          s.opp.sign).chart (closure half) ∘ (incident M s.sign).chart ∘
        (upPass k s v h).retained.chart ∘ exchange)
      ((incident (revEx (pocketPullback s ((upPass k s v h).arc.map (incident M s.sign).chart) M))
        s.opp.sign).chart ∘ dilation a) (closure half) := by
  obtain ⟨hWsub, hMsub⟩ :=
    retained_dom_and_M_subset (A := upPass k s v h) hMs hMh hMfree rfl hg
  obtain ⟨hUs, hUh, hUfree⟩ := upArc_free_opp (A := upPass k s v h) hMs hMh hMfree rfl hg
  have hpb := (pocketPullback_free hUs hUh hUfree hMs hMh.1 hMh.2.1 hMsub).1
  obtain ⟨a, ha, he⟩ := retained_stripChart_eq_incident_dil (A := upPass k s v h)
    hMs hMh hMfree rfl hg hMsub hWsub
  refine ⟨a, ha, ?_⟩
  rw [hpb]
  exact he

theorem pass_chart_mapsTo {k : ℝ} {s : Side} {v : Wall} {M : Curve} {h : HField}
    (hMs : M.Simple) (hMh : halfChord M) (hMfree : Disjoint M.realTrace s.ray)
    (hg : (upPass k s v h).good) :
    MapsTo ((incident M s.sign).chart ∘ (upPass k s v h).retained.chart ∘ exchange) (closure half)
      (closure (onSphere (incident ((upPass k s v h).arc.map (incident M s.sign).chart)
        s.opp.sign).dom)) := by
  have hWsub := (retained_dom_and_M_subset (A := upPass k s v h) hMs hMh hMfree rfl hg).1
  have hqc := continuousOn_incident_free hMs hMh hMfree
  have hcl : closure (onSphere (upPass k s v h).retained.dom) ⊆ closure half :=
    closure_mono fun _ ⟨w, hw, hwe⟩ =>
      hwe ▸ N17_2Chart.mem_half.2 (N9_8.dom_subset hg.2.2.2.2.1 hw).1
  intro z hz
  have h1 : (upPass k s v h).retained.chart (exchange z) ∈
      closure (onSphere (upPass k s v h).retained.dom) := by
    rw [← N6_6Branch.closed_image hg.2.2.2.2.1]
    exact mem_image_of_mem _ (N3_2.mapsTo_exchange hz)
  exact (closure_mono hWsub) ((hqc.mono hcl).image_closure (mem_image_of_mem _ h1))

theorem retained_ends {k : ℝ} {s : Side} {v : Wall} {h : HField} (hg : (upPass k s v h).good) :
    (upPass k s v h).retained.chart (pt 0) = pt 0 ∧ (upPass k s v h).retained.chart pole = pole := by
  have hfree : Disjoint (upPass k s v h).arc.realTrace s.opp.ray := disjoint_left.2 fun x hx hxr =>
    disjoint_left.1 hg.2.2.2.1 hx ⟨x, hxr, rfl⟩
  exact ⟨incident_chart_zero (s := s.opp) hg.2.2.1 hg.2.1 hfree,
    incident_chart_pole (s := s.opp) hg.2.2.1 hg.2.1 hfree⟩

/-- Transport of a turned downward arc to physical coordinates: one map, simple, inside the pocket
of the upward walk, and reversed end to end. -/
theorem turned_transport {k : ℝ} {s : Side} {v : Wall} {M : Curve} {h : HField}
    (hMs : M.Simple) (hMh : halfChord M) (hMfree : Disjoint M.realTrace s.ray)
    (hg : (upPass k s v h).good) {c : Curve} (hcs : c.Simple) (hch : halfChord c) :
    (c.map ((upPass k s v h).retained.chart ∘ exchange)).map (incident M s.sign).chart =
      c.map ((incident M s.sign).chart ∘ (upPass k s v h).retained.chart ∘ exchange) ∧
    ContinuousOn ((incident M s.sign).chart ∘ (upPass k s v h).retained.chart ∘ exchange)
      (closure half) ∧
    (c.map ((incident M s.sign).chart ∘ (upPass k s v h).retained.chart ∘ exchange)).Simple ∧
    (c.map ((incident M s.sign).chart ∘ (upPass k s v h).retained.chart ∘ exchange)).start = pole ∧
    (c.map ((incident M s.sign).chart ∘ (upPass k s v h).retained.chart ∘ exchange)).finish = pt 0 ∧
    (c.map ((incident M s.sign).chart ∘ (upPass k s v h).retained.chart ∘ exchange)).trace ⊆
      closure (onSphere (incident ((upPass k s v h).arc.map (incident M s.sign).chart)
        s.opp.sign).dom) := by
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hret_c : ContinuousOn (upPass k s v h).retained.chart (closure half) :=
    hg.2.2.2.2.1.2.2.2.2.1.1.1.2
  have hret_i : InjOn (upPass k s v h).retained.chart (closure half) := hg.2.2.2.2.1.2.2.2.2.1.2
  have hqc := continuousOn_incident_free hMs hMh hMfree
  have hqi : InjOn (incident M s.sign).chart (closure half) :=
    (incident_stripChart_free hMs hMh hMfree).2
  have hF1c : ContinuousOn ((upPass k s v h).retained.chart ∘ exchange) (closure half) :=
    hret_c.comp N17_2Rev.continuous_exchange.continuousOn N3_2.mapsTo_exchange
  have hF1m : MapsTo ((upPass k s v h).retained.chart ∘ exchange) (closure half) (closure half) :=
    fun z hz => retained_mapsTo hg (N3_2.mapsTo_exchange hz)
  have hF1i : InjOn ((upPass k s v h).retained.chart ∘ exchange) (closure half) :=
    hret_i.comp exchange_injOn N3_2.mapsTo_exchange
  have hFc : ContinuousOn ((incident M s.sign).chart ∘ (upPass k s v h).retained.chart ∘ exchange)
      (closure half) := hqc.comp hF1c hF1m
  have hFi : InjOn ((incident M s.sign).chart ∘ (upPass k s v h).retained.chart ∘ exchange)
      (closure half) := hqi.comp hF1i hF1m
  obtain ⟨hr0, hr1⟩ := retained_ends hg
  obtain ⟨hVs, hVst, hVfn, -⟩ := map_ends_and_openTrace hK hch.2.2 hFc hFi hcs
  refine ⟨N17_2Chart.map_map hK hK hch.2.2 hF1c hF1m hqc, hFc, hVs, hVst.trans ?_, hVfn.trans ?_, ?_⟩
  · rw [hch.1, Function.comp_apply, Function.comp_apply, exchange_pt_zero, hr1]
    exact incident_chart_pole hMs hMh hMfree
  · rw [hch.2.1, Function.comp_apply, Function.comp_apply, exchange_pole, hr0]
    exact incident_chart_zero hMs hMh hMfree
  · rw [N4_1.trace_map_compact hK hch.2.2 hFc]
    rintro _ ⟨x, hx, rfl⟩
    exact pass_chart_mapsTo hMs hMh hMfree hg (hch.2.2 hx)

/-- Pulled back through the upward walk, the turned downward arc is the arc of a pass in the
half-plane, up to the dilation `a`. -/
theorem downPullback_pass_eq {k : ℝ} {s : Side} {v : Wall} {M : Curve} {h : HField} {a : ℝ}
    (hMs : M.Simple) (hMh : halfChord M) (hMfree : Disjoint M.realTrace s.ray)
    (hg : (upPass k s v h).good)
    (hdil : EqOn
      (exchange ∘ InverseOn (incident ((upPass k s v h).arc.map (incident M s.sign).chart)
          s.opp.sign).chart (closure half) ∘ (incident M s.sign).chart ∘
        (upPass k s v h).retained.chart ∘ exchange)
      ((incident (revEx (pocketPullback s ((upPass k s v h).arc.map (incident M s.sign).chart) M))
        s.opp.sign).chart ∘ dilation a) (closure half))
    {c : Curve} (hcs : c.Simple) (hch : halfChord c) :
    downPullbackEx s ((upPass k s v h).arc.map (incident M s.sign).chart)
        ((c.map ((upPass k s v h).retained.chart ∘ exchange)).map (incident M s.sign).chart) =
      c.map ((incident (revEx (pocketPullback s
        ((upPass k s v h).arc.map (incident M s.sign).chart) M)) s.opp.sign).chart ∘ dilation a) := by
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  obtain ⟨hUs, hUh, hUfree⟩ := upArc_free_opp (A := upPass k s v h) hMs hMh hMfree rfl hg
  obtain ⟨hV, hFc, hVs, hVst, hVfn, hVsub⟩ := turned_transport hMs hMh hMfree hg hcs hch
  have hFm := pass_chart_mapsTo hMs hMh hMfree hg
  rw [hV]
  obtain ⟨hpb, -, -, -, -⟩ := pocketPullback_free hUs hUh hUfree (simple_rev_curve hVs)
    ((start_rev_curve _).trans hVfn) ((finish_rev_curve _).trans hVst)
    (N3_2.trace_rev_subset isClosed_closure hVsub)
  obtain ⟨hKD, -, hgc, -, hgm, -, -, -⟩ := incident_inverse_free hUs hUh hUfree
  unfold downPullbackEx revEx
  rw [hpb, N3_2.rev_map hKD (N3_2.trace_rev_subset isClosed_closure hVsub) hgc, rev_rev_curve,
    N17_2Chart.map_map hK hKD hch.2.2 hFc hFm hgc,
    N17_2Chart.map_map hK hK hch.2.2 (hgc.comp hFc hFm) (fun z hz => hgm (hFm hz))
      N17_2Rev.continuous_exchange.continuousOn]
  exact N17_2Chart.map_congr hch.2.2 hdil

/-- The wall left by the upward walk, in physical coordinates. -/
theorem pass_up_props {k : ℝ} {s : Side} {u : Wall} {M U : Curve} {h : HField}
    (hu : u.valid) (hMs : M.Simple) (hMh : halfChord M) (hMfree : Disjoint M.realTrace s.ray)
    (hg : (upPass k s (u.inSide (incident M s.sign)) h).good)
    (hU : U = (upPass k s (u.inSide (incident M s.sign)) h).arc.map (incident M s.sign).chart) :
    physDescribes s u U (physRemaining s u U) ∧ (physRemaining s u U).valid ∧
      (u.endsOK → (physRemaining s u U).bottom = 0) ∧ (u.endsOK → (physRemaining s u U).top = 0) ∧
      (∀ x : ℝ, 0 ≤ x → (physRemaining s u U).val x ≤ 0) ∧
      ((∀ x : ℝ, 0 ≤ x → 0 ≤ u.val x) → ∀ x : ℝ, 0 ≤ x → (physRemaining s u U).val x = 0) := by
  obtain ⟨a, ha, hdil⟩ := pass_dilation hMs hMh hMfree hg
  obtain ⟨hdesc, halg⟩ := remaining_flip_eq_physRemaining_inSide_dil hu hMs hMh hMfree ha hg hdil
  obtain ⟨hNs, hNh, hNfree⟩ := revEx_pullback_free
    (A := upPass k s (u.inSide (incident M s.sign)) h) hMs hMh hMfree rfl hg
  rw [← hU] at hdesc halg hNs hNh hNfree
  have hends : u.endsOK → (upPass k s (u.inSide (incident M s.sign)) h).remaining.bottom = 0 ∧
      (upPass k s (u.inSide (incident M s.sign)) h).remaining.top = 0 := fun he => by
    have h1 := remaining_ends_zero_of_good hg (inSide_valid_of_free hu hMs hMh hMfree)
      ⟨he.1, by
        show 0 ≤ (u.inSide (incident M s.sign)).top
        rw [Wall.inSide_top_eq]; exact he.2⟩
    exact ⟨h1.1, h1.2.1⟩
  have hRv : (upPass k s (u.inSide (incident M s.sign)) h).remaining.valid := hg.2.2.2.2.2.2.1.1
  have hRle : ∀ x : ℝ, 0 ≤ x →
      (upPass k s (u.inSide (incident M s.sign)) h).remaining.val x ≤ 0 := hg.2.2.2.2.2.2.2
  generalize (upPass k s (u.inSide (incident M s.sign)) h).remaining = R at halg hends hRv hRle
  generalize revEx (pocketPullback s U M) = N at halg hNs hNh hNfree
  have hv : (physRemaining s u U).valid := hdesc.1
  have hae := hdesc.2.2
  generalize hw : physRemaining s u U = w at *
  have hle0 : ∀ x : ℝ, 0 ≤ x → w.val x ≤ 0 := fun x hx => by
    obtain ⟨y, hxy, hy, hval⟩ := exists_right_of_ae hv (p := fun y => y ∉ Set.range w.pos)
      (ae_restrict_of_ae ((Set.finite_range _).countable.ae_notMem volume)) hx
    have hy0 : 0 < y := lt_of_le_of_lt hx hxy
    have hf := Wall.flip_val_of_ne hv hy0 fun i hi => hy ⟨i, hi⟩
    obtain ⟨-, hq, hside, -, -, h0, h1, hbase, -⟩ := incident_side_of_free hNs hNh hNfree
    obtain ⟨-, -, hri, -⟩ := atReal_realInv_props hq hside hbase h0 h1
    have hyr : s.opp.sign * y⁻¹ ∈ s.opp.ray := by
      show 0 < s.opp.sign * (s.opp.sign * y⁻¹)
      rw [← mul_assoc, N4_5G.sign_sq, one_mul]; exact inv_pos.2 hy0
    obtain ⟨hmem, hat⟩ := hri _ hyr
    have hr0 : 0 < |(incident N s.opp.sign).realInv (s.opp.sign * y⁻¹)| := abs_pos.2 fun h0 => by
      rw [h0] at hmem; simp [Side.ray] at hmem
    have hin := inSide_val_of_free (Wall.valid_flip hv) hNs hNh hNfree _ hmem
    rw [hat, abs_mul, N14_1.abs_sign, one_mul, abs_of_pos (inv_pos.2 hy0), hf] at hin
    have hge := Wall.flip_val_nonneg hRv hRle (mul_pos (inv_pos.2 ha) hr0)
    rw [halg, Wall.val_dil (inv_pos.2 ha), mul_div_cancel_left₀ _ (inv_pos.2 ha).ne', hin] at hge
    rw [← hval]; linarith
  refine ⟨hdesc, hv, fun he => ?_, fun he => ?_, hle0, fun huge x hx => ?_⟩
  · have ht := congrArg Wall.top halg
    rw [Wall.flip_top hRv, Wall.dil_top_eq, Wall.inSide_top_eq, Wall.flip_top hv, (hends he).1] at ht
    linarith
  · have hb : -R.top = -w.top := congrArg Wall.bottom halg
    rw [(hends he).2] at hb
    linarith
  · have hae0 : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), w.val r = 0 := by
      filter_upwards [hae, ae_restrict_mem measurableSet_Ioi] with r hr hpos
      refine le_antisymm (hle0 r (le_of_lt hpos)) ?_
      rw [hr]; unfold physExposed; split_ifs
      · exact huge _ (abs_nonneg _)
      · exact le_rfl
    obtain ⟨y, -, hy, hval⟩ := exists_right_of_ae hv hae0 hx
    rw [← hval, hy]

/-! ### 4. Measurable sets of curves, walls and walks -/

theorem measurableSet_isHalfChord : MeasurableSet {c : Curve | halfChord c} :=
  (N1_1.measurable_run 0 (measurableSet_singleton _)).inter
    ((N1_1.measurable_run 1 (measurableSet_singleton _)).inter
      (N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet)

/-- A simple chord of the half-plane avoiding the ray of side `s`. -/
def FreeChord (s : Side) (c : Curve) : Prop :=
  c.Simple ∧ halfChord c ∧ Disjoint c.realTrace s.ray

theorem measurableSet_freeChord (s : Side) : MeasurableSet {c : Curve | FreeChord s c} := by
  have he : {c : Curve | FreeChord s c} =
      {c : Curve | c.Simple} ∩ ({c | halfChord c} ∩ {c | Disjoint c.trace s.physicalRay}) := by
    ext c
    refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩
    · exact disjoint_left.2 fun p hp ⟨x, hx, hxe⟩ =>
        disjoint_left.1 h (show realPt x ∈ c.trace from hxe ▸ hp) hx
    · exact disjoint_left.2 fun x hx hxr => disjoint_left.1 h hx ⟨x, hxr, rfl⟩
  rw [he]
  exact N4_5I.measurableSet_simple.inter
    (measurableSet_isHalfChord.inter (measurableSet_disjoint_ray s))

theorem measurableSet_safeWalks (s : Side) {M : Curve} (hMs : M.Simple) :
    MeasurableSet {W : WalkPair | SafeWalks s M W} := by
  have hdom : MeasurableSet {c : Curve | c.trace ⊆ closure (onSphere (incident M s.sign).dom)} :=
    (N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet
  have hdisj : MeasurableSet {c : Curve | Disjoint c.trace M.openTrace} := by
    have hrep : M.openTrace = (fun u : unitInterval => M.rep u) ''
        {u : unitInterval | 0 < (u : ℝ) ∧ (u : ℝ) < 1} := by
      have hr := N17_2Chart.ofRaw_rep M
      conv_lhs => rw [← hr]
      exact N4_5B.openTrace_ofRaw (N7_1C.injective_rep hMs)
    rw [hrep]
    exact (measurable_prodMk_left (x := M)) measurableSet_disjoint_trace_repOpen
  have hrev : Measurable (Curve.rev) := N17_2Rev.continuous_rev.measurable
  have he : {W : WalkPair | SafeWalks s M W} =
      (Prod.fst ⁻¹' {c : Curve | halfChord c}) ∩ (((fun W : WalkPair => W.2.rev) ⁻¹' {c | halfChord c}) ∩
        ((Prod.fst ⁻¹' {c : Curve | c.Simple}) ∩ ((Prod.snd ⁻¹' {c : Curve | c.Simple}) ∩
          (((Prod.fst ⁻¹' {c : Curve | Disjoint c.trace M.openTrace}) ∩
            (Prod.snd ⁻¹' {c : Curve | Disjoint c.trace M.openTrace})) ∩
          ((Prod.fst ⁻¹' {c : Curve | c.trace ⊆ closure (onSphere (incident M s.sign).dom)}) ∩
            (Prod.snd ⁻¹' {c : Curve | c.trace ⊆ closure (onSphere (incident M s.sign).dom)})))))) := by
    ext W
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
      and_congr_right fun _ => and_congr_left fun _ => ?_
    exact disjoint_union_left
  rw [he]
  exact (measurable_fst measurableSet_isHalfChord).inter
    (((hrev.comp measurable_snd) measurableSet_isHalfChord).inter
      ((measurable_fst N4_5I.measurableSet_simple).inter
        ((measurable_snd N4_5I.measurableSet_simple).inter
          (((measurable_fst hdisj).inter (measurable_snd hdisj)).inter
            ((measurable_fst hdom).inter (measurable_snd hdom))))))

theorem steps_getD (w : Wall) (i : w.Idx) : w.steps.getD i.1 (0, 0) = w.steps.get i := by
  simp [List.getD_eq_getElem?_getD]

theorem measurableSet_reducedWall :
    MeasurableSet {w : Wall | w.valid ∧ ∀ i, w.diff i ≠ 0} := by
  have he : {w : Wall | w.valid ∧ ∀ i, w.diff i ≠ 0} = ⋃ n : ℕ, {w : Wall | w.steps.length = n} ∩
      ((⋂ i : Fin n, {w : Wall | 0 < (w.steps.getD i.1 (0, 0)).1 ∧ (w.steps.getD i.1 (0, 0)).2 ≠ 0}) ∩
        ⋂ i : Fin n, ⋂ j : Fin n, {w : Wall | i.1 < j.1 →
          (w.steps.getD i.1 (0, 0)).1 < (w.steps.getD j.1 (0, 0)).1}) := by
    ext w
    simp only [mem_setOf_eq, mem_iUnion, mem_inter_iff, mem_iInter]
    constructor
    · rintro ⟨⟨hsm, hpos⟩, hd⟩
      refine ⟨w.steps.length, rfl, fun i => ?_, fun i j hij => ?_⟩
      · rw [steps_getD w i]; exact ⟨hpos i, hd i⟩
      · rw [steps_getD w i, steps_getD w j]; exact hsm hij
    · rintro ⟨n, hn, h1, h2⟩
      subst hn
      refine ⟨⟨fun i j hij => ?_, fun i => ?_⟩, fun i => ?_⟩
      · have h := h2 i j hij
        rw [steps_getD w i, steps_getD w j] at h; exact h
      · have h := (h1 i).1
        rw [steps_getD w i] at h; exact h
      · have h := (h1 i).2
        rw [steps_getD w i] at h; exact h
  have hg : ∀ i : ℕ, Measurable fun w : Wall => w.steps.getD i (0, 0) := fun i =>
    (N42_1ListCode.measurable_getD ((0, 0) : ℝ × ℝ) i).comp measurable_wall_steps
  rw [he]
  refine MeasurableSet.iUnion fun n =>
    ((N42_1ListCode.measurable_length.comp measurable_wall_steps) (measurableSet_singleton n)).inter
      ((MeasurableSet.iInter fun i => ?_).inter
        (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_))
  · exact (measurableSet_lt measurable_const (measurable_fst.comp (hg i.1))).inter
      ((measurable_snd.comp (hg i.1)) (measurableSet_singleton 0)).compl
  · exact measurableSet_imp (S := {w : Wall | (w.steps.getD i.1 (0, 0)).1 < (w.steps.getD j.1 (0, 0)).1})
      (measurableSet_lt (measurable_fst.comp (hg i.1)) (measurable_fst.comp (hg j.1)))

/-- What the remaining wall `w` of a pass along `u` satisfies. -/
def RemainingOK (u w : Wall) : Prop :=
  (u.endsOK → w.bottom = 0) ∧ (u.endsOK → w.top = 0) ∧ (∀ x : ℝ, 0 ≤ x → w.val x ≤ 0) ∧
    ((∀ x : ℝ, 0 ≤ x → 0 ≤ u.val x) → ∀ x : ℝ, 0 ≤ x → w.val x = 0)

theorem measurableSet_remainingOK (u : Wall) :
    MeasurableSet {w : Wall | (w.valid ∧ ∀ i, w.diff i ≠ 0) ∧ RemainingOK u w} := by
  have hv : ∀ q : ℚ, Measurable fun w : Wall => w.val q := fun q =>
    measurable_wallVal.comp (measurable_id.prodMk measurable_const)
  have he : {w : Wall | (w.valid ∧ ∀ i, w.diff i ≠ 0) ∧ RemainingOK u w} =
      {w : Wall | w.valid ∧ ∀ i, w.diff i ≠ 0} ∩ ({w : Wall | u.endsOK → w ∈ {w : Wall | w.bottom = 0}} ∩
        ({w : Wall | u.endsOK → w ∈ {w : Wall | w.top = 0}} ∩
          ((⋂ q : ℚ, {w : Wall | 0 ≤ (q : ℝ) → w ∈ {w : Wall | w.val q ≤ 0}}) ∩
            ⋂ q : ℚ, {w : Wall | ((∀ x : ℝ, 0 ≤ x → 0 ≤ u.val x) ∧ 0 ≤ (q : ℝ)) →
              w ∈ {w : Wall | w.val q = 0}}))) := by
    ext w
    simp only [RemainingOK, mem_setOf_eq, mem_inter_iff, mem_iInter]
    refine and_congr_right fun hw => and_congr_right fun _ => and_congr_right fun _ =>
      ⟨fun h => ⟨fun q hq => h.1 q hq, fun q hq => h.2 hq.1 q hq.2⟩,
        fun h => ⟨fun x hx => ?_, fun hu x hx => ?_⟩⟩
    · obtain ⟨q, hq, hval⟩ := exists_rat_right hw.1 x
      rw [← hval]; exact h.1 q (hx.trans hq.le)
    · obtain ⟨q, hq, hval⟩ := exists_rat_right hw.1 x
      rw [← hval]; exact h.2 q ⟨hu, hx.trans hq.le⟩
  rw [he]
  exact measurableSet_reducedWall.inter
    ((measurableSet_imp (measurable_wall_bottom (measurableSet_singleton 0))).inter
      ((measurableSet_imp (measurable_wall_top (measurableSet_singleton 0))).inter
        ((MeasurableSet.iInter fun q => measurableSet_imp ((hv q) measurableSet_Iic)).inter
          (MeasurableSet.iInter fun q => measurableSet_imp ((hv q) (measurableSet_singleton 0))))))

/-- The upward walk `U` is a free chord and leaves the wall `physRemaining s u U`. -/
def UpProps (s : Side) (u : Wall) (U : Curve) : Prop :=
  FreeChord s.opp U ∧ physDescribes s u U (physRemaining s u U) ∧
    RemainingOK u (physRemaining s u U)

/-- The good set is jointly Borel in the wall and the upward walk. -/
theorem measurableSet_upProps_joint (s : Side) (u₀ : Wall) :
    MeasurableSet {q : Wall × Curve | FreeChord s.opp q.2 ∧
      physDescribes s q.1 q.2 (physRemaining s q.1 q.2) ∧
      RemainingOK u₀ (physRemaining s q.1 q.2)} := by
  have hr : Measurable (remCode s) := measurable_remCode s
  have hD : MeasurableSet {z : (Wall × Curve) × ℝ |
      ¬ (remCode s z.1).val z.2 = exposedCode s z.1 z.2} :=
    (measurableSet_eq_fun (measurable_wallVal.comp ((hr.comp measurable_fst).prodMk measurable_snd))
      (measurable_exposedCode s)).compl
  have he : {q : Wall × Curve | FreeChord s.opp q.2 ∧
      physDescribes s q.1 q.2 (physRemaining s q.1 q.2) ∧
      RemainingOK u₀ (physRemaining s q.1 q.2)} = {q | FreeChord s.opp q.2} ∩
      (remCode s ⁻¹' {w : Wall | (w.valid ∧ ∀ i, w.diff i ≠ 0) ∧ RemainingOK u₀ w} ∩
        (fun q => volume.restrict (Ioi (0 : ℝ)) (Prod.mk q ⁻¹' {z : (Wall × Curve) × ℝ |
          ¬ (remCode s z.1).val z.2 = exposedCode s z.1 z.2})) ⁻¹' {0}) := by
    ext ⟨u, U⟩
    refine and_congr_right fun hU => ?_
    have hU' : FreeChord s.opp U := hU
    have hex : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)),
        exposedCode s (u, U) r = physExposed s u U r := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      exact exposedCode_eq_physExposed hU'.1 hU'.2.1 hU'.2.2 hr
    constructor
    · rintro ⟨hd, hok⟩
      have hc := remCode_eq_physRemaining hU'.1 hU'.2.1 hU'.2.2 hd
      refine ⟨?_, ?_⟩
      · show ((remCode s (u, U)).valid ∧ ∀ i, (remCode s (u, U)).diff i ≠ 0) ∧
          RemainingOK u₀ (remCode s (u, U))
        rw [hc]; exact ⟨⟨hd.1, hd.2.1⟩, hok⟩
      · refine ae_iff.1 (?_ : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)),
          (remCode s (u, U)).val r = exposedCode s (u, U) r)
        rw [hc]
        filter_upwards [hd.2.2, hex] with r h1 h2
        exact h1.trans h2.symm
    · rintro ⟨⟨hv, hok⟩, h0⟩
      have hd0 : physDescribes s u U (remCode s (u, U)) := by
        refine ⟨hv.1, hv.2, ?_⟩
        have h1 : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)),
            (remCode s (u, U)).val r = exposedCode s (u, U) r := ae_iff.2 h0
        filter_upwards [h1, hex] with r h1 h2
        rw [h1, h2]
      have hd : physDescribes s u U (physRemaining s u U) := Classical.epsilon_spec ⟨_, hd0⟩
      have hc := remCode_eq_physRemaining hU'.1 hU'.2.1 hU'.2.2 hd
      exact ⟨hd, hc ▸ hok⟩
  rw [he]
  exact (measurable_snd (measurableSet_freeChord s.opp)).inter
    ((hr (measurableSet_remainingOK u₀)).inter
      ((measurable_measure_prodMk_left hD) (measurableSet_singleton 0)))

theorem measurableSet_upProps (s : Side) (u : Wall) : MeasurableSet {U : Curve | UpProps s u U} :=
  (measurable_prodMk_left (x := u)) (measurableSet_upProps_joint s u)

theorem upProps_of_good {k : ℝ} {s : Side} {u : Wall} {M : Curve} {h : HField}
    (hu : u.valid) (hMs : M.Simple) (hMh : halfChord M) (hMfree : Disjoint M.realTrace s.ray)
    (hg : (upPass k s (u.inSide (incident M s.sign)) h).good) :
    UpProps s u ((upPass k s (u.inSide (incident M s.sign)) h).arc.map (incident M s.sign).chart) := by
  obtain ⟨hd, -, hb, ht, hle, h0⟩ := pass_up_props hu hMs hMh hMfree hg rfl
  exact ⟨upArc_free_opp (A := upPass k s (u.inSide (incident M s.sign)) h) hMs hMh hMfree rfl hg,
    hd, hb, ht, hle, h0⟩

/-- The arc read off the recorded history of a pass. -/
def arcOfHistory (hist : ℕ → Curve × Word × Bool × SphereMap) : Curve :=
  (hist (sInf {m : ℕ | (hist m).2.2.1 = true})).1

theorem measurable_arcOfHistory : Measurable arcOfHistory := by
  have hN : Measurable fun hist : ℕ → Curve × Word × Bool × SphereMap =>
      sInf {m : ℕ | (hist m).2.2.1 = true} :=
    measurable_sInf_nat (p := fun m (hist : ℕ → Curve × Word × Bool × SphereMap) =>
        (hist m).2.2.1 = true) fun m =>
      ((measurable_fst.comp (measurable_snd.comp measurable_snd)).comp (measurable_pi_apply m))
        (measurableSet_singleton true)
  refine measurable_of_nat_cover
    (fun n : ℕ => {hist : ℕ → Curve × Word × Bool × SphereMap |
      sInf {m : ℕ | (hist m).2.2.1 = true} = n})
    (fun n => hN (measurableSet_singleton n)) (fun hist => ⟨_, rfl⟩) (fun n hist => (hist n).1)
    (fun n => measurable_fst.comp (measurable_pi_apply n)) fun n hist hn => ?_
  exact congrArg (fun m => (hist m).1) hn

/-! ### 5. The downward law given the upward walk -/

theorem mapsTo_dilation {a : ℝ} (ha : 0 < a) : MapsTo (dilation a) (closure half) (closure half) := by
  rw [N17_2Chart.dilation_eq]; exact N17_2Chart.mapsTo_aff ha 0

theorem pocketTransport_eq {s : Side} {U Y : Curve} (hUs : U.Simple) (hUh : halfChord U)
    (hUfree : Disjoint U.realTrace s.opp.ray) (hY : halfChord Y) :
    pocketTransport s U Y = Y.map (incident U s.opp.sign).chart := by
  have hspec := (incident_side_of_free hUs hUh hUfree).1
  cases s with
  | left => exact N3_2.joinRight_eq hspec hY
  | right => exact joinLeft_eq hspec hY.2.2

/-- Pulling a reversed chord of the pocket back and transporting it again gives it back. -/
theorem downTransport_pullback {s : Side} {U V : Curve} (hUs : U.Simple) (hUh : halfChord U)
    (hUfree : Disjoint U.realTrace s.opp.ray) (hVs : V.Simple) (hVst : V.start = pole)
    (hVfn : V.finish = pt 0) (hVsub : V.trace ⊆ closure (onSphere (incident U s.opp.sign).dom)) :
    downTransport s U (downPullbackEx s U V) = V := by
  obtain ⟨-, -, hYh, -, hYm⟩ := pocketPullback_free hUs hUh hUfree (simple_rev_curve hVs)
    ((start_rev_curve _).trans hVfn) ((finish_rev_curve _).trans hVst)
    (N3_2.trace_rev_subset isClosed_closure hVsub)
  unfold downTransport downPullbackEx
  rw [revEx_invol hYh.2.2, pocketTransport_eq hUs hUh hUfree hYh, hYm, rev_rev_curve]

/-- For a good upward pass, the noise left by the pass produces exactly the coded downward law. -/
theorem pass_down_law {k : ℝ} {s : Side} {u : Wall} {M : Curve} {h : HField}
    (hk : ordinary k) (hu : u.valid) (h73 : N7_3At k)
    (hMs : M.Simple) (hMh : halfChord M) (hMfree : Disjoint M.realTrace s.ray)
    (hg : (upPass k s (u.inSide (incident M s.sign)) h).good) :
    ((passWord k s (upPass k s (u.inSide (incident M s.sign)) h).remaining).field k).map (fun n =>
      downPullbackEx s ((upPass k s (u.inSide (incident M s.sign)) h).arc.map (incident M s.sign).chart)
        (N42_1RecordOperations.mapCurve (wallChart s M)
          (N42_1RecordOperations.mapCurve
            (wallChart s.opp (upPass k s (u.inSide (incident M s.sign)) h).arc)
            ((upArcCode k s.opp (flipCode (upPass k s (u.inSide (incident M s.sign)) h).remaining,
              turnedMap k s n)).map exchange)))) =
      upWalkCode k hk.1 s.opp
        (flipCode (remCode s (u, (upPass k s (u.inSide (incident M s.sign)) h).arc.map
          (incident M s.sign).chart)),
        revEx (pocketPullback s ((upPass k s (u.inSide (incident M s.sign)) h).arc.map
          (incident M s.sign).chart) M)) := by
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  obtain ⟨a, ha, hdil⟩ := pass_dilation hMs hMh hMfree hg
  obtain ⟨hdesc, halg⟩ := remaining_flip_eq_physRemaining_inSide_dil hu hMs hMh hMfree ha hg hdil
  obtain ⟨hNs, hNh, hNfree⟩ := revEx_pullback_free
    (A := upPass k s (u.inSide (incident M s.sign)) h) hMs hMh hMfree rfl hg
  obtain ⟨hUs, hUh, hUfree⟩ := upArc_free_opp
    (A := upPass k s (u.inSide (incident M s.sign)) h) hMs hMh hMfree rfl hg
  have hRv : (upPass k s (u.inSide (incident M s.sign)) h).remaining.valid := hg.2.2.2.2.2.2.1.1
  have hdown := fun {c : Curve} (hcs : c.Simple) (hch : halfChord c) =>
    (congrArg (downPullbackEx s ((upPass k s (u.inSide (incident M s.sign)) h).arc.map
      (incident M s.sign).chart))
      ((congrArg (N42_1RecordOperations.mapCurve (wallChart s M)) (downArc_code hg hch.2.2)).trans
        (mapCurve_free hMs hMh hMfree (trace_map_retained hg hch.2.2)))).trans
      (downPullback_pass_eq hMs hMh hMfree hg hdil hcs hch)
  rw [remCode_eq_physRemaining hUs hUh hUfree hdesc, flipCode_eq hRv, flipCode_eq hdesc.1]
  generalize (upPass k s (u.inSide (incident M s.sign)) h).arc.map (incident M s.sign).chart = U
    at hdesc halg hNs hNh hNfree hdown ⊢
  generalize physRemaining s u U = w at hdesc halg ⊢
  generalize revEx (pocketPullback s U M) = N at halg hNs hNh hNfree hdown ⊢
  generalize (upPass k s (u.inSide (incident M s.sign)) h).arc = A₀ at hdown ⊢
  generalize (upPass k s (u.inSide (incident M s.sign)) h).remaining = R at halg hRv ⊢
  have hwf : w.flip.valid := Wall.valid_flip hdesc.1
  have hv' := inSide_valid_of_free hwf hNs hNh hNfree
  have hRf : R.flip.valid := Wall.valid_flip hRv
  obtain ⟨hsamp, -, hgood', hfresh', -, -⟩ := h73 s.opp _ hv'
  obtain ⟨-, -, hgoodR, -, -, -⟩ := h73 s.opp _ hRf
  obtain ⟨hcodeR, harcR, -, -⟩ := passes_aemeasurable (s := s.opp) hk hRf h73
  obtain ⟨-, harc', -, -⟩ := passes_aemeasurable (s := s.opp) hk hv' h73
  have hdm : ∀ b : ℝ, 0 < b → Measurable fun c : Curve => c.map (dilation b) := fun b hb =>
    (N17_2Chart.continuous_mapCurve (N61_1.continuous_dilation hb.ne')).measurable
  have hq : Measurable fun c : Curve => N42_1RecordOperations.mapCurve (wallChart s.opp N) c :=
    measurable_curry_comp (f := N42_1RecordOperations.mapCurve)
      N42_1RecordOperations.measurable_mapCurve measurable_const measurable_id
  have hcodem : Measurable fun h' : HField => upArcCode k s.opp (R.flip, h') :=
    (measurable_upArcCode s.opp hsamp).comp measurable_prodMk_left
  have hG : Measurable fun c : Curve =>
      N42_1RecordOperations.mapCurve (wallChart s.opp N) (c.map (dilation a)) := hq.comp (hdm a ha)
  have hGc : Measurable fun h' : HField => N42_1RecordOperations.mapCurve (wallChart s.opp N)
      ((upArcCode k s.opp (R.flip, h')).map (dilation a)) := hG.comp hcodem
  have harcd : AEMeasurable (fun h' =>
      (upPass k s.opp (w.flip.inSide (incident N s.opp.sign)) h').arc.map (dilation a⁻¹))
      ((passWord k s.opp (w.flip.inSide (incident N s.opp.sign))).field k) :=
    (hdm a⁻¹ (inv_pos.2 ha)).comp_aemeasurable harc'
  -- pass from the noise to the turned field
  have h1 : ((passWord k s R).field k).map (fun n =>
      downPullbackEx s U (N42_1RecordOperations.mapCurve (wallChart s M)
        (N42_1RecordOperations.mapCurve (wallChart s.opp A₀)
          ((upArcCode k s.opp (R.flip, turnedMap k s n)).map exchange)))) =
      ((passWord k s.opp R.flip).field k).map (fun h' =>
        N42_1RecordOperations.mapCurve (wallChart s.opp N)
          ((upPass k s.opp R.flip h').arc.map (dilation a))) := by
    have h2 : ((passWord k s.opp R.flip).field k).map (fun h' =>
        N42_1RecordOperations.mapCurve (wallChart s.opp N)
          ((upPass k s.opp R.flip h').arc.map (dilation a))) =
        ((passWord k s.opp R.flip).field k).map (fun h' =>
          N42_1RecordOperations.mapCurve (wallChart s.opp N)
            ((upArcCode k s.opp (R.flip, h')).map (dilation a))) := by
      refine Measure.map_congr ?_
      filter_upwards [hcodeR] with h' hh'
      rw [hh']
    rw [h2, ← turnedField_law_eq_passWord hk.1 hRv,
      Measure.map_map hGc (measurable_turnedMap k s)]
    refine Measure.map_congr ?_
    have h3 : ∀ᵐ h' ∂((passWord k s R).field k).map (turnedMap k s),
        (upPass k s.opp R.flip h').good ∧
          upArcCode k s.opp (R.flip, h') = (upPass k s.opp R.flip h').arc := by
      rw [turnedField_law_eq_passWord hk.1 hRv]
      filter_upwards [hgoodR, hcodeR] with h' h4 h5 using ⟨h4.1, h5⟩
    filter_upwards [ae_of_ae_map (measurable_turnedMap k s).aemeasurable h3] with n ⟨h4, h5⟩
    show downPullbackEx s U (N42_1RecordOperations.mapCurve (wallChart s M)
        (N42_1RecordOperations.mapCurve (wallChart s.opp A₀)
          ((upArcCode k s.opp (R.flip, turnedMap k s n)).map exchange))) =
      N42_1RecordOperations.mapCurve (wallChart s.opp N)
        ((upArcCode k s.opp (R.flip, turnedMap k s n)).map (dilation a))
    rw [h5, hdown h4.2.2.1 h4.2.1]
    have hdc := (N61_1.continuous_dilation ha.ne').continuousOn (s := closure half)
    have htr : ((upPass k s.opp R.flip (turnedMap k s n)).arc.map (dilation a)).trace ⊆
        closure half := by
      rw [N4_1.trace_map_compact hK h4.2.1.2.2 hdc]
      rintro _ ⟨x, hx, rfl⟩; exact mapsTo_dilation ha (h4.2.1.2.2 hx)
    rw [mapCurve_free hNs hNh hNfree htr, N17_2Chart.map_map hK hK h4.2.1.2.2 hdc
      (mapsTo_dilation ha) (continuousOn_incident_free hNs hNh hNfree)]
  -- undo the dilation of the wall
  have hlaw : ((passWord k s.opp R.flip).field k).map (fun h' => (upPass k s.opp R.flip h').arc) =
      ((passWord k s.opp (w.flip.inSide (incident N s.opp.sign))).field k).map (fun h' =>
        (upPass k s.opp (w.flip.inSide (incident N s.opp.sign)) h').arc.map (dilation a⁻¹)) := by
    rw [halg]
    exact upPass_arc_dil_law hk hv' (inv_pos.2 ha) hsamp (hgood'.mono fun _ hh => hh.1) hfresh'
  have h6 : ((passWord k s.opp R.flip).field k).map (fun h' =>
      N42_1RecordOperations.mapCurve (wallChart s.opp N)
        ((upPass k s.opp R.flip h').arc.map (dilation a))) =
      (((passWord k s.opp R.flip).field k).map (fun h' => (upPass k s.opp R.flip h').arc)).map
        (fun c => N42_1RecordOperations.mapCurve (wallChart s.opp N) (c.map (dilation a))) :=
    (AEMeasurable.map_map_of_aemeasurable hG.aemeasurable harcR).symm
  obtain ⟨haem', hbuf⟩ := bufferedWalks_eq_map hk hwf h73 hNs hNh hNfree
  rw [h1, h6, hlaw, AEMeasurable.map_map_of_aemeasurable hG.aemeasurable harcd,
    upWalkCode_eq hk hwf h73 hNs hNh hNfree, hbuf,
    AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable haem']
  refine Measure.map_congr ?_
  filter_upwards [hgood'] with h' hh'
  have h7 := N61_1.map_map_dil (inv_pos.2 ha)
    (upPass k s.opp (w.flip.inSide (incident N s.opp.sign)) h').arc
  rw [inv_inv] at h7
  show N42_1RecordOperations.mapCurve (wallChart s.opp N)
      (((upPass k s.opp (w.flip.inSide (incident N s.opp.sign)) h').arc.map (dilation a⁻¹)).map
        (dilation a)) =
    (upPass k s.opp (w.flip.inSide (incident N s.opp.sign)) h').arc.map (incident N s.opp.sign).chart
  rw [h7]
  exact mapCurve_free hNs hNh hNfree hh'.1.2.1.2.2

/-! ### 6. The joint law of the two buffered walks -/

set_option maxHeartbeats 1000000 in
/-- Under the pass field, the pulled-back downward walk has the coded law given the upward walk. -/
theorem given_downPullback {k : ℝ} {s : Side} {u : Wall} {M : Curve}
    (hk : ordinary k) (hu : u.valid) (h73 : N7_3At k)
    (hMs : M.Simple) (hMh : halfChord M) (hMfree : Disjoint M.realTrace s.ray) :
    Given ((passWord k s (u.inSide (incident M s.sign))).field k)
      (fun h => (upPass k s (u.inSide (incident M s.sign)) h).arc.map (incident M s.sign).chart)
      (fun h => downPullbackEx s
        ((upPass k s (u.inSide (incident M s.sign)) h).arc.map (incident M s.sign).chart)
        ((upPass k s (u.inSide (incident M s.sign)) h).downArc.map (incident M s.sign).chart))
      (fun U => upWalkCode k hk.1 s.opp
        (flipCode (remCode s (u, U)), revEx (pocketPullback s U M))) := by
  have hv := inSide_valid_of_free hu hMs hMh hMfree
  obtain ⟨hsamp, hP, hgood, hfresh, -, -⟩ := h73 s _ hv
  haveI := hP
  obtain ⟨-, -, hdn, -⟩ := passes_aemeasurable (s := s) hk hv h73
  have hmc := N42_1RecordOperations.measurable_mapCurve
  let X := Unit × (ℕ → Curve × Word × Bool × SphereMap) × Side × Wall
  have harc : Measurable fun z : X => arcOfHistory z.2.1 :=
    measurable_arcOfHistory.comp (measurable_fst.comp measurable_snd)
  let g : X → Curve := fun z =>
    N42_1RecordOperations.mapCurve (wallChart s M) (arcOfHistory z.2.1)
  have hgm : Measurable g :=
    measurable_curry_comp (f := N42_1RecordOperations.mapCurve) hmc measurable_const harc
  let Ψ : X × HField → Curve := fun q => downPullbackEx s (g q.1)
    (N42_1RecordOperations.mapCurve (wallChart s M)
      (N42_1RecordOperations.mapCurve (wallChart s.opp (arcOfHistory q.1.2.1))
        ((upArcCode k s.opp (flipCode q.1.2.2.2, turnedMap k s q.2)).map exchange)))
  have hrem : Measurable fun z : X => z.2.2.2 :=
    measurable_snd.comp (measurable_snd.comp measurable_snd)
  have hcode : Measurable fun q : X × HField =>
      (upArcCode k s.opp (flipCode q.1.2.2.2, turnedMap k s q.2)).map exchange :=
    measurable_map_exchange.comp (measurable_pair_comp (measurable_upArcCode s.opp hsamp)
      (measurable_flipCode.comp (hrem.comp measurable_fst))
      ((measurable_turnedMap k s).comp measurable_snd))
  have hΨ : Measurable Ψ :=
    measurable_curry_comp (f := downPullbackEx s) (measurable_downPullbackEx s)
      (hgm.comp measurable_fst)
      (measurable_curry_comp (f := N42_1RecordOperations.mapCurve) hmc measurable_const
        (measurable_curry_comp (f := N42_1RecordOperations.mapCurve) hmc
          ((measurable_wallChart s.opp).comp (harc.comp measurable_fst)) hcode))
  have hL : Measurable fun U : Curve => upWalkCode k hk.1 s.opp
      (flipCode (remCode s (u, U)), revEx (pocketPullback s U M)) :=
    (measurable_upWalkCode hk.1 s.opp hsamp).comp (measurable_downInput_right s u M)
  have hgU : ∀ h : HField, (upPass k s (u.inSide (incident M s.sign)) h).good →
      N42_1RecordOperations.mapCurve (wallChart s M)
        (upPass k s (u.inSide (incident M s.sign)) h).arc =
      (upPass k s (u.inSide (incident M s.sign)) h).arc.map (incident M s.sign).chart :=
    fun h hg => mapCurve_free hMs hMh hMfree hg.2.1.2.2
  have h1 := given_transport hfresh.2 hΨ hgm hL
    (fun U => isProbabilityMeasure_upWalkCode hk.1 s.opp hsamp _) (by
      filter_upwards [hgood] with h hg
      show ((passWord k s (upPass k s (u.inSide (incident M s.sign)) h).remaining).field k).map
          (fun n => downPullbackEx s (N42_1RecordOperations.mapCurve (wallChart s M)
              (upPass k s (u.inSide (incident M s.sign)) h).arc)
            (N42_1RecordOperations.mapCurve (wallChart s M)
              (N42_1RecordOperations.mapCurve
                (wallChart s.opp (upPass k s (u.inSide (incident M s.sign)) h).arc)
                ((upArcCode k s.opp (flipCode (upPass k s (u.inSide (incident M s.sign)) h).remaining,
                  turnedMap k s n)).map exchange)))) =
        upWalkCode k hk.1 s.opp
          (flipCode (remCode s (u, N42_1RecordOperations.mapCurve (wallChart s M)
            (upPass k s (u.inSide (incident M s.sign)) h).arc)),
          revEx (pocketPullback s (N42_1RecordOperations.mapCurve (wallChart s M)
            (upPass k s (u.inSide (incident M s.sign)) h).arc) M))
      rw [hgU h hg.1]
      exact pass_down_law hk hu h73 hMs hMh hMfree hg.1)
  refine RMk.given_congr h1 (hgood.mono fun h hg => hgU h hg.1) ?_
  filter_upwards [hgood, hdn] with h hg hd
  have hfl : flipCode (upPass k s (u.inSide (incident M s.sign)) h).remaining =
      (upPass k s (u.inSide (incident M s.sign)) h).down.data := flipCode_eq hg.1.2.2.2.2.2.2.1.1
  show downPullbackEx s (N42_1RecordOperations.mapCurve (wallChart s M)
      (upPass k s (u.inSide (incident M s.sign)) h).arc)
    (N42_1RecordOperations.mapCurve (wallChart s M)
      (N42_1RecordOperations.mapCurve
        (wallChart s.opp (upPass k s (u.inSide (incident M s.sign)) h).arc)
        ((upArcCode k s.opp (flipCode (upPass k s (u.inSide (incident M s.sign)) h).remaining,
          (upPass k s (u.inSide (incident M s.sign)) h).down.field)).map exchange))) = _
  rw [hgU h hg.1, hfl, hd, downArc_code hg.1 hg.2.1.2.1.2.2,
    mapCurve_free hMs hMh hMfree (trace_map_retained hg.1 hg.2.1.2.1.2.2)]
  rfl

set_option maxHeartbeats 1000000 in
theorem bufferedWalks_characterization {k : ℝ} {s : Side} {u : Wall} {M : Curve}
    (hk : ordinary k) (hu : u.valid) (h73 : N7_3At k)
    (hMs : M.Simple) (hMh : halfChord M) (hMfree : Disjoint M.realTrace s.ray) :
    let hsamp := (h73 s (u.inSide (incident M s.sign)) (inSide_valid_of_free hu hMs hMh hMfree)).1
    let μ := bufferedWalks k s u M
    IsProbabilityMeasure μ ∧
    (∀ᵐ W ∂μ, SafeWalks s M W) ∧
    (∀ᵐ W ∂μ,
      W.1.Simple ∧ halfChord W.1 ∧ Disjoint W.1.realTrace s.opp.ray ∧
      physDescribes s u W.1 (physRemaining s u W.1) ∧
      (physRemaining s u W.1).valid ∧ (u.endsOK → (physRemaining s u W.1).bottom = 0) ∧
      (u.endsOK → (physRemaining s u W.1).top = 0) ∧
      (∀ x : ℝ, 0 ≤ x → (physRemaining s u W.1).val x ≤ 0) ∧
      ((∀ x : ℝ, 0 ≤ x → 0 ≤ u.val x) → ∀ x : ℝ, 0 ≤ x → (physRemaining s u W.1).val x = 0)) ∧
    Given μ Prod.fst (fun uv => downPullbackEx s uv.1 uv.2)
      (fun U => (bufferedWalks k s.opp (physRemaining s u U).flip (revEx (pocketPullback s U M))).map Prod.fst) ∧
    μ = (upWalkCode k hk.1 s (u, M)) ⊗ₘ
      ⟨fun U => downWalkCode k hk.1 s u M U, measurable_downWalkCode_right hk.1 s hsamp u M⟩ := by
  intro hsamp μ
  have hv := inSide_valid_of_free hu hMs hMh hMfree
  obtain ⟨haem, hbuf⟩ := bufferedWalks_eq_map hk hu h73 hMs hMh hMfree
  obtain ⟨-, hP, hgood, -, -, -⟩ := h73 s _ hv
  haveI := hP
  have hμ : μ = ((passWord k s (u.inSide (incident M s.sign))).field k).map (fun h =>
      (((upPass k s (u.inSide (incident M s.sign)) h).arc).map (incident M s.sign).chart,
        ((upPass k s (u.inSide (incident M s.sign)) h).downArc).map (incident M s.sign).chart)) := hbuf
  haveI hμp : IsProbabilityMeasure μ := by
    rw [hμ]; exact (Measure.isProbabilityMeasure_map_iff haem).2 hP
  have hsafe : ∀ᵐ W ∂μ, SafeWalks s M W := by
    rw [hμ, ae_map_iff haem (measurableSet_safeWalks s hMs)]
    filter_upwards [hgood] with h hg
    exact SafeWalks_of_good hMs hMh hMfree rfl hg.1 hg.2.1
  have hup : ∀ᵐ W ∂μ, UpProps s u W.1 := by
    rw [hμ]
    refine (ae_map_iff haem (measurable_fst (measurableSet_upProps s u))).2 ?_
    filter_upwards [hgood] with h hg
    exact upProps_of_good hu hMs hMh hMfree hg.1
  have hNm : Measurable fun U : Curve => revEx (pocketPullback s U M) :=
    measurable_revEx.comp (measurable_curry_comp (f := pocketPullback s)
      (measurable_pocketPullback s) measurable_id measurable_const)
  have hN : ∀ᵐ W ∂μ, FreeChord s.opp (revEx (pocketPullback s W.1 M)) := by
    rw [hμ]
    refine (ae_map_iff haem ((hNm.comp measurable_fst) (measurableSet_freeChord s.opp))).2 ?_
    filter_upwards [hgood] with h hg
    exact revEx_pullback_free (A := upPass k s (u.inSide (incident M s.sign)) h)
      hMs hMh hMfree rfl hg.1
  have hLm : Measurable fun U : Curve => upWalkCode k hk.1 s.opp
      (flipCode (remCode s (u, U)), revEx (pocketPullback s U M)) :=
    (measurable_upWalkCode hk.1 s.opp hsamp).comp (measurable_downInput_right s u M)
  have hDm : Measurable fun U : Curve => downWalkCode k hk.1 s u M U :=
    measurable_downWalkCode_right hk.1 s hsamp u M
  have hDp : ∀ U, IsProbabilityMeasure (downWalkCode k hk.1 s u M U) := fun U =>
    isProbabilityMeasure_downWalkCode hk.1 s hsamp u M U
  have hG1 := given_downPullback hk hu h73 hMs hMh hMfree
  have hG : Given μ Prod.fst (fun uv => downPullbackEx s uv.1 uv.2)
      (fun U => upWalkCode k hk.1 s.opp
        (flipCode (remCode s (u, U)), revEx (pocketPullback s U M))) := by
    rw [hμ]
    exact given_map_aem haem measurable_fst (measurable_downPullbackEx s) hLm hG1
  refine ⟨hμp, hsafe, hup.mono fun W hW => ⟨hW.1.1, hW.1.2.1, hW.1.2.2, hW.2.1, hW.2.1.1,
    hW.2.2.1, hW.2.2.2.1, hW.2.2.2.2.1, hW.2.2.2.2.2⟩, ?_, ?_⟩
  · refine N20_0.given_kernel_congr hG ?_
    have h1 : ∀ᵐ U ∂μ.map Prod.fst, UpProps s u U ∧
        FreeChord s.opp (revEx (pocketPullback s U M)) :=
      (ae_map_iff measurable_fst.aemeasurable ((measurableSet_upProps s u).inter
        (hNm (measurableSet_freeChord s.opp)))).2 (hup.and hN)
    filter_upwards [h1] with U hU
    rw [remCode_eq_physRemaining hU.1.1.1 hU.1.1.2.1 hU.1.1.2.2 hU.1.2.1, flipCode_eq hU.1.2.1.1]
    exact upWalkCode_eq hk (Wall.valid_flip hU.1.2.1.1) h73 hU.2.1 hU.2.2.1 hU.2.2.2
  · have h2 := given_transport hG1 (Ψ := fun q : Curve × Curve => downTransport s q.1 q.2)
      (measurable_downTransport s) (g := id) measurable_id hDm hDp
      (Filter.Eventually.of_forall fun _ => rfl)
    have h3 : Given ((passWord k s (u.inSide (incident M s.sign))).field k)
        (fun h => (upPass k s (u.inSide (incident M s.sign)) h).arc.map (incident M s.sign).chart)
        (fun h => (upPass k s (u.inSide (incident M s.sign)) h).downArc.map (incident M s.sign).chart)
        (fun U => downWalkCode k hk.1 s u M U) := by
      refine RMk.given_congr h2 (Filter.Eventually.of_forall fun _ => rfl) ?_
      filter_upwards [hgood] with h hg
      obtain ⟨hUs, hUh, hUfree⟩ := upArc_free_opp
        (A := upPass k s (u.inSide (incident M s.sign)) h) hMs hMh hMfree rfl hg.1
      obtain ⟨hVe, -, hVs, hVst, hVfn, hVsub⟩ :=
        turned_transport hMs hMh hMfree hg.1 hg.2.1.2.2.1 hg.2.1.2.1
      have hVe' : (upPass k s (u.inSide (incident M s.sign)) h).downArc.map (incident M s.sign).chart =
          (upPass k s (u.inSide (incident M s.sign)) h).down.arc.map ((incident M s.sign).chart ∘
            (upPass k s (u.inSide (incident M s.sign)) h).retained.chart ∘ exchange) := hVe
      show downTransport s _ (downPullbackEx s _ _) = _
      rw [hVe']
      exact downTransport_pullback hUs hUh hUfree hVs hVst hVfn hVsub
    have h4 : Given μ Prod.fst Prod.snd (fun U => downWalkCode k hk.1 s u M U) := by
      rw [hμ]
      exact given_map_aem haem measurable_fst measurable_snd hDm h3
    obtain ⟨κ, hκM, hκae, hpair⟩ := N1_1.map_pair_eq_compProd h4
    haveI := hκM
    have h5 : μ.map (fun W : WalkPair => (W.1, W.2)) = μ := Measure.map_id
    rw [h5] at hpair
    rw [upWalkCode_eq hk hu h73 hMs hMh hMfree]
    haveI : IsMarkovKernel (⟨fun U => downWalkCode k hk.1 s u M U,
        measurable_downWalkCode_right hk.1 s hsamp u M⟩ : Kernel Curve Curve) := ⟨hDp⟩
    exact hpair.trans (Measure.compProd_congr hκae)

/-! ### 7. The measurability field of the exchange interface -/

set_option maxHeartbeats 1000000 in
theorem sideKernel_ok_of_n7_2_n7_3 {k : ℝ} {p : Profile} {s : Side}
    (hk : ordinary k) (hp : p.valid) (he : p.endsOK) (hs : p.required s)
    (h72 : N7_2At k) (h73 : N7_3At k) :
    AEMeasurable (bufferedWalks k s (p.wall s)) (p.ordinaryLaw k) ∧
    ∀ᵐ M ∂p.ordinaryLaw k,
      IsProbabilityMeasure (bufferedWalks k s (p.wall s) M) ∧
      ∀ᵐ W ∂bufferedWalks k s (p.wall s) M, SafeWalks s M W := by
  have hu : (p.wall s).valid := hp.1 s
  have hsamp : Sampler sampleStage := (h73 s (p.wall s) hu).1
  obtain ⟨-, -, -, -, hmid⟩ := ordinaryLaw_of_n7_2 he (h72 p hp)
  have hM_good : ∀ᵐ M ∂p.ordinaryLaw k, M.Simple ∧ halfChord M ∧ Disjoint M.realTrace s.ray := by
    filter_upwards [hmid] with M hM
    exact ⟨hM.2.1, hM.1, disjoint_left.2 fun x hx hxr =>
      disjoint_left.1 (hM.2.2.2 s hs) hx ⟨x, hxr, rfl⟩⟩
  let K_up : Kernel Curve Curve :=
    ⟨fun M => upWalkCode k hk.1 s (p.wall s, M),
      (measurable_upWalkCode hk.1 s hsamp).comp measurable_prodMk_left⟩
  let K_dn : Kernel (Curve × Curve) Curve :=
    ⟨fun MU => downWalkCode k hk.1 s (p.wall s) MU.1 MU.2,
      measurable_downWalkCode_pair hk.1 s hsamp (p.wall s)⟩
  haveI : IsMarkovKernel K_up := ⟨fun M => isProbabilityMeasure_upWalkCode hk.1 s hsamp _⟩
  haveI : IsMarkovKernel K_dn :=
    ⟨fun MU => isProbabilityMeasure_downWalkCode hk.1 s hsamp (p.wall s) MU.1 MU.2⟩
  let K_M : Curve → Kernel Curve Curve := fun M =>
    ⟨fun U => downWalkCode k hk.1 s (p.wall s) M U,
      measurable_downWalkCode_right hk.1 s hsamp (p.wall s) M⟩
  haveI : ∀ M, IsMarkovKernel (K_M M) := fun M =>
    ⟨fun U => isProbabilityMeasure_downWalkCode hk.1 s hsamp (p.wall s) M U⟩
  have hfull : Measurable fun M : Curve => (K_up M) ⊗ₘ (K_M M) := by
    refine Measure.measurable_of_measurable_coe _ fun E hE => ?_
    have hE' : MeasurableSet {q : (Curve × Curve) × Curve | (q.1.2, q.2) ∈ E} :=
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd) hE
    have hin : Measurable fun MU : Curve × Curve =>
        K_dn MU (Prod.mk MU ⁻¹' {q : (Curve × Curve) × Curve | (q.1.2, q.2) ∈ E}) :=
      Kernel.measurable_kernel_prodMk_left hE'
    have heq : (fun M : Curve => ((K_up M) ⊗ₘ (K_M M)) E) = fun M => ∫⁻ U,
        K_dn (M, U) (Prod.mk (M, U) ⁻¹' {q : (Curve × Curve) × Curve | (q.1.2, q.2) ∈ E}) ∂K_up M :=
      funext fun M => Measure.compProd_apply hE
    rw [heq]
    exact hin.lintegral_kernel_prod_right'
  refine ⟨hfull.aemeasurable.congr ?_, ?_⟩
  · filter_upwards [hM_good] with M hM
    exact (bufferedWalks_characterization hk hu h73 hM.1 hM.2.1 hM.2.2).2.2.2.2.symm
  · filter_upwards [hM_good] with M hM
    have hc := bufferedWalks_characterization hk hu h73 hM.1 hM.2.1 hM.2.2
    exact ⟨hc.1, hc.2.1⟩

end IGBlueprint.Lib.N7_4

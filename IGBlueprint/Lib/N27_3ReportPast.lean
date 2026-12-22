import IGBlueprint.Lib.N27_3JointDefs
import IGBlueprint.Lib.N27_3ReportDomain
import IGBlueprint.Lib.N42_1ListCode

/-! The two pasts are read measurably from the reported rays of a saved cut,
and the component of a listed disk off them is a measurable domain. -/

set_option autoImplicit false
noncomputable section
open Filter Set Topology Metric MeasureTheory

namespace IGBlueprint.Lib.N27_3
open IGBlueprint

variable {U V : Window} (z : Fin 2 → ℂ) (c : CutCode)

/-- The entry of arm `i` in the report. -/
def reported (i : Fin 2) (r : Store U) : Fin 2 × RayCut × Bool × Ray :=
  r.1.getD i.val default

/-- The reported tip path of arm `i` at the level of the code. -/
def pastRun (i : Fin 2) (r : Store U) (q : ℝ) : ℂ :=
  ((reported i r).2.2.2 (c i).2).η q + z (reported i r).1

def past (i : Fin 2) (r : Store U) : Set ℂ :=
  closure (range fun q : ℚ => pastRun z c i r q)

theorem measurable_reported (i : Fin 2) : Measurable (reported (U := U) i) :=
  (Lib.N42_1ListCode.measurable_getD default i.val).comp measurable_fst

open scoped Classical in
theorem measurable_plane_eta (q : ℝ) : Measurable fun a : PlaneRay => a.η q := by
  have h : Measurable fun a : PlaneRay =>
      (a.U, a.X, a.η, decide (Continuous a.U ∧ Continuous a.η), decide (Continuous a.X)) :=
    comap_measurable _
  exact (measurable_pi_apply q).comp h.snd.snd.fst

open scoped Classical in
theorem measurableSet_continuous_eta :
    MeasurableSet {a : PlaneRay | Continuous a.U ∧ Continuous a.η} := by
  have h : Measurable fun a : PlaneRay =>
      (a.U, a.X, a.η, decide (Continuous a.U ∧ Continuous a.η), decide (Continuous a.X)) :=
    comap_measurable _
  have h' := h.snd.snd.snd.fst (measurableSet_singleton true)
  simpa only [preimage, mem_singleton_iff, decide_eq_true_eq] using h'

theorem measurable_reported_ray (i : Fin 2) (n : ℕ) :
    Measurable fun r : Store U => (reported i r).2.2.2 n :=
  (measurable_pi_apply n).comp (measurable_reported i).snd.snd.snd

theorem measurable_pastRun (i : Fin 2) (q : ℝ) :
    Measurable fun r : Store U => pastRun z c i r q := by
  have h1 : Measurable fun r : Store U => ((reported i r).2.2.2 (c i).2).η q :=
    (measurable_plane_eta _).comp (measurable_reported_ray i (c i).2)
  have h2 : Measurable fun r : Store U => z (reported i r).1 :=
    (measurable_of_countable z).comp (measurable_reported i).fst
  exact h1.add h2

/-- The arm conditions, read on rational times. -/
def GoodRun (V : Window) (i : Fin 2) (r : Store U) : Prop :=
  Continuous ((reported i r).2.2.2 (c i).2).η ∧
    Continuous ((reported i r).2.2.2 (c i).2).U ∧
    (∃ N : ℕ, ∀ q : ℚ, pastRun z c i r q = pastRun z c i r (min (q : ℝ) N)) ∧
    (∀ m : ℕ, ∃ M : ℕ, ∀ q : ℚ, (q : ℝ) ≤ -M →
      ‖((reported i r).2.2.2 (c i).2).η q‖ ≤ 1 / ((m : ℝ) + 1)) ∧
    ¬ ∃ n : ℕ, ∀ q : ℚ, 1 / ((n : ℝ) + 1) ≤ infDist (pastRun z c i r q) (points V)ᶜ

theorem measurableSet_goodRun (V : Window) (i : Fin 2) :
    MeasurableSet {r : Store U | GoodRun z c V i r} := by
  have hc : MeasurableSet {r : Store U |
      Continuous ((reported i r).2.2.2 (c i).2).U ∧
        Continuous ((reported i r).2.2.2 (c i).2).η} :=
    measurable_reported_ray i (c i).2 measurableSet_continuous_eta
  have hb : MeasurableSet {r : Store U |
      ∃ N : ℕ, ∀ q : ℚ, pastRun z c i r q = pastRun z c i r (min (q : ℝ) N)} := by
    simp only [setOf_exists, setOf_forall]
    exact MeasurableSet.iUnion fun N => MeasurableSet.iInter fun q =>
      measurableSet_eq_fun (measurable_pastRun z c i q) (measurable_pastRun z c i _)
  have ht : MeasurableSet {r : Store U | ∀ m : ℕ, ∃ M : ℕ, ∀ q : ℚ, (q : ℝ) ≤ -M →
      ‖((reported i r).2.2.2 (c i).2).η q‖ ≤ 1 / ((m : ℝ) + 1)} := by
    simp only [setOf_forall, setOf_exists]
    refine MeasurableSet.iInter fun m => MeasurableSet.iUnion fun M =>
      MeasurableSet.iInter fun q => MeasurableSet.iInter fun _ => ?_
    exact measurableSet_le
      ((measurable_plane_eta q).comp (measurable_reported_ray i (c i).2)).norm measurable_const
  have hd : MeasurableSet {r : Store U |
      ∃ n : ℕ, ∀ q : ℚ, 1 / ((n : ℝ) + 1) ≤ infDist (pastRun z c i r q) (points V)ᶜ} := by
    simp only [setOf_exists, setOf_forall]
    exact MeasurableSet.iUnion fun n => MeasurableSet.iInter fun q =>
      measurableSet_le measurable_const
        ((continuous_infDist_pt _).measurable.comp (measurable_pastRun z c i q))
  have he : {r : Store U | GoodRun z c V i r} =
      {r : Store U | Continuous ((reported i r).2.2.2 (c i).2).U ∧
        Continuous ((reported i r).2.2.2 (c i).2).η} ∩
      ({r : Store U | ∃ N : ℕ, ∀ q : ℚ,
        pastRun z c i r q = pastRun z c i r (min (q : ℝ) N)} ∩
      ({r : Store U | ∀ m : ℕ, ∃ M : ℕ, ∀ q : ℚ, (q : ℝ) ≤ -M →
        ‖((reported i r).2.2.2 (c i).2).η q‖ ≤ 1 / ((m : ℝ) + 1)} ∩
      {r : Store U | ∃ n : ℕ, ∀ q : ℚ,
        1 / ((n : ℝ) + 1) ≤ infDist (pastRun z c i r q) (points V)ᶜ}ᶜ)) := by
    ext r
    simp only [GoodRun, mem_setOf_eq, mem_inter_iff, mem_compl_iff]
    tauto
  rw [he]
  exact hc.inter (hb.inter (ht.inter hd.compl))

theorem tendsto_eta_atBot {η : ℝ → ℂ} (h : Continuous η)
    (ht : ∀ m : ℕ, ∃ M : ℕ, ∀ q : ℚ, (q : ℝ) ≤ -M → ‖η q‖ ≤ 1 / ((m : ℝ) + 1)) :
    Tendsto η atBot (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  simp only [dist_zero_right]
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  obtain ⟨M, hM⟩ := ht m
  have hs : Iio (-(M : ℝ)) ⊆ {t | ‖η t‖ ≤ 1 / ((m : ℝ) + 1)} := by
    refine (Rat.denseRange_cast.open_subset_closure_inter isOpen_Iio).trans
      (closure_minimal ?_ (isClosed_le h.norm continuous_const))
    rintro _ ⟨hq, q, rfl⟩
    exact hM q (mem_Iio.1 hq).le
  filter_upwards [Iio_mem_atBot (-(M : ℝ))] with t ht'
  exact (hs ht').trans_lt hm

theorem isCompact_insert_image_Iic {g : ℝ → ℂ} {l : ℂ} (hg : Continuous g)
    (hl : Tendsto g atBot (𝓝 l)) (N : ℝ) : IsCompact (insert l (g '' Iic N)) := by
  refine isCompact_of_finite_subcover fun O hO hcov => ?_
  obtain ⟨i₀, hi₀⟩ := mem_iUnion.1 (hcov (mem_insert _ _))
  obtain ⟨M, hM⟩ := mem_atBot_sets.1 (hl ((hO i₀).mem_nhds hi₀))
  obtain ⟨t, ht⟩ := (isCompact_Icc.image hg).elim_finite_subcover (s := g '' Icc M N) O hO
    ((image_mono (Icc_subset_Iic_self)).trans ((subset_insert _ _).trans hcov))
  classical
  refine ⟨insert i₀ t, ?_⟩
  rintro x (rfl | ⟨s, hs, rfl⟩)
  · exact mem_biUnion (Finset.mem_insert_self _ _) hi₀
  · rcases le_total s M with h | h
    · exact mem_biUnion (Finset.mem_insert_self _ _) (hM s h)
    · obtain ⟨j, hj, hx⟩ := mem_iUnion₂.1 (ht ⟨s, ⟨h, hs⟩, rfl⟩)
      exact mem_biUnion (Finset.mem_insert_of_mem hj) hx

theorem past_eq_image {i : Fin 2} {r : Store U}
    (h : Continuous ((reported i r).2.2.2 (c i).2).η) {N : ℕ}
    (hN : ∀ q : ℚ, pastRun z c i r q = pastRun z c i r (min (q : ℝ) N))
    (ht : ∀ m : ℕ, ∃ M : ℕ, ∀ q : ℚ, (q : ℝ) ≤ -M →
      ‖((reported i r).2.2.2 (c i).2).η q‖ ≤ 1 / ((m : ℝ) + 1)) :
    past z c i r = insert (z (reported i r).1)
      ((fun t => ((reported i r).2.2.2 (c i).2).η t + z (reported i r).1) '' Iic (N : ℝ)) := by
  set g := fun t : ℝ => ((reported i r).2.2.2 (c i).2).η t + z (reported i r).1 with hg
  set l := z (reported i r).1 with hl
  have hgc : Continuous g := h.add continuous_const
  have hlim : Tendsto g atBot (𝓝 l) := by
    simpa only [zero_add] using (tendsto_eta_atBot h ht).add_const l
  have hmin : g = fun t => g (min t N) :=
    Continuous.ext_on Rat.denseRange_cast hgc
      (hgc.comp (continuous_id.min continuous_const)) (by
        rintro _ ⟨q, rfl⟩
        exact hN q)
  have hrange : range g = g '' Iic (N : ℝ) := by
    refine Subset.antisymm ?_ (image_subset_range _ _)
    rintro _ ⟨t, rfl⟩
    exact ⟨min t N, mem_Iic.2 (min_le_right _ _), (congrFun hmin t).symm⟩
  have hcl : closure (range fun q : ℚ => pastRun z c i r q) = closure (range g) := by
    refine Subset.antisymm (closure_mono ?_) (closure_minimal ?_ isClosed_closure)
    · rintro _ ⟨q, rfl⟩
      exact ⟨q, rfl⟩
    · exact (hgc.range_subset_closure_image_dense Rat.denseRange_cast).trans
        (by rw [← range_comp]; rfl)
  unfold past
  rw [hcl, hrange]
  refine Subset.antisymm (closure_minimal (subset_insert _ _)
    (isCompact_insert_image_Iic hgc hlim _).isClosed) (insert_subset ?_ subset_closure)
  refine mem_closure_of_tendsto hlim ?_
  filter_upwards [Iic_mem_atBot (N : ℝ)] with t ht'
  exact mem_image_of_mem _ ht'

theorem goodRun_past {i : Fin 2} {r : Store U} (h : GoodRun z c V i r) :
    IsCompact (past z c i r) ∧ IsPreconnected (past z c i r) := by
  obtain ⟨hη, -, ⟨N, hN⟩, ht, -⟩ := h
  have hgc : Continuous fun t => ((reported i r).2.2.2 (c i).2).η t + z (reported i r).1 :=
    hη.add continuous_const
  have hlim : Tendsto (fun t => ((reported i r).2.2.2 (c i).2).η t + z (reported i r).1) atBot
      (𝓝 (z (reported i r).1)) := by
    simpa only [zero_add] using (tendsto_eta_atBot hη ht).add_const (z (reported i r).1)
  rw [past_eq_image z c hη hN ht]
  refine ⟨isCompact_insert_image_Iic hgc hlim _, ?_⟩
  refine (isPreconnected_Iic.image _ hgc.continuousOn).subset_closure (subset_insert _ _)
    (insert_subset ?_ subset_closure)
  refine mem_closure_of_tendsto hlim ?_
  filter_upwards [Iic_mem_atBot (N : ℝ)] with t ht'
  exact mem_image_of_mem _ ht'

theorem goodRun_arm {i : Fin 2} {r : Store U} (hV : IsCompact (closure (points V)))
    (h : GoodRun z c V i r) : Arm V (past z c i r) := by
  obtain ⟨hK, hP⟩ := goodRun_past z c h
  obtain ⟨-, -, -, -, hd⟩ := h
  refine ⟨hK, hP, ?_⟩
  · by_contra hc
    push_neg at hc
    have hVc : ((points V)ᶜ).Nonempty := by
      rw [nonempty_compl]
      intro he
      rw [he, closure_univ] at hV
      exact noncompact_univ ℂ hV
    have hdis : Disjoint (past z c i r) (points V)ᶜ := disjoint_compl_right_iff_subset.2 hc
    obtain ⟨δ, hδ, hsep⟩ := hdis.exists_thickenings hK (isOpen_points V).isClosed_compl
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
    refine hd ⟨n, fun q => ?_⟩
    refine hn.le.trans ?_
    refine (le_infDist hVc).2 fun y hy => ?_
    by_contra hlt
    rw [not_le] at hlt
    have hp : pastRun z c i r q ∈ past z c i r := subset_closure ⟨q, rfl⟩
    exact disjoint_left.1 hsep (self_subset_thickening hδ _ hp)
      (mem_thickening_iff.2 ⟨y, hy, hlt⟩)

/-- Samples on which the anchor gives the joint component. -/
def GoodReport (V : Window) (a : ℂ) (r : Store U) : Prop :=
  GoodRun z c V 0 r ∧ GoodRun z c V 1 r ∧ a ∉ past z c 0 r ∧ a ∉ past z c 1 r

theorem measurableSet_disjoint_past {K : Set ℂ} (hK : IsCompact K) (i : Fin 2) :
    MeasurableSet {r : Store U | Disjoint K (past z c i r)} := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp
  have he : {r : Store U | Disjoint K (past z c i r)} =
      ⋃ n : ℕ, ⋂ q : ℚ, {r : Store U | 1 / ((n : ℝ) + 1) ≤ infDist (pastRun z c i r q) K} := by
    ext r
    simp only [mem_setOf_eq, mem_iUnion, mem_iInter]
    constructor
    · intro h
      obtain ⟨δ, hδ, hsep⟩ := h.exists_thickenings hK isClosed_closure
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
      refine ⟨n, fun q => hn.le.trans ((le_infDist hne).2 fun y hy => ?_)⟩
      by_contra hlt
      rw [not_le] at hlt
      have hp : pastRun z c i r q ∈ past z c i r := subset_closure ⟨q, rfl⟩
      exact disjoint_left.1 hsep (mem_thickening_iff.2 ⟨y, hy, hlt⟩)
        (self_subset_thickening hδ _ hp)
    · rintro ⟨n, hn⟩
      refine disjoint_left.2 fun x hx hxp => ?_
      have hn0 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have hsub : past z c i r ⊆ {w | 1 / ((n : ℝ) + 1) ≤ infDist w K} := by
        refine closure_minimal ?_ (isClosed_le continuous_const (continuous_infDist_pt K))
        rintro _ ⟨q, rfl⟩
        exact hn q
      have := hsub hxp
      rw [mem_setOf_eq, infDist_zero_of_mem hx] at this
      exact absurd this (not_le.2 hn0)
  rw [he]
  exact MeasurableSet.iUnion fun n => MeasurableSet.iInter fun q =>
    measurableSet_le measurable_const
      ((continuous_infDist_pt K).measurable.comp (measurable_pastRun z c i q))

theorem measurableSet_goodReport (V : Window) (a : ℂ) :
    MeasurableSet {r : Store U | GoodReport z c V a r} := by
  have h : ∀ i, MeasurableSet {r : Store U | a ∉ past z c i r} := by
    intro i
    simpa only [disjoint_singleton_left] using
      measurableSet_disjoint_past (U := U) z c (isCompact_singleton (x := a)) i
  exact (measurableSet_goodRun z c V 0).inter
    ((measurableSet_goodRun z c V 1).inter ((h 0).inter (h 1)))

open Classical in
/-- The chart domain: the joint component on good samples, and otherwise a
fixed round disk about the anchor. -/
def reportDomain (V : Window) (a : ℂ) (ρ : ℝ) (r : Store U) : Set ℂ :=
  if GoodReport z c V a r then
    connectedComponentIn (points V \ (past z c 0 r ∪ past z c 1 r)) a
  else ball a ρ

theorem reportDomain_properties (hV : ConformalDisk V) {a : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (ha : ball a ρ ⊆ points V) (r : Store U) :
    IsOpen (reportDomain z c V a ρ r) ∧ IsConnected (reportDomain z c V a ρ r) ∧
      IsSimplyConnected (reportDomain z c V a ρ r) ∧ reportDomain z c V a ρ r ≠ univ ∧
      a ∈ reportDomain z c V a ρ r := by
  have hsub : reportDomain z c V a ρ r ⊆ points V := by
    unfold reportDomain
    split_ifs
    · exact (connectedComponentIn_subset _ _).trans sdiff_subset
    · exact ha
  have hne : reportDomain z c V a ρ r ≠ univ := by
    intro he
    have h : closure (points V) = univ :=
      eq_univ_of_univ_subset (he ▸ hsub.trans subset_closure)
    exact noncompact_univ ℂ (h ▸ hV.1)
  unfold reportDomain at hne ⊢
  split_ifs at hne ⊢ with h
  · have hx : a ∈ points V \ (past z c 0 r ∪ past z c 1 r) :=
      ⟨ha (mem_ball_self hρ), fun hc => hc.elim h.2.2.1 h.2.2.2⟩
    have hd := domain_component hV (goodRun_arm z c hV.1 h.1)
      (goodRun_arm z c hV.1 h.2.1) hx
    exact ⟨hd.1, hd.2.1, hd.2.2, hne, mem_connectedComponentIn hx⟩
  · have hb := (convex_ball a ρ)
    have : ContractibleSpace (ball a ρ) := hb.contractibleSpace ⟨a, mem_ball_self hρ⟩
    refine ⟨isOpen_ball, ⟨⟨a, mem_ball_self hρ⟩, hb.isPreconnected⟩, ?_, hne,
      mem_ball_self hρ⟩
    exact (inferInstance : SimplyConnectedSpace (ball a ρ))

theorem measurableSet_subset_reportDomain (V : Window) (a : ℂ) (ρ : ℝ) {K : Set ℂ}
    (hK : IsCompact K) :
    MeasurableSet {r : Store U | K ⊆ reportDomain z c V a ρ r} := by
  classical
  set G := {r : Store U | GoodReport z c V a r} with hG
  have hGm : MeasurableSet G := measurableSet_goodReport z c V a
  have hcomp : MeasurableSet {r : Store U |
      K ⊆ connectedComponentIn (points V \ (past z c 0 r ∪ past z c 1 r)) a} := by
    refine Lib.N4_6Component.measurable_compact_component
      (U := fun r : Store U => points V \ (past z c 0 r ∪ past z c 1 r))
      (fun r => (isOpen_points V).sdiff (isClosed_closure.union isClosed_closure))
      (fun L hL => ?_) a hK
    have he : {r : Store U | L ⊆ points V \ (past z c 0 r ∪ past z c 1 r)} =
        {r : Store U | L ⊆ points V} ∩ ({r : Store U | Disjoint L (past z c 0 r)} ∩
          {r : Store U | Disjoint L (past z c 1 r)}) := by
      ext r
      simp only [mem_setOf_eq, mem_inter_iff, subset_sdiff, disjoint_union_right]
    rw [he]
    exact (MeasurableSet.const _).inter ((measurableSet_disjoint_past z c hL 0).inter
      (measurableSet_disjoint_past z c hL 1))
  have he : {r : Store U | K ⊆ reportDomain z c V a ρ r} =
      (G ∩ {r : Store U |
        K ⊆ connectedComponentIn (points V \ (past z c 0 r ∪ past z c 1 r)) a}) ∪
      (Gᶜ ∩ {_r : Store U | K ⊆ ball a ρ}) := by
    ext r
    by_cases h : GoodReport z c V a r <;> simp [reportDomain, hG, h]
  rw [he]
  exact (hGm.inter hcomp).union (hGm.compl.inter (MeasurableSet.const _))

/-- One measurable family of conformal charts of the report domains. -/
theorem exists_reportChart (hc : ChartCodes) (hV : ConformalDisk V) {a : ℂ} {ρ : ℝ}
    (hρ : 0 < ρ) (ha : ball a ρ ⊆ points V) :
    ∃ F G : Store U → ℂ → ℂ,
      Measurable (fun p : Store U × ℂ => F p.1 p.2) ∧
      Measurable (fun p : Store U × ℂ => G p.1 p.2) ∧
      ∀ r, DifferentiableOn ℂ (F r) D ∧ BijOn (F r) D (reportDomain z c V a ρ r) ∧
        InvOn (G r) (F r) D (reportDomain z c V a ρ r) ∧ F r 0 = a :=
  hc (reportDomain z c V a ρ) a (reportDomain_properties z c hV hρ ha)
    fun _ hK => measurableSet_subset_reportDomain z c V a ρ hK

end IGBlueprint.Lib.N27_3

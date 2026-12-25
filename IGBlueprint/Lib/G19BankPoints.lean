import IGBlueprint.S30MarkedData
import IGBlueprint.SurveyKernels
import IGBlueprint.S25Germ
import IGBlueprint.S30Access
import IGBlueprint.Lib.G19BankCore
import IGBlueprint.Lib.N30_2FinG
import IGBlueprint.Lib.N46_3FinEnd
import IGBlueprint.Lib.N79_1FspFam
import IGBlueprint.Lib.N29_7FiniteCuts

/-!
Imaginary Geometry IV, node G19, unbounded components: the boundary points of a component of the
complement which are read on the edge of a line. The existence of boundary limits off a countable set
is taken as a hypothesis here.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.G19

open IGBlueprint

theorem isCompact_line {η : ℝ → ℂ} (hc : Continuous η) (h0 : Tendsto η atBot (𝓝 0)) (T : ℝ) :
    IsCompact (insert 0 (η '' Iic T)) := by
  have h1 : Tendsto (fun s : ℝ => T - |s|) (cocompact ℝ) atBot := by
    have h2 : Tendsto (fun s : ℝ => |s|) (cocompact ℝ) atTop := by
      exact (tendsto_norm_cocompact_atTop (E := ℝ)).congr fun s => Real.norm_eq_abs s
    simpa only [sub_eq_add_neg, Function.comp_def] using
      tendsto_atBot_add_const_left _ T (tendsto_neg_atTop_atBot.comp h2)
  have h3 := (h0.comp h1).isCompact_insert_range_of_cocompact
    (hc.comp (continuous_const.sub continuous_abs))
  have e : range (η ∘ fun s : ℝ => T - |s|) = η '' Iic T := by
    rw [range_comp]
    congr 1
    ext u
    constructor
    · rintro ⟨s, rfl⟩
      show T - |s| ≤ T
      exact sub_le_self _ (abs_nonneg _)
    · intro hu
      refine ⟨T - u, ?_⟩
      show T - |T - u| = u
      rw [abs_of_nonneg (sub_nonneg.2 hu), sub_sub_cancel]
  rwa [e] at h3

/-- A transient curve together with its starting point is closed. -/
theorem isClosed_line {η : ℝ → ℂ} (hc : Continuous η) (h0 : Tendsto η atBot (𝓝 0))
    (hinf : Tendsto η atTop (Bornology.cobounded ℂ)) : IsClosed (insert 0 (range η)) := by
  have hcpt : ∀ T : ℝ, IsCompact (insert 0 (η '' Iic T)) := isCompact_line hc h0
  refine isClosed_of_closure_subset fun y hy => ?_
  have h1 : ∀ᶠ s in atTop, ‖y‖ + 1 ≤ ‖η s‖ :=
    (tendsto_norm_cobounded_atTop.comp hinf).eventually_ge_atTop _
  obtain ⟨S, hS⟩ := eventually_atTop.1 h1
  have e : insert 0 (range η) = insert 0 (η '' Iic S) ∪ η '' Ici S := by
    rw [insert_union, ← image_union, Iic_union_Ici, image_univ]
  rw [e, closure_union] at hy
  rcases hy with hy | hy
  · rw [(hcpt S).isClosed.closure_eq] at hy
    rw [e]
    exact Or.inl hy
  · have h2 : closure (η '' Ici S) ⊆ {q | ‖y‖ + 1 ≤ ‖q‖} :=
      closure_minimal (by rintro _ ⟨s, hs, rfl⟩; exact hS s hs)
        (isClosed_le continuous_const continuous_norm)
    have h3 : ‖y‖ + 1 ≤ ‖y‖ := h2 hy
    linarith

theorem trace_stop (e : PlaneRay) (s : ℝ) : (e.absolute s).trace s = e.trace s := by
  unfold PlaneRay.trace PlaneRay.absolute
  congr 1
  exact image_congr fun u hu => by
    show e.η (min s u) = e.η u
    rw [min_eq_right (show u ≤ s from hu)]

variable {n m : ℕ} {Ω : Type} [MeasurableSpace Ω] {d : Survey n}

/-- `G19-far.bank_points`, given the boundary limits (`finite_limits`). -/
theorem bank_points_of_finite_limits
    (hFL : ∀ {k : ℕ} (η : Fin k → ℝ → ℂ), (∀ i, ContinuousOn (η i) (Ici 0)) →
      (∀ i, Tendsto (fun t => ‖η i t‖) atTop atTop) → ∀ f : ℂ → ℂ, DifferentiableOn ℂ f H →
      InjOn f H → (∃ z ∉ ⋃ i, η i '' Ici 0, f '' H = connectedComponentIn (⋃ i, η i '' Ici 0)ᶜ z) →
      ∃ E : Set ℝ, E.Countable ∧ ∀ x ∉ E, ∃ w : ℂ, Tendsto f (𝓝[H] (x : ℂ)) (𝓝 w) ∧
        w ∈ ⋃ i, η i '' Ici 0)
    (P : Measure Ω) (r : SurveyRun d m Ω) (hr : r.legal P) (hU : d.b.U = ⊤) (ho : d.ordinary)
    (hg : r.geometric P) (ha : r.allLabels P) :
    ∀ᵐ x ∂P.restrict r.positive, ∀ f : ℂ → ℂ, DifferentiableOn ℂ f H → InjOn f H →
      (∃ z ∈ points (r.complement x), f '' H = connectedComponentIn (points (r.complement x)) z) →
      ∃ E : Set ℝ, E.Countable ∧ ∀ u ∉ E, ∃ j : Fin m, ∃ t : ℚ, (r.s x j).atCut.containsTime t ∧
        let i := (r.s x j).label
        let U := around d.b.U (d.z i)
        let e := (Ray.atClock U (r.γ x i) t).addIndex (-r.origin x)
        Ray.live U (r.γ x i) t ∧ e.freshTip t ∧
          ∃ g : ℂ → ℂ, ∃ R > (0 : ℝ), ContinuousOn g (closure (halfDisk R)) ∧ InjOn g (closure (halfDisk R)) ∧
            DifferentiableOn ℂ g (halfDisk R) ∧ (∀ w ∈ halfDisk R, g w = f (w + u)) ∧
            ∀ y ∈ Ioo (-R) R, g y - d.z i ∈ e.trace t := by
  refine ae_restrict_of_ae ?_
  have hsample : ∀ i, ∀ᵐ x ∂P, ∃ e : PlaneRay, ∃ k : ℤ, N29_1.TipProps e ∧
      (∀ t : ℚ, e.freshTip t) ∧ r.γ x i = (e.addIndex k).sequence := by
    intro i
    have hs := hr.1.2.2.2.2.2.2.1 i
    unfold RaySample at hs
    obtain ⟨-, -, hs⟩ := hs
    dsimp only at hs
    rw [if_pos hU] at hs
    obtain ⟨e, hlaw, hae⟩ := hs
    have h1 := ae_of_ae_map hlaw.1 (show ∀ᵐ q ∂P.map _, q.1.generated ∧ N29_1.TipProps q.1 by
      rw [hlaw.2]; exact N46_3Fin.ent_facts hr.1.1)
    have h2 := ae_of_ae_map hlaw.1 (show ∀ᵐ q ∂P.map _, Continuous q.1.X ∧
        q.1.U 0 = fracTurn (q.1.U 0) ∧ (∀ t : ℚ, q.1.hasBanks d.p t) ∧ ∀ t : ℚ, q.1.freshTip t by
      rw [hlaw.2]; exact N79_1Fsp.ae_line hr.1.1)
    filter_upwards [hae, h1, h2] with x hk0 hT hl
    obtain ⟨k, -, hk⟩ := hk0
    exact ⟨e x, k, hT.2, hl.2.2.2, hk⟩
  filter_upwards [ae_all_iff.2 hsample, n30_1 d P r.h r.γ hr.1,
    (N30_2FinG.ae_rays hr.1).2, ha] with x hx hacc hrg hfull
  intro f hfd hfi hf
  choose e k hT hfresh hγ using hx
  have haround : ∀ i, around d.b.U (d.z i) = ⊤ := fun i => by simp [around, hU]
  set L : Set ℂ := ⋃ i, (· + d.z i) '' insert 0 (range (e i).η) with hL
  have hfront : ∀ (i : Fin n) (s : ℝ), (Ray.front d.b.U (d.z i) (r.γ x i) s).finiteTrace =
      (· + d.z i) '' (e i).trace s := by
    intro i s
    unfold Ray.front
    rw [haround i, hγ i, N29_7.Cuts.atClock_sequence (hT i)]
    have hf : (((e i).addIndex (k i)).absolute s).absolute s = ((e i).addIndex (k i)).absolute s := by
      unfold PlaneRay.absolute
      congr 1 <;> funext u <;> simp
    have hc : Continuous (((e i).addIndex (k i)).absolute s).η :=
      (hT i).cont.comp (continuous_const.min continuous_id)
    have hb : Tendsto (((e i).addIndex (k i)).absolute s).η atBot (𝓝 0) :=
      (hT i).zero.congr' ((eventually_le_atBot s).mono fun u hu => by
        show (e i).η u = (e i).η (min s u)
        rw [min_eq_right hu])
    rw [N25_1Fin.finiteTrace_prefix hf hc hb, trace_stop]
    rfl
  have hrange : ∀ i : Fin n, Ray.rangeAt d.b.U (d.z i) (r.γ x i) =
      (· + d.z i) '' insert 0 (range (e i).η) := by
    intro i
    have h1 : ∀ j, (Ray.geometry d.b.U (d.z i) (r.γ x i) j).finiteTrace =
        (· + d.z i) '' (e i).trace ((e i).exitTime (exhauster ⊤ j)) := by
      intro j
      rw [(hrg i).geometry_trace, haround i, hγ i, N29_1.endTime_sequence (hT i)]
      congr 1
      exact trace_stop ((e i).addIndex (k i)) _
    unfold Ray.rangeAt
    simp_rw [h1]
    rw [← image_iUnion]
    congr 1
    refine Subset.antisymm (iUnion_subset fun j => insert_subset_insert (image_subset_range _ _)) ?_
    refine insert_subset (mem_iUnion.2 ⟨0, mem_insert _ _⟩) ?_
    rintro _ ⟨u, rfl⟩
    obtain ⟨j, hj⟩ := N29_1.exists_lt_exitTime (hT i) u
    exact mem_iUnion.2 ⟨j, mem_insert_of_mem _ ⟨u, hj.le, rfl⟩⟩
  have hLc : IsClosed L := isClosed_iUnion_of_finite fun i =>
    (Homeomorph.addRight (d.z i)).isClosedMap _ (isClosed_line (hT i).cont (hT i).zero (hT i).infty)
  have hzmem : ∀ i, d.z i ∈ (· + d.z i) '' insert 0 (range (e i).η) := fun i =>
    ⟨0, mem_insert _ _, zero_add _⟩
  have hsub : ∀ (i : Fin n) (s : ℝ), (· + d.z i) '' (e i).trace s ⊆
      (· + d.z i) '' insert 0 (range (e i).η) := fun i s =>
    image_mono (insert_subset_insert (image_subset_range _ _))
  have hseen : (⋃ j, (r.s x j).seen d.b.U d.z (r.γ x)) = L := by
    refine Subset.antisymm (iUnion_subset fun j => ?_) (iUnion_subset fun i => ?_)
    · refine Subset.trans ?_ (subset_iUnion _ (r.s x j).label)
      unfold Request.seen
      cases h : (r.s x j).atCut with
      | seed => exact singleton_subset_iff.2 (hzmem _)
      | cut s =>
        show (Ray.front d.b.U (d.z (r.s x j).label) (r.γ x (r.s x j).label) s).finiteTrace ⊆ _
        rw [hfront]
        exact hsub _ s
      | full => exact (hrange _).subset
    · obtain ⟨j, hj, hjf⟩ := hfull i
      refine Subset.trans ?_ (subset_iUnion _ j)
      unfold Request.seen
      rw [hjf, hj]
      exact (hrange i).superset
  have hcomp : points (r.complement x) = Lᶜ := by
    have hu : points d.b.U = univ := by rw [hU]; rfl
    have h1 : Schedule.union d.b.U d.z (r.γ x) (r.s x) = L := by
      unfold Schedule.union
      rw [hseen, hu, univ_inter, hLc.closure_eq]
    show interior (points d.b.U \ Schedule.union d.b.U d.z (r.γ x) (r.s x)) = Lᶜ
    rw [h1, hu, ← compl_eq_univ_diff]
    exact hLc.isOpen_compl.interior_eq
  rw [hcomp] at hf
  -- the lines as curves on the half line
  set η' : Fin n → ℝ → ℂ := fun i s => d.z i + (if 0 < s then (e i).η (Real.log s) else 0) with hη'
  have himg : ∀ i, η' i '' Ici 0 = (· + d.z i) '' insert 0 (range (e i).η) := by
    intro i
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨s, -, rfl⟩
      simp only [hη']
      split_ifs
      · exact ⟨(e i).η (Real.log s), mem_insert_of_mem _ (mem_range_self _), add_comm _ _⟩
      · exact ⟨0, mem_insert _ _, add_comm _ _⟩
    · rintro _ ⟨q, hq, rfl⟩
      rcases mem_insert_iff.1 hq with h | ⟨u, rfl⟩
      · refine ⟨0, self_mem_Ici, ?_⟩
        simp only [hη', lt_irrefl, if_false, h, add_zero, zero_add]
      · refine ⟨Real.exp u, (Real.exp_pos u).le, ?_⟩
        simp only [hη', Real.exp_pos, if_true, Real.log_exp]
        exact add_comm _ _
  have hηc : ∀ i, ContinuousOn (η' i) (Ici 0) := by
    intro i s hs
    refine ContinuousWithinAt.const_add ?_ (d.z i)
    rcases (show 0 ≤ s from hs).lt_or_eq with h | h
    · refine ContinuousAt.continuousWithinAt ?_
      refine ((hT i).cont.continuousAt.comp (Real.continuousAt_log h.ne')).congr ?_
      filter_upwards [Ioi_mem_nhds h] with u hu
      exact (if_pos (show 0 < u from hu)).symm
    · subst h
      rw [← continuousWithinAt_diff_self, show Ici (0:ℝ) \ {0} = Ioi 0 from Set.ext fun x =>
        ⟨fun h => lt_of_le_of_ne h.1 (Ne.symm h.2), fun h => ⟨show x ∈ Ici (0:ℝ) from le_of_lt (show (0:ℝ) < x from h), show x ∉ ({0} : Set ℝ) from ne_of_gt (show (0:ℝ) < x from h)⟩⟩]
      show Tendsto _ (𝓝[Ioi (0:ℝ)] 0) (𝓝 (if 0 < (0:ℝ) then (e i).η (Real.log 0) else 0))
      rw [if_neg (lt_irrefl _)]
      have h1 : Tendsto Real.log (𝓝[Ioi (0:ℝ)] 0) atBot :=
        Real.tendsto_log_nhdsNE_zero.mono_left (nhdsWithin_mono _ fun u hu => ne_of_gt hu)
      refine ((hT i).zero.comp h1).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact (if_pos (show 0 < u from hu)).symm
  have hηt : ∀ i, Tendsto (fun s => ‖η' i s‖) atTop atTop := by
    intro i
    have h1 : Tendsto (fun s => ‖(e i).η (Real.log s)‖) atTop atTop :=
      tendsto_norm_cobounded_atTop.comp ((hT i).infty.comp Real.tendsto_log_atTop)
    refine tendsto_atTop_mono' atTop ?_ (tendsto_atTop_add_const_right _ (-‖d.z i‖) h1)
    filter_upwards [eventually_gt_atTop 0] with s hs
    simp only [hη', if_pos hs]
    have := norm_sub_le (d.z i + (e i).η (Real.log s)) (d.z i)
    rw [add_sub_cancel_left] at this
    linarith
  have hUn : (⋃ i, η' i '' Ici 0) = L := iUnion_congr himg
  obtain ⟨z0, hz0, hfim⟩ := hf
  obtain ⟨E0, hE0, hlim⟩ := hFL η' hηc hηt f hfd hfi ⟨z0, by rw [hUn]; exact hz0,
    by rw [hUn]; exact hfim⟩
  have hMc : ∀ (i : Fin n) (T : ℝ), IsCompact ((· + d.z i) '' insert 0 ((e i).η '' Iic (T : ℝ))) := by
    intro i T
    exact (isCompact_line (hT i).cont (hT i).zero _).image (continuous_add_const _)
  obtain ⟨E, hE, hgood⟩ := bank_core (z := d.z) (η := fun i => (e i).η)
    (c := fun i (T : ℚ) => Ray.front d.b.U (d.z i) (r.γ x i) T) (f := f) (z0 := z0)
    (fun i => (hT i).cont) (fun i => (hT i).zero) (fun i => (hT i).infty) hL hLc
    (fun i T => hfront i T) hMc
    (fun T W hW hWs hK A hA => by
      have hfit : d.cutsFit (γ := r.γ x) (fun j => (⟨j, .cut (T j), false⟩ : Request n)) := by
        intro j
        show Ray.live (around d.b.U (d.z j)) (r.γ x j) (T j)
        rw [haround j, hγ j]
        exact N29_1.live_sequence (hT j) _ _
      have hKeq : Schedule.union d.b.U d.z (r.γ x) (fun j => (⟨j, .cut (T j), false⟩ : Request n)) =
          ⋃ i, (· + d.z i) '' insert 0 ((e i).η '' Iic (T i : ℝ)) := by
        have h1 : ∀ j : Fin n, (⟨j, .cut (T j), false⟩ : Request n).seen d.b.U d.z (r.γ x) =
            (· + d.z j) '' insert 0 ((e j).η '' Iic (T j : ℝ)) := fun j => hfront j (T j)
        have hu : points d.b.U = univ := by rw [hU]; rfl
        unfold Schedule.union
        simp_rw [h1]
        rw [hu, univ_inter, (isCompact_iUnion fun i => hMc i (T i)).isClosed.closure_eq]
      have h := hacc n (fun j => (⟨j, .cut (T j), false⟩ : Request n)) hfit (fun j => ⟨T j, rfl⟩)
      rw [hKeq] at h
      exact h W (by rw [hU]; exact hW) hWs hK A hA)
    hfd hfi hfim hE0 (fun u hu => by
      obtain ⟨w, hw, -⟩ := hlim u hu
      exact ⟨w, hw⟩)
  refine ⟨E, hE, fun u hu => ?_⟩
  obtain ⟨i, T, g, R, hR, h1, h2, h3, h4, h5⟩ := hgood u hu
  obtain ⟨j, hj, hjf⟩ := hfull i
  subst hj
  refine ⟨j, T, by rw [hjf]; trivial, ?_⟩
  dsimp only
  set i := (r.s x j).label with hi
  have hclk : Ray.atClock (around d.b.U (d.z i)) (r.γ x i) T = ((e i).addIndex (k i)).absolute T := by
    rw [haround i, hγ i, N29_7.Cuts.atClock_sequence (hT i)]
  have htr : ∀ q : ℤ, ((((e i).addIndex (k i)).absolute (T:ℝ)).addIndex q).trace T = (e i).trace T :=
    fun q => trace_stop (((e i).addIndex (k i)).addIndex q) _
  refine ⟨?_, ?_, g, R, hR, h1, h2, h3, h4, fun y hy => ?_⟩
  · rw [haround i, hγ i]
    exact N29_1.live_sequence (hT i) _ _
  · rw [hclk]
    have h6 := hfresh i T
    have h7 : ∀ q : ℤ, ((((e i).addIndex (k i)).absolute (T:ℝ)).addIndex q).η =
        (e i).η ∘ min (T:ℝ) := fun _ => rfl
    unfold PlaneRay.freshTip
    rw [h7]
    have h8 : ((e i).η ∘ min (T:ℝ)) T = (e i).η T := by simp
    have h9 : ((e i).η ∘ min (T:ℝ)) '' Iio (T:ℝ) = (e i).η '' Iio (T:ℝ) :=
      image_congr fun s hs => by
        show (e i).η (min (T:ℝ) s) = (e i).η s
        rw [min_eq_right (le_of_lt (show s < T from hs))]
    rw [h8, h9]
    exact h6
  · rw [hclk, htr]
    exact h5 y hy

end IGBlueprint.Lib.G19

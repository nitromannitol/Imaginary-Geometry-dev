import IGBlueprint.Lib.N35_1Boundary
import IGBlueprint.Lib.N35_1BranchWindow
import IGBlueprint.Lib.N28_4FinNode
import IGBlueprint.Lib.N15_5HitTransfer
import IGBlueprint.Lib.N22_1FinExistsExit
import IGBlueprint.S27Arrival
import IGBlueprint.S27Common
import IGBlueprint.S28Returns

/-! Node 35.1: two outer branches agree far away.

An outer branch never leaves a region at positive distance from the circle, so it is the union
of its exit paths from windows of that region.  These are read from the field on one smaller
disk, where the field is compared with the whole-plane field.  There the branches are flow
lines of one angle, whose tails merge. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Metric
open scoped ENNReal NNReal Real Classical
namespace IGBlueprint.Lib.N35_1
open IGBlueprint IGBlueprint.Lib N21_2 N22_1 N25_2 N27_5 LQGMetric InteractingSLE.GFF
open IGBlueprint.Lib.N28_4Fin (sd plaw ray ln)

/-! ### Traces of stopped rays -/

private theorem trace_eq_image {e : PlaneRay} (hc : Continuous e.η)
    (h0 : Tendsto e.η atBot (𝓝 0)) (s : ℝ) :
    Continuous (fun t : ℝ => if t ≤ 0 then (0:ℂ) else e.η (s + Real.log t)) ∧
      (fun t : ℝ => if t ≤ 0 then (0:ℂ) else e.η (s + Real.log t)) '' unitInterval
        = e.trace s := by
  set g : ℝ → ℂ := fun t => if t ≤ 0 then 0 else e.η (s + Real.log t) with hg
  refine ⟨continuous_iff_continuousAt.2 fun t => ?_, ?_⟩
  · rcases lt_trichotomy t 0 with ht | rfl | ht
    · refine (continuousAt_const (y := (0:ℂ))).congr ?_
      filter_upwards [Iio_mem_nhds ht] with u hu
      rw [hg]; exact (if_pos (le_of_lt (mem_Iio.1 hu))).symm
    · refine Metric.continuousAt_iff.2 fun ε hε => ?_
      obtain ⟨T, hT⟩ := eventually_atBot.1 (Metric.tendsto_nhds.1 h0 ε hε)
      refine ⟨Real.exp (T - s), Real.exp_pos _, fun u hu => ?_⟩
      have e0 : g 0 = 0 := if_pos le_rfl
      rw [e0]
      by_cases hu0 : u ≤ 0
      · rw [show g u = 0 from if_pos hu0, dist_self]; exact hε
      · rw [show g u = e.η (s + Real.log u) from if_neg hu0]
        refine hT _ ?_
        have h1 : u < Real.exp (T - s) := by
          rw [Real.dist_eq, sub_zero] at hu
          exact (le_abs_self u).trans_lt hu
        have h2 := Real.log_lt_log (not_le.1 hu0) h1
        rw [Real.log_exp] at h2
        linarith
    · have h1 : ContinuousAt (fun u => e.η (s + Real.log u)) t :=
        hc.continuousAt.comp (continuousAt_const.add (Real.continuousAt_log ht.ne'))
      refine h1.congr ?_
      filter_upwards [Ioi_mem_nhds ht] with u hu
      rw [hg]; exact (if_neg (not_le.2 (mem_Ioi.1 hu))).symm
  · ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      by_cases ht0 : t ≤ 0
      · rw [show g t = 0 from if_pos ht0]; exact mem_insert _ _
      · rw [show g t = e.η (s + Real.log t) from if_neg ht0]
        refine mem_insert_of_mem _ ⟨_, ?_, rfl⟩
        have := Real.log_nonpos ht.1 ht.2
        exact mem_Iic.2 (by linarith)
    · rintro (rfl | ⟨u, hu, rfl⟩)
      · exact ⟨0, ⟨le_rfl, zero_le_one⟩, if_pos le_rfl⟩
      · have hu' : u ≤ s := hu
        refine ⟨Real.exp (u - s), ⟨(Real.exp_pos _).le, ?_⟩, ?_⟩
        · exact Real.exp_le_one_iff.2 (by linarith)
        · rw [show g (Real.exp (u-s)) = e.η (s + Real.log (Real.exp (u-s))) from
            if_neg (not_le.2 (Real.exp_pos _)), Real.log_exp]
          congr 1
          ring

private theorem isCompact_trace' {e : PlaneRay} (hc : Continuous e.η)
    (h0 : Tendsto e.η atBot (𝓝 0)) (s : ℝ) : IsCompact (e.trace s) := by
  obtain ⟨h1, h2⟩ := trace_eq_image hc h0 s
  rw [← h2]
  exact isCompact_Icc.image h1

private theorem finiteTrace_prefix {e : PlaneRay} (hc : Continuous e.η)
    (h0 : Tendsto e.η atBot (𝓝 0)) (s : ℝ) : (e.prefixTo s).finiteTrace = e.trace s := by
  obtain ⟨h1, h2⟩ := trace_eq_image hc h0 s
  set g : ℝ → ℂ := fun t => if t ≤ 0 then 0 else e.η (s + Real.log t) with hg
  have hq : Continuous (fun u : unitInterval => (pt (g u) : Sph)) :=
    OnePoint.continuous_coe.comp (h1.comp continuous_subtype_val)
  have he : e.prefixTo s = Curve.ofRaw ⟨_, hq⟩ := by
    unfold PlaneRay.prefixTo
    refine N17_2Chart.ofFun_eq fun u => ?_
    show pt (g u) = _
    simp only [hg]
    split <;> rfl
  have htr : (e.prefixTo s).trace = pt '' e.trace s := by
    rw [he, N4_7Dim.trace_ofRaw, ← h2, ← image_comp]
    exact (Set.image_eq_range (pt ∘ g) unitInterval).symm
  show pt ⁻¹' (e.prefixTo s).trace = _
  rw [htr]
  exact preimage_image_eq _ OnePoint.coe_injective

private theorem finiteTrace_exit {e : PlaneRay} (hc : Continuous e.η)
    (h0 : Tendsto e.η atBot (𝓝 0)) (V : Window) :
    (e.exitPath V).finiteTrace = e.trace (e.exitTime V) := finiteTrace_prefix hc h0 _

private theorem mem_trace_of_le {e : PlaneRay} {s t : ℝ} (h : s ≤ t) : e.η s ∈ e.trace t :=
  mem_insert_of_mem _ ⟨s, h, rfl⟩

/-- Levels of a consistent ray agree up to the exit of the lower one. -/
private theorem level_agree {E : Ray} {W : ℕ → Window} (hW0 : ∀ n, 0 ∈ points (W n))
    (hW : Monotone fun n => points (W n)) (hcons : Ray.consistent W E)
    (hc : ∀ n, Continuous (E n).η) (h0 : ∀ n, Tendsto (E n).η atBot (𝓝 0)) :
    ∀ n m, n ≤ m → ∀ t ≤ (E n).exitTime (W n), (E m).η t = (E n).η t := by
  have key : ∀ n, (E n).exitTime (W n) ≤ (E (n+1)).exitTime (W (n+1)) ∧
      ∀ t ≤ (E n).exitTime (W n), (E (n+1)).η t = (E n).η t := by
    intro n
    have hs := (hcons n).1
    have hs' := (hcons (n+1)).1
    have hsub : points (W n) ⊆ points (W (n+1)) := hW n.le_succ
    set σ := (E (n+1)).exitTime (W n) with hσ
    have hout : (E (n+1)).η ((E (n+1)).exitTime (W (n+1))) ∉ points (W n) :=
      fun h => hs'.1 (hsub h)
    obtain ⟨h1, h2⟩ := first_hit (hW0 n) (hc (n+1)) (h0 (n+1)) ⟨_, hout⟩
    rw [← hσ] at h1 h2
    have he : ∀ t, (E n).η t = (E (n+1)).η (min σ t) := fun t => by
      rw [← (hcons n).2]; rfl
    have hτ : (E n).exitTime (W n) = σ := by
      rcases lt_trichotomy ((E n).exitTime (W n)) σ with h | h | h
      · refine absurd ?_ hs.1
        rw [he, min_eq_right h.le]
        exact h2 _ h
      · exact h
      · refine absurd (hs.2.1 σ h) ?_
        rw [he, min_self]
        exact h1
    refine ⟨?_, fun t ht => ?_⟩
    · rw [hτ]
      exact le_of_not_gt fun h => hout (h2 _ h)
    · rw [he, min_eq_right (hτ ▸ ht)]
  intro n m hnm
  have : (E n).exitTime (W n) ≤ (E m).exitTime (W m) ∧
      ∀ t ≤ (E n).exitTime (W n), (E m).η t = (E n).η t := by
    induction m, hnm using Nat.le_induction with
    | base => exact ⟨le_rfl, fun _ _ => rfl⟩
    | succ m _ ih =>
      refine ⟨ih.1.trans (key m).1, fun t ht => ?_⟩
      rw [(key m).2 t (ht.trans ih.1), ih.2 t ht]
  exact this.2

/-- Exit paths from windows of `D` that stay in a closed part of `D` exhaust the ray. -/
private theorem exhaust {E : ℕ → PlaneRay} {T : ℕ → ℝ} {N : ℕ → ℕ} {V : ℕ → Window}
    {D : Window} {K : Set ℂ} (hD0 : 0 ∈ points D) (hK : IsClosed K) (hKD : K ⊆ points D)
    (hVm : Monotone fun k => points (V k)) (hVU : ⋃ k, points (V k) = points D)
    (hV0 : ∀ k, 0 ∈ points (V k))
    (hc : ∀ n, Continuous (E n).η) (h0 : ∀ n, Tendsto (E n).η atBot (𝓝 0))
    (hag : ∀ n m, n ≤ m → ∀ t ≤ T n, (E m).η t = (E n).η t)
    (hN : ∀ n, ∀ᶠ k in atTop, n ≤ N k)
    (hhit : ∀ k, ∃ t, (E (N k)).η t ∉ points (V k))
    (hfar : ∀ k, ∀ t ≤ (E (N k)).exitTime (V k), (E (N k)).η t ∈ K) :
    ∀ n, ∀ s ≤ T n, ∀ᶠ k in atTop, s < (E (N k)).exitTime (V k) ∧
      ∀ t ≤ s, (E (N k)).η t = (E n).η t := by
  have stepA : ∀ n, ∀ s ≤ T n, (∀ t ≤ s, (E n).η t ∈ points D) →
      ∀ᶠ k in atTop, s < (E (N k)).exitTime (V k) ∧ ∀ t ≤ s, (E (N k)).η t = (E n).η t := by
    intro n s hs hD
    have hsub : (E n).trace s ⊆ ⋃ k, points (V k) := by
      rw [hVU]
      rintro z (rfl | ⟨t, ht, rfl⟩)
      exacts [hD0, hD t ht]
    obtain ⟨k0, hk0⟩ := (isCompact_trace' (hc n) (h0 n) s).elim_directed_cover
      (fun k => points (V k)) (fun k => (V k).isOpen) hsub hVm.directed_le
    filter_upwards [hN n, eventually_ge_atTop k0] with k hk hk0'
    have hagk : ∀ t ≤ s, (E (N k)).η t = (E n).η t := fun t ht => hag n _ hk t (ht.trans hs)
    refine ⟨?_, hagk⟩
    obtain ⟨h1, -⟩ := first_hit (hV0 k) (hc (N k)) (h0 (N k)) (hhit k)
    refine lt_of_not_ge fun hle => h1 ?_
    rw [hagk _ hle]
    exact hVm hk0' (hk0 (mem_trace_of_le hle))
  have stepB : ∀ n, ∀ s ≤ T n, (E n).η s ∈ points D := by
    intro n s0 hs0
    by_contra hcon
    obtain ⟨h1, h2⟩ := first_hit hD0 (hc n) (h0 n) ⟨s0, hcon⟩
    set σ := (E n).exitTime D with hσ
    have hle : σ ≤ s0 := le_of_not_gt fun h => hcon (h2 s0 h)
    have hin : ∀ u < σ, (E n).η u ∈ K := by
      intro u hu
      have h := stepA n u (hu.le.trans (hle.trans hs0)) fun t ht => h2 t (ht.trans_lt hu)
      obtain ⟨k, hk, hag'⟩ := h.exists
      rw [← hag' u le_rfl]
      exact hfar k u hk.le
    have : (E n).η σ ∈ K := by
      have ht : Tendsto (E n).η (𝓝[<] σ) (𝓝 ((E n).η σ)) :=
        (hc n).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      exact hK.mem_of_tendsto ht (eventually_nhdsWithin_of_forall fun u hu => hin u hu)
    exact h1 (hKD this)
  intro n s hs
  exact stepA n s hs fun t ht => stepB n t (ht.trans hs)

/-! ### The property compared between the two fields -/

section Compare
variable (a : ℂ)

/-- All points of all paths are at least `r` from the centre. -/
private def Far (β : ℕ → Curve) (w : ℂ) (r : ℝ) : Prop :=
  ∀ k, ∀ u ∈ (β k).finiteTrace, r ≤ ‖u+w-a‖

private def qball (n l : ℕ) : Set ℂ :=
  ball (TopologicalSpace.denseSeq ℂ n) (1/((l:ℝ)+1))

/-- Far from the centre, each path of the first family is met, ball by ball, by one path of
the second. -/
private def Inc (β β' : ℕ → Curve) (w w' : ℂ) (ρ : ℕ) : Prop :=
  ∀ k, ∃ k', ∀ n l, qball n l ⊆ {v | (ρ:ℝ) < ‖v-a‖} →
    (∃ u ∈ (β k).finiteTrace, u+w ∈ qball n l) →
      ∃ u ∈ (β' k').finiteTrace, u+w' ∈ qball n l

private def Merged (β β' : ℕ → Curve) (w w' : ℂ) (r : ℝ) : Prop :=
  Far a β w r → Far a β' w' r → ∃ ρ : ℕ, Inc a β β' w w' ρ ∧ Inc a β' β w' w ρ

private theorem measurable_meets {α : Type} [MeasurableSpace α] {G : α → Curve}
    (hG : Measurable G) {O : Set ℂ} (hO : IsOpen O) :
    Measurable (fun x => ∃ u ∈ (G x).finiteTrace, u ∈ O) := by
  have h : MeasurableSet {x | ¬ Disjoint (G x).trace (pt '' O)} :=
    (N10_7.measurableSet_trace_meets (OnePoint.isOpenMap_coe O hO)).preimage hG
  have e : {x | ∃ u ∈ (G x).finiteTrace, u ∈ O} = {x | ¬ Disjoint (G x).trace (pt '' O)} := by
    ext x
    simp only [mem_setOf_eq, not_disjoint_iff]
    constructor
    · rintro ⟨u, hu, huO⟩
      exact ⟨pt u, hu, u, huO, rfl⟩
    · rintro ⟨_, ht, u, huO, rfl⟩
      exact ⟨u, ht, huO⟩
  rw [← measurableSet_setOf, e]
  exact h

private theorem measurableSet_merged {α : Type} [MeasurableSpace α] {β β' : α → ℕ → Curve}
    (hβ : ∀ k, Measurable fun x => β x k) (hβ' : ∀ k, Measurable fun x => β' x k)
    (w w' : ℂ) (r : ℝ) : MeasurableSet {x | Merged a (β x) (β' x) w w' r} := by
  have hfar : ∀ (γ : α → ℕ → Curve), (∀ k, Measurable fun x => γ x k) → ∀ v : ℂ,
      Measurable fun x => Far a (γ x) v r := by
    intro γ hγ v
    have e : (fun x => Far a (γ x) v r)
        = fun x => ∀ k, ¬ ∃ u ∈ (γ x k).finiteTrace, u ∈ {u | ‖u+v-a‖ < r} := by
      funext x
      refine propext (forall_congr' fun k => ?_)
      simp only [mem_setOf_eq, not_exists, not_and, not_lt]
    rw [e]
    refine Measurable.forall fun k => Measurable.not ?_
    exact measurable_meets (hγ k) (isOpen_lt
      (((continuous_id.add continuous_const).sub continuous_const).norm) continuous_const)
  have hm : ∀ (γ : α → ℕ → Curve), (∀ k, Measurable fun x => γ x k) → ∀ (v : ℂ) (k n l : ℕ),
      Measurable fun x => ∃ u ∈ (γ x k).finiteTrace, u+v ∈ qball n l := by
    intro γ hγ v k n l
    exact measurable_meets (hγ k) (O := (fun u => u+v) ⁻¹' qball n l)
      (isOpen_ball.preimage (continuous_id.add continuous_const))
  have hinc : ∀ (γ γ' : α → ℕ → Curve), (∀ k, Measurable fun x => γ x k) →
      (∀ k, Measurable fun x => γ' x k) → ∀ (v v' : ℂ) (ρ : ℕ),
      Measurable fun x => Inc a (γ x) (γ' x) v v' ρ := by
    intro γ γ' hγ hγ' v v' ρ
    refine Measurable.forall fun k => Measurable.exists fun k' => Measurable.forall fun n =>
      Measurable.forall fun l => ?_
    exact measurable_const.imp ((hm γ hγ v k n l).imp (hm γ' hγ' v' k' n l))
  rw [measurableSet_setOf]
  refine (hfar β hβ w).imp ((hfar β' hβ' w').imp (Measurable.exists fun ρ => ?_))
  exact (hinc β β' hβ hβ' w w' ρ).and (hinc β' β hβ' hβ w' w ρ)

private theorem exists_qball {O : Set ℂ} (hO : IsOpen O) {v : ℂ} (hv : v ∈ O) :
    ∃ n l, v ∈ qball n l ∧ qball n l ⊆ O := by
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 hO v hv
  obtain ⟨l, hl⟩ := exists_nat_one_div_lt (half_pos hε)
  have hpos : (0:ℝ) < 1/((l:ℝ)+1) := by positivity
  obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq ℂ).exists_dist_lt v hpos
  refine ⟨n, l, mem_ball.2 hn, fun y hy => hsub (mem_ball.2 ?_)⟩
  have h1 := mem_ball.1 hy
  calc dist y v ≤ dist y (TopologicalSpace.denseSeq ℂ n)
        + dist (TopologicalSpace.denseSeq ℂ n) v := dist_triangle _ _ _
    _ < ε := by
      rw [dist_comm (TopologicalSpace.denseSeq ℂ n) v]
      linarith

/-- The ball-by-ball inclusion is an inclusion, since traces are closed. -/
private theorem mem_of_inc {β β' : ℕ → Curve} {w w' : ℂ} {ρ : ℕ} (h : Inc a β β' w w' ρ)
    (k : ℕ) : ∃ k', ∀ u ∈ (β k).finiteTrace, (ρ:ℝ) < ‖u+w-a‖ →
      u + w - w' ∈ (β' k').finiteTrace := by
  obtain ⟨k', hk'⟩ := h k
  refine ⟨k', fun u hu hρ => ?_⟩
  by_contra hcon
  have hF : IsClosed (β' k').finiteTrace := by
    have hc : IsCompact (β' k').trace :=
      isCompact_Icc.image_of_continuousOn (N1_2.continuousOn_run _)
    exact hc.isClosed.preimage OnePoint.continuous_coe
  set O : Set ℂ := {v | (ρ:ℝ) < ‖v-a‖} ∩ (fun v => v - w') ⁻¹' (β' k').finiteTraceᶜ with hOd
  have hO : IsOpen O :=
    (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).inter
      (hF.isOpen_compl.preimage (continuous_id.sub continuous_const))
  obtain ⟨n, l, hv, hsub⟩ := exists_qball hO (v := u+w) ⟨hρ, hcon⟩
  obtain ⟨u', hu', hb⟩ := hk' n l (fun y hy => (hsub hy).1) ⟨u, hu, hv⟩
  have := (hsub hb).2
  rw [mem_preimage, add_sub_cancel_right] at this
  exact this hu'

end Compare

/-! ### The plane -/

/-- The inversion keeps the law of the whole-plane field. -/
private theorem law_inverted (p : Seed) (hp : p.good) :
    AEMeasurable (invertedField p) (wpField p.r) ∧
      (wpField p.r).map (invertedField p) = wpField p.r := by
  have hr : 0 < p.r := N21_2.seed_r_pos hp
  have hne : (points deletedPlane).Nonempty := ⟨1, by rw [points_deletedPlane]; simp⟩
  have htop : (points (⊤ : IGBlueprint.Window)).Nonempty := ⟨0, trivial⟩
  obtain ⟨φd, hφd⟩ := Lib.N30_2BoundaryHilbertSchmidt.exists_unit_anchor hne
  obtain ⟨R, hR, hback, hchar⟩ := N34_2.Restore p hp
  obtain ⟨hY, hlaw⟩ := inversion_law hr (p.σ*π)
  set Y : WPField p.r → ModField deletedPlane p.r := fun h => reduceField p.r
    (pullAdd deletedPlane (fun z => z⁻¹) (fun _ => p.σ*π) (-h.rep)) with hYd
  have hpart : Measurable (fun h : WPField p.r => h.part deletedPlane) :=
    measurable_mod_part hr le_top htop
  have hrep : Measurable (fun y : ModField deletedPlane p.r => y.rep) :=
    Lib.N29_1.measurable_rep_window (U := deletedPlane) hne hr
  have hS : MeasurableSet {y : ModField deletedPlane p.r | (R y).part deletedPlane = y} := by
    have e : {y : ModField deletedPlane p.r | (R y).part deletedPlane = y}
        = {y | ((R y).part deletedPlane).rep = y.rep} := by
      ext y
      refine ⟨fun h => ?_, fun h => ?_⟩
      · simp only [mem_setOf_eq] at h ⊢
        rw [h]
      · have h' := congrArg (reduceField p.r) h
        rwa [(Lib.N21_2.rep_spec_window hr hφd _).1,
          (Lib.N21_2.rep_spec_window hr hφd _).1] at h'
    rw [e]
    exact N26_1.measurableSet_fld_eq (hrep.comp (hpart.comp hR)) hrep
  have hS' : ∀ᵐ y ∂(wpField p.r).map Y, (R y).part deletedPlane = y := by
    rw [hlaw, ae_map_iff hpart.aemeasurable hS]
    filter_upwards [hback] with h hh
    rw [hh]
  have hmap : (wpField p.r).map (fun h => R (Y h)) = wpField p.r := by
    rw [show (fun h => R (Y h)) = R ∘ Y from rfl, ← Measure.map_map hR hY, hlaw,
      Measure.map_map hR hpart]
    have : (R ∘ fun h : WPField p.r => h.part deletedPlane) =ᵐ[wpField p.r] id := hback
    rw [Measure.map_congr this, Measure.map_id]
  have hreg : ∀ᵐ h ∂wpField p.r, NegSobolev (1/8) (R (Y h)).rep := by
    have h := N34_2.WholeRegular p hp
    rw [← hmap] at h
    exact ae_of_ae_map (hR.comp hY).aemeasurable h
  have heq : invertedField p =ᵐ[wpField p.r] fun h => R (Y h) := by
    filter_upwards [hreg, ae_of_ae_map hY.aemeasurable hS'] with h hh hs
    exact hchar h (R (Y h)) hh hs
  exact ⟨(hR.comp hY).aemeasurable.congr heq.symm, (Measure.map_congr heq).trans hmap⟩

private theorem plane_setup (zz : ℕ → ℂ) :
    ∃ (Y : ℕ → PlaneField → Ray) (D : PlaneField → WPField (ordinaryInversion 2).r)
      (F : PlaneField → PlaneField),
      IsProbabilityMeasure (plaw (sd 2)) ∧
      (∀ i, RaySample (.plane (period 2)) (Seed.flow 2 0 0) (plaw (sd 2)) (zz i) (π/2) id
        (Y i)) ∧
      AEMeasurable D (plaw (sd 2)) ∧
      (plaw (sd 2)).map D = wpField (ordinaryInversion 2).r ∧
      (∀ x, reduceField (ordinaryInversion 2).r (F x)
        = reduceField (ordinaryInversion 2).r x) ∧
      ∀ᵐ x ∂plaw (sd 2),
        reduceField (ordinaryInversion 2).r (restrictField deletedPlane (D x).rep)
          = reduceField (ordinaryInversion 2).r (pullAdd deletedPlane (fun z => z⁻¹)
              (fun _ => (ordinaryInversion 2).σ*π) (-(F x))) ∧
        ∃ e : ℕ → PlaneRay, (∀ i, N28_4Fin.Nice (e i) ∧
            ∃ j : ℤ, Y i x = ((e i).addIndex j).sequence) ∧
          ∀ i i', N28_4Fin.Mrg (N28_4Fin.pos (e i) (zz i)) (N28_4Fin.pos (e i') (zz i')) := by
  have hk2 : flowing 2 := (N34_3.Parameters 2 (by norm_num) le_rfl).1
  have hper : (Seed.flow 2 0 0).r = period 2 := (N34_3.Parameters 2 (by norm_num) le_rfl).2.2.1
  have hgood : (sd 2).good := N28_4Fin.good hk2
  have hrs : 0 < (sd 2).r := N21_2.seed_r_pos hgood
  have hp : (ordinaryInversion 2).good := good_inversion
  have hpr : (ordinaryInversion 2).r = (sd 2).r := inversion_r
  set p := ordinaryInversion 2 with hpd
  set P : Measure PlaneField := plaw (sd 2) with hP
  have hP' : P = (Background.plane (period 2)).law := by rw [hP, ← hper]
  have hlaw : P = (wpField (sd 2).r).map ModField.rep := N28_3.plane_background_law hgood
  haveI : IsProbabilityMeasure (wpField (sd 2).r) := (N21_2.wpField_isWP (sd 2) hgood).1
  haveI : IsProbabilityMeasure P := by
    rw [hlaw]
    exact (Measure.isProbabilityMeasure_map_iff (N21_2.measurable_rep hrs).aemeasurable).2
      inferInstance
  have hh : HasLawOn P (id : PlaneField → PlaneField) (Background.plane (period 2)).law :=
    ⟨measurable_id.aemeasurable, Measure.map_id.trans hP'⟩
  obtain ⟨Fv, hFv⟩ := N29_1.exists_planeVersion_of_good hgood (by
    change (2 : ℝ) < 4
    norm_num)
  have hsample : ∀ (w : ℂ) (θ : ℝ), ∃ Y : PlaneField → Ray,
      RaySample (.plane (period 2)) (sd 2) P w θ id Y := by
    intro w θ
    have h1 := N34_3.exists_sample_at hgood (P := P) (h := id) (by rw [hper]; exact hh) hFv w θ
    rwa [hper] at h1
  choose Y hY using fun i => hsample (zz i) (π/2)
  set F : PlaneField → PlaneField := fun x => (reduceField p.r x).rep with hF
  set D : PlaneField → WPField p.r := fun x => invertedField p (reduceField p.r x) with hD
  have hFx : ∀ x, reduceField p.r (F x) = reduceField p.r x := fun x =>
    reduce_rep (N21_2.seed_r_pos hp) _
  have hred : Measurable (reduceField (U := (⊤ : IGBlueprint.Window)) p.r) := fun _ h => h
  have hlawr : P.map (reduceField p.r) = wpField p.r := by
    rw [hlaw, hpr, Measure.map_map (show Measurable (reduceField (U := ⊤) (sd 2).r) from
      fun _ h => h) (N21_2.measurable_rep hrs)]
    have : (reduceField (U := ⊤) (sd 2).r ∘ ModField.rep) = id := funext (reduce_rep hrs)
    rw [this, Measure.map_id]
  obtain ⟨hIm, hImap⟩ := law_inverted p hp
  rw [← hlawr] at hIm
  have hDm : AEMeasurable D P := hIm.comp_measurable hred
  have hDmap : P.map D = wpField p.r := by
    have h := AEMeasurable.map_map_of_aemeasurable hIm hred.aemeasurable
    rw [hlawr, hImap] at h
    exact h.symm
  have hinv : ∀ᵐ x ∂P, reduceField p.r (restrictField deletedPlane (D x).rep)
      = reduceField p.r (pullAdd deletedPlane (fun z => z⁻¹) (fun _ => p.σ*π) (-(F x))) := by
    have h := ae_inverted p hp
    rw [← hlawr] at h
    filter_upwards [ae_of_ae_map hred.aemeasurable h] with x hx
    exact hx
  -- the rays of the branches and their merging
  have h1 : N28_4Fin.Frozen27_1 := @IGBlueprint.n27_1
  have h27 : N28_4Fin.Frozen27_5 := @IGBlueprint.n27_5
  have h28 : N28_4Fin.Frozen28_2 := @IGBlueprint.n28_2
  have hG : PlaneGraph (sd 2) := (N28_4Fin.graph28_3 h27 h28 hk2).1
  have hsr : ∀ i, ∀ᵐ x ∂P, ∃ j : ℤ,
      Y i x = ((ray Fv (π/2) (zz i) x).addIndex j).sequence := by
    intro i
    have hs : RaySample (.plane (sd 2).r) (sd 2) P (zz i) (π/2) id (Y i) := by
      rw [hper]; exact hY i
    exact N28_4Fin.sample_ray hk2 hFv (h := id) ⟨measurable_id.aemeasurable, Measure.map_id⟩ hs
  refine ⟨Y, D, F, inferInstance, hY, hDm, hDmap, hFx, ?_⟩
  filter_upwards [hinv, ae_all_iff.2 hsr,
    ae_all_iff.2 fun i => N28_4Fin.ae_ray hk2 hFv (π/2) (zz i),
    ae_all_iff.2 fun i => ae_all_iff.2 fun i' =>
      N28_4Fin.ae_mrg h1 h27 h28 hk2 hG hFv (π/2) (zz i) (zz i')] with x hx hs hn hm
  exact ⟨hx, fun i => ray Fv (π/2) (zz i) x, fun i => ⟨hn i, hs i⟩, hm⟩

/-! ### Far inclusion on the plane -/

private theorem finiteTrace_dilation {R : ℝ} (hR : R ≠ 0) (c : Curve) :
    (c.map (dilation R)).finiteTrace = (fun u => (R:ℂ)*u) '' c.finiteTrace := by
  ext v
  change pt v ∈ (c.map (dilation R)).trace ↔ _
  rw [N30_2Trace.trace_map _ (N61_1.continuous_dilation hR)]
  constructor
  · rintro ⟨q, hq, hqv⟩
    induction q using OnePoint.rec with
    | infty => exact absurd hqv (OnePoint.infty_ne_coe v)
    | coe u => exact ⟨u, hq, OnePoint.coe_injective hqv⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨pt u, hu, rfl⟩

/-- Two plane paths whose tails merge give the far inclusion. -/
private theorem plane_inc {a : ℂ} {R : ℝ} (hR : 0 < R) {e e' : PlaneRay}
    (hc : Continuous e.η) (h0 : Tendsto e.η atBot (𝓝 0))
    (hc' : Continuous e'.η) (h0' : Tendsto e'.η atBot (𝓝 0))
    {w w' z z' : ℂ} (hz : w - a = R*z) (hz' : w' - a = R*z')
    (hm : N28_4Fin.Mrg (N28_4Fin.pos e z) (N28_4Fin.pos e' z'))
    {β β' : ℕ → Curve} {τ τ' : ℕ → ℝ}
    (hβ : ∀ k, (β k).finiteTrace = (fun u => (R:ℂ)*u) '' e.trace (τ k))
    (hβ' : ∀ k, (β' k).finiteTrace = (fun u => (R:ℂ)*u) '' e'.trace (τ' k))
    (hτ' : ∀ s, ∀ᶠ k in atTop, s < τ' k) :
    ∃ ρ0 : ℝ, ∀ ρ : ℕ, ρ0 ≤ ρ → Inc a β β' w w' ρ := by
  obtain ⟨s, t, E, hE⟩ := hm
  obtain ⟨B, hB⟩ := (isCompact_trace' hc h0 s).isBounded.exists_norm_le
  refine ⟨R*(B + ‖z‖), fun ρ hρ k => ?_⟩
  set M : ℝ := (E ⟨max (τ k) s, mem_Ici.2 (le_max_right _ _)⟩ : ℝ) with hM
  obtain ⟨k', hk'⟩ := (hτ' M).exists
  refine ⟨k', fun n l hsub ⟨u, hu, hub⟩ => ?_⟩
  have hfar := hsub hub
  rw [mem_setOf_eq] at hfar
  refine ⟨u + w - w', ?_, by rwa [sub_add_cancel]⟩
  rw [hβ] at hu
  obtain ⟨q, hq, rfl⟩ := hu
  have hnorm : ‖(R:ℂ)*q + w - a‖ = R*‖q + z‖ := by
    rw [add_sub_assoc, hz, ← mul_add, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le]
  rw [hnorm] at hfar
  have hbig : B + ‖z‖ < ‖q + z‖ := lt_of_mul_lt_mul_left (hρ.trans_lt hfar) hR.le
  have h0B : 0 ≤ B := (norm_nonneg _).trans (hB 0 (mem_insert _ _))
  rcases hq with rfl | ⟨r, hr, rfl⟩
  · rw [zero_add] at hbig
    linarith
  have hsr : s < r := by
    refine lt_of_not_ge fun h => ?_
    have h1 := hB _ (mem_trace_of_le (e := e) h)
    have h2 := norm_add_le (e.η r) z
    linarith
  set r' : Ici s := ⟨r, mem_Ici.2 hsr.le⟩ with hr'
  have hmono : (E r' : ℝ) ≤ M := by
    have : r' ≤ ⟨max (τ k) s, mem_Ici.2 (le_max_right _ _)⟩ :=
      Subtype.mk_le_mk.2 (le_trans hr (le_max_left _ _))
    exact E.monotone this
  have heq : e'.η (E r') + z' = e.η r + z := hE r'
  rw [hβ']
  refine ⟨e'.η (E r'), mem_trace_of_le (hmono.trans hk'.le), ?_⟩
  have hw : w = a + R*z := by rw [← hz]; ring
  have hw' : w' = a + R*z' := by rw [← hz']; ring
  rw [hw, hw']
  linear_combination (R:ℂ) * heq

/-! ### Exit paths of small windows and of the levels -/

private theorem cover {E : Ray} {W V : ℕ → Window} {D : Window} {N : ℕ → ℕ} {K : Set ℂ}
    (hD0 : 0 ∈ points D) (hK : IsClosed K) (hKD : K ⊆ points D)
    (hex : Exhausts D V) (hW0 : ∀ n, 0 ∈ points (W n))
    (hW : Monotone fun n => points (W n)) (hcons : Ray.consistent W E)
    (hc : ∀ n, Continuous (E n).η) (h0 : ∀ n, Tendsto (E n).η atBot (𝓝 0))
    (hN : ∀ k, k ≤ N k ∧ points (V k) ⊆ points (W (N k)))
    (hfar : ∀ k, ∀ u ∈ ((E (N k)).exitPath (V k)).finiteTrace, u ∈ K) :
    (∀ k, ((E (N k)).exitPath (V k)).finiteTrace
        ⊆ ((E (N k)).exitPath (W (N k))).finiteTrace) ∧
      ∀ n, ∀ u ∈ ((E n).exitPath (W n)).finiteTrace,
        ∀ᶠ k in atTop, u ∈ ((E (N k)).exitPath (V k)).finiteTrace := by
  have hV0 : ∀ k, 0 ∈ points (V k) := fun k => (hex.1 k).1.1
  have hVm : Monotone fun k => points (V k) :=
    monotone_nat_of_le_succ fun k => subset_closure.trans (hex.1 k).2.2
  have hhit : ∀ k, ∃ t, (E (N k)).η t ∉ points (V k) := fun k =>
    ⟨_, fun h => (hcons (N k)).1.1 ((hN k).2 h)⟩
  have hfin : ∀ (e : ℕ) (X : Window), ((E e).exitPath X).finiteTrace
      = (E e).trace ((E e).exitTime X) := fun e X => finiteTrace_exit (hc e) (h0 e) X
  refine ⟨fun k => ?_, fun n u hu => ?_⟩
  · have hle : (E (N k)).exitTime (V k) ≤ (E (N k)).exitTime (W (N k)) := by
      obtain ⟨-, h2⟩ := first_hit (hV0 k) (hc (N k)) (h0 (N k)) (hhit k)
      exact le_of_not_gt fun h => (hcons (N k)).1.1 ((hN k).2 (h2 _ h))
    rw [hfin, hfin]
    exact insert_subset_insert (image_mono (Iic_subset_Iic.2 hle))
  · rw [hfin] at hu
    rcases hu with rfl | ⟨s, hs, rfl⟩
    · refine Eventually.of_forall fun k => ?_
      rw [hfin]
      exact mem_insert _ _
    have hex' := exhaust (E := E) (T := fun n => (E n).exitTime (W n)) (N := N) (V := V)
      (D := D) (K := K) hD0 hK hKD hVm hex.2 hV0 hc h0
      (level_agree hW0 hW hcons hc h0)
      (fun n => by
        filter_upwards [eventually_ge_atTop n] with k hk
        exact hk.trans (hN k).1)
      hhit
      (fun k t ht => hfar k _ (by rw [hfin]; exact mem_trace_of_le ht))
      n s hs
    filter_upwards [hex'] with k hk
    rw [hfin, ← hk.2 s le_rfl]
    exact mem_trace_of_le hk.1.le

private theorem hit_bdd {e : PlaneRay} (h : N28_4Fin.Nice e) {X : Set ℂ}
    (hX : Bornology.IsBounded X) : ∃ t, e.η t ∉ X := by
  obtain ⟨t, ht⟩ := (h.top.eventually (show Xᶜ ∈ Bornology.cobounded ℂ from
    Bornology.isBounded_def.1 hX)).exists
  exact ⟨t, ht⟩

private theorem bdd_shrink {R : ℝ} (hR : 0 < R) {V : Window}
    (hV : IsCompact (closure (points V))) : Bornology.IsBounded (points (shrink R V)) := by
  obtain ⟨C0, hC0⟩ := hV.isBounded.exists_norm_le
  refine (Metric.isBounded_closedBall (x := (0:ℂ)) (r := C0/R)).subset fun u hu => ?_
  rw [points_shrink] at hu
  rw [mem_closedBall_zero_iff, le_div_iff₀ hR]
  have h' := hC0 _ (subset_closure hu)
  rwa [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le, mul_comm] at h'

/-! ### The theorem -/

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {θ m : ℝ} {a : ℂ} {R : ℝ}
  {z w : ℕ → ℂ} {A B : View351 a R Ω}

/-- **Two outer branches agree far away** (IG 16756–66). -/
theorem merge351 (d : Pair351 P m θ z w A B) (C : View351 a R Ω) (hC : Law351 P m θ z w C) :
    ∀ᵐ x ∂P, ∀ i j, Outer351 a R (C.sample.additional w x) i →
      Outer351 a R (C.sample.additional w x) j →
      ∃ ρ : ℝ, ∀ v : ℂ, ρ < ‖v-a‖ →
        (v ∈ branch351 (C.sample.additional w x i) ↔
          v ∈ branch351 (C.sample.additional w x j)) := by
  have hR : 0 < R := d.radius
  have hR' : (R:ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have hv := hC.1
  have hlaw := hC.2.1
  set c0 := shift351 θ - m with hc0
  set p := ordinaryInversion 2 with hpd
  have hp : p.good := good_inversion
  have hflow : (Seed.flow 2 0 0).good := PlaneTurn.flow_good (by norm_num [flowing])
  have hpr : p.r = (Seed.flow 2 0 0).r := inversion_r
  have hσ : p.σ = -(Seed.flow 2 0 0).σ := inversion_sigma
  have hn := n22_1 p dWin (fun _ => c0) hp (properData_disk c0)
  have hex := exhausts_disk
  have hmax : Maximal p dWin (fun _ => c0) (exhauster dWin) (maximal p dWin (fun _ => c0)) :=
    Classical.epsilon_spec (hn.2.2.1 _ hex).exists
  obtain ⟨-, -, hlevel⟩ := hmax
  have hpres : ∀ M, ExitPrescription p (fun _ => c0) (exhauster dWin M)
      (exitJoint p (fun _ => c0) (exhauster dWin M) dWin) :=
    fun M => Classical.epsilon_spec (hn.1 _ (hex.1 M).1).1.exists
  -- the windows at the seeds
  set U : ℕ → Window := fun i => around (ext351 a R) (w i) with hUd
  obtain ⟨hGr, htop, hcon, hharm⟩ := hv.1
  have hwi : ∀ i, w i ∈ points (ext351 a R) := fun i => (hv.2.2.2.2.2.2.2 i).1
  have hpe : points (ext351 a R) = {v : ℂ | R < ‖v - a‖} :=
    (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).interior_eq
  have hext : ∀ v : ℂ, R < ‖v - a‖ → v ∈ points (ext351 a R) := fun v hv => by
    rw [hpe]; exact hv
  have hptU : ∀ i u, u ∈ points (U i) ↔ R < ‖u + w i - a‖ := by
    intro i u
    have h : points (win {u | u + w i ∈ points (ext351 a R)})
        = {u | u + w i ∈ points (ext351 a R)} :=
      ((ext351 a R).isOpen.preimage (continuous_id.add continuous_const)).interior_eq
    simp only [hUd, around]
    rw [if_neg htop, h, mem_setOf_eq, hpe]
    rfl
  set mm : ℕ → ℂ → ℝ := fun _ _ => m + θ * (Seed.flow 2 0 0).σ with hmm
  have hpdU : ∀ i, properData (U i) (mm i) := by
    intro i
    have hb : (Background.proper (ext351 a R) (fun _ => m)).valid :=
      Or.inl ⟨hGr, htop, hharm, rfl⟩
    exact N25_1.properData_around hb hcon htop (hwi i) (θ * (Seed.flow 2 0 0).σ)
  have hexU : ∀ i, Exhausts (U i) (exhauster (U i)) := fun i =>
    exhausts_of (hpdU i).2.1 (hpdU i).2.2.1
  set W : ℕ → ℕ → Window := fun i n => exhauster (U i) n with hWd
  have hWm : ∀ i, Monotone fun n => points (W i n) := fun i =>
    monotone_nat_of_le_succ fun n => subset_closure.trans ((hexU i).1 n).2.2
  have hW0 : ∀ i n, 0 ∈ points (W i n) := fun i n => ((hexU i).1 n).1.1
  have hmaxU : ∀ i, Maximal (Seed.flow 2 0 0) (U i) (mm i) (W i)
      (maximal (Seed.flow 2 0 0) (U i) (mm i)) := fun i =>
    Classical.epsilon_spec
      ((n22_1 (Seed.flow 2 0 0) (U i) (mm i) hflow (hpdU i)).2.2.1 _ (hexU i)).exists
  -- the law of a branch of the sample
  have hsl : ∀ i, HasLawOn P (fun x => (C.sample.extra x i, moveField (U i) (w i)
        (θ * (Seed.flow 2 0 0).σ) (C.sample.field x)))
      (maximal (Seed.flow 2 0 0) (U i) (mm i)) := by
    intro i
    have hray := hv.2.2.2.2.2.2.2 i
    have hl := hray.2.2
    dsimp only at hl
    rw [ite_eq_right (c := (Background.proper (ext351 a R) (fun _ => m)).U = ⊤) htop] at hl
    exact hl
  have hsample : ∀ i, ∀ᵐ x ∂P, Ray.consistent (W i) (C.sample.extra x i) ∧
      ∀ n, Continuous (C.sample.extra x i n).η ∧
        Tendsto (C.sample.extra x i n).η atBot (𝓝 0) := by
    intro i
    have hni := n22_1 (Seed.flow 2 0 0) (U i) (mm i) hflow (hpdU i)
    obtain ⟨-, hcons, hlev⟩ := hmaxU i
    have hreg : ∀ n, ∀ᵐ y ∂maximal (Seed.flow 2 0 0) (U i) (mm i),
        Continuous (y.1 n).η ∧ Tendsto (y.1 n).η atBot (𝓝 0) := by
      intro n
      have hpn : ExitPrescription (Seed.flow 2 0 0) (mm i) (W i n)
          (exitJoint (Seed.flow 2 0 0) (mm i) (W i n) (U i)) :=
        Classical.epsilon_spec (hni.1 _ ((hexU i).1 n).1).1.exists
      have h : ∀ᵐ q ∂exitJoint (Seed.flow 2 0 0) (mm i) (W i n) (U i),
          Continuous q.1.η ∧ Tendsto q.1.η atBot (𝓝 0) := by
        filter_upwards [hpn.2.1, N22_1.exit_continuous hpn] with q h2 h3
        exact ⟨h3.1.2, h2.2.1.1.1⟩
      rw [← (hlev n).2] at h
      exact ae_of_ae_map (hlev n).1 h
    have hall : ∀ᵐ y ∂maximal (Seed.flow 2 0 0) (U i) (mm i),
        Ray.consistent (W i) y.1 ∧
          ∀ n, Continuous (y.1 n).η ∧ Tendsto (y.1 n).η atBot (𝓝 0) := by
      filter_upwards [hcons, ae_all_iff.2 hreg] with y h1 h2
      exact ⟨h1, h2⟩
    rw [← (hsl i).2] at hall
    exact ae_of_ae_map (hsl i).1 hall
  -- the plane
  set zz : ℕ → ℂ := fun i => (w i - a)/R with hzz
  obtain ⟨Y, Dd, F, hPl, hY, hDm, hDmap, hFx, hpl⟩ := plane_setup zz
  have hz : ∀ i, w i - a = R * zz i := fun i => by
    simp only [hzz]; field_simp
  set cc := shift351 θ + θ * (Seed.flow 2 0 0).σ with hcc
  -- one distance from the circle
  have key : ∀ q : ℕ, ∀ᵐ x ∂P, ∀ i j,
      (∀ n, ∀ u ∈ ((C.sample.extra x i n).exitPath (W i n)).finiteTrace,
        R + 1/((q:ℝ)+1) ≤ ‖u + w i - a‖) →
      (∀ n, ∀ u ∈ ((C.sample.extra x j n).exitPath (W j n)).finiteTrace,
        R + 1/((q:ℝ)+1) ≤ ‖u + w j - a‖) →
      ∃ ρ : ℝ, ∀ v : ℂ, ρ < ‖v-a‖ →
        ((∃ n, v - w i ∈ ((C.sample.extra x i n).exitPath (W i n)).finiteTrace) ↔
          ∃ n, v - w j ∈ ((C.sample.extra x j n).exitPath (W j n)).finiteTrace) := by
    intro q
    set δ : ℝ := 1/((q:ℝ)+1) with hδd
    have hδ : 0 < δ := by positivity
    set r1 := R + δ/2 with hr1
    have hr10 : 0 < r1 := by positivity
    have hRr : R < r1 := by rw [hr1]; linarith
    set D : ℕ → Window := fun i => win (closedBall (a - w i) r1)ᶜ with hDd
    have hptD : ∀ i u, u ∈ points (D i) ↔ r1 < ‖u + w i - a‖ := by
      intro i u
      have h : points (D i) = (closedBall (a - w i) r1)ᶜ :=
        isClosed_closedBall.isOpen_compl.interior_eq
      rw [h, mem_compl_iff, mem_closedBall, dist_eq_norm, not_le,
        show u - (a - w i) = u + w i - a by ring]
    have hDU : ∀ i, points (D i) ⊆ points (U i) := fun i u hu =>
      (hptU i u).2 (hRr.trans ((hptD i u).1 hu))
    set V : ℕ → ℕ → Window := fun i k => exhauster (D i) k with hVd
    set cond : ℕ → Prop := fun i => R + δ ≤ ‖w i - a‖ with hcd
    have hD0 : ∀ i, cond i → 0 ∈ points (D i) := by
      intro i hi
      rw [hptD, zero_add]
      exact lt_of_lt_of_le (by rw [hr1]; linarith) hi
    have hexD : ∀ i, cond i → Exhausts (D i) (V i) := by
      intro i hi
      have h : points (D i) = (closedBall (a - w i) r1)ᶜ :=
        isClosed_closedBall.isOpen_compl.interior_eq
      refine exhausts_of ?_ (hD0 i hi)
      rw [h]
      exact N15_5.isConnected_compl_closedBall_complex _ hr10.le
    have hVD : ∀ i, cond i → ∀ k, IsCompact (closure (points (V i k))) ∧
        closure (points (V i k)) ⊆ points (D i) := fun i hi k => ((hexD i hi).1 k).1.2.2
    have hVU : ∀ i, cond i → ∀ k, exitWindow (V i k) (U i) := fun i hi k =>
      ⟨((hexD i hi).1 k).1.1, ((hexD i hi).1 k).1.2.1, (hVD i hi k).1,
        (hVD i hi k).2.trans (hDU i)⟩
    -- one window of the disk for all small windows
    obtain ⟨M, hM⟩ : ∃ M, closedBall (0:ℂ) (R/r1) ⊆ points (exhauster dWin M) := by
      have hsub : closedBall (0:ℂ) (R/r1) ⊆ ⋃ M, points (exhauster dWin M) := by
        rw [hex.2, points_dWin_ball]
        exact closedBall_subset_ball ((div_lt_one hr10).2 hRr)
      have hmono : Monotone (fun M => points (exhauster dWin M)) :=
        monotone_nat_of_le_succ fun M => subset_closure.trans (hex.1 M).2.2
      exact (isCompact_closedBall (0:ℂ) (R/r1)).elim_directed_cover
        (fun M => points (exhauster dWin M)) (fun M => (exhauster dWin M).isOpen) hsub
        hmono.directed_le
    obtain ⟨Aw, hAd, hAV, htr⟩ := disk_of_plane p hp dWin (exhauster dWin M) (fun _ => c0)
      (properData_disk c0) (hex.1 M).1
    have hOA : ∀ i, cond i → ∀ k,
        MapsTo (toDisk a R (w i)) (points (V i k)) (points Aw) := by
      intro i hi k u hu
      have h1 : r1 < ‖u + w i - a‖ := (hptD i u).1 ((hVD i hi k).2 (subset_closure hu))
      refine hAV (subset_closure (hM ?_))
      rw [mem_closedBall_zero_iff]
      unfold toDisk
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le]
      exact div_le_div_of_nonneg_left hR.le hr10 h1.le
    have hO : ∀ i, cond i → ∀ k, ∀ u ∈ points (V i k), R < ‖u + w i - a‖ := fun i hi k u hu =>
      hRr.trans ((hptD i u).1 ((hVD i hi k).2 (subset_closure hu)))
    have hdf := fun i (hi : cond i) k => toDisk_facts (a := a) (w := w i) hR (hO i hi k)
    -- the branch as a function of the field on the disk
    have side : ∀ i, cond i → ∃ (β : ℕ → Fld Aw → Curve) (N : ℕ → ℕ),
        (∀ k, Measurable (β k)) ∧
        (∀ k, k ≤ N k ∧ points (V i k) ⊆ points (W i (N k))) ∧
        (∀ᵐ x ∂P, ∀ k, (C.sample.extra x i (N k)).exitPath (V i k)
          = β k (restrictDist Aw (C.disk x))) ∧
        (∀ᵐ x ∂plaw (sd 2), ∀ k k', points (shrink R (V i k)) ⊆ points (exhauster ⊤ k') →
          ((Y i x k').exitPath (shrink R (V i k))).map (dilation R)
            = β k (restrictDist Aw (Dd x).rep)) ∧
        ∀ k (g g' : PlaneField), reduceField p.r g = reduceField p.r g' →
          β k (restrictDist Aw g) = β k (restrictDist Aw g') := by
      intro i hi
      have hN : ∀ k, ∃ n, k ≤ n ∧ insideCompactly (V i (k+1)) (W i n) := by
        intro k
        have hsub : closure (points (V i (k+1))) ⊆ ⋃ n, points (W i n) := by
          rw [(hexU i).2]
          exact (hVU i hi (k+1)).2.2.2
        obtain ⟨n, hn⟩ := (hVU i hi (k+1)).2.2.1.elim_directed_cover (fun n => points (W i n))
          (fun n => (W i n).isOpen) hsub (hWm i).directed_le
        exact ⟨max k n, le_max_left _ _, (hVU i hi (k+1)).2.2.1,
          hn.trans (hWm i (le_max_right _ _))⟩
      choose N hNk hNW using hN
      have hbw := fun k => branch_window (U i) (mm i) (hpdU i) (V i k) (V i (k+1))
        (hVU i hi k) (hVU i hi (k+1)) ((hexD i hi).1 k).2
      choose G hGm hGdisk hGentr hGplane using hbw
      refine ⟨fun k g => G k (localOf (Seed.flow 2 0 0).r Aw (V i (k+1)) (toDisk a R (w i)) cc g),
        N, fun k => ?_, fun k => ⟨hNk k, ?_⟩, ?_, ?_, fun k g g' h => ?_⟩
      · exact (hGm k).comp (measurable_localOf _ _ (hdf i hi (k+1)).1 (hdf i hi (k+1)).2.1
          (hOA i hi (k+1)))
      · exact (subset_closure.trans ((hexD i hi).1 k).2.2).trans
          (subset_closure.trans (hNW k).2)
      · have h1 : ∀ k, ∀ᵐ x ∂P, (C.sample.extra x i (N k)).exitPath (V i k)
            = G k (reduceField (Seed.flow 2 0 0).r (restrictField (V i (k+1))
              (moveField (U i) (w i) (θ * (Seed.flow 2 0 0).σ) (C.sample.field x)))) := by
          intro k
          have h := hGdisk k (N k) (hNW k)
          rw [← (hsl i).2] at h
          exact ae_of_ae_map (hsl i).1 h
        filter_upwards [ae_all_iff.2 h1, hC.2.2] with x hx hrel k
        have hloc := disk_local (a := a) (R := R) hR (U := U i) (A := Aw) (O := V i (k+1))
          (w := w i) (r := (Seed.flow 2 0 0).r) (s := shift351 θ)
          (c := θ * (Seed.flow 2 0 0).σ) hext hAd
          ((subset_closure.trans (hVD i hi (k+1)).2).trans (hDU i))
          (fun u hu => hext _ ((hptU i u).1 hu)) (hO i hi (k+1)) (hOA i hi (k+1))
          (C.sample.field x) (C.disk x) hrel
        rw [hx k]
        exact congrArg (G k) hloc.symm
      · have h1 : ∀ k, ∀ᵐ x ∂plaw (sd 2), ∀ g : PlaneField,
            reduceField (Seed.flow 2 0 0).r g = reduceField (Seed.flow 2 0 0).r
              (pullAdd ⊤ (fun u => (R:ℂ)⁻¹*u) (fun _ => 0)
                (moveField ⊤ (zz i) (π/2 * (Seed.flow 2 0 0).σ) x)) →
            ∀ k', points (shrink R (V i k)) ⊆ points (exhauster ⊤ k') →
              ((Y i x k').exitPath (shrink R (V i k))).map (dilation R) =
                G k (reduceField (Seed.flow 2 0 0).r (restrictField (V i (k+1)) g)) :=
          fun k => hGplane k (plaw (sd 2)) (zz i) id (Y i) (hY i) R hR
        filter_upwards [ae_all_iff.2 h1, hpl] with x hx hxp k k' hk'
        have hloc : localOf (Seed.flow 2 0 0).r Aw (V i (k+1)) (toDisk a R (w i)) cc
              (restrictDist Aw (Dd x).rep)
            = reduceField (Seed.flow 2 0 0).r (restrictField (V i (k+1))
                (pullAdd ⊤ (fun u => (R:ℂ)⁻¹*u) (fun _ => 0)
                  (moveField ⊤ (zz i) (π/2 * (Seed.flow 2 0 0).σ) x))) := by
          refine plane_local hR (σ := p.σ) ?_ (hO i hi (k+1)) (hOA i hi (k+1)) (Dd x).rep (F x) x
            (by rw [← hpr]; exact hFx x) (by rw [← hpr]; exact hxp.1)
          have hsf : (Seed.flow 2 0 0).σ = chi 2 := rfl
          rw [hσ, hcc]
          unfold shift351
          rw [hsf]
          ring
        rw [hx k _ rfl k' hk']
        exact congrArg (G k) hloc.symm
      · refine congrArg (G k) (localOf_congr _ _ (hdf i hi (k+1)).1 (hdf i hi (k+1)).2.1
          (hOA i hi (k+1)) ?_)
        rw [← restrictQuot_reduce, ← restrictQuot_reduce]
        congr 1
        rw [← hpr]
        exact h
    choose β N hβm hNW hβs hβp hβc using side
    -- comparison of two seeds, on the plane and then on the disk
    have pair : ∀ i j (hi : cond i) (hj : cond j), ∀ᵐ x ∂P,
        Merged a (fun k => β i hi k (restrictDist Aw (C.disk x)))
          (fun k => β j hj k (restrictDist Aw (C.disk x))) (w i) (w j) (R+δ) := by
      intro i j hi hj
      set S : Set (Fld Aw) := {g | Merged a (fun k => β i hi k g) (fun k => β j hj k g)
        (w i) (w j) (R+δ)} with hS
      have hSm : MeasurableSet S :=
        measurableSet_merged a (hβm i hi) (hβm j hj) (w i) (w j) (R+δ)
      have hplane : ∀ᵐ x ∂plaw (sd 2), restrictDist Aw (Dd x).rep ∈ S := by
        filter_upwards [hβp i hi, hβp j hj, hpl] with x hxi hxj hx
        obtain ⟨-, e, he, hmrg⟩ := hx
        -- the paths are traces of the flow lines
        have htrace : ∀ l (hl : cond l),
            (∀ k k', points (shrink R (V l k)) ⊆ points (exhauster ⊤ k') →
              ((Y l x k').exitPath (shrink R (V l k))).map (dilation R)
                = β l hl k (restrictDist Aw (Dd x).rep)) →
            ∀ k, (β l hl k (restrictDist Aw (Dd x).rep)).finiteTrace
              = (fun u => (R:ℂ)*u) '' (e l).trace ((e l).exitTime (shrink R (V l k))) := by
          intro l hl hx k
          obtain ⟨hnice, jj, hj'⟩ := he l
          have hec : Continuous (e l).η := hnice.cont
          have he0 : Tendsto (e l).η atBot (𝓝 0) := N22_1Fin.Starts.tendsto hnice.full.st
          have hsub := shrink_subset_exhauster hR (W := V l k) (hVD l hl k).1
          obtain ⟨k', hk'⟩ := hsub.exists
          have hs0 : (0:ℂ) ∈ points (shrink R (V l k)) := by
            rw [points_shrink]
            change (R:ℂ)*0 ∈ points (V l k)
            rw [mul_zero]
            exact ((hexD l hl).1 k).1.1
          have hpath : (Y l x k').exitPath (shrink R (V l k))
              = (e l).exitPath (shrink R (V l k)) := by
            have hex' : Exhausts ⊤ (exhauster ⊤) :=
              exhausts_of (U := ⊤) (show IsConnected (univ : Set ℂ) from isConnected_univ) trivial
            have hhit : ∃ t, (e l).η t ∉ points (exhauster ⊤ k') :=
              hit_bdd hnice (((hex'.1 k').2.1).isBounded.subset subset_closure)
            rw [hj']
            exact exitPath_exitRay (e := (e l).addIndex jj) hs0 hk' hec he0 hhit
          rw [← hx k k' hk', finiteTrace_dilation hR.ne', hpath, finiteTrace_exit hec he0]
        have hti := htrace i hi hxi
        have htj := htrace j hj hxj
        intro hfi hfj
        -- the windows exhaust the flow lines
        have hinc : ∀ l (hl : cond l),
            (∀ k, (β l hl k (restrictDist Aw (Dd x).rep)).finiteTrace
              = (fun u => (R:ℂ)*u) '' (e l).trace ((e l).exitTime (shrink R (V l k)))) →
            Far a (fun k => β l hl k (restrictDist Aw (Dd x).rep)) (w l) (R+δ) →
            ∀ s, ∀ᶠ k in atTop, s < (e l).exitTime (shrink R (V l k)) := by
          intro l hl ht hf s
          obtain ⟨hnice, -⟩ := he l
          have hec : Continuous (e l).η := hnice.cont
          have he0 : Tendsto (e l).η atBot (𝓝 0) := N22_1Fin.Starts.tendsto hnice.full.st
          have hRm : Continuous (fun u : ℂ => (R:ℂ)*u) := continuous_const.mul continuous_id
          have hmemD : ∀ u, u ∈ points (shrink R (D l)) ↔ r1 < ‖(R:ℂ)*u + w l - a‖ := by
            intro u
            rw [points_shrink]
            exact hptD l _
          have hexs := exhaust (E := fun _ => e l) (T := fun _ => s) (N := fun k => k)
            (V := fun k => shrink R (V l k)) (D := shrink R (D l))
            (K := {u | R+δ ≤ ‖(R:ℂ)*u + w l - a‖})
            (by
              rw [points_shrink]
              change (R:ℂ)*0 ∈ points (D l)
              rw [mul_zero]
              exact hD0 l hl)
            (isClosed_le continuous_const ((hRm.add continuous_const).sub continuous_const).norm)
            (fun u hu => (hmemD u).2 (lt_of_lt_of_le (by rw [hr1]; linarith) hu))
            (by
              intro k k' hkk u hu
              change u ∈ points (shrink R (V l k)) at hu
              change u ∈ points (shrink R (V l k'))
              rw [points_shrink] at hu ⊢
              exact (monotone_nat_of_le_succ (f := fun k => points (V l k)) fun k =>
                subset_closure.trans ((hexD l hl).1 k).2.2) hkk hu)
            (by
              ext u
              simp only [mem_iUnion, points_shrink, mem_setOf_eq]
              rw [← mem_iUnion (s := fun k => points (V l k)), (hexD l hl).2])
            (fun k => by
              rw [points_shrink]
              change (R:ℂ)*0 ∈ points (V l k)
              rw [mul_zero]
              exact ((hexD l hl).1 k).1.1)
            (fun _ => hec) (fun _ => he0) (fun _ _ _ _ _ => rfl)
            (fun n => eventually_ge_atTop n)
            (fun k => hit_bdd hnice (bdd_shrink hR (hVD l hl k).1))
            (fun k t htt => hf k ((R:ℂ)*(e l).η t) (by
              rw [ht k]
              exact ⟨_, mem_trace_of_le htt, rfl⟩))
            0 s le_rfl
          exact hexs.mono fun k hk => hk.1
        obtain ⟨hni, -⟩ := he i
        obtain ⟨hnj, -⟩ := he j
        obtain ⟨ρi, hρi⟩ := plane_inc (a := a) (w := w i) (w' := w j) hR hni.cont
          (N22_1Fin.Starts.tendsto hni.full.st) hnj.cont (N22_1Fin.Starts.tendsto hnj.full.st) (hz i) (hz j)
          (hmrg i j) hti htj (hinc j hj htj hfj)
        obtain ⟨ρj, hρj⟩ := plane_inc (a := a) (w := w j) (w' := w i) hR hnj.cont
          (N22_1Fin.Starts.tendsto hnj.full.st) hni.cont (N22_1Fin.Starts.tendsto hni.full.st) (hz j) (hz i)
          (hmrg j i) htj hti (hinc i hi hti hfi)
        refine ⟨⌈max ρi ρj⌉₊, hρi _ ?_, hρj _ ?_⟩
        · exact (le_max_left _ _).trans (Nat.le_ceil _)
        · exact (le_max_right _ _).trans (Nat.le_ceil _)
      have hm : Measurable (fun h : WPField p.r => restrictDist Aw h.rep) :=
        (measurable_restrictTop Aw).comp (N21_2.measurable_rep (N21_2.seed_r_pos hp))
      have hwp : ∀ᵐ h ∂wpField p.r, restrictDist Aw h.rep ∈ S := by
        rw [← hDmap, ae_map_iff (p := fun h => restrictDist Aw h.rep ∈ S) hDm (hSm.preimage hm)]
        exact hplane
      have hentr : ∀ᵐ q' ∂entrance p, restrictDist Aw q'.2.rep ∈ S := by
        rw [← N22_1Fin.entrance_snd hp] at hwp
        exact ae_of_ae_map measurable_snd.aemeasurable hwp
      have hJ := htr (Prod.snd ⁻¹' S) (hSm.preimage measurable_snd) (by
        filter_upwards [hentr] with q' hq j' g hg
        have hgg : reduceField p.r g = reduceField p.r q'.2.rep :=
          hg.trans (reduce_rep (N21_2.seed_r_pos hp) q'.2).symm
        show Merged a (fun k => β i hi k (restrictDist Aw g))
          (fun k => β j hj k (restrictDist Aw g)) (w i) (w j) (R+δ)
        rw [show (fun k => β i hi k (restrictDist Aw g))
            = fun k => β i hi k (restrictDist Aw q'.2.rep) from
          funext fun k => hβc i hi k _ _ hgg,
          show (fun k => β j hj k (restrictDist Aw g))
            = fun k => β j hj k (restrictDist Aw q'.2.rep) from
          funext fun k => hβc j hj k _ _ hgg]
        exact hq) _ (hpres M)
      rw [← (hlevel M).2] at hJ
      have hmax := ae_of_ae_map (hlevel M).1 hJ
      rw [← hlaw.2] at hmax
      exact ae_of_ae_map hlaw.1 hmax
    filter_upwards [ae_all_iff.2 hsample,
      ae_all_iff.2 fun i => eventually_all.2 fun hi : cond i => hβs i hi,
      ae_all_iff.2 fun i => ae_all_iff.2 fun j => eventually_all.2 fun hi : cond i =>
        eventually_all.2 fun hj : cond j => pair i j hi hj] with x hx hβx hmx i j hfi hfj
    have hc0' : ∀ l, (∀ n, ∀ u ∈ ((C.sample.extra x l n).exitPath (W l n)).finiteTrace,
        R + δ ≤ ‖u + w l - a‖) → cond l := by
      intro l hl
      have h := hl 0 0 (by
        rw [finiteTrace_exit ((hx l).2 0).1 ((hx l).2 0).2]
        exact mem_insert _ _)
      rwa [zero_add] at h
    have hi := hc0' i hfi
    have hj := hc0' j hfj
    have hcov : ∀ l (hl : cond l),
        (∀ n, ∀ u ∈ ((C.sample.extra x l n).exitPath (W l n)).finiteTrace,
          R + δ ≤ ‖u + w l - a‖) →
        (∀ k, (β l hl k (restrictDist Aw (C.disk x))).finiteTrace
            ⊆ ((C.sample.extra x l (N l hl k)).exitPath (W l (N l hl k))).finiteTrace) ∧
          (∀ n, ∀ u ∈ ((C.sample.extra x l n).exitPath (W l n)).finiteTrace,
            ∀ᶠ k in atTop, u ∈ (β l hl k (restrictDist Aw (C.disk x))).finiteTrace) ∧
          Far a (fun k => β l hl k (restrictDist Aw (C.disk x))) (w l) (R+δ) := by
      intro l hl hf
      have hsubW : ∀ k, ((C.sample.extra x l (N l hl k)).exitPath (V l k)).finiteTrace
          ⊆ ((C.sample.extra x l (N l hl k)).exitPath (W l (N l hl k))).finiteTrace := by
        intro k
        have hc := ((hx l).2 (N l hl k)).1
        have h0 := ((hx l).2 (N l hl k)).2
        have hout := ((hx l).1 (N l hl k)).1.1
        have hsub := (hNW l hl k).2
        obtain ⟨-, h2⟩ := first_hit ((hexD l hl).1 k).1.1 hc h0 ⟨_, fun h => hout (hsub h)⟩
        rw [finiteTrace_exit hc h0, finiteTrace_exit hc h0]
        exact insert_subset_insert (image_mono (Iic_subset_Iic.2
          (le_of_not_gt fun h => hout (hsub (h2 _ h)))))
      have hfarV : ∀ k, ∀ u ∈ ((C.sample.extra x l (N l hl k)).exitPath (V l k)).finiteTrace,
          u ∈ {u : ℂ | R + δ ≤ ‖u + w l - a‖} := fun k u hu => hf _ u (hsubW k hu)
      obtain ⟨-, hsup⟩ := cover (E := C.sample.extra x l) (W := W l) (V := V l) (D := D l)
        (N := N l hl) (K := {u : ℂ | R + δ ≤ ‖u + w l - a‖}) (hD0 l hl)
        (isClosed_le continuous_const
          ((continuous_id.add continuous_const).sub continuous_const).norm)
        (fun u hu => (hptD l u).2 (lt_of_lt_of_le (by rw [hr1]; linarith) hu))
        (hexD l hl) (hW0 l) (hWm l) (hx l).1 (fun n => ((hx l).2 n).1)
        (fun n => ((hx l).2 n).2) (hNW l hl) hfarV
      refine ⟨fun k => ?_, fun n u hu => ?_, fun k u hu => ?_⟩
      · rw [← hβx l hl k]
        exact hsubW k
      · exact (hsup n u hu).mono fun k hk => by rwa [← hβx l hl k]
      · change u ∈ (β l hl k (restrictDist Aw (C.disk x))).finiteTrace at hu
        rw [← hβx l hl k] at hu
        exact hfarV k u hu
    obtain ⟨hsubi, hsupi, hFi⟩ := hcov i hi hfi
    obtain ⟨hsubj, hsupj, hFj⟩ := hcov j hj hfj
    obtain ⟨ρ, hρij, hρji⟩ := hmx i j hi hj hFi hFj
    refine ⟨ρ, fun v hvρ => ⟨fun ⟨n, hn⟩ => ?_, fun ⟨n, hn⟩ => ?_⟩⟩
    · obtain ⟨k, hk⟩ := (hsupi n _ hn).exists
      obtain ⟨k', hk'⟩ := mem_of_inc a hρij k
      have h := hk' _ hk (by rwa [sub_add_cancel])
      rw [sub_add_cancel] at h
      exact ⟨_, hsubj k' h⟩
    · obtain ⟨k, hk⟩ := (hsupj n _ hn).exists
      obtain ⟨k', hk'⟩ := mem_of_inc a hρji k
      have h := hk' _ hk (by rwa [sub_add_cancel])
      rw [sub_add_cancel] at h
      exact ⟨_, hsubi k' h⟩
  -- the branches
  filter_upwards [ae_all_iff.2 key] with x hx i j hOi hOj
  have hmem : ∀ l (v : ℂ), v ∈ branch351 (C.sample.additional w x l) ↔
      ∃ n, v - w l ∈ ((C.sample.extra x l n).exitPath (W l n)).finiteTrace := by
    intro l v
    unfold branch351
    rw [mem_iUnion]
    refine exists_congr fun n => ?_
    change v ∈ (((C.sample.extra x l n).exitPath (W l n)).map (translate (w l))).finiteTrace ↔ _
    rw [N8_2Cap.finiteTrace_translate]
    constructor
    · rintro ⟨u, hu, rfl⟩
      rwa [add_sub_cancel_right]
    · exact fun h => ⟨_, h, sub_add_cancel _ _⟩
  have hfar : ∀ l, Outer351 a R (C.sample.additional w x) l → ∃ ε > 0, ∀ n,
      ∀ u ∈ ((C.sample.extra x l n).exitPath (W l n)).finiteTrace, R + ε ≤ ‖u + w l - a‖ := by
    rintro l ⟨ε, hε, h⟩
    refine ⟨ε, hε, fun n u hu => h n _ ?_⟩
    change u + w l ∈ (((C.sample.extra x l n).exitPath (W l n)).map (translate (w l))).finiteTrace
    rw [N8_2Cap.finiteTrace_translate]
    exact ⟨u, hu, rfl⟩
  obtain ⟨εi, hεi, hi⟩ := hfar i hOi
  obtain ⟨εj, hεj, hj⟩ := hfar j hOj
  obtain ⟨q, hq⟩ := exists_nat_one_div_lt (lt_min hεi hεj)
  obtain ⟨ρ, hρ⟩ := hx q i j
    (fun n u hu => le_trans (by linarith [min_le_left εi εj]) (hi n u hu))
    (fun n u hu => le_trans (by linarith [min_le_right εi εj]) (hj n u hu))
  refine ⟨ρ, fun v hv => ?_⟩
  rw [hmem, hmem]
  exact hρ v hv

end IGBlueprint.Lib.N35_1

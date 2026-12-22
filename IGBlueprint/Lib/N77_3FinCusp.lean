import IGBlueprint.S77SupportData
import IGBlueprint.Lib.N77_3FinChart
import IGBlueprint.Lib.N77_3FinHorn
import IGBlueprint.Lib.N12_1FinUse

/-!
# Node 77.3: uncountably many ribbons with the same two tips

Let `f` be a chart of `U` with `0`, `∞` at the points `a ≠ b` outside `U`. For `c > 0` the image `cell f c` of the
horn is a domain with a chart, so there is a valid ribbon `(R, R)` with `R = cell f c` whose free flanks are its
whole frontier (`exists_ribbon`). No curve is confined to two of these ribbons (`confined_disj`).
The statement file is used for its definitions only.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N77_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.SphereRiemann (LocConn)

/-- A chart onto a finite domain whose two ends are different points off the domain. -/
structure Two (f : SphereMap) (U : Region) (a b : Sph) : Prop where
  chart : ChordChart f U a b
  fin : pole ∉ U
  left : a ∉ U
  right : b ∉ U
  ne : a ≠ b

def cell (f : SphereMap) (c : ℝ) : Region := f '' (pt '' horn c)

variable {f : SphereMap} {U : Region} {a b : Sph} {c c' s : ℝ}

theorem horn_half (hc : 0 < c) : pt '' horn c ⊆ half := image_mono (horn_H hc)

theorem Two.cont (h : Two f U a b) : ContinuousOn f (closure half) := h.chart.1.2

theorem Two.inj (h : Two f U a b) (hc : 0 < c) : InjOn f (shutHorn c) := by
  have hm := h.chart.1.1.2.2.1
  intro p hp q hq e
  rcases shutHorn_cases hc hp with rfl | rfl | h1 <;> rcases shutHorn_cases hc hq with rfl | rfl | h2
  · rfl
  · rw [h.chart.2.1, h.chart.2.2] at e; exact absurd e.symm h.ne
  · rw [h.chart.2.2] at e; exact absurd (e ▸ hm.mapsTo h2) h.right
  · rw [h.chart.2.1, h.chart.2.2] at e; exact absurd e h.ne
  · rfl
  · rw [h.chart.2.1] at e; exact absurd (e ▸ hm.mapsTo h2) h.left
  · rw [h.chart.2.2] at e; exact absurd (e ▸ hm.mapsTo h1) h.right
  · rw [h.chart.2.1] at e; exact absurd (e ▸ hm.mapsTo h1) h.left
  · exact hm.injOn h1 h2 e

theorem Two.rail_cont (h : Two f U a b) (hc : 0 < c) (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    Continuous (f ∘ rail c s) :=
  h.cont.comp_continuous N77_3Fin.rail_cont fun p => shutHorn_half hc (rail_mem h0 h1 p)

theorem Two.cell_sub (h : Two f U a b) (hc : 0 < c) : cell f c ⊆ U := by
  rintro _ ⟨p, hp, rfl⟩
  exact h.chart.1.1.2.2.1.mapsTo (horn_half hc hp)

theorem Two.cell_open (h : Two f U a b) (hc : 0 < c) : IsOpen (cell f c) :=
  isOpen_image h.fin h.chart horn_open (horn_H hc)

theorem Two.cell_conn (h : Two f U a b) (hc : 0 < c) : IsConnected (cell f c) :=
  (horn_conn.image pt N1_2.continuous_pt.continuousOn).image f
    (h.cont.mono ((horn_half hc).trans subset_closure))

theorem horn_shut : pt '' horn c ⊆ shutHorn c := (image_mono horn_sub).trans (subset_insert _ _)

theorem Two.cell_closure (h : Two f U a b) (hc : 0 < c) : closure (cell f c) ⊆ f '' shutHorn c :=
  closure_minimal (image_mono horn_shut)
    (shutHorn_closed.isCompact.image_of_continuousOn (h.cont.mono (shutHorn_half hc))).isClosed

/-- The closed set which bounds the cell. -/
def rim (f : SphereMap) (c : ℝ) : Region := range (f ∘ rail c 0) ∪ range (f ∘ rail c 1)

theorem Two.cell_rim (h : Two f U a b) (hc : 0 < c) : closure (cell f c) ⊆ cell f c ∪ rim f c := by
  refine (h.cell_closure hc).trans ?_
  rintro _ ⟨p, hp, rfl⟩
  rcases shutHorn_sub hp with h1 | ⟨q, rfl⟩ | ⟨q, rfl⟩
  · exact .inl ⟨p, h1, rfl⟩
  · exact .inr (.inl ⟨q, rfl⟩)
  · exact .inr (.inr ⟨q, rfl⟩)

theorem Two.rim_disj (h : Two f U a b) (hc : 0 < c) : Disjoint (cell f c) (rim f c) := by
  have key : ∀ s, (s = 0 ∨ s = 1) → ∀ z ∈ horn c, ∀ q, f (rail c s q) ≠ f (pt z) := by
    intro s hs z hz q e
    have h01 : 0 ≤ s ∧ s ≤ 1 := by rcases hs with h | h <;> rw [h] <;> norm_num
    have h1 := h.inj hc (rail_mem h01.1 h01.2 q) (horn_shut ⟨z, hz, rfl⟩) e
    induction q using OnePoint.rec with
    | infty => exact OnePoint.coe_ne_infty z h1.symm
    | coe w =>
      rw [show rail c s (w : Sph) = pt (railC c s w) from rfl] at h1
      exact rail_not_horn hs w (N1_2.pt_inj h1 ▸ hz)
  rw [disjoint_left]
  rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩ (⟨q, hq⟩ | ⟨q, hq⟩)
  · exact key 0 (.inl rfl) z hz q hq
  · exact key 1 (.inr rfl) z hz q hq

/-- The two ends are boundary points of the horn. -/
theorem ends_closure : pt 0 ∈ closure (pt '' horn c) ∧ pole ∈ closure (pt '' horn c) := by
  have hm : ∀ w : ℂ, w ≠ 0 → rail c (1/2) (pt w) ∈ pt '' horn c := fun w hw =>
    ⟨_, rail_horn (by norm_num) (by norm_num) hw, rfl⟩
  constructor
  · have h1 : Tendsto (fun w : ℂ => rail c (1/2) (pt w)) (𝓝[≠] 0) (𝓝 (pt 0)) := by
      have := (rail_cont (c := c) (s := 1/2)).comp N1_2.continuous_pt
      have h2 := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
      rwa [Function.comp_apply, rail_zero] at h2
    exact mem_closure_of_tendsto h1 (eventually_mem_nhdsWithin.mono hm)
  · have h1 : Tendsto (fun w : ℂ => rail c (1/2) (pt w)) (coclosedCompact ℂ) (𝓝 pole) :=
      ((rail_cont (c := c) (s := 1/2)).tendsto pole).comp OnePoint.tendsto_coe_infty
    rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact] at h1
    refine mem_closure_of_tendsto h1 (((tendsto_norm_cobounded_atTop (E := ℂ)).eventually_gt_atTop 0).mono
      fun w hw => hm w (norm_pos_iff.1 hw))

theorem Two.cell_ends (h : Two f U a b) (hc : 0 < c) :
    a ∈ closure (cell f c) \ cell f c ∧ b ∈ closure (cell f c) \ cell f c := by
  have h1 : f '' closure (pt '' horn c) ⊆ closure (cell f c) :=
    (h.cont.mono (closure_mono (horn_half hc))).image_closure
  refine ⟨⟨h1 ⟨_, ends_closure.1, h.chart.2.1⟩, fun h2 => h.left (h.cell_sub hc h2)⟩,
    ⟨h1 ⟨_, ends_closure.2, h.chart.2.2⟩, fun h2 => h.right (h.cell_sub hc h2)⟩⟩

theorem Two.cell_chart (h : Two f U a b) (hc : 0 < c) : ∃ g, ChordChart g (cell f c) a b := by
  have c0 := h.rail_cont hc le_rfl zero_le_one
  have c1 := h.rail_cont hc zero_le_one le_rfl
  have k0 : IsCompact (range (f ∘ rail c 0)) := isCompact_range c0
  have k1 : IsCompact (range (f ∘ rail c 1)) := isCompact_range c1
  have a0 : ∀ s, (f ∘ rail c s) (pt 0) = a := fun s => by rw [Function.comp_apply, rail_zero, h.chart.2.1]
  have b0 : ∀ s, (f ∘ rail c s) pole = b := fun s => by rw [Function.comp_apply, rail_pole, h.chart.2.2]
  have hcon : IsConnected (univ : Set Sph) := isConnected_univ
  refine exists_chordChart (F := rim f c) (k0.union k1) ?_ ⟨a, .inl ⟨_, a0 0⟩, b, .inl ⟨_, b0 0⟩, h.ne⟩
    (HydroTrack.locConn_union k0.isClosed k1.isClosed (locConn_range c0) (locConn_range c1))
    (isComp_of_frontier (h.cell_open hc) (h.cell_conn hc) (h.rim_disj hc) (h.cell_rim hc))
    (h.cell_ends hc).1 (h.cell_ends hc).2 h.ne
  rw [rim, ← image_univ, ← image_univ]
  exact (hcon.image _ c0.continuousOn).union ⟨a, ⟨_, mem_univ _, a0 0⟩, ⟨_, mem_univ _, a0 1⟩⟩
    (hcon.image _ c1.continuousOn)

/-- A simple curve inside the cell from tip to tip. -/
theorem Two.model (h : Two f U a b) (hc : 0 < c) :
    ∃ m : Curve, m.Simple ∧ m.start = a ∧ m.finish = b ∧ m.openTrace ⊆ cell f c := by
  set g := f ∘ rail c (1/2)
  have hg : Continuous g := h.rail_cont hc (by norm_num) (by norm_num)
  have hA : ∀ p ∈ N1_2.axisCurve.trace, p = pole ∨ ∃ z : ℂ, p = pt z ∧ z.re = 0 ∧ 0 ≤ z.im := by
    intro p hp
    induction p using OnePoint.rec with
    | infty => exact .inl rfl
    | coe z => exact .inr ⟨z, rfl, N1_2.axis_trace_onAxis hp z rfl⟩
  have hK : IsCompact N1_2.axisCurve.trace := N74_1Full.isCompact_trace
  have hi : InjOn g N1_2.axisCurve.trace := by
    intro p hp q hq e
    have e1 := h.inj hc (rail_mem (by norm_num) (by norm_num) p) (rail_mem (by norm_num) (by norm_num) q) e
    rcases hA p hp with rfl | ⟨z, rfl, h1, h2⟩ <;> rcases hA q hq with rfl | ⟨w, rfl, h3, h4⟩
    · rfl
    · exact absurd e1.symm (OnePoint.coe_ne_infty _)
    · exact absurd e1 (OnePoint.coe_ne_infty _)
    · have e2 := congrArg Complex.re (N1_2.pt_inj e1)
      change ‖z‖ = ‖w‖ at e2
      have hn : ∀ u : ℂ, u.re = 0 → 0 ≤ u.im → ‖u‖ = u.im := fun u h5 h6 => by
        rw [show u = ((u.im : ℝ) : ℂ) * Complex.I from Complex.ext (by simp [h5]) (by simp), norm_mul,
          Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by simpa using h6)]
        simp
      rw [hn z h1 h2, hn w h3 h4] at e2
      exact congrArg pt (Complex.ext (h1.trans h3.symm) e2)
  obtain ⟨m1, m2, m3⟩ := N9_3Fin.map_facts' hK subset_rfl hg.continuousOn
  have hs := N9_3Fin.simple_map' hK N12_1Fin.axis_simple subset_rfl hg.continuousOn hi
  have ga : g (pt 0) = a := by show f (rail c (1/2) (pt 0)) = a; rw [rail_zero, h.chart.2.1]
  have gb : g pole = b := h.chart.2.2
  rw [N1_2.axis_start, ga] at m1
  rw [N1_2.axis_finish, gb] at m2
  refine ⟨_, hs, m1, m2, ?_⟩
  rw [N9_3Fin.openTrace_simple hs, m1, m2, m3]
  rintro _ ⟨⟨p, hp, rfl⟩, hn⟩
  rcases hA p hp with rfl | ⟨z, rfl, -, -⟩
  · exact absurd (.inr gb) hn
  · refine ⟨_, ⟨_, rail_horn (by norm_num) (by norm_num) fun hz => hn (.inl ?_), rfl⟩, rfl⟩
    rw [hz]; exact ga

/-- **The ribbons.** -/
theorem Two.exists_ribbon (h : Two f U a b) (hc : 0 < c) :
    ∃ B : Ribbon, B.valid ∧ B.entry = a ∧ B.exit = b ∧ B.outer = cell f c ∧
      ∀ A : Curve, B.confined A ↔ A.start = a ∧ A.finish = b ∧ A.trace ⊆ closure (cell f c) := by
  obtain ⟨g, hg⟩ := h.cell_chart hc
  obtain ⟨m, m1, m2, m3, m4⟩ := h.model hc
  have ho := h.cell_open hc
  have hfr : cell f c ∪ frontier (cell f c) = closure (cell f c) := by
    rw [ho.frontier_eq, union_sdiff_cancel subset_closure]
  refine ⟨⟨cell f c, cell f c, g, a, b, frontier (cell f c), m⟩,
    ⟨hg, subset_rfl, ?_, subset_rfl, m1, m2, m3, m4⟩, rfl, rfl, rfl, fun A => ?_⟩
  · show closure (cell f c) \ frontier (cell f c) ⊆ cell f c
    rw [← hfr]
    rintro p ⟨h1 | h1, h2⟩
    · exact h1
    · exact absurd h1 h2
  · show A.start = a ∧ A.finish = b ∧ A.openTrace ⊆ cell f c ∪ frontier (cell f c) ↔ _
    rw [hfr]
    refine and_congr_right fun h1 => and_congr_right fun h2 => ⟨fun h3 p hp => ?_, fun h3 => ?_⟩
    · rcases N9_3Fin.trace_split A hp with h4 | h4 | h4
      · exact h3 h4
      · rw [h4, h1]; exact (h.cell_ends hc).1.1
      · rw [h4, h2]; exact (h.cell_ends hc).2.1
    · exact (image_mono Ioo_subset_Icc_self).trans h3

/-- **No curve is confined to two of the ribbons.** -/
theorem Two.disj (h : Two f U a b) (hc : 0 < c) (hcc : c < c') {A : Curve} (h1 : A.start = a)
    (h2 : A.finish = b) (h3 : A.trace ⊆ closure (cell f c)) (h4 : A.trace ⊆ closure (cell f c')) : False := by
  have hc' := hc.trans hcc
  obtain ⟨R, hR⟩ := horn_meet hcc
  set C := f '' (pt '' (hornK c ∩ closedBall 0 R)) with hC
  have hsub : hornK c ∩ closedBall 0 R ⊆ hornK c := inter_subset_left
  have hCs : pt '' (hornK c ∩ closedBall 0 R) ⊆ shutHorn c := (image_mono hsub).trans (subset_insert _ _)
  have hCc : IsClosed C := by
    refine IsCompact.isClosed (IsCompact.image_of_continuousOn ?_ (h.cont.mono (hCs.trans (shutHorn_half hc))))
    exact ((isCompact_closedBall _ _).inter_left hornK_closed).image N1_2.continuous_pt
  have hbC : b ∉ C := by
    rintro ⟨_, ⟨z, hz, rfl⟩, e⟩
    rw [← h.chart.2.2] at e
    exact OnePoint.coe_ne_infty z (h.inj hc (hCs ⟨z, hz, rfl⟩) (mem_insert _ _) e)
  have hm := h.chart.1.1.2.2.1
  have hall : A.trace ⊆ {b} ∪ C := by
    intro p hp
    obtain ⟨u, hu, rfl⟩ := h.cell_closure hc (h3 hp)
    obtain ⟨v, hv, e⟩ := h.cell_closure hc' (h4 hp)
    have huv : v = u := by
      rcases shutHorn_cases hc hu with rfl | rfl | k1 <;> rcases shutHorn_cases hc' hv with rfl | rfl | k2
      · rfl
      · rw [h.chart.2.1, h.chart.2.2] at e; exact absurd e h.ne
      · rw [h.chart.2.2] at e; exact absurd (e ▸ hm.mapsTo k2) h.right
      · rw [h.chart.2.1, h.chart.2.2] at e; exact absurd e.symm h.ne
      · rfl
      · rw [h.chart.2.1] at e; exact absurd (e ▸ hm.mapsTo k2) h.left
      · rw [h.chart.2.2] at e; exact absurd (e ▸ hm.mapsTo k1) h.right
      · rw [h.chart.2.1] at e; exact absurd (e ▸ hm.mapsTo k1) h.left
      · exact hm.injOn k2 k1 e
    subst huv
    rcases hu with rfl | ⟨z, hz, rfl⟩
    · exact .inl h.chart.2.2
    · rcases hv with k | ⟨w, hw, k⟩
      · exact absurd k (OnePoint.coe_ne_infty _)
      · exact .inr ⟨_, ⟨z, ⟨hz, hR ⟨hz, N1_2.pt_inj k ▸ hw⟩⟩, rfl⟩, rfl⟩
  have hpre : IsPreconnected A.trace := (isPreconnected_Icc).image _ (N17_2Window.continuous_run A).continuousOn
  have hfin : b ∈ A.trace := h2 ▸ ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  have hst : a ∈ A.trace := h1 ▸ ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have hd : Disjoint ({b} : Set Sph) C := disjoint_singleton_left.2 hbC
  rcases (isPreconnected_iff_subset_of_disjoint_closed.1 hpre) {b} C isClosed_singleton hCc hall
    (by rw [hd.inter_eq, inter_empty]) with k | k
  · exact h.ne (k hst)
  · exact hbC (k hfin)

end IGBlueprint.Lib.N77_3Fin

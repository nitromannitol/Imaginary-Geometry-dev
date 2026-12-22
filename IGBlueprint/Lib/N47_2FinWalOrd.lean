import IGBlueprint.Lib.N47_2FinWalDet
import IGBlueprint.Lib.N7_1Curve

/-!
# Node 47.2, the frontier order from conditions on the three curves: the proof

`visit_order`: a walk traversed backwards is visited in the strict reverse order. `Tri.order`: the frontier order.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N47_2Fin.Wal

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N15_1 IGBlueprint.Lib.N16_1Fin
open InteractingSLE InteractingSLE.Theorem14

variable {a : Stage} {α γL γR : ℝ≥0 → ℂ}

/-- The counterflow never rests. -/
theorem cf_strict (h : Nice a) {s t : ℝ≥0} (hst : s < t) :
    N4_3Rep.Phi (cfRaw h.1 h.2.1) (tauI s) < N4_3Rep.Phi (cfRaw h.1 h.2.1) (tauI t) := by
  have hm := N4_3Rep.Phi_mono (cfRaw h.1 h.2.1)
  refine lt_of_le_of_ne (hm (tau_strictMono hst).le) fun he => eta_grows h.trace h.2.2.1 h.2.2.2 hst ENNReal.coe_lt_top ?_
  rintro _ ⟨r, hr1, rfl⟩
  refine Or.inl ⟨s, ⟨zero_le, le_rfl⟩, OnePoint.coe_injective ?_⟩
  have h1 := hm (tau_strictMono.monotone hr1.1)
  have h2 := hm (tau_strictMono.monotone hr1.2)
  have h3 := cf_run h.1 h.2.1 s
  rw [le_antisymm h1 (h2.trans he.ge), cf_run h.1 h.2.1 r] at h3
  exact N7_1C.exchange_injective h3.symm

/-- A point of the counterflow other than `0` and `∞` is a point of the trace. -/
theorem cf_visit (h : Nice a) {z : ℂ} (hz : z ≠ 0) (hc : pt z ∈ (a.path.map exchange).trace) :
    ∃ t₀ : ℝ≥0, a.η t₀ ≠ 0 ∧ -(a.η t₀)⁻¹ = z ∧
      (a.path.map exchange).firstTime {pt z} = N4_3Rep.Phi (cfRaw h.1 h.2.1) (tauI t₀) ∧
      GB11.firstVisit a.η z = t₀ := by
  obtain ⟨y, hy, hr⟩ := hc
  rcases cf_time h.1 h.2.1 hy with rfl | ⟨t, rfl⟩
  · rw [cf_run_one h.1 h.2.1] at hr
    exact absurd (OnePoint.coe_injective hr).symm hz
  rw [cf_run h.1 h.2.1] at hr
  have h0 : a.η t ≠ 0 := fun h0 => by
    rw [h0, N6_3.exchange_zero] at hr
    exact OnePoint.infty_ne_coe _ hr
  rw [N6_3.exchange_pt h0] at hr
  have hv : GB11.firstVisit a.η z < ⊤ := by
    have h1 := GB11.firstVisit_le (γ := a.η) h0
    rw [OnePoint.coe_injective hr] at h1
    exact h1.trans_lt ENNReal.coe_lt_top
  obtain ⟨t₀, b1, b2, b3, b4⟩ := firstVisit_eq h.cont hz hv
  exact ⟨t₀, b1, b2, cf_ft_pt h.1 h.2.1 b1 b2 b3, b4⟩

theorem visit_order (h : Nice a) (hα : Supp9B.IsProperCurve α) (hα0 : α 0 = 0)
    (hb : BackwardsOn (a.path.map exchange) (chordOf hα)) (s s' : ℝ≥0) (hs : 0 < s) (hss : s < s') :
    GB11.firstVisit a.η (α s') < GB11.firstVisit a.η (α s) := by
  have hne : ∀ r, 0 < r → α r ≠ 0 := fun r hr he => hr.ne' (hα.2.1 (he.trans hα0.symm))
  obtain ⟨t, a1, a2, a3, a4⟩ := cf_visit h (hne s hs) (hb.1 (pt_mem_chord hα s))
  obtain ⟨t', b1, b2, b3, b4⟩ := cf_visit h (hne s' (hs.trans hss)) (hb.1 (pt_mem_chord hα s'))
  rw [a4, b4, ENNReal.coe_lt_coe]
  have h1 := ((hb.2 _ (pt_mem_chord hα s) _ (pt_mem_chord hα s')).1 ((chord_precedes_pt hα s s').2 hss.le)).2.2
  rw [a3, b3] at h1
  by_contra hn
  rcases (not_lt.1 hn).lt_or_eq with h2 | h2
  · exact absurd h1 (not_le.2 (cf_strict h h2))
  · rw [← h2, a2] at b2
    exact hss.ne (hα.2.1 b2)

/-- A piece of the chord of a proper curve. -/
theorem chord_piece (hα : Supp9B.IsProperCurve α) {s t : ℝ≥0} (hst : s < t) :
    ∃ d : Curve, d.Simple ∧ d.trace ⊆ pt '' (α '' Icc s t) := by
  have hT := T_strictMono hα hst
  have h0 : (0 : ℝ) ≤ T hα s := by rw [← ft_T hα s]; exact (chord_run_ft hα (pt_mem_chord hα s)).2.1
  have h1 : (T hα t : ℝ) ≤ 1 := by rw [← ft_T hα t]; exact (chord_run_ft hα (pt_mem_chord hα t)).2.2
  refine ⟨(chordOf hα).part (T hα s) (T hα t), N4_5B.simple_part (chordOf_simple hα) h0 hT h1, ?_⟩
  rw [trace_part _ h0 hT.le h1]
  rintro _ ⟨y, hy, rfl⟩
  have hy0 : y ∈ unitInterval := ⟨h0.trans hy.1, hy.2.trans h1⟩
  have hf := firstTime_run (chordOf_simple hα) hy0
  rcases chord_cases hα ⟨y, hy0, rfl⟩ with h2 | ⟨r, h2⟩
  · exfalso
    rw [h2, chord_ft_pole] at hf
    have h3 : (chordOf hα).run (T hα t) = pole := by
      rw [show (T hα t : ℝ) = 1 from le_antisymm h1 (hf.le.trans hy.2)]; exact run_one' hα
    rw [run_T] at h3
    exact OnePoint.coe_ne_infty _ h3
  · rw [h2, ft_T] at hf
    rw [h2]
    rw [← hf] at hy
    exact ⟨_, ⟨r, ⟨(T_strictMono hα).le_iff_le.1 hy.1, (T_strictMono hα).le_iff_le.1 hy.2⟩, rfl⟩, rfl⟩

/-- A point with one visit has one time. -/
theorem time_unique (h : Nice a) {x : Sph} (hx : (a.path.map exchange).visits x = 1) {s t : ℝ≥0}
    (hs : exchange (pt (a.η s)) = x) (ht : exchange (pt (a.η t)) = x) : s = t := by
  obtain ⟨y, hy⟩ := encard_eq_one.1 hx
  have key : ∀ r, exchange (pt (a.η r)) = x → (N4_3Rep.Phi (cfRaw h.1 h.2.1) (tauI r) : ℝ) = y := fun r hr => by
    have h1 : (N4_3Rep.Phi (cfRaw h.1 h.2.1) (tauI r) : ℝ) ∈ (a.path.map exchange).times x :=
      ⟨(N4_3Rep.Phi (cfRaw h.1 h.2.1) (tauI r)).2, (cf_run h.1 h.2.1 r).trans hr⟩
    rw [hy] at h1
    exact h1
  have h2 : N4_3Rep.Phi (cfRaw h.1 h.2.1) (tauI s) = N4_3Rep.Phi (cfRaw h.1 h.2.1) (tauI t) :=
    Subtype.ext ((key s hs).trans (key t ht).symm)
  rcases lt_trichotomy s t with h3 | h3 | h3
  · exact absurd h2 (cf_strict h h3).ne
  · exact h3
  · exact absurd h2 (cf_strict h h3).ne'

/-- **The frontier order from the conditions.** -/
theorem Tri.order {L R T : Curve} (h : Tri L R T) : frontierOrder L R (T.map exchange) := by
  obtain ⟨a, hN, rfl⟩ := h.nice
  obtain ⟨γL, hγL, hL0, rfl⟩ := exists_proper h.sL h.hL
  obtain ⟨γR, hγR, hR0, rfl⟩ := exists_proper h.sR h.hR
  have hg := hN.1
  have hl := hN.2.1
  have hWc := hN.2.2.1
  have hW0 := hN.2.2.2
  have hγ := hN.trace
  have offR := h.offR
  have offL := h.offL
  rw [chordOf_finiteTrace] at offR offL
  have hbL := h.backL
  have hbR := h.backR
  have hLK : range γL ⊆ (a.path.map exchange).finiteTrace := by
    rintro _ ⟨t, rfl⟩; exact hbL.1 (pt_mem_chord hγL t)
  have hRK : range γR ⊆ (a.path.map exchange).finiteTrace := by
    rintro _ ⟨t, rfl⟩; exact hbR.1 (pt_mem_chord hγR t)
  have hfR := flowR hγR hR0
  have hfL := flowR hγL hL0
  have hZ : ∀ {s t : ℝ≥0}, γR s = γL t → pt (γL t) ∈ (chordOf hγL).trace ∩ (chordOf hγR).trace := fun {s t} e =>
    ⟨pt_mem_chord hγL t, e ▸ pt_mem_chord hγR s⟩
  have hco : ∀ s s' t t' : ℝ≥0, γR s = γL t → γR s' = γL t' → (s < s' ↔ t < t') := by
    intro s s' t t' e e'
    have h1 := h.same _ (hZ e') _ (hZ e)
    rw [chord_precedes_pt, ← e, ← e', chord_precedes_pt] at h1
    rw [← not_le, ← not_le, h1]
  have hnoSeg : ∀ s t : ℝ≥0, s < t → ¬ γR '' Icc s t ⊆ range γL := by
    intro s t hst hsub
    obtain ⟨d, hd, hdt⟩ := chord_piece hγR hst
    refine h.noArc d hd fun x hx => ?_
    obtain ⟨_, ⟨r, hr, rfl⟩, rfl⟩ := hdt hx
    obtain ⟨q, hq⟩ := hsub ⟨r, hr, rfl⟩
    exact ⟨hq ▸ pt_mem_chord hγL q, pt_mem_chord hγR r⟩
  have hdL : Disjoint (range γL) (rightSideOf (range γR)) := by
    rw [Set.disjoint_left]
    intro z hzL hzR
    exact (Set.eq_empty_iff_forall_notMem.1 offR) z ⟨hLK hzL, hzR⟩
  have hdR : Disjoint (range γR) (leftSideOf (range γL)) := by
    rw [Set.disjoint_left]
    intro z hzR hzL
    exact (Set.eq_empty_iff_forall_notMem.1 offL) z ⟨hRK hzR, hzL⟩
  have hRcl := GW3SidedProof.isClosed_range_of_isProperCurve hγR hR0
  have hLcl := GW3SidedProof.isClosed_range_of_isProperCurve hγL hL0
  have hneg : ∀ x : ℝ, x < 0 → (x : ℂ) ∈ range γR → (x : ℂ) ∈ range γL := by
    refine GW3SidedProof.neg_real_mem_of_frontier hγR hLcl hRK offL fun S hS hSc => ?_
    intro p hp q hq
    obtain ⟨-, x, hx, rfl⟩ := hS hp
    obtain ⟨-, y, hy, rfl⟩ := hS hq
    have key : ∀ x y : ℝ, (x : ℂ) ∈ S → (y : ℂ) ∈ S → y < 0 → ¬ x < y := by
      intro x y hx hy hy0 hxy
      obtain ⟨z, hz, hzn⟩ := h.thin x y hxy hy0
      have hI := (hSc.image Complex.re Complex.continuous_re.continuousOn).Icc_subset ⟨_, hx, rfl⟩ ⟨_, hy, rfl⟩
      obtain ⟨w, hw, hwz⟩ := hI hz
      obtain ⟨⟨r, hr⟩, v, -, hv⟩ := hS hw
      refine hzn ?_
      have h3 : γR r = (z : ℂ) := by rw [hr, ← hwz, ← hv]; rfl
      have h4 := pt_mem_chord hγR r
      rw [h3] at h4
      exact h4
    rcases lt_trichotomy x y with h1 | h1 | h1
    · exact absurd h1 (key x y hp hq hy)
    · rw [h1]
    · exact absurd h1 (key y x hq hp hx)
  have hshape : GW4Reg.WalkPocketShape γR γL :=
    PocketMirror.pocketShapeDetStatement γR γL hfR hfL hco hnoSeg hdL hdR
      fun C hC => Or.inr (GW3SidedProof.hasOrientedUniformizer_of_touching hγR hR0 hγL hL0 hdR hneg hC)
  have hno := not_simple_interval hN h.rough
  have hnr : ∀ t : ℝ≥0, 0 < t → a.η t ≠ 0 := by
    intro t ht h0
    have h1 := h.once pole ⟨pole_mem_chord hγL, pole_mem_chord hγR⟩
    exact ht.ne (time_unique hN h1 (by rw [hγ.1, N6_3.exchange_zero]) (by rw [h0, N6_3.exchange_zero]))
  have hc := finiteTrace_counterflow hg hl hWc hW0
  have hB : GB11.IsGB11Barrier γR γL a.η :=
    ⟨hfR, hfL, hco, hnoSeg, fun t ht => GW4BarrierSelf.mem_barrierRegion_of_frontier hWc hW0 hγ hRcl hLcl
      (by rw [← hc]; exact offR) (by rw [← hc]; exact offL) t ht, visit_order hN hγR hR0 hbR, visit_order hN hγL hL0 hbL⟩
  exact frontierOrder_of_core
    { simpleL := h.sL
      simpleR := h.sR
      chordL := h.hL
      chordR := h.hR
      same := h.same
      noArc := h.noArc
      gaps := chord_gaps hγL hγR hL0 hR0 hco hshape
      covered := chord_covered hg hl hγL hγR hL0 hR0 hco hshape hB hWc hW0 hno hnr hbL hbR
      linear := chord_linear hγL hγR hL0 hR0 hco hshape
      dense := chord_dense hg hl hγL hγR hL0 hR0 hco hshape hB hWc hW0 hno hbL
      backL := hbL
      backR := hbR
      once := h.once
      own := chord_own hg hl hγL hγR hL0 hR0 hWc hW0 hno hB hshape }

end IGBlueprint.Lib.N47_2Fin.Wal

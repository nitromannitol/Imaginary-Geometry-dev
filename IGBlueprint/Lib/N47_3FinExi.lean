import IGBlueprint.Lib.N47_3FinOne
import IGBlueprint.Lib.N60_4FinCvr
import IGBlueprint.Lib.N7_4FinAM

/-!
# Node 47.3, `JoinStep`: the first strand leaves every compact set before the test

`Fine.exit`: let `C` be a closed subset of the disc without the first test which contains the tip. The first strand of the program has, at a rational
time before its end, left `C`, and up to this time it stays in the disc without the test. Its curve up to this time is a beginning of the path.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N47_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin IGBlueprint.Lib.N47_2Fin IGBlueprint.Lib.N47_2Fin.Pie
open IGBlueprint.Lib.N7_3Fin

local notation "𝕀" => unitInterval

/-- The first exit at a rational time. -/
theorem first_exit {X : Type*} [TopologicalSpace X] {E : ℝ≥0 → X} (hE : Continuous E) {C G : Set X} (hC : IsClosed C) (hG : IsOpen G) (hCG : C ⊆ G)
    (h0 : E 0 ∈ C) {r₀ : ℝ≥0} (hr₀ : E r₀ ∉ C) :
    ∃ T : ℚ, 0 < rt T ∧ rt T ≤ r₀ ∧ E (rt T) ∉ C ∧ ∀ s ≤ rt T, E s ∈ G := by
  set S : Set ℝ≥0 := {r | E r ∉ C} with hS
  have hSo : IsOpen S := hC.isOpen_compl.preimage hE
  have hne : S.Nonempty := ⟨r₀, hr₀⟩
  set t := sInf S with ht
  have hbel : ∀ s < t, E s ∈ C := fun s hs => by
    by_contra h; exact absurd (csInf_le (OrderBot.bddBelow S) (show s ∈ S from h)) (not_le.2 hs)
  have htC : E t ∈ C := by
    rcases (zero_le : 0 ≤ t).eq_or_lt with h | h
    · rw [← h]; exact h0
    · have := nhdsLT_neBot_of_exists_lt ⟨0, h⟩
      refine hC.mem_of_tendsto ((hE.tendsto t).mono_left (nhdsWithin_le_nhds (s := Iio t))) ?_
      filter_upwards [self_mem_nhdsWithin] with s hs using hbel s hs
  obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.1 ((hG.preimage hE).mem_nhds (hCG htC))
  obtain ⟨s₁, hs₁, h1⟩ := exists_lt_of_csInf_lt hne (show sInf S < t + δ.toNNReal from lt_add_of_pos_right _ (Real.toNNReal_pos.2 hδ))
  -- a point of `S` close to `t` and at most `r₀`
  obtain ⟨s₂, hs₂, h2, h3⟩ : ∃ s₂ ∈ S, s₂ < t + δ.toNNReal ∧ s₂ ≤ r₀ := by
    rcases le_total s₁ r₀ with h | h
    · exact ⟨s₁, hs₁, h1, h⟩
    · exact ⟨r₀, hr₀, h.trans_lt h1, le_rfl⟩
  have ht2 : t < s₂ := (csInf_le (OrderBot.bddBelow S) hs₂).lt_of_ne fun h => hs₂ (h ▸ htC)
  obtain ⟨ε, hε, hb2⟩ := Metric.mem_nhds_iff.1 (hSo.mem_nhds hs₂)
  have hlt : max (t : ℝ) (s₂ - ε) < s₂ := max_lt (NNReal.coe_lt_coe.2 ht2) (by linarith)
  obtain ⟨T, hT1, hT2⟩ := exists_rat_btwn hlt
  have hT0 : (0 : ℝ) < T := t.coe_nonneg.trans_lt ((le_max_left _ _).trans_lt hT1)
  have hTc : ((rt T : ℝ≥0) : ℝ) = T := Real.coe_toNNReal _ hT0.le
  refine ⟨T, Real.toNNReal_pos.2 hT0, ?_, hb2 ?_, fun s hs => ?_⟩
  · rw [← NNReal.coe_le_coe, hTc]; exact hT2.le.trans h3
  · rw [Metric.mem_ball, NNReal.dist_eq, hTc, abs_lt]
    constructor <;> linarith [(le_max_right (t : ℝ) (s₂ - ε)).trans_lt hT1]
  · rcases lt_or_ge s t with h | h
    · exact hCG (hbel s h)
    · refine hb ?_
      rw [Metric.mem_ball, NNReal.dist_eq, abs_lt]
      have h4 : (s : ℝ) ≤ T := by rw [← hTc]; exact hs
      have h5 : (t : ℝ) ≤ s := h
      have h6 : (s₂ : ℝ) < t + δ := by have := NNReal.coe_lt_coe.2 h2; rwa [NNReal.coe_add, Real.coe_toNNReal _ hδ.le] at this
      constructor <;> linarith

variable {D : HitBook} {p : HitProgram} {K : ℝ} {w : Word} {d : Candidate} {u : ℂ} {g : HField}

/-- The first turn of the program. -/
def turn0 (p : HitProgram) (D : HitBook) (d : Candidate) (u : ℂ) : BoundaryTurn := hitTurn (d.place u) (p.aim D 0) (p.first - π)

/-- The first strand up to the time `T`, in the chart of the slit. -/
def fst0 (p : HitProgram) (D : HitBook) (K : ℝ) (w : Word) (d : Candidate) (u : ℂ) (g : HField) (T : ℝ≥0) : Curve :=
  piece (dual K) (turn0 p D d u) T (runL (dual K) (PV p D d u) (d.slit K w g) 0)

theorem turn0_get (hp : p.offered D) : (PV p D d u)[0]? = some (turn0 p D d u) := by
  have h := planOf_get (p := p) (D := D) (F := d.place u) (List.length_pos_iff.2 (letters_ne hp))
  rw [h]
  unfold turn0 HitProgram.first
  rw [List.headD_eq_head?_getD, List.head?_eq_getElem?]

theorem disc_off {x : ℝ} (hPi : InjOn (d.place u) (closure half)) (hPb : BijOn (d.place u) half disc) : d.place u (realPt x) ∉ disc := fun h => by
  obtain ⟨y, hy, e⟩ := hPb.surjOn h
  have := hPi (subset_closure hy) (N6_4Fin.realPt_mem x) e
  exact N7_3Fin.realPt_not_half x (this ▸ hy)

theorem disc_open : IsOpen disc := SphereRiemann.isRegion_disc.1

/-- **A strand leaves every compact set before its end.** -/
theorem strand_exit {k : ℝ} {v : Word} {a : Stage} (hg : N42_1Fin.Good k v a) (hv : v.ordered) {Φ : SphereMap} (hΦ : ContinuousOn Φ (closure half))
    {A C G : Set Sph} (hG : IsOpen G) {τ : ℝ≥0∞} (htest : ∀ t : ℝ≥0, τ ≤ t ↔ ∃ s ≤ t, Φ (pt (a.η s)) ∈ A) (hC : IsClosed C) (hCG : C ⊆ G)
    (hCA : Disjoint C A) (h0 : Φ (pt 0) ∈ C) (hend : Φ pole ∉ C)
    (hreal : ∀ T : ℝ≥0, ∀ s : Side, ∀ x ∈ s.ray, (T : ℝ≥0∞) ≤ min τ a.life → a.η T = (x : ℂ) → Φ (realPt x) ∉ C) :
    ∃ T : ℚ, 0 < rt T ∧ ((rt T : ℝ≥0) : ℝ≥0∞) ≤ min τ a.life ∧ Φ (pt (a.η (rt T))) ∉ C ∧ ∀ s ≤ rt T, Φ (pt (a.η s)) ∈ G := by
  have hreg : Reg v a := hg.ok.reg
  have hz0 : a.η 0 = 0 := hreg.gen.1.1
  have hη : Continuous a.η := hreg.cont
  have him : ∀ r, 0 ≤ (a.η r).im := eta_im hreg
  have hE : Continuous fun r => Φ (pt (a.η r)) := hΦ.comp_continuous (OnePoint.continuous_coe.comp hη) fun r => mem_cl (him r)
  set E : ℝ≥0 → Sph := fun r => Φ (pt (a.η r)) with hEd
  have hE0 : E 0 ∈ C := by show Φ (pt (a.η 0)) ∈ C; rw [hz0]; exact h0
  obtain ⟨r₀, hr₀, hr₀C⟩ : ∃ r₀ : ℝ≥0, (r₀ : ℝ≥0∞) < min τ a.life ∧ E r₀ ∉ C := by
    by_contra hcon
    push Not at hcon
    rcases lt_or_eq_of_le (le_top : min τ a.life ≤ ⊤) with ht | ht
    · obtain ⟨T, hT⟩ : ∃ T : ℝ≥0, (T : ℝ≥0∞) = min τ a.life := ⟨_, ENNReal.coe_toNNReal ht.ne⟩
      rw [← hT] at hcon
      have hTC : ∀ r ≤ T, E r ∈ C := fun r hr => by
        rcases hr.lt_or_eq with h | h1
        · exact hcon r (ENNReal.coe_lt_coe.2 h)
        rcases (zero_le : 0 ≤ r).eq_or_lt with h | h
        · rw [← h]; exact hE0
        · have := nhdsLT_neBot_of_exists_lt ⟨0, h⟩
          refine hC.mem_of_tendsto ((hE.tendsto r).mono_left (nhdsWithin_le_nhds (s := Iio r))) ?_
          filter_upwards [self_mem_nhdsWithin] with s hs using hcon s (ENNReal.coe_lt_coe.2 (lt_of_lt_of_le hs hr))
      have hnt : ¬ τ ≤ T := fun h => by
        obtain ⟨s, hs, h1⟩ := (htest T).1 h
        exact Set.disjoint_left.1 hCA (hTC s hs) h1
      have hlT : a.life = T := by
        rcases min_choice τ a.life with h2 | h2
        · rw [h2] at hT; exact absurd hT.ge hnt
        · rw [h2] at hT; exact hT.symm
      obtain ⟨s, x, hx, hx'⟩ := tip_real hg hv hlT
      have h1 := hTC T le_rfl
      rw [hEd] at h1
      simp only [hx'] at h1
      exact hreal T s x hx hT.le hx' h1
    · have hl : a.life = ⊤ := top_le_iff.1 (ht.symm.trans_le (min_le_right _ _))
      have h1 : Tendsto (fun r => pt (a.η r)) atTop (𝓝[closure half] pole) :=
        tendsto_nhdsWithin_iff.2 ⟨hreg.gen.2.2.2 hl, Eventually.of_forall fun r => mem_cl (him r)⟩
      have h2 : Tendsto E atTop (𝓝 (Φ pole)) := (hΦ pole N1_1.pole_mem_closure_half).tendsto.comp h1
      exact hend (hC.mem_of_tendsto h2 (Eventually.of_forall fun r => hcon r (by rw [ht]; exact ENNReal.coe_lt_top)))
  obtain ⟨T, hT0, hTr, hTC, hTG⟩ := first_exit hE hC hG hCG hE0 hr₀C
  exact ⟨T, hT0, (ENNReal.coe_le_coe.2 hTr).trans hr₀.le, hTC, hTG⟩

/-- The segments of the first strand are beginnings of the past after the first step. -/
theorem seg_flow {k : ℝ} {b : Steps} {h : HField} {i : BoundaryTurn} (hg : N42_1Fin.Good k ((Outward.initial k b h).state.turn k i.θ)
    ((Outward.initial k b h).state.strand k i.θ)) {T : ℝ≥0} (hT : (T : ℝ≥0∞) ≤ ftime (Outward.initial k b h) k i) :
    (((Outward.initial k b h).state.strand k i.θ).segment T).Prefix ((Outward.initial k b h).flow k i).state.past := by
  set x₀ := Outward.initial k b h with hx₀
  have hx₀c : x₀.state.chart = id := N42_1Fin.translate_zero
  set a := x₀.state.strand k i.θ with ha
  have hreg : Reg (x₀.state.turn k i.θ) a := hg.ok.reg
  have hpos : 0 < a.life := hg.ok.pos
  have hpast : ∀ X : Curve, X.start = pt 0 → x₀.state.past.join (X.map x₀.state.chart) = X := fun X hX => by
    rw [hx₀c, N1_1.map_id]
    have : x₀.state.past = Curve.const X.start := by rw [hX]; exact congrArg Curve.const N7_3Fin.realPt_zero
    rw [this, N7_4Fin.const_join_all]
  have hgs : a ∈ N10_6Fin.GSt := ⟨hreg.gen, (Good.cont hg).1.1, hreg.zero⟩
  have hLp := N10_6Fin.Lpos hgs hpos
  rcases lt_or_eq_of_le (le_top : ftime x₀ k i ≤ ⊤) with ht | ht
  · rw [flow_fin ht]
    show (a.segment T).Prefix (x₀.state.past.join ((a.segment (ftime x₀ k i).toNNReal).map x₀.state.chart))
    rw [hpast _ (seg_start hreg)]
    exact N4_6PrefixGeom.segment_prefix_mono hreg.gen hLp (by rwa [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal ht.ne])
  · rw [flow_top ht]
    have hl : a.life = ⊤ := top_le_iff.1 (ht.symm.trans_le (min_le_right _ _))
    have h1 : a.path.start = pt 0 := (hreg.path_facts hpos hl).1
    show (a.segment T).Prefix (x₀.state.past.join (a.path.map x₀.state.chart))
    rw [hpast _ h1]
    exact N4_6PrefixGeom.segment_prefix_path_alive hreg.gen hLp T

namespace Fine

variable (hF : Fine K w u p D d g)
include hF

omit hF in
theorem idx0 (hc : Case D K w u p) : (after (PV p D d u) (d.slit K w g).log)[0]? = some (shiftT (d.slit K w g).log (turn0 p D d u)) := by
  rw [after_get, turn0_get hc.hp]; rfl

theorem runs0 (hc : Case D K w u p) (hK : 4 < K) : (Outward.initial (dual K) ((d.slit K w g).stepMean (dual K)) (d.slit K w g).state.h).state.runs
    (dual K) (turn0 p D d u).θ :=
  ⟨rfl, ready_tip (i := shiftT (d.slit K w g).log (turn0 p D d u)) (dual_flowing hK) hF.fit hF.tip (List.mem_of_getElem? (idx0 hc))⟩

theorem good0 (hc : Case D K w u p) (hK : 4 < K) :
    N42_1Fin.Good (dual K) ((Outward.initial (dual K) ((d.slit K w g).stepMean (dual K)) (d.slit K w g).state.h).state.turn (dual K) (turn0 p D d u).θ)
      ((Outward.initial (dual K) ((d.slit K w g).stepMean (dual K)) (d.slit K w g).state.h).state.strand (dual K) (turn0 p D d u).θ) :=
  hF.path.launch 0 (shiftT (d.slit K w g).log (turn0 p D d u)) (idx0 hc) (hF.runs0 hc hK)

omit hF in
theorem ne0 (hc : Case D K w u p) : ¬ (Outward.initial (dual K) ((d.slit K w g).stepMean (dual K)) (d.slit K w g).state.h).ended
    (after (PV p D d u) (d.slit K w g).log) := fun h => by
  rcases h with h | h
  · exact Bool.false_ne_true h
  · exact absurd (List.getElem?_eq_none h) (by rw [show (Outward.initial (dual K) ((d.slit K w g).stepMean (dual K)) (d.slit K w g).state.h).index = 0 from rfl, idx0 hc]; simp)

theorem step0 (hc : Case D K w u p) (hK : 4 < K) : runOf (dual K) (after (PV p D d u) (d.slit K w g).log) (d.slit K w g) 1 =
    (Outward.initial (dual K) ((d.slit K w g).stepMean (dual K)) (d.slit K w g).state.h).flow (dual K) (shiftT (d.slit K w g).log (turn0 p D d u)) :=
  (atStage_succ 0).trans (step_flow (ne0 hc) (idx0 hc) (hF.runs0 hc hK))

/-- The test of the first turn is the first hit of the first set. -/
theorem test0 (hc : Case D K w u p) (hd : d.valid K w) (hK : 4 < K) (t : ℝ≥0) :
    (shiftT (d.slit K w g).log (turn0 p D d u)).test [] ((Outward.initial (dual K) ((d.slit K w g).stepMean (dual K)) (d.slit K w g).state.h).state.strand
      (dual K) (turn0 p D d u).θ) ≤ t ↔ ∃ s ≤ t, d.place u ((d.slit K w g).state.chart (pt (((Outward.initial (dual K) ((d.slit K w g).stepMean (dual K))
        (d.slit K w g).state.h).state.strand (dual K) (turn0 p D d u).θ).η s))) ∈ p.aim D 0 := by
  obtain ⟨hPc, -, -, -⟩ := placeStep d u hc.hu hd.1 hd.2.1
  have hg := hF.good0 hc hK
  set a := (Outward.initial (dual K) ((d.slit K w g).stepMean (dual K)) (d.slit K w g).state.h).state.strand (dual K) (turn0 p D d u).θ
  have hreg := hg.ok.reg
  have hη : Continuous a.η := hreg.cont
  have him : ∀ r, 0 ≤ (a.η r).im := eta_im hreg
  set Φ : SphereMap := d.place u ∘ (d.slit K w g).state.chart
  have hΦc : ContinuousOn Φ (closure half) := hPc.comp hF.geo.cont hF.geo.maps
  have hΓ : ContinuousOn (fun z : ℂ => Φ (pt z)) {z | 0 ≤ z.im} := hΦc.comp OnePoint.continuous_coe.continuousOn fun z hz => mem_cl hz
  have hG : ∀ z : HP, logG (d.place u) ((d.slit K w g).log ++ []) z = Φ (pt z) := fun z => by
    show d.place u (pt (N47_3Fin.mv ((d.slit K w g).log ++ []) z)) = _
    rw [List.append_nil, hF.mv z]; rfl
  show robT (p.aim D 0) (logG (d.place u) ((d.slit K w g).log ++ [])) a.η ≤ t ↔ _
  rw [robT_le (continuous_logG (hPc.mono subset_closure) _), hitBy_iff (aim_closed p D 0) hΓ hG hη him]
  exact Iff.rfl

/-- The segments of the first strand are beginnings of the path after the first step. -/
theorem seg0 (hc : Case D K w u p) (hK : 4 < K) {T : ℝ≥0} (hT : (T : ℝ≥0∞) ≤ ftime (Outward.initial (dual K) ((d.slit K w g).stepMean (dual K))
      (d.slit K w g).state.h) (dual K) (shiftT (d.slit K w g).log (turn0 p D d u))) :
    (((Outward.initial (dual K) ((d.slit K w g).stepMean (dual K)) (d.slit K w g).state.h).state.strand (dual K) (turn0 p D d u).θ).segment T).Prefix
      (runOf (dual K) (after (PV p D d u) (d.slit K w g).log) (d.slit K w g) 1).state.past := by
  rw [hF.step0 hc hK]
  exact seg_flow (i := shiftT (d.slit K w g).log (turn0 p D d u)) (hF.good0 hc hK) hT

/-- The real points of the first strand lie on the circle. -/
theorem real0 (hc : Case D K w u p) (hd : d.valid K w) (hK : 4 < K) {T : ℝ≥0} {s : Side} {x : ℝ} (hx : x ∈ s.ray)
    (hT : (T : ℝ≥0∞) ≤ ftime (Outward.initial (dual K) ((d.slit K w g).stepMean (dual K)) (d.slit K w g).state.h) (dual K)
      (shiftT (d.slit K w g).log (turn0 p D d u)))
    (hx' : ((Outward.initial (dual K) ((d.slit K w g).stepMean (dual K)) (d.slit K w g).state.h).state.strand (dual K) (turn0 p D d u).θ).η T = (x : ℂ)) :
    d.place u ((d.slit K w g).state.chart (realPt x)) ∉ disc := by
  obtain ⟨-, hPi, hPb, -⟩ := placeStep d u hc.hu hd.1 hd.2.1
  have h2 := N42_1Fin.mem_segment (hF.good0 hc hK).ok.reg T le_rfl
  rw [hx'] at h2
  have h4 := (hF.off hK hc hd 1).1 x (ray_ne hx) (N49_3Fin.trace_prefix (hF.seg0 hc hK hT) h2)
  rcases hF.geo.bd s x hx with h5 | ⟨y, -, h5⟩
  · exact absurd h5 h4
  · rw [h5]; exact disc_off hPi hPb

end Fine

theorem fst0_eq (T : ℝ≥0) : fst0 p D K w d u g T =
    ((Outward.initial (dual K) ((d.slit K w g).stepMean (dual K)) (d.slit K w g).state.h).state.strand (dual K) (turn0 p D d u).θ).segment T := by
  refine Eq.trans ?_ (N1_1.map_id _)
  exact congrArg (Curve.map _) N42_1Fin.translate_zero

/-- The first strand as a curve. -/
theorem Fine.curve0 (hF : Fine K w u p D d g) (hc : Case D K w u p) (hd : d.valid K w) (hK : 4 < K) {T : ℝ≥0} (hT0 : 0 < T)
    (hT : (T : ℝ≥0∞) ≤ ftime (Outward.initial (dual K) ((d.slit K w g).stepMean (dual K)) (d.slit K w g).state.h) (dual K)
      (shiftT (d.slit K w g).log (turn0 p D d u))) :
    (fst0 p D K w d u g T).Simple ∧ (fst0 p D K w d u g T).start = pt 0 ∧ (fst0 p D K w d u g T).trace ⊆ closure half ∧
      ∀ x : ℝ, x ≠ 0 → realPt x ∈ (fst0 p D K w d u g T).trace → (d.slit K w g).state.chart (realPt x) ∉ (d.slit K w g).state.past.trace := by
  have hg := hF.good0 hc hK
  have hreg := hg.ok.reg
  have hTl := hT.trans (min_le_right _ _)
  rw [fst0_eq]
  refine ⟨(hreg.pieceAll (dual_flowing hK) (turnW_ordered (N5_2.word_ordered _ _ _ _) _) hg.ok.pos hTl).geo.simple ?_, seg_start hreg, seg_sub hreg hTl,
    fun x hx hm => (hF.off hK hc hd 1).1 x hx (N49_3Fin.trace_prefix (hF.seg0 hc hK hT) hm)⟩
  refine ⟨_, N42_1Fin.mem_segment hreg T (zero_le : 0 ≤ T), _, N42_1Fin.mem_segment hreg T le_rfl, fun e => hT0.ne ?_⟩
  exact hreg.inj (show ((0 : ℝ≥0) : ℝ≥0∞) ≤ _ from zero_le) hTl (OnePoint.coe_injective e)

/-- **The first strand leaves every compact set.** -/
theorem Fine.exit (hF : Fine K w u p D d g) (hc : Case D K w u p) (hd : d.valid K w) {C : Set Sph} (hC : IsClosed C) (hCG : C ⊆ disc \ p.aim D 0)
    (h0 : d.tip K w u g ∈ C) : ∃ T : ℚ, 0 < rt T ∧ ((rt T : ℝ≥0) : ℝ≥0∞) ≤ ftime (Outward.initial (dual K) ((d.slit K w g).stepMean (dual K))
      (d.slit K w g).state.h) (dual K) (shiftT (d.slit K w g).log (turn0 p D d u)) ∧ Act (dual K) (PV p D d u) (turn0 p D d u) (rt T) (runL (dual K) (PV p D d u) (d.slit K w g) 0) ∧
      let Y := (fst0 p D K w d u g (rt T)).map (d.place u ∘ (d.slit K w g).state.chart)
      Y.Prefix (p.path D K w u g d) ∧ Y.trace ⊆ disc \ p.aim D 0 ∧ Y.start = d.tip K w u g ∧ Y.finish ∉ C := by
  have hK : 4 < K := by linarith [hc.hK]
  have hk := dual_flowing hK
  obtain ⟨hPc, hPi, hPb, hPp⟩ := placeStep d u hc.hu hd.1 hd.2.1
  obtain ⟨N, hN, hend⟩ := hF.outcome hK hc hd
  have hgeo := hF.geo
  have hg := hF.good0 hc hK
  have hΦc : ContinuousOn (d.place u ∘ (d.slit K w g).state.chart) (closure half) := hPc.comp hgeo.cont hgeo.maps
  obtain ⟨T, hT0, hTf, hTC, hTG⟩ := strand_exit (G := disc \ p.aim D 0) hg (turnW_ordered (N5_2.word_ordered _ _ _ _) _) hΦc
    (disc_open.sdiff (aim_closed p D 0)) (hF.test0 hc hd hK) hC hCG (Set.disjoint_left.2 fun x hx => (hCG hx).2)
    (show d.place u ((d.slit K w g).state.chart (pt 0)) ∈ C by rw [hgeo.tip]; exact h0)
    (fun h => N60_4Fin.start_disc (a := 2 * u.arg) (by rw [← hPp, ← hgeo.inf]; exact (hCG h).1))
    (fun T s x hx hT hx' h => hF.real0 hc hd hK hx hT hx' (hCG h).1)
  refine ⟨T, hT0, hTf, ⟨rfl, turn0_get hc.hp, (hF.runs0 hc hK).2, hTf.trans (min_le_right _ _)⟩, ?_⟩
  have hreg := hg.ok.reg
  have hsub := seg_sub hreg (hTf.trans (min_le_right _ _))
  have hm := map_facts hsub hΦc
  have hs := hF.seg0 hc hK hTf
  rw [fst0_eq]
  have hN1 : 1 ≤ N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · rw [h] at hend; exact absurd hend (ne0 hc)
    · exact h
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 := StrongMarkov.prefix_trans hs (run_pre hk hF.path hN1)
    have h2 : p.path D K w u g d = (runOf (dual K) (after (PV p D d u) (d.slit K w g).log) (d.slit K w g) N).state.past.map
        (d.place u ∘ (d.slit K w g).state.chart) := by unfold HitProgram.path; rw [hN]; rfl
    rw [h2]
    exact pre_map h1 (hΦc.mono (hF.path.st N).tame.sub)
  · rw [hm.2.2]
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨r, hr, rfl⟩ := segment_pt hreg _ hq
    exact hTG r hr
  · rw [hm.1, seg_start hreg]
    show d.place u ((d.slit K w g).state.chart (pt 0)) = _
    rw [hgeo.tip]; rfl
  · rw [hm.2.1, N40_1Fin.seg_finish hreg]
    exact hTC

end IGBlueprint.Lib.N47_3Fin

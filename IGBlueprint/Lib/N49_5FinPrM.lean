import IGBlueprint.Lib.N49_5FinGlu
import IGBlueprint.Lib.N47_2FinWalUmt
import IGBlueprint.Lib.N15_3Good

/-!
# Node 49.5, `ProdStep`: the piece of a curve in the disk of a point is measurable

`Vo Z q`: the points which a chain of rational balls joins to `q` off the two walks. `pcs q (Z, X)`: the part of `X` between the last and the first
point of the first walk in the closure of `Vo Z q`. `measurable_pcs`: it is a measurable function of the walks and of the curve. `pcs_eq`: if `q`
lies in the disk `C` of a band `Z`, it is the piece of `X` in `C`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N49_5Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin
open IGBlueprint.Lib.N15_3P (rball rUnion chain_of_open)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable N14_1.sph_borelM
attribute [-instance] curveTopology

local notation "I" => unitInterval

/-- The points which a chain of rational balls joins to `q` off the walks. -/
def Vo (Z : BankPair) (q : ℂ) : Set ℂ :=
  {p | ∃ S : Finset (ℚ × ℚ × ℚ), (IsPreconnected (rUnion S) ∧ rUnion S ⊆ H ∧ q ∈ rUnion S) ∧
    (∀ s, ∀ b ∈ S, Disjoint (Z s).trace (pt '' rball b)) ∧ p ∈ rUnion S}

theorem conn_in {A U : Set Sph} (hA : IsPreconnected A) (hU : IsOpen U) (h : (A ∩ U).Nonempty) (hf : Disjoint A (frontier U)) : A ⊆ U := by
  refine hA.subset_left_of_subset_union hU isClosed_closure.isOpen_compl (disjoint_compl_right_iff_subset.2 subset_closure) (fun x hx => ?_) h
  by_cases h1 : x ∈ U
  · exact Or.inl h1
  · exact Or.inr fun h2 => disjoint_left.1 hf hx (by rw [hU.frontier_eq]; exact ⟨h2, h1⟩)

theorem vo_eq {Z : BankPair} {X : Curve} (h : Z.ordered X) {C : Chamber} (hC : C ∈ Z.disks) (hU : C.U ⊆ half) {q : ℂ} (hq : pt q ∈ C.U) :
    pt '' Vo Z q = C.U := by
  have hO := N57_2Fin.disk_open hC
  have hr := N57_2Fin.disk_rim h hC
  have hmem : ∀ {s : Side} {x : Sph}, x ∈ (Z s).trace → x ∈ Z.rim := fun {s x} hx => by cases s; exacts [Or.inl hx, Or.inr hx]
  refine Subset.antisymm ?_ fun x hx => ?_
  · rintro _ ⟨p, ⟨S, ⟨h1, h2, h3⟩, h4, h5⟩, rfl⟩
    have h6 : pt '' rUnion S ⊆ C.U := by
      refine conn_in (h1.image _ OnePoint.continuous_coe.continuousOn) hO ⟨_, ⟨q, h3, rfl⟩, hq⟩ (disjoint_left.2 fun x hx hf => ?_)
      obtain ⟨y, hy, rfl⟩ := hx
      obtain ⟨b, hb, hyb⟩ := mem_iUnion₂.1 hy
      rcases front_rim hC hf with h7 | h7
      · exact disjoint_left.1 (h4 .left b hb) h7 ⟨y, hyb, rfl⟩
      · exact disjoint_left.1 (h4 .right b hb) h7 ⟨y, hyb, rfl⟩
    exact h6 ⟨p, h5, rfl⟩
  · obtain ⟨p, hp, rfl⟩ := hU hx
    have hpc : IsPreconnected (pt ⁻¹' C.U) :=
      (N57_2Fin.disk_conn hC).isPreconnected.preimage_of_isOpenMap OnePoint.coe_injective OnePoint.isOpenMap_coe fun x hx => by
        obtain ⟨p, -, rfl⟩ := hU hx; exact ⟨p, rfl⟩
    obtain ⟨S, h1, h2, h3, h4⟩ := chain_of_open (hO.preimage OnePoint.continuous_coe) hpc hq hx
    refine ⟨p, ⟨S, ⟨h1, fun z hz => ?_, h3⟩, fun s b hb => disjoint_left.2 fun x hx hxb => ?_, h4⟩, rfl⟩
    · obtain ⟨w, hw, e⟩ := hU (h2 hz)
      rwa [← OnePoint.coe_injective e]
    · obtain ⟨y, hy, rfl⟩ := hxb
      exact disjoint_left.1 hr (h2 (mem_iUnion₂.2 ⟨b, hb, hy⟩)) (hmem hx)

section Meas

variable {Ω : Type} [MeasurableSpace Ω] {Z : Ω → BankPair} {c : Ω → Curve} {q : ℂ}

/-- The curve meets the closure in a window of times. -/
theorem hit_iff {A : Set Sph} {c : Curve} {a b : ℝ} (hab : a < b) : (∃ t ∈ Icc a b, c.run t ∈ closure A) ↔
    ∀ m : ℕ, ∃ r : ℚ, (r : ℝ) ∈ Icc a b ∧ ∃ y ∈ A, dist (c.run r) y < 1 / ((m : ℝ) + 1) := by
  have hc := N17_2Window.continuous_run c
  constructor
  · rintro ⟨t, ht, h⟩ m
    have hm : (0 : ℝ) < 1 / ((m : ℝ) + 1) / 2 := by positivity
    obtain ⟨y, hy, h1⟩ := Metric.mem_closure_iff.1 h _ hm
    obtain ⟨δ, hδ, h2⟩ := Metric.continuous_iff.1 hc t _ hm
    obtain ⟨r, hr, hr'⟩ := N14_1.exists_rat_near hab ht hδ
    refine ⟨r, hr, y, hy, (dist_triangle _ (c.run t) _).trans_lt ?_⟩
    have := h2 r (by rw [Real.dist_eq]; exact hr')
    linarith
  · intro h
    choose r hr y hy hd using h
    obtain ⟨t, ht, φ, hφ, hl⟩ := isCompact_Icc.tendsto_subseq hr
    refine ⟨t, ht, Metric.mem_closure_iff.2 fun ε hε => ?_⟩
    have h1 : Tendsto (fun m => c.run (r (φ m))) atTop (𝓝 (c.run t)) := (hc.tendsto _).comp hl
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 h1) (ε / 2) (half_pos hε)
    obtain ⟨M, hM⟩ := exists_nat_one_div_lt (half_pos hε)
    set m := max N M
    refine ⟨y (φ m), hy _, (dist_triangle_left _ _ (c.run (r (φ m)))).trans_lt ?_⟩
    have h2 := hN m (le_max_left _ _)
    have h3 : 1 / ((φ m : ℝ) + 1) ≤ 1 / ((M : ℝ) + 1) := by
      refine one_div_le_one_div_of_le (by positivity) ?_
      have : M ≤ φ m := (le_max_right N M).trans (hφ.id_le m)
      have : (M : ℝ) ≤ φ m := by exact_mod_cast this
      linarith
    have := hd (φ m)
    linarith

theorem meas_hit (hZ : ∀ s, Measurable fun x => Z x s) (hc : Measurable c) {a b : ℝ} (hab : a < b) :
    MeasurableSet {x | ∃ t ∈ Icc a b, (c x).run t ∈ closure (pt '' Vo (Z x) q)} := by
  have e : {x | ∃ t ∈ Icc a b, (c x).run t ∈ closure (pt '' Vo (Z x) q)} = ⋂ m : ℕ, ⋃ r : ℚ, ⋃ S : Finset (ℚ × ℚ × ℚ),
      {_x | (r : ℝ) ∈ Icc a b ∧ IsPreconnected (rUnion S) ∧ rUnion S ⊆ H ∧ q ∈ rUnion S} ∩
        ((⋂ s : Side, ⋂ b ∈ S, {x | Disjoint (Z x s).trace (pt '' rball b)}) ∩
          {x | (c x).run r ∈ {p | ∃ y ∈ pt '' rUnion S, dist p y < 1 / ((m : ℝ) + 1)}}) := by
    ext x
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion, mem_inter_iff]
    rw [hit_iff hab]
    refine forall_congr' fun m => exists_congr fun r => ?_
    constructor
    · rintro ⟨h1, _, ⟨y, ⟨S, ⟨h2, h3, h4⟩, h5, h6⟩, rfl⟩, h7⟩
      exact ⟨S, ⟨h1, h2, h3, h4⟩, h5, _, ⟨y, h6, rfl⟩, h7⟩
    · rintro ⟨S, ⟨h1, h2, h3, h4⟩, h5, _, ⟨y, h6, rfl⟩, h7⟩
      exact ⟨h1, _, ⟨y, ⟨S, ⟨h2, h3, h4⟩, h5, h6⟩, rfl⟩, h7⟩
  rw [e]
  refine MeasurableSet.iInter fun m => MeasurableSet.iUnion fun r => MeasurableSet.iUnion fun S => (MeasurableSet.const _).inter (MeasurableSet.inter ?_ ?_)
  · refine MeasurableSet.iInter fun s => MeasurableSet.biInter (Finset.countable_toSet S) fun b _ => ?_
    exact hZ s (N15_3P.measurableSet_disjoint ((isCompact_closedBall _ _).image OnePoint.continuous_coe))
  · refine ((N1_1.measurable_run _).comp hc) (IsOpen.measurableSet ?_)
    have : {p : Sph | ∃ y ∈ pt '' rUnion S, dist p y < 1 / ((m : ℝ) + 1)} = ⋃ y ∈ pt '' rUnion S, Metric.ball y (1 / ((m : ℝ) + 1)) := by
      ext p; simp [Metric.mem_ball]
    rw [this]
    exact isOpen_biUnion fun _ _ => Metric.isOpen_ball

/-- The times of the first walk in the closed disk. -/
def Tm (Z : BankPair) (q : ℂ) : Set ℝ := {t ∈ I | (Z .left).run t ∈ closure (pt '' Vo Z q)}

/-- The last and the first of these times. -/
def tL (Z : BankPair) (q : ℂ) : ℝ := sSup (insert 0 (Tm Z q))
def tF (Z : BankPair) (q : ℂ) : ℝ := sInf (insert 1 (Tm Z q))

theorem meas_tL (hZ : ∀ s, Measurable fun x => Z x s) : Measurable fun x => tL (Z x) q := by
  refine measurable_of_Ioi fun a => ?_
  have e : (fun x => tL (Z x) q) ⁻¹' Ioi a = {_x | a < 0} ∪ ⋃ r : ℚ, {_x | a < r ∧ 0 ≤ (r : ℝ) ∧ (r : ℝ) < 1} ∩
      {x | ∃ t ∈ Icc (r : ℝ) 1, (Z x .left).run t ∈ closure (pt '' Vo (Z x) q)} := by
    ext x
    have hb : BddAbove (insert 0 (Tm (Z x) q)) := ⟨1, by rintro t (rfl | ht); exacts [zero_le_one, ht.1.2]⟩
    simp only [mem_preimage, mem_Ioi, mem_union, mem_ofPred_eq, mem_iUnion, mem_inter_iff]
    unfold tL
    rw [lt_csSup_iff hb (insert_nonempty _ _)]
    constructor
    · rintro ⟨t, rfl | ht, h⟩
      · exact Or.inl h
      · by_cases h0 : a < 0
        · exact Or.inl h0
        · obtain ⟨r, h1, h2⟩ := exists_rat_btwn h
          exact Or.inr ⟨r, ⟨h1, (not_lt.1 h0).trans h1.le, h2.trans_le ht.1.2⟩, t, ⟨h2.le, ht.1.2⟩, ht.2⟩
    · rintro (h | ⟨r, ⟨h1, h2, h3⟩, t, ht, h4⟩)
      · exact ⟨0, mem_insert _ _, h⟩
      · exact ⟨t, Or.inr ⟨⟨h2.trans ht.1, ht.2⟩, h4⟩, h1.trans_le ht.1⟩
  rw [e]
  refine (MeasurableSet.const _).union (MeasurableSet.iUnion fun r => ?_)
  by_cases h : (r : ℝ) < 1
  · exact (MeasurableSet.const _).inter (meas_hit hZ (hZ .left) h)
  · convert MeasurableSet.empty (α := Ω)
    exact eq_empty_of_forall_notMem fun x hx => h hx.1.2.2

theorem meas_tF (hZ : ∀ s, Measurable fun x => Z x s) : Measurable fun x => tF (Z x) q := by
  refine measurable_of_Iio fun a => ?_
  have e : (fun x => tF (Z x) q) ⁻¹' Iio a = {_x | 1 < a} ∪ ⋃ r : ℚ, {_x | r < a ∧ 0 < (r : ℝ) ∧ (r : ℝ) ≤ 1} ∩
      {x | ∃ t ∈ Icc (0 : ℝ) r, (Z x .left).run t ∈ closure (pt '' Vo (Z x) q)} := by
    ext x
    have hb : BddBelow (insert 1 (Tm (Z x) q)) := ⟨0, by rintro t (rfl | ht); exacts [zero_le_one, ht.1.1]⟩
    simp only [mem_preimage, mem_Iio, mem_union, mem_ofPred_eq, mem_iUnion, mem_inter_iff]
    unfold tF
    rw [csInf_lt_iff hb (insert_nonempty _ _)]
    constructor
    · rintro ⟨t, rfl | ht, h⟩
      · exact Or.inl h
      · by_cases h0 : 1 < a
        · exact Or.inl h0
        · obtain ⟨r, h1, h2⟩ := exists_rat_btwn h
          exact Or.inr ⟨r, ⟨h2, ht.1.1.trans_lt h1, h2.le.trans (not_lt.1 h0)⟩, t, ⟨ht.1.1, h1.le⟩, ht.2⟩
    · rintro (h | ⟨r, ⟨h1, h2, h3⟩, t, ht, h4⟩)
      · exact ⟨1, mem_insert _ _, h⟩
      · exact ⟨t, Or.inr ⟨⟨ht.1, ht.2.trans h3⟩, h4⟩, ht.2.trans_lt h1⟩
  rw [e]
  refine (MeasurableSet.const _).union (MeasurableSet.iUnion fun r => ?_)
  by_cases h : (0 : ℝ) < r
  · exact (MeasurableSet.const _).inter (meas_hit hZ (hZ .left) h)
  · convert MeasurableSet.empty (α := Ω)
    exact eq_empty_of_forall_notMem fun x hx => h hx.1.2.1

theorem meas_btw {X : Type} [MeasurableSpace X] {c d : X → Curve} {a b : X → ℝ} (hc : Measurable c) (hd : Measurable d) (ha : Measurable a)
    (hb : Measurable b) : Measurable fun x => (c x).between ((d x).run (a x)) ((d x).run (b x)) := by
  have h1 : Measurable fun x => (d x).run (a x) := Wal.meas_run hd ha
  have h2 : Measurable fun x => (d x).run (b x) := Wal.meas_run hd hb
  let R := fun z : Curve × Sph × Sph => z.1.between z.2.1 z.2.2
  let Q := fun x : X => (c x, (d x).run (a x), (d x).run (b x))
  have hR : Measurable R := N14_1.measurable_between_points
  have hQ : Measurable Q := hc.prodMk (h1.prodMk h2)
  change Measurable (R ∘ Q)
  exact hR.comp hQ

/-- **The part of the curve in the disk of `q`.** -/
def pcs (q : ℂ) (p : BankPair × Curve) : Curve := p.2.between ((p.1 .left).run (tL p.1 q)) ((p.1 .left).run (tF p.1 q))

theorem measurable_pcs (q : ℂ) : Measurable (pcs q) := by
  have hZ : ∀ s, Measurable fun p : BankPair × Curve => p.1 s := fun s => (measurable_pi_apply s).comp measurable_fst
  exact meas_btw (X := BankPair × Curve) (c := fun p => p.2) (d := fun p => p.1 .left) (a := fun p => tL p.1 q) (b := fun p => tF p.1 q)
    measurable_snd (hZ .left) (meas_tL hZ) (meas_tF hZ)

end Meas

/-- **In the disk of a band it is the piece.** -/
theorem pcs_eq {Z : BankPair} {X : Curve} (h : Z.ordered X) {C : Chamber} (hC : C ∈ Z.disks) (hU : C.U ⊆ half) {q : ℂ} (hq : pt q ∈ C.U) (Y : Curve) :
    pcs q (Z, Y) = C.piece Y := by
  have hs := (h.1 .left).1
  have T := two_of (pre_of_ordered h)
  obtain ⟨l, hl, e, he, hle, h1, h2, h3⟩ := edge_times hs hC
  have hr := N57_2Fin.disk_rim h hC
  have hT : Tm Z q = Icc l e := by
    unfold Tm
    rw [vo_eq h hC hU hq]
    ext t
    constructor
    · rintro ⟨ht, h4⟩
      have h5 : (Z .left).run t ∈ (Z .left).trace := ⟨t, ht, rfl⟩
      have h6 : (Z .left).run t ∈ frontier C.U := by
        rw [(N57_2Fin.disk_open hC).frontier_eq]; exact ⟨h4, fun h7 => disjoint_left.1 hr h7 (Or.inl h5)⟩
      have hf : ∀ {x : ℝ}, x ∈ I → (Z .left).firstTime {(Z .left).run x} = x := fun {x} hx =>
        hs (N4_1.firstTime_mem _ _) hx (first_run ⟨x, hx, rfl⟩)
      rcases front_cases hC h6 with h7 | h7 | ⟨r, h7⟩
      · rw [hs ht hl (h7.trans h1.symm)]; exact ⟨le_rfl, hle.le⟩
      · rw [hs ht he (h7.trans h2.symm)]; exact ⟨hle.le, le_rfl⟩
      · cases r with
        | left =>
          rw [h3] at h7
          obtain ⟨x, hx, e4⟩ := h7
          rw [← hs ⟨hl.1.trans hx.1.le, hx.2.le.trans he.2⟩ ht e4]; exact ⟨hx.1.le, hx.2.le⟩
        | right =>
        have h8 := (mem_arc (h.1 .right).1 (hC.2.2.1 .right)).1 (open_sub _ h7)
        have h9 : (Z .left).run t ∈ Z.contacts := ⟨h5, across_sub hC (open_sub _ h7)⟩
        have a1 := (T.side hC.2.1 h9 (r := .left) h8.1).2.2
        have a2 := (T.side h9 hC.1 (r := .left) h8.2).2.2
        rw [← h1, hf hl, hf ht] at a1
        rw [← h2, hf he, hf ht] at a2
        exact ⟨a1, a2⟩
    · intro ht
      refine ⟨⟨hl.1.trans ht.1, ht.2.trans he.2⟩, frontier_subset_closure ?_⟩
      have h0 := hC
      obtain ⟨-, -, -, k, hk, hkb⟩ := h0
      have hfr := (N38_1Fin.frontier_strip hk).1
      rcases ht.1.eq_or_lt with e4 | e4
      · rw [← e4, h1, hfr]; exact ⟨pt 0, by rw [← N7_3Fin.realPt_zero]; exact N47_2Fin.realPt_front 0, hk.1.2.1⟩
      rcases ht.2.eq_or_lt with e5 | e5
      · rw [e5, h2, hfr]; exact ⟨pole, N17_2Far.pole_mem_frontier, hk.1.2.2⟩
      · have h5 : (Z .left).run t ∈ (Z.across C .left).openTrace := by rw [h3]; exact ⟨t, ⟨e4, e5⟩, rfl⟩
        rw [← hkb .left] at h5
        obtain ⟨x, ⟨y, hy, rfl⟩, e6⟩ := h5
        rw [← e6, hfr]; exact ⟨_, N47_2Fin.realPt_front y, rfl⟩
  have e1 : tL Z q = e := by
    unfold tL; rw [hT]
    refine IsLUB.csSup_eq ⟨?_, fun b hb => hb (Or.inr ⟨hle.le, le_rfl⟩)⟩ (insert_nonempty _ _)
    rintro t (rfl | ht); exacts [he.1, ht.2]
  have e2 : tF Z q = l := by
    unfold tF; rw [hT]
    refine IsGLB.csInf_eq ⟨?_, fun b hb => hb (Or.inr ⟨le_rfl, hle.le⟩)⟩ (insert_nonempty _ _)
    rintro t (rfl | ht); exacts [hl.2, ht.1]
  unfold pcs Chamber.piece
  rw [e1, e2, h1, h2]

end IGBlueprint.Lib.N49_5Fin

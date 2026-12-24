import IGBlueprint.Lib.N78_MxjLif
import IGBlueprint.Lib.N78_MwcLft
import IGBlueprint.Lib.N78_MwdTxt

/-!
# Node 78.1, `CrossStep`

`pair_crosses`: the pair of curves of two lifts is a crossing pair (`N78_CrossPath.crossing_of_lifts`, with the pair named). `cross_lift`: the two paths of a crossing
pair are curves of lifts. `crossStep`: the lift of the held path serves for the second pair; the lift of the path which is drawn again ends at the same height
as the old one, since both are less than one turn away from the held one and the two disk angles are the same up to turns.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex
open scoped Real

namespace IGBlueprint.Lib.N78_Mxj
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.E3
open IGBlueprint.Lib.N78_CrossPath (Lifted Ordering liftCurve liftCurve_props append_lifted startPt)
open IGBlueprint.Lib.N78_SexFin (CutOf PairOf)
open IGBlueprint.Lib.N78_Mwd (Nice CrossStep)

attribute [-instance] IGBlueprint.curveTopology

variable {I : AnnularCut} {x y B : DirectedPair} {a b : Passage} {s : ℝ}

/-- The curves of two ordered lifts are a crossing pair. -/
theorem pair_crosses (hI : I.marked) {a₁ a₂ b₁ b₂ : ℝ} {β₁ β₂ : ℝ → ℂ} (h₁ : Lifted I false x.1 a₁ a₂ β₁) (h₂ : Lifted I true x.2 b₁ b₂ β₂)
    (hbase : ∀ u ∈ Ioc (0:ℝ) 1, ∀ y ∈ Icc (I.force - fullTurn) I.force, β₁ u ≠ (y : ℂ) * Complex.I) (hord : Ordering I β₁ β₂) :
    crossProp I x (liftCurve β₁, liftCurve β₂) := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hmk : I.logPoint (I.driver * Complex.I) = I.stub.finish := hI.2.2.2.2.2.1
  obtain ⟨s1, st1, fin1, tr1, ft1, off1, map1, ran1⟩ := liftCurve_props hm h₁
  obtain ⟨s2, st2, fin2, tr2, ft2, off2, map2, ran2⟩ := liftCurve_props hm h₂
  have nopole : ∀ (s : Bool) (β : ℝ → ℂ), (liftCurve β).start = I.start s →
      (liftCurve β).trace \ {(liftCurve β).start} ⊆ (fun u => pt (β u)) '' Ioc 0 1 → pole ∉ (liftCurve β).trace := by
    intro s β hst hran hp
    by_cases h : pole = (liftCurve β).start
    · rw [hst] at h; exact OnePoint.infty_ne_coe _ h
    · obtain ⟨u, -, e⟩ := hran ⟨hp, h⟩
      exact OnePoint.coe_ne_infty _ e
  have I0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have run1 : x.1.run a₁ = startPt I false := by
    have := h₁.reads 0 I0
    rw [mul_zero, add_zero, h₁.start] at this
    rw [← this]; exact hmk
  have run2 : x.2.run b₁ = startPt I true := by
    have := h₂.reads 0 I0
    rw [mul_zero, add_zero, h₂.start] at this
    exact this.symm
  refine ⟨⟨⟨fun s => ?_, ?_, hord⟩, ?_, ?_⟩, nopole false β₁ st1 ran1, nopole true β₂ st2 ran2, ⟨?_, st1⟩, ⟨?_, st2⟩, ?_, ?_⟩
  · cases s
    · exact ⟨s1, st1, fin1 ▸ ⟨β₁ 1, h₁.finish, rfl⟩, tr1, ft1, off1⟩
    · exact ⟨s2, st2, fin2 ▸ ⟨β₂ 1, h₂.finish, rfl⟩, tr2, ft2, off2⟩
  · refine disjoint_left.2 ?_
    rintro z hz ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    obtain ⟨u, hu, e⟩ := ran1 hz
    exact hbase u hu v hv (OnePoint.coe_injective e)
  · show (liftCurve β₁).finish ∈ I.receive false
    rw [fin1]; exact h₁.lands
  · show (liftCurve β₂).finish ∈ I.receive true
    rw [fin2]; exact h₂.lands
  · show (liftCurve β₁).map (I.logPoint ∘ value) = x.1.part (x.1.firstTime {startPt I false}) (x.1.firstTime (frontier I.outer.region))
    rw [← h₁.first, ← h₁.exit, map1]
  · show (liftCurve β₂).map (I.logPoint ∘ value) = x.2.part (x.2.firstTime {startPt I true}) (x.2.firstTime (frontier I.outer.region))
    rw [← h₂.first, ← h₂.exit, map2]
  · show ((liftCurve β₁).map (I.logPoint ∘ value)).join (I.outer.paths.1.between ((liftCurve β₁).map (I.logPoint ∘ value)).finish pole) =
      x.1.after (x.1.through {((liftCurve β₁).map (I.logPoint ∘ value)).start})
    rw [map1]
    have e := append_lifted h₁ run1
    simp only [Bool.false_eq_true, ↓reduceIte] at e
    exact e
  · show ((liftCurve β₂).map (I.logPoint ∘ value)).join (I.outer.paths.2.between ((liftCurve β₂).map (I.logPoint ∘ value)).finish pole) =
      x.2.after (x.2.through {((liftCurve β₂).map (I.logPoint ∘ value)).start})
    rw [map2]
    have e := append_lifted h₂ run2
    simp only [↓reduceIte] at e
    exact e

/-- The lifts of the two paths of a crossing pair. -/
theorem cross_lift (hC : CutOf I x.1 s) (hP : PairOf a b x s) (h : crossProp I x B)
    (t1 : x.1.part (x.1.firstTime (frontier I.outer.region)) 1 = I.outer.paths.1.between (x.1.run (x.1.firstTime (frontier I.outer.region))) pole)
    (t2 : x.2.part (x.2.firstTime (frontier I.outer.region)) 1 = I.outer.paths.2.between (x.2.run (x.2.firstTime (frontier I.outer.region))) pole) :
    ∃ (r₁ r₂ : ℝ) (β₁ β₂ : ℝ → ℂ), Lifted I false x.1 r₁ (x.1.firstTime (frontier I.outer.region)) β₁ ∧
      Lifted I true x.2 r₂ (x.2.firstTime (frontier I.outer.region)) β₂ ∧ B.1 = liftCurve β₁ ∧ B.2 = liftCurve β₂ ∧
      ∀ u ∈ Ioc (0:ℝ) 1, ∀ v ∈ Icc (I.force - fullTurn) I.force, β₁ u ≠ (v : ℂ) * Complex.I := by
  obtain ⟨g1, g2⟩ := N78_LshFin.good_of h
  obtain ⟨⟨⟨h1, h2, -⟩, r1, r2⟩, -, -, l1, l2, -⟩ := h
  obtain ⟨ca, cb⟩ := N77_2Fin.cuts_of_ordered hP.lifts
  obtain ⟨-, _, -, k1⟩ := N78_OlfFin.clock_of ca hP.lifts.1
  obtain ⟨-, _, -, k2⟩ := N78_OlfFin.clock_of cb hP.lifts.2.1
  obtain ⟨β₁, θ, L1, e1, R⟩ := N78_Mwc.lifted_of (s := false) hC.marked hC.sep hC.marks hP.first (N78_Mwc.runs_of ca.line k1) g1 (h1 false).2.2.2.2.2 l1 r1
    (by simpa using t1)
  obtain ⟨β₂, -, L2, e2, -⟩ := N78_Mwc.lifted_of (s := true) hC.marked hC.sep hC.marks hP.second (N78_Mwc.runs_of cb.line k2) g2 (h1 true).2.2.2.2.2 l2 r2
    (by simpa using t2)
  refine ⟨_, _, β₁, β₂, L1, L2, e1, e2, fun u hu v hv e => ?_⟩
  have huI := Ioc_subset_Icc_self hu
  have h3 := R.run u huI
  refine disjoint_left.1 h2 ⟨⟨θ u, R.maps huI, rfl⟩, fun h4 => ?_⟩ ⟨_, ⟨v, hv, rfl⟩, by rw [h3, e]⟩
  have h5 := g1.simple (R.maps huI) ⟨le_rfl, zero_le_one⟩ h4
  rw [← R.zero] at h5
  exact hu.1.ne' (R.mono.injOn huI ⟨le_rfl, zero_le_one⟩ h5)

/-- The order at the outer edge for the two lifts of a pair. -/
theorem ends_order (hC : CutOf I x.1 s) (hP : PairOf a b x s) {a₁ a₂ b₁ b₂ : ℝ} {β₁ β₂ : ℝ → ℂ} (h₁ : Lifted I false x.1 a₁ a₂ β₁)
    (h₂ : Lifted I true x.2 b₁ b₂ β₂) : Ordering I β₁ β₂ ∧ (β₂ 1).im - (β₁ 1).im ∈ Ioo 0 fullTurn := by
  have h := N78_SexFin.orderStep I x a b s hC hP _ _ _ _ _ _ h₁ h₂
  exact ⟨h, N78_SexFin.edge_order hC.marked.2.2.2.1 h₁ h₂ h⟩

/-- What is used of the paths of a pair at the observed line. -/
structure Joins (I : AnnularCut) (x : DirectedPair) (τ₁ τ₂ : ℝ) : Prop where
  fst : Leave I.outer.region x.1 τ₁
  snd : Leave I.outer.region x.2 τ₂
  tail₁ : x.1.part τ₁ 1 = I.outer.paths.1.between (x.1.run τ₁) pole
  tail₂ : x.2.part τ₂ 1 = I.outer.paths.2.between (x.2.run τ₂) pole

theorem Joins.lifts {τ₁ τ₂ : ℝ} (J : Joins I x τ₁ τ₂) (hC : CutOf I x.1 s) (hP : PairOf a b x s) (h : crossProp I x B) :
    ∃ (r₁ r₂ : ℝ) (β₁ β₂ : ℝ → ℂ), Lifted I false x.1 r₁ τ₁ β₁ ∧ Lifted I true x.2 r₂ τ₂ β₂ ∧ B.1 = liftCurve β₁ ∧ B.2 = liftCurve β₂ ∧
      ∀ u ∈ Ioc (0:ℝ) 1, ∀ v ∈ Icc (I.force - fullTurn) I.force, β₁ u ≠ (v : ℂ) * Complex.I := by
  have h1 := J.fst.exit
  have h2 := J.snd.exit
  have := cross_lift hC hP h (by rw [h1]; exact J.tail₁) (by rw [h2]; exact J.tail₂)
  rwa [h1, h2] at this

variable {a' b' : Passage} {τ₁ τ₂ θ₁ θ₂ σ σ' : ℝ}

/-- The second path is drawn again. -/
theorem cross_second (hC : CutOf I x.1 s) (hP : PairOf a b x s) (J : Joins I x τ₁ τ₂) (hCy : CutOf I y.1 s) (hPy : PairOf a' b' y s) (Jy : Joins I y θ₁ θ₂)
    (htip : (orderedPrefix y.1 s).finish ∉ y.2.trace) (hone : ∃ t : ℝ, y.2.times (startPt I true) = {t}) (hh : y.1 = x.1)
    (hσ : σ ∈ Ico 0 τ₂) (hσ' : σ' ∈ Ico 0 θ₂) (ht : y.2.part σ' 1 = x.2.part σ 1) (h : crossProp I x B) :
    ∃ B' : DirectedPair, crossProp I y B' ∧ B'.1 = B.1 := by
  have hmk := hC.marked
  obtain ⟨r₁, r₂, β₁, β₂, L1, L2, e1, e2, hbase⟩ := J.lifts hC hP h
  have O := (ends_order hC hP L1 L2).2
  obtain ⟨L, hL, hlim⟩ := arrives hmk L2 (N78_OlfFin.times_lt hmk hC.marks L2)
  obtain ⟨n, t₁, β, l, hn⟩ := second_lift hCy hPy htip hone Jy.snd Jy.tail₂ (tail_limit J.snd Jy.snd hσ hσ' ht hlim) (by rw [hL]; exact L2.lands.2)
  rw [hL] at hn
  have L0 : Lifted I false y.1 r₁ τ₁ β₁ := by rw [hh]; exact L1
  have O' := (ends_order (offs_cut hCy true _) hPy (offs_held (m := true) L0 _) l).2
  have h0 : n = 0 := same_end hmk hn (abs_lt.2 ⟨by linarith [O.2, O'.1], by linarith [O.1, O'.2]⟩)
  rw [h0, add_zero, offs_self] at l
  exact ⟨_, pair_crosses hmk L0 l hbase (ends_order hCy hPy L0 l).1, e1.symm⟩

/-- The first path is drawn again. -/
theorem cross_first (hC : CutOf I x.1 s) (hP : PairOf a b x s) (J : Joins I x τ₁ τ₂) (hCy : CutOf I y.1 s) (hPy : PairOf a' b' y s) (Jy : Joins I y θ₁ θ₂)
    (hh : y.2 = x.2) (hσ : σ ∈ Ico 0 τ₁) (hσ' : σ' ∈ Ico 0 θ₁) (ht : y.1.part σ' 1 = x.1.part σ 1) (h : crossProp I x B) :
    ∃ B' : DirectedPair, crossProp I y B' ∧ B'.2 = B.2 := by
  have hmk := hC.marked
  obtain ⟨r₁, r₂, β₁, β₂, L1, L2, e1, e2, -⟩ := J.lifts hC hP h
  have O := (ends_order hC hP L1 L2).2
  obtain ⟨L, hL, hlim⟩ := arrives hmk L1 (N78_OlfFin.times_lt hmk hC.marks L1)
  obtain ⟨n, t₁, β, l, hn, hb⟩ := first_lift hCy hPy Jy.fst Jy.tail₁ (tail_limit J.fst Jy.fst hσ hσ' ht hlim) (by rw [hL]; exact L1.lands.2)
  rw [hL] at hn
  have L0 : Lifted I true y.2 r₂ τ₂ β₂ := by rw [hh]; exact L2
  have O' := (ends_order (offs_cut hCy false _) hPy l (offs_held (m := false) L0 _)).2
  have h0 : n = 0 := same_end hmk hn (abs_lt.2 ⟨by linarith [O.1, O'.2], by linarith [O.2, O'.1]⟩)
  rw [h0, add_zero, offs_self] at l
  exact ⟨_, pair_crosses hmk l L0 hb (ends_order hCy hPy l L0).1, e2.symm⟩

theorem joins_of {e : Exp} {δ : Decor} {γ : Ray × Ray} {o : OuterObservation} (hB : Base e x γ) (ho : obs e δ x γ = o) (hI : I.outer = o) (hM : I.outer.good) :
    Joins I x (arrive e x γ false) (arrive e x γ true) := by
  have hM' : (obs e δ x γ).good := by rw [ho, ← hI]; exact hM
  have h1 := leave_first hB hM'
  have h2 := leave_second hB hM'
  have h3 := N78_FlfFin.tail_line hB hM'
  have h4 := N78_SexFin.tail_second hB hM'
  rw [ho, ← hI] at h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

/-- **`CrossStep`.** -/
theorem crossStep : CrossStep := by
  intro e δ u j k x y γ σ σ' hx hy hbx hby hobs hheld hstub hσ hσ' htail I B hcut hB
  obtain ⟨hIo, hIs, hIt, hmk, hsep, hst, -⟩ := hcut
  have hC : CutOf I x.1 (u - (k : ℝ)) := ⟨hIs, hIt, hmk, hsep, hst⟩
  have hCy : CutOf I y.1 (u - (k : ℝ)) := ⟨hIs.trans hstub.symm, hIt, hmk, hsep, hst⟩
  have hP : PairOf (liftA x) (liftB x) x (u - (k : ℝ)) := ⟨hx.first, hx.second, hx.geo, hx.tip k, hx.lifts⟩
  have hPy : PairOf (liftA y) (liftB y) y (u - (k : ℝ)) := ⟨hy.first, hy.second, hy.geo, hy.tip k, hy.lifts⟩
  have J := joins_of (I := I) hbx rfl hIo hmk.1
  have Jy := joins_of (I := I) hby hobs hIo hmk.1
  cases j with
  | false => exact cross_second hC hP J hCy hPy Jy (hy.off k) (hy.once k I hCy) hheld hσ hσ' htail hB
  | true => exact cross_first hC hP J hCy hPy Jy hheld hσ hσ' htail hB

end IGBlueprint.Lib.N78_Mxj

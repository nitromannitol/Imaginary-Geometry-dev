import IGBlueprint.Lib.N11_4SdyVal
import IGBlueprint.Lib.N15_3Up
import IGBlueprint.Lib.N1_1Pass

/-!
# Node 11.4, `StayStep`: almost surely the walks follow their banks

`meas_stick`: the event `Stick` is Borel. `stickStep`: it holds for almost every pair of walks beside a middle. `ae_stay`: the same for
the walk of a strand.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory

namespace IGBlueprint.Lib.N11_4Sdy

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N7_3Fin
open IGBlueprint.Lib.N11_4Sdj (side1_of dch dch_cht down_trace meas_wmap)
open IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4

/-- A closed set with the rational points of an interval contains the interval. -/
theorem rat_icc {S : Set ℝ} (hS : IsClosed S) {x y : ℝ} (hxy : x < y) (h : ∀ q : ℚ, (q : ℝ) ∈ Icc x y → (q : ℝ) ∈ S) : Icc x y ⊆ S := by
  have h3 : Ioo x y ⊆ closure (Ioo x y ∩ range ((↑) : ℚ → ℝ)) := Rat.denseRange_cast.open_subset_closure_inter isOpen_Ioo
  rw [← closure_Ioo hxy.ne]
  refine closure_minimal (h3.trans (closure_minimal ?_ hS)) hS
  rintro _ ⟨hq, q, rfl⟩
  exact h q ⟨hq.1.le, hq.2.le⟩

theorem vis_closed (a c : Curve) : IsClosed {u : ℝ | a.run u ∈ c.trace} :=
  (N9_8.isClosed_trace c).preimage (N17_2Window.continuous_run a)

theorem stick_iff {e : End} {d : ℝ} {a c : Curve} : Stick e d a c ↔ ∀ r t : ℚ, (0 < (r : ℝ) ∧ (r : ℝ) < t ∧ (t : ℝ) ≤ 1) →
    Disjoint (a.part 0 t).trace (e.near d)ᶜ → (∀ u : ℚ, (u : ℝ) ∈ Icc (r : ℝ) t → a.run u ∈ c.trace) →
      ∀ u : ℚ, (u : ℝ) ∈ Icc (0 : ℝ) r → a.run u ∈ c.trace := by
  have tr : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (Disjoint (a.part 0 t).trace (e.near d)ᶜ ↔ ∀ u ∈ Icc 0 t, a.run u ∈ e.near d) := fun t h0 h1 => by
    rw [N15_1.trace_part a le_rfl h0 h1, disjoint_compl_right_iff_subset, image_subset_iff]; rfl
  constructor
  · intro h r t ⟨h0, h1, h2⟩ hn hi u hu
    exact h r t h0 h1 h2 ((tr t (h0.trans h1).le h2).1 hn) (rat_icc (vis_closed a c) h1 hi) u hu
  · intro h r t h0 h1 h2 hn hi u hu
    obtain ⟨r', a1, a2⟩ := exists_rat_btwn h1
    obtain ⟨t', a3, a4⟩ := exists_rat_btwn a2
    have b0 := h0.trans a1
    have b2 := a4.le.trans h2
    exact rat_icc (vis_closed a c) b0 (h r' t' ⟨b0, a3, b2⟩ ((tr t' (b0.trans a3).le b2).2 fun u hu => hn u ⟨hu.1, hu.2.trans a4.le⟩)
      fun u hu => hi u ⟨a1.le.trans hu.1, hu.2.trans a4.le⟩) ⟨hu.1, hu.2.trans a1.le⟩

theorem meas_to {X : Type} [MeasurableSpace X] {p q : X → Prop} (hp : MeasurableSet {x | p x}) (hq : MeasurableSet {x | q x}) :
    MeasurableSet {x | p x → q x} := by
  have : {x | p x → q x} = {x | p x}ᶜ ∪ {x | q x} := by ext x; simp [imp_iff_not_or]
  rw [this]; exact hp.compl.union hq

/-- **The event is Borel.** -/
theorem meas_stick (e : End) (d : ℝ) : MeasurableSet {z : Curve × Curve | Stick e d z.1 z.2} := by
  have h : ∀ u : ℝ, MeasurableSet {z : Curve × Curve | z.1.run u ∈ z.2.trace} := fun u => N15_3.measurableSet_mem_trace (N1_1.measurable_run u)
  have h' : ∀ I : Set ℝ, MeasurableSet {z : Curve × Curve | ∀ u : ℚ, (u : ℝ) ∈ I → z.1.run u ∈ z.2.trace} := fun I => by
    have e : {z : Curve × Curve | ∀ u : ℚ, (u : ℝ) ∈ I → z.1.run u ∈ z.2.trace} =
        ⋂ u : ℚ, {z : Curve × Curve | (u : ℝ) ∈ I → z.1.run u ∈ z.2.trace} := by ext z; simp only [mem_iInter, mem_ofPred_eq]
    rw [e]
    exact MeasurableSet.iInter fun u => N11_4.measurableSet_imp _ (h u)
  have hn : ∀ t : ℝ, MeasurableSet {z : Curve × Curve | Disjoint (z.1.part 0 t).trace (e.near d)ᶜ} := fun t =>
    ((N1_1.measurable_part_at t).comp measurable_fst)
      (N4_1.measurableSet_disjoint_trace (N12_2Fin.near_open e d).isClosed_compl.isCompact)
  have e1 : {z : Curve × Curve | Stick e d z.1 z.2} = ⋂ r : ℚ, ⋂ t : ℚ, {z : Curve × Curve | (0 < (r : ℝ) ∧ (r : ℝ) < t ∧ (t : ℝ) ≤ 1) →
      Disjoint (z.1.part 0 t).trace (e.near d)ᶜ → (∀ u : ℚ, (u : ℝ) ∈ Icc (r : ℝ) t → z.1.run u ∈ z.2.trace) →
        ∀ u : ℚ, (u : ℝ) ∈ Icc (0 : ℝ) r → z.1.run u ∈ z.2.trace} := by
    ext z; simp only [mem_iInter, mem_ofPred_eq, stick_iff]
  rw [e1]
  exact MeasurableSet.iInter fun r => MeasurableSet.iInter fun t => N11_4.measurableSet_imp _ (meas_to (hn t) (meas_to (h' _) (h' _)))

/-- **Almost surely the two walks beside a middle follow their banks to an end without a stroke.** -/
theorem stickStep {k : ℝ} (hk : ordinary k) {P : Profile} (hp : P.valid) (h1 : P.one = none) (s : Side) {x : Curve} (hx : Middle x) {d : ℝ}
    (hd : P.clearEnds d) : ∀ᵐ y ∂P.sideKernel k s x,
      (End.top.wallValue (P.wall s) ≤ 0 → Stick .top d (End.top.outward (alongRay s)) y.1) ∧
      (0 ≤ End.bottom.wallValue (P.wall s) → Stick .bottom d y.1 y.2) := by
  have e1 : P.sideKernel k s x = bufferedWalks k s (P.wall s) x := ite_eq_left (Or.inl h1)
  set D := (incident x s.sign).chart with hD
  set u := (P.wall s).inSide (incident x s.sign) with hu
  have huv : u.valid := N9_4Fin.inSide_valid hx (hp.1 s)
  have hB : N8_1Fin.Base k s u := N8_1Fin.base_of (fun k s u hk hu => N7_3.n7_3_strict k s u hk hu) hk huv
  have hDc : ContinuousOn D (closure half) := (N10_7Fin.exists_disk hx s).elim fun T h => h.1.cht.cont
  have h73 := (N7_3.n7_3_strict k s u hk huv).2.2.1
  set S : Set WalkPair := {y | End.top.wallValue (P.wall s) ≤ 0 → Stick .top d (End.top.outward (alongRay s)) y.1} ∩
    {y | 0 ≤ End.bottom.wallValue (P.wall s) → Stick .bottom d y.1 y.2} with hS
  have mS : MeasurableSet S := (N11_4.measurableSet_imp _ ((measurable_const.prodMk measurable_fst) (meas_stick _ _))).inter
    (N11_4.measurableSet_imp _ (meas_stick _ _))
  have mw := meas_wmap hDc
  have hP : IsProbabilityMeasure ((passWord k s u).field k) := N7_1F.isProb_word k _
  have r1 : ∀ᵐ h ∂(passWord k s u).field k, Regular (pas k s (fun _ => u) id h) :=
    ae_regular' hk (Eventually.of_forall fun _ => huv) (first (s := s) hk huv)
  have r2 := ae_regular' hk (ae_flip_valid hk (Eventually.of_forall fun _ => huv) (first (s := s) hk huv))
    (second hk (Eventually.of_forall fun _ => huv) (first (s := s) hk huv))
  have key : ∀ᵐ y ∂P.sideKernel k s x, y ∈ S := by
    rw [e1, N9_4Fin.buf_eq hB]
    refine (ae_map_iff (p := (· ∈ S)) mw.aemeasurable mS).2 ((ae_map_iff (p := fun ab => N9_4Fin.wmap D ab ∈ S)
      (N8_1Fin.dbl_of hB).meas (mw mS)).2 ?_)
    filter_upwards [h73, r1, r2] with h hh q1 q2
    have g1 : (upPass k s u h).good := hh.1
    have g2 : (upPass k s u h).down.good := hh.2.1
    have c1 : (upPass k s u h).arc.trace ⊆ closure half := g1.2.1.2.2
    have c2 : (upPass k s u h).downArc.trace ⊆ closure half := by
      rw [down_trace g1 g2]
      exact image_subset_iff.2 fun q hq => (dch_cht g1).maps (g2.2.1.2.2 hq)
    have e2 : N9_4Fin.wmap D (bothPasses k s u h) = ((upPass k s u h).arc.map D, (upPass k s u h).downArc.map D) :=
      Prod.ext (N9_4Fin.map_fold c1) (N9_4Fin.map_fold c2)
    rw [e2]
    exact stick_pair (p := upPass k s u h) hp hd hx hk rfl huv q1 q2 g1 g2
  exact key

variable {A : Scheme} {Φ : Strand A}

/-- **The walk of a strand follows its bank.** -/
theorem ae_stay (hk : ordinary Φ.k) (hp : Φ.p.valid) (hw : Φ.p.one = none) {x : Curve} (hx : Middle x) {d : ℝ} (hd : Φ.p.clearEnds d) :
    ∀ᵐ y ∂Φ.pre x, ∀ᵐ c ∂Φ.run x y,
      (Φ.i = true → End.top.wallValue Φ.u ≤ 0 → Stick .top d (End.top.outward (alongRay Φ.s)) c) ∧
      (Φ.i = false → 0 ≤ End.bottom.wallValue Φ.u → Stick .bottom d y c) := by
  have : IsProbabilityMeasure (Φ.p.sideKernel Φ.k Φ.s x) := N7_4Fin.sidek_prob x
  have h := stickStep hk hp hw Φ.s hx hd
  cases hi : Φ.i
  · have hrun : ∀ y, Φ.run x y = (Φ.p.sideKernel Φ.k Φ.s x).condKernel y := fun y => by unfold Strand.run; rw [hi]; rfl
    have hpre : Φ.pre x = ((Φ.p.sideKernel Φ.k Φ.s x).map Prod.fst).restrict (FirstTest Φ.C Φ.p Φ.L Φ.D Φ.s) := by
      unfold Strand.pre; rw [hi]; rfl
    have dis : (Φ.p.sideKernel Φ.k Φ.s x).map Prod.fst ⊗ₘ (Φ.p.sideKernel Φ.k Φ.s x).condKernel = Φ.p.sideKernel Φ.k Φ.s x :=
      Measure.disintegrate _ _
    rw [← dis] at h
    rw [hpre]
    filter_upwards [ae_restrict_of_ae (Measure.ae_ae_of_ae_compProd h)] with y h1
    rw [hrun]
    filter_upwards [h1] with c h2
    exact ⟨fun h => absurd h (by decide), fun _ => h2.2⟩
  · have hrun : ∀ y, Φ.run x y = (Φ.p.sideKernel Φ.k Φ.s x).map Prod.fst := fun y => by unfold Strand.run; rw [hi]; rfl
    refine Eventually.of_forall fun y => ?_
    rw [hrun]
    have h1 : ∀ᵐ c ∂(Φ.p.sideKernel Φ.k Φ.s x).map Prod.fst, c ∈ {c : Curve | End.top.wallValue Φ.u ≤ 0 →
        Stick .top d (End.top.outward (alongRay Φ.s)) c} :=
      (ae_map_iff (p := fun c => c ∈ {c : Curve | End.top.wallValue Φ.u ≤ 0 → Stick .top d (End.top.outward (alongRay Φ.s)) c})
        measurable_fst.aemeasurable (N11_4.measurableSet_imp _ ((measurable_const.prodMk measurable_id) (meas_stick _ _)))).2
        (h.mono fun y h => h.1)
    filter_upwards [h1] with c h2
    exact ⟨fun _ => h2, fun h => absurd h (by decide)⟩

end IGBlueprint.Lib.N11_4Sdy

end

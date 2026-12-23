import IGBlueprint.QScratch.E4Good1
import IGBlueprint.QScratch.E4Side
import IGBlueprint.QScratch.E4Arrive
import IGBlueprint.Lib.N1_2Mark
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.ReImTopology
import IGBlueprint.Lib.N21_3ExtLog
import Mathlib.Analysis.Complex.RemovableSingularity
import IGBlueprint.Lib.ArcNonconstancy

/-!
`goodOn_of_trueData` (PiecesData) from geometric statements, sorried here:

* `arrival_dir` (proved, from `E4Arrive`): where path `j` lands, the line runs in the direction of its receiver. From it
  and `E4Side`, `receiver_arc` is proved: the receiver of line `j` is one open arc of the circle (and its turns), it runs over the middle
  of the free arc, and path `j`, read in the disk chart, lands in it.
* `boundary_steps` (almost surely, the ray fact): the outer datum is a finite step function.
* `heights_of_stepped`: then on the receivers the marks show the height of a line of the right colour.

Proved from them: the receivers are not empty, their order with the offsets, the arrival, and `GoodOn`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3

/-- Each line of an outcome on `Base`, with its free arc, is in the setting of `E4Side`. -/
theorem side_setting (e : Exp) (x : DirectedPair) (γ : Ray × Ray) (h : Base e x γ) (j : Bool) :
    let m := (line e x γ false, line e x γ true)
    E4Side.Setting (Datum.bare e m).diskChart (Datum.bare e m).region (Datum.lineOf m j)
      (Datum.lineOf m (!j)).trace ((e.2.2.2.2 j).1 : ℝ) ((e.2.2.2.2 j).2 : ℝ) := by
  intro m
  have hline : ∀ i, Datum.lineOf m i = line e x γ i := fun i => by cases i <;> rfl
  set δ0 : Decor := ⟨fun _ _ => (fun _ => (0, 0), [], fun _ => 0),
    fun _ => Classical.choice ⟨(0 : PlaneField)⟩⟩ with hδ0
  obtain ⟨-, -, hz, hext, -⟩ := chart_of_base e δ0 x γ h
  rw [diskChart_obs] at hz hext
  change Extended (Datum.bare e m).diskChart disc (Datum.bare e m).region at hext
  obtain ⟨-, -, -, -, -, -, hj, -⟩ := h
  obtain ⟨-, -, -, -, -, -, -, -, -, hF, htimes, -, ⟨t1, ht1, -⟩, -, hIcc, hdis, hfree, -, -⟩ := hj j
  have hab : ((e.2.2.2.2 j).1 : ℝ) < ((e.2.2.2.2 j).2 : ℝ) := ht1.1.trans ht1.2
  have h0 : pt 0 ∈ (Datum.bare e m).region := by
    have := hext.1.2.2.1.mapsTo (show pt 0 ∈ disc from mem_image_of_mem pt (Metric.mem_ball_self one_pos))
    rwa [hz] at this
  have hcl : ∀ i, IsClosed (Datum.lineOf m i).trace := fun i =>
    (isCompact_Icc.image_of_continuousOn (IGBlueprint.Lib.N1_2.continuousOn_run _)).isClosed
  have hUsub : (Datum.bare e m).region ⊆ (m.1.trace ∪ m.2.trace)ᶜ := connectedComponentIn_subset _ _
  have hunion : ∀ p, p ∈ m.1.trace ∪ m.2.trace ↔
      p ∈ (Datum.lineOf m j).trace ∨ p ∈ (Datum.lineOf m (!j)).trace := fun p => by
    cases j
    · exact Iff.rfl
    · exact or_comm
  refine
    { ext := hext
      zero := hz
      zeroU := h0
      off := fun p hp => not_or.1 fun hc => hUsub hp ((hunion p).2 hc)
      bdry := fun y => (hunion _).1 ?_
      closedB := hcl _
      α0 := (hIcc ⟨le_rfl, hab.le⟩).1
      β1 := (hIcc ⟨hab.le, le_rfl⟩).2
      free := ?_
      offB := ?_
      finish := ?_
      last := ?_ }
  · have hFc : IsClosed (m.1.trace ∪ m.2.trace) := (hcl false).union (hcl true)
    refine IGBlueprint.Lib.ArcNonconstancy.mapsTo_of_isComp hFc ⟨pt 0, hUsub h0, rfl⟩ hext
      (mem_image_of_mem pt ?_)
    exact mem_sphere_zero_iff_norm.2 (E4Side.norm_cis' y)
  · intro t ht s hs he
    rw [hline] at he
    have : s ∈ (line e x γ j).times ((line e x γ j).run t) := ⟨hs, he⟩
    rw [hfree t ht] at this
    exact this
  · intro t ht
    rw [hline, hline]
    exact disjoint_left.1 hdis (mem_image_of_mem _ ht)
  · rw [hline]
    exact hF
  · intro s hs he
    rw [hline] at he
    have : s ∈ (line e x γ j).times pole := ⟨hs, he⟩
    rw [htimes] at this
    exact this

/-- Path `j` lands at an angle of the circle which shows a point of the free arc of line `j`. -/
theorem arrival_lands (e : Exp) (x : DirectedPair) (γ : Ray × Ray) (h : Base e x γ) (j : Bool) :
    let m := (line e x γ false, line e x γ true)
    0 < arrive e x γ j ∧ ∃ θ : ℝ,
      Datum.edge e m θ ∈ (Datum.lineOf m j).run '' e.arc j ∧
      Tendsto (fun t => InverseOn (Datum.bare e m).diskChart disc ((pr x j).run t))
        (𝓝[<] (arrive e x γ j)) (𝓝 (pt (cis θ))) := by
  intro m
  have hline : Datum.lineOf m j = line e x γ j := by cases j <;> rfl
  have hS := side_setting e x γ h j
  obtain ⟨hx1, hx2, -, -, -, -, hj, -⟩ := h
  obtain ⟨-, -, -, -, -, -, -, hfin, -, -, -, hinU, ⟨t1, ht1, ht1e⟩, -⟩ := hj j
  have hstart : (pr x j).run 0 = pt 0 := by
    cases j
    · exact hx1.1
    · exact hx2.1
  set z := (aux e x γ j).finish with hz
  set T := {t ∈ unitInterval | (pr x j).run t = z} with hT
  have hTne : T.Nonempty := by
    obtain ⟨t, ht, hte⟩ := hfin
    exact ⟨t, ht, hte⟩
  have hTc : IsClosed T :=
    (IGBlueprint.Lib.N1_2.continuousOn_run (pr x j)).preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_singleton
  have harr : arrive e x γ j ∈ T := by
    have hbdd : BddBelow T := ⟨0, fun t ht => ht.1.1⟩
    have e1 : arrive e x γ j = sInf T := by
      change sInf (insert 1 T) = sInf T
      obtain ⟨t, ht⟩ := hTne
      rw [csInf_insert hbdd ⟨t, ht⟩]
      exact min_eq_right ((csInf_le hbdd ht).trans ht.1.2)
    rw [e1]
    exact hTc.csInf_mem hTne hbdd
  have hzline : z = (Datum.lineOf m j).run t1 := by rw [hline, ht1e]
  have hpos : 0 < arrive e x γ j := by
    refine lt_of_le_of_ne harr.1.1 fun e0 => ?_
    have : (pr x j).run 0 = (Datum.lineOf m j).run t1 := by
      rw [← hzline, e0]
      exact harr.2
    rw [hstart] at this
    refine (hS.off _ hS.zeroU).1 ?_
    rw [this]
    exact mem_image_of_mem _ (E4Side.icc_of_J hS ht1)
  have hPc : ContinuousOn (pr x j).run (Icc 0 (arrive e x γ j)) :=
    (IGBlueprint.Lib.N1_2.continuousOn_run (pr x j)).mono (Icc_subset_Icc_right harr.1.2)
  have hU : ∀ t ∈ Ico 0 (arrive e x γ j), (pr x j).run t ∈ (Datum.bare e m).region :=
    fun t ht => hinU (mem_image_of_mem _ ht)
  obtain ⟨θ, hθ, hlim⟩ := E4Side.lands hS hpos hPc hU ht1 (harr.2.trans hzline)
  refine ⟨hpos, θ, ?_, hlim⟩
  exact ⟨t1, ht1, hθ.symm⟩

/-- **The side of arrival.** At the angle where path `j` lands the line runs in the direction of its receiver. The
orientation statement of the two lenses, `arrival_wrong` (E4Arrive). -/
theorem arrival_dir (e : Exp) (x : DirectedPair) (γ : Ray × Ray) (h : Base e x γ) (j : Bool) (θ : ℝ) :
    let m := (line e x γ false, line e x γ true)
    Tendsto (fun t => InverseOn (Datum.bare e m).diskChart disc ((pr x j).run t))
        (𝓝[<] (arrive e x γ j)) (𝓝 (pt (cis θ))) →
      if e.side false then Datum.RunsDown e m j θ else Datum.RunsUp e m j θ := by
  intro m hlim
  have hline : Datum.lineOf m j = line e x γ j := by cases j <;> rfl
  have hS := side_setting e x γ h j
  obtain ⟨hpos, θ', ⟨t1, ht1, ht1e⟩, hlim'⟩ := arrival_lands e x γ h j
  have : (𝓝[<] (arrive e x γ j)).NeBot := inferInstance
  have hθ : pt (cis θ) = pt (cis θ') := tendsto_nhds_unique hlim hlim'
  have h0 : E4Side.cm (Datum.bare e m).diskChart θ = (Datum.lineOf m j).run t1 := by
    refine Eq.trans ?_ ht1e.symm
    exact congrArg (Datum.bare e m).diskChart hθ
  have hinU : ∀ i, (pr x i).run '' Ico 0 (arrive e x γ i) ⊆ (Datum.bare e m).region := by
    intro i
    obtain ⟨-, -, -, -, -, -, hj, -⟩ := h
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hinU, -⟩ := hj i
    exact hinU
  simp only at hS
  rw [hline] at hS h0
  have hwrong := arrival_wrong e x γ h j θ hS rfl hinU hlim
  have hor := E4Side.up_or_down hS ht1 h0
  change (if e.side false then E4Side.Down (Datum.bare e m).diskChart (Datum.lineOf m j) θ
    else E4Side.Up (Datum.bare e m).diskChart (Datum.lineOf m j) θ)
  rw [hline]
  cases hs : e.side false
  · rw [hs] at hwrong
    simp only [Bool.false_eq_true, if_false] at hwrong ⊢
    exact hor.resolve_right hwrong
  · rw [hs] at hwrong
    simp only [if_true] at hwrong ⊢
    exact hor.resolve_left hwrong

/-- **The receiver is one arc.** On `Base` there is an arc `(a, b)` of angles, shorter than a turn, whose turns are the
whole `receiverSet` of line `j`; it shows the point of the line at the middle of the free arc; and path `j`, read in the
disk chart, lands at a point of it. -/
theorem receiver_arc (e : Exp) (x : DirectedPair) (γ : Ray × Ray) (h : Base e x γ) (j : Bool) :
    let m := (line e x γ false, line e x γ true)
    ∃ a b : ℝ, a < b ∧ b - a < fullTurn ∧
      Datum.receiverSet e m j = ⋃ k : ℤ, Ioo (a + fullTurn * k) (b + fullTurn * k) ∧
      (∃ y ∈ Ioo a b, Datum.edge e m y = (Datum.lineOf m j).run (Datum.midTime e j)) ∧
      ∃ θ ∈ Ioo a b, Tendsto (fun t => InverseOn (Datum.bare e m).diskChart disc ((pr x j).run t))
        (𝓝[<] (arrive e x γ j)) (𝓝 (pt (cis θ))) := by
  intro m
  have h2π : (0 : ℝ) < 2 * π := by positivity
  have hS := side_setting e x γ h j
  have hS' := side_setting e x γ h (!j)
  rw [Bool.not_not] at hS'
  obtain ⟨-, θ, hθJ, hlim⟩ := arrival_lands e x γ h j
  have hdir := arrival_dir e x γ h j θ hlim
  obtain ⟨a, b, hab, hlen, hθab, hR, hshow⟩ := E4Side.one_arc hS (s := e.side false) (θ := θ) hdir hθJ
  have hturn : fullTurn = 2 * π := rfl
  have hstrict : b - a < 2 * π := by
    refine lt_of_le_of_ne hlen fun hfull => ?_
    have hrange : ((e.2.2.2.2 (!j)).1 : ℝ) < ((e.2.2.2.2 (!j)).2 : ℝ) := by
      obtain ⟨-, -, -, -, -, -, hj, -⟩ := h
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, ⟨t, ht, -⟩, -⟩ := hj (!j)
      exact ht.1.trans ht.2
    set α' := ((e.2.2.2.2 (!j)).1 : ℝ) with hα'
    set β' := ((e.2.2.2.2 (!j)).2 : ℝ) with hβ'
    have hfront : ∀ u ∈ Ioo α' β', (Datum.lineOf m (!j)).run u ∈ frontier (Datum.bare e m).region := by
      intro u hu
      have hline : Datum.lineOf m (!j) = line e x γ (!j) := by cases j <;> rfl
      obtain ⟨-, -, -, -, -, -, hj, -⟩ := h
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hfr, -⟩ := hj (!j)
      rw [hline]
      exact hfr (mem_image_of_mem _ hu)
    have hangle : ∀ u ∈ Ioo α' β', E4Side.cm (Datum.bare e m).diskChart a = (Datum.lineOf m (!j)).run u := by
      intro u hu
      obtain ⟨y, hy⟩ := E4Side.frontier_shown hS (hfront u hu)
      set k := ⌊(y - a) / (2 * π)⌋ with hk
      have hlo : a + 2 * π * k ≤ y := by
        have := Int.floor_le ((y - a) / (2 * π))
        rw [← hk, le_div_iff₀ h2π] at this
        linarith
      have hhi : y < a + 2 * π * k + 2 * π := by
        have := Int.lt_floor_add_one ((y - a) / (2 * π))
        rw [← hk, div_lt_iff₀ h2π] at this
        linarith
      rcases eq_or_lt_of_le hlo with he | hlt
      · rw [← hy, ← he, E4Side.cm_turn]
      exfalso
      have hmem : y ∈ {z | E4Side.cm (Datum.bare e m).diskChart z ∈
          (Datum.lineOf m j).run '' Ioo ((e.2.2.2.2 j).1 : ℝ) ((e.2.2.2.2 j).2 : ℝ) ∧
          E4Side.Dir (Datum.bare e m).diskChart (Datum.lineOf m j) (e.side false) z} := by
        rw [hR]
        exact mem_iUnion.2 ⟨k, hlt, by linarith⟩
      obtain ⟨t, ht, hte⟩ := hmem.1
      exact hS.offB t ht (by rw [hte, hy]; exact mem_image_of_mem _ (E4Side.icc_of_J hS' hu))
    set u1 := (2 * α' + β') / 3 with hu1
    set u2 := (α' + 2 * β') / 3 with hu2
    have m1 : u1 ∈ Ioo α' β' := ⟨by rw [hu1]; linarith, by rw [hu1]; linarith⟩
    have m2 : u2 ∈ Ioo α' β' := ⟨by rw [hu2]; linarith, by rw [hu2]; linarith⟩
    have := hS'.free u2 m2 u1 (E4Side.icc_of_J hS' m1) ((hangle u1 m1).symm.trans (hangle u2 m2))
    rw [hu1, hu2] at this
    linarith
  refine ⟨a, b, hab, hstrict, hR, ?_, θ, hθab, hlim⟩
  refine hshow (Datum.midTime e j) ?_
  have hrange : ((e.2.2.2.2 j).1 : ℝ) < ((e.2.2.2.2 j).2 : ℝ) := by
    obtain ⟨t, ht, -⟩ := hθJ
    exact ht.1.trans ht.2
  unfold Datum.midTime
  exact ⟨by linarith, by linarith⟩

/-- The observation with the true marks. -/
def trueObs (p : PairParameters) (e : Exp) (m : Curve × Curve) : OuterObservation :=
  ⟨m, Datum.receiverEnds e m, Datum.jumps p e m, Datum.offsets e m, e.seed, fun j => (e.seed j, e.radius j)⟩

/-- The outer datum of two lines is a finite step function: finitely many breaks, continuous from the right at 0 and at
each of them. -/
def Stepped (p : PairParameters) (e : Exp) (m : Curve × Curve) : Prop :=
  (Datum.breaks p e m).Finite ∧ ∀ b ∈ insert (0 : ℝ) (Datum.breaks p e m),
    ∃ ε > 0, ∀ y ∈ Ioo b (b + ε), Datum.heightFrom p e m y = Datum.heightFrom p e m b

/-- **The ray fact**, almost surely. It is not a property of `Base`: `simpleEnd` says nothing about the initial piece of
an auxiliary, a flow line from an interior point. Seen from outside it has two banks which follow its time forward from
one force point to the tip, and it retraces no arc (lem:exteriorword, teams/IG/ref/proof/IG.tex l.12502). No supplier in Lean. -/
theorem boundary_steps (p : PairParameters) (P : Measure DirectedPair) (hp : p.good) (hP : OrderedResampling p P)
    (J : Measure DirectedPair) (hJ : J = P) (e : Exp) (S : Source p J e) :
    ∀ᵐ ω ∂S.μ, Base e (S.X ω) (S.Γ ω) →
      Stepped p e (line e (S.X ω) (S.Γ ω) false, line e (S.X ω) (S.Γ ω) true) := by
  sorry

theorem heights_turn_pos : (0 : ℝ) < fullTurn := by
  unfold fullTurn
  positivity

namespace Piece

/-! The height on a receiver is read off the lifts: along the receiver of line `s` the logarithm of the boundary point
is the lift of line `s` at the time seen there, shifted by the turns of the angle. This fixes the datum `HeightAt`
near every point of the receiver, so `heightFrom` takes its value there; under `Stepped` the step function
`boundary.value` of the true marks is `heightFrom` itself. -/

/-- A continuous function on a preconnected set whose exponential is constant is constant. -/
theorem exp_const {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsPreconnected S) {g : X → ℂ}
    (hg : ContinuousOn g S) {c : ℂ} (he : ∀ w ∈ S, Complex.exp (g w) = c) {a b : X} (ha : a ∈ S)
    (hb : b ∈ S) : g a = g b := by
  have key : ∀ x ∈ S, ∀ y ∈ S, dist (g x) (g y) < 1 → g x = g y := by
    intro x hx y hy hd
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 ((he x hx).trans (he y hy).symm)
    rw [dist_eq_norm, hn, add_sub_cancel_left, norm_mul] at hd
    have h2 : ‖(2 * π * Complex.I : ℂ)‖ = 2 * π := by
      simp [Real.norm_of_nonneg Real.pi_pos.le]
    rw [h2] at hd
    have hn0 : n = 0 := by
      by_contra h
      have h1 : (1 : ℝ) ≤ ‖(n : ℂ)‖ := by
        rw [Complex.norm_intCast]
        exact_mod_cast Int.one_le_abs h
      have : (1 : ℝ) * (2 * π) ≤ ‖(n : ℂ)‖ * (2 * π) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
      linarith [Real.pi_gt_three]
    rw [hn, hn0]
    simp
  have : IsPreconnected (g '' S) := hS.image g hg
  by_contra hne
  have ho : IsOpen (Metric.ball (g a) 1) := Metric.isOpen_ball
  have hsub : g '' S ⊆ Metric.ball (g a) 1 ∪ (Metric.closedBall (g a) (1 / 2))ᶜ := by
    rintro _ ⟨x, hx, rfl⟩
    rcases lt_or_ge (dist (g x) (g a)) 1 with h | h
    · exact Or.inl h
    · exact Or.inr fun h' => by
        rw [Metric.mem_closedBall] at h'
        linarith
  have hd : g '' S ∩ (Metric.ball (g a) 1 ∩ (Metric.closedBall (g a) (1 / 2))ᶜ) = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    rintro _ ⟨⟨x, hx, rfl⟩, h1, h2⟩
    have := key x hx a ha h1
    apply h2
    rw [this]
    exact Metric.mem_closedBall_self (by norm_num)
  have h1 : (g '' S ∩ Metric.ball (g a) 1).Nonempty :=
    ⟨g a, mem_image_of_mem g ha, Metric.mem_ball_self one_pos⟩
  have h2 : (g '' S ∩ (Metric.closedBall (g a) (1 / 2))ᶜ).Nonempty := by
    refine ⟨g b, mem_image_of_mem g hb, fun h => hne ?_⟩
    rw [Metric.mem_closedBall] at h
    exact (key b hb a ha (by linarith)).symm
  have := this _ _ ho Metric.isClosed_closedBall.isOpen_compl hsub h1 h2
  rw [hd] at this
  exact this.ne_empty rfl

theorem run_eq' (c : Curve) (t : ℝ) : c.run t = c.rep (projIcc 0 1 zero_le_one t) := by
  unfold Curve.run
  split_ifs with h h'
  · rw [projIcc_of_mem zero_le_one h]
  · rw [projIcc_of_le_left zero_le_one h'.le]
    rfl
  · have h1 : 1 ≤ t := by
      by_contra hc
      exact h ⟨not_lt.1 h', (not_le.1 hc).le⟩
    rw [projIcc_of_right_le zero_le_one h1]
    rfl

theorem continuous_run' (c : Curve) : Continuous c.run := by
  have e : c.run = fun t => c.rep (projIcc 0 1 zero_le_one t) := funext (run_eq' c)
  rw [e]
  exact c.rep.continuous.comp continuous_projIcc

/-- A curve stays on its trace at all real times. -/
theorem run_mem_trace (c : Curve) (t : ℝ) : c.run t ∈ c.trace :=
  ⟨projIcc 0 1 zero_le_one t, (projIcc 0 1 zero_le_one t).2, by rw [run_eq', run_eq', projIcc_val]⟩

theorem pt_value' {z : Sph} (hz : z ≠ pole) : pt (value z) = z := by
  induction z using OnePoint.rec with
  | infty => exact absurd rfl hz
  | coe w => rfl

/-- Off the pole, a point is determined by its value. -/
theorem value_inj {a b : Sph} (ha : a ≠ pole) (hb : b ≠ pole) (h : value a = value b) : a = b :=
  calc a = pt (value a) := (pt_value' ha).symm
    _ = pt (value b) := by rw [h]
    _ = b := pt_value' hb

theorem exp_turns (k : ℤ) : Complex.exp ((k : ℂ) * (fullTurn : ℂ) * Complex.I) = 1 := by
  rw [Complex.exp_eq_one_iff]
  exact ⟨k, by unfold fullTurn; push_cast; ring⟩

/-- The boundary point at an angle does not change under whole turns. -/
theorem edge_add_turns (e : Exp) (m : Curve × Curve) (y : ℝ) (k : ℤ) :
    Datum.edge e m (y + fullTurn * k) = Datum.edge e m y := by
  unfold Datum.edge
  have : cis (y + fullTurn * k) = cis y := by
    unfold cis
    rw [Complex.exp_eq_exp_iff_exists_int]
    exact ⟨k, by unfold fullTurn; push_cast; ring⟩
  rw [this]

/-- The facts about two lines which the computation of the heights uses. -/
structure Fit (e : Exp) (m : Curve × Curve) : Prop where
  chart : (Datum.bare e m).diskChart (pt 0) = pt 0 ∧
    Extended (Datum.bare e m).diskChart disc (Datum.bare e m).region ∧
    0 < (deriv (localCoord (Datum.bare e m).diskChart) 0).re ∧
    (deriv (localCoord (Datum.bare e m).diskChart) 0).im = 0 ∧
    ∀ z ∉ closure disc, (Datum.bare e m).diskChart z = pole
  off_pole : ∀ j, ∀ t ∈ Ico (0 : ℝ) 1, (Datum.lineOf m j).run t ≠ pole
  off_zero : ∀ j, ∀ t, (Datum.lineOf m j).run t ≠ pt 0
  arc_sub : ∀ j, e.arc j ⊆ Ioo 0 1
  times_arc : ∀ j, ∀ τ ∈ e.arc j, (Datum.lineOf m j).times ((Datum.lineOf m j).run τ) = {τ}
  disj : ∀ j, Disjoint ((Datum.lineOf m j).run '' e.arc j) (Datum.lineOf m (!j)).trace
  recv : ∀ j, ∃ a b : ℝ, a < b ∧ b - a < fullTurn ∧
    Datum.receiverSet e m j = ⋃ k : ℤ, Ioo (a + fullTurn * k) (b + fullTurn * k) ∧
    ∃ y ∈ Ioo a b, Datum.edge e m y = (Datum.lineOf m j).run (Datum.midTime e j)
  pole_out : pole ∉ (Datum.bare e m).region

theorem lineOf_line (e : Exp) (x : DirectedPair) (γ : Ray × Ray) (j : Bool) :
    Datum.lineOf (line e x γ false, line e x γ true) j = line e x γ j := by
  cases j <;> rfl

/-- On `Base` the two observed lines satisfy `Fit`. -/
theorem fit_of_base (e : Exp) (x : DirectedPair) (γ : Ray × Ray) (h : Base e x γ) :
    Fit e (line e x γ false, line e x γ true) := by
  obtain ⟨hs, h0⟩ := base_off e x γ h
  have hrecv := receiver_arc e x γ h
  obtain ⟨-, -, -, -, -, -, hj, -⟩ := h
  have hF : (line e x γ false).finish = pole := by
    obtain ⟨-, -, -, -, -, -, -, -, -, hf, -⟩ := hj false
    exact hf
  have hT : (line e x γ true).finish = pole := by
    obtain ⟨-, -, -, -, -, -, -, -, -, hf, -⟩ := hj true
    exact hf
  refine ⟨Classical.epsilon_spec (p := fun f : SphereMap => f (pt 0) = pt 0 ∧
      Extended f disc (Datum.bare e (line e x γ false, line e x γ true)).region ∧
      0 < (deriv (localCoord f) 0).re ∧ (deriv (localCoord f) 0).im = 0 ∧ ∀ z ∉ closure disc, f z = pole)
    (Lib.N78_ObsChart.exists_obs_chart _ _ hF hT hs h0), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j t ht hp
    rw [lineOf_line] at hp
    obtain ⟨-, -, -, -, -, -, -, -, -, -, htimes, -⟩ := hj j
    have h1 : t ∈ (line e x γ j).times pole := ⟨⟨ht.1, ht.2.le⟩, hp⟩
    rw [htimes] at h1
    exact ht.2.ne (mem_singleton_iff.1 h1)
  · intro j t hp
    rw [lineOf_line] at hp
    apply h0
    cases j
    · left
      rw [← hp]
      exact run_mem_trace _ t
    · right
      rw [← hp]
      exact run_mem_trace _ t
  · intro j
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, harc, -⟩ := hj j
    exact Ioo_subset_Icc_self.trans harc
  · intro j τ hτ
    rw [lineOf_line]
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ht, -⟩ := hj j
    exact ht τ hτ
  · intro j
    simp only [lineOf_line]
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hd, -⟩ := hj j
    exact hd
  · intro j
    obtain ⟨a, b, hab, hl, hR, hy, -⟩ := hrecv j
    exact ⟨a, b, hab, hl, hR, hy⟩
  · intro hp
    have hpole : pole ∈ (line e x γ false).trace := by
      rw [← hF]
      exact run_mem_trace _ 1
    exact connectedComponentIn_subset _ _ hp (Set.mem_union_left _ hpole)

/-- Off the pole, `value` is continuous. -/
theorem continuousAt_value' {z : Sph} (hz : z ≠ pole) : ContinuousAt value z := by
  induction z using OnePoint.rec with
  | infty => exact absurd rfl hz
  | coe w =>
    rw [OnePoint.continuousAt_coe]
    exact continuousAt_id

/-- A quotient of two numbers which are close relative to the second lies in the slit plane. -/
theorem quot_slit {a b : ℂ} (hb : b ≠ 0) (h : ‖a - b‖ < ‖b‖) : a / b ∈ Complex.slitPlane := by
  have e : a / b - 1 = (a - b) / b := by rw [sub_div, div_self hb]
  have hn : ‖a / b - 1‖ < 1 := by
    rw [e, norm_div, div_lt_one (norm_pos_iff.2 hb)]
    exact h
  have h1 := Complex.abs_re_le_norm (a / b - 1)
  rw [Complex.sub_re, Complex.one_re] at h1
  have h2 := (abs_lt.1 (lt_of_le_of_lt h1 hn)).1
  exact Complex.mem_slitPlane_iff.2 (Or.inl (by linarith))

/-- A function on the open left half plane, extended to the imaginary axis by its limits from the left. -/
def extG (g : ℂ → ℂ) (ζ : ℂ) : ℂ := if ζ.re < 0 then g ζ else limUnder (𝓝[{w : ℂ | w.re < 0}] ζ) g

/-- Let `S` be relatively open in the closed left half plane, `φ` continuous and nonzero on `S`, and `g` a
continuous logarithm of `φ` on the open half plane. Near each point of `S` the extension of `g` is a constant plus
the principal logarithm of the quotient of `φ` by its value at the point. -/
theorem extG_local {S : Set ℂ} {φ g : ℂ → ℂ} (hS : S ⊆ {w | w.re ≤ 0})
    (hSo : ∀ ζ ∈ S, S ∈ 𝓝[{w : ℂ | w.re ≤ 0}] ζ) (hφ : ContinuousOn φ S) (h0 : ∀ ζ ∈ S, φ ζ ≠ 0)
    (hg : ContinuousOn g {w : ℂ | w.re < 0}) (he : ∀ ζ : ℂ, ζ.re < 0 → Complex.exp (g ζ) = φ ζ)
    {ζ0 : ℂ} (h0S : ζ0 ∈ S) :
    ∃ r > 0, ∃ c : ℂ, Complex.exp c = φ ζ0 ∧ Metric.ball ζ0 r ∩ {w : ℂ | w.re ≤ 0} ⊆ S ∧
      ∀ ζ ∈ Metric.ball ζ0 r ∩ {w : ℂ | w.re ≤ 0}, extG g ζ = c + Complex.log (φ ζ / φ ζ0) := by
  have hn0 := h0 ζ0 h0S
  have hpre : φ ⁻¹' Metric.ball (φ ζ0) ‖φ ζ0‖ ∈ 𝓝[{w : ℂ | w.re ≤ 0}] ζ0 :=
    ((hφ ζ0 h0S).mono_of_mem_nhdsWithin (hSo ζ0 h0S)).preimage_mem_nhdsWithin
      (Metric.ball_mem_nhds _ (norm_pos_iff.2 hn0))
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhdsWithin_iff.1 (inter_mem hpre (hSo ζ0 h0S))
  have hVS : Metric.ball ζ0 r ∩ {w : ℂ | w.re ≤ 0} ⊆ S := fun ζ hζ => (hsub hζ).2
  have hslit : ∀ ζ ∈ Metric.ball ζ0 r ∩ {w : ℂ | w.re ≤ 0}, φ ζ / φ ζ0 ∈ Complex.slitPlane := by
    intro ζ hζ
    have h1 : dist (φ ζ) (φ ζ0) < ‖φ ζ0‖ := (hsub hζ).1
    rw [dist_eq_norm] at h1
    exact quot_slit hn0 h1
  have hLc : ∀ ζ ∈ Metric.ball ζ0 r ∩ {w : ℂ | w.re ≤ 0},
      ContinuousWithinAt (fun w => Complex.log (φ w / φ ζ0)) S ζ := fun ζ hζ =>
    ((hφ ζ (hVS hζ)).div_const _).clog (hslit ζ hζ)
  have hLe : ∀ ζ ∈ Metric.ball ζ0 r ∩ {w : ℂ | w.re ≤ 0},
      Complex.exp (Complex.log (φ ζ / φ ζ0)) = φ ζ / φ ζ0 := fun ζ hζ =>
    Complex.exp_log (Complex.slitPlane_ne_zero (hslit ζ hζ))
  have hWV : Metric.ball ζ0 r ∩ {w : ℂ | w.re < 0} ⊆ Metric.ball ζ0 r ∩ {w : ℂ | w.re ≤ 0} :=
    fun ζ hζ => ⟨hζ.1, le_of_lt (show ζ.re < 0 from hζ.2)⟩
  have hWc : IsPreconnected (Metric.ball ζ0 r ∩ {w : ℂ | w.re < 0}) :=
    ((convex_ball ζ0 r).inter (convex_halfSpace_re_lt 0)).isPreconnected
  have hζ1W : ζ0 - ((r / 2 : ℝ) : ℂ) ∈ Metric.ball ζ0 r ∩ {w : ℂ | w.re < 0} := by
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg (half_pos hr).le]
      exact half_lt_self hr
    · show (ζ0 - ((r / 2 : ℝ) : ℂ)).re < 0
      rw [Complex.sub_re, Complex.ofReal_re]
      have h1 : ζ0.re ≤ 0 := hS h0S
      linarith
  have hDc : ContinuousOn (fun w => g w - Complex.log (φ w / φ ζ0)) (Metric.ball ζ0 r ∩ {w : ℂ | w.re < 0}) :=
    (hg.mono fun ζ hζ => hζ.2).sub fun ζ hζ => (hLc ζ (hWV hζ)).mono fun w hw => hVS (hWV hw)
  have hDe : ∀ w ∈ Metric.ball ζ0 r ∩ {w : ℂ | w.re < 0}, Complex.exp (g w - Complex.log (φ w / φ ζ0)) = φ ζ0 := by
    intro w hw
    have h1 := h0 w (hVS (hWV hw))
    rw [Complex.exp_sub, he w hw.2, hLe w (hWV hw), div_div_eq_mul_div, mul_comm, mul_div_assoc, div_self h1,
      mul_one]
  have hcW : ∀ w ∈ Metric.ball ζ0 r ∩ {w : ℂ | w.re < 0}, g w =
      (g (ζ0 - ((r / 2 : ℝ) : ℂ)) - Complex.log (φ (ζ0 - ((r / 2 : ℝ) : ℂ)) / φ ζ0)) + Complex.log (φ w / φ ζ0) := by
    intro w hw
    have h2 : g w - Complex.log (φ w / φ ζ0) =
        g (ζ0 - ((r / 2 : ℝ) : ℂ)) - Complex.log (φ (ζ0 - ((r / 2 : ℝ) : ℂ)) / φ ζ0) :=
      exp_const hWc hDc hDe hw hζ1W
    linear_combination h2
  refine ⟨r, hr, _, hDe _ hζ1W, hVS, fun ζ hζ => ?_⟩
  unfold extG
  by_cases hlt : ζ.re < 0
  · rw [if_pos hlt]
    exact hcW ζ ⟨hζ.1, hlt⟩
  · rw [if_neg hlt]
    have hcl : ζ ∈ closure {w : ℂ | w.re < 0} := by
      rw [Complex.closure_setOfPred_re_lt]
      exact hζ.2
    have hNe : NeBot (𝓝[{w : ℂ | w.re < 0}] ζ) := mem_closure_iff_nhdsWithin_neBot.1 hcl
    have hWn : Metric.ball ζ0 r ∩ {w : ℂ | w.re < 0} ∈ 𝓝[{w : ℂ | w.re < 0}] ζ :=
      mem_of_superset (inter_mem_nhdsWithin _ (Metric.isOpen_ball.mem_nhds hζ.1)) fun w hw => ⟨hw.2, hw.1⟩
    have hSn : S ∈ 𝓝[{w : ℂ | w.re < 0}] ζ := mem_of_superset hWn fun w hw => hVS (hWV hw)
    have hT : Tendsto (fun w => (g (ζ0 - ((r / 2 : ℝ) : ℂ)) - Complex.log (φ (ζ0 - ((r / 2 : ℝ) : ℂ)) / φ ζ0)) +
        Complex.log (φ w / φ ζ0)) (𝓝[{w : ℂ | w.re < 0}] ζ)
        (𝓝 ((g (ζ0 - ((r / 2 : ℝ) : ℂ)) - Complex.log (φ (ζ0 - ((r / 2 : ℝ) : ℂ)) / φ ζ0)) +
          Complex.log (φ ζ / φ ζ0))) :=
      (continuousWithinAt_const.add ((hLc ζ hζ).mono_of_mem_nhdsWithin hSn)).tendsto
    exact (hT.congr' (Filter.eventually_of_mem hWn fun w hw => (hcW w hw).symm)).limUnder_eq

/-- Under the hypotheses of `extG_local`, the extension is a continuous logarithm of `φ` on `S`. -/
theorem extG_spec {S : Set ℂ} {φ g : ℂ → ℂ} (hS : S ⊆ {w | w.re ≤ 0})
    (hSo : ∀ ζ ∈ S, S ∈ 𝓝[{w : ℂ | w.re ≤ 0}] ζ) (hφ : ContinuousOn φ S) (h0 : ∀ ζ ∈ S, φ ζ ≠ 0)
    (hg : ContinuousOn g {w : ℂ | w.re < 0}) (he : ∀ ζ : ℂ, ζ.re < 0 → Complex.exp (g ζ) = φ ζ) :
    ContinuousOn (extG g) S ∧ ∀ ζ ∈ S, Complex.exp (extG g ζ) = φ ζ := by
  constructor
  · intro ζ0 h0S
    obtain ⟨r, hr, c, -, -, hloc⟩ := extG_local hS hSo hφ h0 hg he h0S
    have hball : S ∩ Metric.ball ζ0 r ∈ 𝓝[S] ζ0 := inter_mem_nhdsWithin _ (Metric.ball_mem_nhds ζ0 hr)
    have hc : ContinuousWithinAt (fun w => c + Complex.log (φ w / φ ζ0)) S ζ0 :=
      continuousWithinAt_const.add (((hφ ζ0 h0S).div_const _).clog (by
        rw [div_self (h0 ζ0 h0S)]
        exact Complex.one_mem_slitPlane))
    exact hc.congr_of_eventuallyEq (Filter.eventually_of_mem hball fun w hw => hloc w ⟨hw.2, hS hw.1⟩)
      (hloc ζ0 ⟨Metric.mem_ball_self hr, hS h0S⟩)
  · intro ζ0 h0S
    obtain ⟨r, hr, c, hc, -, hloc⟩ := extG_local hS hSo hφ h0 hg he h0S
    rw [hloc ζ0 ⟨Metric.mem_ball_self hr, hS h0S⟩, div_self (h0 ζ0 h0S), Complex.log_one, add_zero, hc]

/-- A point of the closed left half plane is carried by `exp` into the closed disc. -/
theorem exp_mem_cl {ζ : ℂ} (h : ζ.re ≤ 0) : pt (Complex.exp ζ) ∈ closure disc := by
  have h1 : Complex.exp ζ ∈ closure IGBlueprint.D := by
    rw [show closure IGBlueprint.D = Metric.closedBall (0 : ℂ) 1 from closure_ball _ one_ne_zero,
      mem_closedBall_zero_iff, Complex.norm_exp, ← Real.exp_zero]
    exact Real.exp_le_exp.2 h
  exact map_mem_closure OnePoint.continuous_coe h1 fun _ => mem_image_of_mem pt

/-- The trace of a curve is closed. -/
theorem trace_closed (c : Curve) : IsClosed c.trace := by
  show IsClosed (c.run '' Set.Icc 0 1)
  exact (isCompact_Icc.image (continuous_run' c)).isClosed

/-- A logarithmic chart exists: on the open left half plane it is `ζ` plus a logarithm of the difference quotient
of the chart at `0`, normalized by the derivative there, and on the imaginary axis it is the limit from the left. -/
theorem exists_isLogChart (e : Exp) (m : Curve × Curve) (hf : Fit e m) : ∃ G, Datum.IsLogChart e m G := by
  obtain ⟨hF0, hExt, hdre, hdim, -⟩ := hf.chart
  set F := (Datum.bare e m).diskChart with hFdef
  set f := localCoord F with hfdef
  set d := deriv f 0 with hd
  have hbij := hExt.1.2.2.1
  have hdiff := hExt.1.2.2.2.2
  have hcl := hExt.2
  have hmem : ∀ z ∈ Metric.ball (0 : ℂ) 1, pt z ∈ disc := fun z hz => ⟨z, hz, rfl⟩
  have hnp : ∀ z ∈ Metric.ball (0 : ℂ) 1, F (pt z) ≠ pole := fun z hz hp =>
    hf.pole_out (by
      rw [← hp]
      exact hbij.mapsTo (hmem z hz))
  have hdf : DifferentiableOn ℂ f (Metric.ball 0 1) := fun z hz =>
    (hdiff z (hmem z hz) (hnp z hz)).differentiableWithinAt
  have hf0 : f 0 = 0 := by
    show value (F (pt 0)) = 0
    rw [hF0]
    rfl
  have hp0 : pt 0 ≠ pole := fun h => OnePoint.coe_ne_infty (0 : ℂ) h
  have hfz : ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = 0 → z = 0 := by
    intro z hz h0
    have h1 : F (pt z) = pt 0 := value_inj (hnp z hz) hp0 h0
    have h2 : pt z = pt 0 :=
      hbij.injOn (hmem z hz) (hmem 0 (Metric.mem_ball_self one_pos)) (h1.trans hF0.symm)
    exact OnePoint.coe_injective h2
  have hd0 : d ≠ 0 := fun h => by
    rw [h, Complex.zero_re] at hdre
    exact lt_irrefl _ hdre
  have hk0 : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0 := by
    intro z hz h
    have h1 := sub_smul_dslope f 0 z
    rw [h, smul_zero, hf0, sub_zero] at h1
    have h2 := hfz z hz h1.symm
    rw [h2, dslope_same] at h
    exact hd0 h
  obtain ⟨L, hLd, hL0, hLe⟩ := IGBlueprint.Lib.N21_3.exists_log_ball (h := fun z => dslope f 0 z / d)
    (((Complex.differentiableOn_dslope (Metric.ball_mem_nhds (0 : ℂ) one_pos)).2 hdf).div_const d)
    (fun z hz => div_ne_zero (hk0 z hz) hd0) (by
      show dslope f 0 0 / d = 1
      rw [dslope_same]
      exact div_self hd0)
  have hdR : ((d.re : ℝ) : ℂ) = d := Complex.ext (by simp) (by simp [hdim])
  let Lh : ℂ → ℂ := fun z => L z + ((Real.log d.re : ℝ) : ℂ)
  have hLhe : ∀ z ∈ Metric.ball (0 : ℂ) 1, Complex.exp (Lh z) = dslope f 0 z := by
    intro z hz
    show Complex.exp (L z + ((Real.log d.re : ℝ) : ℂ)) = dslope f 0 z
    rw [Complex.exp_add, hLe z hz, ← Complex.ofReal_exp, Real.exp_log hdre, hdR]
    exact div_mul_cancel₀ _ hd0
  have hLhc : ContinuousOn Lh (Metric.ball 0 1) := hLd.continuousOn.add continuousOn_const
  have hP : MapsTo Complex.exp {w : ℂ | w.re < 0} (Metric.ball 0 1) := by
    intro ζ hζ
    show Complex.exp ζ ∈ Metric.ball (0 : ℂ) 1
    rw [mem_ball_zero_iff, Complex.norm_exp, ← Real.exp_zero]
    exact Real.exp_lt_exp.2 hζ
  let g : ℂ → ℂ := fun ζ => ζ + Lh (Complex.exp ζ)
  have hgc : ContinuousOn g {w : ℂ | w.re < 0} :=
    continuousOn_id.add (hLhc.comp Complex.continuous_exp.continuousOn hP)
  have hge : ∀ ζ : ℂ, ζ.re < 0 → Complex.exp (g ζ) = value (F (pt (Complex.exp ζ))) := by
    intro ζ hζ
    show Complex.exp (ζ + Lh (Complex.exp ζ)) = f (Complex.exp ζ)
    rw [Complex.exp_add, hLhe _ (hP (show ζ ∈ {w : ℂ | w.re < 0} from hζ))]
    have h1 := sub_smul_dslope f 0 (Complex.exp ζ)
    rw [sub_zero, smul_eq_mul, hf0, sub_zero] at h1
    exact h1
  have hψ : ContinuousOn (fun ζ => F (pt (Complex.exp ζ))) {w : ℂ | w.re ≤ 0} :=
    hcl.comp (OnePoint.continuous_coe.comp Complex.continuous_exp).continuousOn fun ζ h => exp_mem_cl (ζ := ζ) h
  have hSo : ∀ ζ ∈ Datum.logDom e m, Datum.logDom e m ∈ 𝓝[{w : ℂ | w.re ≤ 0}] ζ := by
    intro ζ hζ
    have h1 : (fun ζ => F (pt (Complex.exp ζ))) ⁻¹' {b | b ≠ pole} ∈ 𝓝[{w : ℂ | w.re ≤ 0}] ζ :=
      (hψ ζ hζ.1).preimage_mem_nhdsWithin (isOpen_ne.mem_nhds hζ.2)
    exact mem_of_superset (inter_mem self_mem_nhdsWithin h1) fun w hw => ⟨hw.1, hw.2⟩
  have hφc : ContinuousOn (fun ζ => value (F (pt (Complex.exp ζ)))) (Datum.logDom e m) := fun ζ hζ =>
    ContinuousAt.comp_continuousWithinAt (f := fun ζ => F (pt (Complex.exp ζ))) (continuousAt_value' hζ.2)
      ((hψ ζ hζ.1).mono fun w (hw : w ∈ Datum.logDom e m) => hw.1)
  have htr : IsClosed (m.1.trace ∪ m.2.trace) := (trace_closed m.1).union (trace_closed m.2)
  have hcomp : IsComp (m.1.trace ∪ m.2.trace)ᶜ (Datum.bare e m).region := by
    refine ⟨pt 0, ?_, rfl⟩
    rintro (⟨t, -, ht⟩ | ⟨t, -, ht⟩)
    · exact hf.off_zero false t ht
    · exact hf.off_zero true t ht
  have hbd := IGBlueprint.Lib.ArcNonconstancy.mapsTo_of_isComp htr hcomp hExt
  have hφ0 : ∀ ζ ∈ Datum.logDom e m, value (F (pt (Complex.exp ζ))) ≠ 0 := by
    intro ζ hζ h0
    have h1 : F (pt (Complex.exp ζ)) = pt 0 := value_inj hζ.2 hp0 h0
    rcases lt_or_eq_of_le hζ.1 with hlt | heq
    · have h2 : pt (Complex.exp ζ) = pt 0 :=
        hbij.injOn (hmem _ (hP (show ζ ∈ {w : ℂ | w.re < 0} from hlt))) (hmem 0 (Metric.mem_ball_self one_pos))
          (h1.trans hF0.symm)
      exact Complex.exp_ne_zero ζ (OnePoint.coe_injective h2)
    · have h2 : pt (Complex.exp ζ) ∈ unitCircle := by
        refine ⟨Complex.exp ζ, ?_, rfl⟩
        show Complex.exp ζ ∈ Metric.sphere (0 : ℂ) 1
        rw [mem_sphere_zero_iff_norm, Complex.norm_exp, heq, Real.exp_zero]
      rcases hbd h2 with ⟨t, -, ht⟩ | ⟨t, -, ht⟩
      · exact hf.off_zero false t (ht.trans h1)
      · exact hf.off_zero true t (ht.trans h1)
  obtain ⟨hGc, hGe⟩ := extG_spec (S := Datum.logDom e m) (φ := fun ζ => value (F (pt (Complex.exp ζ))))
    (fun ζ hζ => hζ.1) hSo hφc hφ0 hgc hge
  refine ⟨extG g, hGc, fun ζ hζ => hGe ζ hζ, ?_⟩
  have hev : ∀ᶠ ζ in comap Complex.re atBot ⊓ 𝓟 (Datum.logDom e m), ζ.re < 0 :=
    ((eventually_lt_atBot (0 : ℝ)).comap Complex.re).filter_mono inf_le_left
  have hLt : Tendsto (fun ζ => Lh (Complex.exp ζ)) (comap Complex.re atBot ⊓ 𝓟 (Datum.logDom e m))
      (𝓝 (Lh 0)) :=
    ((hLhc.continuousAt (Metric.ball_mem_nhds 0 one_pos)).tendsto.comp
      Complex.tendsto_exp_comap_re_atBot).mono_left inf_le_left
  have hLh0 : Lh 0 = ((Real.log d.re : ℝ) : ℂ) := by
    show L 0 + ((Real.log d.re : ℝ) : ℂ) = ((Real.log d.re : ℝ) : ℂ)
    rw [hL0, zero_add]
  rw [hLh0] at hLt
  refine hLt.congr' (hev.mono fun ζ hζ => ?_)
  show Lh (Complex.exp ζ) = extG g ζ - ζ
  unfold extG
  rw [if_pos hζ]
  show Lh (Complex.exp ζ) = ζ + Lh (Complex.exp ζ) - ζ
  ring

theorem logChart_spec (e : Exp) (m : Curve × Curve) (hf : Fit e m) : Datum.IsLogChart e m (Datum.logChart e m) :=
  Classical.epsilon_spec (exists_isLogChart e m hf)

/-- The open left half plane lies in the domain of the logarithmic chart: the disc is carried into the region,
which avoids the pole. -/
theorem open_sub_logDom (e : Exp) (m : Curve × Curve) (hf : Fit e m) :
    {ζ : ℂ | ζ.re < 0} ⊆ Datum.logDom e m := by
  intro ζ hζ
  refine ⟨le_of_lt hζ, fun hp => hf.pole_out ?_⟩
  rw [← hp]
  apply hf.chart.2.1.1.2.2.1.mapsTo
  refine ⟨Complex.exp ζ, ?_, rfl⟩
  show Complex.exp ζ ∈ Metric.ball (0 : ℂ) 1
  rw [mem_ball_zero_iff, Complex.norm_exp, ← Real.exp_zero]
  exact Real.exp_lt_exp.2 hζ

/-- The domain of the logarithmic chart is preconnected: it lies between the open left half plane and its closure. -/
theorem logDom_pre (e : Exp) (m : Curve × Curve) (hf : Fit e m) : IsPreconnected (Datum.logDom e m) :=
  (convex_halfSpace_re_lt 0).isPreconnected.subset_closure (open_sub_logDom e m hf)
    (fun ζ hζ => by
      rw [Complex.closure_setOfPred_re_lt]
      exact hζ.1)

/-- One turn of the angle adds `2πi` to the logarithm of the boundary point. -/
theorem edgeLog_turns (e : Exp) (m : Curve × Curve) (hf : Fit e m) (y : ℝ) (hy : Datum.edge e m y ≠ pole)
    (k : ℤ) :
    Datum.edgeLog e m (y + fullTurn * k) = Datum.edgeLog e m y + (k : ℂ) * (fullTurn : ℂ) * Complex.I := by
  obtain ⟨hGc, hGe, hGt⟩ := logChart_spec e m hf
  set w : ℂ := (k : ℂ) * (fullTurn : ℂ) * Complex.I with hw
  have hexpw : Complex.exp w = 1 := exp_turns k
  have hwre : w.re = 0 := by
    rw [hw]
    simp
  have hshift : ∀ ζ ∈ Datum.logDom e m, ζ + w ∈ Datum.logDom e m := by
    intro ζ hζ
    refine ⟨?_, ?_⟩
    · show (ζ + w).re ≤ 0
      rw [Complex.add_re, hwre, add_zero]
      exact hζ.1
    · show (Datum.bare e m).diskChart (pt (Complex.exp (ζ + w))) ≠ pole
      rw [Complex.exp_add, hexpw, mul_one]
      exact hζ.2
  let Dn : ℂ → ℂ := fun ζ => Datum.logChart e m (ζ + w) - Datum.logChart e m ζ - w
  have hDc : ContinuousOn Dn (Datum.logDom e m) :=
    ((hGc.comp (continuous_id.add continuous_const).continuousOn hshift).sub hGc).sub continuousOn_const
  have hDe : ∀ ζ ∈ Datum.logDom e m, Complex.exp (Dn ζ) = 1 := by
    intro ζ hζ
    have h1 := hGe ζ hζ
    have h2 := hGe (ζ + w) (hshift ζ hζ)
    have hv : value ((Datum.bare e m).diskChart (pt (Complex.exp ζ))) ≠ 0 := by
      rw [← h1]
      exact Complex.exp_ne_zero _
    show Complex.exp (Datum.logChart e m (ζ + w) - Datum.logChart e m ζ - w) = 1
    rw [Complex.exp_sub, Complex.exp_sub, h1, h2, hexpw, Complex.exp_add, hexpw, mul_one, div_self hv, div_one]
  have hsh : Tendsto (fun ζ => ζ + w) (comap Complex.re atBot ⊓ 𝓟 (Datum.logDom e m))
      (comap Complex.re atBot ⊓ 𝓟 (Datum.logDom e m)) := by
    refine Tendsto.inf ?_ (tendsto_principal_principal.2 hshift)
    refine tendsto_comap_iff.2 ?_
    have hre : Complex.re ∘ (fun ζ => ζ + w) = Complex.re := funext fun ζ => by
      show (ζ + w).re = ζ.re
      rw [Complex.add_re, hwre, add_zero]
    rw [hre]
    exact tendsto_comap
  have hT1 : Tendsto (fun ζ => Datum.logChart e m (ζ + w) - (ζ + w))
      (comap Complex.re atBot ⊓ 𝓟 (Datum.logDom e m))
      (𝓝 ((Real.log (deriv (localCoord (Datum.bare e m).diskChart) 0).re : ℝ) : ℂ)) := hGt.comp hsh
  have hD : Tendsto Dn (comap Complex.re atBot ⊓ 𝓟 (Datum.logDom e m))
      (𝓝 (((Real.log (deriv (localCoord (Datum.bare e m).diskChart) 0).re : ℝ) : ℂ) -
        ((Real.log (deriv (localCoord (Datum.bare e m).diskChart) 0).re : ℝ) : ℂ))) :=
    (hT1.sub hGt).congr fun ζ => by
      show Datum.logChart e m (ζ + w) - (ζ + w) - (Datum.logChart e m ζ - ζ) =
        Datum.logChart e m (ζ + w) - Datum.logChart e m ζ - w
      ring
  have hseq : Tendsto (fun r : ℝ => (r : ℂ)) atBot (comap Complex.re atBot ⊓ 𝓟 (Datum.logDom e m)) := by
    refine tendsto_inf.2 ⟨tendsto_comap_iff.2 tendsto_id, tendsto_principal.2 ?_⟩
    refine (eventually_lt_atBot (0 : ℝ)).mono fun r hr => open_sub_logDom e m hf ?_
    show (r : ℂ).re < 0
    rw [Complex.ofReal_re]
    exact hr
  have hNe : NeBot (comap Complex.re atBot ⊓ 𝓟 (Datum.logDom e m)) := hseq.neBot
  have hζ0 : (y : ℂ) * Complex.I ∈ Datum.logDom e m := ⟨by simp, hy⟩
  have hD2 : Tendsto Dn (comap Complex.re atBot ⊓ 𝓟 (Datum.logDom e m)) (𝓝 (Dn ((y : ℂ) * Complex.I))) :=
    tendsto_const_nhds.congr' (Filter.eventually_of_mem (Filter.mem_inf_of_right (Filter.mem_principal_self _))
      fun ζ hζ => exp_const (logDom_pre e m hf) hDc hDe hζ0 hζ)
  have h0 : Dn ((y : ℂ) * Complex.I) = 0 := by
    rw [← tendsto_nhds_unique hD hD2, sub_self]
  have h0' : Datum.logChart e m ((y : ℂ) * Complex.I + w) - Datum.logChart e m ((y : ℂ) * Complex.I) - w = 0 := h0
  have hz : ((y + fullTurn * k : ℝ) : ℂ) * Complex.I = (y : ℂ) * Complex.I + w := by
    rw [hw]
    push_cast
    ring
  show Datum.logChart e m (((y + fullTurn * k : ℝ) : ℂ) * Complex.I) = Datum.logChart e m ((y : ℂ) * Complex.I) + w
  rw [hz]
  linear_combination h0'

/-- A continuous function from the line to the punctured plane has a continuous logarithm. -/
theorem exists_logLift' {f : ℝ → ℂ} (hc : Continuous f) (hn : ∀ t, f t ≠ 0) :
    ∃ L : ℝ → ℂ, Continuous L ∧ ∀ t, Complex.exp (L t) = f t := by
  let F : C(ℝ, {z : ℂ // z ≠ 0}) := ⟨fun t => ⟨f t, hn t⟩, hc.subtype_mk _⟩
  have h₀ : (⟨Complex.exp (Complex.log (f 0)), Complex.exp_ne_zero _⟩ : {z : ℂ // z ≠ 0}) = F 0 :=
    Subtype.ext (Complex.exp_log (hn 0))
  obtain ⟨L, ⟨-, hL⟩, -⟩ :=
    Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts F 0 (Complex.log (f 0)) h₀
  have he : ∀ t, Complex.exp (L t) = f t := fun t => congrArg Subtype.val (congrFun hL t)
  exact ⟨L, L.continuous, he⟩

/-- The middle angle is defined: it lies in one turn, in the receiver set, and sees the middle of the arc. -/
theorem midAngle_spec (e : Exp) (m : Curve × Curve) (hf : Fit e m) (j : Bool) :
    Datum.midAngle e m j ∈ Ico (0 : ℝ) fullTurn ∧ Datum.midAngle e m j ∈ Datum.receiverSet e m j ∧
      (Datum.lineOf m j).run (Datum.midTime e j) = Datum.edge e m (Datum.midAngle e m j) := by
  have hT := heights_turn_pos
  obtain ⟨a, b, -, -, hR, y, hy, hey⟩ := hf.recv j
  unfold Datum.midAngle
  refine Classical.epsilon_spec (p := fun x => x ∈ Ico (0 : ℝ) fullTurn ∧ x ∈ Datum.receiverSet e m j ∧
    (Datum.lineOf m j).run (Datum.midTime e j) = Datum.edge e m x) ⟨y - fullTurn * ⌊y / fullTurn⌋, ?_, ?_, ?_⟩
  · have h1 := Int.floor_le (y / fullTurn)
    have h2 := Int.lt_floor_add_one (y / fullTurn)
    rw [le_div_iff₀ hT] at h1
    rw [div_lt_iff₀ hT] at h2
    constructor <;> nlinarith
  · rw [hR, mem_iUnion]
    refine ⟨-⌊y / fullTurn⌋, ?_, ?_⟩ <;> push_cast <;> linarith [hy.1, hy.2]
  · rw [← hey, ← edge_add_turns e m (y - fullTurn * ⌊y / fullTurn⌋) ⌊y / fullTurn⌋, sub_add_cancel]

/-- The middle time lies on the receiver arc. -/
theorem midTime_mem (e : Exp) (m : Curve × Curve) (hf : Fit e m) (j : Bool) : Datum.midTime e j ∈ e.arc j := by
  obtain ⟨a, b, hab, -, hR, -⟩ := hf.recv j
  have hx : (a + b) / 2 ∈ Datum.receiverSet e m j := by
    rw [hR, mem_iUnion]
    refine ⟨0, ?_, ?_⟩ <;> push_cast <;> linarith
  obtain ⟨⟨t, ht, -⟩, -⟩ := hx
  unfold Exp.arc at ht ⊢
  unfold Datum.midTime
  constructor <;> linarith [ht.1, ht.2]

/-- Off the pole, the exponential of `edgeLog` is the boundary point. -/
theorem exp_edgeLog (e : Exp) (m : Curve × Curve) (hf : Fit e m) (y : ℝ) (hy : Datum.edge e m y ≠ pole) :
    Complex.exp (Datum.edgeLog e m y) = value (Datum.edge e m y) :=
  (logChart_spec e m hf).2.1 _ ⟨by simp, hy⟩

/-- The lift of each line exists. -/
theorem lineLift_spec (e : Exp) (m : Curve × Curve) (hf : Fit e m) (j : Bool) :
    Datum.IsLineLift e m j (Datum.lineLift e m j) := by
  apply Classical.epsilon_spec (p := Datum.IsLineLift e m j)
  have hψ : ∀ s : ℝ, 1 - Real.exp (-max s 0) ∈ Ico (0 : ℝ) 1 := by
    intro s
    have h1 : Real.exp (-max s 0) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (le_max_right s 0))
    have h2 : 0 < Real.exp (-max s 0) := Real.exp_pos _
    constructor <;> linarith
  have hcont : Continuous fun s : ℝ => 1 - Real.exp (-max s 0) :=
    continuous_const.sub (continuous_id.max continuous_const).neg.rexp
  have hne : ∀ s : ℝ, (Datum.lineOf m j).run (1 - Real.exp (-max s 0)) ≠ pole :=
    fun s => hf.off_pole j _ (hψ s)
  have hF : Continuous fun s : ℝ => value ((Datum.lineOf m j).run (1 - Real.exp (-max s 0))) := by
    rw [continuous_iff_continuousAt]
    intro s
    have h1 : ContinuousAt (fun s : ℝ => (Datum.lineOf m j).run (1 - Real.exp (-max s 0))) s :=
      ((continuous_run' _).comp hcont).continuousAt
    exact (continuousAt_value' (hne s)).comp_of_eq h1 rfl
  have hF0 : ∀ s : ℝ, value ((Datum.lineOf m j).run (1 - Real.exp (-max s 0))) ≠ 0 := by
    intro s h0
    apply hf.off_zero j (1 - Real.exp (-max s 0))
    rw [← pt_value' (hne s), h0]
  obtain ⟨L, hL, hLe⟩ := exists_logLift' hF hF0
  let Λ0 : ℝ → ℂ := fun t => L (-Real.log (1 - t))
  have hΛ0 : ∀ t ∈ Ico (0 : ℝ) 1, Complex.exp (Λ0 t) = value ((Datum.lineOf m j).run t) := by
    intro t ht
    have h1 : 0 < 1 - t := by linarith [ht.2]
    have h2 : 0 ≤ -Real.log (1 - t) := neg_nonneg.2 (Real.log_nonpos h1.le (by linarith [ht.1]))
    show Complex.exp (L (-Real.log (1 - t))) = _
    rw [hLe, max_eq_left h2, neg_neg, Real.exp_log h1, sub_sub_cancel]
  have hΛ0c : ContinuousOn Λ0 (Ico (0 : ℝ) 1) := by
    have h1 : ContinuousOn (fun t : ℝ => -Real.log (1 - t)) (Ico (0 : ℝ) 1) :=
      ((continuous_const.sub continuous_id).continuousOn.log fun t ht => (sub_pos.2 ht.2).ne').neg
    exact hL.comp_continuousOn h1
  have hmidI : Datum.midTime e j ∈ Ico (0 : ℝ) 1 := Ioo_subset_Ico_self (hf.arc_sub j (midTime_mem e m hf j))
  have hsp := midAngle_spec e m hf j
  set w := Datum.edgeLog e m (Datum.midAngle e m j + fullTurn * (Datum.offsets e m j : ℝ)) with hw
  have hwe : Complex.exp w = Complex.exp (Λ0 (Datum.midTime e j)) := by
    rw [hΛ0 _ hmidI, hw, exp_edgeLog e m hf, edge_add_turns, ← hsp.2.2]
    rw [edge_add_turns, ← hsp.2.2]
    exact hf.off_pole j _ hmidI
  refine ⟨fun t => Λ0 t + (w - Λ0 (Datum.midTime e j)), hΛ0c.add continuousOn_const, fun t ht => ?_, ?_⟩
  · show Complex.exp (Λ0 t + (w - Λ0 (Datum.midTime e j))) = _
    rw [Complex.exp_add, hΛ0 t ht, Complex.exp_sub, hwe, div_self (Complex.exp_ne_zero _), mul_one]
  · show Λ0 (Datum.midTime e j) + (w - Λ0 (Datum.midTime e j)) = w
    ring

/-- The points of the unit circle lie in the closed disc. -/
theorem cis_mem_cl (y : ℝ) : pt (cis y) ∈ closure disc := by
  have h1 : cis y ∈ closure IGBlueprint.D := by
    rw [show closure IGBlueprint.D = Metric.closedBall (0 : ℂ) 1 from closure_ball _ one_ne_zero,
      mem_closedBall_zero_iff]
    unfold cis
    exact (Complex.norm_exp_ofReal_mul_I y).le
  exact map_mem_closure OnePoint.continuous_coe h1 fun _ => mem_image_of_mem pt

/-- The boundary point depends continuously on the angle. -/
theorem continuous_edge (e : Exp) (m : Curve × Curve) (hf : Fit e m) : Continuous (Datum.edge e m) := by
  have hc : Continuous cis := Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
  have h1 : Continuous fun y : ℝ => pt (cis y) := OnePoint.continuous_coe.comp hc
  exact hf.chart.2.1.2.comp_continuous h1 cis_mem_cl

/-- The middle angle lies inside the receiver interval: the receiver set is a union of translates of an interval
shorter than a turn, so its component through the middle angle is bounded. -/
theorem mid_mem_ends (e : Exp) (m : Curve × Curve) (hf : Fit e m) (j : Bool) :
    Datum.midAngle e m j ∈ Ioo (Datum.receiverEnds e m j).1 (Datum.receiverEnds e m j).2 := by
  have hT := heights_turn_pos
  obtain ⟨a, b, -, hba, hR, -⟩ := hf.recv j
  have hμ := (midAngle_spec e m hf j).2.1
  rw [hR, mem_iUnion] at hμ
  obtain ⟨k0, hk0⟩ := hμ
  have hout : ∀ k : ℤ, a + fullTurn * k0 ∉ Ioo (a + fullTurn * k) (b + fullTurn * k) ∧
      b + fullTurn * k0 ∉ Ioo (a + fullTurn * k) (b + fullTurn * k) := by
    intro k
    constructor
    · rintro ⟨h1, h2⟩
      have i1 : (k : ℝ) < k0 := lt_of_mul_lt_mul_left (by linarith : fullTurn * (k : ℝ) < fullTurn * k0) hT.le
      have i2 : (k0 : ℝ) < k + 1 :=
        lt_of_mul_lt_mul_left (by linarith : fullTurn * (k0 : ℝ) < fullTurn * (k + 1)) hT.le
      have j1 : k < k0 := by exact_mod_cast i1
      have j2 : k0 < k + 1 := by exact_mod_cast i2
      omega
    · rintro ⟨h1, h2⟩
      have i1 : (k0 : ℝ) < k := lt_of_mul_lt_mul_left (by linarith : fullTurn * (k0 : ℝ) < fullTurn * k) hT.le
      have i2 : (k : ℝ) < k0 + 1 :=
        lt_of_mul_lt_mul_left (by linarith : fullTurn * (k : ℝ) < fullTurn * (k0 + 1)) hT.le
      have j1 : k0 < k := by exact_mod_cast i1
      have j2 : k < k0 + 1 := by exact_mod_cast i2
      omega
  have ha0 : a + fullTurn * k0 ∉ Datum.receiverSet e m j := by
    rw [hR, mem_iUnion]
    rintro ⟨k, hk⟩
    exact (hout k).1 hk
  have hb0 : b + fullTurn * k0 ∉ Datum.receiverSet e m j := by
    rw [hR, mem_iUnion]
    rintro ⟨k, hk⟩
    exact (hout k).2 hk
  constructor
  · have hS : (a + fullTurn * k0 + Datum.midAngle e m j) / 2 ∈
        {y | y ≤ Datum.midAngle e m j ∧ Icc y (Datum.midAngle e m j) ⊆ Datum.receiverSet e m j} := by
      refine ⟨by linarith [hk0.1], fun z hz => ?_⟩
      rw [hR, mem_iUnion]
      exact ⟨k0, by linarith [hz.1, hk0.1], by linarith [hz.2, hk0.2]⟩
    have hbdd : BddBelow {y | y ≤ Datum.midAngle e m j ∧ Icc y (Datum.midAngle e m j) ⊆ Datum.receiverSet e m j} := by
      refine ⟨a + fullTurn * k0, fun y hy => ?_⟩
      by_contra hlt
      exact ha0 (hy.2 ⟨(not_le.1 hlt).le, hk0.1.le⟩)
    exact lt_of_le_of_lt (csInf_le hbdd hS) (by linarith [hk0.1])
  · have hS : (b + fullTurn * k0 + Datum.midAngle e m j) / 2 ∈
        {y | Datum.midAngle e m j ≤ y ∧ Icc (Datum.midAngle e m j) y ⊆ Datum.receiverSet e m j} := by
      refine ⟨by linarith [hk0.2], fun z hz => ?_⟩
      rw [hR, mem_iUnion]
      exact ⟨k0, by linarith [hz.1, hk0.1], by linarith [hz.2, hk0.2]⟩
    have hbdd : BddAbove {y | Datum.midAngle e m j ≤ y ∧ Icc (Datum.midAngle e m j) y ⊆ Datum.receiverSet e m j} := by
      refine ⟨b + fullTurn * k0, fun y hy => ?_⟩
      by_contra hlt
      exact hb0 (hy.2 ⟨hk0.2.le, (not_le.1 hlt).le⟩)
    exact lt_of_lt_of_le (by linarith [hk0.2]) (le_csSup hbdd hS)

/-- On the receiver interval, the logarithm of the boundary point, at the turn given by the offset, is the lift of
the line at the time seen there. -/
theorem kappa_zero (e : Exp) (m : Curve × Curve) (hf : Fit e m) (s : Bool) (a' : ℝ)
    (ha : a' ∈ Ioo (Datum.receiverEnds e m s).1 (Datum.receiverEnds e m s).2) (t : ℝ) (ht : t ∈ e.arc s)
    (hrt : (Datum.lineOf m s).run t = Datum.edge e m a') :
    Datum.edgeLog e m (a' + fullTurn * (Datum.offsets e m s : ℝ)) = Datum.lineLift e m s t := by
  let σ : ℝ → ℝ := fun y => Classical.epsilon fun τ => τ ∈ e.arc s ∧ (Datum.lineOf m s).run τ = Datum.edge e m y
  have hσ : ∀ y ∈ Datum.receiverSet e m s, σ y ∈ e.arc s ∧ (Datum.lineOf m s).run (σ y) = Datum.edge e m y := by
    intro y hy
    obtain ⟨⟨τ, hτ, hτe⟩, -⟩ := hy
    exact Classical.epsilon_spec (p := fun τ => τ ∈ e.arc s ∧ (Datum.lineOf m s).run τ = Datum.edge e m y)
      ⟨τ, hτ, hτe⟩
  have huniq : ∀ y ∈ Datum.receiverSet e m s, ∀ τ ∈ Icc (0 : ℝ) 1,
      (Datum.lineOf m s).run τ = Datum.edge e m y → τ = σ y := by
    intro y hy τ hτ he
    have hm : τ ∈ (Datum.lineOf m s).times ((Datum.lineOf m s).run (σ y)) :=
      ⟨hτ, he.trans (hσ y hy).2.symm⟩
    rw [hf.times_arc s _ (hσ y hy).1] at hm
    exact hm
  have hI : Ioo (Datum.receiverEnds e m s).1 (Datum.receiverEnds e m s).2 ⊆ Datum.receiverSet e m s :=
    Datum.ends_subset e m s
  have hcont : ContinuousOn σ (Ioo (Datum.receiverEnds e m s).1 (Datum.receiverEnds e m s).2) := by
    intro y0 hy0
    apply ContinuousAt.continuousWithinAt
    have hN : Ioo (Datum.receiverEnds e m s).1 (Datum.receiverEnds e m s).2 ∈ 𝓝 y0 := Ioo_mem_nhds hy0.1 hy0.2
    show Tendsto σ (𝓝 y0) (𝓝 (σ y0))
    apply (isCompact_Icc (a := (0 : ℝ)) (b := 1)).tendsto_nhds_of_unique_mapClusterPt
    · exact Filter.eventually_of_mem hN fun y hy => Ioo_subset_Icc_self (hf.arc_sub s (hσ y (hI hy)).1)
    · intro x hx hclu
      apply huniq y0 (hI hy0) x hx
      have h1 : MapClusterPt ((Datum.lineOf m s).run x) (𝓝 y0) ((Datum.lineOf m s).run ∘ σ) :=
        MapClusterPt.continuousAt_comp (continuous_run' _).continuousAt hclu
      have h2 : Tendsto ((Datum.lineOf m s).run ∘ σ) (𝓝 y0) (𝓝 (Datum.edge e m y0)) :=
        ((continuous_edge e m hf).tendsto y0).congr'
          (Filter.eventually_of_mem hN fun y hy => ((hσ y (hI hy)).2).symm)
      exact eq_of_nhds_neBot (Filter.NeBot.mono h1 (inf_le_inf_left _ h2))
  have hne : ∀ y ∈ Datum.receiverSet e m s, (Datum.lineOf m s).run (σ y) ≠ pole :=
    fun y hy => hf.off_pole s _ (Ioo_subset_Ico_self (hf.arc_sub s (hσ y hy).1))
  have hedge : ∀ y ∈ Datum.receiverSet e m s, Datum.edge e m (y + fullTurn * (Datum.offsets e m s : ℝ)) =
      (Datum.lineOf m s).run (σ y) := fun y hy => by
    rw [edge_add_turns]
    exact (hσ y hy).2.symm
  let κ : ℝ → ℂ := fun y =>
    Datum.edgeLog e m (y + fullTurn * (Datum.offsets e m s : ℝ)) - Datum.lineLift e m s (σ y)
  have hκe : ∀ y ∈ Ioo (Datum.receiverEnds e m s).1 (Datum.receiverEnds e m s).2, Complex.exp (κ y) = 1 := by
    intro y hy
    have hyR := hI hy
    show Complex.exp (Datum.edgeLog e m (y + fullTurn * (Datum.offsets e m s : ℝ)) -
      Datum.lineLift e m s (σ y)) = 1
    rw [Complex.exp_sub, exp_edgeLog e m hf (y + fullTurn * (Datum.offsets e m s : ℝ))
        (by rw [hedge y hyR]; exact hne y hyR), hedge y hyR,
      (lineLift_spec e m hf s).2.1 _ (Ioo_subset_Ico_self (hf.arc_sub s (hσ y hyR).1))]
    apply div_self
    intro h0
    apply hf.off_zero s (σ y)
    rw [← pt_value' (hne y hyR), h0]
  have hκc : ContinuousOn κ (Ioo (Datum.receiverEnds e m s).1 (Datum.receiverEnds e m s).2) := by
    have h1 : ContinuousOn (fun y : ℝ => Datum.edgeLog e m (y + fullTurn * (Datum.offsets e m s : ℝ)))
        (Ioo (Datum.receiverEnds e m s).1 (Datum.receiverEnds e m s).2) := by
      have hg : ContinuousOn (fun y : ℝ => ((y + fullTurn * (Datum.offsets e m s : ℝ) : ℝ) : ℂ) * Complex.I)
          (Ioo (Datum.receiverEnds e m s).1 (Datum.receiverEnds e m s).2) :=
        ((Complex.continuous_ofReal.comp (continuous_id.add continuous_const)).mul continuous_const).continuousOn
      refine (logChart_spec e m hf).1.comp hg fun y hy => ⟨by simp, ?_⟩
      show Datum.edge e m (y + fullTurn * (Datum.offsets e m s : ℝ)) ≠ pole
      rw [hedge y (hI hy)]
      exact hne y (hI hy)
    have h2 : ContinuousOn (fun y => Datum.lineLift e m s (σ y))
        (Ioo (Datum.receiverEnds e m s).1 (Datum.receiverEnds e m s).2) :=
      (lineLift_spec e m hf s).1.comp hcont fun y hy => Ioo_subset_Ico_self (hf.arc_sub s (hσ y (hI hy)).1)
    exact h1.sub h2
  have hμ := mid_mem_ends e m hf s
  have hval := exp_const isPreconnected_Ioo hκc hκe ha hμ
  have hσμ : σ (Datum.midAngle e m s) = Datum.midTime e s :=
    (huniq _ (hI hμ) _ (Ioo_subset_Icc_self (hf.arc_sub s (midTime_mem e m hf s)))
      (midAngle_spec e m hf s).2.2).symm
  have hσa : σ a' = t := (huniq a' (hI ha) t (Ioo_subset_Icc_self (hf.arc_sub s ht)) hrt).symm
  have hκμ : κ (Datum.midAngle e m s) = 0 := by
    show Datum.edgeLog e m (Datum.midAngle e m s + fullTurn * (Datum.offsets e m s : ℝ)) -
      Datum.lineLift e m s (σ (Datum.midAngle e m s)) = 0
    rw [hσμ, (lineLift_spec e m hf s).2.2, sub_self]
  have h0 : Datum.edgeLog e m (a' + fullTurn * (Datum.offsets e m s : ℝ)) - Datum.lineLift e m s (σ a') = 0 :=
    hval.trans hκμ
  rw [hσa] at h0
  exact sub_eq_zero.1 h0

/-- Near a point of the receiver, moved by whole turns, the boundary runs along line `s` in the direction given
by the side, and the logarithm of the boundary point is the lift of the line shifted by the turns. -/
theorem local_data (e : Exp) (m : Curve × Curve) (hf : Fit e m) (s : Bool) (a : ℝ)
    (ha : a ∈ Ioo (Datum.receiverEnds e m s).1 (Datum.receiverEnds e m s).2) (n : ℤ) (u : ℝ)
    (hu : u = a + fullTurn * (Datum.offsets e m s : ℝ) - fullTurn * (n : ℝ)) :
    ∃ ε > 0, ∃ τ : ℝ → ℝ,
      (∀ y ∈ Ioo (u - ε) (u + ε), τ y ∈ e.arc s ∧ (Datum.lineOf m s).run (τ y) = Datum.edge e m y ∧
        Datum.edgeLog e m y = Datum.lineLift e m s (τ y) + ((-n : ℤ) : ℂ) * (fullTurn : ℂ) * Complex.I) ∧
      (if e.side false then StrictAntiOn τ (Ioo (u - ε) (u + ε)) else StrictMonoOn τ (Ioo (u - ε) (u + ε))) := by
  have haR : a ∈ Datum.receiverSet e m s := Datum.ends_subset e m s ha
  obtain ⟨-, hruns⟩ := haR
  have hgen : ∃ ε₀ > 0, ∃ τ₀ : ℝ → ℝ, (∀ y ∈ Ioo (a - ε₀) (a + ε₀), τ₀ y ∈ Ico (0 : ℝ) 1 ∧
      (Datum.lineOf m s).run (τ₀ y) = Datum.edge e m y) ∧
      (if e.side false then StrictAntiOn τ₀ (Ioo (a - ε₀) (a + ε₀))
        else StrictMonoOn τ₀ (Ioo (a - ε₀) (a + ε₀))) := by
    by_cases hside : e.side false = true
    · rw [if_pos hside] at hruns
      obtain ⟨ε₀, hε₀, τ₀, hmono, hspec⟩ := hruns
      exact ⟨ε₀, hε₀, τ₀, hspec, by rw [if_pos hside]; exact hmono⟩
    · rw [if_neg hside] at hruns
      obtain ⟨ε₀, hε₀, τ₀, hmono, hspec⟩ := hruns
      exact ⟨ε₀, hε₀, τ₀, hspec, by rw [if_neg hside]; exact hmono⟩
  obtain ⟨ε₀, hε₀, τ₀, hτ₀, hdir₀⟩ := hgen
  have hA : 0 < a - (Datum.receiverEnds e m s).1 := by linarith [ha.1]
  have hB : 0 < (Datum.receiverEnds e m s).2 - a := by linarith [ha.2]
  obtain ⟨ε, hε0, hε1, hε2, hε3⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε₀ ∧ ε ≤ a - (Datum.receiverEnds e m s).1 ∧
      ε ≤ (Datum.receiverEnds e m s).2 - a :=
    ⟨min ε₀ (min (a - (Datum.receiverEnds e m s).1) ((Datum.receiverEnds e m s).2 - a)),
      lt_min hε₀ (lt_min hA hB), min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  refine ⟨ε, hε0, fun y => τ₀ (y - u + a), fun y hy => ?_, ?_⟩
  · show τ₀ (y - u + a) ∈ e.arc s ∧ (Datum.lineOf m s).run (τ₀ (y - u + a)) = Datum.edge e m y ∧
      Datum.edgeLog e m y = Datum.lineLift e m s (τ₀ (y - u + a)) + ((-n : ℤ) : ℂ) * (fullTurn : ℂ) * Complex.I
    have hy' : y - u + a ∈ Ioo (a - ε₀) (a + ε₀) := ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hyR : y - u + a ∈ Ioo (Datum.receiverEnds e m s).1 (Datum.receiverEnds e m s).2 :=
      ⟨by linarith [hy.1], by linarith [hy.2]⟩
    obtain ⟨t, ht, hrt⟩ := (Datum.ends_subset e m s hyR).1
    obtain ⟨h1, h2⟩ := hτ₀ _ hy'
    have htt : τ₀ (y - u + a) = t := by
      have hm : τ₀ (y - u + a) ∈ (Datum.lineOf m s).times ((Datum.lineOf m s).run t) :=
        ⟨Ico_subset_Icc_self h1, h2.trans hrt.symm⟩
      rw [hf.times_arc s t ht] at hm
      exact hm
    have hey : Datum.edge e m y = Datum.edge e m (y - u + a) := by
      rw [← edge_add_turns e m (y - u + a) (Datum.offsets e m s - n)]
      congr 1
      rw [hu]
      push_cast
      ring
    refine ⟨by rw [htt]; exact ht, by rw [htt, hrt, hey], ?_⟩
    rw [htt, ← kappa_zero e m hf s _ hyR t ht hrt]
    have hne : Datum.edge e m ((y - u + a) + fullTurn * (Datum.offsets e m s : ℝ)) ≠ pole := by
      rw [edge_add_turns, ← hrt]
      exact hf.off_pole s t (Ioo_subset_Ico_self (hf.arc_sub s ht))
    rw [← edgeLog_turns e m hf _ hne (-n)]
    congr 1
    rw [hu]
    push_cast
    ring
  · by_cases hside : e.side false = true
    · rw [if_pos hside] at hdir₀ ⊢
      intro y1 hy1 y2 hy2 hlt
      exact hdir₀ ⟨by linarith [hy1.1], by linarith [hy1.2]⟩ ⟨by linarith [hy2.1], by linarith [hy2.2]⟩
        (by linarith)
    · rw [if_neg hside] at hdir₀ ⊢
      intro y1 hy1 y2 hy2 hlt
      exact hdir₀ ⟨by linarith [hy1.1], by linarith [hy1.2]⟩ ⟨by linarith [hy2.1], by linarith [hy2.2]⟩
        (by linarith)

/-- Near a point where the boundary runs along the arc of line `s` with a known lift, the datum `HeightAt` has
only the value read from that lift and direction. -/
theorem heightAt_unique (p : PairParameters) (e : Exp) (m : Curve × Curve) (hf : Fit e m) (s : Bool) (y δ : ℝ)
    (hδ : 0 < δ) (τ : ℝ → ℝ) (k : ℤ)
    (hτ : ∀ z ∈ Ioo (y - δ) (y + δ), τ z ∈ e.arc s ∧ (Datum.lineOf m s).run (τ z) = Datum.edge e m z ∧
      Datum.edgeLog e m z = Datum.lineLift e m s (τ z) + (k : ℂ) * (fullTurn : ℂ) * Complex.I)
    (v : ℝ) (hv : Datum.HeightAt p e m y v) :
    (StrictMonoOn τ (Ioo (y - δ) (y + δ)) → v = Datum.leftValue p - Datum.colour p s - k * p.r) ∧
    (StrictAntiOn τ (Ioo (y - δ) (y + δ)) → v = Datum.rightValue p - Datum.colour p s - k * p.r) := by
  obtain ⟨j, k', ε, hε, τ', hτ', hdir⟩ := hv
  obtain ⟨d, hd0, hd1, hd2⟩ : ∃ d : ℝ, 0 < d ∧ d ≤ δ ∧ d ≤ ε :=
    ⟨min δ ε, lt_min hδ hε, min_le_left _ _, min_le_right _ _⟩
  have hsub1 : Ioo (y - d) (y + d) ⊆ Ioo (y - δ) (y + δ) := Ioo_subset_Ioo (by linarith) (by linarith)
  have hsub2 : Ioo (y - d) (y + d) ⊆ Ioo (y - ε) (y + ε) := Ioo_subset_Ioo (by linarith) (by linarith)
  have hy0 : y ∈ Ioo (y - d) (y + d) := ⟨by linarith, by linarith⟩
  have hy1 : y + d / 2 ∈ Ioo (y - d) (y + d) := ⟨by linarith, by linarith⟩
  have hlt : y < y + d / 2 := by linarith
  have hpt : ∀ z ∈ Ioo (y - d) (y + d), (Datum.lineOf m j).run (τ' z) = (Datum.lineOf m s).run (τ z) := by
    intro z hz
    obtain ⟨h1, -, h3⟩ := hτ z (hsub1 hz)
    obtain ⟨h4, h5⟩ := hτ' z (hsub2 hz)
    have hs1 := (lineLift_spec e m hf s).2.1 (τ z) (Ioo_subset_Ico_self (hf.arc_sub s h1))
    have hj1 := (lineLift_spec e m hf j).2.1 (τ' z) h4
    have hexp := congrArg Complex.exp (h3.symm.trans h5)
    rw [Complex.exp_add, Complex.exp_add, exp_turns, exp_turns, mul_one, mul_one, hs1, hj1] at hexp
    exact value_inj (hf.off_pole j _ h4) (hf.off_pole s _ (Ioo_subset_Ico_self (hf.arc_sub s h1))) hexp.symm
  have hjs : s = j := by
    by_contra hne
    have hj : j = !s := by
      cases j <;> cases s <;> first | rfl | exact absurd rfl hne
    have h1 := (hτ y (hsub1 hy0)).1
    have h2 := hpt y hy0
    rw [hj] at h2
    refine disjoint_left.1 (hf.disj s) ⟨τ y, h1, rfl⟩ ?_
    rw [← h2]
    exact run_mem_trace _ _
  subst hjs
  have hτeq : ∀ z ∈ Ioo (y - d) (y + d), τ' z = τ z := by
    intro z hz
    have h1 := (hτ z (hsub1 hz)).1
    have hm : τ' z ∈ (Datum.lineOf m s).times ((Datum.lineOf m s).run (τ z)) :=
      ⟨Ico_subset_Icc_self (hτ' z (hsub2 hz)).1, hpt z hz⟩
    rw [hf.times_arc s _ h1] at hm
    exact hm
  have hk : k' = k := by
    have h3 := (hτ y (hsub1 hy0)).2.2
    have h5 := (hτ' y (hsub2 hy0)).2
    rw [hτeq y hy0] at h5
    have e1 : ((k : ℂ) - k') * ((fullTurn : ℂ) * Complex.I) = 0 := by
      linear_combination h5 - h3
    have hT : ((fullTurn : ℂ) * Complex.I) ≠ 0 := by
      refine mul_ne_zero ?_ Complex.I_ne_zero
      unfold fullTurn
      exact_mod_cast (by positivity : (2 * π : ℝ) ≠ 0)
    have e2 := sub_eq_zero.1 ((mul_eq_zero.1 e1).resolve_right hT)
    exact_mod_cast e2.symm
  subst hk
  refine ⟨fun hmono => ?_, fun hanti => ?_⟩
  · rcases hdir with ⟨-, hv⟩ | ⟨hanti', -⟩
    · exact hv
    · exfalso
      have a1 := hmono (hsub1 hy0) (hsub1 hy1) hlt
      have a2 := hanti' (hsub2 hy0) (hsub2 hy1) hlt
      rw [hτeq _ hy0, hτeq _ hy1] at a2
      linarith
  · rcases hdir with ⟨hmono', -⟩ | ⟨-, hv⟩
    · exfalso
      have a1 := hanti (hsub1 hy0) (hsub1 hy1) hlt
      have a2 := hmono' (hsub2 hy0) (hsub2 hy1) hlt
      rw [hτeq _ hy0, hτeq _ hy1] at a2
      linarith
    · exact hv

/-- **The datum on a receiver.** At a point of the receiver of line `s`, moved by the offset and brought back into
one turn, `heightFrom` is the value of the side, minus the colour, plus one `r` for each turn removed. -/
theorem heightFrom_eq (p : PairParameters) (e : Exp) (m : Curve × Curve) (hf : Fit e m) (s : Bool) (a : ℝ)
    (ha : a ∈ Ioo (Datum.receiverEnds e m s).1 (Datum.receiverEnds e m s).2) :
    Datum.heightFrom p e m (a + fullTurn * (Datum.offsets e m s : ℝ) -
        fullTurn * (⌊(a + fullTurn * (Datum.offsets e m s : ℝ)) / fullTurn⌋ : ℤ)) =
      (if e.side false then Datum.rightValue p else Datum.leftValue p) - Datum.colour p s +
        (⌊(a + fullTurn * (Datum.offsets e m s : ℝ)) / fullTurn⌋ : ℤ) * p.r := by
  set n : ℤ := ⌊(a + fullTurn * (Datum.offsets e m s : ℝ)) / fullTurn⌋ with hn
  obtain ⟨ε, hε, τ, hτ, hdir⟩ := local_data e m hf s a ha n _ rfl
  set u := a + fullTurn * (Datum.offsets e m s : ℝ) - fullTurn * (n : ℝ) with hu
  set v₀ := (if e.side false then Datum.rightValue p else Datum.leftValue p) - Datum.colour p s + (n : ℝ) * p.r
    with hv₀
  have hat : ∀ y ∈ Ioo (u - ε) (u + ε), Datum.HeightAt p e m y v₀ ∧
      ∀ v, Datum.HeightAt p e m y v → v = v₀ := by
    intro y hy
    obtain ⟨δ, hδ0, hδ1, hδ2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ y - (u - ε) ∧ δ ≤ u + ε - y :=
      ⟨min (y - (u - ε)) (u + ε - y), lt_min (by linarith [hy.1]) (by linarith [hy.2]), min_le_left _ _,
        min_le_right _ _⟩
    have hsub : Ioo (y - δ) (y + δ) ⊆ Ioo (u - ε) (u + ε) := Ioo_subset_Ioo (by linarith) (by linarith)
    have hτ' : ∀ z ∈ Ioo (y - δ) (y + δ), τ z ∈ e.arc s ∧ (Datum.lineOf m s).run (τ z) = Datum.edge e m z ∧
        Datum.edgeLog e m z = Datum.lineLift e m s (τ z) + ((-n : ℤ) : ℂ) * (fullTurn : ℂ) * Complex.I :=
      fun z hz => hτ z (hsub hz)
    have hU := heightAt_unique p e m hf s y δ hδ0 τ (-n) hτ'
    have hdat : ∀ z ∈ Ioo (y - δ) (y + δ), τ z ∈ Ico (0 : ℝ) 1 ∧
        Datum.edgeLog e m z = Datum.lineLift e m s (τ z) + ((-n : ℤ) : ℂ) * (fullTurn : ℂ) * Complex.I :=
      fun z hz => ⟨Ioo_subset_Ico_self (hf.arc_sub s (hτ' z hz).1), (hτ' z hz).2.2⟩
    by_cases hside : e.side false = true
    · rw [if_pos hside] at hdir
      have hanti := hdir.mono hsub
      have hv : v₀ = Datum.rightValue p - Datum.colour p s - ((-n : ℤ) : ℝ) * p.r := by
        rw [hv₀, if_pos hside]
        push_cast
        ring
      refine ⟨⟨s, -n, δ, hδ0, τ, hdat, Or.inr ⟨hanti, hv⟩⟩, fun v hv' => ?_⟩
      rw [hv]
      exact (hU v hv').2 hanti
    · rw [if_neg hside] at hdir
      have hmono := hdir.mono hsub
      have hv : v₀ = Datum.leftValue p - Datum.colour p s - ((-n : ℤ) : ℝ) * p.r := by
        rw [hv₀, if_neg hside]
        push_cast
        ring
      refine ⟨⟨s, -n, δ, hδ0, τ, hdat, Or.inl ⟨hmono, hv⟩⟩, fun v hv' => ?_⟩
      rw [hv]
      exact (hU v hv').1 hmono
  have hex : ∃ ε' > 0, ∀ y ∈ Ioo u (u + ε'), Datum.HeightAt p e m y v₀ :=
    ⟨ε, hε, fun y hy => (hat y ⟨by linarith [hy.1], hy.2⟩).1⟩
  obtain ⟨ε₁, hε₁, h₁⟩ := Classical.epsilon_spec
    (p := fun v => ∃ ε > 0, ∀ y ∈ Ioo u (u + ε), Datum.HeightAt p e m y v) ⟨v₀, hex⟩
  obtain ⟨d, hd0, hd1, hd2⟩ : ∃ d : ℝ, 0 < d ∧ d ≤ ε ∧ d ≤ ε₁ :=
    ⟨min ε ε₁, lt_min hε hε₁, min_le_left _ _, min_le_right _ _⟩
  have hy : u + d / 2 ∈ Ioo u (u + ε₁) := ⟨by linarith, by linarith⟩
  exact (hat (u + d / 2) ⟨by linarith, by linarith⟩).2 _ (h₁ (u + d / 2) hy)

/-- A function which is locally constant at every point of `(c, u]` is constant there. -/
theorem const_on_Ioc (h : ℝ → ℝ) (c u : ℝ)
    (hloc : ∀ y ∈ Ioc c u, ∃ ε > 0, ∀ z ∈ Ioo (y - ε) (y + ε), h z = h y) :
    ∀ y ∈ Ioc c u, h y = h u := by
  intro y hy
  haveI : PreconnectedSpace (Ioc c u) := isPreconnected_iff_preconnectedSpace.1 isPreconnected_Ioc
  have hlc : IsLocallyConstant (fun z : Ioc c u => h z) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro z
    obtain ⟨ε, hε, hz⟩ := hloc z z.2
    have h1 : ∀ᶠ w in 𝓝 (z : ℝ), h w = h z :=
      Filter.eventually_of_mem (Ioo_mem_nhds (by linarith) (by linarith)) hz
    exact (continuous_subtype_val.tendsto z).eventually h1
  exact hlc.apply_eq_of_preconnectedSpace ⟨y, hy⟩ ⟨u, right_mem_Ioc.2 (hy.1.trans_le hy.2)⟩

/-- The differences after a point beyond `u` do not count in the value at `u`. -/
theorem tele_zero (h : ℝ → ℝ) (g : ℝ × ℝ → ℝ) (u : ℝ) (hg2 : ∀ x y : ℝ, ¬ x ≤ u → g (x, y) = 0) :
    ∀ (l : List ℝ) (a : ℝ), (∀ b ∈ l, u < b) →
      ((List.zipWith (fun a b => (b, h b - h a)) (a :: l) l).map g).sum = 0 := by
  intro l
  induction l with
  | nil =>
    intro a _
    simp
  | cons b l ih =>
    intro a hb
    rw [List.zipWith_cons_cons, List.map_cons, List.sum_cons,
      ih b (fun d hd => hb d (List.mem_cons.2 (Or.inr hd))),
      hg2 b (h b - h a) (not_le.2 (hb b (List.mem_cons.2 (Or.inl rfl))))]
    ring

/-- The differences of `h` along an increasing list, counted up to `u`, add up to `h c - h a`, where `c` is the last
point of the list not beyond `u`. -/
theorem tele (h : ℝ → ℝ) (u : ℝ) : ∀ (l : List ℝ) (a : ℝ), l.Pairwise (· < ·) → (∀ b ∈ l, a < b) → a ≤ u →
    ∃ c ∈ a :: l, c ≤ u ∧ (∀ b ∈ l, c < b → u < b) ∧ ∀ g : ℝ × ℝ → ℝ,
      (∀ x y : ℝ, x ≤ u → g (x, y) = y) → (∀ x y : ℝ, ¬ x ≤ u → g (x, y) = 0) →
      ((List.zipWith (fun a b => (b, h b - h a)) (a :: l) l).map g).sum = h c - h a := by
  intro l
  induction l with
  | nil =>
    intro a _ _ ha
    refine ⟨a, List.mem_cons.2 (Or.inl rfl), ha, fun b hb => by simp at hb, fun g _ _ => ?_⟩
    simp
  | cons b l ih =>
    intro a hp hab hau
    rw [List.pairwise_cons] at hp
    have hbl : ∀ d ∈ l, b < d := hp.1
    by_cases hbu : b ≤ u
    · obtain ⟨c, hc, hcu, hcl, hsum⟩ := ih b hp.2 hbl hbu
      refine ⟨c, List.mem_cons.2 (Or.inr hc), hcu, fun d hd hcd => ?_, fun g hg1 hg2 => ?_⟩
      · rcases List.mem_cons.1 hd with hdb | hd'
        · exfalso
          rcases List.mem_cons.1 hc with hcb | hc'
          · rw [hcb, hdb] at hcd
            exact lt_irrefl _ hcd
          · rw [hdb] at hcd
            exact lt_asymm (hbl _ hc') hcd
        · exact hcl d hd' hcd
      · rw [List.zipWith_cons_cons, List.map_cons, List.sum_cons, hsum g hg1 hg2, hg1 b (h b - h a) hbu]
        ring
    · refine ⟨a, List.mem_cons.2 (Or.inl rfl), hau, fun d hd _ => ?_, fun g hg1 hg2 => ?_⟩
      · rcases List.mem_cons.1 hd with hdb | hd'
        · rw [hdb]
          exact not_le.1 hbu
        · exact lt_trans (not_le.1 hbu) (hbl d hd')
      · rw [List.zipWith_cons_cons, List.map_cons, List.sum_cons,
          tele_zero h g u hg2 l b (fun d hd => lt_trans (not_le.1 hbu) (hbl d hd)), hg2 b (h b - h a) hbu]
        ring

/-- **The step function is the datum.** Under `Stepped`, in the open turn, the value of the step function of the
true marks is `heightFrom`. -/
theorem value_eq (p : PairParameters) (e : Exp) (m : Curve × Curve) (hs : Stepped p e m) (u : ℝ)
    (hu : u ∈ Ioo 0 fullTurn) : (trueObs p e m).boundary.value u = Datum.heightFrom p e m u := by
  obtain ⟨hfin, hright⟩ := hs
  obtain ⟨l, hl⟩ : ∃ l : List ℝ, l = hfin.toFinset.sort (· ≤ ·) := ⟨_, rfl⟩
  have hjl : Datum.jumps p e m = (0, Datum.heightFrom p e m 0) ::
      List.zipWith (fun a b => (b, Datum.heightFrom p e m b - Datum.heightFrom p e m a)) (0 :: l) l := by
    subst hl
    unfold Datum.jumps
    exact dif_pos hfin
  have hmem : ∀ b ∈ l, b ∈ Datum.breaks p e m := fun b hb => by
    rw [hl, Finset.mem_sort, Set.Finite.mem_toFinset] at hb
    exact hb
  have hpw : l.Pairwise (· < ·) := by
    rw [hl]
    exact (hfin.toFinset.sortedLT_sort).pairwise
  obtain ⟨c, hc, hcu, hcl, hsum⟩ :=
    tele (Datum.heightFrom p e m) u l 0 hpw (fun b hb => (hmem b hb).1.1) hu.1.le
  have hval : (trueObs p e m).boundary.value u = Datum.heightFrom p e m c := by
    have key : ∀ g : ℝ × ℝ → ℝ, (∀ x y : ℝ, x ≤ u → g (x, y) = y) → (∀ x y : ℝ, ¬ x ≤ u → g (x, y) = 0) →
        ((Datum.jumps p e m).map g).sum = Datum.heightFrom p e m c := by
      intro g hg1 hg2
      rw [hjl, List.map_cons, List.sum_cons, hsum g hg1 hg2, hg1 0 _ hu.1.le]
      ring
    unfold OuterObservation.boundary
    refine key _ ?_ ?_
    · intro x y hx
      exact if_pos hx
    · intro x y hx
      exact if_neg hx
  rw [hval]
  have hc0 : c ∈ insert (0 : ℝ) (Datum.breaks p e m) := by
    rcases List.mem_cons.1 hc with h0 | hc'
    · rw [h0]
      exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (hmem c hc')
  have hc00 : 0 ≤ c := by
    rcases Set.mem_insert_iff.1 hc0 with h0 | hc'
    · exact le_of_eq h0.symm
    · exact hc'.1.1.le
  rcases eq_or_lt_of_le hcu with heq | hlt
  · rw [heq]
  obtain ⟨ε, hε, hεc⟩ := hright c hc0
  have hloc : ∀ y ∈ Ioc c u, ∃ δ > 0, ∀ z ∈ Ioo (y - δ) (y + δ),
      Datum.heightFrom p e m z = Datum.heightFrom p e m y := by
    intro y hy
    by_contra hno
    have hb : y ∈ Datum.breaks p e m := ⟨⟨by linarith [hy.1], by linarith [hy.2, hu.2]⟩, hno⟩
    have hyl : y ∈ l := by
      rw [hl, Finset.mem_sort, Set.Finite.mem_toFinset]
      exact hb
    linarith [hcl y hyl hy.1, hy.2]
  have hconst := const_on_Ioc (Datum.heightFrom p e m) c u hloc
  obtain ⟨d, hd0, hd1, hd2⟩ : ∃ d : ℝ, 0 < d ∧ d < ε ∧ d ≤ u - c :=
    ⟨min (ε / 2) (u - c), lt_min (by linarith) (by linarith),
      lt_of_le_of_lt (min_le_left _ _) (by linarith), min_le_right _ _⟩
  rw [← hεc (c + d) ⟨by linarith, by linarith⟩]
  exact hconst (c + d) ⟨by linarith, by linarith⟩

theorem main_eq (p : PairParameters) (e : Exp) (m : Curve × Curve) (hf : Fit e m) (hs : Stepped p e m) (s : Bool)
    (a : ℝ) (ha : a ∈ Ioo (Datum.receiverEnds e m s).1 (Datum.receiverEnds e m s).2)
    (hu : a + fullTurn * (Datum.offsets e m s : ℝ) -
      fullTurn * (⌊(a + fullTurn * (Datum.offsets e m s : ℝ)) / fullTurn⌋ : ℤ) ∈ Ioo 0 fullTurn) :
    (trueObs p e m).height p (a + fullTurn * (Datum.offsets e m s : ℝ)) + (if s then p.d else 0) =
      if e.side false then Datum.rightValue p else Datum.leftValue p := by
  unfold OuterObservation.height
  rw [value_eq p e m hs _ hu, heightFrom_eq p e m hf s a ha]
  unfold Datum.colour
  ring

end Piece


/-- **The heights on the receivers**, when the datum is a finite step function: the second clause of `matched`. -/
theorem heights_of_stepped (p : PairParameters) (hp : p.good) (e : Exp) (x : DirectedPair) (γ : Ray × Ray)
    (h : Base e x γ) (hs : Stepped p e (line e x γ false, line e x γ true)) :
    let M := trueObs p e (line e x γ false, line e x γ true)
    ∀ s : Bool, ∃ c : ℝ, (c = π * chi p.q / 2 - lam p.q ∨ c = lam p.q - 3 * π * chi p.q / 2) ∧
      ∀ a ∈ M.receivers s,
        let x := a + fullTurn * M.offsets s
        let u := x - fullTurn * (⌊x / fullTurn⌋ : ℤ)
        u ∈ Ioo 0 fullTurn → u ∉ M.boundary.changes → M.height p x + (if s then p.d else 0) = c := by
  intro M s
  refine ⟨if e.side false then Datum.rightValue p else Datum.leftValue p, ?_, ?_⟩
  · unfold Datum.rightValue Datum.leftValue
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  · intro a ha x' u hu _
    exact Piece.main_eq p e _ (Piece.fit_of_base e x γ h) hs s a ha hu

/-- The second clause of `matched` for the true marks, almost surely. -/
theorem receiver_heights (p : PairParameters) (P : Measure DirectedPair) (hp : p.good) (hP : OrderedResampling p P)
    (J : Measure DirectedPair) (hJ : J = P) (e : Exp) (S : Source p J e) :
    ∀ᵐ ω ∂S.μ, Base e (S.X ω) (S.Γ ω) →
      let M := trueObs p e (line e (S.X ω) (S.Γ ω) false, line e (S.X ω) (S.Γ ω) true)
      ∀ s : Bool, ∃ c : ℝ, (c = π * chi p.q / 2 - lam p.q ∨ c = lam p.q - 3 * π * chi p.q / 2) ∧
        ∀ a ∈ M.receivers s,
          let x := a + fullTurn * M.offsets s
          let u := x - fullTurn * (⌊x / fullTurn⌋ : ℤ)
          u ∈ Ioo 0 fullTurn → u ∉ M.boundary.changes → M.height p x + (if s then p.d else 0) = c := by
  filter_upwards [boundary_steps p P hp hP J hJ e S] with ω hω hb
  exact heights_of_stepped p hp e _ _ hb (hω hb)

theorem fullTurn_pos' : (0 : ℝ) < fullTurn := by
  unfold fullTurn
  positivity

theorem cis_turn (y : ℝ) (k : ℤ) : cis (y + fullTurn * k) = cis y := by
  unfold cis fullTurn
  have h : (((y + 2 * π * (k : ℝ) : ℝ)) : ℂ) * Complex.I
      = (y : ℂ) * Complex.I + (k : ℂ) * (2 * (π : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- A turn of an arc shorter than a turn holds no end of another turn of it. -/
theorem turns_apart {a b : ℝ} (hb : b - a < fullTurn) {k k' : ℤ} {t : ℝ}
    (ht : t = a + fullTurn * k ∨ t = b + fullTurn * k) :
    t ∉ Ioo (a + fullTurn * k') (b + fullTurn * k') := by
  intro h
  have hT := fullTurn_pos'
  rcases ht with rfl | rfl
  · have h1 : (0 : ℝ) < fullTurn * ((k : ℝ) - k') := by
      have := h.1
      linarith
    have h2 : fullTurn * ((k : ℝ) - k') < fullTurn * 1 := by
      have := h.2
      linarith
    have h3 : (0 : ℝ) < ((k - k' : ℤ) : ℝ) := by
      push_cast
      exact pos_of_mul_pos_right h1 hT.le
    have h4 : ((k - k' : ℤ) : ℝ) < 1 := by
      push_cast
      exact lt_of_mul_lt_mul_left h2 hT.le
    have h5 : (0 : ℤ) < k - k' := by exact_mod_cast h3
    have h6 : k - k' < (1 : ℤ) := by exact_mod_cast h4
    omega
  · have h1 : fullTurn * ((k : ℝ) - k') < fullTurn * 0 := by
      have := h.2
      linarith
    have h2 : fullTurn * (-1) < fullTurn * ((k : ℝ) - k') := by
      have := h.1
      linarith
    have h3 : ((k - k' : ℤ) : ℝ) < 0 := by
      push_cast
      exact lt_of_mul_lt_mul_left h1 hT.le
    have h4 : (-1 : ℝ) < ((k - k' : ℤ) : ℝ) := by
      push_cast
      exact lt_of_mul_lt_mul_left h2 hT.le
    have h5 : k - k' < (0 : ℤ) := by exact_mod_cast h3
    have h6 : (-1 : ℤ) < k - k' := by exact_mod_cast h4
    omega

/-- **The receiver is the arc which holds the middle angle.** -/
theorem receiverEnds_of_arc (e : Exp) (x : DirectedPair) (γ : Ray × Ray) (h : Base e x γ) (j : Bool) :
    let m := (line e x γ false, line e x γ true)
    ∃ A B : ℝ, Datum.receiverEnds e m j = (A, B) ∧ B - A < fullTurn ∧ Datum.midAngle e m j ∈ Ioo A B ∧
      ∃ θ ∈ Ioo A B, Tendsto (fun t => InverseOn (Datum.bare e m).diskChart disc ((pr x j).run t))
        (𝓝[<] (arrive e x γ j)) (𝓝 (pt (cis θ))) := by
  intro m
  have hT := fullTurn_pos'
  obtain ⟨a, b, hab, hlen, hR, ⟨y, hy, hye⟩, θ, hθ, hlim⟩ := receiver_arc e x γ h j
  have hmemR : ∀ (z : ℝ) (k : ℤ), z ∈ Ioo (a + fullTurn * k) (b + fullTurn * k) →
      z ∈ Datum.receiverSet e m j := fun z k hz => by
    rw [hR]
    exact mem_iUnion.2 ⟨k, hz⟩
  -- the middle angle exists
  have hex : ∃ z, z ∈ Ico (0 : ℝ) fullTurn ∧ z ∈ Datum.receiverSet e m j ∧
      (Datum.lineOf m j).run (Datum.midTime e j) = Datum.edge e m z := by
    set n : ℤ := ⌊y / fullTurn⌋ with hn
    refine ⟨y + fullTurn * ((-n : ℤ) : ℝ), ⟨?_, ?_⟩, hmemR _ (-n) ⟨?_, ?_⟩, ?_⟩
    · have h1 : (n : ℝ) * fullTurn ≤ y := (le_div_iff₀ hT).1 (Int.floor_le _)
      push_cast
      linarith
    · have h1 : y < ((n : ℝ) + 1) * fullTurn := (div_lt_iff₀ hT).1 (Int.lt_floor_add_one _)
      push_cast
      linarith
    · linarith [hy.1]
    · linarith [hy.2]
    · rw [← hye]
      simp only [Datum.edge, cis_turn]
      rfl
  have hmid := Classical.epsilon_spec hex
  set μ := Datum.midAngle e m j with hμdef
  have hμR : μ ∈ Datum.receiverSet e m j := hmid.2.1
  rw [hR, mem_iUnion] at hμR
  obtain ⟨k, hk⟩ := hμR
  set A := a + fullTurn * (k : ℝ) with hA
  set B := b + fullTurn * (k : ℝ) with hB
  have hsub : Ioo A B ⊆ Datum.receiverSet e m j := fun z hz => hmemR z k hz
  have hnot : ∀ t, t = A ∨ t = B → t ∉ Datum.receiverSet e m j := by
    intro t ht hmem
    rw [hR, mem_iUnion] at hmem
    obtain ⟨k', hk'⟩ := hmem
    exact turns_apart hlen ht hk'
  have h1 : {z | z ≤ μ ∧ Icc z μ ⊆ Datum.receiverSet e m j} = Ioc A μ := by
    ext z
    constructor
    · rintro ⟨hz, hzs⟩
      refine ⟨?_, hz⟩
      by_contra hc
      exact hnot A (Or.inl rfl) (hzs ⟨not_lt.1 hc, hk.1.le⟩)
    · rintro ⟨hz, hz'⟩
      exact ⟨hz', fun w hw => hsub ⟨hz.trans_le hw.1, hw.2.trans_lt hk.2⟩⟩
  have h2 : {z | μ ≤ z ∧ Icc μ z ⊆ Datum.receiverSet e m j} = Ico μ B := by
    ext z
    constructor
    · rintro ⟨hz, hzs⟩
      refine ⟨hz, ?_⟩
      by_contra hc
      exact hnot B (Or.inr rfl) (hzs ⟨hk.2.le, not_lt.1 hc⟩)
    · rintro ⟨hz, hz'⟩
      exact ⟨hz, fun w hw => hsub ⟨hk.1.trans_le hw.1, hw.2.trans_lt hz'⟩⟩
  refine ⟨A, B, ?_, by rw [hA, hB]; linarith, hk, θ + fullTurn * (k : ℝ),
    ⟨by rw [hA]; linarith [hθ.1], by rw [hB]; linarith [hθ.2]⟩, ?_⟩
  · unfold Datum.receiverEnds
    rw [← hμdef, h1, h2, csInf_Ioc hk.1, csSup_Ico hk.2]
  · rw [cis_turn]
    exact hlim

/-- **The order of the receivers**: with the offsets the second one lies above the first and below its next copy. -/
theorem receivers_order (e : Exp) (x : DirectedPair) (γ : Ray × Ray) (h : Base e x γ)
    (hdis : Disjoint (cis '' Ioo (Datum.receiverEnds e (line e x γ false, line e x γ true) false).1
        (Datum.receiverEnds e (line e x γ false, line e x γ true) false).2)
      (cis '' Ioo (Datum.receiverEnds e (line e x γ false, line e x γ true) true).1
        (Datum.receiverEnds e (line e x γ false, line e x γ true) true).2)) :
    let m := (line e x γ false, line e x γ true)
    ∀ s ∈ Ioo (Datum.receiverEnds e m false).1 (Datum.receiverEnds e m false).2,
    ∀ t ∈ Ioo (Datum.receiverEnds e m true).1 (Datum.receiverEnds e m true).2,
      (t + fullTurn * Datum.offsets e m true) - (s + fullTurn * Datum.offsets e m false) ∈ Ioo 0 fullTurn := by
  intro m s hs t ht
  have hT := fullTurn_pos'
  obtain ⟨A, B, hAB, hlen, hμ, -⟩ := receiverEnds_of_arc e x γ h false
  obtain ⟨C, E, hCE, hlen', hμ', -⟩ := receiverEnds_of_arc e x γ h true
  rw [hAB] at hs hdis
  rw [hCE] at ht hdis
  change s ∈ Ioo A B at hs
  change t ∈ Ioo C E at ht
  change Disjoint (cis '' Ioo A B) (cis '' Ioo C E) at hdis
  set μ := Datum.midAngle e m false with hμdef
  set ν := Datum.midAngle e m true with hνdef
  have ho0 : Datum.offsets e m false = 0 := rfl
  have ho1 : Datum.offsets e m true = ⌊(μ - ν) / fullTurn⌋ + 1 := rfl
  set o : ℤ := Datum.offsets e m true with ho
  have hlow : μ < ν + fullTurn * (o : ℝ) := by
    have h1 : μ - ν < ((⌊(μ - ν) / fullTurn⌋ : ℝ) + 1) * fullTurn :=
      (div_lt_iff₀ hT).1 (Int.lt_floor_add_one _)
    rw [ho1]
    push_cast
    linarith
  have hhigh : ν + fullTurn * (o : ℝ) ≤ μ + fullTurn := by
    have h1 : (⌊(μ - ν) / fullTurn⌋ : ℝ) * fullTurn ≤ μ - ν := (le_div_iff₀ hT).1 (Int.floor_le _)
    rw [ho1]
    push_cast
    linarith
  have hapart : ∀ (w : ℝ) (k : ℤ), w ∈ Ioo A B → w + fullTurn * k ∈ Ioo (C + fullTurn * o) (E + fullTurn * o) →
      False := by
    intro w k hw hw'
    have h1 : w + fullTurn * ((k - o : ℤ) : ℝ) ∈ Ioo C E := by
      push_cast
      exact ⟨by linarith [hw'.1], by linarith [hw'.2]⟩
    exact disjoint_left.1 hdis ⟨w, hw, rfl⟩ ⟨_, h1, cis_turn _ _⟩
  have hν' : ν + fullTurn * (o : ℝ) ∈ Ioo (C + fullTurn * o) (E + fullTurn * o) :=
    ⟨by linarith [hμ'.1], by linarith [hμ'.2]⟩
  have hne : ν + fullTurn * (o : ℝ) < μ + fullTurn := by
    refine lt_of_le_of_ne hhigh fun he => hapart μ 1 hμ ?_
    rw [Int.cast_one, mul_one, ← he]
    exact hν'
  have hBC : B ≤ C + fullTurn * (o : ℝ) := by
    by_contra hc
    rw [not_le] at hc
    have h1 : max μ (C + fullTurn * o) < min B (ν + fullTurn * o) :=
      max_lt (lt_min hμ.2 hlow) (lt_min hc hν'.1)
    obtain ⟨w, hw1, hw2⟩ := exists_between h1
    rw [max_lt_iff] at hw1
    rw [lt_min_iff] at hw2
    refine hapart w 0 ⟨hμ.1.trans hw1.1, hw2.1⟩ ?_
    rw [Int.cast_zero, mul_zero, add_zero]
    exact ⟨hw1.2, hw2.2.trans hν'.2⟩
  have hEA : E + fullTurn * (o : ℝ) ≤ A + fullTurn := by
    by_contra hc
    rw [not_le] at hc
    have h1 : max (A + fullTurn) (ν + fullTurn * o) < min (E + fullTurn * o) (μ + fullTurn) :=
      max_lt (lt_min hc (by linarith [hμ.1])) (lt_min hν'.2 hne)
    obtain ⟨w, hw1, hw2⟩ := exists_between h1
    rw [max_lt_iff] at hw1
    rw [lt_min_iff] at hw2
    refine hapart (w - fullTurn) 1 ⟨by linarith [hw1.1], by linarith [hw2.2, hμ.2]⟩ ?_
    rw [Int.cast_one, mul_one, sub_add_cancel]
    exact ⟨hν'.1.trans hw1.2, hw2.1⟩
  rw [ho0, Int.cast_zero, mul_zero, add_zero]
  exact ⟨by linarith [hs.2, ht.1], by linarith [hs.1, ht.2]⟩

/-- **The true marks are a good observation**, from `receiver_arc` and `receiver_heights`. The statement is that of
`goodOn_of_trueData` (E4Data). -/
theorem goodOn_of_pieces (p : PairParameters) (P : Measure DirectedPair) (hp : p.good)
    (hP : OrderedResampling p P) (δ : Decor) (h : TrueData p P δ) : GoodOn p P δ := by
  intro J hJ e S
  filter_upwards [h J hJ e S, receiver_heights p P hp hP J hJ e S] with ω hω hh hb
  have hδ := hω hb
  set x := S.X ω with hx
  set γ := S.Γ ω with hγ
  set m := (line e x γ false, line e x γ true) with hm
  have hdis := receivers_disjoint_of_base p e δ x γ hb hδ
  have hchart := chart_of_base e δ x γ hb
  have hheights := hh hb
  have hM : obs e δ x γ = trueObs p e m := by
    unfold obs trueObs
    simp only [← hm, hδ]
    rfl
  unfold DecorGood
  simp only
  rw [hM] at hdis hchart ⊢
  change Disjoint (cis '' Ioo (Datum.receiverEnds e m false).1 (Datum.receiverEnds e m false).2)
    (cis '' Ioo (Datum.receiverEnds e m true).1 (Datum.receiverEnds e m true).2) at hdis
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := hchart
  have hne : ∀ j, (Datum.receiverEnds e m j).1 < (Datum.receiverEnds e m j).2 := fun j => by
    obtain ⟨A, B, hAB, -, hμ, -⟩ := receiverEnds_of_arc e x γ hb j
    rw [hAB]
    exact hμ.1.trans hμ.2
  obtain ⟨j1, j2⟩ := Datum.jumps_sorted p e m
  refine ⟨⟨c1, c2, c3, c4, c5, c6, c7, hne, hdis, c8, c9, j1, j2⟩,
    ⟨receivers_order e x γ hb hdis, hheights⟩, fun j => ?_⟩
  obtain ⟨A, B, hAB, -, -, θ, hθ, hlim⟩ := receiverEnds_of_arc e x γ hb j
  refine ⟨θ, ?_, hlim⟩
  show θ ∈ Ioo (Datum.receiverEnds e m j).1 (Datum.receiverEnds e m j).2
  rw [hAB]
  exact hθ

#print axioms receiverEnds_of_arc
#print axioms receivers_order
#print axioms side_setting
#print axioms arrival_dir
#print axioms arrival_lands
#print axioms receiver_arc
#print axioms goodOn_of_pieces

end IGBlueprint.E3
#print axioms IGBlueprint.E3.heights_of_stepped

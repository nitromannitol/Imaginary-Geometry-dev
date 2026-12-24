import IGBlueprint.Lib.N78_RcvGood
import IGBlueprint.Lib.N78_RcvSide
import IGBlueprint.Lib.N78_RcvArr
import IGBlueprint.Lib.N1_2Mark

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


end IGBlueprint.E3

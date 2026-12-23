import IGBlueprint.QScratch.E4Good1
import IGBlueprint.QScratch.E4Side
import IGBlueprint.QScratch.E4Arrive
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

/-- **The heights on the receivers**, when the datum is a finite step function: the second clause of `matched`. -/
theorem heights_of_stepped (p : PairParameters) (hp : p.good) (e : Exp) (x : DirectedPair) (γ : Ray × Ray)
    (h : Base e x γ) (hs : Stepped p e (line e x γ false, line e x γ true)) :
    let M := trueObs p e (line e x γ false, line e x γ true)
    ∀ s : Bool, ∃ c : ℝ, (c = π * chi p.q / 2 - lam p.q ∨ c = lam p.q - 3 * π * chi p.q / 2) ∧
      ∀ a ∈ M.receivers s,
        let x := a + fullTurn * M.offsets s
        let u := x - fullTurn * (⌊x / fullTurn⌋ : ℤ)
        u ∈ Ioo 0 fullTurn → u ∉ M.boundary.changes → M.height p x + (if s then p.d else 0) = c := by
  sorry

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

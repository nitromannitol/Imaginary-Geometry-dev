import IGBlueprint.Lib.N78_MwcDat

/-!
# Node 78.1, `ChamberStep`: the reading of a cut on one turn of the held line

`Rd`: the logarithm of the strip, turned so that the gap of the strip is read between the held line `a` and its next turn. `b` is the line of the moving path,
`y u` the time on it of the time `u` of the moving crossing, `τ` the time of the tip of the stub (used if the first path moves).
`exists_rd` gives this for a crossing pair, `turn_one` says that the turn depends on the cut and the held crossing only.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N78_Mxh
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N78_CrossPath IGBlueprint.Lib.N77_2Fin IGBlueprint.Lib.N29_1
open IGBlueprint.Lib.N78_FlfFin (Fine)
open IGBlueprint.Lib.N29_5Fin
open IGBlueprint.Lib.N78_Mwc hiding low

variable {I : AnnularCut} {A B Xh Xm : Curve} {second s s' : Bool} {Λ : ℂ → ℂ} {βA βB : ℝ → ℂ} {θA θB : ℝ → ℝ} {t₁ t₂ r₁ r₂ : ℝ}

/-- The logarithm turned back by `N` turns. -/
def rot (Λ : ℂ → ℂ) (N : ℤ) (w : ℂ) : ℂ := deck (-N) (Λ w)

theorem rot_eq {N : ℤ} {w v : ℂ} : rot Λ N w = v ↔ Λ w = deck N v := by
  unfold rot
  constructor
  · rintro rfl; rw [N78_FlfFin.deck_deck, add_neg_cancel, N78_FlfFin.deck_zero]
  · rintro h; rw [h, N78_FlfFin.deck_deck, neg_add_cancel, N78_FlfFin.deck_zero]

theorem rot_range {N j : ℤ} {w : ℂ} {f : ℝ → ℂ} (h : Λ w ∈ range (deck (N + j) ∘ f)) : rot Λ N w ∈ range (deck j ∘ f) := by
  obtain ⟨r, hr⟩ := h
  refine ⟨r, (rot_eq.2 ?_).symm⟩
  rw [← hr, Function.comp_apply, Function.comp_apply, N78_FlfFin.deck_deck]

/-- **The readings of a cut with its crossing pair.** -/
structure Rd (I : AnnularCut) (A B : Curve) (second : Bool) (a b : ℝ → ℂ) (Φ : ℂ → ℂ) (β : ℝ → ℂ) (θ : ℝ → ℝ) (dm : Set ℝ) (y : ℝ → ℝ) (τ : ℝ) : Prop where
  marked : I.marked
  sep : I.separated
  ord : I.ordered (if second then (A, B) else (B, A))
  core : Core a b
  cont : ContinuousOn Φ (Fine I)
  diff : DifferentiableOn ℂ Φ I.openStrip
  inj : InjOn Φ I.openStrip
  exp : ∀ w ∈ Fine I, Complex.exp (Φ w) = value (I.logPoint w)
  gap : ∀ w ∈ I.openStrip, w ∈ I.gap A second → Φ w ∈ upSet a ∧ Φ w ∈ downSet (deck 1 ∘ a)
  wall : ∀ w ∈ I.openStrip, pt w ∈ (I.pieces A second).1.trace ∪ (I.pieces A second).2.trace → Φ w ∈ range a ∪ range (deck 1 ∘ a)
  con : ∀ w ∈ Fine I, w.re ≠ I.modulus → pt w ∈ (I.pieces A second).1.trace ∩ (I.pieces A second).2.trace → pt w ∈ B.trace →
    (second = false → pt w ≠ I.start false) → Φ w ∈ range a ∧ Φ w ∈ range (deck 1 ∘ a)
  base₁ : second = true → ∀ w ∈ Fine I, w.re = 0 → ∃ k : ℤ, Φ w ∈ range (deck k ∘ a)
  base₂ : second = false → ∀ w ∈ Fine I, w.re = 0 → ∃ k : ℤ, ∃ t ≤ τ, Φ w = deck k (b t)
  ride : Rides B β θ
  bcont : ContinuousOn β (Icc 0 1)
  edge : ∀ u ∈ Ico (0:ℝ) 1, (β u).re ≠ I.modulus
  sub : dm ⊆ Ico 0 1
  most : ∀ u ∈ Ioo (0:ℝ) 1, u ∈ dm
  move : ∀ u ∈ dm, β u ∈ Fine I ∧ Φ (β u) = b (y u)
  ymono : StrictMonoOn y dm
  ycont : ContinuousOn y dm
  zero : 0 ∉ dm → second = true ∧ I.logPoint (β 0) = pt 0 ∧ ∀ t : ℝ, ∃ u ∈ dm, y u < t
  tip : second = false → 0 ∈ dm ∧ y 0 = τ ∧ β 0 = I.driver * Complex.I ∧ I.stub.finish = pt (Complex.exp (b τ))

/-- The points of the walls in the open strip. -/
theorem wall_read (hI : I.marked) (o : I.ordered (if second then (A, B) else (B, A))) (hs : I.separated) (hΛ : Lg I Λ) {n : ℤ} {f : ℝ → ℂ}
    (hA : ∀ z ∈ Fine I, z.re ≠ I.modulus → pt z ∈ A.trace → Λ z ∈ range (deck n ∘ f)) {w : ℂ} (hw : w ∈ I.openStrip)
    (h : pt w ∈ (I.pieces A second).1.trace ∪ (I.pieces A second).2.trace) :
    Λ w ∈ range (deck (N78_Mwc.low second n) ∘ f) ∪ range (deck (N78_Mwc.low second n + 1) ∘ f) := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hF := N78_FlfFin.open_fine hI hw
  have hr : w.re ≠ I.modulus := hw.2.ne
  cases second
  · have o : I.ordered (B, A) := o
    obtain ⟨-, P⟩ := N78_Mhd.arms_of hm o
    have hH : IGBlueprint.Piece.N78_LastChamber.Held I.modulus I.force A := by
      obtain ⟨q1, q2, q3, q4, q5, -⟩ := o.1 true
      exact ⟨q1, q2, q3, q4, q5, P.pole⟩
    have n1 := IGBlueprint.Piece.near_right hs hH
    have n2 := IGBlueprint.Piece.near_left hs hH
    have fin : ∀ d : Curve, d.finish ∈ d.trace := fun d => ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
    rcases h with h | h
    · have h1 : pt w ∈ (((linePiece I.driver (I.nearestBase A .right)).map (atInfinity (fun z => z*Complex.I))).join
         ((AnnularCut.liftShift A (-1)).between (pt ((I.nearestBase A .right)*Complex.I)) (AnnularCut.liftShift A (-1)).finish)).trace := h
      rw [N7_3Fin.trace_join ((N79_1Rul.line_spec _ _).2.1.trans (IGBlueprint.Piece.between_start (d := AnnularCut.liftShift A (-1)) n1).symm)] at h1
      have h2 := h1.resolve_left (N78_Mub.off_left hw.1)
      exact Or.inl (shift_read hΛ hA P.pole (-1) hF hr (IGBlueprint.Piece.between_sub n1 (fin _) h2))
    · have h1 : pt w ∈ (((linePiece I.driver (I.nearestBase A .left)).map (atInfinity (fun z => z*Complex.I))).join
         (A.between (pt ((I.nearestBase A .left)*Complex.I)) A.finish)).trace := h
      rw [N7_3Fin.trace_join ((N79_1Rul.line_spec _ _).2.1.trans (IGBlueprint.Piece.between_start n2).symm)] at h1
      have h2 := h1.resolve_left (N78_Mub.off_left hw.1)
      refine Or.inr ?_
      show Λ w ∈ range (deck (n - 1 + 1) ∘ f)
      rw [sub_add_cancel]
      exact hA w hF hr (IGBlueprint.Piece.between_sub n2 (fin _) h2)
  · have o : I.ordered (A, B) := o
    obtain ⟨P, -⟩ := N78_Mhd.arms_of hm o
    have e2 : ((linePiece I.force (I.driver+fullTurn)).map (atInfinity (fun z => z*Complex.I))).finish = (AnnularCut.liftShift A 1).start := by
      rw [(N79_1Rul.line_spec _ _).2.1, (P.shift 1).start]; push_cast; rw [mul_one]
    rcases h with h | h
    · have h1 : pt w ∈ (((linePiece I.force I.driver).map (atInfinity (fun z => z*Complex.I))).join A).trace := h
      rw [N7_3Fin.trace_join ((N79_1Rul.line_spec _ _).2.1.trans P.start.symm)] at h1
      exact Or.inl (hA w hF hr (h1.resolve_left (N78_Mub.off_left hw.1)))
    · have h1 : pt w ∈ (((linePiece I.force (I.driver+fullTurn)).map (atInfinity (fun z => z*Complex.I))).join
         (AnnularCut.liftShift A 1)).trace := h
      rw [N7_3Fin.trace_join e2] at h1
      exact Or.inr (shift_read hΛ hA P.pole 1 hF hr (h1.resolve_left (N78_Mub.off_left hw.1)))

/-- A point over a point of the line is on a turn of the line. -/
theorem ex_turn {v w : ℂ} (h : Complex.exp v = Complex.exp w) : ∃ k : ℤ, v = deck k w := by
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  exact ⟨k, by rw [hk]; unfold deck fullTurn; push_cast; ring⟩

/-- Near its end the moving crossing is in the last chamber. -/
theorem near_end (hI : I.marked) (hs : I.separated) (o : I.ordered (if second then (A, B) else (B, A))) (lB : Lifted I s' Xm r₁ r₂ βB) (RB : Rides B βB θB)
    {D₀ : Chamber} (hD : D₀ ∈ I.disks A second) (hl : (closure D₀.U ∩ I.oneEdge).Nonempty) :
    ∃ v ∈ Ioo (0:ℝ) 1, βB v ∈ I.openStrip ∧ pt (βB v) ∈ D₀.U := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have m1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have pcont : Continuous pt := OnePoint.continuous_coe
  obtain ⟨hcomp, -, hgap, hent, -⟩ := id hD
  obtain ⟨hent2, hent3⟩ := IGBlueprint.PassesProof.passes_at I hI hs A B second o D₀.enter hent
  obtain ⟨F, h₀, h₁, b, c, a₀, a₁, R⟩ := N78_Mpq.exists_fr I hI hs A B second o
  have off := N78_Mub.finish_off hI o
  obtain ⟨ta, tb⟩ := N17_2Step.firstTime_spec hent2
  have lt1 : B.firstTime {D₀.enter} < 1 := lt_of_le_of_ne ta.2 fun h => hent3 (by
    rw [← tb, h]; show B.finish ∈ _; cases second; exacts [(o.1 false).2.2.1, (o.1 true).2.2.1])
  obtain ⟨u₀, hu₀, e₀⟩ := RB.onto ta
  have u1 : u₀ < 1 := lt_of_le_of_ne hu₀.2 fun h => by rw [h, RB.one] at e₀; exact lt1.ne e₀.symm
  have stay : ∀ u ∈ Icc u₀ 1, pt (βB u) ∈ closure D₀.U := fun u hu => by
    have hu' : u ∈ Icc (0:ℝ) 1 := ⟨hu₀.1.trans hu.1, hu.2⟩
    rw [← RB.run u hu']
    exact N78_Mub.Fr.last_in R hm off hD hl hent2 hent3 _ ⟨e₀.symm.le.trans (RB.mono.monotoneOn hu₀ hu' hu.1), (RB.maps hu').2⟩
  have cW : IsClosed ((I.pieces A second).1.trace ∪ (I.pieces A second).2.trace) :=
    ((isCompact_Icc.image (N17_2Window.continuous_run _)).isClosed).union (isCompact_Icc.image (N17_2Window.continuous_run _)).isClosed
  have e1 : pt (βB 1) = B.finish := by rw [← RB.run 1 m1, RB.one]; rfl
  have hc1 := lB.cont 1 m1
  have h1 : ∀ᶠ u in 𝓝[Icc 0 1] (1:ℝ), pt (βB u) ∈ ((I.pieces A second).1.trace ∪ (I.pieces A second).2.trace)ᶜ :=
    (pcont.continuousAt.comp_continuousWithinAt hc1).eventually (cW.isOpen_compl.mem_nhds (by show pt (βB 1) ∈ _; rw [e1]; exact off))
  have h2 : ∀ᶠ u in 𝓝[Icc 0 1] (1:ℝ), 0 < (βB u).re :=
    (Complex.continuous_re.continuousAt.comp_continuousWithinAt hc1).eventually (lt_mem_nhds (by show 0 < (βB 1).re; rw [lB.finish]; exact hm))
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhdsWithin_iff.1 (h1.and h2)
  set v := max (max u₀ (1 / 2)) (1 - ε / 2) with hvd
  have v1 : u₀ ≤ v := (le_max_left _ _).trans (le_max_left _ _)
  have v0 : 0 < v := (by norm_num : (0:ℝ) < 1 / 2).trans_le ((le_max_right _ _).trans (le_max_left _ _))
  have v2 : v < 1 := max_lt (max_lt u1 (by norm_num)) (by linarith)
  have v3 : v ∈ Icc (0:ℝ) 1 := ⟨v0.le, v2.le⟩
  obtain ⟨k1, k2⟩ := hb (show v ∈ Metric.ball 1 ε ∩ Icc 0 1 from
    ⟨by rw [Real.ball_eq_Ioo]; exact ⟨by linarith [le_max_right (max u₀ (1 / 2)) (1 - ε / 2)], by linarith⟩, v3⟩)
  have hst : βB v ∈ I.openStrip := ⟨k2, lt_of_le_of_ne (lB.closed v v3).2 (lB.before v ⟨v3.1, v2⟩)⟩
  exact ⟨v, ⟨v0, v2⟩, hst, comp_closed hcomp (stay v ⟨v1, v2.le⟩) ⟨⟨βB v, hst, rfl⟩, k1⟩⟩

/-- **The readings, from the two roles.** -/
theorem rd_core (hI : I.marked) (hs : I.separated) (hsm : I.stubMark) (o : I.ordered (if second then (A, B) else (B, A)))
    (hXh : Xh ∈ properCurves) (hXm : Xm ∈ properCurves) (RH : Role I s Xh A βA θA t₁ t₂) (RM : Role I s' Xm B βB θB r₁ r₂) {M : Passage}
    (hO : orderedLifts (heldLift Xh) M (Xh, Xm)) {σ : ℝ → ℝ} (T : Tm Xh (heldLift Xh).pos σ) (hr : second = false → 0 < r₁)
    (bank : ∀ (Λ : ℂ → ℂ) (n : ℤ), Lg I Λ → (∀ u ∈ dom t₁ t₂, βA u ∈ Fine I ∧ Λ (βA u) = deck n ((heldLift Xh).pos (σ (plc t₁ t₂ u)))) → second = true →
      (∀ y ∈ Icc I.driver I.force, (y : ℂ) * Complex.I ∈ Fine I → Λ (y * Complex.I) ∈ range (deck n ∘ (heldLift Xh).pos)) ∧
      ∀ y ∈ Icc I.force (I.driver + fullTurn), (y : ℂ) * Complex.I ∈ Fine I → Λ (y * Complex.I) ∈ range (deck (n + 1) ∘ (heldLift Xh).pos))
    {τ : ℝ} (st₁ : second = true → I.stub.trace ⊆ Xh.trace) (st₂ : second = false → I.stub.trace = pt '' N77_2Fin.seg (Complex.exp ∘ M.pos) τ)
    (tp : second = false → s' = false ∧ I.stub.finish = pt (Complex.exp (M.pos τ)) ∧ Xm.run r₁ = I.stub.finish ∧
      ∀ t, pt (Complex.exp (M.pos t)) = I.stub.finish → t = τ) (hΛ : Lg I Λ)
    {D₀ : Chamber} (hD : D₀ ∈ I.disks A second) (hl : (closure D₀.U ∩ I.oneEdge).Nonempty) :
    ∃ (N : ℤ) (y : ℝ → ℝ), Rd I A B second (heldLift Xh).pos M.pos (rot Λ N) βB θB (dom r₁ r₂) y τ := by
  obtain ⟨cL, cM⟩ := cuts_of_ordered hO
  obtain ⟨hgM, -⟩ := N78_OlfFin.clock_of cM hO.2.1
  obtain ⟨⟨σB, k1, k2, k3, k4⟩, -⟩ := N78_FlfFin.exists_line cM hO.2.1 hgM 0
  have TB : Tm Xm M.pos σB := ⟨k1, k2, k4⟩
  have core := core_of_ordered hO
  obtain ⟨n, hn⟩ := read_line hΛ cL.line.cont T RH.lift RH.lt
  obtain ⟨k, hk⟩ := read_line hΛ cM.line.cont TB RM.lift RM.lt
  have side := held_sides hI hsm hΛ cL hO.1 T RH.lift RH.lt RH.inside RH.free hn
  have m0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have inj : Function.Injective pt := OnePoint.coe_injective
  have rA : ∀ u ∈ Ico (0:ℝ) 1, βA u ∈ Fine I → Λ (βA u) ∈ range (deck n ∘ (heldLift Xh).pos) := fun u hu hF => by
    have h0 : 0 ≤ plc t₁ t₂ u := by
      unfold plc; nlinarith [RH.lift.times.1, mul_nonneg (sub_nonneg.2 RH.lt.le) hu.1]
    refine ⟨_, ((hn u ⟨hu, lt_of_le_of_ne h0 fun h => hF.2.1 ?_⟩).2).symm⟩
    rw [RH.lift.reads u (Ico_subset_Icc_self hu), show t₁ + (t₂ - t₁) * u = 0 from h.symm]
    exact hXh.1
  have hA : ∀ z ∈ Fine I, z.re ≠ I.modulus → pt z ∈ A.trace → Λ z ∈ range (deck n ∘ (heldLift Xh).pos) := by
    rintro z hzF hz ⟨t, ht, e⟩
    obtain ⟨u, hu, rfl⟩ := RH.ride.onto ht
    have e2 : βA u = z := inj ((RH.ride.run u hu).symm.trans e)
    rw [← e2] at hz hzF ⊢
    exact rA u ⟨hu.1, lt_of_le_of_ne hu.2 fun h => hz (by rw [h]; exact RH.lift.finish)⟩ hzF
  set N := N78_Mwc.low second n with hN
  have sub := N78_FlfFin.open_fine hI
  have cdk : Continuous (deck (-N)) := by unfold deck; fun_prop
  have hg : ∀ w ∈ I.openStrip, w ∈ I.gap A second → rot Λ N w ∈ upSet (heldLift Xh).pos ∧ rot Λ N w ∈ downSet (deck 1 ∘ (heldLift Xh).pos) := fun w hw h => by
    rw [RH.curve] at h
    obtain ⟨g1, g2⟩ := gap_read hI hΛ RH.lift core.lf side hw h
    have e1 : deck N (rot Λ N w) = Λ w := (rot_eq.1 rfl).symm
    rw [← e1] at g1 g2
    constructor
    · have := (side_deck core.lf 0 N (rot Λ N w)).1.1 (by rw [zero_add]; exact g1)
      rw [deck_zero_comp] at this; exact this
    · exact (side_deck core.lf 1 N (rot Λ N w)).2.1 (by rw [add_comm]; exact g2)
  have rng : ∀ {w : ℂ} {f : ℝ → ℂ}, Λ w ∈ range (deck N ∘ f) → rot Λ N w ∈ range f := fun {w f} h => by
    have := rot_range (j := 0) (N := N) (w := w) (Λ := Λ) (f := f) (by rw [add_zero]; exact h)
    rwa [deck_zero_comp] at this
  have ek : k = N := by
    obtain ⟨v, hv, hv1, hv2⟩ := near_end hI hs o RM.lift RM.ride hD hl
    obtain ⟨z, hz, e⟩ := hD.2.2.1 hv2
    obtain ⟨g1, g2⟩ := gap_read (second := second) hI hΛ RH.lift core.lf side hv1 (by rw [← RH.curve, ← inj e]; exact hz)
    rw [(hk v (dom_of RM.lift.times.1 RM.lt hv)).2] at g1 g2
    exact turn_eq core.lf core.lg core.lo core.hi g1 g2
  have ico : ∀ {u : ℝ}, u ∈ dom r₁ r₂ → u ∈ Icc (0:ℝ) 1 := fun h => Ico_subset_Icc_self h.1
  have p0 : plc r₁ r₂ 0 = r₁ := by unfold plc; ring
  have all : second = false → (0:ℝ) ∈ dom r₁ r₂ := fun h => dom_all (hr h) RM.lt ⟨le_rfl, zero_lt_one⟩
  refine ⟨N, fun u => σB (plc r₁ r₂ u), hI, hs, o, core, cdk.comp_continuousOn hΛ.cont, by unfold rot deck; exact hΛ.diff.add_const _,
    fun w hw z hz h => hΛ.inj hw hz (N78_FlfFin.deck_inj _ h), fun w hw => by unfold rot; rw [N78_FlfFin.exp_deck]; exact hΛ.exp w hw, hg, ?_, ?_, ?_, ?_,
    RM.ride, RM.lift.cont, RM.lift.before, fun u hu => hu.1, fun u hu => dom_of RM.lift.times.1 RM.lt hu, ?_, TB.up RM.lt RM.lift.times.2.2, TB.con RM.lt RM.lift.times.2.2, ?_, ?_⟩
  · intro w hw h
    rcases wall_read hI o hs hΛ hA hw h with h1 | h1
    · exact Or.inl (rng h1)
    · exact Or.inr (rot_range h1)
  · intro w hw hne h hB hst
    obtain ⟨h1, h2⟩ := contact hI o hs hΛ hA (fun h => (bank Λ n hΛ hn h).1) (fun h => (bank Λ n hΛ hn h).2) hw hne h hB hst
    exact ⟨rng h1, rot_range h2⟩
  · intro h w hw h0
    have h1 := st₁ h (N78_OlfFin.edge_trace hsm h0)
    rw [← N78_FlfFin.pt_value hw.2.2] at h1
    have h2 : value (I.logPoint w) ≠ 0 := fun h => hw.2.1 (by rw [← N78_FlfFin.pt_value hw.2.2, h])
    obtain ⟨_, ⟨t, rfl⟩, e⟩ := ((stub_lift_trace hO.1).1 _ h1).resolve_left h2
    obtain ⟨m, hm⟩ := ex_turn (v := rot Λ N w) (w := (heldLift Xh).pos t) (by unfold rot; rw [N78_FlfFin.exp_deck, hΛ.exp w hw, e])
    exact ⟨m, t, hm.symm⟩
  · intro h w hw h0
    have h1 := N78_OlfFin.edge_trace hsm h0
    rw [st₂ h, ← N78_FlfFin.pt_value hw.2.2] at h1
    have h2 : value (I.logPoint w) ≠ 0 := fun h => hw.2.1 (by rw [← N78_FlfFin.pt_value hw.2.2, h])
    obtain ⟨z, hz, e⟩ := h1
    have e := inj e
    subst e
    obtain ⟨t, ht, e⟩ := hz.resolve_left h2
    obtain ⟨m, hm⟩ := ex_turn (v := rot Λ N w) (w := M.pos t) (by unfold rot; rw [N78_FlfFin.exp_deck, hΛ.exp w hw, ← e]; rfl)
    exact ⟨m, t, ht, hm⟩
  · intro u hu
    refine ⟨(hk u hu).1, rot_eq.2 ?_⟩
    rw [(hk u hu).2, ek]
  · intro h0
    have hr0 : r₁ = 0 := by
      by_contra h
      exact h0 (dom_all (lt_of_le_of_ne RM.lift.times.1 (Ne.symm h)) RM.lt ⟨le_rfl, zero_lt_one⟩)
    refine ⟨by cases second; exacts [absurd (hr rfl) (by rw [hr0]; exact lt_irrefl _), rfl], ?_, fun b => ?_⟩
    · rw [RM.lift.reads 0 m0, hr0]
      simp only [mul_zero, add_zero]; exact hXm.1
    · obtain ⟨t, ht, e⟩ := k3 (b - 1)
      have hu : t / 2 ∈ Ioo (0:ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hd := dom_of RM.lift.times.1 RM.lt hu
      refine ⟨_, hd, ?_⟩
      have h1 : plc r₁ r₂ (t / 2) < t := by
        unfold plc
        rw [hr0]
        nlinarith [RM.lift.times.2.2, hu.1, ht.1]
      have := k2 (plc_mem RM.lt RM.lift.times.2.2 hd) ht h1
      show σB _ < b
      linarith
  · intro h
    obtain ⟨es, e1, e2, e3⟩ := tp h
    refine ⟨all h, ?_, ?_, e1⟩
    · show σB (plc r₁ r₂ 0) = τ
      refine e3 _ ?_
      have := TB.run _ (plc_mem RM.lt RM.lift.times.2.2 (all h))
      rw [← this, p0]; exact e2
    · rw [RM.lift.start, es]; rfl

end IGBlueprint.Lib.N78_Mxh

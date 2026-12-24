import IGBlueprint.Lib.N78_MwcHit
import IGBlueprint.Lib.N31_6

/-!
# Node 78.1, `CoverStep`: `hit_of`

One cut with its crossing pair and its readings in the log plane. If there is a complete chamber, then the last chamber lies in a lens of the held path and is
entered at its gate.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N78_Mwc
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N78_CrossPath IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin
open IGBlueprint.Lib.N78_FlfFin (Fine)
open IGBlueprint.Lib.N78_Mok (full)

variable {I : AnnularCut} {A B Xh Xm : Curve} {second s s' : Bool} {Λ : ℂ → ℂ} {n k : ℤ} {βA βB : ℝ → ℂ} {θA θB : ℝ → ℝ} {t₁ t₂ r₁ r₂ : ℝ}
  {M : Passage} {y : ℝ → ℝ}

/-- If the second path is held, the walls start at the tip. -/
theorem walls_start (hI : I.marked) (hs : I.separated) (o : I.ordered (B, A)) : (I.pieces A false).1.start = I.start false := by
  obtain ⟨-, P⟩ := N78_Mhd.arms_of hI.2.2.2.1 o
  have hH : IGBlueprint.Piece.N78_LastChamber.Held I.modulus I.force A := by
    obtain ⟨q1, q2, q3, q4, q5, -⟩ := o.1 true
    exact ⟨q1, q2, q3, q4, q5, P.pole⟩
  have n1 := IGBlueprint.Piece.near_right hs hH
  exact (N31_6.start_join ((N79_1Rul.line_spec _ _).2.1.trans (IGBlueprint.Piece.between_start (d := AnnularCut.liftShift A (-1)) n1).symm)).trans
    (N79_1Rul.line_spec _ _).1

/-- **The gate of the last chamber.** -/
theorem hit_of (hI : I.marked) (hs : I.separated) (o : I.ordered (if second then (A, B) else (B, A))) (hΛ : Lg I Λ)
    (lA : Lifted I s Xh t₁ t₂ βA) (eA : A = liftCurve βA) (RA : Rides A βA θA) (lB : Lifted I s' Xm r₁ r₂ βB) (RB : Rides B βB θB)
    (hO : orderedLifts (heldLift Xh) M (Xh, Xm))
    (hc : ∀ U, IsComp ((heldLift Xh).gapRegion ((heldLift Xh).translate 1)) U →
      ∃ l : Lens, (l.incident (heldLift Xh) ((heldLift Xh).translate 1) ∧ l.scaled) ∧ points l.dom = U)
    (rA : ∀ u ∈ Ico (0:ℝ) 1, βA u ∈ Fine I → Λ (βA u) ∈ range (deck n ∘ (heldLift Xh).pos))
    (side : ∀ w ∈ I.openStrip, (w ∈ upSet (N77_4.extPath βA) → Λ w ∈ upSet (deck n ∘ (heldLift Xh).pos)) ∧
      (w ∈ downSet (N77_4.extPath βA) → Λ w ∈ downSet (deck n ∘ (heldLift Xh).pos)))
    (h12 : r₁ < r₂) (hr : second = false → 0 < r₁) (hz : r₁ = 0 → I.logPoint (βB 0) = pt 0)
    (rB : ∀ u ∈ dom r₁ r₂, βB u ∈ Fine I ∧ Λ (βB u) = deck k (M.pos (y u))) (hy : StrictMonoOn y (dom r₁ r₂))
    (hlow : r₁ = 0 → ∀ b : ℝ, ∃ u ∈ dom r₁ r₂, y u < b)
    (b1 : second = true → ∀ y ∈ Icc I.driver I.force, (y : ℂ) * Complex.I ∈ Fine I → Λ (y * Complex.I) ∈ range (deck n ∘ (heldLift Xh).pos))
    (b2 : second = true → ∀ y ∈ Icc I.force (I.driver + fullTurn), (y : ℂ) * Complex.I ∈ Fine I →
      Λ (y * Complex.I) ∈ range (deck (n + 1) ∘ (heldLift Xh).pos))
    {D₀ : Chamber} (hD : D₀ ∈ I.disks A second) (hl : (closure D₀.U ∩ I.oneEdge).Nonempty) :
    full I A second = ∅ ∨ ∃ m ∈ lensIdx Xh, I.logPoint (value D₀.enter) = expPacked (lensAt Xh m).entry := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have m0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have m1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have inj : Function.Injective pt := OnePoint.coe_injective
  have pcont : Continuous pt := OnePoint.continuous_coe
  have popen : IsOpenMap pt := OnePoint.isOpenEmbedding_coe.isOpenMap
  have core := N77_2Fin.core_of_ordered hO
  set N : ℤ := low second n with hN
  set f := (heldLift Xh).pos with hf
  -- times of the moving path
  have timeB : ∀ {p : Sph}, p ∈ B.trace → p ∉ I.oneEdge → ∃ u ∈ Ico (0:ℝ) 1, p = pt (βB u) ∧ B.firstTime {p} ≤ θB u := by
    rintro p ⟨t, ht, rfl⟩ hp
    obtain ⟨u, hu, rfl⟩ := RB.onto ht
    have e := RB.run u hu
    refine ⟨u, ⟨hu.1, lt_of_le_of_ne hu.2 fun h => hp ?_⟩, e, N78_LshFin.firstTime_le (RB.maps hu) rfl⟩
    rw [e, h]; exact ⟨_, lB.finish, rfl⟩
  have edge : ∀ {u : ℝ}, u ∈ Ico (0:ℝ) 1 → (βB u).re ≠ I.modulus := fun hu => lB.before _ hu
  -- the held path
  have hA : ∀ z ∈ Fine I, z.re ≠ I.modulus → pt z ∈ A.trace → Λ z ∈ range (deck n ∘ f) := by
    rintro z hzF hz ⟨t, ht, e⟩
    obtain ⟨u, hu, rfl⟩ := RA.onto ht
    have e2 : βA u = z := inj ((RA.run u hu).symm.trans e)
    rw [← e2] at hz hzF ⊢
    exact rA u ⟨hu.1, lt_of_le_of_ne hu.2 fun h => hz (by rw [h]; exact lA.finish)⟩ hzF
  have ico : ∀ {u : ℝ}, u ∈ dom r₁ r₂ → u ∈ Icc (0:ℝ) 1 := fun h => Ico_subset_Icc_self h.1
  have con : ∀ u ∈ dom r₁ r₂, pt (βB u) ∈ (I.pieces A second).1.trace ∩ (I.pieces A second).2.trace →
      (second = false → pt (βB u) ≠ I.start false) → Λ (βB u) ∈ range (deck N ∘ f) ∧ Λ (βB u) ∈ range (deck (N + 1) ∘ f) := fun u hu h hst =>
    contact hI o hs hΛ hA b1 b2 (rB u hu).1 (edge hu.1) h ⟨_, RB.maps (ico hu), RB.run u (ico hu)⟩ hst
  -- the chamber in the plane
  have hD' := hD
  obtain ⟨hcomp, -, hgap, hent, -⟩ := hD'
  obtain ⟨hent2, hent3⟩ := IGBlueprint.PassesProof.passes_at I hI hs A B second o D₀.enter hent
  obtain ⟨u₀, hu₀, e₀, ht₀⟩ := timeB hent2 hent3
  set V : Set ℂ := pt ⁻¹' D₀.U with hV
  have hUs : D₀.U ⊆ I.strip := fun p hp => by
    obtain ⟨x, hx, e⟩ := hcomp
    exact (connectedComponentIn_subset _ _ (e ▸ hp)).1
  have Vs : V ⊆ I.openStrip := fun w hw => by
    obtain ⟨z, hz, e⟩ := hUs hw
    rw [← inj e]; exact hz
  have Vp : IsPreconnected V := by
    obtain ⟨x, hx, e⟩ := hcomp
    refine IsPreconnected.preimage_of_isOpenMap (e ▸ isPreconnected_connectedComponentIn) inj popen fun p hp => ?_
    obtain ⟨z, -, h⟩ := hUs hp
    exact ⟨z, h⟩
  have cl : ∀ w : ℂ, pt w ∈ closure D₀.U → w ∈ closure V := fun w h => by
    rw [hV, ← popen.preimage_closure_eq_closure_preimage pcont]; exact h
  have Vg : ∀ w ∈ V, Λ w ∈ upSet (deck N ∘ f) ∧ Λ w ∈ downSet (deck (N + 1) ∘ f) := fun w hw => by
    obtain ⟨z, hz, e⟩ := hgap hw
    have hz : w ∈ I.gap A second := inj e ▸ hz
    rw [eA] at hz
    exact gap_read hI hΛ lA core.lf side (Vs hw) hz
  -- after the entrance the moving path is in the closure
  obtain ⟨F, h₀, h₁, b, c, a₀, a₁, R⟩ := N78_Mpq.exists_fr I hI hs A B second o
  have off := N78_Mub.finish_off hI o
  have stay : ∀ u ∈ Icc u₀ 1, pt (βB u) ∈ closure D₀.U := fun u hu => by
    have hu' : u ∈ Icc (0:ℝ) 1 := ⟨hu₀.1.trans hu.1, hu.2⟩
    rw [← RB.run u hu']
    exact N78_Mub.Fr.last_in R hm off hD hl hent2 hent3 _ ⟨ht₀.trans (RB.mono.monotoneOn (Ico_subset_Icc_self hu₀) hu' hu.1), (RB.maps hu').2⟩
  -- near the end it is in the chamber
  obtain ⟨v, hv, hv0, hvV⟩ : ∃ v ∈ Ico u₀ 1, 0 < v ∧ βB v ∈ V := by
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
    have v2 : v < 1 := max_lt (max_lt hu₀.2 (by norm_num)) (by linarith)
    have v3 : v ∈ Icc (0:ℝ) 1 := ⟨hu₀.1.trans v1, v2.le⟩
    obtain ⟨k1, k2⟩ := hb (show v ∈ Metric.ball 1 ε ∩ Icc 0 1 from
      ⟨by rw [Real.ball_eq_Ioo]; exact ⟨by linarith [le_max_right (max u₀ (1 / 2)) (1 - ε / 2)], by linarith⟩, v3⟩)
    refine ⟨v, ⟨v1, v2⟩, v0, comp_closed hcomp (stay v ⟨v1, v2.le⟩) ⟨⟨βB v, ⟨k2, lt_of_le_of_ne (lB.closed v v3).2 (edge ⟨v3.1, v2⟩)⟩, rfl⟩, k1⟩⟩
  have hv' : v ∈ dom r₁ r₂ := dom_of lB.times.1 h12 ⟨hv0, hv.2⟩
  have ek : k = N := by
    obtain ⟨g1, g2⟩ := Vg _ hvV
    rw [(rB v hv').2] at g1 g2
    exact turn_eq core.lf core.lg core.lo core.hi g1 g2
  -- the reading on the turn of the held line
  set Φ : ℂ → ℂ := fun w => deck (-N) (Λ w) with hΦ
  have hΦB : ∀ u ∈ dom r₁ r₂, Φ (βB u) = M.pos (y u) := fun u hu => by
    show deck (-N) (Λ (βB u)) = _
    rw [(rB u hu).2, ek, N78_FlfFin.deck_deck, neg_add_cancel, N78_FlfFin.deck_zero]
  have back : ∀ {j : ℤ} {w : ℂ}, Λ w ∈ range (deck (N + j) ∘ f) → Φ w ∈ range (deck j ∘ f) := by
    rintro j w ⟨r, hr⟩
    refine ⟨r, ?_⟩
    show _ = deck (-N) (Λ w)
    rw [← hr, Function.comp_apply, Function.comp_apply, N78_FlfFin.deck_deck, neg_add_cancel_left]
  have cont : ContinuousOn Φ (Fine I) := (by unfold deck; fun_prop : Continuous (deck (-N))).comp_continuousOn hΛ.cont
  have sub := N78_FlfFin.open_fine hI
  have hVs : Φ '' V ⊆ (heldLift Xh).gapRegion ((heldLift Xh).translate 1) := by
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨g1, g2⟩ := Vg w hw
    have e1 : deck N (Φ w) = Λ w := by
      show deck N (deck (-N) (Λ w)) = _
      rw [N78_FlfFin.deck_deck, add_neg_cancel, N78_FlfFin.deck_zero]
    rw [← e1] at g1 g2
    constructor
    · have := (side_deck core.lf 0 N (Φ w)).1.1 (by rw [zero_add]; exact g1)
      rw [deck_zero_comp] at this; exact this
    · exact (side_deck core.lf 1 N (Φ w)).2.1 (by rw [add_comm]; exact g2)
  obtain ⟨m, hmI, gate0, gate⟩ := gate_of hO hc (Vp.image Φ (cont.mono fun w hw => sub (Vs hw))) hVs ⟨_, βB v, hvV, rfl⟩
  have clΦ : ∀ u, u₀ ≤ u → u ∈ dom r₁ r₂ → M.pos (y u) ∈ closure (Φ '' V) := fun u hu hu' => by
    rw [← hΦB u hu']
    exact ((cont _ (rB u hu').1).mono fun w hw => sub (Vs hw)).mem_closure_image (cl _ (stay u ⟨hu, hu'.1.2.le⟩))
  -- a contact on the moving path from the entrance on
  have main : ∀ u, u₀ ≤ u → u ∈ dom r₁ r₂ → pt (βB u) ∈ (I.pieces A second).1.trace ∩ (I.pieces A second).2.trace → (second = false → pt (βB u) ≠ I.start false) →
      expPacked (lensAt Xh m).entry = pt (Complex.exp (M.pos (y u))) ∧ ∀ w < y u, M.pos w ∉ closure (Φ '' V) := fun u hu hu' h hst => by
    obtain ⟨r, q1, q2⟩ := exists_between hu'.1.2
    have hr' : r ∈ dom r₁ r₂ := dom_of lB.times.1 h12 ⟨hu'.1.1.trans_lt q1, q2⟩
    obtain ⟨c1, c2⟩ := con u hu' h hst
    have c1 := back (j := 0) (by rw [add_zero]; exact c1)
    have c2 := back (j := 1) c2
    rw [hΦB u hu'] at c1 c2
    rw [deck_zero_comp] at c1
    exact gate (y u) (y r) (hy hu' hr' q1) (clΦ u hu hu') (clΦ r (hu.trans q1.le) hr') c1 c2
  by_cases hst : second = false ∧ D₀.enter = I.start false
  · -- the last chamber is the first one: then there is no complete one
    left
    refine eq_empty_iff_forall_notMem.2 fun E hE => ?_
    obtain ⟨hE1, hE2⟩ := hE
    obtain ⟨-, ⟨g, hg⟩, -, hEe, hEl⟩ := hE1
    obtain ⟨hq, hlt⟩ := hEl.resolve_left fun h => disjoint_left.1 hE2 (N78_Mpq.leave_near hg) h
    obtain ⟨q1, q2⟩ := IGBlueprint.PassesProof.passes_at I hI hs A B second o E.leave hq
    obtain ⟨u, hu, e, -⟩ := timeB q1 q2
    have hne : E.leave ≠ I.start false := fun h => by
      have h1 : (I.pieces A second).1.firstTime {E.leave} ≤ 0 := N78_LshFin.firstTime_le m0 (by
        show (I.pieces A second).1.run 0 = _
        rw [h]
        have o' := o
        rw [hst.1] at o' ⊢
        exact walls_start hI hs o')
      exact absurd (hlt.trans_le h1) (not_lt.2 (N4_1.firstTime_mem _ _).1)
    have es : βB 0 = βB u₀ := inj (by
      rw [← RB.run 0 m0, RB.zero, ← e₀, hst.2]
      have o' := o
      rw [hst.1] at o'
      exact (o'.1 false).2.1)
    have e0 : u₀ = 0 := (lB.inj m0 (Ico_subset_Icc_self hu₀) es).symm
    have hu1 : u₀ < u := by
      rw [e0]
      refine lt_of_le_of_ne hu.1 fun h => hne ?_
      rw [e, ← h, es, ← e₀, hst.2]
    have k0 := dom_all (hr hst.1) h12 hu₀
    have k1 := dom_all (hr hst.1) h12 hu
    exact (main u hu1.le k1 (e ▸ hq) (fun _ => e ▸ hne)).2 _ (hy k0 k1 hu1) (clΦ u₀ le_rfl k0)
  · right
    refine ⟨m, hmI, ?_⟩
    by_cases hd : u₀ ∈ dom r₁ r₂
    swap
    · -- the moving path starts at the origin
      have h0 : u₀ = 0 := by
        by_contra h
        exact hd (dom_of lB.times.1 h12 ⟨lt_of_le_of_ne hu₀.1 (Ne.symm h), hu₀.2⟩)
      have hr0 : r₁ = 0 := by
        by_contra h
        exact hd (dom_all (lt_of_le_of_ne lB.times.1 (Ne.symm h)) h12 hu₀)
      rw [e₀, h0]
      refine (hz hr0).trans (gate0 fun b => ?_).symm
      obtain ⟨u, hu, hub⟩ := hlow hr0 b
      exact ⟨y u, hub, clΦ u (h0 ▸ hu.1.1) hu⟩
    have h1 := (main u₀ le_rfl hd (e₀ ▸ hent) (fun h => e₀ ▸ fun h' => hst ⟨h, h'⟩)).1
    have h2 := hΛ.exp _ (rB u₀ hd).1
    rw [h1, e₀]
    show I.logPoint (βB u₀) = _
    rw [← N78_FlfFin.pt_value (rB u₀ hd).1.2.2, ← h2, (rB u₀ hd).2, N78_FlfFin.exp_deck]

end IGBlueprint.Lib.N78_Mwc

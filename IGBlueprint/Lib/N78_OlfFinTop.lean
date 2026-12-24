import IGBlueprint.Lib.N78_OlfFinTim
import IGBlueprint.Lib.N79_1PosTubEdg

/-!
# Order of lifts (78.1): the two lifts and all their translates are ordered

`ordering`: the statement of `order_of_lifts`, with the clauses of the cut written out.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N78_OlfFin

open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N78_CrossPath IGBlueprint.Lib.N77_2Fin IGBlueprint.Lib.N77_4

variable {I : AnnularCut} {X Y : Curve} {s : Bool} {t₁ t₂ b₁ b₂ : ℝ} {β β₁ β₂ : ℝ → ℂ} {Λ : ℂ → ℂ} {f g : ℝ → ℂ}

/-- The extended line of the curve of a lift is the lift with two rays, on another clock. -/
theorem extended_time (l : Lifted I s X t₁ t₂ β) : ∃ o : ℝ ≃o ℝ, (I.extendedLine (liftCurve β)).pos = extPath β ∘ o := by
  have hF : ContinuousOn (fun u => pt (β u)) unitInterval := OnePoint.continuous_coe.comp_continuousOn l.cont
  obtain ⟨ψ, hψ, hrun⟩ := N29_7Fin.run_ofFun hF fun u hu v hv e => l.inj hu hv (OnePoint.coe_injective e)
  have hrun' : ∀ u ∈ unitInterval, (liftCurve β).run u = pt (β (ψ u)) := hrun
  have I0 : (0:ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
  have I1 : (1:ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
  obtain ⟨o, h1, h2, h3⟩ := exists_iso_ext zero_lt_one hψ.cont hψ.mono
  refine ⟨o, funext fun t => ?_⟩
  show (if t < 0 then value (liftCurve β).start + t else if t ≤ 1 then value ((liftCurve β).run t) else value (liftCurve β).finish + (t - 1 : ℝ)) = extPath β (o t)
  have hst : (liftCurve β).start = pt (β 0) := by show (liftCurve β).run 0 = _; rw [hrun' 0 I0, hψ.zero]
  have hfi : (liftCurve β).finish = pt (β 1) := by show (liftCurve β).run 1 = _; rw [hrun' 1 I1, hψ.one]
  split_ifs with h h'
  · have e : o t = t := by rw [h2 t h.le, hψ.zero]; ring
    rw [e, extPath_left β h.le, hst]; rfl
  · have ht : t ∈ Icc (0:ℝ) 1 := ⟨not_lt.1 h, h'⟩
    rw [h1 ht, hrun' t ht, extPath_mid β (hψ.maps ht)]; rfl
  · have ht : 1 ≤ t := (not_le.1 h').le
    have e : o t = t := by rw [h3 t ht, hψ.one]; ring
    rw [e, extPath_right β ht, hfi]; rfl

/-- The ends of the two lifts at the right edge are at different heights, also modulo a turn. -/
theorem ends_ne (hI : I.marked) (l1 : Lifted I false X t₁ t₂ β₁) (l2 : Lifted I true Y b₁ b₂ β₂) :
    (β₁ 1).im ≠ (β₂ 1).im ∧ (β₁ 1).im + fullTurn ≠ (β₂ 1).im := by
  have hd : Disjoint (cis '' I.outer.receivers false) (cis '' I.outer.receivers true) := hI.1.2.2.2.2.2.2.2.2.1
  have a1 : I.edgeAngle (β₁ 1).im - fullTurn * I.outer.offsets false ∈ I.outer.receivers false := l1.lands.2
  have a2 : I.edgeAngle (β₂ 1).im - fullTurn * I.outer.offsets true ∈ I.outer.receivers true := l2.lands.2
  have key : ∀ j : ℤ, I.edgeAngle (β₂ 1).im ≠ I.edgeAngle (β₁ 1).im + fullTurn * j := fun j e => by
    refine disjoint_left.1 hd (mem_image_of_mem _ a1) ⟨_, a2, ?_⟩
    rw [e]
    unfold cis fullTurn
    refine Complex.exp_eq_exp_iff_exists_int.2 ⟨j + I.outer.offsets false - I.outer.offsets true, ?_⟩
    push_cast; ring
  refine ⟨fun e => key 0 (by rw [← e]; simp), fun e => key 1 ?_⟩
  rw [← e, N79_1Pos.edge_turn hI]; simp

/-- The start of the second lift is off the first extended line and its translates. -/
theorem start_off (hm : 0 < I.modulus) (l1 : Lifted I false X t₁ t₂ β₁) (j : ℤ) (hj : I.force + fullTurn * j ≠ I.driver) :
    deck j ((I.force : ℂ) * Complex.I) ∉ range (extPath β₁) := by
  have C : Cross I.modulus (mark I false) β₁ := ⟨l1.cont, l1.inj, l1.start, l1.closed, l1.finish⟩
  have him : (deck j ((I.force : ℂ) * Complex.I)).im = I.force + fullTurn * j := by simp [deck]
  have hre : (deck j ((I.force : ℂ) * Complex.I)).re = 0 := by simp [deck]
  have h0 : ∀ r : ℝ, β₁ 0 + (r : ℂ) ≠ deck j ((I.force : ℂ) * Complex.I) := fun r e => by
    have := congrArg Complex.im e
    rw [him, C.zero] at this
    simp [mark] at this
    exact hj this.symm
  intro h
  rcases mem_range_extPath.1 h with ⟨r, -, e⟩ | ⟨t, ht, e⟩ | ⟨r, hr, e⟩
  · exact h0 r e
  · rcases ht.1.eq_or_lt with h1 | h1
    · subst h1; exact h0 0 (by simpa using e)
    rcases ht.2.eq_or_lt with h2 | h2
    · subst h2
      have := congrArg Complex.re e
      rw [hre, C.one] at this; linarith
    · exact l1.off t ⟨h1, h2⟩ j true e
  · have := congrArg Complex.re e
    rw [hre, Complex.add_re, C.one, Complex.ofReal_re] at this
    linarith

/-- **The two lifts are read in the same turn.** -/
theorem same_turn (hI : I.marked) (hs : I.separated) (hdk : ∀ w ∈ Stp I.modulus, Λ (deck 1 w) = deck 1 (Λ w)) (hC : Core f g) {n k : ℤ}
    (l1 : Lifted I false X t₁ t₂ β₁) (l2 : Lifted I true Y b₁ b₂ β₂) (R1 : Read Λ I.modulus (mark I false) β₁ (deck n ∘ f))
    (R2 : Read Λ I.modulus (mark I true) β₂ (deck k ∘ g)) : k = n := by
  have hm := hI.2.2.2.1
  obtain ⟨R1', e1⟩ := R1.deck hdk hm
  have hf := R1.cross.properLine hm
  have hf' := R1'.cross.properLine hm
  set p : ℂ := (I.force : ℂ) * Complex.I with hp
  have pre : p.re = 0 := by simp [hp]
  have pim : p.im = I.force := by simp [hp]
  have h1 : p ∈ upSet (extPath β₁) := by
    refine (R1.cross.side_left hm pre.le ?_).1 (by rw [pim]; exact sub_pos.1 hs.1)
    have := start_off hm l1 0 (by simpa using (sub_pos.1 hs.1).ne')
    simpa [deck] using this
  have h2 : p ∈ downSet (extPath (deck 1 ∘ β₁)) := by
    refine (R1'.cross.side_left hm pre.le ?_).2 (by rw [pim]; show I.force < I.driver + fullTurn; linarith [hs.2])
    rw [e1]
    rintro ⟨t, ht⟩
    refine start_off hm l1 (-1) (by push_cast; intro h; linarith [hs.2]) ⟨t, ?_⟩
    rw [← hp, ← ht]; exact (deck_cancel 1 _).symm
  have oN := (hf.sides.1.inter hf'.sides.2.1).mem_nhds ⟨h1, h2⟩
  have h3 : ∀ᶠ t in 𝓝[Icc 0 1] (0:ℝ), β₂ t ∈ upSet (extPath β₁) ∩ downSet (extPath (deck 1 ∘ β₁)) := by
    have := l2.cont 0 ⟨le_rfl, zero_le_one⟩
    unfold ContinuousWithinAt at this
    rw [show β₂ 0 = p from l2.start] at this
    exact this oN
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhdsWithin_iff.1 h3
  have hd0 : 0 < min (ε / 2) 1 := lt_min (by linarith) one_pos
  obtain ⟨y, z, hyz, ha⟩ := R2.arc 0 (min (ε / 2) 1) le_rfl hd0 (min_le_right _ _)
  obtain ⟨q, hq, hqS, e⟩ := ha y ⟨le_rfl, hyz.le⟩
  obtain ⟨u1, u2⟩ := hb (show q ∈ ball 0 ε ∩ Icc 0 1 from ⟨by
    rw [Real.ball_eq_Ioo]; exact ⟨by linarith [hq.1], by linarith [hq.2, min_le_left (ε / 2) 1]⟩, hq.1, hq.2.trans (min_le_right _ _)⟩)
  have v1 := (R1.side _ hqS (not_range_up hf u1)).1 u1
  have v2 := R1'.down hqS u2 hm
  rw [e] at v1 v2
  have pg := proper_deck hC.lg k
  have hbf := hC.lo.trans hC.hi
  rw [N77_2Fin.deck_comp, add_comm] at v2
  rcases lt_trichotomy k n with h | h | h
  · exfalso
    have b1 := below_trans hC.lg (proper_deck hC.lf 1) hC.hi k
    rw [N77_2Fin.deck_comp] at b1
    have b2 := b1.trans (N29_5Fin.below_deck hC.lf hbf (by omega : k + 1 ≤ n))
    exact not_range_up pg (b2.2 v1) ⟨y, rfl⟩
  · exact h
  · exfalso
    have b2 := (N29_5Fin.below_deck hC.lf hbf (by omega : n + 1 ≤ k)).trans (below_trans hC.lf hC.lg hC.lo k)
    exact not_range_down pg (b2.1 v2) ⟨y, rfl⟩

/-- From two lines to their translates, in the words of `Ordering`. -/
theorem ordering_of_core {a b : Passage} (h : Core a.pos b.pos) (j : ℤ) : (a.translate j).lower (b.translate j) ∧ (b.translate j).lower (a.translate (j+1)) ∧
    ¬ (a.translate j).sharedAny (b.translate j) ∧ ¬ (b.translate j).sharedAny (a.translate (j+1)) := by
  have hi := h.trans j
  have e : (a.translate (j+1)).pos = deck 1 ∘ (a.translate j).pos := by
    show deck (j+1) ∘ a.pos = deck 1 ∘ deck j ∘ a.pos
    rw [N77_2Fin.deck_comp, add_comm]
  have pc' : ProperLine (a.translate (j+1)).pos := by rw [e]; exact proper_deck hi.lf 1
  have hH : N29_5Fin.Below (b.translate j).pos (a.translate (j+1)).pos := by rw [e]; exact hi.hi
  have n2' : ∀ s t : ℝ, s < t → ¬ (b.translate j).pos '' Icc s t ⊆ range (a.translate (j+1)).pos := by rw [e]; exact hi.n2
  obtain ⟨c1, c2⟩ := sides_closure hi.lf hi.lg hi.lo
  obtain ⟨c3, c4⟩ := sides_closure hi.lg pc' hH
  exact ⟨⟨hi.lo.1, hi.lo.2, c1, c2⟩, ⟨hH.1, hH.2, c3, c4⟩, not_shared hi.lf.cont hi.lg.cont hi.n1, not_shared hi.lg.cont pc'.cont n2'⟩

/-- **The order of the two whole lines passes to the two lifts.** -/
theorem ordering {x : DirectedPair} (hx : x.1 ∈ properCurves ∧ x.2 ∈ properCurves) {σ : ℝ} (h1 : singleTip x.1 σ) (hst : I.stub = orderedPrefix x.1 σ)
    (hI : I.marked) (hs : I.separated) (hsm : I.stubMark) {a b : Passage} (hab : orderedLifts a b x)
    (l1 : Lifted I false x.1 t₁ t₂ β₁) (l2 : Lifted I true x.2 b₁ b₂ β₂) : Ordering I β₁ β₂ := by
  have hm := hI.2.2.2.1
  obtain ⟨ca, cb⟩ := cuts_of_ordered hab
  have hM := mid_of_ordered hab
  have hC := core_of_ordered hab
  obtain ⟨hg, o, hη, clA⟩ := clock_of ca hab.1
  obtain ⟨-, o', -, clB⟩ := clock_of cb hab.2.1
  obtain ⟨Λ, hd, he, hdk, hi⟩ := exists_logMap hI
  have edge : ∀ z : ℂ, z.re = 0 → I.logPoint z ∉ I.region := fun z hz h => h.2 (trace_fill I (edge_trace hsm hz))
  have t1 := times_lt hI hsm l1
  have t2 := times_lt hI hsm l2
  have htr := (fill_ex (I := I) hg hη hst).2
  obtain ⟨n, R1⟩ := read_of_lifted hI hd he hdk hi edge ca.line clA l1 t1 (fun y hy => times_first hI hg hη clA hst h1 l1 hy)
    (fun p q h0 hpq h2 => free_of hsm l1 t1 (free_first hI hg hst h1 l1) h0 hpq h2)
  obtain ⟨k, R2⟩ := read_of_lifted hI hd he hdk hi edge cb.line clB l2 t2 (fun y hy => times_second hx.1 hx.2 hg hη clA clB hM hst hs hsm l2 hy)
    (fun p q h0 hpq h2 => free_of hsm l2 t2 (free_second hM clB htr ⟨l2.times.1, l2.times.2.2⟩) h0 hpq h2)
  obtain rfl := same_turn hI hs hdk hC l1 l2 R1 R2
  obtain ⟨R1', e1⟩ := R1.deck hdk hm
  have hCn := hC.trans k
  obtain ⟨n1, n2⟩ := ends_ne hI l1 l2
  have hK : Core (extPath β₁) (extPath β₂) := by
    refine ⟨R1.cross.properLine hm, R2.cross.properLine hm, below_of_read hm R1 R2 (sub_pos.1 hs.1) hCn.lo, ?_, fun s t hst => ?_, fun s t hst => ?_⟩
    · rw [← e1]
      exact below_of_read hm R2 R1' (by show I.force < I.driver + fullTurn; linarith [hs.2]) hCn.hi
    · exact noarc_of_read hm R1 R2 (sub_pos.1 hs.1).ne n1 hCn.n1 hst
    · rw [← e1]
      refine noarc_of_read hm R2 R1' (by show I.force ≠ I.driver + fullTurn; linarith [hs.2]) (fun e => n2 ?_) hCn.n2 hst
      rw [e]; simp [deck]
  obtain ⟨o₁, h₁⟩ := extended_time l1
  obtain ⟨o₂, h₂⟩ := extended_time l2
  have hK' : Core (I.extendedLine (liftCurve β₁)).pos (I.extendedLine (liftCurve β₂)).pos := by
    rw [h₁, h₂]; exact hK.time o₁ o₂
  exact fun j => ordering_of_core hK' j

end IGBlueprint.Lib.N78_OlfFin

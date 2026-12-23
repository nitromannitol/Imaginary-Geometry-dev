import IGBlueprint.Lib.N78_2Facts

/-!
# Node 78.1, pockets: the two arcs beside the moving path

`Fr`: for an ordered pair, the two pieces of the held path as arcs `b`, `c` of the strip which start at one height, below and above the moving path `X`, with the lines
`a₀`, `a₁` of the two lifts of the held path which bound the gap. `exists_fr`: it exists (the proof is the one of `Piece.setup`, without a chamber).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N78_Mpq

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_5Fin (Below)
open IGBlueprint.Piece.N77_4 (Cross extPath uc mem_range_extPath)
open IGBlueprint.Piece.N78_LastChamber (Path Held lifted lifted_zero legs_first legs_second)

/-- The two arcs beside the moving path. -/
structure Fr (I : AnnularCut) (A X : Curve) (s : Bool) (F h₀ h₁ : ℝ) (b c a₀ a₁ : ℝ → ℂ) : Prop where
  lt : h₀ < h₁
  pb : Path I.modulus F h₀ b
  pc : Path I.modulus F h₁ c
  l0 : ProperLine a₀
  l1 : ProperLine a₁
  held : ∃ σ : ℝ, Held I.modulus σ X
  low : range (extPath b) ⊆ closure (downSet (extPath (uc X)))
  high : range (extPath c) ⊆ closure (upSet (extPath (uc X)))
  heights : h₀ ≤ (uc X 1).im ∧ (uc X 1).im ≤ h₁
  first : (I.pieces A s).1.trace = pt '' (b '' Icc 0 1)
  second : (I.pieces A s).2.trace = pt '' (c '' Icc 0 1)
  start : (I.pieces A s).1.start = pt ((F : ℂ) * Complex.I)
  gap : I.gap A s = upSet a₀ ∩ downSet a₁
  leb : Below a₀ (extPath b)
  lec : Below (extPath c) a₁
  onb : ∀ w : ℂ, 0 < w.re → w ∈ range (extPath b) → w ∈ range a₀
  onc : ∀ w : ℂ, 0 < w.re → w ∈ range (extPath c) → w ∈ range a₁
  zero : ∀ t : ℝ, t ∈ Icc (0:ℝ) 1 → ∀ k : ℤ, uc X t + (k : ℂ) * (2 * Real.pi * Complex.I) ∈ I.gap A s → k = 0
  pocket : ∀ D ∈ I.disks A s, (closure D.U ∩ I.oneEdge).Nonempty →
    IGBlueprint.Piece.N78_LastChamber.Pocket I.modulus h₀ h₁ (extPath b) (extPath c) D.U ∧ D.enter ∈ closure D.U

theorem chain {a x : ℤ → ℝ → ℂ} (h1 : ∀ j, Below (a j) (x j)) (h2 : ∀ j, Below (x j) (a (j + 1))) (n : ℕ) :
    Below (a 1) (x (1 + n)) ∧ Below (x (-1 - n)) (a 0) := by
  induction n with
  | zero => exact ⟨by simpa using h1 1, by simpa using h2 (-1)⟩
  | succ n ih =>
    have e1 : (1 : ℤ) + n + 1 = 1 + (n + 1 : ℕ) := by push_cast; ring
    have e2 : (-1 : ℤ) - (n + 1 : ℕ) + 1 = -1 - n := by push_cast; ring
    refine ⟨(ih.1.trans (h2 _)).trans (e1 ▸ h1 _), ?_⟩
    have h3 := h2 (-1 - (n + 1 : ℕ))
    rw [e2] at h3
    exact h3.trans ((h1 _).trans ih.2)

theorem zero_of {a x : ℤ → ℝ → ℂ} (h1 : ∀ j, Below (a j) (x j)) (h2 : ∀ j, Below (x j) (a (j + 1))) (hx : ∀ j, ProperLine (x j)) {t : ℝ} {k : ℤ}
    (h : x k t ∈ upSet (a 0) ∩ downSet (a 1)) : k = 0 := by
  rcases lt_trichotomy k 0 with hk | hk | hk
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -1 - k by omega)
    have h3 := (chain h1 h2 n).2
    rw [show (-1 - n : ℤ) = k by omega] at h3
    exact absurd h.1 (h3.down (hx k) t)
  · exact hk
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ k - 1 by omega)
    have h3 := (chain h1 h2 n).1
    rw [show (1 + n : ℤ) = k by omega] at h3
    exact absurd h.2 (h3.up (hx k) t)

/-- An arc and a line with the same upper end: right of the left edge the arc is on the line. -/
theorem on_line {m F H h y : ℝ} {x b : ℝ → ℂ} (Pb : Path m F h b) (Px : Path m H h x)
    (img : b '' Icc 0 1 ⊆ (fun t : ℝ => (t : ℂ) * Complex.I) '' uIcc F y ∪ x '' Icc 0 1) :
    b 1 = x 1 ∧ ∀ w : ℂ, 0 < w.re → w ∈ range (extPath b) → w ∈ range (extPath x) := by
  have top : b 1 = x 1 := Complex.ext (Pb.one.trans Px.one.symm) (Pb.top.trans Px.top.symm)
  refine ⟨top, fun w hw r => ?_⟩
  rcases mem_range_extPath.1 r with ⟨s, hs, e⟩ | h | ⟨s, hs, e⟩
  · rw [← e, Pb.zero] at hw; simp at hw; linarith
  · rcases img h with ⟨t, -, e⟩ | h
    · rw [← e] at hw; simp at hw
    · exact mem_range_extPath.2 (Or.inr (Or.inl h))
  · exact mem_range_extPath.2 (Or.inr (Or.inr ⟨s, hs, by rw [← top, e]⟩))

theorem exists_fr (I : AnnularCut) (hI : I.marked) (hs : I.separated) (A X : Curve) (s : Bool) (h : I.ordered (if s then (A, X) else (X, A))) :
    ∃ (F h₀ h₁ : ℝ) (b c a₀ a₁ : ℝ → ℂ), Fr I A X s F h₀ h₁ b c a₀ a₁ := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have sep : I.force - I.driver ∈ Ioo 0 fullTurn := hs
  have turn : fullTurn = 2 * Real.pi := rfl
  have s1 := sep.1
  have s2 := sep.2
  rw [turn] at s2
  have pos : ∀ (Y : Curve) (j : ℤ), ((I.extendedLine Y).translate j).pos = extPath (lifted Y j) := by
    intro Y j
    have e : (I.extendedLine Y).pos = extPath (uc Y) := IGBlueprint.Piece.N77_4.pos_eq ⟨I.modulus, I.driver, I.force⟩ Y
    funext t
    show deck j ((I.extendedLine Y).pos t) = _
    rw [e]
    simp only [deck, IGBlueprint.Piece.N77_4.extPath, lifted, fullTurn]
    push_cast
    ring
  have held : ∀ (Y : Curve) (q : Bool),
      (Y = if q then (if s then (A, X) else (X, A)).2 else (if s then (A, X) else (X, A)).1) → pole ∉ Y.trace → Held I.modulus (if q then I.force else I.driver) Y := by
    intro Y q hY hp
    have p := h.1 q
    rw [← hY] at p
    obtain ⟨q1, q2, q3, q4, q5, -⟩ := p
    exact ⟨q1, q2, q3, q4, q5, hp⟩
  have poles : pole ∉ (if s then (A, X) else (X, A)).1.trace ∧ pole ∉ (if s then (A, X) else (X, A)).2.trace :=
    IGBlueprint.Piece.N77_4.no_pole ⟨I.modulus, I.driver, I.force⟩ _ _
      ⟨(h.1 false).1, (h.1 false).2.1, (h.1 false).2.2.1, (h.1 false).2.2.2.1⟩
      ⟨(h.1 true).1, (h.1 true).2.1, (h.1 true).2.2.1, (h.1 true).2.2.2.1⟩
      (fun j => ⟨(h.2.2 j).1, (h.2.2 j).2.1⟩)
  have shift : ∀ (Y : Curve) (t : ℝ), t ∈ Icc (0:ℝ) 1 → ∀ k : ℤ, uc Y t + (k : ℂ) * (2 * Real.pi * Complex.I) = extPath (lifted Y k) t := by
    intro Y t ht k
    rw [IGBlueprint.Piece.N77_4.extPath_mid _ ht]
    simp only [lifted]
    push_cast
    ring
  have line : ∀ (Y : Curve) (σ : ℝ), Held I.modulus σ Y → ∀ k, ProperLine (extPath (lifted Y k)) := fun Y σ hY k => (hY.lifted hm k).toCross.properLine hm
  cases s
  · have o : I.ordered (X, A) := h
    have hX : Held I.modulus I.driver X := held X false rfl poles.1
    have hA : Held I.modulus I.force A := held A true rfl poles.2
    have q1 : ∀ j : ℤ, Below (extPath (lifted X j)) (extPath (lifted A j)) := fun j => by
      have q := (o.2.2 j).1
      have q' : Below ((I.extendedLine X).translate j).pos ((I.extendedLine A).translate j).pos := ⟨q.1, q.2.1⟩
      rwa [pos, pos] at q'
    have q2 : ∀ j : ℤ, Below (extPath (lifted A j)) (extPath (lifted X (j + 1))) := fun j => by
      have q := (o.2.2 j).2.1
      have q' : Below ((I.extendedLine A).translate j).pos ((I.extendedLine X).translate (j + 1)).pos := ⟨q.1, q.2.1⟩
      rwa [pos, pos] at q'
    have off0 : pt ((I.driver : ℂ) * Complex.I) ∉ A.openTrace := by
      have q := (o.1 true).2.2.2.2.2 0 false
      have e : pt (deck 0 (value (I.start false))) = pt ((I.driver : ℂ) * Complex.I) := by
        show pt (deck 0 ((I.driver : ℂ) * Complex.I)) = _
        simp [deck]
      rwa [e] at q
    have off1 : pt (((I.driver + 2 * Real.pi : ℝ) : ℂ) * Complex.I) ∉ A.openTrace := by
      have q := (o.1 true).2.2.2.2.2 1 false
      have e : pt (deck 1 (value (I.start false))) = pt (((I.driver + 2 * Real.pi : ℝ) : ℂ) * Complex.I) := by
        show pt (deck 1 ((I.driver : ℂ) * Complex.I)) = _
        congr 1
        simp only [deck, fullTurn]
        push_cast
        ring
      rwa [e] at q
    have low : range (extPath (lifted A (-1))) ⊆ closure (downSet (extPath (uc X))) := by
      have q := (o.2.2 (-1)).2.1.2.2.1
      change range ((I.extendedLine A).translate (-1)).pos ⊆ closure (downSet ((I.extendedLine X).translate (-1 + 1)).pos) at q
      rw [pos, pos, show (-1 + 1 : ℤ) = 0 by ring, lifted_zero X] at q
      exact q
    have high : range (extPath (uc A)) ⊆ closure (upSet (extPath (uc X))) := by
      have q := (o.2.2 0).1.2.2.2
      change range ((I.extendedLine A).translate 0).pos ⊆ closure (upSet ((I.extendedLine X).translate 0).pos) at q
      rw [pos, pos, lifted_zero, lifted_zero] at q
      exact q
    obtain ⟨b, c, h1, Pb, Pc, P0, P1, hb, hc, tB, tC, ⟨yb, ybI, τ, τI, -, ib⟩, ⟨yc, ycI, σ, σI, -, ic⟩⟩ := legs_first hm sep hX hA off0 off1 low high
    have eB : (I.pieces A false).1.trace = pt '' (b '' Icc 0 1) := tB
    have eC : (I.pieces A false).2.trace = pt '' (c '' Icc 0 1) := tC
    have ib' := ib ▸ union_subset_union_right ((fun t : ℝ => (t : ℂ) * Complex.I) '' uIcc I.driver yb) (image_mono (f := lifted A (-1)) (Icc_subset_Icc_left (b := (1:ℝ)) τI.1))
    have ic' := ic ▸ union_subset_union_right ((fun t : ℝ => (t : ℂ) * Complex.I) '' uIcc I.driver yc) (image_mono (f := uc A) (Icc_subset_Icc_left (b := (1:ℝ)) σI.1))
    obtain ⟨tb, onb⟩ := on_line Pb P0 ib'
    obtain ⟨tc, onc⟩ := on_line Pc P1 ic'
    have eg : I.gap A false = upSet (extPath (lifted A (-1))) ∩ downSet (extPath (uc A)) := by
      have eg : I.gap A false = upSet ((I.extendedLine A).translate (-1)).pos ∩ downSet ((I.extendedLine A).translate 0).pos := by
        have z : (I.extendedLine A).translate 0 = I.extendedLine A := by
          show ({I.extendedLine A with pos := deck 0 ∘ (I.extendedLine A).pos} : Passage) = _
          have : deck 0 = id := by funext w; simp [deck]
          rw [this]
          rfl
        rw [z]
        rfl
      rwa [pos, pos, lifted_zero] at eg
    have ybI' := ybI.1
    rw [turn] at ybI'
    refine ⟨_, _, _, b, c, _, _, by linarith [Real.pi_pos], Pb, Pc, P0.toCross.properLine hm, P1.toCross.properLine hm, ⟨_, hX⟩, hb, hc, ⟨?_, ?_⟩, eB, eC,
      IGBlueprint.Piece.leg_start _ _ _ (IGBlueprint.Piece.between_start (IGBlueprint.Piece.near_right sep hA)), eg, ?_, ?_, onb, onc, fun t ht k hk => ?_, fun D hD e => ?_⟩
    · exact IGBlueprint.Piece.bank_le_of_down ((hX.path hm).bank hm) (P0.bank hm) low
    · exact IGBlueprint.Piece.le_of_bank_up ((hX.path hm).bank hm) (P1.bank hm) high
    · exact IGBlueprint.Piece.below_of_up (P0.toCross.properLine hm) (Pb.toCross.properLine hm)
        (IGBlueprint.Piece.leg_bound_up (y := yb) hm P0.toCross Pb (by linarith [Real.pi_pos]) ybI' ib' tb)
    · exact IGBlueprint.Piece.below_of_down (Pc.toCross.properLine hm) (P1.toCross.properLine hm)
        (IGBlueprint.Piece.leg_bound_down (y := yc) hm P1.toCross Pc (by linarith) ycI.2 ic' tc)
    · rw [eg, shift X t ht k] at hk
      refine zero_of (a := fun j => extPath (lifted A (j - 1))) (x := fun j => extPath (lifted X j)) (t := t) (fun j => ?_) (fun j => ?_) (line X _ hX) ?_
      · have := q2 (j - 1); rwa [sub_add_cancel] at this
      · show Below _ (extPath (lifted A (j + 1 - 1))); rw [add_sub_cancel_right]; exact q1 j
      · show _ ∈ upSet (extPath (lifted A (0 - 1))) ∩ downSet (extPath (lifted A (1 - 1))); rw [zero_sub, sub_self, lifted_zero]; exact hk
    · obtain ⟨comp, ⟨k, ch⟩, gap, -⟩ := hD
      change IsComp (I.strip \ ((I.pieces A false).1.trace ∪ (I.pieces A false).2.trace)) D.U at comp
      rw [eB, eC] at comp
      rw [eg] at gap
      exact IGBlueprint.Piece.pocket_of hm Pb Pc P0 P1 _ rfl comp gap ch e
  · have o : I.ordered (A, X) := h
    have hA : Held I.modulus I.driver A := held A false rfl poles.1
    have hX : Held I.modulus I.force X := held X true rfl poles.2
    have q1 : ∀ j : ℤ, Below (extPath (lifted A j)) (extPath (lifted X j)) := fun j => by
      have q := (o.2.2 j).1
      have q' : Below ((I.extendedLine A).translate j).pos ((I.extendedLine X).translate j).pos := ⟨q.1, q.2.1⟩
      rwa [pos, pos] at q'
    have q2 : ∀ j : ℤ, Below (extPath (lifted X j)) (extPath (lifted A (j + 1))) := fun j => by
      have q := (o.2.2 j).2.1
      have q' : Below ((I.extendedLine X).translate j).pos ((I.extendedLine A).translate (j + 1)).pos := ⟨q.1, q.2.1⟩
      rwa [pos, pos] at q'
    have low : range (extPath (uc A)) ⊆ closure (downSet (extPath (uc X))) := by
      have q := (o.2.2 0).1.2.2.1
      change range ((I.extendedLine A).translate 0).pos ⊆ closure (downSet ((I.extendedLine X).translate 0).pos) at q
      rw [pos, pos, lifted_zero, lifted_zero] at q
      exact q
    have high : range (extPath (lifted A 1)) ⊆ closure (upSet (extPath (uc X))) := by
      have q := (o.2.2 0).2.1.2.2.2
      change range ((I.extendedLine A).translate (0 + 1)).pos ⊆ closure (upSet ((I.extendedLine X).translate 0).pos) at q
      rw [pos, pos, show (0 + 1 : ℤ) = 1 by ring, lifted_zero X] at q
      exact q
    obtain ⟨b, c, h0, Pb, Pc, P0, P1, hb, hc, tB, tC, ib, ic⟩ := legs_second hm sep hA hX o.2.1 low high
    have eB : (I.pieces A true).1.trace = pt '' (b '' Icc 0 1) := tB
    have eC : (I.pieces A true).2.trace = pt '' (c '' Icc 0 1) := tC
    obtain ⟨tb, onb⟩ := on_line Pb P0 ib.subset
    obtain ⟨tc, onc⟩ := on_line Pc P1 ic.subset
    have eg : I.gap A true = upSet (extPath (uc A)) ∩ downSet (extPath (lifted A 1)) := by
      have eg : I.gap A true = upSet (I.extendedLine A).pos ∩ downSet ((I.extendedLine A).translate 1).pos := rfl
      have z : (I.extendedLine A).pos = extPath (uc A) := IGBlueprint.Piece.N77_4.pos_eq ⟨I.modulus, I.driver, I.force⟩ A
      rwa [pos, z] at eg
    refine ⟨_, _, _, b, c, _, _, by linarith [Real.pi_pos], Pb, Pc, P0.toCross.properLine hm, P1.toCross.properLine hm, ⟨_, hX⟩, hb, hc, ⟨?_, ?_⟩, eB, eC,
      IGBlueprint.Piece.leg_start _ _ _ hA.start, eg, ?_, ?_, onb, onc, fun t ht k hk => ?_, fun D hD e => ?_⟩
    · exact IGBlueprint.Piece.bank_le_of_down ((hX.path hm).bank hm) (P0.bank hm) low
    · exact IGBlueprint.Piece.le_of_bank_up ((hX.path hm).bank hm) (P1.bank hm) high
    · exact IGBlueprint.Piece.below_of_up (P0.toCross.properLine hm) (Pb.toCross.properLine hm)
        (IGBlueprint.Piece.leg_bound_up (y := I.driver) hm P0.toCross Pb (by linarith) le_rfl ib.subset tb)
    · exact IGBlueprint.Piece.below_of_down (Pc.toCross.properLine hm) (P1.toCross.properLine hm)
        (IGBlueprint.Piece.leg_bound_down (y := I.driver + 2 * Real.pi) hm P1.toCross Pc (by linarith) le_rfl ic.subset tc)
    · rw [eg, shift X t ht k] at hk
      refine zero_of (a := fun j => extPath (lifted A j)) (x := fun j => extPath (lifted X j)) (t := t) q1 q2 (line X _ hX) ?_
      show _ ∈ upSet (extPath (lifted A 0)) ∩ downSet (extPath (lifted A 1)); rw [lifted_zero]; exact hk
    · obtain ⟨comp, ⟨k, ch⟩, gap, -⟩ := hD
      change IsComp (I.strip \ ((I.pieces A true).1.trace ∪ (I.pieces A true).2.trace)) D.U at comp
      rw [eB, eC] at comp
      rw [eg] at gap
      exact IGBlueprint.Piece.pocket_of hm Pb Pc P0 P1 _ rfl comp gap ch e

end IGBlueprint.Lib.N78_Mpq

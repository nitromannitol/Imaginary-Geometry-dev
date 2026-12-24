import IGBlueprint.Lib.N11_4LrsSid
import IGBlueprint.Lib.N11_4TgaOld

/-!
# Node 11.4, the room clause for the labels: a declared triple has room

`labelRoom_of`: if the first middle of a realized triple has the clause `Exits`, the junction made of the data of the labels has `LabelRoom₀`, beside the shields
(`redraw`) and beside the walls (`free`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N11_4Lrs
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4GeoA IGBlueprint.Lib.N11_4Geo

theorem opp_of_ne {s s' : Side} (h : s' ≠ s) : s' = s.opp := by
  cases s <;> cases s' <;> first | rfl | exact absurd rfl h

theorem sgn (s : Side) : s.sign = 1 ∨ s.sign = -1 := by cases s <;> simp [Side.sign]

/-- The way from the box to the wall, for a closed set which the way misses. -/
theorem ray_curve {B : EndBox} (hB : B.valid) {e : End} {L o : ℝ} (hL : 1 ≤ L) (s : Side) {O E : Set Sph} (hO : IsClosed O) (cE : IsPreconnected E)
    (hE : E ⊆ half) (hd : Disjoint E O) (hp : dilation (Real.exp (e.sign * o)) (B.F (door s.sign)) ∈ E) (hf : (E ∩ farOut e (32 * L)).Nonempty)
    (hlev : ∀ q, high (32 * L) (e.turn q) → q ∉ O) {Bl : Set Sph} (hBl : Bl ⊆ O) :
    ∃ γ : ℝ → Sph, ∃ t₀ ∈ Ioo (0 : ℝ) 1, ContinuousOn γ (Icc 0 1) ∧ (∀ u ∈ Ico (0 : ℝ) 1, γ u ∈ half) ∧
      (∀ u ∈ Icc 0 t₀, γ u ∈ dilation (Real.exp (e.sign * o)) '' (B.F '' roomStart)) ∧
      γ t₀ ∈ dilation (Real.exp (e.sign * o)) '' (B.F '' {z | z ∈ roomStart ∧ z.im = 1 * s.sign * 2}) ∧ Disjoint (γ '' Icc t₀ 1) Bl ∧
      γ 1 ∈ s.physicalRay := by
  obtain ⟨f, hf1, -, hf2⟩ := hf
  obtain ⟨g, h1, h2, h3, h4, h5⟩ := to_ray hL s hO cE hE hd hp hf1 hf2 hlev
  rw [one_mul]
  exact room_curve hB _ (sgn s) h1 h2 h3 (fun u hu h => h4 u hu (hBl h)) h5

/-- The conditions on the closed set which holds the other shield. -/
structure Beside (e : End) (L D o : ℝ) (X : ArcLabel) (K : Set Curve) (c : Curve) (Z : Set Sph) : Prop where
  closed : IsClosed Z
  box : Disjoint (boxAt e o X.B) Z
  chord : ∀ q ∈ Z, dilation (Real.exp (e.sign * D)) q ∉ c.trace
  low : ∀ q ∈ Z, ¬ high (32 * L) (e.turn q)
  skin : Disjoint (closure (Skin e o X K)) Z

theorem beside_empty {e : End} {L D o : ℝ} {X : ArcLabel} {K : Set Curve} {c : Curve} : Beside e L D o X K c ∅ :=
  ⟨isClosed_empty, disjoint_empty _, fun _ h => h.elim, fun _ h => h.elim, disjoint_empty _⟩

/-- Two labels which two far chords use: what hugs the one is beside the other. -/
theorem beside_of {ρ L D o o' h μ : ℝ} {e : End} {X Y : ArcLabel} {F F' : BoxData} {K K' : Set Curve} {c c' : Curve} (hL : 1 ≤ L)
    (S : Setting ρ (30 * L) h (40 * L) μ c c') (r : |e.sign * (D + o) - h| + 30 * L + 1 ≤ 40 * L)
    (r' : |e.sign * (D + o') - h| + 30 * L + 1 ≤ 40 * L) (o0' : 0 ≤ o') (ht : TightOne ρ L e X F K {X.broad})
    (hu : Uses X e (moveHeight (e.sign * (D + o)) c)) (ht' : TightOne ρ L e Y F' K' {Y.broad}) (hu' : Uses Y e (moveHeight (e.sign * (D + o')) c'))
    {Z : Set Sph} (hZ : IsClosed Z) (hZs : Z ⊆ closure (boxAt e o' Y.B ∪ Skin e o' Y K')) : Beside e L D o X K c Z := by
  have h1 := hugs_skin ht hu
  have h2 := (hugs_skin ht' hu').mono hZs
  refine ⟨hZ, S.disjoint (h1.mono (subset_union_left.trans subset_closure)) h2 r r', fun q hq hc => ?_, hugs_low hL o0' h2,
    S.disjoint (h1.mono (closure_mono subset_union_right)) h2 r r'⟩
  exact disjoint_left.1 (off_curve S.swap h2 r' (S := {q | dilation (Real.exp (e.sign * D)) q ∈ c.trace}) fun _ h => h) hq hc

open Classical in
/-- **A realized triple whose first middle has ways out has room.** -/
theorem labelRoom_of {p : Profile} {e : End} {L ρ δ : ℝ} {T : BandTests} {d : N11_4Geo.Data} {i : Fin d.m} {h : Fin d.w} {j : Fin d.m} {a b : ℕ}
    (hT : T.valid p e 40 L (fun i => gates i * L)) (hL : 1 ≤ L) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 16) (hρ2 : ρ ≤ T.margin / 16)
    (hg : Geom d p e L δ) (ht : d.Tight ρ p e L) (hf : d.Realized p e L T i h j a b) (hE : Exits e L (d.mid i) (d.midK i)) (σ : ℝ) :
    let J : Junction := ⟨d.labels (d.Realized p e L T), p, e, L, d.N, d.H, δ, σ, d.midF, d.edgeF, d.midK, d.edgeK, i, h, j, a, b⟩
    J.LabelRoom₀ .redraw ∧ J.LabelRoom₀ .free := by
  intro J
  have hL0 : 0 < L := by linarith
  obtain ⟨D, u, v, c, ⟨a0, at', -, -, t1⟩, ⟨Ui, -⟩, -, Uc, -, -, -, Suc, -, Scc⟩ := config hT hL0 hρ0 hρ1 hρ2 hg.narrower hf
  set o : ℝ := (a : ℝ) * L with ho
  set t : ℝ := ((max a b : ℕ) : ℝ) * L with ht0
  have aL := at'.trans t1
  have t0 := a0.trans at'
  have ra := level_near (e := e) (D := D) a0 aL a0 aL hL
  have rt := level_near (e := e) (D := D) t0 t1 a0 aL hL
  have Bm := (hg.midBasic i).1
  have bm := (hg.midBasic i).2.1
  set S : Set Sph := closure (Skin e o (d.mid i) (d.midK i)) with hS
  set N : Set Sph := closure (e.near (7 * L + o)) with hN
  have hug := hugs_skin (ht.mid i) Ui
  have Slow : ∀ q ∈ S, ¬ high (32 * L) (e.turn q) := hugs_low hL a0 (hug.mono (closure_mono subset_union_right))
  have Nlow : ∀ q ∈ N, ¬ high (32 * L) (e.turn q) := fun q hq hh => by
    have h1 := closure_near e (show 0 < 7 * L + o by linarith) hq
    exact high_low (show -0 ≤ 32 * L by linarith) hh h1
  have blockM : closedPatches e o (d.midF i).outer ∪ movedArcs e o (d.midK i) ⊆ N ∪ S := by
    rw [show (d.midF i).outer = (d.mid i).broad from (hg.midBox i).outer]
    refine union_subset ((patches_sub (hg.midEnd i).1).trans (union_subset_union_left _ (closure_mono (N11_4Md.near_mono (by linarith))))) ?_
    exact (subset_union_left.trans subset_closure).trans subset_union_right
  -- the way of one side, to the wall
  have wall : ∀ (s : Side) {Z : Set Sph}, Beside e L D o (d.mid i) (d.midK i) u Z → ∀ {Bl : Set Sph}, Bl ⊆ (N ∪ S) ∪ Z →
      ∃ γ : ℝ → Sph, ∃ t₀ ∈ Ioo (0 : ℝ) 1, ContinuousOn γ (Icc 0 1) ∧ (∀ u ∈ Ico (0 : ℝ) 1, γ u ∈ half) ∧
        (∀ u ∈ Icc 0 t₀, γ u ∈ dilation (Real.exp (e.sign * o)) '' ((d.mid i).B.F '' roomStart)) ∧
        γ t₀ ∈ dilation (Real.exp (e.sign * o)) '' ((d.mid i).B.F '' {z | z ∈ roomStart ∧ z.im = 1 * s.sign * 2}) ∧
        Disjoint (γ '' Icc t₀ 1) Bl ∧ γ 1 ∈ s.physicalRay := by
    intro s Z hZ Bl hBl
    obtain ⟨E, cE, hEh, pE, fE, dE⟩ := side_room hL Bm bm (hg.midCheck i) Ui a0 aL hE hZ.closed hZ.box hZ.chord hZ.low hZ.skin (sgn s)
    refine ray_curve Bm hL s ((isClosed_closure.union isClosed_closure).union hZ.closed) cE hEh dE pE fE ?_ hBl
    rintro q hq ((h1 | h1) | h1)
    exacts [Nlow q h1 hq, Slow q h1 hq, hZ.low q h1 hq]
  refine ⟨⟨1, Or.inl rfl, fun s => ?_⟩, ⟨1, Or.inl rfl, fun s => ?_⟩⟩
  swap
  · refine wall s beside_empty ?_
    refine union_subset (blockM.trans subset_union_left) (iUnion₂_subset fun s' _ => iUnion₂_subset fun Q hQ => ?_)
    exact absurd hQ (by simp [Junction.flank])
  -- the other shield
  let Y : Side → Set Sph := fun s => closure (boxAt e t (d.edge h s).B ∪ Skin e t (d.edge h s) (d.edgeK h s))
  let Z : Set Sph := if e.wallValue (p.wall s.opp) ≠ 0 then Y s.opp else ∅
  have hZ : Beside e L D o (d.mid i) (d.midK i) u Z := by
    by_cases ho : e.wallValue (p.wall s.opp) ≠ 0
    · rw [show Z = Y s.opp from ite_eq_left ho]
      exact beside_of hL (Suc _) ra rt t0 (ht.mid i) Ui (ht.edge h _ ho) (Uc _ ho) isClosed_closure Subset.rfl
    · rw [show Z = ∅ from ite_eq_right ho]; exact beside_empty
  have block : J.roomBlock₀ .redraw s ⊆ (N ∪ S) ∪ Z := by
    refine union_subset (blockM.trans subset_union_left) (iUnion₂_subset fun s' hs' => iUnion₂_subset fun Q hQ => ?_)
    obtain rfl := opp_of_ne hs'
    have hQ' : Q ∈ (if e.wallValue (p.wall s.opp) ≠ 0 then some (J.edgePiece s.opp) else none) := hQ
    by_cases ho : e.wallValue (p.wall s.opp) ≠ 0
    · rw [ite_eq_left ho] at hQ'
      obtain rfl : J.edgePiece s.opp = Q := Option.mem_some.1 hQ'
      rw [show Z = Y s.opp from ite_eq_left ho]
      refine union_subset (union_subset ?_ ?_) ?_
      · exact (subset_union_left.trans subset_closure).trans subset_union_right
      · refine (patches_sub (K := d.edgeK h s.opp) (hg.edgeEnd h _ ho)).trans (union_subset (?_ : closure (e.near (12 * L + t)) ⊆ _) ?_)
        · exact ((closure_mono (N11_4Md.near_mono (by linarith))).trans subset_union_left).trans subset_union_left
        · exact (closure_mono subset_union_right).trans subset_union_right
      · exact ((subset_union_left.trans subset_union_right).trans subset_closure).trans subset_union_right
    · rw [ite_eq_right ho] at hQ'
      exact absurd hQ' (by simp)
  by_cases hs : e.wallValue (p.wall s) ≠ 0
  swap
  · have hgoal : J.roomGoal₀ .redraw s = s.physicalRay := by
      have h1 : J.flank .redraw s = none := ite_eq_right hs
      unfold Junction.roomGoal₀; rw [h1]
    rw [hgoal]
    exact wall s hZ block
  -- to the shield of the side
  have hgoal : J.roomGoal₀ .redraw s = boxAt e t (d.edge h s).B := by
    have h1 : J.flank .redraw s = some (J.edgePiece s) := ite_eq_left hs
    unfold Junction.roomGoal₀; rw [h1]; rfl
  rw [hgoal]
  have hW : Beside e L D t (d.edge h s) (d.edgeK h s) (c s) (S ∪ Z) := by
    have h1 : Beside e L D t (d.edge h s) (d.edgeK h s) (c s) S :=
      beside_of hL (Suc s).swap rt ra a0 (ht.edge h s hs) (Uc s hs) (ht.mid i) Ui isClosed_closure (closure_mono subset_union_right)
    have h2 : Beside e L D t (d.edge h s) (d.edgeK h s) (c s) Z := by
      by_cases ho : e.wallValue (p.wall s.opp) ≠ 0
      · rw [show Z = Y s.opp from ite_eq_left ho]
        exact beside_of hL (Scc s s.opp (by cases s <;> simp [Side.opp])) rt rt t0 (ht.edge h s hs) (Uc s hs) (ht.edge h _ ho) (Uc _ ho)
          isClosed_closure Subset.rfl
      · rw [show Z = ∅ from ite_eq_right ho]; exact beside_empty
    exact ⟨h1.closed.union h2.closed, h1.box.union_right h2.box, fun q hq => hq.elim (h1.chord q) (h2.chord q),
      fun q hq => hq.elim (h1.low q) (h2.low q), h1.skin.union_right h2.skin⟩
  obtain ⟨Be, be, -⟩ := hg.edgeBasic h s hs
  obtain ⟨E', cE', hEh', hEb', hEf', dE'⟩ := along hL Be be (hg.edgeCheck h s hs) (Uc s hs) t1 hW.closed hW.box hW.chord hW.low
  obtain ⟨E, cE, hEh, pE, ⟨f, fE, ff⟩, dE⟩ := side_room hL Bm bm (hg.midCheck i) Ui a0 aL hE hZ.closed hZ.box hZ.chord hZ.low hZ.skin (sgn s)
  have dE2 : Disjoint E' ((N ∪ S) ∪ Z) := by
    refine dE'.mono_right ?_
    rintro q ((h1 | h1) | h1)
    exacts [Or.inl (closure_mono (N11_4Md.near_mono (by linarith)) h1), Or.inr (Or.inl h1), Or.inr (Or.inr h1)]
  have z0 : dilation (Real.exp (e.sign * t)) ((d.edge h s).B.F 0) ∈ boxAt e t (d.edge h s).B :=
    ⟨_, ⟨0, ⟨by constructor <;> norm_num, by norm_num⟩, rfl⟩, rfl⟩
  obtain ⟨g, h1, h2, h3, h4, h5⟩ := to_box ((isClosed_closure.union isClosed_closure).union hZ.closed) (cE.union f fE (hEf' ff) cE')
    (union_subset hEh hEh') (dE.union_left dE2) (Or.inl pE) (Or.inr (hEb' z0))
  exact room_curve Bm _ (by rw [one_mul]; exact sgn s) h1 (by rw [one_mul]; exact h2) h3 (fun u hu hq => h4 u hu (block hq)) (h5 ▸ z0)

end IGBlueprint.Lib.N11_4Lrs

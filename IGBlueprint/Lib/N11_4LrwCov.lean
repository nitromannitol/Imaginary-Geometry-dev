import IGBlueprint.Lib.N11_4LrwFac
import IGBlueprint.Lib.N11_4LrsAlg

/-!
# Node 11.4, the short curve at a label: a way of a label misses every chord which uses it

`used_cover`: a point of a chord which uses the label `X`, below the level `15 L` of the far side, lies in a patch of the broad tube or on a central arc.
`Out.off_chord`: so the ways of `Faces` miss the chord.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N11_4Lrw
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4GeoA IGBlueprint.Lib.N11_4Geo
open IGBlueprint.Lib.N11_4Lrs (door spread)

local notation "I" => unitInterval

/-- The two parts of a chord at the box. -/
theorem box_parts {E : EndBox} (hE : E.valid) (z : Curve) : ∃ σ ∈ I, E.fromV z = z.part σ 1 ∧ E.toV z = z.part 0 σ := by
  obtain ⟨T, σ, hc, -⟩ := N11_3Fin.exists_cut hE z
  have hσ : σ ∈ I := ⟨hc.σ_mem.1, hc.σ_mem.2.trans hc.T_mem.2⟩
  refine ⟨σ, hσ, ?_, hc.toV⟩
  have h := N11_3Fin.seg_after (F := z.run) (N11_3Fin.run_cont z) N11_3Fin.I0 N11_3Fin.I1 hσ
  have e1 : (0 : ℝ) + (1 - 0) * σ = σ := by ring
  rw [e1, ← N11_3Fin.seg_run] at h
  change z.after (E.toV z) = _
  rw [hc.toV]
  exact h

theorem follows_cover {T : Tube} {c : Curve} (h : T.follows c) {q : Sph} (hq : q ∈ c.trace) : ∃ k < T.n, q ∈ T.patch k := by
  obtain ⟨a, ⟨a0, a1, mono⟩, hin⟩ := h
  obtain ⟨t, ht, rfl⟩ := hq
  have key : ∀ n ≤ T.n, t ≤ a n → 0 < n → ∃ k < n, t ∈ Icc (a k) (a (k + 1)) := by
    intro n
    induction n with
    | zero => intro _ _ h; exact absurd h (lt_irrefl _)
    | succ n ih =>
      intro hn h _
      by_cases h' : a n ≤ t
      · exact ⟨n, Nat.lt_succ_self n, h', h⟩
      rcases Nat.eq_zero_or_pos n with rfl | hp
      · rw [a0] at h'; exact absurd ht.1 h'
      obtain ⟨k, hk, h2⟩ := ih (by omega) (not_le.1 h').le hp
      exact ⟨k, by omega, h2⟩
  have hpos : 0 < T.n := by
    rcases Nat.eq_zero_or_pos T.n with h | h
    · rw [h, a0] at a1; norm_num at a1
    · exact h
  obtain ⟨k, hk, h2⟩ := key T.n le_rfl (a1 ▸ ht.2) hpos
  have le : ∀ m n, m ≤ n → n ≤ T.n → a m ≤ a n := by
    intro m n hmn
    induction hmn with
    | refl => intro _; exact le_rfl
    | step h ih => intro hn; exact (ih (by omega)).trans (mono _ (by omega))
  refine ⟨k, hk, hin k hk ?_⟩
  rw [N15_1.trace_part c (a0 ▸ le 0 k (Nat.zero_le _) hk.le) (mono k hk) (a1 ▸ le (k + 1) T.n hk le_rfl)]
  exact ⟨t, h2, rfl⟩

theorem firstTime_mem (c : Curve) (A : Set Sph) : c.firstTime A ∈ I :=
  ⟨le_csInf ⟨1, Or.inl rfl⟩ (by rintro x (rfl | h); exacts [zero_le_one, h.1.1]), csInf_le ⟨0, by rintro x (rfl | h); exacts [zero_le_one, h.1.1]⟩ (Or.inl rfl)⟩

theorem firstTime_hit {c : Curve} (cc : ContinuousOn c.run I) {A : Set Sph} (hA : IsClosed A) (h : c.firstTime A ≠ 1) : c.run (c.firstTime A) ∈ A := by
  have cl : IsClosed (insert 1 {t ∈ I | c.run t ∈ A}) := by
    rw [insert_eq]; exact isClosed_singleton.union (cc.preimage_isClosed_of_isClosed isClosed_Icc hA)
  rcases cl.csInf_mem ⟨1, Or.inl rfl⟩ ⟨0, by rintro x (rfl | h); exacts [zero_le_one, h.1.1]⟩ with h1 | h1
  · exact absurd h1 h
  · exact h1.2

theorem used_cover {X : ArcLabel} {K : Set Curve} {e : End} {L : ℝ} (hL : 1 ≤ L) (hB : X.B.valid) (hchk : X.checkArc = checkArc e L K) {y : Curve}
    (hu : Uses X e y) {q : Sph} (hq : q ∈ y.trace) (hl : low (15 * L) (e.turn q)) :
    (∃ k < X.broad.n, q ∈ X.broad.patch k) ∨ q ∈ spread K := by
  obtain ⟨-, -, -, hc, hf⟩ := hu
  obtain ⟨σ, hσ, h1, h2⟩ := box_parts hB _
  rw [h1, hchk] at hc
  rw [h2] at hf
  set z := e.outward y with hz
  rw [← N11_4La.trace_outward e y, ← hz] at hq
  obtain ⟨v, hv, rfl⟩ := hq
  rcases le_total v σ with h | h
  · left
    refine follows_cover hf ?_
    rw [N10_7Fin.rev_trace, N15_1.trace_part z le_rfl hσ.1 hσ.2]
    exact ⟨v, ⟨hv.1, h⟩, rfl⟩
  right
  set x := z.part σ 1 with hx
  have hqx : z.run v ∈ x.trace := by
    rw [hx, N15_1.trace_part z hσ.1 hσ.2 le_rfl]; exact ⟨v, ⟨h, hv.2⟩, rfl⟩
  obtain ⟨t, ht, e1⟩ := hqx
  rw [← e1] at hl ⊢
  have cx := N11_3Fin.run_cont x
  set W : Set Sph := (e.near (-(20 * L)))ᶜ with hW
  have cW : IsClosed W := by
    have : IsOpen (e.near (-(20 * L))) := (N14_1.isOpen_low _).preimage (N11_4Md.turn_cont e)
    exact this.isClosed_compl
  set T := x.firstTime W with hT
  have TI : T ∈ I := firstTime_mem x W
  by_cases hle : t ≤ T
  · refine mem_iUnion₂.2 ⟨_, hc.1, ?_⟩
    change _ ∈ (x.part 0 T).trace
    rw [N15_1.trace_part x le_rfl TI.1 TI.2]
    exact ⟨t, ⟨ht.1, hle⟩, rfl⟩
  exfalso
  have hlt := not_le.1 hle
  have hTW : x.run T ∈ W := by
    refine firstTime_hit cx cW ?_
    exact (hlt.trans_le ht.2).ne
  have h16 := hc.2 16 (by simp) Side.right
  rw [show Side.right.sign * (16 * L) = 16 * L by simp [Side.sign]] at h16
  have h4 : x.map e.turn = Curve.ofFun fun u => e.turn (x.run u) := rfl
  rw [h4] at h16
  refine (N11_4Ar.noReturn_ofFun ((N11_4Md.turn_cont e).comp_continuousOn cx) (by linarith)).1 h16 T TI t ht hlt.le ?_ ?_
  · refine N11_4Fam.high_of_not_low (show 16 * L + L / 10 < 20 * L by linarith) fun h => hTW ?_
    change low _ _
    rwa [neg_neg]
  · exact N11_4Md.low_mono (by linarith) hl

/-- **The ways of a label miss the chords which use it.** -/
theorem Out.off_chord {X : ArcLabel} {K : Set Curve} {e : End} {L σ : ℝ} {s : Side} {g : ℝ → Sph} (h : Out e L X K σ s g) (hL : 1 ≤ L) (hB : X.B.valid)
    (hchk : X.checkArc = checkArc e L K) {y : Curve} (hu : Uses X e y) : ∀ u ∈ Icc (0 : ℝ) 1, g u ∉ y.trace := fun u hu' hq => by
  rcases used_cover hL hB hchk hu hq (N11_4Md.low_mono (by linarith) (h.down u hu')) with ⟨k, hk, h1⟩ | h1
  · exact h.patch u hu' k hk (subset_closure h1)
  · exact h.arcs u hu' (subset_closure h1)

end IGBlueprint.Lib.N11_4Lrw

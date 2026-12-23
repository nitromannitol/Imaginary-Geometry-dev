import IGBlueprint.Lib.N70_2Assemble
import IGBlueprint.Lib.N15_1Simple
import IGBlueprint.Lib.N15_1Same

/-!
The containment half `hin` of the exhaustion in node 70.2, reduced to the slit copies.
A program which realizes a journey is on the radial path up to the source of the first copy by
the clause of the seam.  After that source it runs through the copies one after another and
ends at the pole, so it is enough that the piece in each copy stays on the path.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N70_2

open IGBlueprint

private theorem trace_part_le (c : Curve) {s : ℝ} (hs : s ∈ unitInterval) :
    (c.part s 1).trace ⊆ c.trace := by
  rw [N15_1.trace_part c hs.1 hs.2 le_rfl]
  exact image_mono (Icc_subset_Icc hs.1 le_rfl)

/-- What is left after a piece is a part of the curve. -/
private theorem trace_after_through (X : Curve) (A : Set Sph) (hA : X.firstTime A ∈ unitInterval) :
    (X.after (X.through A)).trace ⊆ X.trace := by
  have hex : ∃ c : Curve, ∃ t ∈ unitInterval, X.part 0 t = X.through A ∧ X.part t 1 = c :=
    ⟨_, X.firstTime A, hA, rfl, rfl⟩
  obtain ⟨t, ht, -, he⟩ := Classical.epsilon_spec hex
  change (Classical.epsilon fun c : Curve =>
    ∃ t ∈ unitInterval, X.part 0 t = X.through A ∧ X.part t 1 = c).trace ⊆ X.trace
  rw [← he]
  exact trace_part_le X ht

private theorem firstTime_unit (c : Curve) (A : Set Sph) : c.firstTime A ∈ unitInterval := by
  have hbdd : BddBelow (insert (1 : ℝ) {t ∈ unitInterval | c.run t ∈ A}) := by
    refine ⟨0, ?_⟩
    rintro t (rfl | ht)
    exacts [zero_le_one, ht.1.1]
  refine ⟨le_csInf (insert_nonempty _ _) ?_, csInf_le hbdd (mem_insert _ _)⟩
  rintro t (rfl | ht)
  exacts [zero_le_one, ht.1.1]

/-- Consecutive intervals which end at `1` cover everything after the first left end. -/
private theorem cover_intervals {n : ℕ} (s e : Fin (n+1) → ℝ)
    (hnext : ∀ i j : Fin (n+1), i.val+1 = j.val → e i = s j)
    (hlast : e (Fin.last n) = 1) {t : ℝ} (h0 : s 0 ≤ t) (h1 : t ≤ 1) :
    ∃ i, t ∈ Icc (s i) (e i) := by
  let F : Finset (Fin (n+1)) := Finset.univ.filter fun i => s i ≤ t
  have hF : F.Nonempty := ⟨0, by simp [F, h0]⟩
  let i := F.max' hF
  have hi : s i ≤ t := (Finset.mem_filter.1 (F.max'_mem hF)).2
  refine ⟨i, hi, ?_⟩
  by_cases hin : i.val < n
  · let j : Fin (n+1) := ⟨i.val+1, Nat.succ_lt_succ hin⟩
    rw [hnext i j rfl]
    by_contra h
    have hj : j ∈ F := Finset.mem_filter.2 ⟨Finset.mem_univ _, (not_le.1 h).le⟩
    have hle : j.val ≤ i.val := F.le_max' j hj
    change i.val + 1 ≤ i.val at hle
    omega
  · have : i = Fin.last n := Fin.ext (by
      have := i.isLt
      simp only [Fin.val_last]
      omega)
    rw [this, hlast]
    exact h1

/-- Every program of the dictionary which realizes the journey stays on the lifted radial path,
as soon as its piece in every slit copy does. -/
theorem program_trace_subset {J : SlitJourney} {D : HitBook} {K : ℝ} {w : Word} {u : ℂ}
    {g : HField} {W : HitProgram → Curve} (h : J.realized D K w u g W)
    {p : HitProgram} (hp : p ∈ HitProgram.dictionary D)
    (hcopy : ∀ i, (J.piece D K u g W p i).trace ⊆ (fullLift K w u g).trace) :
    (W p).trace ⊆ (fullLift K w u g).trace := by
  obtain ⟨⟨hacc, -, hprog, hpass, -⟩, -, -, -, -, hseam⟩ := h
  have hlow : p ∈ lowList D := Or.inl hp
  obtain ⟨hsimple, hlift, -, -⟩ := hprog p hlow
  have hfinish : (W p).run 1 = pole := hlift.2.1
  obtain ⟨-, -, -, -, -, -, -, -, -, hcopies, hnext⟩ := hacc
  set n := J.letter.natAbs with hn
  let s : Fin (n+1) → ℝ := fun i => (W p).firstTime {(J.copies i).source}
  let e : Fin (n+1) → ℝ := fun i => (W p).firstTime {(J.copies i).closing}
  have hlink : ∀ i j : Fin (n+1), i.val+1 = j.val → e i = s j := by
    intro i j hij
    simp only [e, s, (hnext i j hij).2]
  have hlast : e (Fin.last n) = 1 := by
    have hc : (J.copies (Fin.last n)).closing = pole :=
      (hcopies (Fin.last n)).2.2.2.2.2.2.2.1 (by simp [hn])
    simp only [e, hc, ← hfinish]
    exact N15_1.firstTime_run hsimple ⟨zero_le_one, le_rfl⟩
  rintro x ⟨t, ht, rfl⟩
  by_cases h0 : t ≤ s 0
  · have hx : (W p).run t ∈ ((W p).through {(J.copies 0).source}).trace := by
      change _ ∈ ((W p).part 0 (s 0)).trace
      rw [N15_1.trace_part (W p) le_rfl (firstTime_unit _ _).1 (firstTime_unit _ _).2]
      exact ⟨t, ⟨ht.1, h0⟩, rfl⟩
    have hcl : (W p).run t ∈ closure (⋃ q ∈ HitProgram.dictionary D,
        ((W q).through {(J.copies 0).source}).trace) :=
      subset_closure (mem_iUnion₂.2 ⟨p, hp, hx⟩)
    rw [show (J.copies 0) = J.copies ⟨0, Nat.zero_lt_succ _⟩ from rfl] at hcl
    rw [hseam] at hcl
    exact trace_after_through _ _ (firstTime_unit _ _) hcl
  · obtain ⟨i, hi⟩ := cover_intervals s e hlink hlast (not_le.1 h0).le ht.2
    obtain ⟨hprec, -, -, -, hbetween⟩ := hpass p hlow i
    apply hcopy i
    rw [hbetween]
    change _ ∈ ((W p).part (s i) (e i)).trace
    rw [N15_1.trace_part (W p) (firstTime_unit _ _).1 hprec.2.2 (firstTime_unit _ _).2]
    exact ⟨t, hi, rfl⟩

/-- **The hypothesis `hin` of `n70_2_of`** from the containment in the slit copies: `hcopy` says
that each piece of a dictionary program in a copy of a realized journey lies on the lifted
radial path. -/
theorem hin_of (D : HitBook) (K : ℝ) (w : Word) (u : ℂ)
    (hcopy : ∀ᵐ g ∂w.field K, lowerFirstGenuine K w u g →
      ∀ (J : SlitJourney) (W : HitProgram → Curve), J.realized D K w u g W →
        (∀ s, W (.extreme s) = geometricBanks K w u g s) →
        ∀ p ∈ HitProgram.dictionary D, ∀ i,
          (J.piece D K u g W p i).trace ⊆ (fullLift K w u g).trace) :
    ∀ᵐ g ∂w.field K, lowerFirstGenuine K w u g →
      ∀ (J : SlitJourney) (W : HitProgram → Curve), J.realized D K w u g W →
        (∀ s, W (.extreme s) = geometricBanks K w u g s) →
        hitUnion D u W ⊆ (fullLift K w u g).trace := by
  filter_upwards [hcopy] with g hg hlow J W hr hext
  refine iUnion₂_subset fun p hp => iUnion_subset fun _ => ?_
  exact program_trace_subset hr hp (hg hlow J W hr hext p hp)

end IGBlueprint.Lib.N70_2

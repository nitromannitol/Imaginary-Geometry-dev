import IGBlueprint.Lib.N51_3FinAhd
import IGBlueprint.Lib.N51_3FinTal
import IGBlueprint.Lib.N51_3FinStp

/-!
# Node 51.3: the insertion before the block of a cell

`Flt`: the insertion `X` of the blocks `b i` of the cells `C i` into the tour `Z`, with its clock `T`. `Flt.sub`, `Flt.sup`: the past of `X` is the past of
the tour together with the cells which are already filled. `Flt.before`: before the block of `z i` the survivor of `X` at `z i` is the survivor of the
branch to `z i`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N51_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N36_2Fin (Past Sv isClosed_past past_mono)
open IGBlueprint.Lib.N51_1Fin.Tre (trace_past mem_atPoint atPoint_open atPoint_sub)

local notation "I" => unitInterval

theorem part_ends (c : Curve) (u w : ℝ) : (c.part u w).start = c.run u ∧ (c.part u w).finish = c.run w :=
  ⟨N31_6.start_part c u w, N31_6.finish_part c u w⟩

/-- The component off a larger set which does not meet the smaller component. -/
theorem sv_same {Q Q' : Set Sph} (hQ : IsClosed Q) (hQ' : IsClosed Q') (hsub : Q ⊆ Q') {x : Sph} (hx : x ∈ half) (hn : x ∉ Q)
    (hd : Disjoint (connectedComponentIn (half \ Q) x) Q') : x ∉ Q' ∧ Sv Q' x = Sv Q x := by
  have h1 : x ∈ connectedComponentIn (half \ Q) x := mem_connectedComponentIn ⟨hx, hn⟩
  have h2 : x ∉ Q' := fun h' => disjoint_left.1 hd h1 h'
  refine ⟨h2, ?_⟩
  rw [sv_half hQ' hx h2, sv_half hQ hx hn]
  refine Subset.antisymm (connectedComponentIn_mono _ fun y hy => ⟨hy.1, fun h' => hy.2 (hsub h')⟩) ?_
  exact isPreconnected_connectedComponentIn.subset_connectedComponentIn h1 fun y hy =>
    ⟨(connectedComponentIn_subset _ _ hy).1, fun h' => disjoint_left.1 hd hy h'⟩

/-- The insertion of the blocks into the tour. -/
structure Flt (Z : Curve) (t : ℕ → ℝ) (C : ℕ → Region) (b : ℕ → Curve) (X : Curve) (T : ℝ → ℝ) : Prop where
  clock : erasureClock T
  block : ∀ i, X.singleBlock (C i) ∧ X.inBlock (C i) = b i ∧ ∀ s ∈ I, T s = t i ↔ s ∈ Icc (X.firstIn (C i)) (X.lastIn (C i))
  run : ∀ s ∈ I, ¬ flatInterior T s → X.run s = Z.run (T s)
  flat : ∀ s ∈ I, ∀ r ∈ I, s < r → T s = T r → T s ∈ range t
  beg : ∀ i, (b i).start = Z.run (t i)
  fin : ∀ i, (b i).finish = Z.run (t i)

namespace Flt

variable {Z X : Curve} {t : ℕ → ℝ} {C : ℕ → Region} {b : ℕ → Curve} {T : ℝ → ℝ} (h : Flt Z t C b X T)
include h

theorem rng (i : ℕ) : 0 ≤ X.firstIn (C i) ∧ X.firstIn (C i) ≤ X.lastIn (C i) ∧ X.lastIn (C i) ≤ 1 := by
  obtain ⟨⟨x, hx⟩, h2, -⟩ := (h.block i).1
  have h3 := h2.subset (subset_closure hx)
  exact ⟨le_csInf ⟨x, hx⟩ fun _ h' => h'.1.1, h3.1.trans h3.2, csSup_le ⟨x, hx⟩ fun _ h' => h'.1.2⟩

theorem T01 : T 0 = 0 ∧ T 1 = 1 := by
  obtain ⟨-, h2, h3⟩ := h.clock
  have i0 : (0:ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  have i1 : (1:ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  obtain ⟨x, hx, e⟩ := h3.symm.subset i0
  obtain ⟨y, hy, e'⟩ := h3.symm.subset i1
  exact ⟨le_antisymm ((h2 i0 hx hx.1).trans e.le) (h3.subset ⟨0, i0, rfl⟩).1, le_antisymm (h3.subset ⟨1, i1, rfl⟩).2 (e'.symm.trans_le (h2 hy i1 hy.2))⟩

theorem maps {s : ℝ} (hs : s ∈ I) : T s ∈ I := h.clock.2.2.subset ⟨s, hs, rfl⟩

theorem ends (i : ℕ) : X.run (X.firstIn (C i)) = Z.run (t i) ∧ X.run (X.lastIn (C i)) = Z.run (t i) := by
  obtain ⟨h1, h2⟩ := part_ends X (X.firstIn (C i)) (X.lastIn (C i))
  have h3 := (h.block i).2.1
  unfold Curve.inBlock at h3
  rw [h3] at h1 h2
  exact ⟨h1.symm.trans (h.beg i), h2.symm.trans (h.fin i)⟩

theorem at_first (i : ℕ) : T (X.firstIn (C i)) = t i := by
  obtain ⟨h1, h2, h3⟩ := h.rng i
  exact ((h.block i).2.2 _ ⟨h1, h2.trans h3⟩).2 ⟨le_rfl, h2⟩

/-- **The past of the tour is visited.** -/
theorem sup {s : ℝ} (hs : s ∈ I) : Past Z (T s) ⊆ Past X s := by
  rintro _ ⟨u, hu, rfl⟩
  have huI : u ∈ I := ⟨hu.1, hu.2.trans (h.maps hs).2⟩
  by_cases hx : ∃ i, t i = u
  · obtain ⟨i, rfl⟩ := hx
    obtain ⟨h1, h2, h3⟩ := h.rng i
    refine ⟨X.firstIn (C i), ⟨h1, ?_⟩, (h.ends i).1⟩
    rcases hu.2.lt_or_eq with h4 | h4
    · refine not_lt.1 fun h5 => absurd (h.clock.2.1 hs ⟨h1, h2.trans h3⟩ h5.le) (not_le.2 ?_)
      rw [h.at_first i]; exact h4
    · exact (((h.block i).2.2 s hs).1 h4.symm).1
  · obtain ⟨r, hr, e, hrs⟩ : ∃ r ∈ I, T r = u ∧ r ≤ s := by
      rcases hu.2.lt_or_eq with h4 | h4
      · obtain ⟨r, hr, e⟩ := h.clock.2.2.symm.subset huI
        exact ⟨r, hr, e, not_lt.1 fun h5 => absurd (h.clock.2.1 hs hr h5.le) (not_le.2 (e ▸ h4))⟩
      · exact ⟨s, hs, h4.symm, le_rfl⟩
    refine ⟨r, ⟨hr.1, hrs⟩, ?_⟩
    rw [h.run r hr ?_, e]
    rintro ⟨a, ha, a', ha', h5, h6, h7⟩
    obtain ⟨i, hi⟩ := h.flat a ha a' ha' (h5.trans h6) h7
    refine hx ⟨i, ?_⟩
    rw [hi, ← e]
    exact le_antisymm (h.clock.2.1 ha hr h5.le) (h7 ▸ h.clock.2.1 hr ha' h6.le)

/-- **The points visited so far** are on the tour or in the cells filled so far. -/
theorem sub {s : ℝ} (hs : s ∈ I) : ∀ x ∈ Past X s, x ∈ Past Z (T s) ∨ ∃ i, t i ≤ T s ∧ x ∈ closure (C i) := by
  rintro _ ⟨r, hr, rfl⟩
  have hrI : r ∈ I := ⟨hr.1, hr.2.trans hs.2⟩
  have hT := h.clock.2.1 hrI hs hr.2
  by_cases hf : flatInterior T r
  · obtain ⟨a, ha, a', ha', h5, h6, h7⟩ := hf
    obtain ⟨i, hi⟩ := h.flat a ha a' ha' (h5.trans h6) h7
    have h8 : T r = t i := by
      rw [hi]; exact le_antisymm (h7 ▸ h.clock.2.1 hrI ha' h6.le) (h.clock.2.1 ha hrI h5.le)
    refine Or.inr ⟨i, h8 ▸ hT, ?_⟩
    obtain ⟨h1, h2, h3⟩ := h.rng i
    rw [← (h.block i).1.2.2, show X.inBlock (C i) = X.part _ _ from rfl, N15_1.trace_part X h1 h2 h3]
    exact ⟨r, ((h.block i).2.2 r hrI).1 h8, rfl⟩
  · exact Or.inl ⟨T r, ⟨(h.maps hrI).1, hT⟩, (h.run r hrI hf).symm⟩

variable {S : Set Sph} {B : Sph → Curve} {e : BoundaryList} {v : Curve → ℝ} {c : ℕ → Curve} {a : ℕ → ℝ} {z : ℕ → ℂ}

/-- **Before the block of `z i`** the survivor is the survivor of the branch to `z i`. -/
theorem before (hS : ∀ i, Sit S B e Z v (c i) (a i) (z i)) (ht : ∀ i, t i = mt S B v (c i) (a i))
    (hC : ∀ i, C i = ((c i).part 0 (a i)).atPoint (z i)) (hd : ∀ i j, pt (z i) ∈ C j → t i = t j) {i : ℕ} {s : ℝ} (hs : s ∈ I) (hlt : T s < t i) :
    pt (z i) ∉ Past X s ∧ Sv (Past X s) (pt (z i)) = Sv (Past (c i) (bt S B v (c i) (a i) (T s))) (pt (z i)) := by
  have h0 := (h.maps hs).1
  have hm := (hS i).bt_mem (T s)
  have hmI := (hS i).inI hm
  rw [ht i] at hlt
  have h1 := (hS i).ahead h0 hlt
  have hoff := (hS i).off hm
  have h2 : Past (c i) (bt S B v (c i) (a i) (T s)) ⊆ Past X s := ((hS i).past_sub hm).trans ((past_mono Z ((hS i).mt_bt h0)).trans (h.sup hs))
  unfold Curve.atPoint at h1
  rw [trace_past _ hmI] at h1 hoff
  refine sv_same (isClosed_past _ _) (isClosed_past _ _) h2 ⟨z i, (hS i).cut.hq, rfl⟩ hoff (disjoint_left.2 fun x hx hx' => ?_)
  set V := connectedComponentIn (half \ Past (c i) (bt S B v (c i) (a i) (T s))) (pt (z i)) with hV
  have hVo : IsOpen V := (N36_2Fin.isOpen_half.sdiff (isClosed_past _ _)).connectedComponentIn
  rcases h.sub hs x hx' with h3 | ⟨j, h3, h4⟩
  · exact disjoint_left.1 h1 hx h3
  · obtain ⟨y, hy, hy'⟩ := mem_closure_iff.1 h4 V hVo hx
    -- then the cell of `z j` contains the survivor
    have h5 : V ⊆ C j := by
      rw [hC j] at hy' ⊢
      have h6 : V ⊆ half \ ((c j).part 0 (a j)).trace := fun p hp => by
        refine ⟨(connectedComponentIn_subset _ _ hp).1, fun h' => disjoint_left.1 h1 hp ?_⟩
        have hja : a j ∈ Icc 0 (a j) := ⟨(hS j).pos.le, le_rfl⟩
        rw [trace_past _ (hS j).mem] at h'
        exact past_mono Z (ht j ▸ h3) ((hS j).past_sub hja h')
      have h7 := isPreconnected_connectedComponentIn.subset_connectedComponentIn hy h6
      unfold Curve.atPoint at hy' ⊢
      rwa [← connectedComponentIn_eq hy'] at h7
    have h6 := hd i j (h5 (mem_connectedComponentIn ⟨⟨z i, (hS i).cut.hq, rfl⟩, hoff⟩))
    rw [ht i] at h6
    exact absurd hlt (not_lt.2 (h6 ▸ h3))

end Flt

/-- The insertion of a field. -/
theorem flt_of {K : ℝ} {w : Word} {g : HField} {e : BoundaryList} {z : SeedList} {X : Curve} (h : tourInsertions K w g e z X) :
    ∃ Z v T, (boundaryTree K w e g).tours e Z v ∧
      Flt Z (position (boundaryTree K w e g) v ∘ fusedAt K w g ∘ z) (fun i => Fusion.cell (fusedAt K w g (z i)))
        (fun i => Fusion.block (fusedAt K w g (z i))) X T := by
  obtain ⟨Z, v, T, h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨Z, v, T, h1, h2, fun i => ⟨(h5 i).2.1.2.1, (h5 i).2.1.2.2.1, (h5 i).2.2.2⟩, h6, h7,
    fun i => (h5 i).2.1.2.2.2.1.trans (h5 i).2.2.1.symm, fun i => (h5 i).2.1.2.2.2.2.trans (h5 i).2.2.1.symm⟩

end IGBlueprint.Lib.N51_3Fin

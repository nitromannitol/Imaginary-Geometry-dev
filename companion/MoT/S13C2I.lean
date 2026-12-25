import MoT.S13C2G

/-!
# 13.C2: the list contains every piece once, in the right order
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory IGBlueprint
open MoT.S05M2 (cpt Lead)
open scoped Classical

namespace MoT.S13C2

variable {γ : ℝ} {V : Window} {n : ℕ} {A : (Fin n → Curve) → Side → Curve} {G : Set (Fin n → Curve)}

/-- The number of the domain of a piece. -/
theorem piece_lead {e : ℕ → ℂ} (he : DenseRange e) {B : Side → Curve} {p : Piece} (hp : IsPiece (onSphere V) B p) :
    ∃ j, Lead e (gap V B) j ∧ pt (e j) ∈ p.U := by
  obtain ⟨x, hx, ex⟩ := hp.1
  obtain ⟨⟨z, hz, rfl⟩, hx2⟩ := hx
  have hzg : z ∈ points (gap V B) := ⟨hz, hx2⟩
  obtain ⟨j, ⟨h1, h2⟩, -⟩ := S05M2.existsUnique_lead he hzg
  refine ⟨j, h1, ?_⟩
  rw [ex, ← comp_sphere, ← S05M2.cpt_eq h2]
  exact ⟨_, S05M2.mem_cpt h1.1, rfl⟩

namespace Sel

variable (S : Sel γ V A G) {r : RawChain (Dec V n)} {m m' : ℕ}

theorem occ_of (h : (S.out r m).isSome) : S.Occ r m := by
  by_contra hn
  simp [out, hn] at h

theorem out_eq (h : S.Occ r m) : S.out r m = some (S.L r m, S.Φ m.unpair.2 ((S.dat r m).2.1, (S.dat r m).2.2)) :=
  ite_eq_left h

theorem some_of (h : S.Occ r m) : r m.unpair.1 = some (S.dat r m) ∧ (S.dat r m).2.2 ∈ S.D' m.unpair.2 := by
  obtain ⟨y, hy, ey⟩ := h
  have : S.dat r m = y := by rw [dat, ey, Option.getD_some]
  rw [this]; exact ⟨ey, hy⟩

theorem dat_congr (h : m.unpair.1 = m'.unpair.1) : S.dat r m = S.dat r m' := by rw [dat, dat, h]

/-- Two entries with the same bead and the same domain are the same. -/
theorem once (hO : S.Occ r m) (hO' : S.Occ r m') (hi : m.unpair.1 = m'.unpair.1)
    (hU : ((S.data r).piece m).U = ((S.data r).piece m').U) : m = m' := by
  obtain ⟨-, h2, h3⟩ := S.some_of hO
  obtain ⟨-, h2', h3'⟩ := S.some_of hO'
  have hdat := S.dat_congr (r := r) hi
  have h4 : pt (S.e m.unpair.2) ∈ onSphere (cpt (gap V (A (S.dat r m).2.2)) (S.e m.unpair.2)) :=
    ⟨_, S05M2.mem_cpt h3.1, rfl⟩
  have h5 : pt (S.e m.unpair.2) ∈ onSphere (cpt (gap V (A (S.dat r m').2.2)) (S.e m'.unpair.2)) :=
    (Set.ext_iff.1 hU _).1 h4
  rw [← hdat] at h5 h3'
  obtain ⟨y, hy, ey⟩ := h5
  have h6 : S.e m.unpair.2 ∈ points (cpt (gap V (A (S.dat r m).2.2)) (S.e m'.unpair.2)) := OnePoint.coe_injective ey ▸ hy
  have h7 : m.unpair.2 = m'.unpair.2 := (S05M2.existsUnique_lead S.dense h3.1).unique ⟨h3, S05M2.mem_cpt h3.1⟩ ⟨h3', h6⟩
  rw [← Nat.pair_unpair m, ← Nat.pair_unpair m', hi, h7]

/-- Every piece is in the list. -/
theorem every (hr : ∀ j l h c, r j = some (l, h, c) → c ∈ G) (hne : ∀ c ∈ G, points (gap V (A c)) ≠ univ)
    {i : ℕ} {l : ℝ} {h : Fld V} {c : Fin n → Curve} (hi : r i = some (l, h, c)) {p : Piece} (hp : IsPiece (onSphere V) (A c) p) :
    ∃ m, S.Occ r m ∧ m.unpair.1 = i ∧ ((S.data r).piece m).U = p.U := by
  obtain ⟨j, hj, hjU⟩ := piece_lead S.dense hp
  have hcG := hr _ _ _ _ hi
  have hcD : c ∈ S.D' j := ⟨S.all j c hcG (exists_code hp hjU (hne c hcG)), hj⟩
  have u1 : (Nat.pair i j).unpair.1 = i := by rw [Nat.unpair_pair]
  have u2 : (Nat.pair i j).unpair.2 = j := by rw [Nat.unpair_pair]
  have hdat : S.dat r (Nat.pair i j) = (l, h, c) := by rw [dat, u1, hi, Option.getD_some]
  refine ⟨Nat.pair i j, ⟨(l, h, c), ?_, by rw [u1]; exact hi⟩, u1, ?_⟩
  · show c ∈ S.D' (Nat.pair i j).unpair.2
    rw [u2]; exact hcD
  · rw [piece_dom hp hjU]
    show onSphere (cpt (gap V (A (S.dat r (Nat.pair i j)).2.2)) (S.e (Nat.pair i j).unpair.2)) = _
    rw [hdat, u2]

/-- The order of the list. -/
theorem order (hl : S13C0.Labelled r) (hO : S.Occ r m) (hO' : S.Occ r m') : S.L r m < S.L r m' ↔
    lab r m.unpair.1 < lab r m'.unpair.1 ∨ (m.unpair.1 = m'.unpair.1 ∧ S.b r m < S.b r m') := by
  have l2 : ∀ {k}, S.Occ r k → lab r k.unpair.1 = (S.dat r k).1 := fun hk => by rw [lab, (S.some_of hk).1]; rfl
  rw [L, L, rank_lt hO, Prod.Lex.toLex_lt_toLex, l2 hO, l2 hO']
  refine or_congr Iff.rfl (and_congr_left fun _ => ⟨fun h => ?_, fun h => ?_⟩)
  · refine hl _ _ (by rw [(S.some_of hO).1]; rfl) (by rw [(S.some_of hO').1]; rfl) ?_
    rw [l2 hO, l2 hO']; exact h
  · show (S.dat r m).1 = (S.dat r m').1
    rw [S.dat_congr h]

/-- **`data` is a list of the pieces.** -/
theorem data_of (hl : S13C0.Labelled r) (hr : ∀ j l h c, r j = some (l, h, c) → c ∈ G)
    (hne : ∀ c ∈ G, points (gap V (A c)) ≠ univ) : (S.data r).Of γ (onSphere V) A r := by
  refine ⟨fun m l' g hm => ?_, fun m m' hm hm' hi hU => S.once (S.occ_of hm) (S.occ_of hm') hi hU,
    fun i l h c hi p hp => ?_, fun m m' hm hm' => ?_⟩
  · have hO : S.Occ r m := S.occ_of (by rw [show S.out r m = _ from hm]; rfl)
    obtain ⟨h1, h2⟩ := S.some_of hO
    refine ⟨_, _, _, h1, (S.code _ _ h2.1).isPiece, ?_⟩
    have h3 : some (l', g) = _ := (show S.out r m = _ from hm).symm.trans (S.out_eq hO)
    rw [Option.some.injEq, Prod.mk.injEq] at h3
    rw [h3.2, S.field _ _ _ h2.1]
    rfl
  · obtain ⟨m, hO, h1, h2⟩ := S.every hr hne hi hp
    exact ⟨m, by rw [show (S.data r).out m = _ from S.out_eq hO]; rfl, h1, h2⟩
  · have hO := S.occ_of hm
    have hO' := S.occ_of hm'
    have l1 : ∀ {k}, S.Occ r k → lab (S.data r).out k = S.L r k := fun hk => by
      rw [lab, show (S.data r).out _ = _ from S.out_eq hk]; rfl
    rw [l1 hO, l1 hO']
    exact S.order hl hO hO'

end Sel

end MoT.S13C2

import MoT.S06P9C
import MoT.S06P9E
import MoT.S06P2F
import MoT.S06P9A

/-!
# 6.P9, part F: one path and one good chain with the same lists (09-marks 312 to 322, 333 to 335). No probability.

`Pair`: a good path of the exploration, a good chain, and the lists of the levels `0, -1, …` of the chain begin with the lists of the path.
`Pair.positions` is the conclusion of 6.P9b.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S06P9

open Anc6 Sk06 S06P2

/-! ## Gaps and lists -/

section Lists

theorem nth_lt_iff {A : Set ℝ≥0} (hA : ∀ T : ℝ≥0, {a ∈ A | a < T}.Finite) {k l : ℕ} (hk : nthTime A k ≠ ⊤) (_ : nthTime A l ≠ ⊤) :
    nthTime A k < nthTime A l ↔ k < l := by
  refine ⟨fun h => ?_, fun h => nth_lt hA h hk⟩
  by_contra hn
  exact (nth_mono hA (not_lt.1 hn)).not_gt h

variable {Ω : Type} {D : ℝ≥0 → Ω → ℝ} {S : ℕ → Ω → ℝ≥0} {ω : Ω}

theorem gap_sep {g g' : Gap D S ω} (h : g.before g') : g.1.2 ≤ g'.1.1 := by
  by_contra hn
  exact g.2.1.empty _ ⟨h, not_le.1 hn⟩ g'.2.1.left

theorem gap_tot (g g' : Gap D S ω) : g.before g' ∨ g = g' ∨ g'.before g := by
  rcases lt_trichotomy g.1.1 g'.1.1 with h | h | h
  · exact Or.inl h
  · refine Or.inr (Or.inl (Subtype.ext (Prod.ext h ?_)))
    rcases lt_trichotomy g.1.2 g'.1.2 with h' | h' | h'
    · exact absurd g.2.1.right (g'.2.1.empty _ ⟨h ▸ g.2.1.lt, h'⟩)
    · exact h'
    · exact absurd g'.2.1.right (g.2.1.empty _ ⟨h ▸ g'.2.1.lt, h'⟩)
  · exact Or.inr (Or.inr h)

theorem before_iff {g g' : Gap D S ω} {t t' : ℝ≥0} (h : t ∈ Ioo g.1.1 g.1.2) (h' : t' ∈ Ioo g'.1.1 g'.1.2) (he : g = g' → t = t') :
    g.before g' ↔ t < t' := by
  refine ⟨fun hb => h.2.trans_le ((gap_sep hb).trans h'.1.le), fun hlt => ?_⟩
  rcases gap_tot g g' with hb | hb | hb
  · exact hb
  · exact absurd hlt (by rw [he hb]; exact lt_irrefl _)
  · exact absurd hlt (h'.2.trans_le ((gap_sep hb).trans h.1.le)).not_gt

end Lists

/-- An initial segment of the labels is bounded, or it is everything. -/
theorem low_cases {A : ℕ → Prop} {l : ℕ → ℝ} {J : Set ℕ} (hJ : ∀ i ∈ J, A i) (hlow : ∀ i ∈ J, ∀ j, A j → l j < l i → j ∈ J) :
    (∃ M : ℝ, ∀ i ∈ J, l i ≤ M) ∨ J = {i | A i} := by
  by_cases h : ∃ M : ℝ, ∀ i ∈ J, l i ≤ M
  · exact Or.inl h
  · push Not at h
    refine Or.inr (Subset.antisymm hJ fun j hj => ?_)
    obtain ⟨i, hi, hl⟩ := h (l j)
    exact hlow i hi j hj hl

/-- The area of a component and its sizes are those of the equal bead. -/
theorem gap_area {γ : ℝ} {K : Fld quantumStrip} {h : HField} (H : AreaReadings γ h) (e : Bead.of γ (ofStrip γ K) = Bead.of γ h) :
    qArea γ K univ = qArea γ h univ := by
  obtain ⟨s, hs, e1, -⟩ := strip_of_bead e
  rw [← toStrip_ofStrip γ K, e1, area_strip H hs]

theorem gap_size {γ : ℝ} {K : Fld quantumStrip} {h : HField} (H : AreaReadings γ h) (H' : LengthReadings γ h)
    (e : Bead.of γ (ofStrip γ K) = Bead.of γ h) (m : Size) : m.of γ (ofStrip γ K) = m.of γ h := by
  obtain ⟨s, hs, e1, -⟩ := strip_of_bead e
  rw [e1, size_dl H H' hs]

/-! ## The pair -/

variable {γ w : ℝ} {Ω : Type} {D : ℝ≥0 → Ω → ℝ} {S : ℕ → Ω → ℝ≥0} {H : ℝ≥0 → Ω → Fld quantumStrip} {pos : ℝ≥0 → Ω → ℝ} {ω : Ω}
  {r : RawChain HField}

variable (γ D S H pos ω w r) in
structure Pair : Prop where
  p : Path γ D S H pos ω
  fin : ∀ n j : ℕ, (entSet D S H (-(n : ℝ)) ω ∩ Iic (S j ω)).Finite
  gap : ∀ n : ℕ, ∀ t ∈ entSet D S H (-(n : ℝ)) ω, ∃ g : Gap D S ω, t ∈ Ioo g.1.1 g.1.2
  one : ∀ (n : ℕ) (g : Gap D S ω), ((∃ x, -(n : ℝ) ≤ mode 0 (H g.mid ω) x) → ∃! t, t ∈ Ioo g.1.1 g.1.2 ∧ t ∈ entSet D S H (-(n : ℝ)) ω) ∧
    ((∃ t ∈ Ioo g.1.1 g.1.2, t ∈ entSet D S H (-(n : ℝ)) ω) → ∃ x, -(n : ℝ) ≤ mode 0 (H g.mid ω) x)
  top : ∀ j : ℕ, {g : Gap D S ω | g.1.2 ≤ S j ω ∧ ∃ x, -((0 : ℕ) : ℝ) ≤ mode 0 (H g.mid ω) x}.Finite
  good : Good γ w r
  agree : ∀ n k : ℕ, ent D S H (-(n : ℝ)) k ω ≠ ⊤ →
    (∃ i, IsPick γ (-(n : ℝ)) r k i) ∧ chainMark γ (-(n : ℝ)) r k = mark D S H (-(n : ℝ)) k ω

variable (γ D S H ω r) in
/-- At the level `-n` the component `g` is sent to the entry `i`. -/
def Sel (n : ℕ) (g : Gap D S ω) (i : ℕ) : Prop :=
  ∃ k, ∃ t ∈ Ioo g.1.1 g.1.2, ent D S H (-(n : ℝ)) k ω = t ∧ IsPick γ (-(n : ℝ)) r k i

variable (D S H ω) in
/-- The number of the component in the list of the level `-n`. -/
def rk (n : ℕ) (g : Gap D S ω) : ℕ :=
  if h : ∃ k, ∃ t ∈ Ioo g.1.1 g.1.2, ent D S H (-(n : ℝ)) k ω = t then h.choose else 0

namespace Pair

variable (P : Pair γ w D S H pos ω r)
include P

theorem entF (n : ℕ) (T : ℝ≥0) : {a ∈ entSet D S H (-(n : ℝ)) ω | a < T}.Finite := by
  obtain ⟨j, hj⟩ := P.p.exhaust T
  exact (P.fin n j).subset fun a ha => ⟨ha.1, ha.2.le.trans hj⟩

theorem upF (n : ℕ) (T : ℝ≥0) : {a ∈ upSet γ (-(n : ℝ)) r | a < T}.Finite := by
  refine ((P.good.fin n T).image fun i => (lab r i).toNNReal).subset ?_
  rintro a ⟨⟨i, h1, rfl, h2⟩, h3⟩
  exact ⟨i, ⟨h1, (Real.toNNReal_lt_iff_lt_coe (P.good.pos i h1).le).1 h3 |>.le, h2⟩, rfl⟩

theorem lab_eq {i j : ℕ} (hi : (r i).isSome) (hj : (r j).isSome) (h : (lab r i).toNNReal = (lab r j).toNNReal) : i = j :=
  P.good.inj i j hi hj ((Real.toNNReal_eq_toNNReal_iff (P.good.pos i hi).le (P.good.pos j hj).le).1 h)

theorem lab_lt {i j : ℕ} (hj : (r j).isSome) : (lab r i).toNNReal < (lab r j).toNNReal ↔ lab r i < lab r j :=
  Real.toNNReal_lt_toNNReal_iff (P.good.pos j hj)

theorem pick_unique {n k i j : ℕ} (hi : IsPick γ (-(n : ℝ)) r k i) (hj : IsPick γ (-(n : ℝ)) r k j) : i = j :=
  P.lab_eq hi.1 hj.1 (WithTop.coe_injective (hi.2.2.trans hj.2.2.symm))

theorem mem_ent {n k : ℕ} {t : ℝ≥0} (h : ent D S H (-(n : ℝ)) k ω = t) : t ∈ entSet D S H (-(n : ℝ)) ω := by
  obtain ⟨m, hm, hm'⟩ := nth_mem (P.entF n) (k := k) (show ent D S H (-(n : ℝ)) k ω ≠ ⊤ by rw [h]; exact WithTop.coe_ne_top)
  rwa [WithTop.coe_injective (h.symm.trans hm')]

theorem time_unique {n : ℕ} {g : Gap D S ω} {t t' : ℝ≥0} (h : t ∈ Ioo g.1.1 g.1.2) (h' : t' ∈ Ioo g.1.1 g.1.2)
    (ht : t ∈ entSet D S H (-(n : ℝ)) ω) (ht' : t' ∈ entSet D S H (-(n : ℝ)) ω) : t = t' :=
  ((P.one n g).1 ((P.one n g).2 ⟨t, h, ht⟩)).unique ⟨h, ht⟩ ⟨h', ht'⟩

/-- The field of the component and the field of its entry are translates on the strip. -/
theorem field {n i : ℕ} {g : Gap D S ω} (h : Sel γ D S H ω r n g i) : ∃ c : ℝ, H g.mid ω = slide c (toStrip γ (fieldAt r i)) := by
  obtain ⟨k, t, ht, hk, hi⟩ := h
  have hne : ent D S H (-(n : ℝ)) k ω ≠ ⊤ := by rw [hk]; exact WithTop.coe_ne_top
  obtain ⟨hex, hm⟩ := P.agree n k hne
  have e1 : mark D S H (-(n : ℝ)) k ω = H t ω := by
    show H (tm (ent D S H (-(n : ℝ)) k) ω) ω = _
    rw [tm_eq hk]
  have e2 : chainMark γ (-(n : ℝ)) r k = recenter (-(n : ℝ)) (toStrip γ (fieldAt r i)) := by
    unfold chainMark
    rw [dite_eq_left hex, P.pick_unique hex.choose_spec hi]
  rw [P.p.chart t g.mid (P.p.together g ht (mid_mem g)), ← e1, ← hm, e2]
  unfold recenter
  rw [S06O3.slide_slide]
  exact ⟨_, rfl⟩

theorem spec {n i : ℕ} {g : Gap D S ω} (h : Sel γ D S H ω r n g i) :
    (r i).isSome ∧ Reaches γ (-(n : ℝ)) (fieldAt r i) ∧ (∃ x, -(n : ℝ) ≤ mode 0 (H g.mid ω) x) ∧
      ∀ m : ℕ, Reaches γ (-(m : ℝ)) (fieldAt r i) ↔ ∃ x, -(m : ℝ) ≤ mode 0 (H g.mid ω) x := by
  obtain ⟨c, hc⟩ := P.field h
  have hiff : ∀ m : ℕ, Reaches γ (-(m : ℝ)) (fieldAt r i) ↔ ∃ x, -(m : ℝ) ≤ mode 0 (H g.mid ω) x := fun m => by
    rw [hc]
    simp only [S06O3.mode_slide]
    exact ⟨fun ⟨x, hx⟩ => ⟨x - c, by rwa [sub_add_cancel]⟩, fun ⟨x, hx⟩ => ⟨x + c, hx⟩⟩
  obtain ⟨k, t, ht, hk, hi⟩ := h
  exact ⟨hi.1, hi.2.1, (hiff n).1 hi.2.1, hiff⟩

theorem lt_of {n : ℕ} {k k' : ℕ} {t t' : ℝ≥0} (hk : ent D S H (-(n : ℝ)) k ω = t) (hk' : ent D S H (-(n : ℝ)) k' ω = t') : t < t' ↔ k < k' := by
  rw [← nth_lt_iff (P.entF n) (k := k) (l := k') (show ent D S H (-(n : ℝ)) k ω ≠ ⊤ by rw [hk]; exact WithTop.coe_ne_top)
    (show ent D S H (-(n : ℝ)) k' ω ≠ ⊤ by rw [hk']; exact WithTop.coe_ne_top)]
  show _ ↔ ent D S H (-(n : ℝ)) k ω < ent D S H (-(n : ℝ)) k' ω
  rw [hk, hk', WithTop.coe_lt_coe]

theorem lab_of {n k k' i i' : ℕ} (hi : IsPick γ (-(n : ℝ)) r k i) (hi' : IsPick γ (-(n : ℝ)) r k' i') : lab r i < lab r i' ↔ k < k' := by
  rw [← nth_lt_iff (P.upF n) (k := k) (l := k') (by rw [← hi.2.2]; exact WithTop.coe_ne_top) (by rw [← hi'.2.2]; exact WithTop.coe_ne_top),
    ← hi.2.2, ← hi'.2.2, WithTop.coe_lt_coe, P.lab_lt hi'.1]

theorem rk_eq {n k : ℕ} {g : Gap D S ω} {t : ℝ≥0} (ht : t ∈ Ioo g.1.1 g.1.2) (hk : ent D S H (-(n : ℝ)) k ω = t) : rk D S H ω n g = k := by
  have h : ∃ k, ∃ t ∈ Ioo g.1.1 g.1.2, ent D S H (-(n : ℝ)) k ω = t := ⟨k, t, ht, hk⟩
  unfold rk
  rw [dite_eq_left h]
  obtain ⟨t', ht', hk'⟩ := h.choose_spec
  have e := P.time_unique ht' ht (P.mem_ent hk') (P.mem_ent hk)
  refine nth_inj (P.entF n) (show ent D S H (-(n : ℝ)) h.choose ω ≠ ⊤ by rw [hk']; exact WithTop.coe_ne_top) ?_
  exact hk'.trans (by rw [e]; exact hk.symm)

theorem isMatch : Match (Gap.before (D := D) (S := S) (ω := ω)) (fun i => (r i).isSome) (lab r) (fun n i => Reaches γ (-(n : ℝ)) (fieldAt r i))
    (fun n g => ∃ x, -(n : ℝ) ≤ mode 0 (H g.mid ω) x) (Sel γ D S H ω r) (rk D S H ω) where
  ex n g hg := by
    obtain ⟨t, ⟨ht, hte⟩, -⟩ := (P.one n g).1 hg
    obtain ⟨k, hk⟩ := exists_nth (P.entF n) hte
    obtain ⟨⟨i, hi⟩, -⟩ := P.agree n k (show ent D S H (-(n : ℝ)) k ω ≠ ⊤ by
      rw [show ent D S H (-(n : ℝ)) k ω = t from hk]; exact WithTop.coe_ne_top)
    exact ⟨i, k, t, ht, hk, hi⟩
  spec n g i h := P.spec h
  order n g i g' i' := by
    rintro ⟨k, t, ht, hk, hi⟩ ⟨k', t', ht', hk', hi'⟩
    rw [before_iff ht ht' fun e => by subst e; exact P.time_unique ht ht' (P.mem_ent hk) (P.mem_ent hk'), P.lt_of hk hk', P.lab_of hi hi']
  low n g i i' := by
    rintro ⟨k, t, ht, hk, hi⟩ hs hR hl
    obtain ⟨k', hk'⟩ := exists_nth (P.upF n) (a := (lab r i').toNNReal) ⟨i', hs, rfl, hR⟩
    have hp : IsPick γ (-(n : ℝ)) r k' i' := ⟨hs, hR, hk'.symm⟩
    have hlt := (P.lab_of hp hi).1 hl
    have hne : nthTime (entSet D S H (-(n : ℝ)) ω) k' ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ (nth_mono (P.entF n) hlt.le)
      rw [show nthTime (entSet D S H (-(n : ℝ)) ω) k = t from hk]; exact WithTop.coe_ne_top
    obtain ⟨t', ht', e⟩ := nth_mem (P.entF n) hne
    obtain ⟨g', hg'⟩ := P.gap n t' ht'
    exact ⟨g', k', t', hg', e, hp⟩
  rank n g i g' i' := by
    rintro ⟨k, t, ht, hk, hi⟩ ⟨k', t', ht', hk', hi'⟩ hb
    rw [P.rk_eq ht hk, P.rk_eq ht' hk']
    exact (P.lt_of hk hk').1 ((before_iff ht ht' fun e => by subst e; exact absurd hb (lt_irrefl _)).1 hb)
  inj := P.good.inj
  mono n m g hnm := fun ⟨x, hx⟩ => ⟨x, (neg_le_neg (Nat.cast_le.2 hnm)).trans hx⟩
  mono' n m i hnm := fun ⟨x, hx⟩ => ⟨x, (neg_le_neg (Nat.cast_le.2 hnm)).trans hx⟩
  reach g := by
    obtain ⟨n, hn⟩ := exists_nat_ge (-mode 0 (H g.mid ω) 0)
    exact ⟨n, 0, by linarith⟩
  reach' i _ := by
    obtain ⟨n, hn⟩ := exists_nat_ge (-mode 0 (toStrip γ (fieldAt r i)) 0)
    exact ⟨n, 0, by linarith⟩
  irr _ := lt_irrefl _
  tot := gap_tot

/-- Infinitely many beads reach the level `0`. -/
theorem infinite_top : {i | (r i).isSome ∧ Reaches γ (-((0 : ℕ) : ℝ)) (fieldAt r i)}.Infinite := by
  choose f hf using P.good.pick 0
  refine infinite_of_injective_forall_mem (f := f) (fun k l h => ?_) fun k => ⟨(hf k).1, (hf k).2.1⟩
  have h1 := P.lab_of (hf k) (hf l)
  have h2 := P.lab_of (hf l) (hf k)
  rw [h] at h1 h2
  have h3 := lt_irrefl (lab r (f l))
  exact le_antisymm (not_lt.1 fun h => h3 (h2.2 h)) (not_lt.1 fun h => h3 (h1.2 h))

/-- **The positions of the components** (6.P9b). -/
theorem positions : ∃ (Λ : ℝ≥0∞) (e : Gap D S ω → ℕ), SitsIn Gap.before (Gap.bead γ H) r e ∧ Initial r Λ (range e) ∧
    (∀ j, ∃ Λj : ℝ≥0, Initial r Λj (e '' {g | g.1.2 ≤ S j ω})) ∧
    (∑' g : Gap D S ω, g.area γ H = ⊤ → range e = {n | (r n).isSome}) := by
  obtain ⟨e, he⟩ := P.isMatch.exists_map
  obtain ⟨e1, e2, e3⟩ := P.isMatch.embed he
  have hsel : ∀ g, ∃ n, Sel γ D S H ω r n g (e g) := fun g => by
    obtain ⟨n, hn⟩ := P.isMatch.reach g
    exact ⟨n, he n g hn⟩
  have hs : ∀ g, (r (e g)).isSome := fun g => by obtain ⟨n, hn⟩ := hsel g; exact (P.spec hn).1
  have hb : ∀ g : Gap D S ω, g.bead γ H = Bead.of γ (fieldAt r (e g)) := fun g => by
    obtain ⟨n, hn⟩ := hsel g
    obtain ⟨c, hc⟩ := P.field hn
    exact bead_slide hc
  have hrs : ∀ i ∈ range e, (r i).isSome := by rintro _ ⟨g, rfl⟩; exact hs g
  have hrl : ∀ i ∈ range e, ∀ j, (r j).isSome → lab r j < lab r i → j ∈ range e := by
    rintro _ ⟨g, rfl⟩ j hj hl
    obtain ⟨g', h1, -⟩ := e3 g j hj hl
    exact ⟨g', h1⟩
  refine ⟨_, e, ⟨e1, hs, e2, hb⟩, initial_of_low P.good.pos P.good.inj hrs hrl, fun j => ?_, fun htop => ?_⟩
  · have h1 : ∀ i ∈ e '' {g | g.1.2 ≤ S j ω}, (r i).isSome := by rintro _ ⟨g, -, rfl⟩; exact hs g
    have h2 : ∀ i ∈ e '' {g | g.1.2 ≤ S j ω}, ∀ l, (r l).isSome → lab r l < lab r i → l ∈ e '' {g | g.1.2 ≤ S j ω} := by
      rintro _ ⟨g, hg, rfl⟩ l hl hlt
      obtain ⟨g', h1, h2⟩ := e3 g l hl hlt
      exact ⟨g', (gap_sep h2).trans (g.2.1.lt.le.trans hg), h1⟩
    have h3 := initial_of_low P.good.pos P.good.inj h1 h2
    rcases low_cases h1 h2 with ⟨M, hM⟩ | hall
    · have h4 : (⨆ i ∈ e '' {g | g.1.2 ≤ S j ω}, ENNReal.ofReal (lab r i)) ≠ ⊤ :=
        ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := M)) (iSup₂_le fun i hi => ENNReal.ofReal_le_ofReal (hM i hi))
      exact ⟨ENNReal.toNNReal _, by rw [ENNReal.coe_toNNReal h4]; exact h3⟩
    · refine absurd (((P.top j).image e).subset ?_) P.infinite_top
      rintro i ⟨h5, h6⟩
      have h7 : i ∈ e '' {g | g.1.2 ≤ S j ω} := by rw [hall]; exact h5
      obtain ⟨g, hg, rfl⟩ := h7
      obtain ⟨n, hn⟩ := hsel g
      exact ⟨g, ⟨hg, ((P.spec hn).2.2.2 0).1 h6⟩, rfl⟩
  · rcases low_cases hrs hrl with ⟨M, hM⟩ | hall
    · exfalso
      refine (P.good.sum M).ne (top_le_iff.1 ?_)
      rw [← htop]
      refine le_trans (le_of_eq (tsum_congr fun g => ?_)) (ENNReal.tsum_comp_le_tsum_of_injective e1 _)
      rw [ite_eq_left ⟨hs g, hM _ ⟨g, rfl⟩⟩]
      exact gap_area (P.good.area _ (hs g)) (hb g)
    · exact hall

end Pair

end MoT.S06P9

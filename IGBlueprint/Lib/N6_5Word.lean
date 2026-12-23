import IGBlueprint.Derivatives
import IGBlueprint.S03Data
import IGBlueprint.Lib.N7_1Check
import IGBlueprint.Lib.N14_1Cum
import IGBlueprint.Lib.N5_3PassivePolarity
import IGBlueprint.Lib.N6_6Pocket
import IGBlueprint.Lib.N6_6
import IGBlueprint.Lib.N17_2Rev
import IGBlueprint.Lib.N17_2Ends
import IGBlueprint.Lib.N1_1Stage

/-!
# Node 6.5, part 1: word canonicalization, positivity of `sideD`/`sideTilt`, and `IsTilt` helpers

For any legal word `w` with `w.atMostOne`:
* `canonMarks`, `canonWord`: merges coincident marks on each side into a strictly ordered word
  having at most one nonzero mark per side (`Pairwise (·.1 < ·.1)` on the right,
  `Pairwise (·.1 > ·.1)` on the left), preserving all cumulatives of `w` and `w.check`.
* `ae_holder_of_legal`: almost every curve under `chordal k w` is a `Holder c s w` for `ordinary k`.
* `sideD_pos_of_ispec`, `ae_sideD_pos`, `ae_sideTilt_pos`: `sideD` and `sideTilt` are strictly
  positive almost everywhere under `chordal k w.check` and `reverseLaw (chordal k w)`.
* `sideTilt_congr_canonWord`, `powers_congr_canonWord`: `sideTilt` and `powers` agree a.e.
  between `w` and `canonWord w`.
* `isTilt_congr_ae`, `isTilt_scale`, `isTilt_adjacent`: basic closure properties of `IsTilt`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N6_5

open IGBlueprint IGBlueprint.Lib

/-! ### Nonzero mark extraction and canonicalization for `w.atMostOne` -/

/-- The unique nonzero mark position on side `s`, if any exists. -/
def sepMark (w : Word) (s : Side) : Option ℝ :=
  if h : (w.sites s \ {0}).Nonempty then some h.choose else none

theorem sepMark_eq_none_iff {w : Word} {s : Side} :
    sepMark w s = none ↔ w.sites s \ {0} = ∅ := by
  unfold sepMark
  by_cases h : (w.sites s \ {0}).Nonempty
  · simp [h, h.ne_empty]
  · simp [h, Set.not_nonempty_iff_eq_empty.1 h]

theorem sepMark_mem {w : Word} {s : Side} {x : ℝ} (hx : sepMark w s = some x) :
    x ∈ w.sites s \ {0} := by
  unfold sepMark at hx
  split_ifs at hx with h
  cases hx
  exact h.choose_spec

theorem eq_of_sepMark {w : Word} {s : Side} (hat : w.atMostOne) {x y : ℝ}
    (hx : sepMark w s = some x) (hy : y ∈ w.sites s \ {0}) : y = x :=
  hat s hy (sepMark_mem hx)

theorem sepMark_sign_pos {w : Word} (hw : w.ordered) {s : Side} {x : ℝ}
    (hx : sepMark w s = some x) : 0 < s.sign * x := by
  obtain ⟨⟨b, hm⟩, hx0⟩ := sepMark_mem hx
  cases s with
  | left =>
    have hle : x ≤ 0 := N14_1.left_nonpos hw hm
    change 0 < (-1 : ℝ) * x
    have hlt : x < 0 := lt_of_le_of_ne hle hx0
    linarith
  | right =>
    have hge : 0 ≤ x := N14_1.right_nonneg hw hm
    change 0 < (1 : ℝ) * x
    have hgt : 0 < x := lt_of_le_of_ne hge (Ne.symm hx0)
    linarith

/-- Canonical mark list for side `s` of a word with at most one separated mark. -/
def canonSide (w : Word) (s : Side) : Marks :=
  match sepMark w s with
  | none => [(0, w.cum s 0)]
  | some x =>
      let b := w.total s - w.cum s 0
      if b = 0 then [(0, w.cum s 0)] else [(0, w.cum s 0), (x, b)]

/-- Canonical strictly ordered word with the same cumulatives and at most one nonzero mark per side. -/
def canonWord (w : Word) : Word := ⟨canonSide w .left, canonSide w .right⟩

theorem canonSide_left_pairwise {w : Word} (hw : w.ordered) :
    (canonSide w .left).Pairwise (fun a b => b.1 < a.1) ∧
      ∀ m ∈ canonSide w .left, m.1 ≤ 0 := by
  unfold canonSide
  cases h : sepMark w .left with
  | none => simp
  | some x =>
    have hx : x < 0 := by
      have hpos := sepMark_sign_pos hw h
      change 0 < (-1 : ℝ) * x at hpos
      linarith
    dsimp only
    split_ifs
    · simp
    · simp [hx, hx.le]

theorem canonSide_right_pairwise {w : Word} (hw : w.ordered) :
    (canonSide w .right).Pairwise (fun a b => a.1 < b.1) ∧
      ∀ m ∈ canonSide w .right, 0 ≤ m.1 := by
  unfold canonSide
  cases h : sepMark w .right with
  | none => simp
  | some x =>
    have hx : 0 < x := by
      have hpos := sepMark_sign_pos hw h
      change 0 < (1 : ℝ) * x at hpos
      linarith
    dsimp only
    split_ifs
    · simp
    · simp [hx, hx.le]

theorem canonWord_ordered {w : Word} (hw : w.ordered) : (canonWord w).ordered := by
  rw [N7_1K.ordered_iff]
  obtain ⟨hl1, hl2⟩ := canonSide_left_pairwise hw
  obtain ⟨hr1, hr2⟩ := canonSide_right_pairwise hw
  exact ⟨⟨hl1.imp fun h => h.le, hl2⟩, hr1.imp fun h => h.le, hr2⟩

theorem canonWord_pairwise_left {w : Word} (hw : w.ordered) :
    (canonWord w).left.Pairwise (fun a b => b.1 < a.1) :=
  (canonSide_left_pairwise hw).1

theorem canonWord_pairwise_right {w : Word} (hw : w.ordered) :
    (canonWord w).right.Pairwise (fun a b => a.1 < b.1) :=
  (canonSide_right_pairwise hw).1

theorem cum_eq_total_of_sepMark_none {w : Word} {s : Side} (h : sepMark w s = none)
    {r : ℝ} (hr : 0 ≤ r) : w.cum s r = w.total s := by
  have hempty : w.sites s \ {0} = ∅ := sepMark_eq_none_iff.1 h
  rw [N14_1.cum_list', N7_1H.total_eq]
  congr 1
  refine List.map_congr_left fun m hm => ?_
  have hm0 : m.1 = 0 := by
    by_contra hne
    have : m.1 ∈ w.sites s \ {0} := ⟨⟨m.2, hm⟩, hne⟩
    rw [hempty] at this
    exact this
  simp [hm0, hr]

theorem cum_atMostOne_cases {w : Word} (hat : w.atMostOne) {s : Side} {x : ℝ}
    (hx : sepMark w s = some x) {r : ℝ} (hr : 0 ≤ r) :
    w.cum s r = if |x| ≤ r then w.total s else w.cum s 0 := by
  rw [N14_1.cum_list', N7_1H.total_eq, N14_1.cum_list']
  split_ifs with hxr
  · congr 1
    refine List.map_congr_left fun m hm => ?_
    by_cases hm0 : m.1 = 0
    · simp [hm0, hr]
    · have hmx : m.1 = x := eq_of_sepMark hat hx ⟨⟨m.2, hm⟩, hm0⟩
      rw [hmx, if_pos hxr]
  · congr 1
    refine List.map_congr_left fun m hm => ?_
    by_cases hm0 : m.1 = 0
    · simp [hm0, hr]
    · have hmx : m.1 = x := eq_of_sepMark hat hx ⟨⟨m.2, hm⟩, hm0⟩
      rw [hmx, if_neg hxr, if_neg (by
        intro hle
        have : x = 0 := abs_nonpos_iff.1 hle
        exact (sepMark_mem hx).2 this)]

theorem cum_canonWord {w : Word} (hat : w.atMostOne) (s : Side) {r : ℝ} (hr : 0 ≤ r) :
    (canonWord w).cum s r = w.cum s r := by
  have he : (canonWord w).atSide s = canonSide w s := by cases s <;> rfl
  rw [N14_1.cum_list', he]
  unfold canonSide
  cases h : sepMark w s with
  | none =>
    simp [hr, cum_eq_total_of_sepMark_none h hr, cum_eq_total_of_sepMark_none h le_rfl]
  | some x =>
    dsimp only
    rw [cum_atMostOne_cases hat h hr]
    by_cases hb : w.total s - w.cum s 0 = 0
    · have hbe : w.total s = w.cum s 0 := sub_eq_zero.1 hb
      by_cases hxr : |x| ≤ r <;> simp [hb, hbe, hxr, hr]
    · by_cases hxr : |x| ≤ r <;> simp [hb, hxr, hr]

theorem legal_canonWord {w : Word} (hw : w.legal) (hat : w.atMostOne) :
    (canonWord w).legal :=
  ⟨canonWord_ordered hw.1, fun s r hr => by rw [cum_canonWord hat s hr]; exact hw.2 s r hr⟩

theorem total_canonWord {w : Word} (hat : w.atMostOne) (s : Side) :
    (canonWord w).total s = w.total s := by
  have he : (canonWord w).atSide s = canonSide w s := by cases s <;> rfl
  rw [N7_1H.total_eq, he]
  unfold canonSide
  cases h : sepMark w s with
  | none =>
    simp [cum_eq_total_of_sepMark_none h le_rfl]
  | some x =>
    dsimp only
    split_ifs with hb
    · simp [sub_eq_zero.1 hb]
    · simp

theorem cum_check_canonWord {w : Word} (hat : w.atMostOne) (s : Side) {r : ℝ} (hr : 0 ≤ r) :
    (canonWord w).check.cum s r = w.check.cum s r := by
  have h1 : ∀ u : Word, u.check.atSide s = u.checkSide s.opp := fun u => by cases s <;> rfl
  rw [N14_1.cum_list', N14_1.cum_list', h1, h1, N7_1K.cum_checkSide _ _ hr,
    N7_1K.cum_checkSide _ _ hr]
  have he : (canonWord w).atSide s.opp = canonSide w s.opp := by cases s <;> rfl
  rw [he]
  unfold canonSide
  cases h : sepMark w s.opp with
  | none =>
    have hempty : w.sites s.opp \ {0} = ∅ := sepMark_eq_none_iff.1 h
    have hRHS : ((w.atSide s.opp).map fun m => if m.1 = 0 ∨ r < |m.1|⁻¹ then m.2 else 0).sum =
        w.total s.opp := by
      rw [N7_1H.total_eq]
      congr 1
      refine List.map_congr_left fun m hm => ?_
      have hm0 : m.1 = 0 := by
        by_contra hne
        have : m.1 ∈ w.sites s.opp \ {0} := ⟨⟨m.2, hm⟩, hne⟩
        rw [hempty] at this
        exact this
      simp [hm0]
    rw [hRHS, cum_eq_total_of_sepMark_none h le_rfl]
    simp
  | some x =>
    have hx0 : x ≠ 0 := (sepMark_mem h).2
    have hRHS : ((w.atSide s.opp).map fun m => if m.1 = 0 ∨ r < |m.1|⁻¹ then m.2 else 0).sum =
        if r < |x|⁻¹ then w.total s.opp else w.cum s.opp 0 := by
      rw [N7_1H.total_eq, N14_1.cum_list']
      split_ifs with hrx
      · congr 1
        refine List.map_congr_left fun m hm => ?_
        by_cases hm0 : m.1 = 0
        · simp [hm0]
        · have hmx : m.1 = x := eq_of_sepMark hat h ⟨⟨m.2, hm⟩, hm0⟩
          rw [hmx, if_pos (Or.inr hrx)]
      · congr 1
        refine List.map_congr_left fun m hm => ?_
        by_cases hm0 : m.1 = 0
        · simp [hm0]
        · have hmx : m.1 = x := eq_of_sepMark hat h ⟨⟨m.2, hm⟩, hm0⟩
          rw [hmx, if_neg (by simp [hx0, hrx]), if_neg (by
            intro hle; exact hx0 (abs_nonpos_iff.1 hle))]
    rw [hRHS]
    dsimp only
    by_cases hb : w.total s.opp - w.cum s.opp 0 = 0
    · have hbe : w.total s.opp = w.cum s.opp 0 := sub_eq_zero.1 hb
      by_cases hrx : r < |x|⁻¹ <;> simp [hb, hbe, hrx, hx0]
    · by_cases hrx : r < |x|⁻¹ <;> simp [hb, hrx, hx0]

theorem chordal_canonWord {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) (hat : w.atMostOne) :
    chordal k (canonWord w) = chordal k w :=
  N14_1.chordal_eq_of_cum hk (canonWord_ordered hw) hw (fun s _ hr => cum_canonWord hat s hr)

theorem chordal_check_canonWord {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) (hat : w.atMostOne) :
    chordal k (canonWord w).check = chordal k w.check :=
  N14_1.chordal_eq_of_cum hk (N7_1K.ordered_check (canonWord_ordered hw)) (N7_1K.ordered_check hw)
    (fun s _ hr => cum_check_canonWord hat s hr)

/-! ### Holders and positivity of `sideD` and `sideTilt` -/

/-- `SideThin` implies `noRealInterval`. -/
theorem noRealInterval_of_sideThin {s : Side} {c : Curve} (h : N5_3.SideThin s c) :
    noRealInterval c s := by
  unfold noRealInterval
  by_contra hne
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.2 hne
  rw [mem_interior] at hx
  obtain ⟨U, hUsub, hUo, hxU⟩ := hx
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hUo x hxU
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x - ε < x + ε by linarith)
  have hqmem : (q : ℝ) ∈ U := hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith)
  have hqr := hUsub hqmem
  exact h q hqr.2 hqr.1

/-- Almost every curve under `chordal k w` is a `Holder c s w` for `ordinary k` and legal `w`. -/
theorem ae_holder_of_legal {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.legal) (s : Side) :
    ∀ᵐ c ∂chordal k w, Holder c s w := by
  have hfin : (w.sites s \ {0}).Finite := by
    refine ((w.atSide s).map Prod.fst).finite_toSet.subset ?_
    rintro x ⟨⟨b, hm⟩, -⟩
    exact List.mem_map.2 ⟨(x, b), hm, rfl⟩
  have hmiss : ∀ x ∈ w.sites s \ {0}, ∀ᵐ c ∂chordal k w, realPt x ∉ c.trace := by
    intro x hx
    have hray : x ∈ s.ray := by
      obtain ⟨⟨b, hm⟩, hx0⟩ := hx
      cases s with
      | left =>
        have hle := N14_1.left_nonpos hw.1 hm
        show 0 < (-1 : ℝ) * x
        have hlt := lt_of_le_of_ne hle hx0
        linarith
      | right =>
        have hge := N14_1.right_nonneg hw.1 hm
        show 0 < (1 : ℝ) * x
        have hgt := lt_of_le_of_ne hge (Ne.symm hx0)
        linarith
    exact N5_3.ae_ordinary_word_polar hk hw hray
  have hall : ∀ᵐ c ∂chordal k w, ∀ x ∈ w.sites s \ {0}, realPt x ∉ c.trace :=
    (ae_ball_iff hfin.countable).2 hmiss
  filter_upwards [N5_3.ae_ordinary_holder hk hw s, hall] with c hc hm
  exact ⟨hc.1.1, hc.1.2, noRealInterval_of_sideThin hc.2, Set.disjoint_left.2 fun x hx ht => hm x hx ht⟩

/-- `sideD c x` is strictly positive whenever `c` has an incident pocket at `x`. -/
theorem sideD_pos_of_ispec {c : Curve} {x : ℝ} {p : Pocket} (hp : N9_8.ispec c x p) :
    0 < sideD c x := by
  obtain ⟨dp, hdp0, hdp⟩ := N6_6.realInv_hasDerivAt hp.1 hp.2.1
  have hx : x ≠ 0 := by
    have hs := N6_6.ispec_sign hp
    rintro rfl
    simp at hs
  rw [N6_6.sideD_eq hp, N6_6.realInv_at hp, hdp.deriv]
  have habs : |p.side.sign| = 1 := by cases p.side <;> norm_num [Side.sign]
  rw [abs_div, abs_mul, habs, div_one]
  exact mul_pos (abs_pos.2 hx) (abs_pos.2 hdp0)

theorem sideD_pos_of_simple {c : Curve} (hs : c.Simple) (hc : halfChord c) {x : ℝ}
    (hx : realPt x ∉ c.trace) : 0 < sideD c x := by
  obtain ⟨p, hp⟩ := N6_6Pocket.exists_ispec hs hc.1 hc.2.1 hc.2.2 hx
  exact sideD_pos_of_ispec hp

theorem sideTilt_nonneg (k : ℝ) (l : Marks) (c : Curve) : 0 ≤ sideTilt k l c := by
  unfold sideTilt
  refine Finset.prod_nonneg fun i _ => ?_
  dsimp only
  split_ifs
  · exact zero_le_one
  · exact Real.rpow_nonneg (N6_6.sideD_nonneg _ _) _

theorem powers_nonneg (k : ℝ) (w : Word) (c : Curve) : 0 ≤ powers k w c :=
  mul_nonneg (sideTilt_nonneg k w.right c) (sideTilt_nonneg k w.left c)

theorem sideTilt_pos_of {k : ℝ} {l : Marks} {c : Curve}
    (h : ∀ m ∈ l, m.1 ≠ 0 → 0 < sideD c (-(m.1)⁻¹)) : 0 < sideTilt k l c := by
  unfold sideTilt
  refine Finset.prod_pos fun i _ => ?_
  dsimp only
  split_ifs with h0
  · exact zero_lt_one
  · exact Real.rpow_pos_of_pos (h _ (List.get_mem l i) h0) _

/-- `sideTilt` agrees between `w` and `canonWord w` whenever `sideD` is positive at the
unique separated mark (if any). -/
theorem sideTilt_canonSide {k : ℝ} {w : Word} (hat : w.atMostOne) (s : Side) {c : Curve}
    (hpos : ∀ m ∈ w.atSide s, m.1 ≠ 0 → 0 < sideD c (-(m.1)⁻¹)) :
    sideTilt k (w.atSide s) c = sideTilt k (canonSide w s) c := by
  have hprod : ∀ l : Marks, sideTilt k l c =
      (l.map fun m => if m.1 = 0 then (1 : ℝ) else
        sideD c (-(m.1)⁻¹) ^ reversalExponent k (-m.2)).prod := fun l => by
    induction l with
    | nil => simp [sideTilt]
    | cons a t ih =>
      simp only [sideTilt, List.length_cons, Fin.prod_univ_succ, List.get_eq_getElem,
        List.getElem_cons_zero, List.getElem_cons_succ, List.map_cons, List.prod_cons]
      rw [← ih]
      rfl
  rw [hprod, hprod]
  unfold canonSide
  cases h : sepMark w s with
  | none =>
    have hempty : w.sites s \ {0} = ∅ := sepMark_eq_none_iff.1 h
    have h1 : ∀ m ∈ w.atSide s, m.1 = 0 := fun m hm => by
      by_contra hne
      have : m.1 ∈ w.sites s \ {0} := ⟨⟨m.2, hm⟩, hne⟩
      rw [hempty] at this
      exact this
    have hl : (w.atSide s).map (fun m => if m.1 = 0 then (1 : ℝ) else
        sideD c (-(m.1)⁻¹) ^ reversalExponent k (-m.2)) =
        List.replicate (w.atSide s).length (1 : ℝ) := by
      refine List.ext_getElem (by simp) fun i hi _ => ?_
      have hi' : i < (w.atSide s).length := by simpa using hi
      simp [h1 _ (List.getElem_mem hi')]
    rw [hl, List.prod_replicate, one_pow]
    simp
  | some x =>
    have hx0 : x ≠ 0 := (sepMark_mem h).2
    obtain ⟨⟨b0, hm0⟩, -⟩ := sepMark_mem h
    have hDpos : 0 < sideD c (-x⁻¹) := hpos (x, b0) hm0 hx0
    have hexp : ∀ l : Marks, (∀ m ∈ l, m.1 = 0 ∨ m.1 = x) →
        (l.map fun m => if m.1 = 0 then (1 : ℝ) else
          sideD c (-(m.1)⁻¹) ^ reversalExponent k (-m.2)).prod =
        sideD c (-x⁻¹) ^ reversalExponent k (-(l.map fun m => if m.1 = 0 then 0 else m.2).sum) := by
      intro l hl
      induction l with
      | nil => simp [reversalExponent]
      | cons a t ih =>
        have ha := hl a List.mem_cons_self
        have ht := ih fun m hm => hl m (List.mem_cons_of_mem a hm)
        simp only [List.map_cons, List.prod_cons, List.sum_cons]
        rw [ht]
        rcases ha with ha0 | hax
        · simp [ha0]
        · rw [if_neg (hax.symm ▸ hx0), if_neg (hax.symm ▸ hx0), hax,
            ← Real.rpow_add hDpos]
          congr 1
          unfold reversalExponent
          ring
    have hmem : ∀ m ∈ w.atSide s, m.1 = 0 ∨ m.1 = x := fun m hm => by
      by_cases h0 : m.1 = 0
      · exact Or.inl h0
      · exact Or.inr (eq_of_sepMark hat h ⟨⟨m.2, hm⟩, h0⟩)
    rw [hexp (w.atSide s) hmem]
    have hsum : ((w.atSide s).map fun m => if m.1 = 0 then (0 : ℝ) else m.2).sum =
        w.total s - w.cum s 0 := by
      rw [N7_1H.total_eq, N14_1.cum_list']
      have hadd : ∀ l : Marks,
          (l.map fun m => if m.1 = 0 then (0 : ℝ) else m.2).sum +
          (l.map fun m => if |m.1| ≤ 0 then m.2 else 0).sum =
          (l.map Prod.snd).sum := fun l => by
        induction l with
        | nil => simp
        | cons a t ih =>
          simp only [List.map_cons, List.sum_cons, abs_nonpos_iff] at ih ⊢
          split_ifs <;> linarith
      linarith [hadd (w.atSide s)]
    rw [hsum]
    dsimp only
    split_ifs with hb
    · simp [hb, reversalExponent]
    · simp [hx0]

/-- Almost every curve under `chordal k w.check` has strictly positive `sideD` at every
reversed nonzero mark of `w`. -/
theorem ae_sideD_pos_check {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.legal) (s : Side) :
    ∀ᵐ c ∂chordal k w.check, ∀ m ∈ w.atSide s, m.1 ≠ 0 → 0 < sideD c (-(m.1)⁻¹) := by
  have hleg := N7_1K.legal_check hw
  have hmiss : ∀ m ∈ w.atSide s, m.1 ≠ 0 → ∀ᵐ c ∂chordal k w.check, realPt (-(m.1)⁻¹) ∉ c.trace := by
    intro m hm hm0
    have hray : -(m.1)⁻¹ ∈ s.opp.ray := by
      cases s with
      | left =>
        have hle := N14_1.left_nonpos hw.1 hm
        have hlt := lt_of_le_of_ne hle hm0
        show 0 < (1 : ℝ) * (-(m.1)⁻¹)
        rw [one_mul, neg_pos, inv_lt_zero]
        exact hlt
      | right =>
        have hge := N14_1.right_nonneg hw.1 hm
        have hgt := lt_of_le_of_ne hge (Ne.symm hm0)
        show 0 < (-1 : ℝ) * (-(m.1)⁻¹)
        rw [neg_one_mul, neg_neg, inv_pos]
        exact hgt
    exact N5_3.ae_ordinary_word_polar hk hleg hray
  have hall : ∀ᵐ c ∂chordal k w.check, ∀ m ∈ w.atSide s, m.1 ≠ 0 → realPt (-(m.1)⁻¹) ∉ c.trace := by
    have h1 : ∀ᵐ c ∂chordal k w.check, ∀ m ∈ ((w.atSide s).toFinset : Set (ℝ × ℝ)), m.1 ≠ 0 →
        realPt (-(m.1)⁻¹) ∉ c.trace := by
      rw [ae_ball_iff (Finset.countable_toSet _)]
      intro m hm
      by_cases hm0 : m.1 = 0
      · exact ae_of_all _ fun _ h => absurd hm0 h
      · exact (hmiss m (List.mem_toFinset.1 (Finset.mem_coe.1 hm)) hm0).mono fun _ h _ => h
    exact h1.mono fun c hc m hm => hc m (Finset.mem_coe.2 (List.mem_toFinset.2 hm))
  filter_upwards [N5_3.ae_ordinary_holder hk hleg .right, hall] with c hc hms m hm hm0
  exact sideD_pos_of_simple hc.1.1 hc.1.2 (hms m hm hm0)

theorem ae_sideTilt_pos_check {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.legal) (s : Side) :
    ∀ᵐ c ∂chordal k w.check, 0 < sideTilt k (w.atSide s) c :=
  (ae_sideD_pos_check hk hw s).mono fun _ h => sideTilt_pos_of h

theorem ae_powers_pos_check {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.legal) :
    ∀ᵐ c ∂chordal k w.check, 0 < powers k w c := by
  filter_upwards [ae_sideTilt_pos_check hk hw .right, ae_sideTilt_pos_check hk hw .left] with c hr hl
  exact mul_pos hr hl

/-- Almost every curve under `reverseLaw (chordal k w)` is a simple half-chord missing
the reversed marks of `w`, hence has strictly positive `sideD` and `sideTilt`. -/
theorem ae_reverseLaw_simple_miss {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.legal) (s : Side) :
    ∀ᵐ c ∂reverseLaw (chordal k w),
      c.Simple ∧ halfChord c ∧ noRealInterval c s.opp ∧
      ∀ m ∈ w.atSide s, m.1 ≠ 0 → realPt (-(m.1)⁻¹) ∉ c.trace := by
  have hm := N17_2Rev.measurable_changeEnds
  have h1 := ae_holder_of_legal hk hw s
  have hrev_inv : ∀ c : Curve, changeEnds (changeEnds c) = c := fun c => by
    unfold changeEnds
    rw [N17_2Rev.rev_eq (c := c), N17_2Chart.map_ofRaw isCompact_univ (fun _ => mem_univ _)
      N17_2Rev.continuous_exchange.continuousOn,
      N17_2Rev.rev_ofRaw, N17_2Chart.map_ofRaw isCompact_univ (fun _ => mem_univ _)
      N17_2Rev.continuous_exchange.continuousOn]
    have hcomp : N17_2Chart.comp exchange
        (N17_2Rev.revRaw (N17_2Chart.comp exchange (N17_2Rev.revRaw c.rep)
          N17_2Rev.continuous_exchange.continuousOn (fun _ => mem_univ _)))
        N17_2Rev.continuous_exchange.continuousOn (fun _ => mem_univ _) = c.rep := by
      ext u
      simp only [N17_2Chart.comp, N17_2Rev.revRaw, ContinuousMap.coe_mk, ContinuousMap.comp_apply,
        Function.comp_apply, unitInterval.symm_symm, N3_2.exchange_exchange]
    rw [hcomp, N17_2Chart.ofRaw_rep]
  have hev : ∀ᵐ c ∂reverseLaw (chordal k w), Holder (changeEnds c) s w := by
    unfold reverseLaw
    exact N1_1.ae_map_invol hm hrev_inv (h1.mono fun c hc => by rwa [hrev_inv])
  filter_upwards [hev] with c hc
  set c0 := changeEnds c with hc0
  have hc_eq : c = changeEnds c0 := (hrev_inv c).symm
  have hsimp : c.Simple := hc_eq ▸ N6_6Pocket.simple_changeEnds hc.1
  have hchord : halfChord c := by
    rw [hc_eq]
    refine ⟨?_, ?_, N17_2Ends.trace_changeEnds_subset hc.2.1.2.2⟩
    · rw [N17_2Ends.start_changeEnds, hc.2.1.2.1, N17_2Ends.exchange_pole]
    · rw [N17_2Ends.finish_changeEnds, hc.2.1.1, N17_2Ends.exchange_pt_zero]
  have hmiss : ∀ m ∈ w.atSide s, m.1 ≠ 0 → realPt (-(m.1)⁻¹) ∉ c.trace := by
    intro m hm0 hne hmem
    rw [hc_eq, N6_6Pocket.trace_changeEnds] at hmem
    obtain ⟨z, hz, hze⟩ := hmem
    have hz' : z = realPt m.1 := by
      have := congrArg exchange hze
      rw [N3_2.exchange_exchange] at this
      rw [this]
      unfold realPt
      rw [N6_3.exchange_pt (by exact_mod_cast neg_ne_zero.2 (inv_ne_zero hne))]
      congr 1
      push_cast
      simp
    rw [hz'] at hz
    exact Set.disjoint_left.1 hc.2.2.2 ⟨⟨m.2, hm0⟩, hne⟩ hz
  have hno : noRealInterval c s.opp := by
    unfold noRealInterval
    by_contra hne
    obtain ⟨y, hy⟩ := Set.nonempty_iff_ne_empty.2 hne
    rw [mem_interior] at hy
    obtain ⟨U, hUsub, hUo, hyU⟩ := hy
    have hyray : y ∈ s.opp.ray := (hUsub hyU).2
    have hy0 : y ≠ 0 := by
      rintro rfl
      have : (0 : ℝ) < s.opp.sign * 0 := hyray
      simp at this
    set f : ℝ → ℝ := fun t => -t⁻¹
    have hfcont : ContinuousAt f (-y⁻¹) := by
      refine ContinuousAt.neg (ContinuousAt.inv₀ continuousAt_id ?_)
      exact neg_ne_zero.2 (inv_ne_zero hy0)
    have hfy : f (-y⁻¹) = y := by simp [f]
    have hpre : f ⁻¹' U ∈ 𝓝 (-y⁻¹) := hfcont (hUo.mem_nhds (hfy.symm ▸ hyU))
    obtain ⟨V, hVsub, hVo, hVmem⟩ := mem_nhds_iff.1 hpre
    have hVray : V ∩ s.ray ⊆ c0.realTrace ∩ s.ray := by
      rintro t ⟨htV, htray⟩
      have ht0 : t ≠ 0 := by
        rintro rfl
        have : (0 : ℝ) < s.sign * 0 := htray
        simp at this
      have hft : realPt (f t) ∈ (changeEnds c0).trace := by
        have h := (hUsub (hVsub htV)).1
        rw [hc_eq] at h
        exact h
      refine ⟨?_, htray⟩
      change realPt t ∈ c0.trace
      rw [N6_6Pocket.trace_changeEnds] at hft
      obtain ⟨z, hz, hze⟩ := hft
      have hzt : z = realPt t := by
        have := congrArg exchange hze
        rw [N3_2.exchange_exchange] at this
        rw [this]
        unfold realPt
        rw [N6_3.exchange_pt (by exact_mod_cast neg_ne_zero.2 (inv_ne_zero ht0))]
        congr 1
        push_cast
        simp [f]
      rwa [← hzt]
    have hray_open : IsOpen s.ray := by
      cases s <;> [exact isOpen_lt continuous_const (continuous_const.mul continuous_id);
        exact isOpen_lt continuous_const (continuous_const.mul continuous_id)]
    have hmem_ray : -y⁻¹ ∈ s.ray := by
      cases s with
      | left =>
        have : (0 : ℝ) < (1 : ℝ) * y := hyray
        show 0 < (-1 : ℝ) * (-y⁻¹)
        rw [neg_one_mul, neg_neg, inv_pos]
        linarith
      | right =>
        have : (0 : ℝ) < (-1 : ℝ) * y := hyray
        show 0 < (1 : ℝ) * (-y⁻¹)
        rw [one_mul, neg_pos, inv_lt_zero]
        linarith
    have hint := interior_maximal hVray (hVo.inter hray_open) ⟨hVmem, hmem_ray⟩
    rw [show interior (c0.realTrace ∩ s.ray) = ∅ from hc.2.2.1] at hint
    exact hint
  exact ⟨hsimp, hchord, hno, hmiss⟩

theorem ae_powers_congr_canonWord {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.legal)
    (hat : w.atMostOne) :
    powers k w =ᵐ[chordal k w.check] powers k (canonWord w) := by
  filter_upwards [ae_sideD_pos_check hk hw .right, ae_sideD_pos_check hk hw .left] with c hr hl
  unfold powers
  change sideTilt k (w.atSide .right) c * sideTilt k (w.atSide .left) c =
    sideTilt k (canonSide w .right) c * sideTilt k (canonSide w .left) c
  rw [sideTilt_canonSide hat .right hr, sideTilt_canonSide hat .left hl]

/-! ### Closure properties of `IsTilt` -/

theorem isTilt_congr_ae {X : Type} [MeasurableSpace X] {ν μ : Measure X} {f g : X → ℝ}
    (h : IsTilt ν μ f) (heq : f =ᵐ[μ] g) : IsTilt ν μ g := by
  obtain ⟨hfI, hf0, hfpos, hν⟩ := h
  refine ⟨hfI.congr heq, hf0.congr (heq.mono fun x hx => by rw [hx]),
    by rwa [← integral_congr_ae heq], ?_⟩
  rw [hν]
  unfold normalize weight
  have hwd : μ.withDensity (fun x => ENNReal.ofReal (f x)) =
      μ.withDensity (fun x => ENNReal.ofReal (g x)) :=
    withDensity_congr_ae (heq.mono fun x hx => congrArg ENNReal.ofReal hx)
  rw [hwd]

theorem isTilt_const_mul {X : Type} [MeasurableSpace X] {ν μ : Measure X} {f : X → ℝ}
    {c : ℝ} (hc : 0 < c) (h : IsTilt ν μ f) : IsTilt ν μ (fun x => c * f x) := by
  obtain ⟨hfI, hf0, hfpos, hν⟩ := h
  have hI : Integrable (fun x => c * f x) μ := hfI.const_mul c
  have h0 : ∀ᵐ x ∂μ, 0 ≤ c * f x := hf0.mono fun x hx => mul_nonneg hc.le hx
  have hpos : 0 < ∫ x, c * f x ∂μ := by rw [integral_const_mul]; exact mul_pos hc hfpos
  refine ⟨hI, h0, hpos, ?_⟩
  rw [hν]
  unfold normalize weight
  have hwd' : μ.withDensity (fun x => ENNReal.ofReal (c * f x)) =
      ENNReal.ofReal c • μ.withDensity (fun x => ENNReal.ofReal (f x)) := by
    ext s hs
    rw [withDensity_apply _ hs, Measure.smul_apply, smul_eq_mul, withDensity_apply _ hs]
    have hmul : ∀ x, ENNReal.ofReal (c * f x) = ENNReal.ofReal c * ENNReal.ofReal (f x) :=
      fun x => ENNReal.ofReal_mul hc.le
    simp_rw [hmul]
    exact lintegral_const_mul'' (ENNReal.ofReal c)
      (ENNReal.measurable_ofReal.comp_aemeasurable hfI.aemeasurable.restrict)
  rw [hwd', Measure.smul_apply, smul_eq_mul, ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.2 hc).ne')
    (Or.inl ENNReal.ofReal_ne_top), smul_smul, mul_right_comm,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hc).ne' ENNReal.ofReal_ne_top, one_mul]

theorem isTilt_one_of_eq {X : Type} [MeasurableSpace X] {ν μ : Measure X} [IsProbabilityMeasure μ]
    (h : ν = μ) : IsTilt ν μ (fun _ => 1) := by
  refine ⟨integrable_const 1, ae_of_all _ fun _ => zero_le_one, by simp, ?_⟩
  rw [h]
  unfold normalize weight
  simp

theorem reversalByPowers_of_canonWord {k : ℝ} (hk : flowing k) {w : Word} (hw : w.legal)
    (hat : w.atMostOne) (h : ReversalByPowers k (canonWord w)) : ReversalByPowers k w := by
  unfold ReversalByPowers at h ⊢
  rw [chordal_canonWord hk.1 hw.1 hat, chordal_check_canonWord hk.1 hw.1 hat] at h
  exact isTilt_congr_ae h (ae_powers_congr_canonWord ⟨hk.1, hk.2.le⟩ hw hat).symm

/-- Direct reversal of an adjacent word (no nonzero marks) from `AdjacentReversal` (node 3.2). -/
theorem reverseLaw_adjLaw {k a b : ℝ} (h32 : AdjacentReversal k a b) :
    reverseLaw (adjLaw k a b) = adjLaw k b a := by
  unfold reverseLaw changeEnds
  have h1 : (adjLaw k a b).map (fun c => c.rev.map exchange) =
      inChart exchange (backwards (adjLaw k a b)) := by
    unfold inChart backwards
    rw [Measure.map_map (N17_2Chart.continuous_mapCurve N17_2Rev.continuous_exchange).measurable
      N17_2Rev.continuous_rev.measurable]
    rfl
  rw [h1, h32.1]
  unfold inChart
  rw [Measure.map_map (N17_2Chart.continuous_mapCurve N17_2Rev.continuous_exchange).measurable
    (N17_2Chart.continuous_mapCurve N17_2Rev.continuous_exchange).measurable]
  have hcomp : ((fun c : Curve => c.map exchange) ∘ fun c : Curve => c.map exchange) = id := by
    funext c
    simp only [Function.comp_apply, id_eq]
    rw [N61_1.map_comp_curve N17_2Rev.continuous_exchange N17_2Rev.continuous_exchange]
    have he : exchange ∘ exchange = id := funext N3_2.exchange_exchange
    rw [he, N61_1.map_id_curve]
  rw [hcomp, Measure.map_id]

end IGBlueprint.Lib.N6_5

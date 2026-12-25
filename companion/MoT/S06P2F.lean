import MoT.S06P2D
import MoT.S06P2E

/-!
# P2, part F: the area observations on a good path
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S06P2

open Anc6 Sk06

/-! ## The points of a locally finite set in their order -/

section Nth

variable {A : Set ℝ≥0}

theorem nth_succ (k : ℕ) : nthTime A (k + 1) = inf {t ∈ A | nthTime A k < t} := rfl

theorem inf_mem {B : Set ℝ≥0} (hB : ∀ T : ℝ≥0, {a ∈ B | a < T}.Finite) (h : inf B ≠ ⊤) : ∃ m ∈ B, inf B = m := by
  obtain ⟨b, hb⟩ := inf_ne_top.1 h
  have hf : {a ∈ B | a < b + 1}.Finite := hB _
  obtain ⟨m, hm, hm'⟩ := hf.exists_minimal ⟨b, hb, lt_add_one b⟩
  refine ⟨m, hm.1, inf_eq hm.1 fun a ha => ?_⟩
  by_contra hn
  exact hn (hm' ⟨ha, (not_le.1 hn).trans hm.2⟩ (not_le.1 hn).le)

theorem nth_mem (hA : ∀ T : ℝ≥0, {a ∈ A | a < T}.Finite) {k : ℕ} (h : nthTime A k ≠ ⊤) : ∃ m ∈ A, nthTime A k = m := by
  cases k with
  | zero => exact inf_mem hA h
  | succ k =>
    obtain ⟨m, hm, hm'⟩ := inf_mem (B := {t ∈ A | nthTime A k < t}) (fun T => (hA T).subset fun a ha => ⟨ha.1.1, ha.2⟩) h
    exact ⟨m, hm.1, hm'⟩

theorem nth_lt_succ (hA : ∀ T : ℝ≥0, {a ∈ A | a < T}.Finite) {k : ℕ} (h : nthTime A k ≠ ⊤) : nthTime A k < nthTime A (k + 1) := by
  by_cases h' : nthTime A (k + 1) = ⊤
  · rw [h']; exact lt_top_iff_ne_top.2 h
  · obtain ⟨m, hm, hm'⟩ := inf_mem (B := {t ∈ A | nthTime A k < t}) (fun T => (hA T).subset fun a ha => ⟨ha.1.1, ha.2⟩) h'
    rw [nth_succ, hm']; exact hm.2

theorem nth_mono (hA : ∀ T : ℝ≥0, {a ∈ A | a < T}.Finite) : Monotone (nthTime A) := monotone_nat_of_le_succ fun k => by
  by_cases h : nthTime A k = ⊤
  · rw [nth_succ, h]
    have e : {t ∈ A | (⊤ : WithTop ℝ≥0) < t} = ∅ := eq_empty_of_forall_notMem fun t ht => not_top_lt ht.2
    rw [e, inf_empty]
  · exact (nth_lt_succ hA h).le

theorem nth_lt (hA : ∀ T : ℝ≥0, {a ∈ A | a < T}.Finite) {k l : ℕ} (hkl : k < l) (h : nthTime A k ≠ ⊤) : nthTime A k < nthTime A l :=
  (nth_lt_succ hA h).trans_le (nth_mono hA hkl)

theorem nth_inj (hA : ∀ T : ℝ≥0, {a ∈ A | a < T}.Finite) {k l : ℕ} (h : nthTime A k ≠ ⊤) (e : nthTime A k = nthTime A l) : k = l := by
  rcases lt_trichotomy k l with h1 | h1 | h1
  · exact absurd e (nth_lt hA h1 h).ne
  · exact h1
  · exact absurd e (nth_lt hA h1 (e ▸ h)).ne'

theorem nth_finite (hA : ∀ T : ℝ≥0, {a ∈ A | a < T}.Finite) (T : ℝ≥0) : {k | nthTime A k < T}.Finite := by
  refine Set.Finite.of_injOn (f := fun k => (nthTime A k).untopD 0) (t := {a ∈ A | a < T}) ?_ ?_ (hA T)
  · intro k hk
    replace hk : nthTime A k < T := hk
    obtain ⟨m, hm, hm'⟩ := nth_mem hA hk.ne_top
    show (nthTime A k).untopD 0 ∈ _
    rw [hm'] at hk ⊢
    exact ⟨hm, WithTop.coe_lt_coe.1 hk⟩
  · intro k hk l hl e
    replace hk : nthTime A k < T := hk
    replace hl : nthTime A l < T := hl
    obtain ⟨m, hm, hm'⟩ := nth_mem hA hk.ne_top
    obtain ⟨m', -, hm''⟩ := nth_mem hA hl.ne_top
    refine nth_inj hA hk.ne_top ?_
    simp only [hm', hm'', WithTop.untopD_coe] at e ⊢
    exact congrArg _ e

theorem exists_nth (hA : ∀ T : ℝ≥0, {a ∈ A | a < T}.Finite) {a : ℝ≥0} (ha : a ∈ A) : ∃ k, nthTime A k = a := by
  by_contra! hn
  have h : ∀ k, nthTime A k < a := fun k => by
    induction k with
    | zero => exact lt_of_le_of_ne (inf_le ha) (hn 0)
    | succ k ih => exact lt_of_le_of_ne (inf_le ⟨ha, ih⟩) (hn _)
  exact infinite_univ ((nth_finite hA a).subset fun k _ => h k)

end Nth

/-! ## Observations through rational times -/

/-- `chain B T k n`: there are `k + 1` rational times with the property `B`, the last one with index `n`, increasing, and `T` fails between successive ones. -/
def chain (B : ℕ → Prop) (T : ℕ → ℕ → Prop) : ℕ → ℕ → Prop
  | 0, n => B n
  | k + 1, n => B n ∧ ∃ m, rt m < rt n ∧ chain B T k m ∧ ¬ T m n

theorem chain_last {B : ℕ → Prop} {T : ℕ → ℕ → Prop} : ∀ {k n : ℕ}, chain B T k n → B n
  | 0, _, h => h
  | _ + 1, _, h => h.1

variable {γ : ℝ} {Ω : Type} {D : ℝ≥0 → Ω → ℝ} {S : ℕ → Ω → ℝ≥0} {H : ℝ≥0 → Ω → Fld quantumStrip} {pos : ℝ≥0 → Ω → ℝ} {ω : Ω}

variable (γ D S H ω) in
/-- "positive separation and left area `> ε`" at a rational time. -/
def Big (ε : ℝ) (n : ℕ) : Prop := S 0 ω ≤ rt n ∧ 0 < D (rt n) ω ∧ ENNReal.ofReal ε < leftArea H γ (rt n) ω

namespace Path

variable (p : Path γ D S H pos ω)
include p

theorem big_after {ε : ℝ} {c t : ℝ≥0} (hc : c ∈ obsSet D S H γ ε ω) (h : c < t) :
    ∃ n, c < rt n ∧ rt n < t ∧ Big γ D S H ω ε n ∧ Together D S ω c (rt n) := by
  obtain ⟨g, hg⟩ := p.exists_gap hc.1 hc.2.1
  obtain ⟨n, h1, h2⟩ := exists_rt (lt_min h hg.2)
  have hn : rt n ∈ Ioo g.1.1 g.1.2 := ⟨hg.1.trans h1, h2.trans_le (min_le_right _ _)⟩
  exact ⟨n, h1, h2.trans_le (min_le_left _ _), ⟨(p.gap_pos g hn).1, (p.gap_pos g hn).2, hc.2.2 ▸ p.left_lt g hg hn h1⟩, p.together g hg hn⟩

theorem cross_before {ε : ℝ} (hε : 0 < ε) {n : ℕ} (h : Big γ D S H ω ε n) :
    ∃ c ∈ obsSet D S H γ ε ω, c < rt n ∧ Together D S ω c (rt n) := by
  obtain ⟨g, hg⟩ := p.exists_gap h.1 h.2.1
  obtain ⟨c, h1, h2, h3⟩ := p.exists_cross g hg (ENNReal.ofReal_pos.2 hε) h.2.2
  exact ⟨c, ⟨(p.gap_pos g h1).1, (p.gap_pos g h1).2, h3⟩, h2, p.together g h1 hg⟩

theorem obs_lt {ε : ℝ} (hε : 0 < ε) (k : ℕ) (t : ℝ≥0) :
    obs D S H γ ε k ω < t ↔ ∃ n, rt n < t ∧ chain (Big γ D S H ω ε) (fun m n => Together D S ω (rt m) (rt n)) k n := by
  induction k generalizing t with
  | zero =>
    refine inf_lt.trans ⟨?_, ?_⟩
    · rintro ⟨c, hc, hct⟩
      obtain ⟨n, -, h2, h3, -⟩ := p.big_after hc (WithTop.coe_lt_coe.1 hct)
      exact ⟨n, h2, h3⟩
    · rintro ⟨n, hn, hB⟩
      obtain ⟨c, hc, h1, -⟩ := p.cross_before hε hB
      exact ⟨c, hc, WithTop.coe_lt_coe.2 (h1.trans hn)⟩
  | succ k ih =>
    refine inf_lt.trans ⟨?_, ?_⟩
    · rintro ⟨c, ⟨hc, hkc⟩, hct⟩
      obtain ⟨m, hm, hm'⟩ := (ih c).1 hkc
      obtain ⟨n, h1, h2, h3, h4⟩ := p.big_after hc (WithTop.coe_lt_coe.1 hct)
      refine ⟨n, h2, h3, m, hm.trans h1, hm', fun h5 => ?_⟩
      obtain ⟨g, hg⟩ := p.exists_gap hc.1 hc.2.1
      have h6 := mem_gap g (mem_gap g hg h4) (tg_symm h5)
      exact ((p.left_lt g h6 hg hm).trans_eq hc.2.2).not_gt (chain_last hm').2.2
    · rintro ⟨n, hn, hB, m, hmn, hm, hT⟩
      obtain ⟨c, hc, h1, h2⟩ := p.cross_before hε hB
      obtain ⟨g, hg⟩ := p.exists_gap hc.1 hc.2.1
      have h3 := (p.le_left g (mem_gap g hg h2) hmn.le hT).trans_lt hg.1
      exact ⟨c, ⟨hc, (ih c).2 ⟨m, h3, hm⟩⟩, WithTop.coe_lt_coe.2 (h1.trans hn)⟩

/-! ## What the observations are -/

theorem obs_unique {ε : ℝ} (g : Gap D S ω) {c c' : ℝ≥0} (hc : c ∈ obsSet D S H γ ε ω) (hc' : c' ∈ obsSet D S H γ ε ω)
    (h : c ∈ Ioo g.1.1 g.1.2) (h' : c' ∈ Ioo g.1.1 g.1.2) : c = c' := by
  rcases lt_trichotomy c c' with h1 | h1 | h1
  · exact absurd (hc.2.2.trans hc'.2.2.symm) (p.left_lt g h h' h1).ne
  · exact h1
  · exact absurd (hc'.2.2.trans hc.2.2.symm) (p.left_lt g h' h h1).ne

theorem obsSet_block {ε : ℝ} (hε : 0 < ε) (j : ℕ) : {c ∈ obsSet D S H γ ε ω | c < S j ω}.Finite := by
  have hf := ENNReal.finite_const_le_of_tsum_ne_top (p.finite j).ne (ENNReal.ofReal_pos.2 hε).ne'
  refine (hf.biUnion (t := fun g => {c ∈ obsSet D S H γ ε ω | c ∈ Ioo g.1.1 g.1.2}) fun g _ =>
    Set.Subsingleton.finite fun c hc c' hc' => p.obs_unique g hc.1 hc'.1 hc.2 hc'.2).subset fun c hc => ?_
  obtain ⟨g, hg⟩ := p.exists_gap hc.1.1 hc.1.2.1
  refine mem_biUnion (x := g) ?_ ⟨hc.1, hg⟩
  show ENNReal.ofReal ε ≤ if g.1.2 ≤ S j ω then g.area γ H else 0
  rw [ite_eq_left (p.gap_end g hg hc.2), ← hc.1.2.2]
  exact p.left_le g hg

theorem obsSet_finite {ε : ℝ} (hε : 0 < ε) (T : ℝ≥0) : {c ∈ obsSet D S H γ ε ω | c < T}.Finite := by
  obtain ⟨j, hj⟩ := p.exhaust T
  exact (p.obsSet_block hε j).subset fun c hc => ⟨hc.1, hc.2.trans_le hj⟩

theorem obs_spec {ε : ℝ} (hε : 0 < ε) :
    (∀ i, obs D S H γ ε i ω ≠ ⊤ →
        ω ∈ Legal D S (obs D S H γ ε i) ∧ leftArea H γ (tm (obs D S H γ ε i) ω) ω = ENNReal.ofReal ε ∧
        obs D S H γ ε i ω < obs D S H γ ε (i + 1) ω) ∧
      (∀ j, {i | obs D S H γ ε i ω < S j ω}.Finite) ∧
      (∀ g : Gap D S ω, ENNReal.ofReal ε < g.area γ H → ∃! i, ∃ t ∈ Ioo g.1.1 g.1.2, obs D S H γ ε i ω = t) ∧
      ∀ (g : Gap D S ω) (i : ℕ), ∀ t ∈ Ioo g.1.1 g.1.2, obs D S H γ ε i ω = t → ENNReal.ofReal ε < g.area γ H := by
  have hA := p.obsSet_finite hε
  have hmem : ∀ {i : ℕ} {t : ℝ≥0}, obs D S H γ ε i ω = t → t ∈ obsSet D S H γ ε ω := fun {i t} h => by
    obtain ⟨m, hm, hm'⟩ := nth_mem hA (k := i) (show obs D S H γ ε i ω ≠ ⊤ by rw [h]; exact WithTop.coe_ne_top)
    have : (t : WithTop ℝ≥0) = m := h.symm.trans hm'
    rwa [WithTop.coe_inj.1 this]
  refine ⟨fun i hi => ?_, fun j => nth_finite hA _, fun g hg => ?_, fun g i t ht h => ?_⟩
  · have h := hmem (coe_tm hi).symm
    exact ⟨⟨hi, h.1, h.2.1⟩, h.2.2, nth_lt_succ hA hi⟩
  · obtain ⟨t, ht, ht'⟩ := p.exists_big g hg
    obtain ⟨c, h1, -, h3⟩ := p.exists_cross g ht (ENNReal.ofReal_pos.2 hε) ht'
    have hc : c ∈ obsSet D S H γ ε ω := ⟨(p.gap_pos g h1).1, (p.gap_pos g h1).2, h3⟩
    obtain ⟨i, hi⟩ := exists_nth hA hc
    refine ⟨i, ⟨c, h1, hi⟩, ?_⟩
    rintro i' ⟨c', h1', hi'⟩
    have e := p.obs_unique g hc (hmem hi') h1 h1'
    have h4 : nthTime (obsSet D S H γ ε ω) i' ≠ ⊤ := by
      rw [show nthTime (obsSet D S H γ ε ω) i' = c' from hi']; exact WithTop.coe_ne_top
    exact nth_inj hA h4 (Eq.trans hi' (by rw [hi, e]))
  · obtain ⟨t', h1, h2⟩ := exists_between ht.2
    have ht' : t' ∈ Ioo g.1.1 g.1.2 := ⟨ht.1.trans h1, h2⟩
    exact ((hmem h).2.2.symm.trans_lt (p.left_lt g ht ht' h1)).trans_le (p.left_le g ht')

end Path

end MoT.S06P2

import IGBlueprint.Lib.N76_1FinTransport
import LQGMetric.Papers.CONF.S3D112M2
import MoT.S06P6Def
import MoT.S06P2F

/-!
# P7, part A: one path; the entrance times of a level and the area observations before them (text 09-marks 188 to 218)

`t` is a legal cut. It is a *try* for the `k`-th entry if its radial coordinate is below `r`, it comes before the `k`-th entrance time, and the gaps
of the entries `0, …, k - 1` have ended by the time `t`. The try succeeds if and only if the `k`-th entry lies in the gap of `t`, after `t`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S06P7

open Anc6 Sk06 S06P2 S06P6

variable {γ : ℝ} {Ω : Type} {D : ℝ≥0 → Ω → ℝ} {S : ℕ → Ω → ℝ≥0} {H : ℝ≥0 → Ω → Fld quantumStrip} {pos : ℝ≥0 → Ω → ℝ} {ω : Ω}
  {r : ℝ} {k : ℕ}

variable (D S H ω r) in
/-- The conclusion of `S06P5.n6_P7a` for one path and one level. -/
structure Entries : Prop where
  fin : ∀ j, (entSet D S H r ω ∩ Iic (S j ω)).Finite
  gap : ∀ t ∈ entSet D S H r ω, ∃ g : Gap D S ω, t ∈ Ioo g.1.1 g.1.2
  one : ∀ g : Gap D S ω, (∃ x, r ≤ mode 0 (H g.mid ω) x) → ∃! t, t ∈ Ioo g.1.1 g.1.2 ∧ t ∈ entSet D S H r ω

variable (D S H ω r k) in
/-- `t` is a try for the `k`-th entry. -/
def Try (t : ℝ≥0) : Prop :=
  (S 0 ω ≤ t ∧ 0 < D t ω) ∧ a0 H t ω < r ∧ (t : WithTop ℝ≥0) < ent D S H r k ω ∧
    ∀ j < k, ent D S H r j ω ≤ t ∧ ¬ Together D S ω (tm (ent D S H r j) ω) t

variable (D S H ω r k) in
/-- `t` comes before the `k`-th entry, in its gap. -/
def Before (t : ℝ≥0) : Prop :=
  ent D S H r k ω ≠ ⊤ ∧ (t : WithTop ℝ≥0) < ent D S H r k ω ∧ Together D S ω t (tm (ent D S H r k) ω)

theorem ent_unique {g : Gap D S ω} (p : Path γ D S H pos ω) {e e' : ℝ≥0} (h : e ∈ entSet D S H r ω) (h' : e' ∈ entSet D S H r ω)
    (hg : e ∈ Ioo g.1.1 g.1.2) (hg' : e' ∈ Ioo g.1.1 g.1.2) : e = e' := by
  rcases lt_trichotomy e e' with h1 | h1 | h1
  · exact absurd h.2.2.1 (h'.2.2.2 e h1 (p.together g hg hg')).ne
  · exact h1
  · exact absurd h'.2.2.1 (h.2.2.2 e' h1 (p.together g hg' hg)).ne

namespace Entries

variable (p : Path γ D S H pos ω) (q : Entries D S H ω r)
include p q

theorem finite (T : ℝ≥0) : {a ∈ entSet D S H r ω | a < T}.Finite := by
  obtain ⟨j, hj⟩ := p.exhaust T
  exact (q.fin j).subset fun a ha => ⟨ha.1, ha.2.le.trans hj⟩

theorem mem (h : ent D S H r k ω ≠ ⊤) : tm (ent D S H r k) ω ∈ entSet D S H r ω := by
  obtain ⟨m, hm, hm'⟩ := nth_mem (q.finite p) (k := k) h
  rwa [tm_eq (σ := ent D S H r k) hm']

/-- In a gap in which the level is reached at the time `s` there is an entry, not after `s`. -/
theorem reach (g : Gap D S ω) {s : ℝ≥0} (hs : s ∈ Ioo g.1.1 g.1.2) (h : r ≤ a0 H s ω) :
    ∃ e ∈ Ioo g.1.1 g.1.2, e ∈ entSet D S H r ω ∧ e ≤ s := by
  obtain ⟨e, ⟨he, he'⟩, -⟩ := q.one g ⟨_, by rw [← p.a0_eq (p.together g (mid_mem g) hs)]; exact h⟩
  refine ⟨e, he, he', ?_⟩
  by_contra hn
  exact (he'.2.2.2 s (not_le.1 hn) (p.together g hs he)).not_ge h

/-- A try which succeeds is before the `k`-th entry. -/
theorem before {t : ℝ≥0} (h : Try D S H ω r k t) (hs : HitsR r (H t ω)) : Before D S H ω r k t := by
  obtain ⟨g, hg⟩ := p.exists_gap h.1.1 h.1.2
  obtain ⟨x, hx, hx'⟩ := hs
  obtain ⟨c, hc, hc'⟩ : pos t ω + x ∈ (fun t => pos t ω) '' Ioo g.1.1 g.1.2 := by rw [(p.cut g).2.2]; trivial
  change pos c ω = _ at hc'
  have h1 : r ≤ a0 H c ω := by
    rw [p.a0_eq (p.together g hg hc), show pos c ω - pos t ω = x by linarith]; exact hx'
  obtain ⟨e, he, he', -⟩ := q.reach p g hc h1
  obtain ⟨j, hj⟩ := exists_nth (q.finite p) he'
  have hj' : ent D S H r j ω = e := hj
  have hkj : k ≤ j := by
    by_contra hn
    refine (h.2.2.2 j (not_le.1 hn)).2 ?_
    rw [tm_eq hj']; exact p.together g he hg
  have h2 : ent D S H r k ω ≤ e := (nth_mono (q.finite p) hkj).trans hj.le
  have hne : ent D S H r k ω ≠ ⊤ := (h2.trans_lt (WithTop.coe_lt_top e)).ne
  refine ⟨hne, h.2.2.1, p.together g hg ⟨hg.1.trans ?_, lt_of_le_of_lt ?_ he.2⟩⟩
  · have := h.2.2.1; rw [← coe_tm hne] at this; exact WithTop.coe_lt_coe.1 this
  · rw [← coe_tm hne] at h2; exact WithTop.coe_le_coe.1 h2

omit q in
theorem before_pos {t : ℝ≥0} (h : Before D S H ω r k t) : 0 < pos (tm (ent D S H r k) ω) ω - pos t ω := by
  obtain ⟨g, hg⟩ := p.exists_gap (tg_left h.2.2).1 (tg_left h.2.2).2
  have h1 := h.2.1
  rw [← coe_tm h.1] at h1
  exact sub_pos.2 ((p.cut g).2.1 hg (mem_gap g hg h.2.2) (WithTop.coe_lt_coe.1 h1))

theorem hits_at {t : ℝ≥0} (h : Before D S H ω r k t) : mode 0 (H t ω) (pos (tm (ent D S H r k) ω) ω - pos t ω) = r := by
  rw [← p.a0_eq h.2.2]; exact (q.mem p h.1).2.2.1

/-- The gaps of the earlier entries have ended by any time `t` of the gap of the `k`-th entry. -/
theorem earlier (hk : ent D S H r k ω ≠ ⊤) {t : ℝ≥0} (hT : Together D S ω t (tm (ent D S H r k) ω)) {j : ℕ} (hj : j < k) :
    ent D S H r j ω ≤ t ∧ ¬ Together D S ω (tm (ent D S H r j) ω) t := by
  obtain ⟨g, hg⟩ := p.exists_gap (tg_left hT).1 (tg_left hT).2
  have h2 : ent D S H r j ω < ent D S H r k ω := by
    by_cases hj' : ent D S H r j ω = ⊤
    · exact absurd (top_le_iff.1 (hj' ▸ nth_mono (q.finite p) hj.le)) hk
    · exact nth_lt (q.finite p) hj hj'
  have hj' := h2.ne_top
  rw [← coe_tm hj', ← coe_tm hk] at h2
  have h2' := WithTop.coe_lt_coe.1 h2
  have h3 : ¬ Together D S ω (tm (ent D S H r j) ω) t := fun h =>
    h2'.ne (ent_unique p (q.mem p hj') (q.mem p hk) (mem_gap g hg (tg_symm h)) (mem_gap g hg hT))
  refine ⟨?_, h3⟩
  rw [← coe_tm hj']
  refine WithTop.coe_le_coe.2 ?_
  by_contra hn
  exact h3 (p.together g ⟨hg.1.trans (not_le.1 hn), h2'.trans (mem_gap g hg hT).2⟩ hg)

theorem try_of {t : ℝ≥0} (h : Before D S H ω r k t) : Try D S H ω r k t ∧ HitsR r (H t ω) := by
  have h1 := h.2.1
  rw [← coe_tm h.1] at h1
  exact ⟨⟨tg_left h.2.2, (q.mem p h.1).2.2.2 t (WithTop.coe_lt_coe.1 h1) h.2.2, h.2.1, fun j hj => q.earlier p h.1 h.2.2 hj⟩,
    _, (before_pos p h).le, (q.hits_at p h).ge⟩

/-- The distance from the cut to the hit is the displacement between the cut and the entry. -/
theorem dist_eq {t : ℝ≥0} (h : Before D S H ω r k t) : distR r (H t ω) = pos (tm (ent D S H r k) ω) ω - pos t ω := by
  obtain ⟨g, hg⟩ := p.exists_gap (tg_left h.2.2).1 (tg_left h.2.2).2
  refine IsLeast.csInf_eq ⟨⟨(before_pos p h).le, (q.hits_at p h).ge⟩, fun x hx => ?_⟩
  by_contra hn
  obtain ⟨c, hc, hc'⟩ : pos t ω + x ∈ (fun t => pos t ω) '' Ioo g.1.1 g.1.2 := by rw [(p.cut g).2.2]; trivial
  change pos c ω = _ at hc'
  have hE := mem_gap g hg h.2.2
  have h1 : c < tm (ent D S H r k) ω := ((p.cut g).2.1.lt_iff_lt hc hE).1 (show pos c ω < pos _ ω by linarith [not_le.1 hn])
  have h2 := (q.mem p h.1).2.2.2 c h1 (p.together g hc hE)
  rw [p.a0_eq (p.together g hg hc), show pos c ω - pos t ω = x by linarith] at h2
  exact h2.not_ge hx.2

/-- Seen from the hit the field is the `k`-th mark. -/
theorem seen_eq {t : ℝ≥0} (h : Before D S H ω r k t) : slide (distR r (H t ω)) (H t ω) = mark D S H r k ω := by
  rw [q.dist_eq p h, ← p.chart _ _ h.2.2]; rfl

end Entries

/-! ## The area observations before an entry -/

/-- At most one area observation of a given size comes before the `k`-th entry in its gap. -/
theorem obs_one (p : Path γ D S H pos ω) {ε : ℝ} (hε : 0 < ε) {i i' : ℕ} {t t' : ℝ≥0} (hi : obs D S H γ ε i ω = t) (hi' : obs D S H γ ε i' ω = t')
    (h : Before D S H ω r k t) (h' : Before D S H ω r k t') : i = i' := by
  obtain ⟨g, hg⟩ := p.exists_gap (tg_left h.2.2).1 (tg_left h.2.2).2
  have hg' := mem_gap g (mem_gap g hg h.2.2) (tg_symm h'.2.2)
  have s := p.obs_spec hε
  exact (s.2.2.1 g (s.2.2.2 g i t hg hi)).unique ⟨t, hg, hi⟩ ⟨t', hg', hi'⟩

/-- For small `ε` there is an observation in the gap of the `k`-th entry, as far before it as one likes. -/
theorem obs_far (p : Path γ D S H pos ω) (q : Entries D S H ω r) (hk : ent D S H r k ω ≠ ⊤) (M : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ → ∃ i, ∃ t : ℝ≥0, obs D S H γ ε i ω = t ∧ Before D S H ω r k t ∧
      M ≤ pos (tm (ent D S H r k) ω) ω - pos t ω := by
  set e := tm (ent D S H r k) ω with he
  have hm := q.mem p hk
  obtain ⟨g, hg⟩ := p.exists_gap hm.1 hm.2.1
  obtain ⟨c, hc, hc'⟩ : pos e ω - max M 1 ∈ (fun t => pos t ω) '' Ioo g.1.1 g.1.2 := by rw [(p.cut g).2.2]; trivial
  change pos c ω = _ at hc'
  obtain ⟨b, hb1, hb2⟩ := exists_between hc.1
  have hb : b ∈ Ioo g.1.1 g.1.2 := ⟨hb1, hb2.trans hc.2⟩
  have hpos : 0 < leftArea H γ c ω := bot_le.trans_lt (p.left_lt g hb hc hb2)
  have hfin : leftArea H γ c ω ≠ ⊤ := ((p.left_le g hc).trans_lt (p.area_lt_top g)).ne
  refine ⟨(leftArea H γ c ω).toReal, ENNReal.toReal_pos hpos.ne' hfin, fun ε hε hεδ => ?_⟩
  have h1 : ENNReal.ofReal ε < leftArea H γ c ω := by rwa [ENNReal.ofReal_lt_iff_lt_toReal hε.le hfin]
  obtain ⟨t, ht, htc, ht'⟩ := p.exists_cross g hc (ENNReal.ofReal_pos.2 hε) h1
  obtain ⟨i, hi⟩ := exists_nth (p.obsSet_finite hε) (a := t) ⟨(p.gap_pos g ht).1, (p.gap_pos g ht).2, ht'⟩
  have h2 := (p.cut g).2.1 ht hc htc
  change pos t ω < pos c ω at h2
  have h3 : M ≤ pos e ω - pos t ω := by linarith [le_max_left M 1]
  have h4 : t < e := ((p.cut g).2.1.lt_iff_lt ht hg).1 (show pos t ω < pos e ω by linarith [le_max_right M 1])
  exact ⟨i, t, hi, ⟨hk, by rw [← coe_tm hk]; exact WithTop.coe_lt_coe.2 h4, p.together g ht hg⟩, h3⟩

end MoT.S06P7

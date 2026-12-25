import MoT.S06P5B

/-!
# P5, part D: the entrance times of one path (text 09-marks 188 to 194)

Existence and uniqueness of the entrance in a gap which reaches `r`; and the description of the entrance times through the area observations: `t` is an
entrance time if and only if, for all observation levels from some one on, `t` is the first hit of `r` after an observation at which the radial
coordinate was below `r`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S06P5

open Anc6 Sk06 S06P2

variable {γ : ℝ} {Ω : Type} {D : ℝ≥0 → Ω → ℝ} {S : ℕ → Ω → ℝ≥0} {H : ℝ≥0 → Ω → Fld quantumStrip} {pos : ℝ≥0 → Ω → ℝ} {ω : Ω}

variable (p : Path γ D S H pos ω)
include p

theorem ent_reach (g : Gap D S ω) {r : ℝ} {t : ℝ≥0} (ht : t ∈ Ioo g.1.1 g.1.2) (h : t ∈ entSet D S H r ω) :
    r ≤ mode 0 (H g.mid ω) (pos t ω - pos g.mid ω) := by
  rw [← p.a0_eq (p.together g (mid_mem g) ht)]; exact h.2.2.1.ge

theorem ent_unique (g : Gap D S ω) {r : ℝ} {t t' : ℝ≥0} (ht : t ∈ Ioo g.1.1 g.1.2) (ht' : t' ∈ Ioo g.1.1 g.1.2)
    (h : t ∈ entSet D S H r ω) (h' : t' ∈ entSet D S H r ω) : t = t' := by
  rcases lt_trichotomy t t' with h1 | h1 | h1
  · exact absurd h.2.2.1 (h'.2.2.2 t h1 (p.together g ht ht')).ne
  · exact h1
  · exact absurd h'.2.2.1 (h.2.2.2 t' h1 (p.together g ht' ht)).ne

theorem ent_exists (g : Gap D S ω) (hlim : Tendsto (mode 0 (H g.mid ω)) atBot atBot) {r : ℝ} (hx : ∃ x, r ≤ mode 0 (H g.mid ω) x) :
    ∃ t ∈ Ioo g.1.1 g.1.2, t ∈ entSet D S H r ω := by
  have hm := p.gap_pos g (mid_mem g)
  have hc : Continuous (mode 0 (H g.mid ω)) := ((p.modes _ hm.1 hm.2).exist 0).1
  set a := mode 0 (H g.mid ω)
  obtain ⟨B, hB⟩ := eventually_atBot.1 (hlim.eventually_lt_atBot r)
  have hb : BddBelow {x | r ≤ a x} := ⟨B, fun x (hx : r ≤ a x) => by
    by_contra hn
    exact (hB x (not_le.1 hn).le).not_ge hx⟩
  have h1 : r ≤ a (sInf {x | r ≤ a x}) := (isClosed_le continuous_const hc).csInf_mem hx hb
  have h2 : ∀ x < sInf {x | r ≤ a x}, a x < r := fun x hx => by
    by_contra hn
    exact (csInf_le hb (not_lt.1 hn)).not_gt hx
  have h3 : a (sInf {x | r ≤ a x}) ≤ r :=
    le_of_tendsto (hc.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (sInf {x | r ≤ a x}))))
      (eventually_mem_nhdsWithin.mono fun x hx => (h2 x hx).le)
  obtain ⟨t, ht, ht', ht''⟩ := p.exists_time g (sInf {x | r ≤ a x})
  refine ⟨t, ht, (p.gap_pos g ht).1, (p.gap_pos g ht).2, ht''.trans (h3.antisymm h1), fun s hs hT => ?_⟩
  have hs' := mem_gap g ht (tg_symm hT)
  have h4 : pos s ω < pos t ω := (p.cut g).2.1 hs' ht hs
  rw [p.a0_eq (p.together g (mid_mem g) hs')]
  exact h2 _ (by linarith)

theorem ent_finite {r : ℝ} {j : ℕ} (hG : {g : Gap D S ω | g.1.2 ≤ S j ω ∧ ∃ x, r ≤ mode 0 (H g.mid ω) x}.Finite) :
    (entSet D S H r ω ∩ Iic (S j ω)).Finite := by
  refine (hG.biUnion (t := fun g => {t ∈ entSet D S H r ω | t ∈ Ioo g.1.1 g.1.2}) fun g _ =>
    Set.Subsingleton.finite fun t ht t' ht' => ent_unique p g ht.2 ht'.2 ht.1 ht'.1).subset fun t ht => ?_
  obtain ⟨g, hg⟩ := p.exists_gap ht.1.1 ht.1.2.1
  have h1 : t < S j ω := lt_of_le_of_ne ht.2 fun h => ht.1.2.1.ne' (h ▸ p.zero j)
  exact mem_biUnion (x := g) ⟨p.gap_end g hg h1, _, ent_reach p g hg ht.1⟩ ⟨ht.1, hg⟩

/-! ## Through the observations -/

variable (γ D S H ω) in
/-- `t` is the first hit of `r` after an observation of level `ε` at which the radial coordinate is below `r`. -/
def HitFrom (r ε : ℝ) (i : ℕ) (t : ℝ≥0) : Prop :=
  hit D S H r (obs D S H γ ε i) ω = t ∧ a0 H (tm (obs D S H γ ε i) ω) ω < r

theorem hit_of_ent {r ε : ℝ} {t c : ℝ≥0} {i : ℕ} (h : t ∈ entSet D S H r ω) (hc : obs D S H γ ε i ω = c) (hT : Together D S ω c t)
    (hct : c < t) : HitFrom γ D S H ω r ε i t := by
  have hL : ω ∈ Legal D S (obs D S H γ ε i) := legal_coe hc (tg_left hT).1 (tg_left hT).2
  have h1 : a0 H c ω < r := h.2.2.2 c hct hT
  have h2 : hit D S H r (obs D S H γ ε i) ω ≤ t :=
    hit_le hL (by rw [tm_eq hc]; exact hct.le) (by rw [tm_eq hc]; exact hT) h.2.2.1.ge
  have h3 := ne_top_of_le_ne_top WithTop.coe_ne_top h2
  refine ⟨?_, by rw [tm_eq hc]; exact h1⟩
  obtain ⟨-, -, -, h4, h5, -⟩ := p.hit_spec r _ h3
  rw [tm_eq hc] at h4 h5
  rw [max_eq_left h1.le] at h5
  refine h2.antisymm ?_
  by_contra hn
  rw [not_le, ← coe_tm h3] at hn
  exact (h.2.2.2 _ (WithTop.coe_lt_coe.1 hn) (p.tg_trans (tg_symm h4) hT)).ne h5

theorem mem_ent_iff {r : ℝ} {t : ℝ≥0} :
    t ∈ entSet D S H r ω ↔ ∃ (L i : ℕ), HitFrom γ D S H ω r (eps L) i t ∧ ∀ l ≥ L, ∃ i', HitFrom γ D S H ω r (eps l) i' t := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ := p.exists_gap h.1 h.2.1
    obtain ⟨L, hL⟩ := eventually_atTop.1 (p.obs_before g hg)
    have key : ∀ l ≥ L, ∃ i', HitFrom γ D S H ω r (eps l) i' t := fun l hl => by
      obtain ⟨i, c, h1, h2, h3⟩ := hL l hl
      exact ⟨i, hit_of_ent p h h1 (p.together g h2 hg) h3⟩
    obtain ⟨i, hi⟩ := key L le_rfl
    exact ⟨L, i, hi, key⟩
  · rintro ⟨L, i, ⟨h1, h2⟩, h3⟩
    obtain ⟨-, h4, -, -, h5, -⟩ := p.hit_spec r _ (by rw [h1]; exact WithTop.coe_ne_top)
    rw [tm_eq h1, max_eq_left h2.le] at h5
    have h6 := h4.2
    rw [tm_eq h1] at h6
    refine ⟨h6.1, h6.2, h5, fun s hs hT => ?_⟩
    obtain ⟨g, hg⟩ := p.exists_gap h6.1 h6.2
    have hs' := mem_gap g hg (tg_symm hT)
    obtain ⟨l, ⟨a, c, k1, k2, k3⟩, hl⟩ := ((p.obs_before g hs').and (eventually_ge_atTop L)).exists
    obtain ⟨i', m1, m2⟩ := h3 l hl
    obtain ⟨n1, -, -, n4, -, n6⟩ := p.hit_spec r _ (by rw [m1]; exact WithTop.coe_ne_top)
    rw [tm_eq m1] at n4 n6
    have hi' : tm (obs D S H γ (eps l) i') ω ∈ Ioo g.1.1 g.1.2 := mem_gap g hg (tg_symm n4)
    obtain ⟨-, -, q3, q4⟩ := p.obs_spec (eps_pos l)
    have e : i' = a := (q3 g (q4 g a c k2 k1)).unique ⟨_, hi', (coe_tm n1.1).symm⟩ ⟨c, k2, k1⟩
    subst e
    rw [tm_eq k1] at n6
    exact n6 s k3.le hs

end MoT.S06P5

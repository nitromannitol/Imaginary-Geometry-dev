import MoT.S06P2F
import MoT.S06P2Def

/-!
# P2, part I: the trials on a good path
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S06P2

open Anc6 Sk06

variable {γ : ℝ} {Ω : Type} {D : ℝ≥0 → Ω → ℝ} {S : ℕ → Ω → ℝ≥0} {H : ℝ≥0 → Ω → Fld quantumStrip} {pos : ℝ≥0 → Ω → ℝ} {ω : Ω}

theorem tm_le {σ τ : Ω → WithTop ℝ≥0} (h : σ ω ≤ τ ω) (hτ : τ ω ≠ ⊤) : tm σ ω ≤ tm τ ω := by
  rwa [← WithTop.coe_le_coe, coe_tm hτ, coe_tm (ne_top_of_le_ne_top hτ h)]

namespace Path

variable (p : Path γ D S H pos ω)
include p

theorem tg_trans {s t u : ℝ≥0} (h : Together D S ω s t) (h' : Together D S ω t u) : Together D S ω s u := by
  obtain ⟨g, hg⟩ := p.exists_gap (tg_left h).1 (tg_left h).2
  exact p.together g hg (mem_gap g (mem_gap g hg h) h')

theorem pos_le {s t : ℝ≥0} (h : Together D S ω s t) (hst : s ≤ t) : pos s ω ≤ pos t ω := by
  obtain ⟨g, hg⟩ := p.exists_gap (tg_left h).1 (tg_left h).2
  exact (p.cut g).2.1.monotoneOn hg (mem_gap g hg h) hst

theorem trial_spec (r : ℝ) (σ : Ω → WithTop ℝ≥0) (k : ℕ) (h : trial D S H pos r σ k ω ≠ ⊤) :
    ω ∈ Legal D S σ ∧ ω ∈ Legal D S (trial D S H pos r σ k) ∧ σ ω ≤ trial D S H pos r σ k ω ∧
      Together D S ω (tm σ ω) (tm (trial D S H pos r σ k) ω) ∧ r ≤ a0 H (tm (trial D S H pos r σ k) ω) ω ∧
      ∀ m < k, trial D S H pos r σ m ω ≠ ⊤ ∧
        pos (tm (trial D S H pos r σ m) ω) ω + 3 * ((k - m : ℕ) : ℝ) ≤ pos (tm (trial D S H pos r σ k) ω) ω := by
  induction k with
  | zero =>
    obtain ⟨h1, h2, h3, h4, h5, -⟩ := p.hit_spec r σ h
    refine ⟨h1, h2, h3, h4, ?_, fun m hm => absurd hm (Nat.not_lt_zero m)⟩
    show r ≤ a0 H (tm (hit D S H r σ) ω) ω
    rw [h5]; exact le_max_left _ _
  | succ k ih =>
    obtain ⟨h1, h2, h3, h4, h5, -⟩ := p.hit_spec r _ h
    have hk := (legal_of_wait h1.1).1
    obtain ⟨i1, i2, i3, i4, -, i6⟩ := ih hk
    obtain ⟨-, w2, w3, w4⟩ := p.wait_spec (l := 3) (by norm_num) (legal_of_wait h1.1)
    have hpos := p.pos_le h4 (tm_le h3 h2.1)
    have e : pos (tm (trial D S H pos r σ k) ω) ω + 3 ≤ pos (tm (trial D S H pos r σ (k + 1)) ω) ω := by
      show _ ≤ pos (tm (hit D S H r (wait D S pos 3 (trial D S H pos r σ k))) ω) ω
      linarith
    refine ⟨i1, h2, (i3.trans w2).trans h3, p.tg_trans (p.tg_trans i4 w3) h4, ?_, fun m hm => ?_⟩
    · show r ≤ a0 H (tm (hit D S H r (wait D S pos 3 (trial D S H pos r σ k))) ω) ω
      rw [h5]; exact le_max_left _ _
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hm with h' | rfl
      · obtain ⟨j1, j2⟩ := i6 m h'
        refine ⟨j1, ?_⟩
        rw [Nat.succ_sub h'.le]; push_cast; linarith
      · refine ⟨hk, ?_⟩
        rw [Nat.succ_sub le_rfl, Nat.sub_self]; push_cast; linarith

theorem trial_gap_finite (r : ℝ) (σ : Ω → WithTop ℝ≥0) (hlim : ∀ g : Gap D S ω, Tendsto (mode 0 (H g.mid ω)) atTop atBot) :
    {k | trial D S H pos r σ k ω ≠ ⊤}.Finite := by
  by_cases h0 : trial D S H pos r σ 0 ω = ⊤
  · refine finite_empty.subset fun k hk => ?_
    rcases Nat.eq_zero_or_pos k with rfl | h
    · exact hk h0
    · exact ((p.trial_spec r σ k hk).2.2.2.2.2 0 h).1 h0
  · have hL := (p.trial_spec r σ 0 h0).1
    obtain ⟨g, hg⟩ := p.exists_gap hL.2.1 hL.2.2
    obtain ⟨X, hX⟩ := eventually_atTop.1 ((hlim g).eventually_lt_atBot r)
    obtain ⟨N, hN⟩ := exists_nat_ge (X + pos g.mid ω - pos (tm (trial D S H pos r σ 0) ω) ω)
    refine (finite_le_nat N).subset fun k hk => ?_
    by_contra hn
    replace hn : N < k := not_le.1 hn
    obtain ⟨-, -, -, h4, h5, h6⟩ := p.trial_spec r σ k hk
    have h7 := (h6 0 (Nat.zero_lt_of_lt hn)).2
    have hm := mem_gap g hg h4
    rw [p.a0_eq (p.together g (mid_mem g) hm)] at h5
    have h8 : (N : ℝ) < k := by exact_mod_cast hn
    have h9 : (0 : ℝ) ≤ k := k.cast_nonneg
    rw [Nat.sub_zero] at h7
    exact (hX _ (by linarith)).not_ge h5

theorem trial_finite {ε : ℝ} (hε : 0 < ε) (r : ℝ) (hlim : ∀ g : Gap D S ω, Tendsto (mode 0 (H g.mid ω)) atTop atBot) (j : ℕ) :
    {q : ℕ × ℕ | trial D S H pos r (obs D S H γ ε q.1) q.2 ω < S j ω}.Finite := by
  refine (((p.obs_spec hε).2.1 j).biUnion (t := fun i => (fun k => (i, k)) '' {k | trial D S H pos r (obs D S H γ ε i) k ω ≠ ⊤})
    fun i _ => (p.trial_gap_finite r _ hlim).image _).subset fun q hq => ?_
  replace hq : trial D S H pos r (obs D S H γ ε q.1) q.2 ω < S j ω := hq
  exact mem_biUnion (x := q.1) ((p.trial_spec r _ q.2 hq.ne_top).2.2.1.trans_lt hq) ⟨q.2, hq.ne_top, rfl⟩

end Path

end MoT.S06P2

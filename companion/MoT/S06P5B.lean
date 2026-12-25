import MoT.S06P5V
import MoT.S06P2I

/-!
# P5, part B: the trials of one path

`trials r ε q` is the trial `q.2` after the area observation `q.1` of level `ε`. Two trials in one gap are three units apart. If infinitely many
gaps of a block reach `r`, or one gap has values at least `r` arbitrarily far left, then for every `n` and all small `ε` there are `n` trials in the block.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S06P5

open Anc6 Sk06 S06P2

variable {γ : ℝ} {Ω : Type} {D : ℝ≥0 → Ω → ℝ} {S : ℕ → Ω → ℝ≥0} {H : ℝ≥0 → Ω → Fld quantumStrip} {pos : ℝ≥0 → Ω → ℝ} {ω : Ω}

variable (γ D S H pos) in
/-- All trials of the level `r` after the area observations of the level `ε`. -/
def trials (r ε : ℝ) (q : ℕ × ℕ) : Ω → WithTop ℝ≥0 := trial D S H pos r (obs D S H γ ε q.1) q.2

/-- The levels `1, 1/2, 1/3, …` of the area observations. -/
def eps (l : ℕ) : ℝ := 1 / ((l : ℝ) + 1)

theorem eps_pos (l : ℕ) : 0 < eps l := by unfold eps; positivity

theorem eventually_eps {a : ℝ≥0∞} (h : 0 < a) : ∀ᶠ l in atTop, ENNReal.ofReal (eps l) < a := by
  have h1 := ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
  rw [ENNReal.ofReal_zero] at h1
  exact h1.eventually_lt_const h

theorem _root_.MoT.S06P2.Path.exists_time (p : Path γ D S H pos ω) (g : Gap D S ω) (x : ℝ) :
    ∃ t ∈ Ioo g.1.1 g.1.2, pos t ω = pos g.mid ω + x ∧ a0 H t ω = mode 0 (H g.mid ω) x := by
  obtain ⟨t, ht, ht'⟩ : pos g.mid ω + x ∈ (fun t => pos t ω) '' Ioo g.1.1 g.1.2 := by rw [(p.cut g).2.2]; trivial
  change pos t ω = _ at ht'
  refine ⟨t, ht, ht', ?_⟩
  rw [p.a0_eq (p.together g (mid_mem g) ht), ht', add_sub_cancel_left]

/-- For small `ε` the observation of a gap comes before a given time of the gap. -/
theorem _root_.MoT.S06P2.Path.obs_before (p : Path γ D S H pos ω) (g : Gap D S ω) {t : ℝ≥0} (ht : t ∈ Ioo g.1.1 g.1.2) :
    ∀ᶠ l in atTop, ∃ (i : ℕ) (c : ℝ≥0), obs D S H γ (eps l) i ω = c ∧ c ∈ Ioo g.1.1 g.1.2 ∧ c < t := by
  obtain ⟨s, hs, hs'⟩ := exists_between ht.1
  have h0 : 0 < leftArea H γ t ω := bot_le.trans_lt (p.left_lt g ⟨hs, hs'.trans ht.2⟩ ht hs')
  filter_upwards [eventually_eps h0] with l hl
  obtain ⟨c, h1, h2, h3⟩ := p.exists_cross g ht (ENNReal.ofReal_pos.2 (eps_pos l)) hl
  obtain ⟨i, hi⟩ := exists_nth (p.obsSet_finite (eps_pos l)) (a := c) ⟨(p.gap_pos g h1).1, (p.gap_pos g h1).2, h3⟩
  exact ⟨i, c, hi, h1, h2⟩

theorem legal_coe {σ : Ω → WithTop ℝ≥0} {t : ℝ≥0} (h : σ ω = t) (h0 : S 0 ω ≤ t) (ht : 0 < D t ω) : ω ∈ Legal D S σ :=
  ⟨by rw [h]; exact WithTop.coe_ne_top, by rw [tm_eq h]; exact h0, by rw [tm_eq h]; exact ht⟩

section Fixed

variable (p : Path γ D S H pos ω) (hlim : ∀ g : Gap D S ω, Tendsto (mode 0 (H g.mid ω)) atTop atBot)
include p

include hlim in
theorem trials_finite {ε : ℝ} (hε : 0 < ε) (r : ℝ) (T : ℝ≥0) : {a ∈ vals (trials γ D S H pos r ε) ω | a < T}.Finite := by
  obtain ⟨j, hj⟩ := p.exhaust T
  refine ((p.trial_finite hε r hlim j).image fun q => tm (trials γ D S H pos r ε q) ω).subset ?_
  rintro a ⟨⟨q, hq⟩, ha⟩
  refine ⟨q, ?_, tm_eq hq⟩
  show trials γ D S H pos r ε q ω < S j ω
  rw [hq]; exact WithTop.coe_lt_coe.2 (ha.trans_le hj)

theorem trials_legal {ε r : ℝ} {t : ℝ≥0} (ht : t ∈ vals (trials γ D S H pos r ε) ω) : S 0 ω ≤ t ∧ 0 < D t ω ∧ r ≤ a0 H t ω := by
  obtain ⟨q, hq⟩ := ht
  obtain ⟨-, h2, -, -, h5, -⟩ := p.trial_spec r (obs D S H γ ε q.1) q.2 (by
    show trials γ D S H pos r ε q ω ≠ ⊤
    rw [hq]; exact WithTop.coe_ne_top)
  rw [tm_eq (σ := trial D S H pos r (obs D S H γ ε q.1) q.2) hq] at h5
  have h3 := h2.2
  rw [tm_eq (σ := trial D S H pos r (obs D S H γ ε q.1) q.2) hq] at h3
  exact ⟨h3.1, h3.2, h5⟩

/-- Two trials in one gap are three units apart. -/
theorem trials_sep {ε : ℝ} (hε : 0 < ε) {r : ℝ} {t t' : ℝ≥0} (ht : t ∈ vals (trials γ D S H pos r ε) ω)
    (ht' : t' ∈ vals (trials γ D S H pos r ε) ω) (h : t < t') (hT : Together D S ω t t') : pos t ω + 3 ≤ pos t' ω := by
  obtain ⟨⟨i, k⟩, hq⟩ := ht
  obtain ⟨⟨i', k'⟩, hq'⟩ := ht'
  replace hq : trial D S H pos r (obs D S H γ ε i) k ω = t := hq
  replace hq' : trial D S H pos r (obs D S H γ ε i') k' ω = t' := hq'
  obtain ⟨h1, -, -, h4, -, h6⟩ := p.trial_spec r (obs D S H γ ε i) k (by rw [hq]; exact WithTop.coe_ne_top)
  obtain ⟨h1', -, -, h4', -, h6'⟩ := p.trial_spec r (obs D S H γ ε i') k' (by rw [hq']; exact WithTop.coe_ne_top)
  rw [tm_eq hq] at h4 h6
  rw [tm_eq hq'] at h4' h6'
  obtain ⟨g, hg⟩ := p.exists_gap h1.2.1 h1.2.2
  have hg' : tm (obs D S H γ ε i') ω ∈ Ioo g.1.1 g.1.2 := mem_gap g (mem_gap g (mem_gap g hg h4) hT) (tg_symm h4')
  obtain ⟨-, -, h7, h8⟩ := p.obs_spec hε
  have e : i = i' := (h7 g (h8 g i _ hg (coe_tm h1.1).symm)).unique ⟨_, hg, (coe_tm h1.1).symm⟩ ⟨_, hg', (coe_tm h1'.1).symm⟩
  subst e
  have key : ∀ {a b : ℕ}, a < b → (3 : ℝ) ≤ 3 * ((b - a : ℕ) : ℝ) := fun {a b} hab => by
    have : (1 : ℝ) ≤ ((b - a : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hab
    linarith
  rcases lt_trichotomy k k' with hk | hk | hk
  · have h9 := (h6' k hk).2
    rw [tm_eq hq] at h9
    linarith [key hk]
  · subst hk
    exact absurd (WithTop.coe_injective (hq.symm.trans hq')) h.ne
  · have h9 := (h6 k' hk).2
    rw [tm_eq hq'] at h9
    linarith [key hk, p.pos_le hT h.le]

end Fixed

section Many

variable (p : Path γ D S H pos ω)
include p

/-- Infinitely many gaps of a block which reach `r` give `n` trials for all small `ε`. -/
theorem many_gaps {r : ℝ} {j : ℕ} (hG : {g : Gap D S ω | g.1.2 ≤ S j ω ∧ ∃ x, r ≤ mode 0 (H g.mid ω) x}.Infinite) (n : ℕ) :
    ∀ᶠ l in atTop, ∃ f : Fin n → ℝ≥0, Function.Injective f ∧ ∀ i, f i ∈ vals (trials γ D S H pos r (eps l)) ω ∧ f i < S j ω := by
  obtain ⟨s, hs, hn⟩ := hG.exists_subset_card_eq n
  let e : Fin n ≃ s := (s.equivFinOfCardEq hn).symm
  have h1 : ∀ i : Fin n, ∃ t ∈ Ioo (e i).1.1.1 (e i).1.1.2, r ≤ a0 H t ω := fun i => by
    obtain ⟨-, x, hx⟩ := hs (e i).2
    obtain ⟨t, h1, -, h3⟩ := p.exists_time (e i).1 x
    exact ⟨t, h1, h3 ▸ hx⟩
  choose t ht ht' using h1
  have h2 := eventually_all.2 fun i : Fin n => p.obs_before (e i).1 (ht i)
  filter_upwards [h2] with l hl
  have h3 : ∀ i : Fin n, ∃ v : ℝ≥0, trials γ D S H pos r (eps l) ((hl i).choose, 0) ω = v ∧ v ∈ Ioo (e i).1.1.1 (e i).1.1.2 := fun i => by
    obtain ⟨c, h4, h5, h6⟩ := (hl i).choose_spec
    generalize (hl i).choose = a at h4 ⊢
    have hL : ω ∈ Legal D S (obs D S H γ (eps l) a) := legal_coe h4 (p.gap_pos _ h5).1 (p.gap_pos _ h5).2
    have h7 : hit D S H r (obs D S H γ (eps l) a) ω ≤ t i := hit_le hL (by rw [tm_eq h4]; exact h6.le)
      (by rw [tm_eq h4]; exact p.together _ h5 (ht i)) (ht' i)
    have h8 : hit D S H r (obs D S H γ (eps l) a) ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top h7
    have h9 := (p.hit_spec r _ h8).2.2.2.1
    rw [tm_eq h4] at h9
    exact ⟨_, (coe_tm h8).symm, mem_gap _ h5 h9⟩
  choose v hv hv' using h3
  refine ⟨v, fun a b hab => e.injective (Subtype.ext (gap_eq (hv' a) (hab ▸ hv' b))), fun i => ⟨⟨_, hv i⟩, ?_⟩⟩
  exact (hv' i).2.trans_le (hs (e i).2).1

/-- Values at least `r` arbitrarily far left in one gap give `n` trials for all small `ε`. -/
theorem many_left {r : ℝ} {j : ℕ} (g : Gap D S ω) (hg : g.1.2 ≤ S j ω) (hr : ∃ᶠ x in atBot, r ≤ mode 0 (H g.mid ω) x) (n : ℕ) :
    ∀ᶠ l in atTop, ∃ f : Fin n → ℝ≥0, Function.Injective f ∧ ∀ i, f i ∈ vals (trials γ D S H pos r (eps l)) ω ∧ f i < S j ω := by
  have h1 : ∀ b : ℝ, ∃ t ∈ Ioo g.1.1 g.1.2, pos t ω < b ∧ r ≤ a0 H t ω := fun b => by
    obtain ⟨x, hx, hx'⟩ := (hr.and_eventually (eventually_lt_atBot (b - pos g.mid ω))).exists
    obtain ⟨t, h1, h2, h3⟩ := p.exists_time g x
    exact ⟨t, h1, by linarith, h3 ▸ hx⟩
  choose y hy hy' hy'' using h1
  -- the witnesses, from right to left
  obtain ⟨u, hu, hu'⟩ : ∃ u : ℕ → ℝ≥0, (∀ k, u k ∈ Ioo g.1.1 g.1.2 ∧ r ≤ a0 H (u k) ω) ∧ ∀ k, pos (u (k + 1)) ω < pos (u k) ω - 3 := by
    refine ⟨fun k => Nat.rec (y 0) (fun _ t => y (pos t ω - 3)) k, fun k => ?_, fun k => hy' _⟩
    cases k with
    | zero => exact ⟨hy _, hy'' _⟩
    | succ k => exact ⟨hy _, hy'' _⟩
  filter_upwards [p.obs_before g (hu n).1] with l hl
  obtain ⟨a, c, h2, h3, h4⟩ := hl
  have hL : ω ∈ Legal D S (obs D S H γ (eps l) a) := legal_coe h2 (p.gap_pos _ h3).1 (p.gap_pos _ h3).2
  have key : ∀ k ≤ n, trial D S H pos r (obs D S H γ (eps l) a) k ω ≤ u (n - k) := fun k => by
    induction k with
    | zero =>
      intro _
      exact hit_le hL (by rw [tm_eq h2]; exact h4.le) (by rw [tm_eq h2]; exact p.together _ h3 (hu n).1) (hu n).2
    | succ k ih =>
      intro hk
      have h5 := ih (Nat.le_of_succ_le hk)
      have h6 := ne_top_of_le_ne_top WithTop.coe_ne_top h5
      obtain ⟨-, h7, -, h8, -, -⟩ := p.trial_spec r _ k h6
      rw [tm_eq h2] at h8
      have h9 := mem_gap g h3 h8
      obtain ⟨w1, -, w3, w4⟩ := p.wait_spec (l := 3) (by norm_num) h7
      have h10 := mem_gap g h9 w3
      have e : n - k = (n - (k + 1)) + 1 := by omega
      have h11 := hu' (n - (k + 1))
      rw [← e] at h11
      have h12 : pos (tm (trial D S H pos r (obs D S H γ (eps l) a) k) ω) ω ≤ pos (u (n - k)) ω :=
        (p.cut g).2.1.monotoneOn h9 (hu _).1 (by rw [← WithTop.coe_le_coe, coe_tm h6]; exact h5)
      refine hit_le w1 ?_ (p.together g h10 (hu _).1) (hu _).2
      by_contra hn
      have := (p.cut g).2.1 (hu _).1 h10 (not_le.1 hn)
      change pos _ ω < pos _ ω at this
      linarith
  have hne : ∀ k ≤ n, trial D S H pos r (obs D S H γ (eps l) a) k ω ≠ ⊤ := fun k hk => ne_top_of_le_ne_top WithTop.coe_ne_top (key k hk)
  refine ⟨fun k => tm (trial D S H pos r (obs D S H γ (eps l) a) k) ω, ?_, fun k => ⟨⟨(a, k), (coe_tm (hne k k.2.le)).symm⟩, ?_⟩⟩
  · have hlt : ∀ a' b' : Fin n, a' < b' → tm (trial D S H pos r (obs D S H γ (eps l) a) a') ω ≠ tm (trial D S H pos r (obs D S H γ (eps l) a) b') ω := by
      intro a' b' hab h13
      have h14 := ((p.trial_spec r _ b' (hne b' b'.2.le)).2.2.2.2.2 a' hab).2
      rw [h13] at h14
      have : (0 : ℝ) < ((b' - a' : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hab
      linarith
    intro a' b' h13
    rcases lt_trichotomy a' b' with h | h | h
    · exact absurd h13 (hlt _ _ h)
    · exact h
    · exact absurd h13.symm (hlt _ _ h)
  · have h5 := key k k.2.le
    rw [← coe_tm (hne k k.2.le), WithTop.coe_le_coe] at h5
    exact (h5.trans_lt (hu _).1.2).trans_le hg

end Many

end MoT.S06P5

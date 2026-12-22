import IGBlueprint.Lib.N28_4Least

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

/-! Node 28.4: for `k ≤ 8/3` the first merger of the two paths is clean (IG 12093–98).
Every meeting of the two rays gives a common tail from the meeting point on, so no meeting
comes before the first common tail. -/

namespace IGBlueprint.Lib.N28_4

open IGBlueprint.Lib.N24_5Ray IGBlueprint.Lib.N4_3Rep

local notation "I" => unitInterval

/-- For `k ≤ 8/3` every meeting is followed by a common outgoing piece. -/
theorem sameOut_of_meet {k : ℝ} (hk : flowing k) (h83 : k ≤ 8/3) {a b : Passage} (ha : Tame a)
    (hb : Tame b) (h : MeetRule k a b) {s t : ℝ} (hpos : a.pos s = b.pos t) :
    a.sameOut b s t := by
  obtain ⟨A, B, hA, hB, ea, eb, ⟨j, hj⟩, hin, hnin⟩ := h s t hpos
  have hm : A.matchedOut B k s t := by
    by_cases hi : A.sameIn B s t
    · exact (hin hi).2
    obtain ⟨⟨e, d, hsig⟩, hall, -⟩ := hnin hi
    obtain ⟨hΔ, ⟨j', hj'⟩, -, hzero, -⟩ := hall e d hsig
    refine hzero.1 ?_
    have hsq : 0 < Real.sqrt k := Real.sqrt_pos.2 hk.1
    have hsqsq := Real.mul_self_sqrt hk.1.le
    have hchi : chi k = 2 / Real.sqrt k - Real.sqrt k / 2 := rfl
    have hchi0 : 0 < chi k := by
      have h4 : Real.sqrt k < 2 := by
        rw [Real.sqrt_lt' two_pos]
        linarith [hk.2]
      rw [hchi, sub_pos, div_lt_div_iff₀ two_pos hsq]
      nlinarith [hk.2]
    have hlam : lam k = π / Real.sqrt k := rfl
    have h3 : 2 * lam k ≤ 3 * π * chi k := by
      have h4 : 2 / Real.sqrt k ≤ 3 * chi k := by
        have e1 : 3 * chi k - 2 / Real.sqrt k = (8 - 3 * k) / (2 * Real.sqrt k) := by
          rw [hchi]
          field_simp
          linear_combination (-3 : ℝ) * hsqsq
        have e2 : 0 ≤ (8 - 3 * k) / (2 * Real.sqrt k) :=
          div_nonneg (by linarith) (by positivity)
        linarith
      have e3 : 2 * lam k = π * (2 / Real.sqrt k) := by
        rw [hlam]
        ring
      rw [e3]
      have := mul_le_mul_of_nonneg_left h4 Real.pi_pos.le
      linarith
    have hP0 : 0 < period k := by
      unfold period
      positivity
    have hd : d = ((j + j' : ℤ) : ℝ) * period k := by
      rw [hj', hj]
      push_cast
      ring
    have key : ∀ n : ℤ, (n : ℝ) * period k ∈ Ioo (-π * chi k) (2 * lam k - π * chi k) →
        (n : ℝ) * period k = 0 := by
      rintro n ⟨h1, h2⟩
      have hhalf : -π * chi k = -(period k / 2) := by
        unfold period
        ring
      have hup : 2 * lam k - π * chi k ≤ period k := by
        unfold period
        linarith
      have hn0 : n = 0 := by
        rcases lt_trichotomy n 0 with hn | hn | hn
        · have : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
          rw [hhalf] at h1
          nlinarith
        · exact hn
        · have : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
          nlinarith
      rw [hn0]
      simp
    cases e
    · have e1 : ∀ x : ℝ, Side.sign Side.left * x = -x ∨ Side.sign Side.left * x = x := by
        intro x
        simp [Side.sign]
      rcases e1 d with e2 | e2 <;> rw [e2] at hΔ ⊢
      · have e3 : -d = ((-(j + j') : ℤ) : ℝ) * period k := by
          rw [hd]
          push_cast
          ring
        rw [e3] at hΔ ⊢
        exact key _ hΔ
      · rw [hd] at hΔ ⊢
        exact key _ hΔ
    · have e1 : ∀ x : ℝ, Side.sign Side.right * x = -x ∨ Side.sign Side.right * x = x := by
        intro x
        simp [Side.sign]
      rcases e1 d with e2 | e2 <;> rw [e2] at hΔ ⊢
      · have e3 : -d = ((-(j + j') : ℤ) : ℝ) * period k := by
          rw [hd]
          push_cast
          ring
        rw [e3] at hΔ ⊢
        exact key _ hΔ
      · rw [hd] at hΔ ⊢
        exact key _ hΔ
  obtain ⟨u, hu, v, hv, hsu, htv, hagree⟩ := hm
  exact (sameOut_congr ha hb hA hB ea eb s t).1 ⟨u, hu, v, hv, hsu, htv, hagree.1⟩

/-- For `k ≤ 8/3` every meeting starts a tail clock. -/
theorem clk_of_meet {k : ℝ} (hk : flowing k) (h83 : k ≤ 8/3) {a b : Passage} (ha : Tame a)
    (hb : Tame b) (h : MeetRule k a b) {s t : ℝ} (hpos : a.pos s = b.pos t) : Clk a b s t := by
  obtain ⟨u, -, v, -, hsu, htv, hp⟩ := sameOut_of_meet hk h83 ha hb h hpos
  exact exists_tail_clock ha hb fun T =>
    match_unbounded ha hb (contRule_of_meet ha hb h) (match_of_piece ha hb hsu htv hp) T

/-- A point of the path before the clock `s` is the start or a point of the ray before `s`. -/
private theorem run_before {a : Passage} {g : ℝ → Sph} (hga : ∀ u, g (sig u) = pt (a.pos u))
    {z : ℂ} (hg0 : g 0 = pt z) {φ : I ≃o I} (hφ : ∀ u : I, (Curve.ofFun g).run u = g (φ u))
    {r : I} {s : ℝ} (hr : (φ r : ℝ) = sig s) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) (r : ℝ)) :
    (Curve.ofFun g).run x = pt z ∨ ∃ s' < s, (Curve.ofFun g).run x = pt (a.pos s') := by
  set u : I := ⟨x, hx.1, hx.2.le.trans r.2.2⟩ with hu
  have hur : u < r := hx.2
  have hrun : (Curve.ofFun g).run x = g (φ u) := hφ u
  have hlt : (φ u : ℝ) < sig s := hr ▸ φ.strictMono hur
  rcases eq_or_lt_of_le (φ u).2.1 with h0 | h0
  · left
    rw [hrun, ← h0, hg0]
  · right
    have h1 : (φ u : ℝ) < 1 := hlt.trans (sig_lt_one s)
    refine ⟨logit (φ u), ?_, ?_⟩
    · rw [← sig_logit h0 h1] at hlt
      exact sig_strictMono.lt_iff_lt.1 hlt
    · rw [hrun, ← hga, sig_logit h0 h1]

/-- **For `k ≤ 8/3` the first merger is clean** (IG 12093–98), given that rays do not hit
points. -/
theorem clean_merger (k θ : ℝ) (hk : flowing k) (h83 : k ≤ 8/3)
    (hpol : ∀ y : ℂ, y ≠ 0 → ∀ᵐ e ∂(Seed.flow k 0 0).rayLaw, y ∉ range e.η) :
    PairAE k θ fun z w X Y =>
      let c := Ray.limitPath ⊤ z X
      let d := Ray.limitPath ⊤ w Y
      c.sameTail d → c.cleanJoin d := by
  intro Ω _ b P h hfit hu hp hh z w X Y hzw hX hY
  filter_upwards [ae_pair_rep k θ hk hpol b P h hfit hu hp hh z w X Y hzw hX hY,
    ae_meetRule k θ hk h83 b P h hfit hu hp hh z w X Y hzw hX hY,
    ae_nice hk h83 hu hX, ae_nice hk h83 hu hY] with x hx hm hNX hNY
  obtain ⟨g, h, R⟩ := hx
  intro c d hsame
  have hc0 : c = Curve.ofFun g := R.left
  have hd0 : d = Curve.ofFun h := R.right
  rw [hc0, hd0] at hsame ⊢
  have hainj := ray_inj hNX z k θ
  have hbinj := ray_inj hNY w k θ
  have ha := R.tamea
  have hb := R.tameb
  obtain ⟨φ, hφ⟩ := run_param_of_noPause R.contg (noPause_of_sig ha R.sigg)
  obtain ⟨χ, hχ⟩ := run_param_of_noPause R.conth (noPause_of_sig hb R.sigh)
  obtain ⟨r, q, s₀, t₀, hr, hq, -, hmin, hleast⟩ := isLeast_at ha hb R.contg R.conth R.sigg
    R.sigh R.g1 R.h1 hzw R.homea R.homeb R.missa R.missb hφ hχ hsame
  have hmg : (Curve.ofFun g).merger (Curve.ofFun h) = ((r : ℝ), (q : ℝ)) :=
    (isLeast_merger ha hb R.contg R.conth R.sigg R.sigh R.g1 R.h1 hzw R.homea R.homeb R.missa
      R.missb hsame).unique hleast
  have hall : ∀ s t, (Passage.ray ⊤ z (X x) k θ).pos s = (Passage.ray ⊤ w (Y x) k θ).pos t →
      s₀ ≤ s ∧ t₀ ≤ t :=
    fun s t hst => hmin s t (clk_of_meet hk h83 ha hb hm.2.2 hst)
  have haz : ∀ s, (Passage.ray ⊤ z (X x) k θ).pos s ≠ z := ray_ne hNX z k θ
  have hbw : ∀ s, (Passage.ray ⊤ w (Y x) k θ).pos s ≠ w := ray_ne hNY w k θ
  have hrun1 : (Curve.ofFun g).run r = pt ((Passage.ray ⊤ z (X x) k θ).pos s₀) := by
    rw [hφ r, hr, R.sigg]
  have hrun2 : (Curve.ofFun h).run q = pt ((Passage.ray ⊤ w (Y x) k θ).pos t₀) := by
    rw [hχ q, hq, R.sigh]
  unfold Curve.cleanJoin
  simp only [hmg]
  refine ⟨Set.disjoint_left.2 ?_, ?_, ?_⟩
  · rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, he⟩
    rcases run_before R.sigg R.g0 hφ hr hx₁ with h1 | ⟨s, hs, h1⟩ <;>
      rcases run_before R.sigh R.h0 hχ hq hx₂ with h2 | ⟨t, ht, h2⟩ <;>
      rw [h1, h2] at he <;> have he' := OnePoint.coe_injective he
    · exact hzw he'.symm
    · exact R.missb t he'
    · exact R.missa s he'.symm
    · exact absurd (hall s t he'.symm).1 (not_le.2 hs)
  · rintro ⟨x₁, hx₁, he⟩
    rw [hrun1] at he
    rcases run_before R.sigg R.g0 hφ hr hx₁ with h1 | ⟨s, hs, h1⟩ <;>
      rw [h1] at he <;> have he' := OnePoint.coe_injective he
    · exact haz s₀ he'.symm
    · exact hs.ne (hainj he')
  · rintro ⟨x₂, hx₂, he⟩
    rw [hrun2] at he
    rcases run_before R.sigh R.h0 hχ hq hx₂ with h2 | ⟨t, ht, h2⟩ <;>
      rw [h2] at he <;> have he' := OnePoint.coe_injective he
    · exact hbw t₀ he'.symm
    · exact ht.ne (hbinj he')

end IGBlueprint.Lib.N28_4

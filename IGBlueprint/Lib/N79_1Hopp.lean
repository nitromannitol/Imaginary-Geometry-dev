import IGBlueprint.Lib.N79HalfDiscLine
import IGBlueprint.Lib.N42_1FinMWord

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

/-!
For the boundary data of a bank of the strip, one side of every ready word has all its cumulative
weights above `-2`. This supplies the side hypothesis of `N79Edges.simple_line`.
-/

namespace IGBlueprint.Lib.N79Hopp

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.HalfDiscLine IGBlueprint.Lib.N5_2
  IGBlueprint.Lib.N5_2Fin

/-- The bank height without its constant term: period `T`, jumps at `drv` and `frc`. -/
def bankH (l drv frc ρ T y : ℝ) : ℝ :=
  (if y - T * (⌊(y - drv) / T⌋ : ℤ) < frc then -l else l - ρ) - (⌊(y - drv) / T⌋ : ℤ) * ρ

theorem exists_side {k : ℝ} (hk : 0 < k) {b : Steps} (hb : b.valid) {drv frc ρ T lo hi : ℝ}
    (hρ : 0 < ρ) (hT : 0 < T)
    (hval : ∀ t, t ∉ b.changes → b.value t = bankH (lam k) drv frc ρ T (max lo (min hi (-t))))
    {x θ : ℝ} (hready : (b.word k x θ).ready) :
    ∃ s : Side, ∀ r : ℝ, 0 ≤ r → -2 < (b.word k x θ).cum s.opp r := by
  have hl : 0 < lam k := by
    change 0 < InteractingSLE.sleLambda k
    unfold InteractingSLE.sleLambda
    exact div_pos Real.pi_pos (Real.sqrt_pos.2 hk)
  rw [N42_1Fin.ready_iff] at hready
  set l := lam k with hldef
  -- the two one-sided values at `x` satisfy the two ready inequalities
  have hR0 : -l < limR b.value x + θ * chi k := by
    have h := cum_right_lim hk hb x θ (le_refl (0 : ℝ))
    rw [zero_add, ← hldef] at h
    have h2 := hready.2 .right
    nlinarith [mul_pos hl (show (0 : ℝ) < (b.word k x θ).cum .right 0 + 2 by linarith)]
  have hL0 : limL b.value x + θ * chi k < l := by
    have h := cum_left_lim hk hb x θ (le_refl (0 : ℝ))
    rw [neg_zero, zero_add, ← hldef] at h
    have h2 := hready.2 .left
    nlinarith [mul_pos hl (show (0 : ℝ) < (b.word k x θ).cum .left 0 + 2 by linarith)]
  -- a bound for the values on one side gives that side
  have hright : ∀ m : ℝ, -l < m + θ * chi k → (∀ z, x < z → z ∉ b.changes → m ≤ b.value z) →
      ∃ s : Side, ∀ r : ℝ, 0 ≤ r → -2 < (b.word k x θ).cum s.opp r := by
    intro m hm hbd
    refine ⟨.left, fun r hr => ?_⟩
    change -2 < (b.word k x θ).cum .right r
    have h := cum_right_lim hk hb x θ hr
    rw [← hldef] at h
    have hge : m ≤ limR b.value (r + x) := by
      obtain ⟨z, h1, h2⟩ := ((eventually_limR hb (r + x)).and self_mem_nhdsWithin).exists
      have hz : r + x < z := h2
      rw [← h1.2]
      exact hbd z (by linarith) h1.1
    by_contra hc
    have : l * (1 + (b.word k x θ).cum .right r) ≤ -l := by
      nlinarith [mul_nonneg hl.le (show (0 : ℝ) ≤ -2 - (b.word k x θ).cum .right r by linarith)]
    linarith
  have hleft : ∀ M : ℝ, M + θ * chi k < l → (∀ z, z < x → z ∉ b.changes → b.value z ≤ M) →
      ∃ s : Side, ∀ r : ℝ, 0 ≤ r → -2 < (b.word k x θ).cum s.opp r := by
    intro M hM hbd
    refine ⟨.right, fun r hr => ?_⟩
    change -2 < (b.word k x θ).cum .left r
    have h := cum_left_lim hk hb x θ hr
    rw [← hldef] at h
    have hle : limL b.value (-r + x) ≤ M := by
      obtain ⟨z, h1, h2⟩ := ((eventually_limL hb (-r + x)).and self_mem_nhdsWithin).exists
      have hz : z < -r + x := h2
      rw [← h1.2]
      exact hbd z (by linarith) h1.1
    by_contra hc
    have : l ≤ -l * (1 + (b.word k x θ).cum .left r) := by
      nlinarith [mul_nonneg hl.le (show (0 : ℝ) ≤ -2 - (b.word k x θ).cum .left r by linarith)]
    linarith
  -- shape of the height
  set n : ℝ → ℤ := fun y => ⌊(y - drv) / T⌋ with hn
  set low : ℝ → Prop := fun y => y - T * (n y : ℝ) < frc with hlow
  have hH : ∀ y, bankH l drv frc ρ T y = (if low y then -l else l - ρ) - (n y : ℝ) * ρ :=
    fun y => rfl
  have nmono : ∀ {y y' : ℝ}, y ≤ y' → n y ≤ n y' := fun h =>
    Int.floor_le_floor (div_le_div_of_nonneg_right (by linarith) hT.le)
  have nstep : ∀ {y y' : ℝ}, n y < n y' → (n y : ℝ) * ρ + ρ ≤ (n y' : ℝ) * ρ := by
    intro y y' h
    have h' : (n y : ℝ) + 1 ≤ (n y' : ℝ) := by exact_mod_cast h
    nlinarith [mul_le_mul_of_nonneg_right h' hρ.le]
  have lowdown : ∀ {y y' : ℝ}, y ≤ y' → n y = n y' → low y' → low y := by
    intro y y' h e h'
    simp only [hlow] at h' ⊢
    rw [e]
    linarith
  have vals : ∀ y, bankH l drv frc ρ T y = -l - (n y : ℝ) * ρ ∨
      bankH l drv frc ρ T y = l - ρ - (n y : ℝ) * ρ := fun y => by
    rw [hH]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  have vlow : ∀ {y}, low y → bankH l drv frc ρ T y = -l - (n y : ℝ) * ρ := fun h => by
    rw [hH, if_pos h]
  have vup : ∀ {y}, ¬low y → bankH l drv frc ρ T y = l - ρ - (n y : ℝ) * ρ := fun h => by
    rw [hH, if_neg h]
  -- generic points on both sides of `x`
  obtain ⟨u, hu, hR⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (eventually_limR hb x)
  obtain ⟨v, hv, hL⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 (eventually_limL hb x)
  have hu' : x < u := hu
  have hv' : v < x := hv
  obtain ⟨z0, hz0, hz0u⟩ := exists_between hu'
  obtain ⟨z1, hvz1, hz1⟩ := exists_between hv'
  have h0 := hR ⟨hz0, hz0u⟩
  have h1 := hL ⟨hvz1, hz1⟩
  set cl : ℝ → ℝ := fun t => max lo (min hi (-t)) with hcl
  have clmono : ∀ {s t : ℝ}, s ≤ t → cl t ≤ cl s := fun h =>
    max_le_max le_rfl (min_le_min le_rfl (neg_le_neg h))
  set ym := cl z0 with hym
  set yp := cl z1 with hyp
  have hmp : ym ≤ yp := clmono (by linarith)
  have eR : limR b.value x = bankH l drv frc ρ T ym := by
    rw [← h0.2]
    exact hval z0 h0.1
  have eL : limL b.value x = bankH l drv frc ρ T yp := by
    rw [← h1.2]
    exact hval z1 h1.1
  rw [eR] at hR0
  rw [eL] at hL0
  have hbR : ∀ m : ℝ, m ≤ bankH l drv frc ρ T ym → (∀ y ≤ ym, m ≤ bankH l drv frc ρ T y) →
      ∀ z, x < z → z ∉ b.changes → m ≤ b.value z := by
    intro m hm hbd z hz hzc
    by_cases h : z0 ≤ z
    · rw [hval z hzc]
      exact hbd _ (clmono h)
    · rw [(hR ⟨hz, (not_le.1 h).trans hz0u⟩).2, eR]
      exact hm
  have hbL : ∀ M : ℝ, bankH l drv frc ρ T yp ≤ M → (∀ y, yp ≤ y → bankH l drv frc ρ T y ≤ M) →
      ∀ z, z < x → z ∉ b.changes → b.value z ≤ M := by
    intro M hM hbd z hz hzc
    by_cases h : z ≤ z1
    · rw [hval z hzc]
      exact hbd _ (clmono h)
    · rw [(hL ⟨hvz1.trans (not_le.1 h), hz⟩).2, eL]
      exact hM
  by_cases hm : low ym
  · refine hright _ hR0 (hbR _ le_rfl fun y hy => ?_)
    rcases (nmono hy).lt_or_eq with h | h
    · have := nstep h
      rw [vlow hm]
      rcases vals y with e | e <;> rw [e] <;> linarith
    · rw [vlow hm, vlow (lowdown hy h hm), h]
  by_cases hp : ¬low yp
  · refine hleft _ hL0 (hbL _ le_rfl fun y hy => ?_)
    rcases (nmono hy).lt_or_eq with h | h
    · have := nstep h
      rw [vup hp]
      rcases vals y with e | e <;> rw [e] <;> linarith
    · have hy' : ¬low y := fun h' => hp (lowdown hy h h')
      rw [vup hp, vup hy', h]
  rw [not_not] at hp
  have hlt : n ym < n yp := (nmono hmp).lt_of_ne fun e => hm (lowdown hmp e hp)
  have hstep := nstep hlt
  rw [vup hm] at hR0
  rw [vlow hp] at hL0
  by_cases hθ : (n ym : ℝ) * ρ < θ * chi k
  · refine hright (min (-l - (n ym : ℝ) * ρ) (l - ρ - (n ym : ℝ) * ρ)) ?_
      (hbR _ ?_ fun y hy => ?_)
    · rcases min_choice (-l - (n ym : ℝ) * ρ) (l - ρ - (n ym : ℝ) * ρ) with e | e <;> rw [e] <;>
        linarith
    · rw [vup hm]
      exact min_le_right _ _
    · rcases (nmono hy).lt_or_eq with h | h
      · have := nstep h
        refine (min_le_left _ _).trans ?_
        rcases vals y with e | e <;> rw [e] <;> linarith
      · rcases vals y with e | e
        · rw [e, h]
          exact min_le_left _ _
        · rw [e, h]
          exact min_le_right _ _
  · have hθ' := not_lt.1 hθ
    refine hleft (max (-l - (n yp : ℝ) * ρ) (l - ρ - (n yp : ℝ) * ρ)) ?_
      (hbL _ ?_ fun y hy => ?_)
    · rcases max_choice (-l - (n yp : ℝ) * ρ) (l - ρ - (n yp : ℝ) * ρ) with e | e <;> rw [e] <;>
        linarith
    · rw [vlow hp]
      exact le_max_left _ _
    · rcases (nmono hy).lt_or_eq with h | h
      · have := nstep h
        rcases vals y with e | e
        · refine le_trans ?_ (le_max_left _ _)
          rw [e]
          linarith
        · refine le_trans ?_ (le_max_right _ _)
          rw [e]
          linarith
      · rcases vals y with e | e
        · rw [e, ← h]
          exact le_max_left _ _
        · rw [e, ← h]
          exact le_max_right _ _

end IGBlueprint.Lib.N79Hopp

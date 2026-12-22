import IGBlueprint.Lib.N43_3FinChoHit

/-!
# Node 43.3: the first time in `[q, ∞)` is a regular crossing

`ae_reaches`: the chord of a word whose right cumulatives are at least `avoid k` before `m`, above `-2` before `q`, and below
`avoid k` in total.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N43_3Fin.Cho

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin (StrandOK ae_strand)

variable {k m q : ℝ} {v : Word}

theorem ae_reaches (hk : flowing k) (hw : v.ready) (hc : ∀ s : Side, ∀ x ∈ s.ray, crit k < v.cum s |x|)
    (hm : 0 < m) (hmq : m < q) (hl : ∀ r, 0 ≤ r → -2 < v.cum .left r) (hr : ∀ r, 0 ≤ r → r < q → -2 < v.cum .right r)
    (hav : ∀ r, 0 ≤ r → r < m → avoid k ≤ v.cum .right r) (ht : v.total .right < avoid k) (S : Finset ℝ) :
    ∀ᵐ y ∂stageLaw k v, ∃ t, Reaches y m q S t := by
  have hq := hm.trans hmq
  have h1 : ∀ᵐ y ∂stageLaw k v, ∀ x ∈ insert m (insert q S), x ≠ 0 → realPt x ∉ y.path.trace := by
    refine (ae_ball_iff (Finset.countable_toSet _)).2 fun x _ => ?_
    by_cases hx : x = 0
    · exact .of_forall fun _ h => absurd hx h
    · filter_upwards [ae_miss_pt hk hw hc hx] with y hy _ using hy
  filter_upwards [h1, ae_strand hk hw hc, ae_meets hk hw hq hl hr ht] with y hS hy ⟨x, hx, hxt⟩
  have hcont : Continuous y.η := hy.reg.cont
  have h0 : y.η 0 = 0 := hy.reg.gen.1.1
  have hmiss : ∀ x ∈ insert m (insert q S), ∀ s : ℝ≥0, 0 < s → (s : ℝ≥0∞) ≤ y.life → y.η s ≠ (x : ℂ) := by
    intro x hx s hs hsl e
    by_cases hx0 : x = 0
    · have : s = 0 := hy.reg.inj hsl (zero_le : (0 : ℝ≥0∞) ≤ y.life) (by rw [e, hx0, Complex.ofReal_zero]; exact h0.symm)
      exact hs.ne' this
    · refine hS x hx hx0 ?_
      have := N42_1Fin.mem_path hy.reg.gen s
      rw [e] at this; exact this
  set T : Set ℝ≥0 := {t : ℝ≥0 | (t : ℝ≥0∞) ≤ y.life ∧ y.η t ∈ Complex.ofReal '' Ici q} with hT
  have hTc : IsClosed T :=
    (isClosed_le ENNReal.continuous_coe continuous_const).inter
      ((Complex.isometry_ofReal.isClosedEmbedding.isClosedMap _ isClosed_Ici).preimage hcont)
  have hTn : T.Nonempty := by
    obtain ⟨t, h2, h3⟩ := exists_time hy.reg.gen hxt
    exact ⟨t, h2, x, hx, h3.symm⟩
  have hL : IsLeast T (sInf T) := ⟨hTc.csInf_mem hTn (OrderBot.bddBelow _), fun t ht => csInf_le (OrderBot.bddBelow _) ht⟩
  obtain ⟨hTl, r, hrq, hre⟩ := hL.1
  have hpos : 0 < sInf T := by
    refine pos_iff_ne_zero.2 fun e => ?_
    rw [e, h0] at hre
    have : r = 0 := by exact_mod_cast hre
    exact absurd hrq (by rw [this]; exact not_le.2 hq)
  refine ⟨sInf T, hL, hpos, ?_, h0, hcont, hy.reg.inj.mono fun s hs => (ENNReal.coe_le_coe.2 hs.2).trans hTl, ?_, ?_⟩
  · rw [← hre, Complex.ofReal_re]
    refine lt_of_le_of_ne hrq fun e => ?_
    exact hmiss q (by simp) _ hpos hTl (by rw [e]; exact hre.symm)
  · intro s hs
    have hsl : (s : ℝ≥0∞) ≤ y.life := (ENNReal.coe_le_coe.2 hs.2.le).trans hTl
    have him := hy.reg.gen.2.1 s hsl
    rcases him.lt_or_eq with h | h
    · exact .inl h
    right
    have hx' : y.η s = (((y.η s).re : ℝ) : ℂ) := Complex.ext (by simp) (by simpa using h.symm)
    refine ⟨_, hx', ?_⟩
    set x' := (y.η s).re
    rcases lt_trichotomy x' 0 with h2 | h2 | h2
    · exact .inl h2
    · exfalso
      have : s = 0 := hy.reg.inj hsl (zero_le : (0 : ℝ≥0∞) ≤ y.life) (by rw [hx', h2, Complex.ofReal_zero]; exact h0.symm)
      exact hs.1.ne' this
    · right
      constructor
      · by_contra h3
        have h4 : x' ≠ m := fun e => hmiss m (by simp) s hs.1 hsl (by rw [hx', e])
        have h5 := (hy.visit s hs.1 hsl .right x' (by simpa [Side.ray, Side.sign] using h2) hx').2
        rw [abs_of_pos h2] at h5
        exact absurd h5 (not_lt.2 (hav x' h2.le (lt_of_le_of_ne (not_lt.1 h3) h4)))
      · by_contra h3
        exact absurd (hL.2 ⟨hsl, x', not_lt.1 h3, hx'.symm⟩) (not_le.2 hs.2)
  · intro s hs hs0 x hx
    exact hmiss x (by simp [hx]) s hs0 ((ENNReal.coe_le_coe.2 hs.2).trans hTl)

end IGBlueprint.Lib.N43_3Fin.Cho

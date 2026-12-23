import IGBlueprint.Lib.N65_1FinArmCon
import IGBlueprint.Lib.N65_1FinArmSmp
import IGBlueprint.Lib.N64_4FinHgt
import IGBlueprint.Lib.N63_3FinHos
import IGBlueprint.Lib.N77_3FinFirstSid

/-!
# Node 65.1, `ArmStep`: the height at a contact

`Cnt.place`: at a contact with a positive lap number the point of the chord is on the side opposite to the matching one, and the whole part of the number is the number of the turns which remain.
`Cnt.flat`: near the point of the chord the word is flat, with the height `λ - b` of the side `s`, where `b` is the gap; and `0 < b < 2 λ'` because the chord meets the line there.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N65_1Fin.ArmS

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (Slit width_pos)
open IGBlueprint.Lib.N64_4Fin (arr ht per_facts lam_dual arr_value)
open IGBlueprint.Lib.N63_3Fin (nmap nrun nwrd nlyr vv Oki nmap_vv lft Str)

variable {K : ℝ} {s e : Side} {a : Arrival} {Z : Curve} {Θ : ℝ → ℝ} {t v τ x₀ y₀ : ℝ} {j : ℕ}

theorem Cnt.place (h : N64_4Fin.Known K s e a Z) (C : Cnt a Θ t v j τ x₀ y₀) (hl : 0 < s.sign * coverLap v) :
    0 < s.opp.sign * x₀ ∧ ((⌊s.sign * coverLap v⌋ : ℤ) : ℝ) = lft a j x₀ ∧ s.opp.sign * a.chosen.sign * lft a j x₀ = lft a j x₀ := by
  have S := h.slit
  have hw := width_pos S
  have hj := C.hj
  have hO := C.oki
  have hoff := N63_3Fin.vv_off a j x₀
  have hs := N63_3Fin.sgn_mul a.chosen
  have hopp : a.chosen.opp.sign = -a.chosen.sign := by cases a.chosen <;> simp [Side.opp, Side.sign]
  have hfar := N63_3Fin.port_far a
  have hcast : ((a.turns - j : ℕ) : ℝ) = a.turns - j := by push_cast [Nat.cast_sub hj]; ring
  by_cases hc : a.chosen = s
  · -- the matching chord
    obtain ⟨-, hT⟩ := h.same hc
    have hj0 : j = 0 := by omega
    subst hj0
    have hlt : ¬ 0 < a.turns := by omega
    have hl0 : lft a 0 x₀ = 0 := by unfold lft; simp [hT]
    rw [hl0, mul_zero]
    rcases C.side with ⟨-, h2⟩ | ⟨h1, h2⟩
    · rw [hc, hT] at h2; push_cast at h2; linarith [h2.2]
    · rw [ite_eq_right hlt] at hoff
      have hfl : ⌊s.sign * coverLap v⌋ = 0 := Int.floor_eq_zero_iff.2 ⟨hl.le, by rw [hc, hT] at h2; push_cast at h2; linarith [h2.2]⟩
      refine ⟨?_, by rw [hfl]; simp, rfl⟩
      rw [hopp, hfar] at h1
      rw [← hc, hopp]
      have h3 : a.chosen.sign * (a.port a.chosen - a.chosen.sign * a.width) = a.chosen.sign * a.port a.chosen - a.width := by linear_combination -a.width * hs
      nlinarith
  · have hc' : a.chosen = s.opp := by cases hs : s <;> cases hc2 : a.chosen <;> simp_all [Side.opp]
    have hss : s.sign = -a.chosen.sign := by rw [hc']; cases s <;> simp [Side.opp, Side.sign]
    rw [← hc', hs, one_mul]
    rw [hss] at hl ⊢
    rcases C.side with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hpos : 0 < a.chosen.sign * (vv a j x₀ - a.port a.chosen) := by linarith
      rw [hoff] at hpos
      have hx : 0 < a.chosen.sign * x₀ ∧ (j < a.turns → a.chosen.sign * x₀ < a.width) := by
        split_ifs at hpos with hjt
        · rcases lt_or_gt_of_ne (hO hjt) with h3 | h3
          · refine ⟨?_, fun _ => h3⟩
            rw [div_pos_iff_of_pos_right (by linarith)] at hpos
            exact (pos_iff_pos_of_mul_pos hpos).1 hw
          · exfalso
            have : a.width * (a.chosen.sign * x₀) / (a.width - a.chosen.sign * x₀) < 0 := div_neg_of_pos_of_neg (by nlinarith) (by linarith)
            linarith
        · exact ⟨hpos, fun h => absurd h hjt⟩
      refine ⟨hx.1, ?_, rfl⟩
      have hfl : ⌊-a.chosen.sign * coverLap v⌋ = ((a.turns - j : ℕ) : ℤ) := Int.floor_eq_iff.2 (by
        rw [Int.cast_natCast, hcast]; constructor <;> linarith [h2.1, h2.2])
      rw [hfl, Int.cast_natCast]
      unfold lft
      rw [ite_eq_right fun h3 => absurd (hx.2 h3.1) (not_lt.2 h3.2.le), sub_zero]
    · have hjt : j < a.turns := by
        have : (0:ℝ) < a.turns - j := by linarith [h2.1]
        have : (j:ℝ) < a.turns := by linarith
        exact_mod_cast this
      have h3 : a.chosen.sign * (vv a j x₀ - a.port a.chosen) < -a.width := by
        rw [hopp, hfar] at h1
        have h3 : a.chosen.sign * (a.port a.chosen - a.chosen.sign * a.width) = a.chosen.sign * a.port a.chosen - a.width := by linear_combination -a.width * hs
        nlinarith
      rw [hoff, ite_eq_left hjt] at h3
      have hx : a.width < a.chosen.sign * x₀ := by
        by_contra hx
        have hx' : 0 < a.width - a.chosen.sign * x₀ := by
          rcases lt_or_gt_of_ne (hO hjt) with h4 | h4
          · linarith
          · exact absurd h4 hx
        rw [div_lt_iff₀ hx'] at h3
        nlinarith
      refine ⟨hw.trans hx, ?_, rfl⟩
      have hfl : ⌊-a.chosen.sign * coverLap v⌋ = ((a.turns - j : ℕ) : ℤ) - 1 := Int.floor_eq_iff.2 (by
        push_cast; rw [hcast]; constructor <;> linarith [h2.1, h2.2])
      rw [hfl]
      unfold lft
      rw [ite_eq_left ⟨hjt, hx⟩]; push_cast; ring

/-- The gap at a contact. -/
def gp (K : ℝ) (s e : Side) (l : ℝ) : ℝ := (N64_4Fin.mt s e + l) * period (dual K)

theorem Cnt.flat {g : HField} (hK : narrow K) (h : N64_4Fin.Known K s e (arr K s e g) Z) (C : Cnt (arr K s e g) Θ t v j τ x₀ y₀) (hl : 0 < s.sign * coverLap v)
    (hy : y₀ ≠ 0) {S₀ : Set N62_8Fin.Sample} {X : Stage}
    (St : Str (dual K) S₀ (nwrd (arr K s e g) j) (nlyr (arr K s e g) j) (nrun (arr K s e g) j) X) :
    let b := gp K s e ⌊s.sign * coverLap v⌋
    0 < b ∧ b < 2 * lam K ∧ ∃ R > 0, Flat (dual K) (nwrd (arr K s e g) j) x₀ R (s.sign * (lam (dual K) - b)) := by
  intro b
  set a := arr K s e g with ha
  have S := h.slit
  obtain ⟨p1, p2, p3, p4, p5, -⟩ := per_facts hK
  have hk : flowing a.k := N56_9Fin.flowing_dual hK.1
  have hbv : a.b.valid := N47_2Fin.outerSteps_valid K (s.rootWord K)
  obtain ⟨h1, h2, h3⟩ := C.place h hl
  have hx0 : x₀ ≠ 0 := fun e' => by rw [e', mul_zero] at h1; exact lt_irrefl _ h1
  -- the height of the slit
  obtain ⟨σ, hσ⟩ : ∃ σ : Side, σ.sign * a.port σ < σ.sign * vv a j x₀ := by
    rcases C.side with h4 | h4
    exacts [⟨_, h4.1⟩, ⟨_, h4.1⟩]
  have hpy : a.stem.hydroChart (realPt (vv a j x₀)) = realPt y₀ := by rw [← nmap_vv C.oki]; exact C.img
  have hD : ∀ᶠ v' in 𝓝 (vv a j x₀), a.slitData.value v' = ht K s e := by
    have h5 : (value (a.stem.hydroChart (realPt (vv a j x₀)))).re ≠ 0 := by rw [hpy]; exact fun h => hy (by rwa [show (value (realPt y₀)).re = y₀ from Complex.ofReal_re _] at h)
    filter_upwards [((N62_7Fin.re_cont S).continuousAt).eventually_ne h5, N63_3Fin.out_open a σ hσ] with v' h6 h7
    have h8 : v' < a.corners.1 ∨ a.corners.2 < v' := by
      cases σ with
      | left => left; simp only [Side.sign] at h7; show v' < a.port .left; linarith
      | right => right; simp only [Side.sign] at h7; show a.port .right < v'; linarith
    show (if _ then _ else _ : ℝ) = _
    rw [ite_eq_left h8]
    exact arr_value hK h6
  have hcum : ∀ᶠ y in 𝓝 x₀, 0 < s.opp.sign * y ∧ (nwrd a j).cum s.opp |y| = b / lam (dual K) - 2 := by
    filter_upwards [N63_3Fin.wgt hk hbv S s.opp C.oki h1 hD] with y hy
    refine ⟨hy.1, hy.2.trans ?_⟩
    rw [h3, show s.opp.sign * ht K s e = -(lam (dual K) - N64_4Fin.mt s e * period (dual K)) by unfold ht; cases s <;> simp [Side.opp, Side.sign]]
    show (_ + lft a j x₀ * period (dual K)) / lam (dual K) - 1 = _
    rw [show b = (N64_4Fin.mt s e + lft a j x₀) * period (dual K) by rw [← h2]; rfl]
    field_simp; ring
  have hl0 : 0 ≤ ((⌊s.sign * coverLap v⌋ : ℤ) : ℝ) := by exact_mod_cast Int.floor_nonneg.2 hl.le
  have hmt : 0 < N64_4Fin.mt s e := by unfold N64_4Fin.mt; split_ifs <;> norm_num
  refine ⟨mul_pos (by linarith) p2, ?_, ?_⟩
  · by_contra hcon
    refine N63_3Fin.no_avoid St C.hτ C.run hcum ?_
    have h4 : 2 * lam K = dual K / 2 * lam (dual K) := by rw [lam_dual hK, p3]; ring
    unfold avoid
    rw [not_lt, h4] at hcon
    have := (le_div_iff₀ p1).2 hcon
    linarith
  · have hmk : ∀ᶠ y in 𝓝 x₀, y ∉ (nwrd a j).marks := by
      filter_upwards [(N63_3Fin.oki_near C.oki).and (((N63_3Fin.vv_cont C.oki).tendsto.eventually hD.eventually_nhds).and (eventually_ne_nhds hx0))] with y hy'
      exact N63_3Fin.nwrd_mark (N62_7Fin.data_valid S hbv j) hy'.2.2 (N63_3Fin.data_near hy'.1.1 hy'.2.1)
    obtain ⟨R, hR, hball⟩ := Metric.eventually_nhds_iff.1 (hcum.and hmk)
    refine ⟨R, hR, hR, fun y hy' => ?_⟩
    obtain ⟨⟨h5, h6⟩, h7⟩ := hball (show dist y x₀ < R by rwa [Real.dist_eq])
    refine ⟨h7, ?_⟩
    rw [N77_3Fin.Sup.heights_cum St.legal.1 h5 h7, h6]
    rw [show s.opp.sign = -s.sign by cases s <;> simp [Side.opp, Side.sign]]
    field_simp; ring

end IGBlueprint.Lib.N65_1Fin.ArmS

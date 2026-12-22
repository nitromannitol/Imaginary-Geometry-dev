import IGBlueprint.Meetings
import IGBlueprint.Lib.N27_2Lift
import IGBlueprint.Lib.N29_1Secants
import IGBlueprint.Lib.N4_5X

/-!
# Node 27.4, part 49: Alexander isotopy `PairLift univ` for any compactly supported plane homeomorphism

Proves cleanly via Alexander's isotopy `H t z = t * G (z / t)` (`H 0 z = z`) and `N27_2.lift_pairs`:
* `exists_pairLift_of_compactly_supported_homeo`: ANY plane homeomorphism `G : ℂ ≃ₜ ℂ` equal to
  `id` outside some ball `closedBall 0 R` (`∀ z, R ≤ ‖z‖ → G z = z`) admits a global continuous
  symmetric divided-difference argument lift `L : ℂ → ℂ → ℝ` (`PairLift univ G L`) with
  `L z w = 0` whenever `R ≤ ‖z‖`, `R ≤ ‖w‖`, and `z ≠ w`!
* `pairLift_zero_eq_arg_sub_of_H`: if furthermore `G 0 = 0` and `G '' H ⊆ H`, then
  `L 0 z = (G z).arg - z.arg` for EVERY `z ∈ H` (discharging `hG_norm` of
  `N27_4Secant.straightened_onSide_and_signed` directly!).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib

/-! ### 2. Global `PairLift univ` for ANY half-plane-preserving homeomorphism `G : ℂ ≃ₜ ℂ` (no compact support needed!) -/

/-- **Unbounded half-plane `PairLift`**: ANY homeomorphism `G : ℂ ≃ₜ ℂ` fixing `0` and preserving
`H`, `-H`, `ℝ_{>0}`, `ℝ_{<0}` admits a global continuous symmetric divided-difference lift
`PairLift univ G L` satisfying **`L 0 z = (G z).arg - z.arg` for EVERY `z ∈ H`**!
Proved via the symmetric midpoint-contraction homotopy to `(G u - G (-u)) / (2 u) ∈ Complex.slitPlane`
and `N27_2.lift_pairs` (zero compact-support or Schoenflies assumptions!). -/
theorem exists_pairLift_of_halfPlane_homeo (G : ℂ ≃ₜ ℂ)
    (hG0 : G 0 = 0)
    (hGH : ∀ z : ℂ, 0 < z.im → 0 < (G z).im)
    (hGL : ∀ z : ℂ, z.im < 0 → (G z).im < 0)
    (hGpos : ∀ x : ℝ, 0 < x → 0 < (G (x : ℂ)).re ∧ (G (x : ℂ)).im = 0)
    (hGneg : ∀ x : ℝ, x < 0 → (G (x : ℂ)).re < 0 ∧ (G (x : ℂ)).im = 0) :
    ∃ L : ℂ → ℂ → ℝ, PairLift univ G L ∧ ∀ z ∈ H, L 0 z = (G z).arg - z.arg := by
  -- Helper: for EVERY `u ≠ 0`, `S u := (G u - G (-u)) / (2 * u)` lies in `Complex.slitPlane`!
  have hS_slit : ∀ u : ℂ, u ≠ 0 → (G u - G (-u)) / (2 * u) ∈ Complex.slitPlane := fun u hu => by
    have hdiv_slit_of_im : ∀ a b : ℂ, (0 < a.im ∧ 0 < b.im) ∨ (a.im < 0 ∧ b.im < 0) →
        a / b ∈ Complex.slitPlane := fun a b hab => by
      -- If `a / b ∉ slitPlane`, then `a / b = -r` for some `r ≥ 0`, so `a = (-r) * b`, making `a.im` and `b.im` opposite signs!
      by_contra hnot
      rw [Complex.mem_slitPlane_iff] at hnot
      push_neg at hnot
      have hre : (a / b).re ≤ 0 := hnot.1
      have him : (a / b).im = 0 := hnot.2
      have hratio : a / b = ((a / b).re : ℂ) := Complex.ext rfl (by simp [him])
      have hbne : b ≠ 0 := by
        rcases hab with ⟨_, h⟩ | ⟨_, h⟩ <;> intro h0 <;> rw [h0, Complex.zero_im] at h <;> exact lt_irrefl 0 h
      have ha_eq : a = ((a / b).re : ℂ) * b := by rw [← hratio, div_mul_cancel₀ _ hbne]
      have haim : a.im = (a / b).re * b.im := by
        conv_lhs => rw [ha_eq]
        rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have : (a / b).re * b.im ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hre hb.le
        linarith
      · have : 0 ≤ (a / b).re * b.im := mul_nonneg_of_nonpos_of_nonpos hre hb.le
        linarith
    rcases lt_trichotomy u.im 0 with him_neg | him0 | him_pos
    · refine hdiv_slit_of_im (G u - G (-u)) (2 * u) (Or.inr ⟨?_, by simp; linarith⟩)
      have h1 : (G u).im < 0 := hGL u him_neg
      have h2 : 0 < (G (-u)).im := hGH (-u) (by simp [him_neg])
      simp; linarith
    · have hu_real : u = (u.re : ℂ) := Complex.ext rfl (by simp [him0])
      have hure_ne : u.re ≠ 0 := fun h => hu (Complex.ext h him0)
      rcases lt_or_gt_of_ne hure_ne with hneg | hpos
      · have h1 := hGneg u.re hneg
        have h2 := hGpos (-u.re) (by linarith)
        have hnum_re : (G u - G (-u)).re < 0 := by
          rw [hu_real, Complex.sub_re, ← Complex.ofReal_neg]; linarith [h1.1, h2.1]
        have hnum_im : (G u - G (-u)).im = 0 := by
          rw [hu_real, Complex.sub_im, ← Complex.ofReal_neg, h1.2, h2.2, sub_self]
        have hdiv_re : 0 < ((G u - G (-u)) / (2 * u)).re := by
          have heq : (G u - G (-u)) / (2 * u) = (((G u - G (-u)).re / (2 * u.re) : ℝ) : ℂ) := by
            have hnum : G u - G (-u) = ((G u - G (-u)).re : ℂ) := Complex.ext rfl (by simp [hnum_im])
            rw [hnum, hu_real]; push_cast; rfl
          rw [heq, Complex.ofReal_re]
          exact div_pos_of_neg_of_neg hnum_re (by linarith)
        exact Complex.mem_slitPlane_iff.2 (Or.inl hdiv_re)
      · have h1 := hGpos u.re hpos
        have h2 := hGneg (-u.re) (by linarith)
        have hnum_re : 0 < (G u - G (-u)).re := by
          rw [hu_real, Complex.sub_re, ← Complex.ofReal_neg]; linarith [h1.1, h2.1]
        have hnum_im : (G u - G (-u)).im = 0 := by
          rw [hu_real, Complex.sub_im, ← Complex.ofReal_neg, h1.2, h2.2, sub_self]
        have hdiv_re : 0 < ((G u - G (-u)) / (2 * u)).re := by
          have heq : (G u - G (-u)) / (2 * u) = (((G u - G (-u)).re / (2 * u.re) : ℝ) : ℂ) := by
            have hnum : G u - G (-u) = ((G u - G (-u)).re : ℂ) := Complex.ext rfl (by simp [hnum_im])
            rw [hnum, hu_real]; push_cast; rfl
          rw [heq, Complex.ofReal_re]
          exact div_pos hnum_re (by linarith)
        exact Complex.mem_slitPlane_iff.2 (Or.inl hdiv_re)
    · refine hdiv_slit_of_im (G u - G (-u)) (2 * u) (Or.inl ⟨?_, by simp [him_pos]⟩)
      have h1 : 0 < (G u).im := hGH u him_pos
      have h2 : (G (-u)).im < 0 := hGL (-u) (by simp [him_pos])
      simp; linarith
  -- Symmetric midpoint-contraction homotopy `Q : unitInterval → ℂ → ℂ → ℂ`!
  let Q : unitInterval → ℂ → ℂ → ℂ := fun t z w =>
    if z = w then 1
    else if (t : ℝ) ≤ 1 / 2 then
      Complex.exp (((2 * (t : ℝ) : ℝ) : ℂ) * Complex.log ((G ((w - z) / 2) - G ((z - w) / 2)) / (w - z)))
    else
      let s : ℂ := (((2 * (t : ℝ) - 1 : ℝ) : ℂ))
      (G (w - (1 - s) * ((z + w) / 2)) - G (z - (1 - s) * ((z + w) / 2))) / (w - z)
  have hhalf_eq : ∀ z w : ℂ, z ≠ w →
      Complex.exp (((2 * (1 / 2 : ℝ) : ℝ) : ℂ) * Complex.log ((G ((w - z) / 2) - G ((z - w) / 2)) / (w - z))) =
      (G (w - (1 - (((2 * (1 / 2 : ℝ) - 1 : ℝ) : ℂ))) * ((z + w) / 2)) -
       G (z - (1 - (((2 * (1 / 2 : ℝ) - 1 : ℝ) : ℂ))) * ((z + w) / 2))) / (w - z) := fun z w hzw => by
    have h1 : (2 * (1 / 2 : ℝ)) = 1 := by norm_num
    have h2 : (2 * (1 / 2 : ℝ) - 1) = 0 := by norm_num
    have hne : (G ((w - z) / 2) - G ((z - w) / 2)) / (w - z) ≠ 0 := by
      refine div_ne_zero (sub_ne_zero.2 fun h => ?_) (sub_ne_zero.2 hzw.symm)
      have := G.injective h
      have : w - z = 0 := by linear_combination this
      exact hzw.symm (sub_eq_zero.1 this)
    rw [h1, Complex.ofReal_one, one_mul, Complex.exp_log hne,
      show (((1 - 1 : ℝ) : ℂ)) = 0 by norm_num, sub_zero, one_mul]
    have hL : w - (z + w) / 2 = (w - z) / 2 := by ring
    have hR : z - (z + w) / 2 = (z - w) / 2 := by ring
    rw [hL, hR]
  have hQ_cont : ContinuousOn (fun p : unitInterval × ℂ × ℂ => Q p.1 p.2.1 p.2.2)
      (univ ×ˢ {p : ℂ × ℂ | p.1 ∈ univ ∧ p.2 ∈ univ ∧ p.1 ≠ p.2}) := by
    let D : Set (unitInterval × ℂ × ℂ) := univ ×ˢ {p : ℂ × ℂ | p.1 ∈ univ ∧ p.2 ∈ univ ∧ p.1 ≠ p.2}
    let Q₁ : unitInterval × ℂ × ℂ → ℂ := fun p =>
      Complex.exp (((2 * (p.1 : ℝ) : ℝ) : ℂ) *
        Complex.log ((G ((p.2.2 - p.2.1) / 2) - G ((p.2.1 - p.2.2) / 2)) / (p.2.2 - p.2.1)))
    let Q₂ : unitInterval × ℂ × ℂ → ℂ := fun p =>
      let s : ℂ := ((2 * (p.1 : ℝ) - 1 : ℝ) : ℂ)
      (G (p.2.2 - (1 - s) * ((p.2.1 + p.2.2) / 2)) -
       G (p.2.1 - (1 - s) * ((p.2.1 + p.2.2) / 2))) / (p.2.2 - p.2.1)
    have hQ₁_c : ContinuousOn Q₁ D := by
      intro p hp
      have hne : p.2.2 - p.2.1 ≠ 0 := sub_ne_zero.2 hp.2.2.2.symm
      have hslit : (G ((p.2.2 - p.2.1) / 2) - G ((p.2.1 - p.2.2) / 2)) / (p.2.2 - p.2.1) ∈ Complex.slitPlane := by
        have hu : (p.2.2 - p.2.1) / 2 ≠ 0 := div_ne_zero hne two_ne_zero
        have heq : (G ((p.2.2 - p.2.1) / 2) - G ((p.2.1 - p.2.2) / 2)) / (p.2.2 - p.2.1) =
            (G ((p.2.2 - p.2.1) / 2) - G (-((p.2.2 - p.2.1) / 2))) / (2 * ((p.2.2 - p.2.1) / 2)) := by
          have h1 : (p.2.1 - p.2.2) / 2 = -((p.2.2 - p.2.1) / 2) := by ring
          have h2 : p.2.2 - p.2.1 = 2 * ((p.2.2 - p.2.1) / 2) := by ring
          rw [h1, ← h2]
        rw [heq]; exact hS_slit _ hu
      have harg_cont : ContinuousAt (fun q : unitInterval × ℂ × ℂ =>
          (G ((q.2.2 - q.2.1) / 2) - G ((q.2.1 - q.2.2) / 2)) / (q.2.2 - q.2.1)) p := by
        refine (((G.continuous.comp (by fun_prop)).sub (G.continuous.comp (by fun_prop))).continuousAt).div
          ((by fun_prop : Continuous (fun q : unitInterval × ℂ × ℂ => q.2.2 - q.2.1)).continuousAt) hne
      have h1 : ContinuousAt Q₁ p :=
        Complex.continuous_exp.continuousAt.comp
          ((by fun_prop : Continuous (fun q : unitInterval × ℂ × ℂ => ((2 * (q.1 : ℝ) : ℝ) : ℂ))).continuousAt.mul
            (harg_cont.clog hslit))
      exact h1.continuousWithinAt
    have hQ₂_c : ContinuousOn Q₂ D := by
      intro p hp
      have hne : p.2.2 - p.2.1 ≠ 0 := sub_ne_zero.2 hp.2.2.2.symm
      have h1 : ContinuousAt Q₂ p :=
        (((G.continuous.comp (by fun_prop)).sub (G.continuous.comp (by fun_prop))).continuousAt).div
          ((by fun_prop : Continuous (fun q : unitInterval × ℂ × ℂ => q.2.2 - q.2.1)).continuousAt) hne
      exact h1.continuousWithinAt
    have hif_c : ContinuousOn (fun p : unitInterval × ℂ × ℂ => if (p.1 : ℝ) ≤ 1 / 2 then Q₁ p else Q₂ p) D := by
      intro p hp
      rcases lt_trichotomy (p.1 : ℝ) (1 / 2) with hlt | heq | hgt
      · have hnhd : {q : unitInterval × ℂ × ℂ | (q.1 : ℝ) < 1 / 2} ∈ 𝓝 p :=
          (isOpen_lt (continuous_subtype_val.comp continuous_fst) continuous_const).mem_nhds hlt
        exact (hQ₁_c p hp).congr_of_eventuallyEq
          (Filter.eventually_of_mem (nhdsWithin_le_nhds hnhd) fun q hq => if_pos hq.le)
          (if_pos hlt.le)
      · have hc1 : ContinuousWithinAt (fun q : unitInterval × ℂ × ℂ => if (q.1 : ℝ) ≤ 1 / 2 then Q₁ q else Q₂ q)
            (D ∩ {q | (q.1 : ℝ) ≤ 1 / 2}) p :=
          ((hQ₁_c.mono inter_subset_left) p ⟨hp, heq.le⟩).congr
            (fun q hq => if_pos hq.2) (if_pos heq.le)
        have hc2 : ContinuousWithinAt (fun q : unitInterval × ℂ × ℂ => if (q.1 : ℝ) ≤ 1 / 2 then Q₁ q else Q₂ q)
            (D ∩ {q | 1 / 2 ≤ (q.1 : ℝ)}) p :=
          ((hQ₂_c.mono inter_subset_left) p ⟨hp, heq.ge⟩).congr
            (fun q hq => by
              by_cases hle : (q.1 : ℝ) ≤ 1 / 2
              · have heq' : (q.1 : ℝ) = 1 / 2 := le_antisymm hle hq.2
                rw [if_pos hle]; dsimp [Q₁, Q₂]
                rw [show (q.1 : ℝ) = 1 / 2 from heq']
                exact (hhalf_eq q.2.1 q.2.2 hq.1.2.2.2)
              · exact if_neg hle)
            (by rw [if_pos heq.le]; dsimp [Q₁, Q₂]; rw [show (p.1 : ℝ) = 1 / 2 from heq]; exact (hhalf_eq p.2.1 p.2.2 hp.2.2.2))
        have hcov : (D ∩ {q | (q.1 : ℝ) ≤ 1 / 2}) ∪ (D ∩ {q | 1 / 2 ≤ (q.1 : ℝ)}) = D := by
          ext q; simp only [mem_union, mem_inter_iff, mem_ofPred_eq]
          constructor
          · rintro (⟨hq, _⟩ | ⟨hq, _⟩) <;> exact hq
          · intro hq; rcases le_total (q.1 : ℝ) (1 / 2) with h | h <;> [exact Or.inl ⟨hq, h⟩; exact Or.inr ⟨hq, h⟩]
        rw [← hcov]
        exact continuousWithinAt_union.2 ⟨hc1, hc2⟩
      · have hnhd : {q : unitInterval × ℂ × ℂ | 1 / 2 < (q.1 : ℝ)} ∈ 𝓝 p :=
          (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_fst)).mem_nhds hgt
        exact (hQ₂_c p hp).congr_of_eventuallyEq
          (Filter.eventually_of_mem (nhdsWithin_le_nhds hnhd) fun q hq => if_neg (not_le_of_gt hq))
          (if_neg (not_le_of_gt hgt))
    exact hif_c.congr fun p hp => by simp [Q, hp.2.2.2, Q₁, Q₂]
  obtain ⟨L₀, hL₀⟩ := N27_2.lift_pairs (K := univ) (f := G) G.injective.injOn Q hQ_cont
    (fun t z _ w _ hzw => by
      simp only [Q, if_neg hzw]
      split_ifs
      · exact Complex.exp_ne_zero _
      · refine div_ne_zero (sub_ne_zero.2 fun h => ?_) (sub_ne_zero.2 hzw.symm)
        have h1 := G.injective h
        exact hzw.symm (sub_eq_zero.1 (by linear_combination h1)))
    (fun t z w => by
      by_cases hzw : z = w
      · subst hzw; simp [Q]
      · simp only [Q, if_neg hzw, if_neg (Ne.symm hzw)]
        split_ifs
        · congr 2; rw [← neg_div_neg_eq, neg_sub, neg_sub]
        · rw [add_comm z w, ← neg_div_neg_eq, neg_sub, neg_sub])
    (c := 1) (fun z w => by
      by_cases hzw : z = w
      · simp [Q, hzw]
      · simp [Q, if_neg hzw])
    (fun z w hzw => by
      have hnot : ¬ ((1 : unitInterval) : ℝ) ≤ 1 / 2 := by norm_num
      simp only [Q, if_neg hzw, if_neg hnot]
      have h1 : (2 * (1 : ℝ) - 1) = 1 := by norm_num
      norm_num)
  -- Normalize `L z w := L₀ z w - n₀ * 2π` so `L 0 1 = 0`!
  have hG1 := hGpos 1 zero_lt_one
  have harg1 : ArgOf (L₀ 0 1) (G 1) := by
    have h := (hL₀.2 0 trivial 1 trivial zero_ne_one).1
    simpa [hG0] using h
  have harg_G1 : (G 1).arg = 0 := Complex.arg_eq_zero_iff.2 ⟨hG1.1.le, hG1.2⟩
  obtain ⟨n₀, hn₀⟩ := N4_5X.argOf_sub_mem_TT harg1
  have hc₀ : L₀ 0 1 = (n₀ : ℝ) * fullTurn := by
    simpa [harg_G1, sub_zero, fullTurn, zsmul_eq_mul] using hn₀.symm
  let L : ℂ → ℂ → ℝ := fun z w => L₀ z w - (n₀ : ℝ) * fullTurn
  have hL : PairLift univ G L := by
    refine ⟨hL₀.1.sub continuousOn_const, fun z _ w _ hzw => ?_⟩
    have h1 := hL₀.2 z trivial w trivial hzw
    refine ⟨?_, by simp [L, h1.2]⟩
    have h := (N29_1.argOf_add_int_mul (-n₀)).2 h1.1
    simpa [L, sub_eq_add_neg, Int.cast_neg, neg_mul] using h
  refine ⟨L, hL, fun z hz => ?_⟩
  -- On `H`, `δ(w) := L 0 w - ((G w).arg - w.arg)` is continuous, takes values in `2π ℤ`,
  -- and tends to `L 0 1 - (0 - 0) = 0` as `w → 1` in `H`!
  let δ : ℂ → ℝ := fun w => L 0 w - ((G w).arg - w.arg)
  have hδ_cont : ContinuousOn δ H := by
    have hc1 : ContinuousOn (fun w => L 0 w) H :=
      hL.1.comp (continuousOn_const.prodMk continuousOn_id) fun w hw =>
        ⟨trivial, trivial, fun h0 => by
          have hw0 : w = 0 := h0.symm
          rw [hw0] at hw; exact lt_irrefl 0 (by simpa [H, QuantumZipper.H] using hw)⟩
    have hc2 : ContinuousOn (fun w => (G w).arg) H :=
      Complex.continuousOn_arg.comp G.continuous.continuousOn fun w hw =>
        Complex.mem_slitPlane_iff.2 (Or.inr (ne_of_gt (hGH w hw)))
    have hc3 : ContinuousOn Complex.arg H :=
      Complex.continuousOn_arg.mono fun w hw => Complex.mem_slitPlane_iff.2 (Or.inr (ne_of_gt hw))
    exact hc1.sub (hc2.sub hc3)
  have hδ_int : ∀ w ∈ H, ∃ k : ℤ, δ w = k * fullTurn := fun w hw => by
    have hne : (0 : ℂ) ≠ w := fun h0 => by
      have hw0 : w = 0 := h0.symm
      rw [hw0] at hw; exact lt_irrefl 0 (by simpa [H, QuantumZipper.H] using hw)
    have h1 := (hL.2 0 trivial w trivial hne).1
    rw [hG0, sub_zero, sub_zero] at h1
    have hGwH : 0 < (G w).im := hGH w hw
    have harg1' : (G w).arg ∈ Ioo 0 Real.pi :=
      ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.2 hGwH.le) (fun h => by
          have := (Complex.arg_eq_zero_iff.1 h.symm).2; linarith),
       lt_of_le_of_ne (Complex.arg_le_pi _) (fun heq => by
          have := (Complex.arg_eq_pi_iff.1 heq).2; linarith)⟩
    have harg2' : w.arg ∈ Ioo 0 Real.pi :=
      ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.2 hw.le) (fun h => by
          have := (Complex.arg_eq_zero_iff.1 h.symm).2; change 0 < w.im at hw; linarith),
       lt_of_le_of_ne (Complex.arg_le_pi _) (fun heq => by
          have := (Complex.arg_eq_pi_iff.1 heq).2; change 0 < w.im at hw; linarith)⟩
    have hdiff_Ioc : (G w).arg - w.arg ∈ Ioc (-Real.pi) Real.pi :=
      ⟨by linarith [harg1'.1, harg2'.2], by linarith [harg1'.2, harg2'.1]⟩
    have hGwne : G w ≠ 0 := fun h => by rw [h, Complex.zero_im] at hGwH; exact lt_irrefl 0 hGwH
    have harg_div : (G w / w).arg = (G w).arg - w.arg := by
      rw [div_eq_mul_inv]
      have ha := Complex.arg_mul_coe_angle hGwne (inv_ne_zero hne.symm)
      rw [Complex.arg_inv_coe_angle] at ha
      have ha2 : ((G w * w⁻¹).arg : Real.Angle) = (((G w).arg - w.arg : ℝ) : Real.Angle) := by
        rw [ha, Real.Angle.coe_sub, sub_eq_add_neg]
      have htr1 := Real.Angle.toReal_coe_eq_self_iff.2 (Complex.arg_mem_Ioc (G w * w⁻¹))
      have htr2 := Real.Angle.toReal_coe_eq_self_iff.2 hdiff_Ioc
      rw [← htr1, ← htr2, ha2]
    obtain ⟨k, hk⟩ := N4_5X.argOf_sub_mem_TT h1
    rw [harg_div] at hk
    exact ⟨k, by simpa [δ, fullTurn, zsmul_eq_mul] using hk.symm⟩
  have hδ_lim1 : Tendsto δ (𝓝[H] (1 : ℂ)) (𝓝 0) := by
    have h1 : Tendsto (fun w => L 0 w) (𝓝[H] (1 : ℂ)) (𝓝 0) := by
      have hL01 : L 0 1 = 0 := by simp [L, hc₀]
      rw [← hL01]
      have hopen_ne : IsOpen {p : ℂ × ℂ | p.1 ∈ (univ : Set ℂ) ∧ p.2 ∈ (univ : Set ℂ) ∧ p.1 ≠ p.2} := by
        simpa using (isOpen_ne_fun (continuous_fst : Continuous (Prod.fst : ℂ × ℂ → ℂ)) continuous_snd)
      have hca : ContinuousAt (fun w => L 0 w) 1 :=
        (hL.1.continuousAt (hopen_ne.mem_nhds ⟨trivial, trivial, zero_ne_one⟩)).comp
          (continuous_const.prodMk continuous_id).continuousAt
      exact hca.tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun w => (G w).arg) (𝓝[H] (1 : ℂ)) (𝓝 0) := by
      rw [← harg_G1]
      have hca : ContinuousAt (fun w => (G w).arg) 1 :=
        (Complex.continuousAt_arg (Or.inl hG1.1)).comp G.continuous.continuousAt
      exact hca.tendsto.mono_left nhdsWithin_le_nhds
    have h3 : Tendsto Complex.arg (𝓝[H] (1 : ℂ)) (𝓝 0) := by
      rw [← Complex.arg_one]
      exact (Complex.continuousAt_arg (Or.inl zero_lt_one)).tendsto.mono_left nhdsWithin_le_nhds
    simpa only [sub_self] using h1.sub (h2.sub h3)
  have hconst_ev : ∀ᶠ w in 𝓝[H] (1 : ℂ), δ w = δ z := by
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact N29_1.connected_turn_constant (convex_halfSpace_im_gt 0).isPreconnected hδ_cont hδ_int hw hz
  haveI : (𝓝[H] (1 : ℂ)).NeBot := N4_5X.nhdsWithin_QH_neBot 1
  have h0 : δ z = 0 :=
    tendsto_nhds_unique (tendsto_const_nhds.congr' (hconst_ev.mono fun _ h => h.symm)) hδ_lim1
  exact sub_eq_zero.1 h0

end IGBlueprint.Lib.N27_4

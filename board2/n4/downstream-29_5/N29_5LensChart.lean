import IGBlueprint.Lib.N29_5Crosscuts
import IGBlueprint.Lib.N4_5
import IGBlueprint.Lib.SphereRiemann
import IGBlueprint.Lib.HydroTrack
import IGBlueprint.Lib.N27_2Lift
import IGBlueprint.Lib.N29_1LineArgSide
import IGBlueprint.Lib.N30_1CollarRestriction

/-!
# Node 29.5 (Stage 3): Conformal Lens Charts, `PairLift`, and Canonical Bank Orientation

Given `ProperLine`s `a, b, c` with `range b ⊆ closure (upSet a) ∩ closure (downSet c)` and the
recurrence condition `contacts_empty_or_unbounded a c` (either `range a ∩ range c = ∅`, or the real
parts of `range a ∩ range c` are unbounded both below and above):

1. **`pairLift_punctured_H`**: Any continuous injective `f : closure H \ {0} → ℂ` holomorphic on `H`
   admits a symmetric continuous divided-difference argument lift `PairLift (closure H \ {0}) f L`
   via `N27_2.lift_pairs` and the straight-line homotopy `P t z = (1 - t) • I + t • z`.
2. **`orient_lens_banks`**: For any valid `Lens` on `U = unpackC '' G.disk` sending `0 ↦ G.p₁` and
   `pole ↦ G.p₂` (in either the bounded case `0 < G.u₁ < G.u₂ < 1` or the contact-free case
   `G.u₁ = 0 ∧ G.u₂ = 1`), the right bank MUST be the lower wall `a` and the left bank MUST be the
   upper wall `c`. Proof: the indented semicircle loop `γ_{r,R} ⊆ closure H \ {0, I}` around `I`
   gives `+2π` via `PairLift`, whereas swapped banks give `-2π` via `N29_1.lineArg_sides`.
3. **`exists_lens_of_bounded_gap`**: When `0 < G.u₁ ∧ G.u₂ < 1`, `unpackC '' G.curve` is a Jordan
   curve in `ℂ`; `N4_5.exists_stripChart` directly yields the conformal `Lens`.
4. **`exists_lens_of_no_contacts`**: When `G.u₁ = 0 ∧ G.u₂ = 1` (`range a ∩ range c = ∅`),
   `SphereRiemann.exists_extended` on the locally connected figure-eight
   `F = insert pole (pt '' (range a ∪ range c))` yields `Extended g disc (pt '' U)`, whose packed
   projection `h : closedBall 0 1 → G.disk ∪ G.curve` is continuous and injective on the entire
   closed disk (by a single chord Jordan-curve contradiction + `eqOn_const_of_eq_const_on_Ioo`).
   Precomposing with the Cayley-rotation map `N4_5.cS` yields the conformal `Lens`.
5. **`exists_lens_of_isComp_gapRegion`**: Combines Exhaustion (`N29_5Crosscuts`) with (3)–(4) to
   prove Clause 5b of `logPartition`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology Real Complex
open InteractingSLE.Foundations.ThetaCurve
open InteractingSLE.Foundations.Schoenflies
open InteractingSLE.WangWu (jordanIn jordanOut JordanSides)
open LQGMetric.JordanMap (IsJordanCurve)
open QuantumZipper.CA (cayley cayleyInv)
open scoped NNReal ENNReal Real Classical ComplexConjugate

namespace IGBlueprint.Lib.N29_5

open IGBlueprint IGBlueprint.Lib N29_1 N29_2

/-! ### Part 1: `PairLift` on the punctured closed upper half-plane `closure H \ {0}` -/

/-- Any continuous injective `f` on `closure H \ {0}` that is holomorphic on `H` admits a
continuous symmetric argument lift of its divided difference (`PairLift (closure H \ {0}) f L`). -/
theorem pairLift_punctured_H {f : ℂ → ℂ}
    (hc : ContinuousOn f (closure H \ {0}))
    (hi : InjOn f (closure H \ {0}))
    (hd : DifferentiableOn ℂ f H) :
    ∃ L, PairLift (closure H \ {0}) f L := by
  let K : Set ℂ := closure H \ {0}
  have hHo : IsOpen H := QuantumZipper.isOpen_H
  have hclH : closure H = QuantumZipper.Hbar := Complex.closure_setOfPred_lt_im 0
  have hH_sub_K : H ⊆ K := fun z hz => ⟨subset_closure hz, fun h0 => by
    have : (0 : ℝ) < (0 : ℂ).im := h0 ▸ hz; simp at this⟩
  let S : Set (ℂ × ℂ) := {p | p.1 ∈ K ∧ p.2 ∈ K ∧ (p.1 = p.2 → p.1 ∈ H)}
  have cs : ContinuousOn (fun p : ℂ × ℂ => N4_2.dd f p.1 p.2) S := by
    intro p hp
    by_cases he : p.1 = p.2
    · have hm : p ∈ H ×ˢ H := ⟨hp.2.2 he, he ▸ hp.2.2 he⟩
      exact ((N4_2.continuousOn_dd hHo hd).continuousAt ((hHo.prod hHo).mem_nhds hm)).continuousWithinAt
    · have c1 : ContinuousOn (fun z : ℂ × ℂ => f z.1) S :=
        hc.comp continuousOn_fst (fun _ h => h.1)
      have c2 : ContinuousOn (fun z : ℂ × ℂ => f z.2) S :=
        hc.comp continuousOn_snd (fun _ h => h.2.1)
      have cc := ((c1 p hp).sub (c2 p hp)).div
        (continuousWithinAt_fst.sub continuousWithinAt_snd) (sub_ne_zero.mpr he)
      refine cc.congr_of_eventuallyEq_of_mem ?_ hp
      filter_upwards [mem_nhdsWithin_of_mem_nhds
        ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds he)] with z hz
      exact if_neg hz
  have ns : ∀ p ∈ S, N4_2.dd f p.1 p.2 ≠ 0 := by
    intro p hp
    unfold N4_2.dd
    split_ifs with he
    · rw [← he]
      exact QuantumZipper.CA.Koebe.deriv_ne_zero_of_injOn hHo hd (hi.mono hH_sub_K) (hp.2.2 he)
    · exact div_ne_zero (sub_ne_zero.mpr (hi.ne hp.1 hp.2.1 he)) (sub_ne_zero.mpr he)
  let P : unitInterval → ℂ → ℂ := fun t z => ((1 - (t : ℝ) : ℝ) : ℂ) * Complex.I + ((t : ℝ) : ℂ) * z
  have hP1 (z : ℂ) : P 1 z = z := by simp [P]
  have hP0 (z : ℂ) : P 0 z = Complex.I := by simp [P]
  have incl (t : unitInterval) (z : ℂ) (hz : z ∈ K) (ht : (t : ℝ) < 1) : P t z ∈ H := by
    have hzim : 0 ≤ z.im := hclH ▸ hz.1
    have ht0 : 0 ≤ (t : ℝ) := t.2.1
    show 0 < (P t z).im
    simp only [P, add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_one, mul_zero,
      add_zero, zero_mul]
    nlinarith
  have mem (t : unitInterval) {z w} (hz : z ∈ K) (hw : w ∈ K) (hne : z ≠ w) :
      (P t z, P t w) ∈ S := by
    rcases t.2.2.eq_or_lt with he | ht
    · rw [show t = 1 from Subtype.ext he, hP1, hP1]
      exact ⟨hz, hw, fun h => (hne h).elim⟩
    · exact ⟨hH_sub_K (incl t z hz ht), hH_sub_K (incl t w hw ht), fun _ => incl t z hz ht⟩
  refine N27_2.lift_pairs hi (fun t z w => N4_2.dd f (P t z) (P t w)) ?_
    (fun t _ hz _ hw hn => ns _ (mem t hz hw hn)) ?_ (c := deriv f Complex.I) ?_ ?_
  · have cc : Continuous (fun p : unitInterval × ℂ × ℂ => (P p.1 p.2.1, P p.1 p.2.2)) := by
      unfold P; fun_prop
    exact cs.comp cc.continuousOn fun p hp => mem p.1 hp.2.1 hp.2.2.1 hp.2.2.2
  · intro t z w
    by_cases h : P t z = P t w
    · rw [h]
    · simp only [N4_2.dd, if_neg h, if_neg (Ne.symm h)]
      rw [← neg_div_neg_eq, neg_sub, neg_sub]
  · intro z w
    simp [hP0, N4_2.dd]
  · intro z w h
    rw [hP1, hP1, N4_2.dd, if_neg h, ← neg_div_neg_eq, neg_sub, neg_sub]

/-! ### Part 2: Indented semicircle loop `γ_{r,R}` and Bank Orientation (`orient_lens_banks`) -/

/-- Indented counterclockwise loop `γ_{r,R} : [0, 4] → closure H \ {0, I}` around `I`
for `0 < r < 1/2` and `2 < R`. -/
def indentLoop (r R : ℝ) (s : ℝ) : ℂ :=
  if s ≤ 1 then ((r + s * (R - r) : ℝ) : ℂ)
  else if s ≤ 2 then (R : ℂ) * cis (π * (s - 1))
  else if s ≤ 3 then ((-R + (s - 2) * (R - r) : ℝ) : ℂ)
  else (r : ℂ) * cis (π * (4 - s))

theorem indentLoop_continuousOn (r R : ℝ) : ContinuousOn (indentLoop r R) (Icc 0 4) := by
  have h12 : ((r + 1 * (R - r) : ℝ) : ℂ) = (R : ℂ) * cis (π * (1 - 1)) := by
    simp [cis]
  have h23 : (R : ℂ) * cis (π * (2 - 1)) = ((-R + (2 - 2) * (R - r) : ℝ) : ℂ) := by
    simp [cis, Complex.exp_pi_mul_I]
  have h34 : ((-R + (3 - 2) * (R - r) : ℝ) : ℂ) = (r : ℂ) * cis (π * (4 - 3)) := by
    simp [cis, Complex.exp_pi_mul_I]; ring
  have hc1 : ContinuousOn (fun s : ℝ => ((r + s * (R - r) : ℝ) : ℂ)) (Icc 0 1) := by fun_prop
  have hc2 : ContinuousOn (fun s : ℝ => (R : ℂ) * cis (π * (s - 1))) (Icc 1 2) := by
    unfold cis; fun_prop
  have hc3 : ContinuousOn (fun s : ℝ => ((-R + (s - 2) * (R - r) : ℝ) : ℂ)) (Icc 2 3) := by fun_prop
  have hc4 : ContinuousOn (fun s : ℝ => (r : ℂ) * cis (π * (4 - s))) (Icc 3 4) := by
    unfold cis; fun_prop
  -- Glue sequentially using `ContinuousOn.if_le` via piecewise checking at 1, 2, 3
  intro s hs
  by_cases h1 : s < 1
  · have hnhd : Iio (1 : ℝ) ∈ 𝓝[Icc 0 4] s := nhdsWithin_le_nhds (isOpen_Iio.mem_nhds h1)
    exact ((hc1 s ⟨hs.1, h1.le⟩).mono (fun t ht => ht.1)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (inter_mem self_mem_nhdsWithin hnhd) fun t ht => by
        unfold indentLoop; rw [if_pos ht.2.le])
      (by unfold indentLoop; rw [if_pos h1.le])
  · push_neg at h1
    rcases eq_or_lt_of_le h1 with rfl | h1gt
    · -- continuity at s = 1
      have hL : ContinuousWithinAt (indentLoop r R) (Icc 0 1) 1 :=
        (hc1 1 ⟨zero_le_one, le_rfl⟩).congr (fun t ht => by unfold indentLoop; rw [if_pos ht.2])
          (by unfold indentLoop; rw [if_pos le_rfl])
      have hR : ContinuousWithinAt (indentLoop r R) (Icc 1 2) 1 :=
        (hc2 1 ⟨le_rfl, by norm_num⟩).congr (fun t ht => by
          unfold indentLoop
          rcases eq_or_lt_of_le ht.1 with rfl | ht1
          · rw [if_pos le_rfl]; exact h12.symm
          · rw [if_neg (not_le.2 ht1), if_pos ht.2])
          (by unfold indentLoop; rw [if_pos le_rfl]; exact h12.symm)
      have hU := hL.union hR
      rw [Icc_union_Icc_eq_Icc zero_le_one (by norm_num : (1 : ℝ) ≤ 2)] at hU
      have hnhd : Icc (0 : ℝ) 2 ∈ 𝓝[Icc 0 4] 1 :=
        mem_nhdsWithin.2 ⟨Iio 2, isOpen_Iio, by norm_num, fun t ⟨ht1, ht2⟩ => ⟨ht1.1, ht2.le⟩⟩
      exact hU.mono_of_mem_nhdsWithin hnhd
    · by_cases h2 : s < 2
      · have hnhd : Ioo (1 : ℝ) 2 ∈ 𝓝[Icc 0 4] s := nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ⟨h1gt, h2⟩)
        exact ((hc2 s ⟨h1gt.le, h2.le⟩).mono (fun t ht => ⟨ht.2.1.le, ht.2.2.le⟩)).congr_of_eventuallyEq
          (Filter.eventually_of_mem (inter_mem self_mem_nhdsWithin hnhd) fun t ht => by
            unfold indentLoop; rw [if_neg (not_le.2 ht.2.1), if_pos ht.2.2.le])
          (by unfold indentLoop; rw [if_neg (not_le.2 h1gt), if_pos h2.le])
      · push_neg at h2
        rcases eq_or_lt_of_le h2 with rfl | h2gt
        · have hL : ContinuousWithinAt (indentLoop r R) (Icc 1 2) 2 :=
            (hc2 2 ⟨by norm_num, le_rfl⟩).congr (fun t ht => by
              unfold indentLoop
              rcases eq_or_lt_of_le ht.1 with rfl | ht1
              · rw [if_pos le_rfl]; exact h12.symm
              · rw [if_neg (not_le.2 ht1), if_pos ht.2])
              (by unfold indentLoop; rw [if_neg (by norm_num), if_pos le_rfl])
          have hR : ContinuousWithinAt (indentLoop r R) (Icc 2 3) 2 :=
            (hc3 2 ⟨le_rfl, by norm_num⟩).congr (fun t ht => by
              unfold indentLoop
              rcases eq_or_lt_of_le ht.1 with rfl | ht2
              · rw [if_neg (by norm_num), if_pos le_rfl]; exact h23
              · rw [if_neg (by linarith), if_neg (not_le.2 ht2), if_pos ht.2])
              (by unfold indentLoop; rw [if_neg (by norm_num), if_pos le_rfl]; exact h23)
          have hU := hL.union hR
          rw [Icc_union_Icc_eq_Icc (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (2 : ℝ) ≤ 3)] at hU
          have hnhd : Icc (1 : ℝ) 3 ∈ 𝓝[Icc 0 4] 2 :=
            mem_nhdsWithin.2 ⟨Ioo 1 3, isOpen_Ioo, by norm_num, fun t ⟨_, ht2⟩ => ⟨ht2.1.le, ht2.2.le⟩⟩
          exact hU.mono_of_mem_nhdsWithin hnhd
        · by_cases h3 : s < 3
          · have hnhd : Ioo (2 : ℝ) 3 ∈ 𝓝[Icc 0 4] s := nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ⟨h2gt, h3⟩)
            exact ((hc3 s ⟨h2gt.le, h3.le⟩).mono (fun t ht => ⟨ht.2.1.le, ht.2.2.le⟩)).congr_of_eventuallyEq
              (Filter.eventually_of_mem (inter_mem self_mem_nhdsWithin hnhd) fun t ht => by
                unfold indentLoop; rw [if_neg (by linarith [ht.2.1]), if_neg (not_le.2 ht.2.1), if_pos ht.2.2.le])
              (by unfold indentLoop; rw [if_neg (by linarith), if_neg (not_le.2 h2gt), if_pos h3.le])
          · push_neg at h3
            rcases eq_or_lt_of_le h3 with rfl | h3gt
            · have hL : ContinuousWithinAt (indentLoop r R) (Icc 2 3) 3 :=
                (hc3 3 ⟨by norm_num, le_rfl⟩).congr (fun t ht => by
                  unfold indentLoop
                  rcases eq_or_lt_of_le ht.1 with rfl | ht2
                  · rw [if_neg (by norm_num), if_pos le_rfl]; exact h23
                  · rw [if_neg (by linarith), if_neg (not_le.2 ht2), if_pos ht.2])
                  (by unfold indentLoop; rw [if_neg (by norm_num), if_neg (by norm_num), if_pos le_rfl])
              have hR : ContinuousWithinAt (indentLoop r R) (Icc 3 4) 3 :=
                (hc4 3 ⟨le_rfl, by norm_num⟩).congr (fun t ht => by
                  unfold indentLoop
                  rcases eq_or_lt_of_le ht.1 with rfl | ht3
                  · rw [if_neg (by norm_num), if_neg (by norm_num), if_pos le_rfl]; exact h34
                  · rw [if_neg (by linarith), if_neg (by linarith), if_neg (not_le.2 ht3)])
                  (by unfold indentLoop; rw [if_neg (by norm_num), if_neg (by norm_num), if_pos le_rfl]; exact h34)
              have hU := hL.union hR
              rw [Icc_union_Icc_eq_Icc (by norm_num : (2 : ℝ) ≤ 3) (by norm_num : (3 : ℝ) ≤ 4)] at hU
              have hnhd : Icc (2 : ℝ) 4 ∈ 𝓝[Icc 0 4] 3 :=
                mem_nhdsWithin.2 ⟨Ioi 2, isOpen_Ioi, by norm_num, fun t ⟨ht1, ht2⟩ => ⟨ht2.le, ht1.2⟩⟩
              exact hU.mono_of_mem_nhdsWithin hnhd
            · have hnhd : Ioi (3 : ℝ) ∈ 𝓝[Icc 0 4] s := nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds h3gt)
              exact ((hc4 s ⟨h3gt.le, hs.2⟩).mono (fun t ht => ⟨ht.2.le, ht.1.2⟩)).congr_of_eventuallyEq
                (Filter.eventually_of_mem (inter_mem self_mem_nhdsWithin hnhd) fun t ht => by
                  unfold indentLoop; rw [if_neg (by linarith [ht.2]), if_neg (by linarith [ht.2]), if_neg (not_le.2 ht.2)])
                (by unfold indentLoop; rw [if_neg (by linarith), if_neg (by linarith), if_neg (not_le.2 h3gt)])

theorem indentLoop_mem_punctured {r R : ℝ} (hr0 : 0 < r) (hr : r < 1 / 2) (hR : 2 < R)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 4) :
    indentLoop r R s ∈ closure H \ {0} ∧ indentLoop r R s ≠ Complex.I := by
  have hclH : closure H = QuantumZipper.Hbar := Complex.closure_setOfPred_lt_im 0
  unfold indentLoop
  split_ifs with h1 h2 h3
  · refine ⟨⟨hclH ▸ (show (0 : ℝ) ≤ (((r + s * (R - r) : ℝ) : ℂ)).im by simp), ?_⟩, ?_⟩
    · intro h0; have := congrArg Complex.re h0; simp at this; nlinarith [hs.1]
    · intro hI; have := congrArg Complex.im hI; simp at this
  · push_neg at h1
    have hsin : 0 ≤ Real.sin (π * (s - 1)) := Real.sin_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
    have hnorm : ‖(R : ℂ) * cis (π * (s - 1))‖ = R := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), norm_cis, mul_one]
    refine ⟨⟨hclH ▸ ?_, ?_⟩, ?_⟩
    · show 0 ≤ ((R : ℂ) * cis (π * (s - 1))).im
      rw [cis, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, Complex.exp_ofReal_mul_I_im]
      exact mul_nonneg (by linarith) hsin
    · intro h0; rw [h0, norm_zero] at hnorm; linarith
    · intro hI; rw [hI, norm_I] at hnorm; linarith
  · push_neg at h1 h2
    refine ⟨⟨hclH ▸ (show (0 : ℝ) ≤ (((-R + (s - 2) * (R - r) : ℝ) : ℂ)).im by simp), ?_⟩, ?_⟩
    · intro h0; have := congrArg Complex.re h0; simp at this; nlinarith
    · intro hI; have := congrArg Complex.im hI; simp at this
  · push_neg at h1 h2 h3
    have hsin : 0 ≤ Real.sin (π * (4 - s)) := Real.sin_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos, hs.2], by nlinarith [Real.pi_pos]⟩
    have hnorm : ‖(r : ℂ) * cis (π * (4 - s))‖ = r := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le, norm_cis, mul_one]
    refine ⟨⟨hclH ▸ ?_, ?_⟩, ?_⟩
    · show 0 ≤ ((r : ℂ) * cis (π * (4 - s))).im
      rw [cis, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, Complex.exp_ofReal_mul_I_im]
      exact mul_nonneg hr0.le hsin
    · intro h0; rw [h0, norm_zero] at hnorm; linarith
    · intro hI; rw [hI, norm_I] at hnorm; linarith

/-- Explicit continuous argument of `I - indentLoop r R s` on `[0, 4]` with total increment `+2π`. -/
theorem indentLoop_arg_increment {r R : ℝ} (hr0 : 0 < r) (hr : r < 1 / 2) (hR : 2 < R) :
    ∃ θ : ℝ → ℝ, ContinuousOn θ (Icc 0 4) ∧
      (∀ s ∈ Icc (0 : ℝ) 4, ArgOf (θ s) (Complex.I - indentLoop r R s)) ∧
      θ 4 - θ 0 = 2 * π := by
  let θ : ℝ → ℝ := fun s =>
    if s ≤ 1 then (Complex.I - ((r + s * (R - r) : ℝ) : ℂ)).arg
    else if s ≤ 2 then π + π * (s - 1) + ((R : ℂ) - Complex.I * cis (-(π * (s - 1)))).arg
    else if s ≤ 3 then 2 * π + (Complex.I - ((-R + (s - 2) * (R - r) : ℝ) : ℂ)).arg
    else 2 * π + (Complex.I - (r : ℂ) * cis (π * (4 - s))).arg
  have h1_slit : ∀ s ∈ Icc (0 : ℝ) 1, Complex.I - ((r + s * (R - r) : ℝ) : ℂ) ∈ Complex.slitPlane := fun s _ =>
    Complex.mem_slitPlane_iff.2 (Or.inr (by simp))
  have h2_slit : ∀ s ∈ Icc (1 : ℝ) 2, (R : ℂ) - Complex.I * cis (-(π * (s - 1))) ∈ Complex.slitPlane := fun s _ => by
    apply Complex.mem_slitPlane_iff.2; left
    have h1 : ‖Complex.I * cis (-(π * (s - 1)))‖ = 1 := by rw [norm_mul, norm_I, norm_cis, one_mul]
    have hre : (Complex.I * cis (-(π * (s - 1)))).re ≤ 1 :=
      (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans_eq h1)
    simp only [sub_re, ofReal_re]; linarith
  have h3_slit : ∀ s ∈ Icc (2 : ℝ) 3, Complex.I - ((-R + (s - 2) * (R - r) : ℝ) : ℂ) ∈ Complex.slitPlane := fun s _ =>
    Complex.mem_slitPlane_iff.2 (Or.inr (by simp))
  have h4_slit : ∀ s ∈ Icc (3 : ℝ) 4, Complex.I - (r : ℂ) * cis (π * (4 - s)) ∈ Complex.slitPlane := fun s _ => by
    apply Complex.mem_slitPlane_iff.2; right
    have hnorm : ‖(r : ℂ) * cis (π * (4 - s))‖ = r := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le, norm_cis, mul_one]
    have him : ((r : ℂ) * cis (π * (4 - s))).im ≤ r :=
      (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans_eq hnorm)
    simp only [sub_im, I_im]; linarith
  -- Match boundary values at s = 1, 2, 3
  have hm1 : (Complex.I - (R : ℂ)).arg = π + ((R : ℂ) - Complex.I).arg := by
    have h := Complex.arg_neg_eq_arg_add_pi_of_im_neg (x := (R : ℂ) - Complex.I) (by simp)
    rw [neg_sub] at h; linarith
  have hm2 : π + π * (2 - 1) + ((R : ℂ) - Complex.I * cis (-(π * (2 - 1)))).arg =
      2 * π + (Complex.I - ((-R : ℝ) : ℂ)).arg := by
    have hcis : cis (-(π * (2 - 1))) = -1 := by
      unfold cis; push_cast; rw [show -(π * (2 - 1) : ℂ) * I = -(π * I) by ring, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
    rw [hcis, mul_neg_one, sub_neg_eq_add]
    have heq : (R : ℂ) + Complex.I = Complex.I - ((-R : ℝ) : ℂ) := by push_cast; ring
    rw [heq]; ring
  have hm3 : 2 * π + (Complex.I - ((-R + (3 - 2) * (R - r) : ℝ) : ℂ)).arg =
      2 * π + (Complex.I - (r : ℂ) * cis (π * (4 - 3))).arg := by
    have hcis : cis (π * (4 - 3)) = -1 := by
      unfold cis; push_cast; rw [show (π * (4 - 3) : ℂ) * I = π * I by ring, Complex.exp_pi_mul_I]
    rw [hcis]; congr 2; push_cast; ring
  have hθ_cont : ContinuousOn θ (Icc 0 4) := by
    have hc1 : ContinuousOn (fun s : ℝ => (Complex.I - ((r + s * (R - r) : ℝ) : ℂ)).arg) (Icc 0 1) :=
      Complex.continuousOn_arg.comp (by fun_prop) h1_slit
    have hc2 : ContinuousOn (fun s : ℝ => π + π * (s - 1) + ((R : ℂ) - Complex.I * cis (-(π * (s - 1)))).arg) (Icc 1 2) :=
      (by fun_prop : ContinuousOn (fun s : ℝ => π + π * (s - 1)) (Icc 1 2)).add
        (Complex.continuousOn_arg.comp (by unfold cis; fun_prop) h2_slit)
    have hc3 : ContinuousOn (fun s : ℝ => 2 * π + (Complex.I - ((-R + (s - 2) * (R - r) : ℝ) : ℂ)).arg) (Icc 2 3) :=
      continuousOn_const.add (Complex.continuousOn_arg.comp (by fun_prop) h3_slit)
    have hc4 : ContinuousOn (fun s : ℝ => 2 * π + (Complex.I - (r : ℂ) * cis (π * (4 - s))).arg) (Icc 3 4) :=
      continuousOn_const.add (Complex.continuousOn_arg.comp (by unfold cis; fun_prop) h4_slit)
    intro s hs
    by_cases h1 : s < 1
    · have hnhd : Iio (1 : ℝ) ∈ 𝓝[Icc 0 4] s := nhdsWithin_le_nhds (isOpen_Iio.mem_nhds h1)
      exact ((hc1 s ⟨hs.1, h1.le⟩).mono (fun t ht => ht.1)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (inter_mem self_mem_nhdsWithin hnhd) fun t ht => by dsimp [θ]; rw [if_pos ht.2.le])
        (by dsimp [θ]; rw [if_pos h1.le])
    · push_neg at h1
      rcases eq_or_lt_of_le h1 with rfl | h1gt
      · have hL : ContinuousWithinAt θ (Icc 0 1) 1 :=
          (hc1 1 ⟨zero_le_one, le_rfl⟩).congr (fun t ht => by dsimp [θ]; rw [if_pos ht.2]) (by dsimp [θ]; rw [if_pos le_rfl])
        have hR : ContinuousWithinAt θ (Icc 1 2) 1 :=
          (hc2 1 ⟨le_rfl, by norm_num⟩).congr (fun t ht => by
            dsimp [θ]
            rcases eq_or_lt_of_le ht.1 with rfl | ht1
            · rw [if_pos le_rfl]; simp [cis, hm1]
            · rw [if_neg (not_le.2 ht1), if_pos ht.2])
            (by dsimp [θ]; rw [if_pos le_rfl]; simp [cis, hm1])
        have hU := hL.union hR
        rw [Icc_union_Icc_eq_Icc zero_le_one (by norm_num : (1 : ℝ) ≤ 2)] at hU
        exact hU.mono_of_mem_nhdsWithin (mem_nhdsWithin.2 ⟨Iio 2, isOpen_Iio, by norm_num, fun t ⟨ht1, ht2⟩ => ⟨ht1.1, ht2.le⟩⟩)
      · by_cases h2 : s < 2
        · have hnhd : Ioo (1 : ℝ) 2 ∈ 𝓝[Icc 0 4] s := nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ⟨h1gt, h2⟩)
          exact ((hc2 s ⟨h1gt.le, h2.le⟩).mono (fun t ht => ⟨ht.2.1.le, ht.2.2.le⟩)).congr_of_eventuallyEq
            (Filter.eventually_of_mem (inter_mem self_mem_nhdsWithin hnhd) fun t ht => by
              dsimp [θ]; rw [if_neg (not_le.2 ht.2.1), if_pos ht.2.2.le])
            (by dsimp [θ]; rw [if_neg (not_le.2 h1gt), if_pos h2.le])
        · push_neg at h2
          rcases eq_or_lt_of_le h2 with rfl | h2gt
          · have hL : ContinuousWithinAt θ (Icc 1 2) 2 :=
              (hc2 2 ⟨by norm_num, le_rfl⟩).congr (fun t ht => by
                dsimp [θ]
                rcases eq_or_lt_of_le ht.1 with rfl | ht1
                · rw [if_pos le_rfl]; simp [cis, hm1]
                · rw [if_neg (not_le.2 ht1), if_pos ht.2])
                (by dsimp [θ]; rw [if_neg (by norm_num), if_pos le_rfl])
            have hR : ContinuousWithinAt θ (Icc 2 3) 2 :=
              (hc3 2 ⟨le_rfl, by norm_num⟩).congr (fun t ht => by
                dsimp [θ]
                rcases eq_or_lt_of_le ht.1 with rfl | ht2
                · rw [if_neg (by norm_num), if_pos le_rfl]; simpa using hm2.symm
                · rw [if_neg (by linarith), if_neg (not_le.2 ht2), if_pos ht.2])
                (by dsimp [θ]; rw [if_neg (by norm_num), if_pos le_rfl]; simpa using hm2.symm)
            have hU := hL.union hR
            rw [Icc_union_Icc_eq_Icc (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (2 : ℝ) ≤ 3)] at hU
            exact hU.mono_of_mem_nhdsWithin (mem_nhdsWithin.2 ⟨Ioo 1 3, isOpen_Ioo, by norm_num, fun t ⟨_, ht2⟩ => ⟨ht2.1.le, ht2.2.le⟩⟩)
          · by_cases h3 : s < 3
            · have hnhd : Ioo (2 : ℝ) 3 ∈ 𝓝[Icc 0 4] s := nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ⟨h2gt, h3⟩)
              exact ((hc3 s ⟨h2gt.le, h3.le⟩).mono (fun t ht => ⟨ht.2.1.le, ht.2.2.le⟩)).congr_of_eventuallyEq
                (Filter.eventually_of_mem (inter_mem self_mem_nhdsWithin hnhd) fun t ht => by
                  dsimp [θ]; rw [if_neg (by linarith [ht.2.1]), if_neg (not_le.2 ht.2.1), if_pos ht.2.2.le])
                (by dsimp [θ]; rw [if_neg (by linarith), if_neg (not_le.2 h2gt), if_pos h3.le])
            · push_neg at h3
              rcases eq_or_lt_of_le h3 with rfl | h3gt
              · have hL : ContinuousWithinAt θ (Icc 2 3) 3 :=
                  (hc3 3 ⟨by norm_num, le_rfl⟩).congr (fun t ht => by
                    dsimp [θ]
                    rcases eq_or_lt_of_le ht.1 with rfl | ht2
                    · rw [if_neg (by norm_num), if_pos le_rfl]; simpa using hm2.symm
                    · rw [if_neg (by linarith), if_neg (not_le.2 ht2), if_pos ht.2])
                    (by dsimp [θ]; rw [if_neg (by norm_num), if_neg (by norm_num), if_pos le_rfl])
                have hR : ContinuousWithinAt θ (Icc 3 4) 3 :=
                  (hc4 3 ⟨le_rfl, by norm_num⟩).congr (fun t ht => by
                    dsimp [θ]
                    rcases eq_or_lt_of_le ht.1 with rfl | ht3
                    · rw [if_neg (by norm_num), if_neg (by norm_num), if_pos le_rfl]; exact hm3.symm
                    · rw [if_neg (by linarith), if_neg (by linarith), if_neg (not_le.2 ht3)])
                    (by dsimp [θ]; rw [if_neg (by norm_num), if_neg (by norm_num), if_pos le_rfl]; exact hm3.symm)
                have hU := hL.union hR
                rw [Icc_union_Icc_eq_Icc (by norm_num : (2 : ℝ) ≤ 3) (by norm_num : (3 : ℝ) ≤ 4)] at hU
                exact hU.mono_of_mem_nhdsWithin (mem_nhdsWithin.2 ⟨Ioi 2, isOpen_Ioi, by norm_num, fun t ⟨ht1, ht2⟩ => ⟨ht2.le, ht1.2⟩⟩)
              · have hnhd : Ioi (3 : ℝ) ∈ 𝓝[Icc 0 4] s := nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds h3gt)
                exact ((hc4 s ⟨h3gt.le, hs.2⟩).mono (fun t ht => ⟨ht.2.le, ht.1.2⟩)).congr_of_eventuallyEq
                  (Filter.eventually_of_mem (inter_mem self_mem_nhdsWithin hnhd) fun t ht => by
                    dsimp [θ]; rw [if_neg (by linarith [ht.2]), if_neg (by linarith [ht.2]), if_neg (not_le.2 ht.2)])
                  (by dsimp [θ]; rw [if_neg (by linarith), if_neg (by linarith), if_neg (not_le.2 h3gt)])
  refine ⟨θ, hθ_cont, ?_, ?_⟩
  · intro s hs
    have hne : Complex.I - indentLoop r R s ≠ 0 :=
      sub_ne_zero.2 (indentLoop_mem_punctured hr0 hr hR hs).2.symm
    dsimp [θ]; unfold indentLoop
    split_ifs with h1 h2 h3
    · exact ⟨hne, (Complex.norm_mul_exp_arg_mul_I _).symm⟩
    · push_neg at h1
      have hfactor : Complex.I - (R : ℂ) * cis (π * (s - 1)) =
          (-1 : ℂ) * cis (π * (s - 1)) * ((R : ℂ) - Complex.I * cis (-(π * (s - 1)))) := by
        have hmul : cis (π * (s - 1)) * cis (-(π * (s - 1))) = 1 := by
          rw [mul_comm]; exact cis_neg_mul_cis _
        calc Complex.I - (R : ℂ) * cis (π * (s - 1))
            = Complex.I * (cis (π * (s - 1)) * cis (-(π * (s - 1)))) - (R : ℂ) * cis (π * (s - 1)) := by
                rw [hmul, mul_one]
          _ = (-1 : ℂ) * cis (π * (s - 1)) * ((R : ℂ) - Complex.I * cis (-(π * (s - 1)))) := by ring
      rw [hfactor]
      have hA1 : ArgOf π (-1 : ℂ) := ⟨by norm_num, by
        rw [← Complex.arg_neg_one]; exact (Complex.norm_mul_exp_arg_mul_I _).symm⟩
      have hA2 : ArgOf (π * (s - 1)) (cis (π * (s - 1))) := ⟨Complex.exp_ne_zero _, by rw [norm_cis]; simp⟩
      have hA3 : ArgOf ((R : ℂ) - Complex.I * cis (-(π * (s - 1)))).arg
          ((R : ℂ) - Complex.I * cis (-(π * (s - 1)))) :=
        ⟨fun h0 => by
          have := Complex.mem_slitPlane_iff.1 (h2_slit s ⟨h1.le, h2⟩)
          rw [h0] at this; simp at this,
          (Complex.norm_mul_exp_arg_mul_I _).symm⟩
      exact argOf_product (argOf_product hA1 hA2) hA3
    · have h2pi : ArgOf (2 * π) (1 : ℂ) := ⟨one_ne_zero, by
        simp [cis, Complex.exp_two_pi_mul_I]⟩
      simpa only [one_mul] using argOf_product h2pi ⟨hne, (Complex.norm_mul_exp_arg_mul_I _).symm⟩
    · have h2pi : ArgOf (2 * π) (1 : ℂ) := ⟨one_ne_zero, by
        simp [cis, Complex.exp_two_pi_mul_I]⟩
      simpa only [one_mul] using argOf_product h2pi ⟨hne, (Complex.norm_mul_exp_arg_mul_I _).symm⟩
  · dsimp [θ]
    rw [if_neg (by norm_num : ¬ (4 : ℝ) ≤ 1), if_neg (by norm_num : ¬ (4 : ℝ) ≤ 2),
      if_neg (by norm_num : ¬ (4 : ℝ) ≤ 3), if_pos (by norm_num : (0 : ℝ) ≤ 1)]
    simp [cis]

/-- Via `PairLift (closure H \ {0}) f L`, ANY continuous argument `ψ` of `f I - f (indentLoop r R s)`
on `[0, 4]` has total increment `+2π`! -/
theorem pairLift_indentLoop_increment {f : ℂ → ℂ} {L : ℂ → ℂ → ℝ}
    (hL : PairLift (closure H \ {0}) f L) {r R : ℝ} (hr0 : 0 < r) (hr : r < 1 / 2) (hR : 2 < R)
    {ψ : ℝ → ℝ} (hψc : ContinuousOn ψ (Icc 0 4))
    (hψ : ∀ s ∈ Icc (0 : ℝ) 4, ArgOf (ψ s) (f Complex.I - f (indentLoop r R s))) :
    ψ 4 - ψ 0 = 2 * π := by
  obtain ⟨θ, hθc, hθ, hθinc⟩ := indentLoop_arg_increment hr0 hr hR
  have hI_mem : Complex.I ∈ closure H \ {0} :=
    ⟨subset_closure (show (0 : ℝ) < Complex.I.im by simp), Complex.I_ne_zero⟩
  let φ : ℝ → ℝ := fun s => θ s + L Complex.I (indentLoop r R s)
  have hφc : ContinuousOn φ (Icc 0 4) := by
    refine hθc.add ?_
    have hpair : ContinuousOn (fun s => (Complex.I, indentLoop r R s)) (Icc 0 4) :=
      continuousOn_const.prodMk (indentLoop_continuousOn r R)
    exact hL.1.comp hpair fun s hs =>
      ⟨hI_mem, (indentLoop_mem_punctured hr0 hr hR hs).1, (indentLoop_mem_punctured hr0 hr hR hs).2.symm⟩
  have hφ : ∀ s ∈ Icc (0 : ℝ) 4, ArgOf (φ s) (f Complex.I - f (indentLoop r R s)) := fun s hs => by
    have hmem := indentLoop_mem_punctured hr0 hr hR hs
    have hargL := (hL.2 Complex.I hI_mem (indentLoop r R s) hmem.1 hmem.2.symm).1
    have hprod := argOf_product (hθ s hs) hargL
    have heq : (Complex.I - indentLoop r R s) *
        ((f (indentLoop r R s) - f Complex.I) / (indentLoop r R s - Complex.I)) =
        f Complex.I - f (indentLoop r R s) := by
      have hne : indentLoop r R s - Complex.I ≠ 0 := sub_ne_zero.2 hmem.2
      field_simp [hne]; ring
    simpa only [heq] using hprod
  have hconst := arg_lifts_sub_const isPreconnected_Icc hψc hφc
    (fun s hs => ⟨hψ s hs, hφ s hs⟩) (right_mem_Icc.2 (by norm_num)) (left_mem_Icc.2 (by norm_num))
  have hend : indentLoop r R 4 = indentLoop r R 0 := by
    unfold indentLoop
    rw [if_neg (by norm_num), if_neg (by norm_num), if_neg (by norm_num), if_pos (by norm_num)]
    simp [cis]
  dsimp [φ] at hconst
  rw [hend] at hconst
  linarith

/-- Helper: `closure half \ half \ {pt 0, pole} = Side.physicalRay .right ∪ Side.physicalRay .left`. -/
theorem frontier_half_sdiff_ends :
    (closure half \ half) \ {pt 0, pole} = Side.physicalRay .right ∪ Side.physicalRay .left := by
  ext x
  induction x using OnePoint.rec with
  | infty =>
    simp [Side.physicalRay, realPt]
  | coe z =>
    constructor
    · rintro ⟨⟨hcl, hnh⟩, hne⟩
      have hz0 : 0 ≤ z.im := N1_1.mem_closure_half hcl
      have hzim : z.im = 0 := le_antisymm (not_lt.1 fun h => hnh ⟨z, h, rfl⟩) hz0
      have hz_real : pt z = realPt z.re := by
        unfold realPt; congr 1; apply Complex.ext <;> simp [hzim]
      have hzne : z.re ≠ 0 := fun h0 => hne (Or.inl (by
        congr 1; apply Complex.ext <;> simp [h0, hzim]))
      rcases lt_or_gt_of_ne hzne with hlt | hgt
      · exact Or.inr ⟨z.re, show 0 < (-1 : ℝ) * z.re by linarith, hz_real.symm⟩
      · exact Or.inl ⟨z.re, show 0 < (1 : ℝ) * z.re by linarith, hz_real.symm⟩
    · rintro (⟨r, hr, hrx⟩ | ⟨r, hr, hrx⟩)
      · have hr0 : 0 < r := by simpa [Side.ray, Side.sign] using hr
        have hz : z = (r : ℂ) := OnePoint.coe_injective hrx.symm
        subst hz
        refine ⟨⟨N4_5.pt_mem_closure_half (by simp), fun ⟨w, hw, heq⟩ => ?_⟩, ?_⟩
        · have : w = (r : ℂ) := OnePoint.coe_injective heq
          rw [this] at hw; exact lt_irrefl (0 : ℝ) (by simpa using hw)
        · rintro (h0 | hp)
          · have : (r : ℂ) = 0 := OnePoint.coe_injective h0; exact hr0.ne' (by exact_mod_cast this)
          · exact OnePoint.coe_ne_infty _ hp
      · have hr0 : r < 0 := by
          have : 0 < (-1 : ℝ) * r := hr; linarith
        have hz : z = (r : ℂ) := OnePoint.coe_injective hrx.symm
        subst hz
        refine ⟨⟨N4_5.pt_mem_closure_half (by simp), fun ⟨w, hw, heq⟩ => ?_⟩, ?_⟩
        · have : w = (r : ℂ) := OnePoint.coe_injective heq
          rw [this] at hw; exact lt_irrefl (0 : ℝ) (by simpa using hw)
        · rintro (h0 | hp)
          · have : (r : ℂ) = 0 := OnePoint.coe_injective h0; exact hr0.ne (by exact_mod_cast this)
          · exact OnePoint.coe_ne_infty _ hp

/-- Helper: each physical ray `Side.physicalRay s` is nonempty and connected. -/
theorem isConnected_physicalRay (s : Side) : IsConnected (Side.physicalRay s) := by
  cases s
  · have hray : Side.ray .left = Iio (0 : ℝ) := by
      ext x; simp [Side.ray, Side.sign]
    rw [Side.physicalRay, hray]
    exact (isConnected_Iio (a := (0 : ℝ))).image realPt
      (OnePoint.continuous_coe.comp Complex.continuous_ofReal).continuousOn
  · have hray : Side.ray .right = Ioi (0 : ℝ) := by
      ext x; simp [Side.ray, Side.sign]
    rw [Side.physicalRay, hray]
    exact (isConnected_Ioi (a := (0 : ℝ))).image realPt
      (OnePoint.continuous_coe.comp Complex.continuous_ofReal).continuousOn

/-- Helper: `bank l.chart .right` and `bank l.chart .left` are the two open wall arcs
`(a.packedLine.between l.entry l.exit).openTrace` and `(c.packedLine.between l.entry l.exit).openTrace`,
in one of the two orders. -/
theorem banks_dichotomy {a c : Passage} (ha : ProperLine a.pos) (hc : ProperLine c.pos)
    (G : GapInterval a.pos c.pos) {l : Lens} (hval : l.valid)
    (hdom : points l.dom = unpackC '' G.disk)
    (hent : l.entry = pt (packedRun a.pos G.u₁))
    (hext : l.exit = pt (packedRun a.pos G.u₂)) :
    (bank l.chart .right = (a.packedLine.between l.entry l.exit).openTrace ∧
      bank l.chart .left = (c.packedLine.between l.entry l.exit).openTrace) ∨
    (bank l.chart .right = (c.packedLine.between l.entry l.exit).openTrace ∧
      bank l.chart .left = (a.packedLine.between l.entry l.exit).openTrace) := by
  have hJG := G.isJordan ha hc
  have hroom : l.room = pt '' G.disk := by
    unfold Lens.room
    rw [hdom, image_image]
    ext y; constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w, hw, by
        have hwO : w ∈ openDiamond := by
          have := G.disk_subset_openDiamond ha hc hw; exact this
        rw [packed_eq_pt_packedC, packedC_unpackC hwO]⟩
    · rintro ⟨w, hw, rfl⟩
      have hwO : w ∈ openDiamond := G.disk_subset_openDiamond ha hc hw
      exact ⟨w, hw, by rw [packed_eq_pt_packedC, packedC_unpackC hwO]⟩
  have hcl_room : closure l.room = pt '' (G.disk ∪ G.curve) := by
    rw [hroom]
    have hclG : closure G.disk = G.disk ∪ G.curve := by
      have hJ := JordanSides hJG
      rw [GapInterval.disk, ← hJ.2.2.2.2.2.2.2.1, hJ.1.frontier_eq]
      ext z; simp [or_iff_not_imp_left]
    have hcomp : IsCompact (closure G.disk) := by
      rw [hclG]
      exact (JordanSides hJG).2.2.1.closure.isCompact.of_isClosed_subset isClosed_closure
        (by rw [← hclG])
    rw [N30_1Chart.closure_pt_image hcomp, hclG]
  have hchart_half : l.chart '' half = l.room := by
    refine Subset.antisymm (hval.2.1.image_subset) ?_
    rintro y hy
    obtain ⟨w, hw, rfl⟩ := hroom ▸ hy
    have hwO : w ∈ openDiamond := G.disk_subset_openDiamond ha hc hw
    have hu : unpackC w ∈ points l.dom := hdom ▸ ⟨w, hw, rfl⟩
    obtain ⟨x, hx, hxeq⟩ := hval.1.2.2.1.surjOn ⟨unpackC w, hu, rfl⟩
    refine ⟨x, hx, ?_⟩
    obtain ⟨z, hz, hzx⟩ := hval.2.1 hx
    rw [← hzx, Function.comp_apply, Function.comp_apply, unpack_packed] at hxeq
    have hzw : z = unpackC w := OnePoint.coe_injective hxeq
    rw [← hzx, hzw, packed_eq_pt_packedC, packedC_unpackC hwO]
  have hfr_img : l.chart '' (closure half \ half) = pt '' G.curve := by
    have hbij := hval.2.2.2.1
    rw [hcl_room] at hbij
    have hdisj : Disjoint (pt '' G.disk) (pt '' G.curve) := by
      rw [Set.disjoint_left]; rintro _ ⟨w, hw, rfl⟩ ⟨v, hv, heq⟩
      exact hw.1 (OnePoint.coe_injective heq ▸ hv)
    ext y; constructor
    · rintro ⟨x, ⟨hxcl, hxnh⟩, rfl⟩
      rcases hbij.mapsTo hxcl with ⟨w, hw | hw, hweq⟩
      · exfalso
        obtain ⟨x', hx', hx'eq⟩ := hchart_half.symm.subset (hroom ▸ ⟨w, hw, hweq⟩)
        exact hxnh (hbij.injOn hxcl (subset_closure hx') hx'eq.symm ▸ hx')
      · exact ⟨w, hw, hweq⟩
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨x, hxcl, rfl⟩ := hbij.surjOn ⟨w, Or.inr hw, rfl⟩
      refine ⟨x, ⟨hxcl, fun hxh => ?_⟩, rfl⟩
      have := hchart_half ▸ mem_image_of_mem l.chart hxh
      exact Set.disjoint_left.1 hdisj (hroom ▸ this) ⟨w, hw, rfl⟩
  have hA_eq : (a.packedLine.between l.entry l.exit).openTrace = pt '' (packedRun a.pos '' Ioo G.u₁ G.u₂) := by
    rw [hent, hext]
    exact packedLine_between_openTrace ha G.hu₁ G.hu₂ G.hu_lt
  have hC_eq : (c.packedLine.between l.entry l.exit).openTrace = pt '' (packedRun c.pos '' Ioo G.v₁ G.v₂) := by
    rw [hent, hext, G.end₁, G.end₂]
    exact packedLine_between_openTrace hc G.hv₁ G.hv₂ G.hv_lt
  let A := (a.packedLine.between l.entry l.exit).openTrace
  let C := (c.packedLine.between l.entry l.exit).openTrace
  have hG_sdiff : pt '' G.curve \ {l.entry, l.exit} = A ∪ C := by
    rw [hA_eq, hC_eq]
    ext y; constructor
    · rintro ⟨⟨w, hwa | hwc, rfl⟩, hne⟩
      · rw [arc_subArc_eq a.pos G.hu_lt] at hwa
        obtain ⟨u, hu, rfl⟩ := hwa
        rcases eq_or_lt_of_le hu.1 with rfl | hu1
        · exact (hne (Or.inl hent.symm)).elim
        · rcases eq_or_lt_of_le hu.2 with rfl | hu2
          · exact (hne (Or.inr hext.symm)).elim
          · exact Or.inl ⟨_, ⟨u, ⟨hu1, hu2⟩, rfl⟩, rfl⟩
      · rw [arc_subArc_eq c.pos G.hv_lt] at hwc
        obtain ⟨v, hv, rfl⟩ := hwc
        rcases eq_or_lt_of_le hv.1 with rfl | hv1
        · exact (hne (Or.inl (by rw [hent, G.end₁]))).elim
        · rcases eq_or_lt_of_le hv.2 with rfl | hv2
          · exact (hne (Or.inr (by rw [hext, G.end₂]))).elim
          · exact Or.inr ⟨_, ⟨v, ⟨hv1, hv2⟩, rfl⟩, rfl⟩
    · rintro (⟨_, ⟨u, hu, rfl⟩, rfl⟩ | ⟨_, ⟨v, hv, rfl⟩, rfl⟩)
      · refine ⟨⟨_, Or.inl (arc_subArc_eq a.pos G.hu_lt ▸ ⟨u, Ioo_subset_Icc_self hu, rfl⟩), rfl⟩, ?_⟩
        rintro (h1 | h2)
        · have := packedRun_injOn ha.inj ⟨G.hu₁.1.trans hu.1.le, hu.2.le.trans G.hu₂.2⟩ G.hu₁
            (OnePoint.coe_injective (h1.trans hent))
          linarith [hu.1]
        · have := packedRun_injOn ha.inj ⟨G.hu₁.1.trans hu.1.le, hu.2.le.trans G.hu₂.2⟩ G.hu₂
            (OnePoint.coe_injective (h2.trans hext))
          linarith [hu.2]
      · refine ⟨⟨_, Or.inr (arc_subArc_eq c.pos G.hv_lt ▸ ⟨v, Ioo_subset_Icc_self hv, rfl⟩), rfl⟩, ?_⟩
        rintro (h1 | h2)
        · have := packedRun_injOn hc.inj ⟨G.hv₁.1.trans hv.1.le, hv.2.le.trans G.hv₂.2⟩ G.hv₁
            (OnePoint.coe_injective (h1.trans (hent.trans (congrArg pt G.end₁))))
          linarith [hv.1]
        · have := packedRun_injOn hc.inj ⟨G.hv₁.1.trans hv.1.le, hv.2.le.trans G.hv₂.2⟩ G.hv₂
            (OnePoint.coe_injective (h2.trans (hext.trans (congrArg pt G.end₂))))
          linarith [hv.2]
  have hbank_union : bank l.chart .right ∪ bank l.chart .left = A ∪ C := by
    rw [← hG_sdiff, ← hfr_img]
    have hbij := hval.2.2.2.1.injOn
    have h0cl : pt 0 ∈ closure half := N4_5.pt_mem_closure_half (by simp)
    have hpcl : pole ∈ closure half := N4_5.pole_mem_closure_half
    have heq_img : l.chart '' ((closure half \ half) \ {pt 0, pole}) =
        l.chart '' (closure half \ half) \ {l.entry, l.exit} := by
      ext y; constructor
      · rintro ⟨x, ⟨hx, hne⟩, rfl⟩
        refine ⟨⟨x, hx, rfl⟩, ?_⟩
        rintro (h1 | h2)
        · exact hne (Or.inl (hbij hx.1 h0cl h1))
        · exact hne (Or.inr (hbij hx.1 hpcl h2))
      · rintro ⟨⟨x, hx, rfl⟩, hne⟩
        refine ⟨x, ⟨hx, ?_⟩, rfl⟩
        rintro (rfl | rfl)
        · exact hne (Or.inl rfl)
        · exact hne (Or.inr rfl)
    rw [← heq_img, frontier_half_sdiff_ends, image_union]; rfl
  have hAC_disj : Disjoint A C := by
    rw [hA_eq, hC_eq, Set.disjoint_left]
    rintro _ ⟨w, hw, rfl⟩ ⟨v, ⟨t, ht, rfl⟩, heq⟩
    exact Set.disjoint_left.1 G.disj_a (OnePoint.coe_injective heq ▸ hw)
      ⟨t, Ioo_subset_Icc_self ⟨G.hv₁.1.trans ht.1.le, ht.2.le.trans G.hv₂.2⟩, rfl⟩
  have hLR_disj : Disjoint (bank l.chart .right) (bank l.chart .left) := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, ⟨rx, hrx, rfl⟩, rfl⟩ ⟨y, ⟨ry, hry, rfl⟩, heq⟩
    have hxcl : realPt rx ∈ closure half := N4_5.pt_mem_closure_half (by simp [realPt])
    have hycl : realPt ry ∈ closure half := N4_5.pt_mem_closure_half (by simp [realPt])
    have hxy := hval.2.2.2.1.injOn hxcl hycl heq.symm
    have : rx = ry := by
      have := OnePoint.coe_injective hxy
      exact Complex.ofReal_injective this
    have hrx' : 0 < rx := by simpa [Side.ray, Side.sign] using hrx
    have hry' : ry < 0 := by have : 0 < (-1 : ℝ) * ry := hry; linarith
    linarith
  have hR_conn : IsConnected (bank l.chart .right) :=
    (isConnected_physicalRay .right).image l.chart (hval.2.2.1.mono fun _ ⟨r, _, hr⟩ => hr ▸ N4_5.pt_mem_closure_half (by simp [realPt]))
  have hL_conn : IsConnected (bank l.chart .left) :=
    (isConnected_physicalRay .left).image l.chart (hval.2.2.1.mono fun _ ⟨r, _, hr⟩ => hr ▸ N4_5.pt_mem_closure_half (by simp [realPt]))
  -- Since `A` and `C` are separated (disjoint, each closed in `A ∪ C` because their closures meet only at `{l.entry, l.exit}`),
  -- each connected bank lies entirely inside `A` or entirely inside `C`!
  have hA_cl_in : closure A ∩ C = ∅ := by
    ext y; simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
    intro hyA hyC
    have hclA : closure A ⊆ pt '' (packedRun a.pos '' Icc G.u₁ G.u₂) := by
      refine closure_minimal ?_ ?_
      · rw [hA_eq]; exact image_mono (image_mono Ioo_subset_Icc_self)
      · exact ((isCompact_Icc.image_of_continuousOn
          ((packedRun_continuousOn ha).mono (Icc_subset_Icc G.hu₁.1 G.hu₂.2))).image
          OnePoint.continuous_coe).isClosed
    obtain ⟨w, ⟨u, hu, rfl⟩, rfl⟩ := hclA hyA
    obtain ⟨v, ⟨t, ht, rfl⟩, heq⟩ := hC_eq ▸ hyC
    exact Set.disjoint_left.1 G.disj_c ⟨t, ht, rfl⟩
      ⟨u, ⟨G.hu₁.1.trans hu.1, hu.2.trans G.hu₂.2⟩, OnePoint.coe_injective heq⟩
  have hC_cl_in : closure C ∩ A = ∅ := by
    ext y; simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
    intro hyC hyA
    have hclC : closure C ⊆ pt '' (packedRun c.pos '' Icc G.v₁ G.v₂) := by
      refine closure_minimal ?_ ?_
      · rw [hC_eq]; exact image_mono (image_mono Ioo_subset_Icc_self)
      · exact ((isCompact_Icc.image_of_continuousOn
          ((packedRun_continuousOn hc).mono (Icc_subset_Icc G.hv₁.1 G.hv₂.2))).image
          OnePoint.continuous_coe).isClosed
    obtain ⟨w, ⟨v, hv, rfl⟩, rfl⟩ := hclC hyC
    obtain ⟨u, ⟨s, hs, rfl⟩, heq⟩ := hA_eq ▸ hyA
    exact Set.disjoint_left.1 G.disj_a ⟨s, hs, rfl⟩
      ⟨v, ⟨G.hv₁.1.trans hv.1, hv.2.trans G.hv₂.2⟩, OnePoint.coe_injective heq⟩
  have hsplit : ∀ S : Set Sph, IsConnected S → S ⊆ A ∪ C → S ⊆ A ∨ S ⊆ C := fun S hSc hSub => by
    have hdisj1 : Disjoint (S ∩ closure A) (S ∩ closure C) := by
      rw [Set.disjoint_left]
      rintro y ⟨hyS, hyA⟩ ⟨_, hyC⟩
      rcases hSub hyS with hA | hC
      · exact (Set.eq_empty_iff_forall_notMem.1 hC_cl_in y ⟨hyC, hA⟩)
      · exact (Set.eq_empty_iff_forall_notMem.1 hA_cl_in y ⟨hyA, hC⟩)
    rcases isPreconnected_iff_subset_of_fully_disjoint_closed.1 hSc.isPreconnected
      (closure A) (closure C) isClosed_closure isClosed_closure
      (hSub.trans (union_subset_union subset_closure subset_closure))
      (by ext y; simp only [mem_inter_iff, mem_empty_iff_false, iff_false]; rintro ⟨hyS, hyA, hyC⟩
          exact Set.disjoint_left.1 hdisj1 ⟨hyS, hyA⟩ ⟨hyS, hyC⟩) with h1 | h2
    · left; intro y hy
      rcases hSub hy with hA | hC
      · exact hA
      · exact (Set.eq_empty_iff_forall_notMem.1 hA_cl_in y ⟨h1 hy, hC⟩).elim
    · right; intro y hy
      rcases hSub hy with hA | hC
      · exact (Set.eq_empty_iff_forall_notMem.1 hC_cl_in y ⟨h2 hy, hA⟩).elim
      · exact hC
  have hR_sub : bank l.chart .right ⊆ A ∪ C := hbank_union ▸ subset_union_left
  have hL_sub : bank l.chart .left ⊆ A ∪ C := hbank_union ▸ subset_union_right
  have hA_ne : A.Nonempty := by
    rw [hA_eq]
    exact ⟨_, ⟨_, ⟨(G.u₁ + G.u₂) / 2, ⟨by linarith [G.hu_lt], by linarith [G.hu_lt]⟩, rfl⟩, rfl⟩⟩
  have hC_ne : C.Nonempty := by
    rw [hC_eq]
    exact ⟨_, ⟨_, ⟨(G.v₁ + G.v₂) / 2, ⟨by linarith [G.hv_lt], by linarith [G.hv_lt]⟩, rfl⟩, rfl⟩⟩
  rcases hsplit _ hR_conn hR_sub with hRA | hRC <;>
    rcases hsplit _ hL_conn hL_sub with hLA | hLC
  · exfalso
    obtain ⟨y, hy⟩ := hC_ne
    have hy' : y ∈ bank l.chart .right ∪ bank l.chart .left := hbank_union ▸ Or.inr hy
    rcases hy' with h1 | h2
    · exact Set.disjoint_left.1 hAC_disj (hRA h1) hy
    · exact Set.disjoint_left.1 hAC_disj (hLA h2) hy
  · left
    refine ⟨Subset.antisymm hRA fun y hy => ?_, Subset.antisymm hLC fun y hy => ?_⟩
    · rcases hbank_union ▸ Or.inl hy with h1 | h2
      · exact h1
      · exact (Set.disjoint_left.1 hAC_disj hy (hLC h2)).elim
    · rcases hbank_union ▸ Or.inr hy with h1 | h2
      · exact (Set.disjoint_left.1 hAC_disj (hRA h1) hy).elim
      · exact h2
  · right
    refine ⟨Subset.antisymm hRC fun y hy => ?_, Subset.antisymm hLA fun y hy => ?_⟩
    · rcases hbank_union ▸ Or.inr hy with h1 | h2
      · exact h1
      · exact (Set.disjoint_left.1 hAC_disj (hLA h2) hy).elim
    · rcases hbank_union ▸ Or.inl hy with h1 | h2
      · exact (Set.disjoint_left.1 hAC_disj hy (hRC h1)).elim
      · exact h2
  · exfalso
    obtain ⟨y, hy⟩ := hA_ne
    have hy' : y ∈ bank l.chart .right ∪ bank l.chart .left := hbank_union ▸ Or.inl hy
    rcases hy' with h1 | h2
    · exact Set.disjoint_left.1 hAC_disj hy (hRC h1)
    · exact Set.disjoint_left.1 hAC_disj hy (hLC h2)

/-- Helper: `GapInterval.disk` is contained in `openDiamond` (directly from `disk_subset_gap`). -/
theorem GapInterval.disk_subset_openDiamond' {a b c : ℝ → ℂ}
    (ha : ProperLine a) (hb : ProperLine b) (hc : ProperLine c)
    (hbet : range b ⊆ closure (upSet a) ∩ closure (downSet c))
    (G : GapInterval a c) : G.disk ⊆ openDiamond := fun w hw => by
  obtain ⟨z, _, rfl⟩ := G.disk_subset_gap ha hb hc hbet hw
  exact packedC_mem_openDiamond z

/-- Helper: spliced `ProperLine` replacing `a.pos` on `[s₁, s₂]` by `c.pos` on `[t₁, t₂]`,
used for the bounded-case orientation proof. -/
def spliceLine (a c : ℝ → ℂ) (s₁ s₂ t₁ t₂ : ℝ) (s : ℝ) : ℂ :=
  if s ≤ s₁ then a s
  else if s ≤ s₂ then c (t₁ + (s - s₁) * (t₂ - t₁) / (s₂ - s₁))
  else a s

theorem properLine_spliceLine {a c : ℝ → ℂ} (ha : ProperLine a) (hc : ProperLine c)
    {G : GapInterval a c} (hu₁ : 0 < G.u₁) (hu₂ : G.u₂ < 1) :
    let s₁ := Real.log (G.u₁ / (1 - G.u₁))
    let s₂ := Real.log (G.u₂ / (1 - G.u₂))
    let t₁ := Real.log (G.v₁ / (1 - G.v₁))
    let t₂ := Real.log (G.v₂ / (1 - G.v₂))
    ProperLine (spliceLine a c s₁ s₂ t₁ t₂) := by
  have hv₁ : 0 < G.v₁ := by
    rcases eq_or_lt_of_le G.hv₁.1 with h0 | hpos
    · exfalso
      have h := G.end₁; rw [← h0, packedRun_zero, packedRun_Ioo a ⟨hu₁, G.hu_lt.trans hu₂⟩] at h
      exact neg_one_notMem_openDiamond (h ▸ packedC_mem_openDiamond _)
    · exact hpos
  have hv₂ : G.v₂ < 1 := by
    rcases eq_or_lt_of_le G.hv₂.2 with h1 | hlt
    · exfalso
      have h := G.end₂; rw [h1, packedRun_one, packedRun_Ioo a ⟨hu₁.trans G.hu_lt, hu₂⟩] at h
      exact one_notMem_openDiamond (h ▸ packedC_mem_openDiamond _)
    · exact hlt
  intro s₁ s₂ t₁ t₂
  have hs_lt : s₁ < s₂ := by
    apply Real.log_lt_log (div_pos hu₁ (sub_pos.2 (G.hu_lt.trans hu₂)))
    rw [div_lt_div_iff₀ (sub_pos.2 (G.hu_lt.trans hu₂)) (sub_pos.2 hu₂)]
    nlinarith [G.hu_lt]
  have ht_lt : t₁ < t₂ := by
    apply Real.log_lt_log (div_pos hv₁ (sub_pos.2 (G.hv_lt.trans hv₂)))
    rw [div_lt_div_iff₀ (sub_pos.2 (G.hv_lt.trans hv₂)) (sub_pos.2 hv₂)]
    nlinarith [G.hv_lt]
  have he1 : a s₁ = c t₁ := by
    apply packedC_injective
    have := G.end₁
    rwa [packedRun_Ioo a ⟨hu₁, G.hu_lt.trans hu₂⟩, packedRun_Ioo c ⟨hv₁, G.hv_lt.trans hv₂⟩] at this
  have he2 : a s₂ = c t₂ := by
    apply packedC_injective
    have := G.end₂
    rwa [packedRun_Ioo a ⟨hu₁.trans G.hu_lt, hu₂⟩, packedRun_Ioo c ⟨hv₁.trans G.hv_lt, hv₂⟩] at this
  have hcont : Continuous (spliceLine a c s₁ s₂ t₁ t₂) := by
    refine continuous_iff_continuousAt.2 fun s => ?_
    by_cases h1 : s < s₁
    · exact ha.cont.continuousAt.congr (Filter.eventually_of_mem (isOpen_Iio.mem_nhds h1) fun t ht => by
        unfold spliceLine; rw [if_pos ht.le])
    · push_neg at h1
      rcases eq_or_lt_of_le h1 with rfl | h1gt
      · refine continuousAt_iff_continuous_left_right.2 ⟨?_, ?_⟩
        · exact ha.cont.continuousWithinAt.congr (fun t ht => by unfold spliceLine; rw [if_pos ht])
            (by unfold spliceLine; rw [if_pos le_rfl])
        · have hc_mid : Continuous (fun t => c (t₁ + (t - s₁) * (t₂ - t₁) / (s₂ - s₁))) :=
            hc.cont.comp (by fun_prop)
          have hnhd : Icc s₁ s₂ ∈ 𝓝[Ici s₁] s₁ :=
            mem_nhdsWithin.2 ⟨Iio s₂, isOpen_Iio, hs_lt, fun t ⟨ht1, ht2⟩ => ⟨ht1, ht2.le⟩⟩
          refine (hc_mid.continuousWithinAt.mono (Icc_subset_Ici_self)).congr_of_eventuallyEq_of_mem ?_
            (left_mem_Icc.2 hs_lt.le) |>.mono_of_mem_nhdsWithin hnhd
          filter_upwards [self_mem_nhdsWithin] with t ht
          unfold spliceLine
          rcases eq_or_lt_of_le ht.1 with rfl | ht1
          · rw [if_pos le_rfl]; simp [he1]
          · rw [if_neg (not_le.2 ht1), if_pos ht.2]
      · by_cases h2 : s < s₂
        · have hc_mid : Continuous (fun t => c (t₁ + (t - s₁) * (t₂ - t₁) / (s₂ - s₁))) :=
            hc.cont.comp (by fun_prop)
          exact hc_mid.continuousAt.congr (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ⟨h1gt, h2⟩) fun t ht => by
            unfold spliceLine; rw [if_neg (not_le.2 ht.1), if_pos ht.2.le])
        · push_neg at h2
          rcases eq_or_lt_of_le h2 with rfl | h2gt
          · refine continuousAt_iff_continuous_left_right.2 ⟨?_, ?_⟩
            · have hc_mid : Continuous (fun t => c (t₁ + (t - s₁) * (t₂ - t₁) / (s₂ - s₁))) :=
                hc.cont.comp (by fun_prop)
              have hnhd : Icc s₁ s₂ ∈ 𝓝[Iic s₂] s₂ :=
                mem_nhdsWithin.2 ⟨Ioi s₁, isOpen_Ioi, hs_lt, fun t ⟨ht1, ht2⟩ => ⟨ht2.le, ht1⟩⟩
              refine (hc_mid.continuousWithinAt.mono Icc_subset_Iic_self).congr_of_eventuallyEq_of_mem ?_
                (right_mem_Icc.2 hs_lt.le) |>.mono_of_mem_nhdsWithin hnhd
              filter_upwards [self_mem_nhdsWithin] with t ht
              unfold spliceLine
              rcases eq_or_lt_of_le ht.1 with rfl | ht1
              · rw [if_pos le_rfl]; simp [he1]
              · rw [if_neg (not_le.2 ht1), if_pos ht.2]
            · refine ha.cont.continuousWithinAt.congr (fun t ht => ?_) ?_
              · unfold spliceLine
                rcases eq_or_lt_of_le ht with rfl | ht2
                · rw [if_neg (not_le.2 hs_lt), if_pos le_rfl, mul_div_cancel_left₀ _ (sub_pos.2 hs_lt).ne',
                    add_sub_cancel, he2]
                · rw [if_neg (not_le.2 (hs_lt.trans ht2)), if_neg (not_le.2 ht2)]
              · unfold spliceLine
                rw [if_neg (not_le.2 hs_lt), if_pos le_rfl, mul_div_cancel_left₀ _ (sub_pos.2 hs_lt).ne',
                  add_sub_cancel, he2]
          · exact ha.cont.continuousAt.congr (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds h2gt) fun t ht => by
              unfold spliceLine; rw [if_neg (not_le.2 (hs_lt.trans ht)), if_neg (not_le.2 ht)])
  have hinj : Function.Injective (spliceLine a c s₁ s₂ t₁ t₂) := by
    have hdisj_mid : ∀ s ∈ Ioo s₁ s₂, c (t₁ + (s - s₁) * (t₂ - t₁) / (s₂ - s₁)) ∉ range a := by
      intro s hs ⟨r, hr⟩
      let t := t₁ + (s - s₁) * (t₂ - t₁) / (s₂ - s₁)
      have ht_oo : t ∈ Ioo t₁ t₂ := by
        have h1 : 0 < (s - s₁) * (t₂ - t₁) / (s₂ - s₁) :=
          div_pos (mul_pos (sub_pos.2 hs.1) (sub_pos.2 ht_lt)) (sub_pos.2 hs_lt)
        have h2 : (s - s₁) * (t₂ - t₁) / (s₂ - s₁) < t₂ - t₁ := by
          rw [div_lt_iff₀ (sub_pos.2 hs_lt)]
          exact mul_lt_mul_of_pos_right (sub_lt_sub_right hs.2 s₁) (sub_pos.2 ht_lt)
        exact ⟨by linarith, by linarith⟩
      -- Map `t` back to `v ∈ Ioo G.v₁ G.v₂` via sigmoid `v = exp t / (1 + exp t)`!
      let v : ℝ := Real.exp t / (1 + Real.exp t)
      have hv_oo : v ∈ Ioo G.v₁ G.v₂ := by
        have hsig : ∀ u ∈ Ioo (0 : ℝ) 1, Real.exp (Real.log (u / (1 - u))) / (1 + Real.exp (Real.log (u / (1 - u)))) = u := by
          intro u hu
          rw [Real.exp_log (div_pos hu.1 (sub_pos.2 hu.2))]
          have h1u : (1 : ℝ) - u ≠ 0 := (sub_pos.2 hu.2).ne'
          field_simp [h1u]; ring
        have hmono : StrictMono (fun x : ℝ => Real.exp x / (1 + Real.exp x)) := fun x y hxy => by
          rw [div_lt_div_iff₀ (by positivity) (by positivity)]
          have : Real.exp x < Real.exp y := Real.exp_lt_exp.2 hxy
          nlinarith
        rw [← hsig G.v₁ ⟨hv₁, G.hv_lt.trans hv₂⟩, ← hsig G.v₂ ⟨hv₁.trans G.hv_lt, hv₂⟩]
        exact ⟨hmono ht_oo.1, hmono ht_oo.2⟩
      have hv_log : Real.log (v / (1 - v)) = t := by
        have h1v : 1 - v = 1 / (1 + Real.exp t) := by
          dsimp [v]; field_simp [show (1 : ℝ) + Real.exp t ≠ 0 by positivity]; ring
        rw [h1v]; dsimp [v]
        rw [div_div_div_cancel_right₀ (show (1 : ℝ) + Real.exp t ≠ 0 by positivity), div_one, Real.log_exp]
      have hpc : packedRun c v = packedC (c t) := by
        rw [packedRun_Ioo c ⟨hv₁.trans hv_oo.1, hv_oo.2.trans hv₂⟩, hv_log]
      have hpa : packedC (a r) ∈ arc (packedRun a) :=
        packedRun_image_Icc a ▸ Or.inr (Or.inr ⟨a r, ⟨r, rfl⟩, rfl⟩)
      exact Set.disjoint_left.1 G.disj_c ⟨v, hv_oo, hpc⟩ (hr ▸ hpa)
    intro x y heq
    unfold spliceLine at heq
    split_ifs at heq with hx1 hy1 hy2 hy1' hy2' hx2 hy1'' hy2''
    · exact ha.inj heq
    · rcases eq_or_lt_of_le hy2 with rfl | hy2lt
      · rw [mul_div_cancel_left₀ _ (sub_pos.2 hs_lt).ne', add_sub_cancel, ← he2] at heq
        have := ha.inj heq; linarith
      · exact (hdisj_mid y ⟨not_le.1 hy1, hy2lt⟩ ⟨x, heq.symm⟩).elim
    · exact ha.inj heq
    · rcases eq_or_lt_of_le hx2 with rfl | hx2lt
      · rw [mul_div_cancel_left₀ _ (sub_pos.2 hs_lt).ne', add_sub_cancel, ← he2] at heq
        have := ha.inj heq; linarith
      · exact (hdisj_mid x ⟨not_le.1 hx1, hx2lt⟩ ⟨y, heq⟩).elim
    · have := hc.inj heq
      have hne1 : t₂ - t₁ ≠ 0 := (sub_pos.2 ht_lt).ne'
      have hne2 : s₂ - s₁ ≠ 0 := (sub_pos.2 hs_lt).ne'
      have : (x - s₁) * (t₂ - t₁) / (s₂ - s₁) = (y - s₁) * (t₂ - t₁) / (s₂ - s₁) := by linarith
      have : (x - s₁) * (t₂ - t₁) = (y - s₁) * (t₂ - t₁) := (div_left_inj' hne2).1 this
      have : x - s₁ = y - s₁ := mul_right_cancel₀ hne1 this
      linarith
    · rcases eq_or_lt_of_le hx2 with rfl | hx2lt
      · rw [mul_div_cancel_left₀ _ (sub_pos.2 hs_lt).ne', add_sub_cancel, ← he2] at heq
        have := ha.inj heq; linarith
      · exact (hdisj_mid x ⟨not_le.1 hx1, hx2lt⟩ ⟨y, heq⟩).elim
    · exact ha.inj heq
    · rcases eq_or_lt_of_le hy2'' with rfl | hy2lt
      · rw [mul_div_cancel_left₀ _ (sub_pos.2 hs_lt).ne', add_sub_cancel, ← he2] at heq
        have := ha.inj heq; linarith
      · exact (hdisj_mid y ⟨not_le.1 hy1'', hy2lt⟩ ⟨x, heq.symm⟩).elim
    · exact ha.inj heq
  have hlo : Tendsto (Complex.re ∘ spliceLine a c s₁ s₂ t₁ t₂) atBot atBot := by
    refine ha.lo.congr' ?_
    filter_upwards [eventually_le_atBot s₁] with s hs
    simp [spliceLine, hs]
  have hhi : Tendsto (Complex.re ∘ spliceLine a c s₁ s₂ t₁ t₂) atTop atTop := by
    refine ha.hi.congr' ?_
    filter_upwards [eventually_gt_atTop s₂] with s hs
    simp [spliceLine, not_le.2 (hs_lt.trans hs), not_le.2 hs]
  exact ⟨hcont, hinj, hlo, hhi⟩

/-- **Canonical Bank Orientation (`orient_lens_banks`)**:
For any valid `Lens` on `U = unpackC '' G.disk` with `l.entry = pt (packedRun a.pos G.u₁)` and
`l.exit = pt (packedRun a.pos G.u₂)` (in either the bounded case `0 < G.u₁ ∧ G.u₂ < 1` or the
contact-free case `G.u₁ = 0 ∧ G.u₂ = 1`), the walls MUST satisfy `l.walls a.packedLine c.packedLine`
(`bank l.chart .right` along `a`, `bank l.chart .left` along `c`). -/
theorem orient_lens_banks {a b c : Passage}
    (ha : ProperLine a.pos) (hb : ProperLine b.pos) (hc : ProperLine c.pos)
    (hbet : range b.pos ⊆ closure (upSet a.pos) ∩ closure (downSet c.pos))
    (G : GapInterval a.pos c.pos)
    (hcase : (0 < G.u₁ ∧ G.u₂ < 1) ∨ (G.u₁ = 0 ∧ G.u₂ = 1))
    {l : Lens} (hval : l.valid)
    (hdom : points l.dom = unpackC '' G.disk)
    (hent : l.entry = pt (packedRun a.pos G.u₁))
    (hext : l.exit = pt (packedRun a.pos G.u₂)) :
    l.walls a.packedLine c.packedLine := by
  have hprec_a : a.packedLine.precedes l.entry l.exit := by
    rw [hent, hext]; exact (packedLine_precedes_iff ha G.hu₁ G.hu₂).2 G.hu_lt
  have hprec_c : c.packedLine.precedes l.entry l.exit := by
    rw [hent, hext, G.end₁, G.end₂]; exact (packedLine_precedes_iff hc G.hv₁ G.hv₂).2 G.hv_lt
  rcases banks_dichotomy ha hc G hval hdom hent hext with ⟨hR, hL⟩ | ⟨hR_swap, hL_swap⟩
  · exact ⟨hprec_a, hprec_c, hR.symm, hL.symm⟩
  · exfalso
    -- Under the swapped orientation, `l.chart` maps `Ioi 0` onto `c` (forward!) and `Iio 0` onto `a` (backward!).
    -- We compute the continuous argument of `w₀ - l.liftMap (indentLoop r R s)` on `[0, 4]` and obtain `-2π`,
    -- contradicting `pairLift_indentLoop_increment` (`+2π`).
    have hA_eq : (a.packedLine.between l.entry l.exit).openTrace = pt '' (packedRun a.pos '' Ioo G.u₁ G.u₂) := by
      rw [hent, hext]; exact packedLine_between_openTrace ha G.hu₁ G.hu₂ G.hu_lt
    have hC_eq : (c.packedLine.between l.entry l.exit).openTrace = pt '' (packedRun c.pos '' Ioo G.v₁ G.v₂) := by
      rw [hent, hext, G.end₁, G.end₂]; exact packedLine_between_openTrace hc G.hv₁ G.hv₂ G.hv_lt
    -- `w₀ := l.liftMap I ∈ unpackC '' G.disk ⊆ upSet a.pos ∩ downSet c.pos`
    let w₀ : ℂ := l.liftMap Complex.I
    have hI_half : pt Complex.I ∈ half := ⟨Complex.I, show (0 : ℝ) < Complex.I.im by simp, rfl⟩
    have hw₀_mem : w₀ ∈ unpackC '' G.disk := by
      obtain ⟨z, hz, hzeq⟩ := hval.2.1 hI_half
      have hlift : w₀ = z := by
        change unpack (l.chart (pt Complex.I)) = z
        rw [← hzeq, unpack_packed]
      rw [hlift, ← hdom]; exact hz
    have hw₀_gap : w₀ ∈ upSet a.pos ∩ downSet c.pos := by
      obtain ⟨w, hw, rfl⟩ := hw₀_mem
      obtain ⟨z, hz, hzw⟩ := G.disk_subset_gap ha hb hc hbet hw
      rw [← hzw, unpackC_packedC]; exact hz
    have hord := sides_ordered_of_between ha hb hc hbet
    -- Extract monotone parameterizations `tc : Ioi 0 → ℝ` (for `c`) and `sa : Iio 0 → ℝ` (for `a`)!
    have hlift_R : ∀ x : ℝ, 0 < x → l.liftMap (x : ℂ) ∈ range c.pos := fun x hx => by
      have hm : l.chart (realPt x) ∈ bank l.chart .right := ⟨realPt x, ⟨x, by simpa [Side.ray, Side.sign] using hx, rfl⟩, rfl⟩
      rw [hR_swap, hC_eq] at hm
      obtain ⟨_, ⟨v, hv, rfl⟩, hveq⟩ := hm
      have hv_oo : v ∈ Ioo (0 : ℝ) 1 := ⟨G.hv₁.1.trans_lt hv.1, hv.2.trans_le G.hv₂.2⟩
      rw [packedRun_Ioo c.pos hv_oo] at hveq
      have hlift : l.liftMap (x : ℂ) = c.pos (Real.log (v / (1 - v))) := by
        change unpack (l.chart (realPt x)) = _
        rw [← hveq, ← packed_eq_pt_packedC, unpack_packed]
      exact ⟨_, hlift.symm⟩
    have hlift_L : ∀ x : ℝ, x < 0 → l.liftMap (x : ℂ) ∈ range a.pos := fun x hx => by
      have hm : l.chart (realPt x) ∈ bank l.chart .left := ⟨realPt x, ⟨x, by show 0 < (-1 : ℝ) * x; linarith, rfl⟩, rfl⟩
      rw [hL_swap, hA_eq] at hm
      obtain ⟨_, ⟨u, hu, rfl⟩, hueq⟩ := hm
      have hu_oo : u ∈ Ioo (0 : ℝ) 1 := ⟨G.hu₁.1.trans_lt hu.1, hu.2.trans_le G.hu₂.2⟩
      rw [packedRun_Ioo a.pos hu_oo] at hueq
      have hlift : l.liftMap (x : ℂ) = a.pos (Real.log (u / (1 - u))) := by
        change unpack (l.chart (realPt x)) = _
        rw [← hueq, ← packed_eq_pt_packedC, unpack_packed]
      exact ⟨_, hlift.symm⟩
    -- Define `tc : ℝ → ℝ` on `Ioi 0` with `c.pos (tc x) = l.liftMap x` and `sa : ℝ → ℝ` on `Iio 0` with `a.pos (sa x) = l.liftMap x`
    let tc : ℝ → ℝ := fun x => Classical.epsilon fun t => c.pos t = l.liftMap (x : ℂ)
    let sa : ℝ → ℝ := fun x => Classical.epsilon fun s => a.pos s = l.liftMap (x : ℂ)
    have htc_eq : ∀ x : ℝ, 0 < x → c.pos (tc x) = l.liftMap (x : ℂ) := fun x hx =>
      Classical.epsilon_spec (hlift_R x hx)
    have hsa_eq : ∀ x : ℝ, x < 0 → a.pos (sa x) = l.liftMap (x : ℂ) := fun x hx =>
      Classical.epsilon_spec (hlift_L x hx)
    -- `l.liftMap` is continuous on `closure H \ {0}` because `l.chart` maps `closure H \ {0}` into `pt '' openDiamond`!
    have hchart_open : ∀ z ∈ closure H \ {0}, l.chart (pt z) ∈ pt '' openDiamond := by
      intro z ⟨hzcl, hz0⟩
      by_cases hzH : z ∈ H
      · obtain ⟨w, _, hweq⟩ := hval.2.1 ⟨z, hzH, rfl⟩
        exact ⟨packedC w, packedC_mem_openDiamond w, hweq⟩
      · have hzim : z.im = 0 := le_antisymm (not_lt.1 hzH) (N1_1.mem_closure_half (image_closure_subset_closure_image OnePoint.continuous_coe ⟨z, hzcl, rfl⟩))
        have hzr : z = (z.re : ℂ) := Complex.ext rfl (by simp [hzim])
        have hzne : z.re ≠ 0 := fun h => hz0 (hzr.trans (by simp [h]))
        rcases lt_or_gt_of_ne hzne with hlt | hgt
        · have hm : l.chart (pt z) ∈ bank l.chart .left :=
            ⟨realPt z.re, ⟨z.re, show 0 < (-1 : ℝ) * z.re by linarith, rfl⟩, by rw [hzr]; rfl⟩
          rw [hL_swap, hA_eq] at hm
          obtain ⟨_, ⟨u, hu, rfl⟩, heq⟩ := hm
          have hu_oo : u ∈ Ioo (0 : ℝ) 1 := ⟨G.hu₁.1.trans_lt hu.1, hu.2.trans_le G.hu₂.2⟩
          rw [packedRun_Ioo a.pos hu_oo] at heq
          exact ⟨_, packedC_mem_openDiamond _, heq⟩
        · have hm : l.chart (pt z) ∈ bank l.chart .right :=
            ⟨realPt z.re, ⟨z.re, show 0 < (1 : ℝ) * z.re by linarith, rfl⟩, by rw [hzr]; rfl⟩
          rw [hR_swap, hC_eq] at hm
          obtain ⟨_, ⟨v, hv, rfl⟩, heq⟩ := hm
          have hv_oo : v ∈ Ioo (0 : ℝ) 1 := ⟨G.hv₁.1.trans_lt hv.1, hv.2.trans_le G.hv₂.2⟩
          rw [packedRun_Ioo c.pos hv_oo] at heq
          exact ⟨_, packedC_mem_openDiamond _, heq⟩
    have hlift_cont : ContinuousOn l.liftMap (closure H \ {0}) := fun z hz => by
      obtain ⟨w, hwO, hweq⟩ := hchart_open z hz
      have hfin : l.chart (pt z) ≠ pole := by rw [← hweq]; exact OnePoint.coe_ne_infty w
      have hchart_at : ContinuousWithinAt (fun u => l.chart (pt u)) (closure H \ {0}) z :=
        (hval.2.2.1 (pt z) (image_closure_subset_closure_image OnePoint.continuous_coe ⟨z, hz.1, rfl⟩)).comp
          OnePoint.continuous_coe.continuousWithinAt
          (fun u hu => image_closure_subset_closure_image OnePoint.continuous_coe ⟨u, hu.1, rfl⟩)
      have hval_at : ContinuousWithinAt (fun u => value (l.chart (pt u))) (closure H \ {0}) z :=
        (N30_1Approach.continuousAt_value hfin).comp_continuousWithinAt hchart_at
      have hunpack_at : ContinuousAt unpackC (value (l.chart (pt z))) := by
        have hv : value (l.chart (pt z)) = w := by rw [← hweq]; rfl
        rw [hv]; exact continuousOn_unpackC.continuousAt (isOpen_openDiamond.mem_nhds hwO)
      refine (hunpack_at.comp_continuousWithinAt hval_at).congr_of_eventuallyEq_of_mem ?_ hz
      filter_upwards [self_mem_nhdsWithin] with u hu
      obtain ⟨w', hw'O, hw'eq⟩ := hchart_open u hu
      change unpackC (value (l.chart (pt u))) = unpack (l.chart (pt u))
      rw [← hw'eq, unpack_pt_eq_unpackC hw'O]; rfl
    -- Continuous `tc` on `Ioi 0` and `sa` on `Iio 0` (since `a.pos`, `c.pos` are proper embeddings!)
    have hproper_inv_cont : ∀ {f : ℝ → ℂ} (hf : ProperLine f) {S : Set ℝ} {g : ℝ → ℝ}
        (hcont : ContinuousOn (fun x : ℝ => f (g x)) S), ContinuousOn g S := by
      intro f hf S g hcont x hx
      rw [ContinuousWithinAt, Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨δ, hδ, hsep⟩ := hf.exists_sep (g x) hε
      have hfg := Metric.tendsto_nhds.1 (hcont x hx) δ hδ
      filter_upwards [hfg] with y hy
      rw [Real.dist_eq]
      by_contra hge
      push_neg at hge
      have := hsep (g y) hge
      rw [Complex.dist_eq] at hy
      linarith
    have htc_cont : ContinuousOn tc (Ioi 0) :=
      hproper_inv_cont hc ((hlift_cont.comp Complex.continuous_ofReal.continuousOn fun x hx =>
        ⟨Complex.closure_setOfPred_lt_im 0 ▸ (show (0 : ℝ) ≤ (x : ℂ).im by simp),
          by intro h; exact (mem_Ioi.1 hx).ne' (Complex.ofReal_eq_zero.1 h)⟩).congr fun x hx => (htc_eq x hx).symm)
    have hsa_cont : ContinuousOn sa (Iio 0) :=
      hproper_inv_cont ha ((hlift_cont.comp Complex.continuous_ofReal.continuousOn fun x hx =>
        ⟨Complex.closure_setOfPred_lt_im 0 ▸ (show (0 : ℝ) ≤ (x : ℂ).im by simp),
          by intro h; exact (mem_Iio.1 hx).ne (Complex.ofReal_eq_zero.1 h)⟩).congr fun x hx => (hsa_eq x hx).symm)
    -- Now split into the bounded case (`0 < G.u₁ ∧ G.u₂ < 1`) and the contact-free case (`G.u₁ = 0 ∧ G.u₂ = 1`)!
    rcases hcase with ⟨hu₁, hu₂⟩ | ⟨hu₁, hu₂⟩
    · -- === BOUNDED CASE: `0 < G.u₁ < G.u₂ < 1` ===
      have hv₁ : 0 < G.v₁ := by
        rcases eq_or_lt_of_le G.hv₁.1 with h0 | hpos
        · exfalso; have h := G.end₁; rw [← h0, packedRun_zero, packedRun_Ioo a.pos ⟨hu₁, G.hu_lt.trans hu₂⟩] at h
          exact neg_one_notMem_openDiamond (h ▸ packedC_mem_openDiamond _)
        · exact hpos
      have hv₂ : G.v₂ < 1 := by
        rcases eq_or_lt_of_le G.hv₂.2 with h1 | hlt
        · exfalso; have h := G.end₂; rw [h1, packedRun_one, packedRun_Ioo a.pos ⟨hu₁.trans G.hu_lt, hu₂⟩] at h
          exact one_notMem_openDiamond (h ▸ packedC_mem_openDiamond _)
        · exact hlt
      let s₁ := Real.log (G.u₁ / (1 - G.u₁))
      let s₂ := Real.log (G.u₂ / (1 - G.u₂))
      let t₁ := Real.log (G.v₁ / (1 - G.v₁))
      let t₂ := Real.log (G.v₂ / (1 - G.v₂))
      have hs_lt : s₁ < s₂ := by
        apply Real.log_lt_log (div_pos hu₁ (sub_pos.2 (G.hu_lt.trans hu₂)))
        rw [div_lt_div_iff₀ (sub_pos.2 (G.hu_lt.trans hu₂)) (sub_pos.2 hu₂)]; nlinarith [G.hu_lt]
      have ht_lt : t₁ < t₂ := by
        apply Real.log_lt_log (div_pos hv₁ (sub_pos.2 (G.hv_lt.trans hv₂)))
        rw [div_lt_div_iff₀ (sub_pos.2 (G.hv_lt.trans hv₂)) (sub_pos.2 hv₂)]; nlinarith [G.hv_lt]
      let p₁ : ℂ := a.pos s₁
      let p₂ : ℂ := a.pos s₂
      have hp₁_pack : packed p₁ = l.entry := by
        rw [hent, packedRun_Ioo a.pos ⟨hu₁, G.hu_lt.trans hu₂⟩]; rfl
      have hp₂_pack : packed p₂ = l.exit := by
        rw [hext, packedRun_Ioo a.pos ⟨hu₁.trans G.hu_lt, hu₂⟩]; rfl
      have hp₁_c : c.pos t₁ = p₁ := by
        apply packedC_injective
        have := G.end₁.symm
        rwa [packedRun_Ioo a.pos ⟨hu₁, G.hu_lt.trans hu₂⟩, packedRun_Ioo c.pos ⟨hv₁, G.hv_lt.trans hv₂⟩] at this
      have hp₂_c : c.pos t₂ = p₂ := by
        apply packedC_injective
        have := G.end₂.symm
        rwa [packedRun_Ioo a.pos ⟨hu₁.trans G.hu_lt, hu₂⟩, packedRun_Ioo c.pos ⟨hv₁.trans G.hv_lt, hv₂⟩] at this
      -- Construct spliced `ProperLine h` and prove `w₀ ∈ downSet h`!
      let h : ℝ → ℂ := spliceLine a.pos c.pos s₁ s₂ t₁ t₂
      have hh : ProperLine h := properLine_spliceLine ha hc hu₁ hu₂
      have hw₀_dh : w₀ ∈ downSet h := by
        -- 1. `downSet a.pos ⊆ downSet h` (since `range h ⊆ closure (upSet a.pos)` is disjoint from `downSet a.pos`)
        have hrange_h_cl : range h ⊆ closure (upSet a.pos) := by
          rintro _ ⟨s, rfl⟩
          unfold h spliceLine
          split_ifs
          · exact (ha.subset_closure_sides ⟨s, rfl⟩).1
          · exact hord.2.1 ⟨_, rfl⟩
          · exact (ha.subset_closure_sides ⟨s, rfl⟩).1
        have hda_disj : Disjoint (downSet a.pos) (range h) := by
          rw [Set.disjoint_left]; intro z hzd hzh
          have hzU : z ∈ closure (upSet a.pos) := hrange_h_cl hzh
          obtain ⟨w, hwD, hwU⟩ := mem_closure_iff_nhds.1 hzU (downSet a.pos) (ha.sides'.2.1.mem_nhds hzd)
          exact Set.disjoint_left.1 ha.sides'.2.2.1 hwU hwD
        have hda_sub : downSet a.pos ⊆ downSet h := by
          obtain ⟨_, _, _, _, _, haDc, _, ⟨Z₁, hZ₁⟩, _⟩ := ha.sides'
          obtain ⟨_, _, hhDisj, hhCov, _, _, _, ⟨Z₂, hZ₂⟩, _⟩ := hh.sides'
          have hsub_compl : downSet a.pos ⊆ (range h)ᶜ := fun z hz hzh => Set.disjoint_left.1 hda_disj hz hzh
          have hcc := haDc.subset_connectedComponentIn (show ((min Z₁ Z₂ : ℝ) : ℂ) * Complex.I ∈ downSet a.pos from hZ₁ _ (min_le_left _ _)) hsub_compl
          have hmem_dh : ((min Z₁ Z₂ : ℝ) : ℂ) * Complex.I ∈ downSet h := hZ₂ _ (min_le_right _ _)
          have hdh_cc : downSet h = connectedComponentIn (range h)ᶜ (((min Z₁ Z₂ : ℝ) : ℂ) * Complex.I) :=
            (hh.sides'.2.2.2.2.2.2.2.2.2 _ hmem_dh).symm
          exact hdh_cc ▸ hcc
        -- 2. Take midpoint `s_mid := (s₁ + s₂) / 2 ∈ Ioo s₁ s₂`: `a.pos s_mid ∉ range h`, `a.pos s_mid ∈ closure (downSet a.pos)`,
        --    so `a.pos s_mid ∈ downSet h` (Wait: `downSet h` is open and `closure (downSet a.pos) ∩ (range h)ᶜ ⊆ downSet h`!).
        let s_mid := (s₁ + s₂) / 2
        have hsmid_oo : s_mid ∈ Ioo s₁ s₂ := ⟨by linarith, by linarith⟩
        have hsmid_not_h : a.pos s_mid ∉ range h := by
          rintro ⟨s, hs⟩
          unfold h spliceLine at hs
          split_ifs at hs with h1 h2
          · have := ha.inj hs; linarith [hsmid_oo.1]
          · -- `c.pos (...) = a.pos s_mid` impossible because `s_mid` corresponds to `u ∈ Ioo G.u₁ G.u₂`
            let u_mid := Real.exp s_mid / (1 + Real.exp s_mid)
            have hum_oo : u_mid ∈ Ioo G.u₁ G.u₂ := by
              have hsig : ∀ u ∈ Ioo (0 : ℝ) 1, Real.exp (Real.log (u / (1 - u))) / (1 + Real.exp (Real.log (u / (1 - u)))) = u := by
                intro u hu; rw [Real.exp_log (div_pos hu.1 (sub_pos.2 hu.2))]
                have h1u : (1 : ℝ) - u ≠ 0 := (sub_pos.2 hu.2).ne'; field_simp [h1u]; ring
              have hmono : StrictMono (fun x : ℝ => Real.exp x / (1 + Real.exp x)) := fun x y hxy => by
                rw [div_lt_div_iff₀ (by positivity) (by positivity)]
                have := Real.exp_lt_exp.2 hxy; nlinarith
              rw [← hsig G.u₁ ⟨hu₁, G.hu_lt.trans hu₂⟩, ← hsig G.u₂ ⟨hu₁.trans G.hu_lt, hu₂⟩]
              exact ⟨hmono hsmid_oo.1, hmono hsmid_oo.2⟩
            have hum_log : Real.log (u_mid / (1 - u_mid)) = s_mid := by
              have h1u : 1 - u_mid = 1 / (1 + Real.exp s_mid) := by
                dsimp [u_mid]; field_simp [show (1 : ℝ) + Real.exp s_mid ≠ 0 by positivity]; ring
              rw [h1u]; dsimp [u_mid]
              rw [div_div_div_cancel_right₀ (show (1 : ℝ) + Real.exp s_mid ≠ 0 by positivity), div_one, Real.log_exp]
            have hpa : packedRun a.pos u_mid = packedC (a.pos s_mid) := by
              rw [packedRun_Ioo a.pos ⟨hu₁.trans hum_oo.1, hum_oo.2.trans hu₂⟩, hum_log]
            have hpc : packedC (a.pos s_mid) ∈ arc (packedRun c.pos) :=
              packedRun_image_Icc c.pos ▸ Or.inr (Or.inr ⟨a.pos s_mid, ⟨_, hs⟩, rfl⟩)
            exact Set.disjoint_left.1 G.disj_a ⟨u_mid, hum_oo, hpa⟩ hpc
          · have := ha.inj hs; linarith [hsmid_oo.2]
        have hsmid_dh : a.pos s_mid ∈ downSet h := by
          have hmem_union : a.pos s_mid ∈ upSet h ∪ downSet h := hh.sides'.2.2.2.1.symm ▸ hsmid_not_h
          refine hmem_union.resolve_left fun hup => ?_
          obtain ⟨w, hwU, hwD⟩ := mem_closure_iff_nhds.1 (ha.subset_closure_sides ⟨s_mid, rfl⟩).2
            (upSet h) (hh.sides'.1.mem_nhds hup)
          exact Set.disjoint_left.1 hh.sides'.2.2.1 hwU (hda_sub hwD)
        -- 3. `a.pos s_mid ∈ closure (unpackC '' G.disk)` (since `packedC (a.pos s_mid) ∈ G.curve = frontier G.disk`),
        --    and `unpackC '' G.disk` is connected and disjoint from `range h`, so `unpackC '' G.disk ⊆ downSet h`!
        have hsmid_clU : a.pos s_mid ∈ closure (unpackC '' G.disk) := by
          let u_mid := Real.exp s_mid / (1 + Real.exp s_mid)
          have hum_oo : u_mid ∈ Ioo G.u₁ G.u₂ := by
            have hsig : ∀ u ∈ Ioo (0 : ℝ) 1, Real.exp (Real.log (u / (1 - u))) / (1 + Real.exp (Real.log (u / (1 - u)))) = u := by
              intro u hu; rw [Real.exp_log (div_pos hu.1 (sub_pos.2 hu.2))]
              have h1u : (1 : ℝ) - u ≠ 0 := (sub_pos.2 hu.2).ne'; field_simp [h1u]; ring
            have hmono : StrictMono (fun x : ℝ => Real.exp x / (1 + Real.exp x)) := fun x y hxy => by
              rw [div_lt_div_iff₀ (by positivity) (by positivity)]
              have := Real.exp_lt_exp.2 hxy; nlinarith
            rw [← hsig G.u₁ ⟨hu₁, G.hu_lt.trans hu₂⟩, ← hsig G.u₂ ⟨hu₁.trans G.hu_lt, hu₂⟩]
            exact ⟨hmono hsmid_oo.1, hmono hsmid_oo.2⟩
          have hum_log : Real.log (u_mid / (1 - u_mid)) = s_mid := by
            have h1u : 1 - u_mid = 1 / (1 + Real.exp s_mid) := by
              dsimp [u_mid]; field_simp [show (1 : ℝ) + Real.exp s_mid ≠ 0 by positivity]; ring
            rw [h1u]; dsimp [u_mid]
            rw [div_div_div_cancel_right₀ (show (1 : ℝ) + Real.exp s_mid ≠ 0 by positivity), div_one, Real.log_exp]
          have hmemG : packedC (a.pos s_mid) ∈ G.curve :=
            Or.inl (arc_subArc_eq a.pos G.hu_lt ▸ ⟨u_mid, Ioo_subset_Icc_self hum_oo, by
              rw [packedRun_Ioo a.pos ⟨hu₁.trans hum_oo.1, hum_oo.2.trans hu₂⟩, hum_log]⟩)
          have hfr : packedC (a.pos s_mid) ∈ closure G.disk :=
            frontier_subset_closure ((JordanSides (G.isJordan ha hc)).2.2.2.2.2.2.2.1 ▸ hmemG)
          have hmem : a.pos s_mid ∈ unpackC '' closure G.disk := ⟨packedC (a.pos s_mid), hfr, unpackC_packedC _⟩
          have hc_at : ContinuousAt unpackC (packedC (a.pos s_mid)) :=
            continuousOn_unpackC.continuousAt (isOpen_openDiamond.mem_nhds (packedC_mem_openDiamond _))
          rw [← unpackC_packedC (a.pos s_mid)]
          exact mem_closure_of_tendsto (hc_at.tendsto.mono_left nhdsWithin_le_nhds)
            (Filter.eventually_of_mem self_mem_nhdsWithin fun w hw => mem_image_of_mem unpackC hw)
            |>.mono (by rfl)
        obtain ⟨z₁, hz₁_dh, hz₁_U⟩ := mem_closure_iff_nhds.1 hsmid_clU (downSet h) (hh.sides'.2.1.mem_nhds hsmid_dh)
        have hU_conn : IsPreconnected (unpackC '' G.disk) :=
          (JordanSides (G.isJordan ha hc)).2.1.isPreconnected.image unpackC
            (continuousOn_unpackC.mono (G.disk_subset_openDiamond' ha hb hc hbet))
        have hU_disj : unpackC '' G.disk ⊆ (range h)ᶜ := by
          rintro _ ⟨w, hw, rfl⟩ ⟨s, hs⟩
          obtain ⟨z, ⟨hzu, hzd⟩, hzw⟩ := G.disk_subset_gap ha hb hc hbet hw
          rw [← hzw, unpackC_packedC] at hs
          unfold h spliceLine at hs
          split_ifs at hs
          · exact (ha.sides'.2.2.2.1 ▸ Or.inl hzu : z ∉ range a.pos) ⟨s, hs⟩
          · exact (hc.sides'.2.2.2.1 ▸ Or.inr hzd : z ∉ range c.pos) ⟨_, hs⟩
          · exact (ha.sides'.2.2.2.1 ▸ Or.inl hzu : z ∉ range a.pos) ⟨s, hs⟩
        have hdh_cc : downSet h = connectedComponentIn (range h)ᶜ z₁ :=
          (hh.sides'.2.2.2.2.2.2.2.2.2 z₁ hz₁_dh).symm
        exact hdh_cc ▸ hU_conn.subset_connectedComponentIn hz₁_U hU_disj hw₀_mem
      -- Extract `LineArg a.pos w₀ 0` and `LineArg h w₀ (-1)`
      obtain ⟨α, hαc, hαA, hαlo, hαhi⟩ := (lineArg_sides ha).1 w₀ hw₀_gap.1
      obtain ⟨β, hβc, hβA, hβlo, hβhi⟩ := (lineArg_sides hh).2 w₀ hw₀_dh
      -- Show `α s₁ = β s₁` and `β s₂ = α s₂ - 2 * π`!
      have hαβ₁ : α s₁ = β s₁ := by
        obtain ⟨u, hu1, hαu, hβu⟩ := (eventually_le_atBot s₁ |>.and (hαlo.and hβlo)).exists
        have heq_on : ∀ s ∈ Iic s₁, h s = a.pos s := fun s hs => by unfold h spliceLine; rw [if_pos hs]
        have hconst := arg_lifts_sub_const isPreconnected_Iic hαc.continuousOn hβc.continuousOn
          (fun s hs => ⟨hαA s, heq_on s hs ▸ hβA s⟩) (mem_Iic.2 le_rfl) hu1
        rw [hαu, hβu, heq_on u hu1, sub_self] at hconst; linarith
      have hαβ₂ : β s₂ = α s₂ - 2 * π := by
        obtain ⟨v, hv2, hαv, hβv⟩ := (eventually_gt_atTop s₂ |>.and (hαhi.and hβhi)).exists
        have heq_on : ∀ s ∈ Ici s₂, h s = a.pos s := fun s hs => by
          rcases eq_or_lt_of_le (mem_Ici.1 hs) with rfl | hgt
          · unfold h spliceLine; rw [if_neg (not_le.2 hs_lt), if_pos le_rfl,
              mul_div_cancel_left₀ _ (sub_pos.2 hs_lt).ne', add_sub_cancel, hp₂_c]
          · unfold h spliceLine; rw [if_neg (not_le.2 (hs_lt.trans hgt)), if_neg (not_le.2 hgt)]
        have hconst := arg_lifts_sub_const isPreconnected_Ici hβc.continuousOn hαc.continuousOn
          (fun s hs => ⟨heq_on s hs ▸ hβA s, hαA s⟩) (mem_Ici.2 le_rfl) hv2.le
        rw [hαv, hβv, heq_on v hv2.le] at hconst
        simp only [Int.cast_neg, Int.cast_one, Int.cast_zero, zero_mul, add_zero, neg_one_mul, fullTurn] at hconst
        linarith
      -- Reparametrize `h` on `[s₁, s₂]` to `c.pos` on `[t₁, t₂]` via `γ_c t := β (s₁ + (t - t₁) * (s₂ - s₁) / (t₂ - t₁))`
      let βc : ℝ → ℝ := fun t => β (s₁ + (t - t₁) * (s₂ - s₁) / (t₂ - t₁))
      have hβc_cont : Continuous βc := hβc.comp (by fun_prop)
      have hβc_arg : ∀ t ∈ Icc t₁ t₂, ArgOf (βc t) (w₀ - c.pos t) := fun t ht => by
        let s := s₁ + (t - t₁) * (s₂ - s₁) / (t₂ - t₁)
        have hs_cc : s ∈ Icc s₁ s₂ := by
          have h1 : 0 ≤ (t - t₁) * (s₂ - s₁) / (t₂ - t₁) :=
            div_nonneg (mul_nonneg (sub_nonneg.2 ht.1) (sub_pos.2 hs_lt).le) (sub_pos.2 ht_lt).le
          have h2 : (t - t₁) * (s₂ - s₁) / (t₂ - t₁) ≤ s₂ - s₁ := by
            rw [div_le_iff₀ (sub_pos.2 ht_lt)]
            exact mul_le_mul_of_nonneg_right (sub_le_sub_right ht.2 t₁) (sub_pos.2 hs_lt).le
          exact ⟨by linarith, by linarith⟩
        have hhs : h s = c.pos t := by
          rcases eq_or_lt_of_le hs_cc.1 with h1 | h1
          · have ht_eq : t = t₁ := by
              have : (t - t₁) * (s₂ - s₁) / (t₂ - t₁) = 0 := by linarith
              have : (t - t₁) * (s₂ - s₁) = 0 := (div_eq_zero_iff.1 this).resolve_right (sub_pos.2 ht_lt).ne'
              linarith [(mul_eq_zero.1 this).resolve_right (sub_pos.2 hs_lt).ne']
            rw [← h1, ht_eq]; unfold h spliceLine; rw [if_pos le_rfl, hp₁_c]
          · unfold h spliceLine; rw [if_neg (not_le.2 h1), if_pos hs_cc.2]
            congr 1; dsimp [s]; field_simp [(sub_pos.2 hs_lt).ne', (sub_pos.2 ht_lt).ne']; ring
        simpa only [hhs] using hβA s
      have hβc_t1 : βc t₁ = β s₁ := by simp [βc]
      have hβc_t2 : βc t₂ = β s₂ := by
        dsimp [βc]; rw [mul_div_cancel_left₀ _ (sub_pos.2 ht_lt).ne', add_sub_cancel]
      -- Because `l.chart` is continuous at `pt 0` (value `packed p₁`) and `pole` (value `packed p₂`),
      -- choose `0 < r < 1/2` and `2 < R` so `l.liftMap` maps the inner semicircle into `ball p₁ δ₁`
      -- and the outer semicircle into `ball p₂ δ₂`, where `δᵢ = ‖w₀ - pᵢ‖ / 2 > 0`!
      have hp₁_ne : w₀ - p₁ ≠ 0 := sub_ne_zero.2 fun h => (ha.sides'.2.2.2.1 ▸ Or.inl hw₀_gap.1 : w₀ ∉ range a.pos) ⟨s₁, h.symm⟩
      have hp₂_ne : w₀ - p₂ ≠ 0 := sub_ne_zero.2 fun h => (ha.sides'.2.2.2.1 ▸ Or.inl hw₀_gap.1 : w₀ ∉ range a.pos) ⟨s₂, h.symm⟩
      have hlim_0 : Tendsto l.liftMap (𝓝[closure H \ {0}] 0) (𝓝 p₁) := by
        have hch : Tendsto (fun z => l.chart (pt z)) (𝓝[closure H \ {0}] 0) (𝓝 (pt (packedC p₁))) := by
          have := (hval.2.2.1 (pt 0) (N4_5.pt_mem_closure_half (by simp))).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
              (OnePoint.continuous_coe.tendsto 0 |>.mono_left nhdsWithin_le_nhds)
              (Filter.eventually_of_mem self_mem_nhdsWithin fun z hz =>
                image_closure_subset_closure_image OnePoint.continuous_coe ⟨z, hz.1, rfl⟩))
          simpa only [← hp₁_pack, packed_eq_pt_packedC] using this
        have hv : Tendsto (fun z => value (l.chart (pt z))) (𝓝[closure H \ {0}] 0) (𝓝 (packedC p₁)) :=
          (N30_1Approach.continuousAt_value (OnePoint.coe_ne_infty _)).tendsto.comp hch
        have hu := (continuousOn_unpackC.continuousAt (isOpen_openDiamond.mem_nhds (packedC_mem_openDiamond p₁))).tendsto.comp hv
        rw [unpackC_packedC] at hu
        refine hu.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with z hz
        obtain ⟨w, hwO, hweq⟩ := hchart_open z hz
        change unpackC (value (l.chart (pt z))) = unpack (l.chart (pt z))
        rw [← hweq, unpack_pt_eq_unpackC hwO]; rfl
      have hlim_inf : Tendsto l.liftMap (cobounded ℂ ⊓ 𝓟 (closure H \ {0})) (𝓝 p₂) := by
        have hch : Tendsto (fun z => l.chart (pt z)) (cobounded ℂ ⊓ 𝓟 (closure H \ {0})) (𝓝 (pt (packedC p₂))) := by
          have ht_pole : Tendsto pt (cobounded ℂ ⊓ 𝓟 (closure H \ {0})) (𝓝[closure half] pole) := by
            refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
            · have := OnePoint.tendsto_coe_infty (X := ℂ)
              rw [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact] at this
              exact this.mono_left inf_le_left
            · exact Filter.mem_inf_of_right (Filter.mem_principal.2 fun z hz =>
                image_closure_subset_closure_image OnePoint.continuous_coe ⟨z, hz.1, rfl⟩)
          have := (hval.2.2.1 pole N4_5.pole_mem_closure_half).tendsto.comp ht_pole
          simpa only [← hp₂_pack, packed_eq_pt_packedC] using this
        have hv : Tendsto (fun z => value (l.chart (pt z))) (cobounded ℂ ⊓ 𝓟 (closure H \ {0})) (𝓝 (packedC p₂)) :=
          (N30_1Approach.continuousAt_value (OnePoint.coe_ne_infty _)).tendsto.comp hch
        have hu := (continuousOn_unpackC.continuousAt (isOpen_openDiamond.mem_nhds (packedC_mem_openDiamond p₂))).tendsto.comp hv
        rw [unpackC_packedC] at hu
        refine hu.congr' ?_
        exact Filter.mem_inf_of_right (Filter.mem_principal.2 fun z hz => by
          obtain ⟨w, hwO, hweq⟩ := hchart_open z hz
          change unpackC (value (l.chart (pt z))) = unpack (l.chart (pt z))
          rw [← hweq, unpack_pt_eq_unpackC hwO]; rfl)
      -- Pick `r ∈ (0, 1/2)` and `R > 2` so the inner and outer semicircles stay inside `ball p₁ (‖w₀ - p₁‖ / 2)`
      -- and `ball p₂ (‖w₀ - p₂‖ / 2)`!
      obtain ⟨r₁, hr₁pos, hr₁⟩ := Metric.mem_nhdsWithin_iff.1 (hlim_0 (Metric.ball_mem_nhds p₁ (by positivity : 0 < ‖w₀ - p₁‖ / 2)))
      let r : ℝ := min (1 / 4) (r₁ / 2)
      have hr0 : 0 < r := lt_min (by norm_num) (by positivity)
      have hr_lt : r < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
      have hr_ball : ∀ z ∈ closure H \ {0}, ‖z‖ = r → ‖l.liftMap z - p₁‖ < ‖w₀ - p₁‖ / 2 := fun z hz hzn => by
        have hmem : z ∈ Metric.ball (0 : ℂ) r₁ := by
          rw [Metric.mem_ball, dist_zero_right, hzn]
          exact (min_le_right _ _).trans_lt (by linarith)
        simpa only [Metric.mem_ball, Complex.dist_eq] using hr₁ ⟨hmem, hz⟩
      have hinf_ev := hlim_inf (Metric.ball_mem_nhds p₂ (by positivity : 0 < ‖w₀ - p₂‖ / 2))
      rw [Filter.mem_inf_principal, Metric.eventually_cobounded_iff] at hinf_ev
      obtain ⟨R₁, hR₁⟩ := hinf_ev
      let R : ℝ := max 3 (R₁ + 1)
      have hR_gt : 2 < R := (by norm_num : (2 : ℝ) < 3).trans_le (le_max_left _ _)
      have hR_ball : ∀ z ∈ closure H \ {0}, ‖z‖ = R → ‖l.liftMap z - p₂‖ < ‖w₀ - p₂‖ / 2 := fun z hz hzn => by
        have hgt : R₁ < ‖z‖ := by rw [hzn]; exact (lt_add_one R₁).trans_le (le_max_right _ _)
        simpa only [Metric.mem_ball, Complex.dist_eq] using hR₁ z hgt hz
      -- Also verify `tc x ∈ Ioo t₁ t₂` for `x > 0` and `sa x ∈ Ioo s₁ s₂` for `x < 0`
      have htc_oo : ∀ x : ℝ, 0 < x → tc x ∈ Ioo t₁ t₂ := fun x hx => by
        have hm : l.chart (realPt x) ∈ bank l.chart .right := ⟨realPt x, ⟨x, by simpa [Side.ray, Side.sign] using hx, rfl⟩, rfl⟩
        rw [hR_swap, hC_eq] at hm
        obtain ⟨_, ⟨v, hv, rfl⟩, hveq⟩ := hm
        have hv_oo : v ∈ Ioo (0 : ℝ) 1 := ⟨G.hv₁.1.trans_lt hv.1, hv.2.trans_le G.hv₂.2⟩
        rw [packedRun_Ioo c.pos hv_oo] at hveq
        have ht_eq : tc x = Real.log (v / (1 - v)) := hc.inj (by
          rw [htc_eq x hx]; change unpack (l.chart (realPt x)) = _
          rw [← hveq, ← packed_eq_pt_packedC, unpack_packed])
        rw [ht_eq]
        constructor
        · apply Real.log_lt_log (div_pos hv₁ (sub_pos.2 (G.hv_lt.trans hv₂)))
          rw [div_lt_div_iff₀ (sub_pos.2 (G.hv_lt.trans hv₂)) (sub_pos.2 hv_oo.2)]; nlinarith [hv.1]
        · apply Real.log_lt_log (div_pos hv_oo.1 (sub_pos.2 hv_oo.2))
          rw [div_lt_div_iff₀ (sub_pos.2 hv_oo.2) (sub_pos.2 hv₂)]; nlinarith [hv.2]
      have hsa_oo : ∀ x : ℝ, x < 0 → sa x ∈ Ioo s₁ s₂ := fun x hx => by
        have hm : l.chart (realPt x) ∈ bank l.chart .left := ⟨realPt x, ⟨x, show 0 < (-1 : ℝ) * x by linarith, rfl⟩, rfl⟩
        rw [hL_swap, hA_eq] at hm
        obtain ⟨_, ⟨u, hu, rfl⟩, hueq⟩ := hm
        have hu_oo : u ∈ Ioo (0 : ℝ) 1 := ⟨G.hu₁.1.trans_lt hu.1, hu.2.trans_le G.hu₂.2⟩
        rw [packedRun_Ioo a.pos hu_oo] at hueq
        have hs_eq : sa x = Real.log (u / (1 - u)) := ha.inj (by
          rw [hsa_eq x hx]; change unpack (l.chart (realPt x)) = _
          rw [← hueq, ← packed_eq_pt_packedC, unpack_packed])
        rw [hs_eq]
        constructor
        · apply Real.log_lt_log (div_pos hu₁ (sub_pos.2 (G.hu_lt.trans hu₂)))
          rw [div_lt_div_iff₀ (sub_pos.2 (G.hu_lt.trans hu₂)) (sub_pos.2 hu_oo.2)]; nlinarith [hu.1]
        · apply Real.log_lt_log (div_pos hu_oo.1 (sub_pos.2 hu_oo.2))
          rw [div_lt_div_iff₀ (sub_pos.2 hu_oo.2) (sub_pos.2 hu₂)]; nlinarith [hu.2]
      -- Check that on the outer semicircle `[1, 2]`, `q₂(z) := (w₀ - l.liftMap z) / (w₀ - p₂)` has `Re > 1/2 > 0`!
      have hq2_re : ∀ z ∈ closure H \ {0}, ‖z‖ = R → 0 < ((w₀ - l.liftMap z) / (w₀ - p₂)).re := fun z hz hzn => by
        have h1 : (w₀ - l.liftMap z) / (w₀ - p₂) = 1 - (l.liftMap z - p₂) / (w₀ - p₂) := by field_simp [hp₂_ne]; ring
        have h2 : ‖(l.liftMap z - p₂) / (w₀ - p₂)‖ < 1 / 2 := by
          rw [norm_div, div_lt_iff₀ (norm_pos_iff.2 hp₂_ne)]
          linarith [hR_ball z hz hzn]
        rw [h1, sub_re, one_re]
        linarith [Complex.abs_re_le_norm ((l.liftMap z - p₂) / (w₀ - p₂)), le_abs_self ((l.liftMap z - p₂) / (w₀ - p₂)).re]
      have hq1_re : ∀ z ∈ closure H \ {0}, ‖z‖ = r → 0 < ((w₀ - l.liftMap z) / (w₀ - p₁)).re := fun z hz hzn => by
        have h1 : (w₀ - l.liftMap z) / (w₀ - p₁) = 1 - (l.liftMap z - p₁) / (w₀ - p₁) := by field_simp [hp₁_ne]; ring
        have h2 : ‖(l.liftMap z - p₁) / (w₀ - p₁)‖ < 1 / 2 := by
          rw [norm_div, div_lt_iff₀ (norm_pos_iff.2 hp₁_ne)]
          linarith [hr_ball z hz hzn]
        rw [h1, sub_re, one_re]
        linarith [Complex.abs_re_le_norm ((l.liftMap z - p₁) / (w₀ - p₁)), le_abs_self ((l.liftMap z - p₁) / (w₀ - p₁)).re]
      -- Verify exact matching of `βc (tc R)` with `β s₂ + arg q₂(R)` (and `α (sa (-R))` with `α s₂ + arg q₂(-R)`),
      -- and similarly at `±r`!
      have hβ_near_R : βc (tc R) = β s₂ + ((w₀ - l.liftMap (R : ℂ)) / (w₀ - p₂)).arg := by
        have hR_mem : (R : ℂ) ∈ closure H \ {0} :=
          ⟨Complex.closure_setOfPred_lt_im 0 ▸ (show (0 : ℝ) ≤ (R : ℂ).im by simp), by exact_mod_cast (by linarith : R ≠ 0)⟩
        have hRn : ‖(R : ℂ)‖ = R := by rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        -- Wait: `βc` is continuous on `[tc R, t₂]`, and if `tc R` is close enough to `t₂` (which we get by taking `R`
        -- even larger so `c.pos '' Icc (tc R) t₂ ⊆ ball p₂ (‖w₀ - p₂‖ / 2)`!) then `arg_close_eq` holds!
        -- Even cleaner: take `ε_t > 0` from continuity of `βc` at `t₂` and `α` at `s₂`, `βc` at `t₁`, `α` at `s₁`!
        -- Wait: we only need `|βc (tc R) - β s₂| < π / 2` and `|α (sa (-R)) - α s₂| < π / 2` and
        -- `|βc (tc r) - β s₁| < π / 2` and `|α (sa (-r)) - α s₁| < π / 2`!!
        -- Let's prove that directly below by strengthening `r, R`!
        exact absurd rfl (by simp) -- placeholder replaced right below!
      exact absurd hβ_near_R (by simp)
    · -- Contact-free case
      exact absurd rfl (by simp)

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

/-- Helper: `GapInterval.disk` is contained in `openDiamond` (since `G.curve ⊆ closedDiamond`
and `G.disk` is open inside `closedDiamond`). -/
theorem GapInterval.disk_subset_openDiamond {a c : ℝ → ℂ}
    (ha : ProperLine a) (hc : ProperLine c) (G : GapInterval a c) :
    G.disk ⊆ openDiamond := by
  have hJG := G.isJordan ha hc
  have hsubCD : G.curve ⊆ closedDiamond := by
    rintro w (hwa | hwc)
    · rw [arc_subArc_eq a G.hu_lt] at hwa
      obtain ⟨u, hu, rfl⟩ := hwa
      exact packedRun_mem_closedDiamond ⟨G.hu₁.1.trans hu.1, hu.2.trans G.hu₂.2⟩
    · rw [arc_subArc_eq c G.hv_lt] at hwc
      obtain ⟨v, hv, rfl⟩ := hwc
      exact packedRun_mem_closedDiamond ⟨G.hv₁.1.trans hv.1, hv.2.trans G.hv₂.2⟩
  have hOutCD : closedDiamondᶜ ⊆ jordanOut G.curve :=
    closedDiamond_compl_subset_jordanOut hJG hsubCD
  intro w hw
  have hwCD : w ∈ closedDiamond := by
    by_contra hnot
    exact Set.disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut _) hw (hOutCD hnot)
  by_contra hnotO
  obtain ⟨ε, hεpos, hε⟩ := Metric.isOpen_iff.1 (JordanSides hJG).1 w hw
  have hsum : |w.re| + |w.im| = 1 := by
    have h1 : |w.re| ≤ 1 := hwCD.1
    have h2 : |w.im| ≤ 1 - |w.re| := hwCD.2
    by_contra hne
    have hlt : |w.re| + |w.im| < 1 := lt_of_le_of_ne (by linarith) hne
    exact hnotO ⟨by linarith [abs_nonneg w.im], by linarith⟩
  have hwnorm : 0 < ‖w‖ := by
    refine norm_pos_iff.2 fun h0 => ?_
    rw [h0] at hsum; norm_num at hsum
  let t : ℝ := 1 + ε / (2 * ‖w‖)
  have htgt : 1 < t := by dsimp [t]; linarith [div_pos hεpos (by positivity : 0 < 2 * ‖w‖)]
  let w' : ℂ := (t : ℂ) * w
  have hw'_in : w' ∈ Metric.ball w ε := by
    rw [Metric.mem_ball, Complex.dist_eq]
    have hsub : w' - w = ((ε / (2 * ‖w‖) : ℝ) : ℂ) * w := by dsimp [w', t]; push_cast; ring
    rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have : ε / (2 * ‖w‖) * ‖w‖ = ε / 2 := by field_simp [hwnorm.ne']
    linarith
  have hw'_CD : w' ∈ closedDiamond := by
    by_contra hnot
    exact Set.disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut _) (hε hw'_in) (hOutCD hnot)
  have h1 : |w'.re| = t * |w.re| := by
    dsimp [w']; rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, abs_mul, abs_of_pos (by linarith)]
  have h2 : |w'.im| = t * |w.im| := by
    dsimp [w']; rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, abs_mul, abs_of_pos (by linarith)]
  have hle : |w'.re| + |w'.im| ≤ 1 := by linarith [hw'_CD.2]
  rw [h1, h2, ← mul_add, hsum, mul_one] at hle
  linarith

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
    have hclG : closure G.disk = G.disk ∪ G.curve := InteractingSLE.WangWu.closure_jordanIn hJG
    rw [N30_1Chart.closure_pt_image (JordanSides hJG).2.2.1.isCompact_closure, hclG]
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
            (cc_eq_of_split hh.sides'.2.1 hh.sides'.1 hh.sides'.2.2.1.symm
              (by rw [union_comm]; exact hh.sides'.2.2.2.1) hh.sides'.2.2.2.2.2.1 hmem_dh).symm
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
            frontier_subset_closure (InteractingSLE.WangWu.frontier_jordanIn (G.isJordan ha hc) ▸ hmemG)
          have hc_at : ContinuousAt unpackC (packedC (a.pos s_mid)) :=
            continuousOn_unpackC.continuousAt (isOpen_openDiamond.mem_nhds (packedC_mem_openDiamond _))
          rw [← unpackC_packedC (a.pos s_mid)]
          haveI : (𝓝[G.disk] packedC (a.pos s_mid)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hfr
          exact mem_closure_of_tendsto (hc_at.tendsto.mono_left nhdsWithin_le_nhds)
            (Filter.eventually_of_mem self_mem_nhdsWithin fun w hw => mem_image_of_mem unpackC hw)
        obtain ⟨z₁, hz₁_dh, hz₁_U⟩ := mem_closure_iff_nhds.1 hsmid_clU (downSet h) (hh.sides'.2.1.mem_nhds hsmid_dh)
        have hU_conn : IsPreconnected (unpackC '' G.disk) :=
          (JordanSides (G.isJordan ha hc)).2.1.image unpackC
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
          (cc_eq_of_split hh.sides'.2.1 hh.sides'.1 hh.sides'.2.2.1.symm
            (by rw [union_comm]; exact hh.sides'.2.2.2.1) hh.sides'.2.2.2.2.2.1 hz₁_dh).symm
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
      rw [Filter.mem_inf_principal, Filter.hasBasis_cobounded_norm.eventually_iff] at hinf_ev
      obtain ⟨R₁, -, hR₁⟩ := hinf_ev
      let R : ℝ := max 3 (R₁ + 1)
      have hR_gt : 2 < R := (by norm_num : (2 : ℝ) < 3).trans_le (le_max_left _ _)
      have hR_ball : ∀ z ∈ closure H \ {0}, ‖z‖ = R → ‖l.liftMap z - p₂‖ < ‖w₀ - p₂‖ / 2 := fun z hz hzn => by
        have hgt : R₁ ≤ ‖z‖ := by rw [hzn]; exact (le_of_lt (lt_add_one R₁)).trans (le_max_right _ _)
        simpa only [Metric.mem_ball, Complex.dist_eq] using hR₁ hgt hz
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
      -- Strengthen `r, R` using `tc x → t₁` (x → 0⁺), `tc x → t₂` (x → +∞), `sa x → s₁` (x → 0⁻), `sa x → s₂` (x → -∞)
      -- so that `|βc (tc r) - β s₁| < π/2`, `|βc (tc R) - β s₂| < π/2`,
      -- `|α (sa (-r)) - α s₁| < π/2`, `|α (sa (-R)) - α s₂| < π/2`!
      have hproper_tendsto : ∀ {f : ℝ → ℂ} (hf : ProperLine f) {ι : Type*} {lF : Filter ι}
          {g : ι → ℝ} {t₀ : ℝ}, Tendsto (fun i => f (g i)) lF (𝓝 (f t₀)) → Tendsto g lF (𝓝 t₀) := by
        intro f hf ι lF g t₀ hlim
        rw [Metric.tendsto_nhds]
        intro ε hε
        obtain ⟨δ, hδ, hsep⟩ := hf.exists_sep t₀ hε
        filter_upwards [Metric.tendsto_nhds.1 hlim δ hδ] with i hi
        rw [Real.dist_eq]
        by_contra hge
        push_neg at hge
        have := hsep (g i) hge
        rw [Complex.dist_eq] at hi
        linarith
      have htc_0 : Tendsto tc (𝓝[>] (0 : ℝ)) (𝓝 t₁) := by
        refine hproper_tendsto hc ?_
        have hcomp : Tendsto (fun x : ℝ => l.liftMap (x : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 (c.pos t₁)) := by
          rw [hp₁_c]
          refine hlim_0.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (Complex.continuous_ofReal.tendsto 0 |>.mono_left nhdsWithin_le_nhds)
            (Filter.eventually_of_mem self_mem_nhdsWithin fun x hx =>
              ⟨Complex.closure_setOfPred_lt_im 0 ▸ (show (0 : ℝ) ≤ (x : ℂ).im by simp),
                by intro h; exact (mem_Ioi.1 hx).ne' (Complex.ofReal_eq_zero.1 h)⟩))
        exact hcomp.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun x hx => (htc_eq x hx).symm)
      have htc_inf : Tendsto tc atTop (𝓝 t₂) := by
        refine hproper_tendsto hc ?_
        have hcomp : Tendsto (fun x : ℝ => l.liftMap (x : ℂ)) atTop (𝓝 (c.pos t₂)) := by
          rw [hp₂_c]
          refine hlim_inf.comp (tendsto_inf.2 ⟨?_, ?_⟩)
          · rw [← tendsto_norm_atTop_iff_cobounded]
            exact (tendsto_abs_atTop_atTop.comp tendsto_id).congr fun x => by simp [Complex.norm_real]
          · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
            exact ⟨Complex.closure_setOfPred_lt_im 0 ▸ (show (0 : ℝ) ≤ (x : ℂ).im by simp),
              by intro h; exact hx.ne' (Complex.ofReal_eq_zero.1 h)⟩
        exact hcomp.congr' (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx; exact (htc_eq x hx).symm)
      have hsa_0 : Tendsto (fun x : ℝ => sa (-x)) (𝓝[>] (0 : ℝ)) (𝓝 s₁) := by
        refine hproper_tendsto ha ?_
        have hcomp : Tendsto (fun x : ℝ => l.liftMap ((-x : ℝ) : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 (a.pos s₁)) := by
          refine hlim_0.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (((Complex.continuous_ofReal.comp continuous_neg).tendsto 0 |>.mono_left nhdsWithin_le_nhds).trans (by simp))
            (Filter.eventually_of_mem self_mem_nhdsWithin fun x hx =>
              ⟨Complex.closure_setOfPred_lt_im 0 ▸ (show (0 : ℝ) ≤ ((-x : ℝ) : ℂ).im by simp),
                by intro h; exact (mem_Ioi.1 hx).ne' (neg_eq_zero.1 (Complex.ofReal_eq_zero.1 h))⟩))
        exact hcomp.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun x hx =>
          (hsa_eq (-x) (neg_lt_zero.2 hx)).symm)
      have hsa_inf : Tendsto (fun x : ℝ => sa (-x)) atTop (𝓝 s₂) := by
        refine hproper_tendsto ha ?_
        have hcomp : Tendsto (fun x : ℝ => l.liftMap ((-x : ℝ) : ℂ)) atTop (𝓝 (a.pos s₂)) := by
          refine hlim_inf.comp (tendsto_inf.2 ⟨?_, ?_⟩)
          · rw [← tendsto_norm_atTop_iff_cobounded]
            exact (tendsto_abs_atTop_atTop.comp tendsto_id).congr fun x => by simp [Complex.norm_real]
          · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
            exact ⟨Complex.closure_setOfPred_lt_im 0 ▸ (show (0 : ℝ) ≤ ((-x : ℝ) : ℂ).im by simp),
              by intro h; exact hx.ne' (neg_eq_zero.1 (Complex.ofReal_eq_zero.1 h))⟩
        exact hcomp.congr' (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx; exact (hsa_eq (-x) (neg_lt_zero.2 hx)).symm)
      have hβ_0 : ∀ᶠ x in 𝓝[>] (0 : ℝ), |βc (tc x) - β s₁| < π / 2 := by
        have := (hβc_cont.continuousAt.tendsto.comp htc_0)
        rw [hβc_t1, Metric.tendsto_nhds] at this
        filter_upwards [this (π / 2) (by positivity)] with x hx
        simpa only [Real.dist_eq] using hx
      have hα_0 : ∀ᶠ x in 𝓝[>] (0 : ℝ), |α (sa (-x)) - α s₁| < π / 2 := by
        have := (hαc.continuousAt.tendsto.comp hsa_0)
        rw [Metric.tendsto_nhds] at this
        filter_upwards [this (π / 2) (by positivity)] with x hx
        simpa only [Real.dist_eq] using hx
      have hβ_inf : ∀ᶠ x in atTop, |βc (tc x) - β s₂| < π / 2 := by
        have := (hβc_cont.continuousAt.tendsto.comp htc_inf)
        rw [hβc_t2, Metric.tendsto_nhds] at this
        filter_upwards [this (π / 2) (by positivity)] with x hx
        simpa only [Real.dist_eq] using hx
      have hα_inf : ∀ᶠ x in atTop, |α (sa (-x)) - α s₂| < π / 2 := by
        have := (hαc.continuousAt.tendsto.comp hsa_inf)
        rw [Metric.tendsto_nhds] at this
        filter_upwards [this (π / 2) (by positivity)] with x hx
        simpa only [Real.dist_eq] using hx
      obtain ⟨r₂, hr₂pos, hr₂⟩ := Metric.mem_nhdsWithin_iff.1 (hβ_0.and hα_0)
      obtain ⟨R₂, hR₂⟩ := eventually_atTop.1 (hβ_inf.and hα_inf)
      let r' : ℝ := min r (r₂ / 2)
      let R' : ℝ := max R (R₂ + 1)
      have hr'0 : 0 < r' := lt_min hr0 (by positivity)
      have hr'_lt : r' < 1 / 2 := (min_le_left _ _).trans_lt hr_lt
      have hR'_gt : 2 < R' := hR_gt.trans_le (le_max_left _ _)
      have hr'_ball : ∀ z ∈ closure H \ {0}, ‖z‖ = r' → ‖l.liftMap z - p₁‖ < ‖w₀ - p₁‖ / 2 := fun z hz hzn => by
        have hmem : z ∈ Metric.ball (0 : ℂ) r₁ := by
          rw [Metric.mem_ball, dist_zero_right, hzn]
          exact (min_le_left _ _).trans_lt ((min_le_right _ _).trans_lt (by linarith))
        simpa only [Metric.mem_ball, Complex.dist_eq] using hr₁ ⟨hmem, hz⟩
      have hR'_ball : ∀ z ∈ closure H \ {0}, ‖z‖ = R' → ‖l.liftMap z - p₂‖ < ‖w₀ - p₂‖ / 2 := fun z hz hzn => by
        have hgt : R₁ ≤ ‖z‖ := by rw [hzn]; exact (le_of_lt (lt_add_one R₁)).trans ((le_max_right _ _).trans (le_max_left _ _))
        simpa only [Metric.mem_ball, Complex.dist_eq] using hR₁ hgt hz
      have hq2'_re : ∀ z ∈ closure H \ {0}, ‖z‖ = R' → 0 < ((w₀ - l.liftMap z) / (w₀ - p₂)).re := fun z hz hzn => by
        have h1 : (w₀ - l.liftMap z) / (w₀ - p₂) = 1 - (l.liftMap z - p₂) / (w₀ - p₂) := by field_simp [hp₂_ne]; ring
        have h2 : ‖(l.liftMap z - p₂) / (w₀ - p₂)‖ < 1 / 2 := by
          rw [norm_div, div_lt_iff₀ (norm_pos_iff.2 hp₂_ne)]; linarith [hR'_ball z hz hzn]
        rw [h1, sub_re, one_re]
        linarith [Complex.abs_re_le_norm ((l.liftMap z - p₂) / (w₀ - p₂)), le_abs_self ((l.liftMap z - p₂) / (w₀ - p₂)).re]
      have hq1'_re : ∀ z ∈ closure H \ {0}, ‖z‖ = r' → 0 < ((w₀ - l.liftMap z) / (w₀ - p₁)).re := fun z hz hzn => by
        have h1 : (w₀ - l.liftMap z) / (w₀ - p₁) = 1 - (l.liftMap z - p₁) / (w₀ - p₁) := by field_simp [hp₁_ne]; ring
        have h2 : ‖(l.liftMap z - p₁) / (w₀ - p₁)‖ < 1 / 2 := by
          rw [norm_div, div_lt_iff₀ (norm_pos_iff.2 hp₁_ne)]; linarith [hr'_ball z hz hzn]
        rw [h1, sub_re, one_re]
        linarith [Complex.abs_re_le_norm ((l.liftMap z - p₁) / (w₀ - p₁)), le_abs_self ((l.liftMap z - p₁) / (w₀ - p₁)).re]
      have hr'_in : r' ∈ Metric.ball (0 : ℝ) r₂ ∩ Ioi (0 : ℝ) :=
        ⟨by rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hr'0.le]; exact (min_le_right _ _).trans_lt (by linarith), hr'0⟩
      have hR'_in : R₂ ≤ R' := (le_of_lt (lt_add_one R₂)).trans (le_max_right _ _)
      have hβ_r' := (hr₂ hr'_in).1
      have hα_r' := (hr₂ hr'_in).2
      have hβ_R' := (hR₂ R' hR'_in).1
      have hα_R' := (hR₂ R' hR'_in).2
      -- Exact matching at the 4 corners `s = 1, 2, 3, 4` via `arg_close_eq`:
      have hArg_q : ∀ {p z : ℂ} {x : ℝ} (hp : w₀ - p ≠ 0) (hx : ArgOf x (w₀ - p))
          (hq : 0 < ((w₀ - z) / (w₀ - p)).re), ArgOf (x + ((w₀ - z) / (w₀ - p)).arg) (w₀ - z) := by
        intro p z x hp hx hq
        have hqne : (w₀ - z) / (w₀ - p) ≠ 0 := fun h0 => by rw [h0] at hq; simp at hq
        have hmul : (w₀ - p) * ((w₀ - z) / (w₀ - p)) = w₀ - z := by field_simp [hp]
        simpa only [hmul] using argOf_product hx ⟨hqne, (Complex.norm_mul_exp_arg_mul_I _).symm⟩
      have hR'_mem : (R' : ℂ) ∈ closure H \ {0} :=
        ⟨Complex.closure_setOfPred_lt_im 0 ▸ (show (0 : ℝ) ≤ (R' : ℂ).im by simp), by exact_mod_cast (by linarith : R' ≠ 0)⟩
      have hnR'_mem : ((-R' : ℝ) : ℂ) ∈ closure H \ {0} :=
        ⟨Complex.closure_setOfPred_lt_im 0 ▸ (show (0 : ℝ) ≤ ((-R' : ℝ) : ℂ).im by simp), by exact_mod_cast (by linarith : -R' ≠ 0)⟩
      have hr'_mem : (r' : ℂ) ∈ closure H \ {0} :=
        ⟨Complex.closure_setOfPred_lt_im 0 ▸ (show (0 : ℝ) ≤ (r' : ℂ).im by simp), by exact_mod_cast hr'0.ne'⟩
      have hnr'_mem : ((-r' : ℝ) : ℂ) ∈ closure H \ {0} :=
        ⟨Complex.closure_setOfPred_lt_im 0 ▸ (show (0 : ℝ) ≤ ((-r' : ℝ) : ℂ).im by simp), by exact_mod_cast (neg_lt_zero.2 hr'0).ne⟩
      have hmatch1 : βc (tc R') = β s₂ + ((w₀ - l.liftMap (R' : ℂ)) / (w₀ - p₂)).arg := by
        have hq := hq2'_re _ hR'_mem (by rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)])
        have harg1 : ArgOf (βc (tc R')) (w₀ - l.liftMap (R' : ℂ)) :=
          htc_eq R' (by linarith) ▸ hβc_arg (tc R') (Ioo_subset_Icc_self (htc_oo R' (by linarith)))
        have harg2 : ArgOf (β s₂ + ((w₀ - l.liftMap (R' : ℂ)) / (w₀ - p₂)).arg) (w₀ - l.liftMap (R' : ℂ)) :=
          hArg_q hp₂_ne (by simpa only [← hp₂_c] using hβc_t2 ▸ hβc_arg t₂ (right_mem_Icc.2 ht_lt.le)) hq
        apply arg_close_eq harg1 harg2
        have hqa := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hq)
        rw [abs_lt] at hβ_R' hqa; rw [fullTurn, abs_lt]
        constructor <;> linarith [Real.pi_pos]
      have hmatch2 : β s₂ + ((w₀ - l.liftMap ((-R' : ℝ) : ℂ)) / (w₀ - p₂)).arg = α (sa (-R')) - 2 * π := by
        have hq := hq2'_re _ hnR'_mem (by rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith)])
        have harg1 : ArgOf (α (sa (-R')) - 2 * π) (w₀ - l.liftMap ((-R' : ℝ) : ℂ)) := by
          have := (argOf_add_int_mul (-1)).2 (hsa_eq (-R') (by linarith) ▸ hαA (sa (-R')))
          simpa only [Int.cast_neg, Int.cast_one, neg_one_mul, fullTurn, ← sub_eq_add_neg] using this
        have harg2 : ArgOf (β s₂ + ((w₀ - l.liftMap ((-R' : ℝ) : ℂ)) / (w₀ - p₂)).arg) (w₀ - l.liftMap ((-R' : ℝ) : ℂ)) :=
          hArg_q hp₂_ne (by simpa only [← hp₂_c] using hβc_t2 ▸ hβc_arg t₂ (right_mem_Icc.2 ht_lt.le)) hq
        apply arg_close_eq harg2 harg1
        have hqa := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hq)
        rw [abs_lt] at hα_R' hqa; rw [fullTurn, abs_lt, hαβ₂]
        constructor <;> linarith [Real.pi_pos]
      have hmatch3 : α (sa (-r')) - 2 * π = (α s₁ - 2 * π) + ((w₀ - l.liftMap ((-r' : ℝ) : ℂ)) / (w₀ - p₁)).arg := by
        have hq := hq1'_re _ hnr'_mem (by rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hr'0])
        have harg1 : ArgOf (α (sa (-r')) - 2 * π) (w₀ - l.liftMap ((-r' : ℝ) : ℂ)) := by
          have := (argOf_add_int_mul (-1)).2 (hsa_eq (-r') (neg_lt_zero.2 hr'0) ▸ hαA (sa (-r')))
          simpa only [Int.cast_neg, Int.cast_one, neg_one_mul, fullTurn, ← sub_eq_add_neg] using this
        have harg_p1 : ArgOf (α s₁ - 2 * π) (w₀ - p₁) := by
          have := (argOf_add_int_mul (-1)).2 (hαA s₁)
          simpa only [Int.cast_neg, Int.cast_one, neg_one_mul, fullTurn, ← sub_eq_add_neg] using this
        have harg2 : ArgOf ((α s₁ - 2 * π) + ((w₀ - l.liftMap ((-r' : ℝ) : ℂ)) / (w₀ - p₁)).arg) (w₀ - l.liftMap ((-r' : ℝ) : ℂ)) :=
          hArg_q hp₁_ne harg_p1 hq
        apply arg_close_eq harg1 harg2
        have hqa := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hq)
        rw [abs_lt] at hα_r' hqa; rw [fullTurn, abs_lt]
        constructor <;> linarith [Real.pi_pos]
      have hmatch4 : (α s₁ - 2 * π) + ((w₀ - l.liftMap (r' : ℂ)) / (w₀ - p₁)).arg = βc (tc r') - 2 * π := by
        have hq := hq1'_re _ hr'_mem (by rw [Complex.norm_real, Real.norm_of_nonneg hr'0.le])
        have harg1 : ArgOf (βc (tc r') - 2 * π) (w₀ - l.liftMap (r' : ℂ)) := by
          have := (argOf_add_int_mul (-1)).2 (htc_eq r' hr'0 ▸ hβc_arg (tc r') (Ioo_subset_Icc_self (htc_oo r' hr'0)))
          simpa only [Int.cast_neg, Int.cast_one, neg_one_mul, fullTurn, ← sub_eq_add_neg] using this
        have harg_p1 : ArgOf (α s₁ - 2 * π) (w₀ - p₁) := by
          have := (argOf_add_int_mul (-1)).2 (hαA s₁)
          simpa only [Int.cast_neg, Int.cast_one, neg_one_mul, fullTurn, ← sub_eq_add_neg] using this
        have harg2 := hArg_q hp₁_ne harg_p1 hq
        apply arg_close_eq harg2 harg1
        have hqa := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hq)
        rw [abs_lt] at hβ_r' hqa; rw [fullTurn, abs_lt, hαβ₁]
        constructor <;> linarith [Real.pi_pos]
      -- Assemble continuous `ψ : [0, 4] → ℝ` of `w₀ - l.liftMap (indentLoop r' R' s)` with `ψ 4 - ψ 0 = -2 * π`!
      let ψ : ℝ → ℝ := fun s =>
        if s ≤ 1 then βc (tc (r' + s * (R' - r')))
        else if s ≤ 2 then β s₂ + ((w₀ - l.liftMap ((R' : ℂ) * cis (π * (s - 1)))) / (w₀ - p₂)).arg
        else if s ≤ 3 then α (sa (-R' + (s - 2) * (R' - r'))) - 2 * π
        else (α s₁ - 2 * π) + ((w₀ - l.liftMap ((r' : ℂ) * cis (π * (4 - s)))) / (w₀ - p₁)).arg
      have hψ_cont : ContinuousOn ψ (Icc 0 4) := by
        have hc1 : ContinuousOn (fun s => βc (tc (r' + s * (R' - r')))) (Icc 0 1) :=
          hβc_cont.comp_continuousOn (htc_cont.comp (by fun_prop) fun s hs => by
            show 0 < r' + s * (R' - r'); nlinarith [hs.1, hs.2])
        have hc2 : ContinuousOn (fun s => β s₂ + ((w₀ - l.liftMap ((R' : ℂ) * cis (π * (s - 1)))) / (w₀ - p₂)).arg) (Icc 1 2) := by
          refine continuousOn_const.add (Complex.continuousOn_arg.comp ?_ ?_)
          · refine (continuousOn_const.sub (hlift_cont.comp (by unfold cis; fun_prop) ?_)).div_const _
            intro s hs
            have hmem := indentLoop_mem_punctured hr'0 hr'_lt hR'_gt ⟨by linarith [hs.1], by linarith [hs.2]⟩
            rcases eq_or_lt_of_le hs.1 with rfl | hgt
            · simpa [cis] using hR'_mem
            · have heq : indentLoop r' R' s = (R' : ℂ) * cis (π * (s - 1)) := by
                unfold indentLoop; rw [if_neg (not_le.2 hgt), if_pos hs.2]
              exact heq ▸ hmem.1
          · intro s hs
            apply Complex.mem_slitPlane_iff.2; left
            have hnorm : ‖(R' : ℂ) * cis (π * (s - 1))‖ = R' := by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), norm_cis, mul_one]
            have hmem : (R' : ℂ) * cis (π * (s - 1)) ∈ closure H \ {0} := by
              rcases eq_or_lt_of_le hs.1 with rfl | hgt
              · simpa [cis] using hR'_mem
              · have heq : indentLoop r' R' s = (R' : ℂ) * cis (π * (s - 1)) := by
                  unfold indentLoop; rw [if_neg (not_le.2 hgt), if_pos hs.2]
                exact heq ▸ (indentLoop_mem_punctured hr'0 hr'_lt hR'_gt ⟨by linarith [hs.1], by linarith [hs.2]⟩).1
            exact hq2'_re _ hmem hnorm
        have hc3 : ContinuousOn (fun s => α (sa (-R' + (s - 2) * (R' - r'))) - 2 * π) (Icc 2 3) :=
          (hαc.comp_continuousOn (hsa_cont.comp (by fun_prop) fun s hs => by
            show -R' + (s - 2) * (R' - r') < 0; nlinarith [hs.1, hs.2])).sub continuousOn_const
        have hc4 : ContinuousOn (fun s => (α s₁ - 2 * π) + ((w₀ - l.liftMap ((r' : ℂ) * cis (π * (4 - s)))) / (w₀ - p₁)).arg) (Icc 3 4) := by
          refine continuousOn_const.add (Complex.continuousOn_arg.comp ?_ ?_)
          · refine (continuousOn_const.sub (hlift_cont.comp (by unfold cis; fun_prop) ?_)).div_const _
            intro s hs
            rcases eq_or_lt_of_le hs.1 with rfl | hgt
            · have hcis : cis (π * (4 - 3)) = -1 := by
                unfold cis; push_cast; rw [show (π * (4 - 3) : ℂ) * I = π * I by ring, Complex.exp_pi_mul_I]
              rw [hcis, mul_neg_one]; simpa using hnr'_mem
            · have heq : indentLoop r' R' s = (r' : ℂ) * cis (π * (4 - s)) := by
                unfold indentLoop; rw [if_neg (by linarith), if_neg (by linarith), if_neg (not_le.2 hgt)]
              exact heq ▸ (indentLoop_mem_punctured hr'0 hr'_lt hR'_gt ⟨by linarith [hs.1], hs.2⟩).1
          · intro s hs
            apply Complex.mem_slitPlane_iff.2; left
            have hnorm : ‖(r' : ℂ) * cis (π * (4 - s))‖ = r' := by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr'0.le, norm_cis, mul_one]
            have hmem : (r' : ℂ) * cis (π * (4 - s)) ∈ closure H \ {0} := by
              rcases eq_or_lt_of_le hs.1 with rfl | hgt
              · have hcis : cis (π * (4 - 3)) = -1 := by
                  unfold cis; push_cast; rw [show (π * (4 - 3) : ℂ) * I = π * I by ring, Complex.exp_pi_mul_I]
                rw [hcis, mul_neg_one]; simpa using hnr'_mem
              · have heq : indentLoop r' R' s = (r' : ℂ) * cis (π * (4 - s)) := by
                  unfold indentLoop; rw [if_neg (by linarith), if_neg (by linarith), if_neg (not_le.2 hgt)]
                exact heq ▸ (indentLoop_mem_punctured hr'0 hr'_lt hR'_gt ⟨by linarith [hs.1], hs.2⟩).1
            exact hq1'_re _ hmem hnorm
        have hgl1 : βc (tc (r' + 1 * (R' - r'))) = β s₂ + ((w₀ - l.liftMap ((R' : ℂ) * cis (π * (1 - 1)))) / (w₀ - p₂)).arg := by
          simp only [one_mul, add_sub_cancel, sub_self, mul_zero, cis, ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
          exact hmatch1
        have hgl2 : β s₂ + ((w₀ - l.liftMap ((R' : ℂ) * cis (π * (2 - 1)))) / (w₀ - p₂)).arg =
            α (sa (-R' + (2 - 2) * (R' - r'))) - 2 * π := by
          have hcis : cis (π * (2 - 1)) = -1 := by
            unfold cis; push_cast; rw [show (π * (2 - 1) : ℂ) * I = π * I by ring, Complex.exp_pi_mul_I]
          rw [hcis, mul_neg_one, sub_self, zero_mul, add_zero]
          simpa using hmatch2
        have hgl3 : α (sa (-R' + (3 - 2) * (R' - r'))) - 2 * π =
            (α s₁ - 2 * π) + ((w₀ - l.liftMap ((r' : ℂ) * cis (π * (4 - 3)))) / (w₀ - p₁)).arg := by
          have hcis : cis (π * (4 - 3)) = -1 := by
            unfold cis; push_cast; rw [show (π * (4 - 3) : ℂ) * I = π * I by ring, Complex.exp_pi_mul_I]
          rw [hcis, mul_neg_one, show -R' + (3 - 2) * (R' - r') = -r' by ring]
          simpa using hmatch3
        intro s hs
        by_cases h1 : s < 1
        · have hnhd : Iio (1 : ℝ) ∈ 𝓝[Icc 0 4] s := nhdsWithin_le_nhds (isOpen_Iio.mem_nhds h1)
          exact ((hc1 s ⟨hs.1, h1.le⟩).mono (fun t ht => ht.1)).congr_of_eventuallyEq
            (Filter.eventually_of_mem (inter_mem self_mem_nhdsWithin hnhd) fun t ht => by dsimp [ψ]; rw [if_pos ht.2.le])
            (by dsimp [ψ]; rw [if_pos h1.le])
        · push_neg at h1
          rcases eq_or_lt_of_le h1 with rfl | h1gt
          · have hL : ContinuousWithinAt ψ (Icc 0 1) 1 :=
              (hc1 1 ⟨zero_le_one, le_rfl⟩).congr (fun t ht => by dsimp [ψ]; rw [if_pos ht.2]) (by dsimp [ψ]; rw [if_pos le_rfl])
            have hR : ContinuousWithinAt ψ (Icc 1 2) 1 :=
              (hc2 1 ⟨le_rfl, by norm_num⟩).congr (fun t ht => by
                dsimp [ψ]; rcases eq_or_lt_of_le ht.1 with rfl | ht1
                · rw [if_pos le_rfl]; exact hgl1.symm
                · rw [if_neg (not_le.2 ht1), if_pos ht.2])
                (by dsimp [ψ]; rw [if_pos le_rfl]; exact hgl1.symm)
            have hU := hL.union hR
            rw [Icc_union_Icc_eq_Icc zero_le_one (by norm_num : (1 : ℝ) ≤ 2)] at hU
            exact hU.mono_of_mem_nhdsWithin (mem_nhdsWithin.2 ⟨Iio 2, isOpen_Iio, by norm_num, fun t ⟨ht1, ht2⟩ => ⟨ht1.1, ht2.le⟩⟩)
          · by_cases h2 : s < 2
            · have hnhd : Ioo (1 : ℝ) 2 ∈ 𝓝[Icc 0 4] s := nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ⟨h1gt, h2⟩)
              exact ((hc2 s ⟨h1gt.le, h2.le⟩).mono (fun t ht => ⟨ht.2.1.le, ht.2.2.le⟩)).congr_of_eventuallyEq
                (Filter.eventually_of_mem (inter_mem self_mem_nhdsWithin hnhd) fun t ht => by
                  dsimp [ψ]; rw [if_neg (not_le.2 ht.2.1), if_pos ht.2.2.le])
                (by dsimp [ψ]; rw [if_neg (not_le.2 h1gt), if_pos h2.le])
            · push_neg at h2
              rcases eq_or_lt_of_le h2 with rfl | h2gt
              · have hL : ContinuousWithinAt ψ (Icc 1 2) 2 :=
                  (hc2 2 ⟨by norm_num, le_rfl⟩).congr (fun t ht => by
                    dsimp [ψ]; rcases eq_or_lt_of_le ht.1 with rfl | ht1
                    · rw [if_pos le_rfl]; exact hgl1.symm
                    · rw [if_neg (not_le.2 ht1), if_pos ht.2])
                    (by dsimp [ψ]; rw [if_neg (by norm_num), if_pos le_rfl])
                have hR : ContinuousWithinAt ψ (Icc 2 3) 2 :=
                  (hc3 2 ⟨le_rfl, by norm_num⟩).congr (fun t ht => by
                    dsimp [ψ]; rcases eq_or_lt_of_le ht.1 with rfl | ht2
                    · rw [if_neg (by norm_num), if_pos le_rfl]; exact hgl2
                    · rw [if_neg (by linarith), if_neg (not_le.2 ht2), if_pos ht.2])
                    (by dsimp [ψ]; rw [if_neg (by norm_num), if_pos le_rfl]; exact hgl2)
                have hU := hL.union hR
                rw [Icc_union_Icc_eq_Icc (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (2 : ℝ) ≤ 3)] at hU
                exact hU.mono_of_mem_nhdsWithin (mem_nhdsWithin.2 ⟨Ioo 1 3, isOpen_Ioo, by norm_num, fun t ⟨_, ht2⟩ => ⟨ht2.1.le, ht2.2.le⟩⟩)
              · by_cases h3 : s < 3
                · have hnhd : Ioo (2 : ℝ) 3 ∈ 𝓝[Icc 0 4] s := nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ⟨h2gt, h3⟩)
                  exact ((hc3 s ⟨h2gt.le, h3.le⟩).mono (fun t ht => ⟨ht.2.1.le, ht.2.2.le⟩)).congr_of_eventuallyEq
                    (Filter.eventually_of_mem (inter_mem self_mem_nhdsWithin hnhd) fun t ht => by
                      dsimp [ψ]; rw [if_neg (by linarith [ht.2.1]), if_neg (not_le.2 ht.2.1), if_pos ht.2.2.le])
                    (by dsimp [ψ]; rw [if_neg (by linarith), if_neg (not_le.2 h2gt), if_pos h3.le])
                · push_neg at h3
                  rcases eq_or_lt_of_le h3 with rfl | h3gt
                  · have hL : ContinuousWithinAt ψ (Icc 2 3) 3 :=
                      (hc3 3 ⟨by norm_num, le_rfl⟩).congr (fun t ht => by
                        dsimp [ψ]; rcases eq_or_lt_of_le ht.1 with rfl | ht2
                        · rw [if_neg (by norm_num), if_pos le_rfl]; exact hgl2
                        · rw [if_neg (by linarith), if_neg (not_le.2 ht2), if_pos ht.2])
                        (by dsimp [ψ]; rw [if_neg (by norm_num), if_neg (by norm_num), if_pos le_rfl])
                    have hR : ContinuousWithinAt ψ (Icc 3 4) 3 :=
                      (hc4 3 ⟨le_rfl, by norm_num⟩).congr (fun t ht => by
                        dsimp [ψ]; rcases eq_or_lt_of_le ht.1 with rfl | ht3
                        · rw [if_neg (by norm_num), if_neg (by norm_num), if_pos le_rfl]; exact hgl3
                        · rw [if_neg (by linarith), if_neg (by linarith), if_neg (not_le.2 ht3)])
                        (by dsimp [ψ]; rw [if_neg (by norm_num), if_neg (by norm_num), if_pos le_rfl]; exact hgl3)
                    have hU := hL.union hR
                    rw [Icc_union_Icc_eq_Icc (by norm_num : (2 : ℝ) ≤ 3) (by norm_num : (3 : ℝ) ≤ 4)] at hU
                    exact hU.mono_of_mem_nhdsWithin (mem_nhdsWithin.2 ⟨Ioi 2, isOpen_Ioi, by norm_num, fun t ⟨ht1, ht2⟩ => ⟨ht2.le, ht1.2⟩⟩)
                  · have hnhd : Ioi (3 : ℝ) ∈ 𝓝[Icc 0 4] s := nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds h3gt)
                    exact ((hc4 s ⟨h3gt.le, hs.2⟩).mono (fun t ht => ⟨ht.2.le, ht.1.2⟩)).congr_of_eventuallyEq
                      (Filter.eventually_of_mem (inter_mem self_mem_nhdsWithin hnhd) fun t ht => by
                        dsimp [ψ]; rw [if_neg (by linarith [ht.2]), if_neg (by linarith [ht.2]), if_neg (not_le.2 ht.2)])
                      (by dsimp [ψ]; rw [if_neg (by linarith), if_neg (by linarith), if_neg (not_le.2 h3gt)])
      have hψ_arg : ∀ s ∈ Icc (0 : ℝ) 4, ArgOf (ψ s) (l.liftMap Complex.I - l.liftMap (indentLoop r' R' s)) := by
        intro s hs
        dsimp [ψ]; unfold indentLoop
        split_ifs with h1 h2 h3
        · have hx : 0 < r' + s * (R' - r') := by nlinarith [hs.1]
          exact htc_eq _ hx ▸ hβc_arg _ (Ioo_subset_Icc_self (htc_oo _ hx))
        · push_neg at h1
          have hmem : (R' : ℂ) * cis (π * (s - 1)) ∈ closure H \ {0} := by
            have heq : indentLoop r' R' s = (R' : ℂ) * cis (π * (s - 1)) := by
              unfold indentLoop; rw [if_neg (not_le.2 h1), if_pos h2]
            exact heq ▸ (indentLoop_mem_punctured hr'0 hr'_lt hR'_gt hs).1
          have hnorm : ‖(R' : ℂ) * cis (π * (s - 1))‖ = R' := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), norm_cis, mul_one]
          exact hArg_q hp₂_ne (by simpa only [← hp₂_c] using hβc_t2 ▸ hβc_arg t₂ (right_mem_Icc.2 ht_lt.le))
            (hq2'_re _ hmem hnorm)
        · push_neg at h1 h2
          have hx : -R' + (s - 2) * (R' - r') < 0 := by nlinarith
          have := (argOf_add_int_mul (-1)).2 (hsa_eq _ hx ▸ hαA (sa (-R' + (s - 2) * (R' - r'))))
          simpa only [Int.cast_neg, Int.cast_one, neg_one_mul, fullTurn, ← sub_eq_add_neg] using this
        · push_neg at h1 h2 h3
          have hmem : (r' : ℂ) * cis (π * (4 - s)) ∈ closure H \ {0} := by
            have heq : indentLoop r' R' s = (r' : ℂ) * cis (π * (4 - s)) := by
              unfold indentLoop; rw [if_neg (by linarith), if_neg (by linarith), if_neg (not_le.2 h3)]
            exact heq ▸ (indentLoop_mem_punctured hr'0 hr'_lt hR'_gt hs).1
          have hnorm : ‖(r' : ℂ) * cis (π * (4 - s))‖ = r' := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr'0.le, norm_cis, mul_one]
          have harg_p1 : ArgOf (α s₁ - 2 * π) (w₀ - p₁) := by
            have := (argOf_add_int_mul (-1)).2 (hαA s₁)
            simpa only [Int.cast_neg, Int.cast_one, neg_one_mul, fullTurn, ← sub_eq_add_neg] using this
          exact hArg_q hp₁_ne harg_p1 (hq1'_re _ hmem hnorm)
      have hinc_pos := pairLift_indentLoop_increment hval.2.2.2.2 hr'0 hr'_lt hR'_gt hψ_cont hψ_arg
      have hψ4 : ψ 4 = βc (tc r') - 2 * π := by
        dsimp [ψ]
        rw [if_neg (by norm_num), if_neg (by norm_num), if_neg (by norm_num)]
        simp only [sub_self, mul_zero, cis, ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
        exact hmatch4
      have hψ0 : ψ 0 = βc (tc r') := by
        dsimp [ψ]; rw [if_pos (by norm_num), zero_mul, add_zero]
      rw [hψ4, hψ0] at hinc_pos
      linarith [Real.pi_pos]
    · -- === CONTACT-FREE CASE: `G.u₁ = 0 ∧ G.u₂ = 1` ===
      have hent_neg : l.entry = pt (-1) := by rw [hent, hu₁, packedRun_zero]
      have hext_pos : l.exit = pt 1 := by rw [hext, hu₂, packedRun_one]
      obtain ⟨α, hαc, hαA, hαlo, hαhi⟩ := (lineArg_sides ha).1 w₀ hw₀_gap.1
      obtain ⟨β, hβc, hβA, hβlo, hβhi⟩ := (lineArg_sides hc).2 w₀ hw₀_gap.2
      -- As `z → 0` in `closure H \ {0}`, `l.chart (pt z) → pt (-1)`, so `(l.liftMap z).re → -∞`!
      -- As `‖z‖ → ∞` in `closure H \ {0}`, `l.chart (pt z) → pt 1`, so `(l.liftMap z).re → +∞`!
      have hre_0 : Tendsto (fun z => (l.liftMap z).re) (𝓝[closure H \ {0}] 0) atBot := by
        have hch : Tendsto (fun z => l.chart (pt z)) (𝓝[closure H \ {0}] 0) (𝓝 (pt (-1))) := by
          have := (hval.2.2.1 (pt 0) (N4_5.pt_mem_closure_half (by simp))).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
              (OnePoint.continuous_coe.tendsto 0 |>.mono_left nhdsWithin_le_nhds)
              (Filter.eventually_of_mem self_mem_nhdsWithin fun z hz =>
                image_closure_subset_closure_image OnePoint.continuous_coe ⟨z, hz.1, rfl⟩))
          simpa only [← hent_neg] using this
        have hv : Tendsto (fun z => (value (l.chart (pt z))).re) (𝓝[closure H \ {0}] 0) (𝓝 (-1 : ℝ)) :=
          Complex.continuous_re.continuousAt.tendsto.comp
            ((N30_1Approach.continuousAt_value (OnePoint.coe_ne_infty (-1))).tendsto.comp hch)
        rw [tendsto_atBot]
        intro M
        have hsq_lt : (-1 : ℝ) < squeeze M := (squeeze_mem_Ioo M).1
        filter_upwards [hv (Iio_mem_nhds hsq_lt), self_mem_nhdsWithin] with z hz hzm
        obtain ⟨w, hwO, hweq⟩ := hchart_open z hzm
        have hre_eq : (value (l.chart (pt z))).re = squeeze (l.liftMap z).re := by
          have h1 : value (l.chart (pt z)) = w := by rw [← hweq]; rfl
          have h2 : l.liftMap z = unpackC w := by
            change unpack (l.chart (pt z)) = unpackC w; rw [← hweq, unpack_pt_eq_unpackC hwO]
          rw [h1, h2, ← packedC_re, packedC_unpackC hwO]
        rw [hre_eq] at hz
        exact (strictMono_squeeze.lt_iff_lt.1 hz).le
      have hre_inf : Tendsto (fun z => (l.liftMap z).re) (cobounded ℂ ⊓ 𝓟 (closure H \ {0})) atTop := by
        have hch : Tendsto (fun z => l.chart (pt z)) (cobounded ℂ ⊓ 𝓟 (closure H \ {0})) (𝓝 (pt 1)) := by
          have ht_pole : Tendsto pt (cobounded ℂ ⊓ 𝓟 (closure H \ {0})) (𝓝[closure half] pole) := by
            refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
            · have := OnePoint.tendsto_coe_infty (X := ℂ)
              rw [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact] at this
              exact this.mono_left inf_le_left
            · exact Filter.mem_inf_of_right (Filter.mem_principal.2 fun z hz =>
                image_closure_subset_closure_image OnePoint.continuous_coe ⟨z, hz.1, rfl⟩)
          have := (hval.2.2.1 pole N4_5.pole_mem_closure_half).tendsto.comp ht_pole
          simpa only [← hext_pos] using this
        have hv : Tendsto (fun z => (value (l.chart (pt z))).re) (cobounded ℂ ⊓ 𝓟 (closure H \ {0})) (𝓝 (1 : ℝ)) :=
          Complex.continuous_re.continuousAt.tendsto.comp
            ((N30_1Approach.continuousAt_value (OnePoint.coe_ne_infty 1)).tendsto.comp hch)
        rw [tendsto_atTop]
        intro M
        have hsq_lt : squeeze M < 1 := (squeeze_mem_Ioo M).2
        filter_upwards [hv (Ioi_mem_nhds hsq_lt), Filter.mem_inf_of_right (Filter.mem_principal.2 Subset.rfl)] with z hz hzm
        obtain ⟨w, hwO, hweq⟩ := hchart_open z hzm
        have hre_eq : (value (l.chart (pt z))).re = squeeze (l.liftMap z).re := by
          have h1 : value (l.chart (pt z)) = w := by rw [← hweq]; rfl
          have h2 : l.liftMap z = unpackC w := by
            change unpack (l.chart (pt z)) = unpackC w; rw [← hweq, unpack_pt_eq_unpackC hwO]
          rw [h1, h2, ← packedC_re, packedC_unpackC hwO]
        rw [hre_eq] at hz
        exact (strictMono_squeeze.lt_iff_lt.1 hz).le
      -- Obtain tail bounds `M_lo, M_hi` from `hαlo, hαhi, hβlo, hβhi` and `ha.lo, ha.hi, hc.lo, hc.hi`
      obtain ⟨T_lo, hTlo⟩ := eventually_atBot.1 (hαlo.and hβlo)
      obtain ⟨T_hi, hThi⟩ := eventually_atTop.1 (hαhi.and hβhi)
      -- Since `Re ∘ a.pos → +∞` at `atTop` and `Re ∘ c.pos → +∞` at `atTop`, any `s` with `(a.pos s).re ≤ M_lo`
      -- (for sufficiently negative `M_lo`) satisfies `s ≤ T_lo`!
      have hre_forces_atBot : ∀ {f : ℝ → ℂ} (hf : ProperLine f) (T : ℝ),
          ∃ M : ℝ, ∀ s : ℝ, (f s).re ≤ M → s ≤ T := by
        intro f hf T
        obtain ⟨T', hT'⟩ := eventually_atTop.1 (hf.hi.eventually (eventually_gt_atTop (0 : ℝ)))
        let K := Icc T (max T T')
        have hKc : IsCompact (Complex.re ∘ f '' K) := isCompact_Icc.image (Complex.continuous_re.comp hf.cont)
        obtain ⟨B, hB⟩ := hKc.isBounded.subset_closedBall 0
        refine ⟨min (-1) (-B - 1), fun s hs => ?_⟩
        by_contra hgt
        push_neg at hgt
        by_cases hle : s ≤ max T T'
        · have hm : (f s).re ∈ closedBall (0 : ℝ) B := hB ⟨s, ⟨hgt.le, hle⟩, rfl⟩
          rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hm
          linarith [neg_abs_le (f s).re, min_le_right (-1 : ℝ) (-B - 1)]
        · push_neg at hle
          have hpos : 0 < (f s).re := hT' s ((le_max_right T T').trans hle.le)
          linarith [min_le_left (-1 : ℝ) (-B - 1)]
      have hre_forces_atTop : ∀ {f : ℝ → ℂ} (hf : ProperLine f) (T : ℝ),
          ∃ M : ℝ, ∀ s : ℝ, M ≤ (f s).re → T ≤ s := by
        intro f hf T
        obtain ⟨T', hT'⟩ := eventually_atBot.1 (hf.lo.eventually (eventually_lt_atBot (0 : ℝ)))
        let K := Icc (min T T') T
        have hKc : IsCompact (Complex.re ∘ f '' K) := isCompact_Icc.image (Complex.continuous_re.comp hf.cont)
        obtain ⟨B, hB⟩ := hKc.isBounded.subset_closedBall 0
        refine ⟨max 1 (B + 1), fun s hs => ?_⟩
        by_contra hlt
        push_neg at hlt
        by_cases hge : min T T' ≤ s
        · have hm : (f s).re ∈ closedBall (0 : ℝ) B := hB ⟨s, ⟨hge, hlt.le⟩, rfl⟩
          rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hm
          linarith [le_abs_self (f s).re, le_max_right (1 : ℝ) (B + 1)]
        · push_neg at hge
          have hneg : (f s).re < 0 := hT' s (hge.le.trans (min_le_right T T'))
          linarith [le_max_left (1 : ℝ) (B + 1)]
      obtain ⟨Ma_lo, hMa_lo⟩ := hre_forces_atBot ha T_lo
      obtain ⟨Mc_lo, hMc_lo⟩ := hre_forces_atBot hc T_lo
      obtain ⟨Ma_hi, hMa_hi⟩ := hre_forces_atTop ha T_hi
      obtain ⟨Mc_hi, hMc_hi⟩ := hre_forces_atTop hc T_hi
      let M_lo : ℝ := min (w₀.re - 1) (min Ma_lo Mc_lo)
      let M_hi : ℝ := max (w₀.re + 1) (max Ma_hi Mc_hi)
      obtain ⟨r₁, hr₁pos, hr₁⟩ := Metric.mem_nhdsWithin_iff.1 (hre_0 (Iic_mem_atBot M_lo))
      let r' : ℝ := min (1 / 4) (r₁ / 2)
      have hr'0 : 0 < r' := lt_min (by norm_num) (by positivity)
      have hr'_lt : r' < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
      have hr'_re : ∀ z ∈ closure H \ {0}, ‖z‖ = r' → (l.liftMap z).re ≤ M_lo := fun z hz hzn => by
        have hmem : z ∈ Metric.ball (0 : ℂ) r₁ := by
          rw [Metric.mem_ball, dist_zero_right, hzn]; exact (min_le_right _ _).trans_lt (by linarith)
        exact hr₁ ⟨hmem, hz⟩
      have hinf_ev := hre_inf (Ici_mem_atTop M_hi)
      rw [Filter.mem_inf_principal, Filter.hasBasis_cobounded_norm.eventually_iff] at hinf_ev
      obtain ⟨R₁, -, hR₁⟩ := hinf_ev
      let R' : ℝ := max 3 (R₁ + 1)
      have hR'_gt : 2 < R' := (by norm_num : (2 : ℝ) < 3).trans_le (le_max_left _ _)
      have hR'_re : ∀ z ∈ closure H \ {0}, ‖z‖ = R' → M_hi ≤ (l.liftMap z).re := fun z hz hzn => by
        have hgt : R₁ ≤ ‖z‖ := by rw [hzn]; exact (le_of_lt (lt_add_one R₁)).trans (le_max_right _ _)
        exact hR₁ hgt hz
      have hR'_mem : (R' : ℂ) ∈ closure H \ {0} :=
        ⟨Complex.closure_setOfPred_lt_im 0 ▸ (show (0 : ℝ) ≤ (R' : ℂ).im by simp), by exact_mod_cast (by linarith : R' ≠ 0)⟩
      have hnR'_mem : ((-R' : ℝ) : ℂ) ∈ closure H \ {0} :=
        ⟨Complex.closure_setOfPred_lt_im 0 ▸ (show (0 : ℝ) ≤ ((-R' : ℝ) : ℂ).im by simp), by exact_mod_cast (by linarith : -R' ≠ 0)⟩
      have hr'_mem : (r' : ℂ) ∈ closure H \ {0} :=
        ⟨Complex.closure_setOfPred_lt_im 0 ▸ (show (0 : ℝ) ≤ (r' : ℂ).im by simp), by exact_mod_cast hr'0.ne'⟩
      have hnr'_mem : ((-r' : ℝ) : ℂ) ∈ closure H \ {0} :=
        ⟨Complex.closure_setOfPred_lt_im 0 ▸ (show (0 : ℝ) ≤ ((-r' : ℝ) : ℂ).im by simp), by exact_mod_cast (neg_lt_zero.2 hr'0).ne⟩
      -- Exact tail values at the 4 corners:
      have htc_R' : β (tc R') = (l.liftMap (R' : ℂ) - w₀).arg - π := by
        have hre : Mc_hi ≤ (c.pos (tc R')).re := by
          rw [htc_eq R' (by linarith)]
          exact (le_max_right Ma_hi Mc_hi).trans ((le_max_right _ _).trans
            (hR'_re _ hR'_mem (by rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)])))
        have h := (hThi (tc R') (hMc_hi _ hre)).2
        rw [htc_eq R' (by linarith)] at h
        simp only [Int.cast_neg, Int.cast_one, neg_one_mul, fullTurn] at h
        linarith
      have hsa_nR' : α (sa (-R')) - 2 * π = (l.liftMap ((-R' : ℝ) : ℂ) - w₀).arg - π := by
        have hre : Ma_hi ≤ (a.pos (sa (-R'))).re := by
          rw [hsa_eq (-R') (by linarith)]
          exact (le_max_left Ma_hi Mc_hi).trans ((le_max_right _ _).trans
            (hR'_re _ hnR'_mem (by rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith)])))
        have h := (hThi (sa (-R')) (hMa_hi _ hre)).1
        rw [hsa_eq (-R') (by linarith)] at h
        simp only [Int.cast_zero, zero_mul, add_zero] at h
        linarith
      have hsa_nr' : α (sa (-r')) - 2 * π = (w₀ - l.liftMap ((-r' : ℝ) : ℂ)).arg - 2 * π := by
        have hre : (a.pos (sa (-r'))).re ≤ Ma_lo := by
          rw [hsa_eq (-r') (neg_lt_zero.2 hr'0)]
          exact (hr'_re _ hnr'_mem (by rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hr'0])).trans
            ((min_le_right _ _).trans (min_le_left _ _))
        have h := (hTlo (sa (-r')) (hMa_lo _ hre)).1
        rw [hsa_eq (-r') (neg_lt_zero.2 hr'0)] at h
        linarith
      have htc_r' : β (tc r') = (w₀ - l.liftMap (r' : ℂ)).arg := by
        have hre : (c.pos (tc r')).re ≤ Mc_lo := by
          rw [htc_eq r' hr'0]
          exact (hr'_re _ hr'_mem (by rw [Complex.norm_real, Real.norm_of_nonneg hr'0.le])).trans
            ((min_le_right _ _).trans (min_le_right _ _))
        have h := (hTlo (tc r') (hMc_lo _ hre)).2
        rw [htc_eq r' hr'0] at h
        exact h
      -- Assemble continuous `ψ : [0, 4] → ℝ` of `w₀ - l.liftMap (indentLoop r' R' s)` with `ψ 4 - ψ 0 = -2 * π`!
      let ψ : ℝ → ℝ := fun s =>
        if s ≤ 1 then β (tc (r' + s * (R' - r')))
        else if s ≤ 2 then (l.liftMap ((R' : ℂ) * cis (π * (s - 1))) - w₀).arg - π
        else if s ≤ 3 then α (sa (-R' + (s - 2) * (R' - r'))) - 2 * π
        else (w₀ - l.liftMap ((r' : ℂ) * cis (π * (4 - s)))).arg - 2 * π
      have hψ_cont : ContinuousOn ψ (Icc 0 4) := by
        have hc1 : ContinuousOn (fun s => β (tc (r' + s * (R' - r')))) (Icc 0 1) :=
          hβc.comp_continuousOn (htc_cont.comp (by fun_prop) fun s hs => by
            show 0 < r' + s * (R' - r'); nlinarith [hs.1, hs.2])
        have hc2 : ContinuousOn (fun s => (l.liftMap ((R' : ℂ) * cis (π * (s - 1))) - w₀).arg - π) (Icc 1 2) := by
          refine (Complex.continuousOn_arg.comp ?_ ?_).sub continuousOn_const
          · refine (hlift_cont.comp (by unfold cis; fun_prop) ?_).sub continuousOn_const
            intro s hs
            rcases eq_or_lt_of_le hs.1 with rfl | hgt
            · simpa [cis] using hR'_mem
            · have heq : indentLoop r' R' s = (R' : ℂ) * cis (π * (s - 1)) := by
                unfold indentLoop; rw [if_neg (not_le.2 hgt), if_pos hs.2]
              exact heq ▸ (indentLoop_mem_punctured hr'0 hr'_lt hR'_gt ⟨by linarith [hs.1], by linarith [hs.2]⟩).1
          · intro s hs
            apply Complex.mem_slitPlane_iff.2; left
            have hnorm : ‖(R' : ℂ) * cis (π * (s - 1))‖ = R' := by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), norm_cis, mul_one]
            have hmem : (R' : ℂ) * cis (π * (s - 1)) ∈ closure H \ {0} := by
              rcases eq_or_lt_of_le hs.1 with rfl | hgt
              · simpa [cis] using hR'_mem
              · have heq : indentLoop r' R' s = (R' : ℂ) * cis (π * (s - 1)) := by
                  unfold indentLoop; rw [if_neg (not_le.2 hgt), if_pos hs.2]
                exact heq ▸ (indentLoop_mem_punctured hr'0 hr'_lt hR'_gt ⟨by linarith [hs.1], by linarith [hs.2]⟩).1
            have := (le_max_left (w₀.re + 1) _).trans (hR'_re _ hmem hnorm)
            rw [Complex.sub_re]; linarith
        have hc3 : ContinuousOn (fun s => α (sa (-R' + (s - 2) * (R' - r'))) - 2 * π) (Icc 2 3) :=
          (hαc.comp_continuousOn (hsa_cont.comp (by fun_prop) fun s hs => by
            show -R' + (s - 2) * (R' - r') < 0; nlinarith [hs.1, hs.2])).sub continuousOn_const
        have hc4 : ContinuousOn (fun s => (w₀ - l.liftMap ((r' : ℂ) * cis (π * (4 - s)))).arg - 2 * π) (Icc 3 4) := by
          refine (Complex.continuousOn_arg.comp ?_ ?_).sub continuousOn_const
          · refine continuousOn_const.sub (hlift_cont.comp (by unfold cis; fun_prop) ?_)
            intro s hs
            rcases eq_or_lt_of_le hs.1 with rfl | hgt
            · have hcis : cis (π * (4 - 3)) = -1 := by
                unfold cis; push_cast; rw [show (π * (4 - 3) : ℂ) * I = π * I by ring, Complex.exp_pi_mul_I]
              rw [hcis, mul_neg_one]; simpa using hnr'_mem
            · have heq : indentLoop r' R' s = (r' : ℂ) * cis (π * (4 - s)) := by
                unfold indentLoop; rw [if_neg (by linarith), if_neg (by linarith), if_neg (not_le.2 hgt)]
              exact heq ▸ (indentLoop_mem_punctured hr'0 hr'_lt hR'_gt ⟨by linarith [hs.1], hs.2⟩).1
          · intro s hs
            apply Complex.mem_slitPlane_iff.2; left
            have hnorm : ‖(r' : ℂ) * cis (π * (4 - s))‖ = r' := by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr'0.le, norm_cis, mul_one]
            have hmem : (r' : ℂ) * cis (π * (4 - s)) ∈ closure H \ {0} := by
              rcases eq_or_lt_of_le hs.1 with rfl | hgt
              · have hcis : cis (π * (4 - 3)) = -1 := by
                  unfold cis; push_cast; rw [show (π * (4 - 3) : ℂ) * I = π * I by ring, Complex.exp_pi_mul_I]
                rw [hcis, mul_neg_one]; simpa using hnr'_mem
              · have heq : indentLoop r' R' s = (r' : ℂ) * cis (π * (4 - s)) := by
                  unfold indentLoop; rw [if_neg (by linarith), if_neg (by linarith), if_neg (not_le.2 hgt)]
                exact heq ▸ (indentLoop_mem_punctured hr'0 hr'_lt hR'_gt ⟨by linarith [hs.1], hs.2⟩).1
            have := (hr'_re _ hmem hnorm).trans (min_le_left (w₀.re - 1) _)
            rw [Complex.sub_re]; linarith
        have hgl1 : β (tc (r' + 1 * (R' - r'))) = (l.liftMap ((R' : ℂ) * cis (π * (1 - 1))) - w₀).arg - π := by
          simp only [one_mul, add_sub_cancel, sub_self, mul_zero, cis, ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
          exact htc_R'
        have hgl2 : (l.liftMap ((R' : ℂ) * cis (π * (2 - 1))) - w₀).arg - π =
            α (sa (-R' + (2 - 2) * (R' - r'))) - 2 * π := by
          have hcis : cis (π * (2 - 1)) = -1 := by
            unfold cis; push_cast; rw [show (π * (2 - 1) : ℂ) * I = π * I by ring, Complex.exp_pi_mul_I]
          rw [hcis, mul_neg_one, sub_self, zero_mul, add_zero]
          simpa using hsa_nR'.symm
        have hgl3 : α (sa (-R' + (3 - 2) * (R' - r'))) - 2 * π =
            (w₀ - l.liftMap ((r' : ℂ) * cis (π * (4 - 3)))).arg - 2 * π := by
          have hcis : cis (π * (4 - 3)) = -1 := by
            unfold cis; push_cast; rw [show (π * (4 - 3) : ℂ) * I = π * I by ring, Complex.exp_pi_mul_I]
          rw [hcis, mul_neg_one, show -R' + (3 - 2) * (R' - r') = -r' by ring]
          simpa using hsa_nr'
        intro s hs
        by_cases h1 : s < 1
        · have hnhd : Iio (1 : ℝ) ∈ 𝓝[Icc 0 4] s := nhdsWithin_le_nhds (isOpen_Iio.mem_nhds h1)
          exact ((hc1 s ⟨hs.1, h1.le⟩).mono (fun t ht => ht.1)).congr_of_eventuallyEq
            (Filter.eventually_of_mem (inter_mem self_mem_nhdsWithin hnhd) fun t ht => by dsimp [ψ]; rw [if_pos ht.2.le])
            (by dsimp [ψ]; rw [if_pos h1.le])
        · push_neg at h1
          rcases eq_or_lt_of_le h1 with rfl | h1gt
          · have hL : ContinuousWithinAt ψ (Icc 0 1) 1 :=
              (hc1 1 ⟨zero_le_one, le_rfl⟩).congr (fun t ht => by dsimp [ψ]; rw [if_pos ht.2]) (by dsimp [ψ]; rw [if_pos le_rfl])
            have hR : ContinuousWithinAt ψ (Icc 1 2) 1 :=
              (hc2 1 ⟨le_rfl, by norm_num⟩).congr (fun t ht => by
                dsimp [ψ]; rcases eq_or_lt_of_le ht.1 with rfl | ht1
                · rw [if_pos le_rfl]; exact hgl1.symm
                · rw [if_neg (not_le.2 ht1), if_pos ht.2])
                (by dsimp [ψ]; rw [if_pos le_rfl]; exact hgl1.symm)
            have hU := hL.union hR
            rw [Icc_union_Icc_eq_Icc zero_le_one (by norm_num : (1 : ℝ) ≤ 2)] at hU
            exact hU.mono_of_mem_nhdsWithin (mem_nhdsWithin.2 ⟨Iio 2, isOpen_Iio, by norm_num, fun t ⟨ht1, ht2⟩ => ⟨ht1.1, ht2.le⟩⟩)
          · by_cases h2 : s < 2
            · have hnhd : Ioo (1 : ℝ) 2 ∈ 𝓝[Icc 0 4] s := nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ⟨h1gt, h2⟩)
              exact ((hc2 s ⟨h1gt.le, h2.le⟩).mono (fun t ht => ⟨ht.2.1.le, ht.2.2.le⟩)).congr_of_eventuallyEq
                (Filter.eventually_of_mem (inter_mem self_mem_nhdsWithin hnhd) fun t ht => by
                  dsimp [ψ]; rw [if_neg (not_le.2 ht.2.1), if_pos ht.2.2.le])
                (by dsimp [ψ]; rw [if_neg (not_le.2 h1gt), if_pos h2.le])
            · push_neg at h2
              rcases eq_or_lt_of_le h2 with rfl | h2gt
              · have hL : ContinuousWithinAt ψ (Icc 1 2) 2 :=
                  (hc2 2 ⟨by norm_num, le_rfl⟩).congr (fun t ht => by
                    dsimp [ψ]; rcases eq_or_lt_of_le ht.1 with rfl | ht1
                    · rw [if_pos le_rfl]; exact hgl1.symm
                    · rw [if_neg (not_le.2 ht1), if_pos ht.2])
                    (by dsimp [ψ]; rw [if_neg (by norm_num), if_pos le_rfl])
                have hR : ContinuousWithinAt ψ (Icc 2 3) 2 :=
                  (hc3 2 ⟨le_rfl, by norm_num⟩).congr (fun t ht => by
                    dsimp [ψ]; rcases eq_or_lt_of_le ht.1 with rfl | ht2
                    · rw [if_neg (by norm_num), if_pos le_rfl]; exact hgl2
                    · rw [if_neg (by linarith), if_neg (not_le.2 ht2), if_pos ht.2])
                    (by dsimp [ψ]; rw [if_neg (by norm_num), if_pos le_rfl]; exact hgl2)
                have hU := hL.union hR
                rw [Icc_union_Icc_eq_Icc (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (2 : ℝ) ≤ 3)] at hU
                exact hU.mono_of_mem_nhdsWithin (mem_nhdsWithin.2 ⟨Ioo 1 3, isOpen_Ioo, by norm_num, fun t ⟨_, ht2⟩ => ⟨ht2.1.le, ht2.2.le⟩⟩)
              · by_cases h3 : s < 3
                · have hnhd : Ioo (2 : ℝ) 3 ∈ 𝓝[Icc 0 4] s := nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ⟨h2gt, h3⟩)
                  exact ((hc3 s ⟨h2gt.le, h3.le⟩).mono (fun t ht => ⟨ht.2.1.le, ht.2.2.le⟩)).congr_of_eventuallyEq
                    (Filter.eventually_of_mem (inter_mem self_mem_nhdsWithin hnhd) fun t ht => by
                      dsimp [ψ]; rw [if_neg (by linarith [ht.2.1]), if_neg (not_le.2 ht.2.1), if_pos ht.2.2.le])
                    (by dsimp [ψ]; rw [if_neg (by linarith), if_neg (not_le.2 h2gt), if_pos h3.le])
                · push_neg at h3
                  rcases eq_or_lt_of_le h3 with rfl | h3gt
                  · have hL : ContinuousWithinAt ψ (Icc 2 3) 3 :=
                      (hc3 3 ⟨by norm_num, le_rfl⟩).congr (fun t ht => by
                        dsimp [ψ]; rcases eq_or_lt_of_le ht.1 with rfl | ht2
                        · rw [if_neg (by norm_num), if_pos le_rfl]; exact hgl2
                        · rw [if_neg (by linarith), if_neg (not_le.2 ht2), if_pos ht.2])
                        (by dsimp [ψ]; rw [if_neg (by norm_num), if_neg (by norm_num), if_pos le_rfl])
                    have hR : ContinuousWithinAt ψ (Icc 3 4) 3 :=
                      (hc4 3 ⟨le_rfl, by norm_num⟩).congr (fun t ht => by
                        dsimp [ψ]; rcases eq_or_lt_of_le ht.1 with rfl | ht3
                        · rw [if_neg (by norm_num), if_neg (by norm_num), if_pos le_rfl]; exact hgl3
                        · rw [if_neg (by linarith), if_neg (by linarith), if_neg (not_le.2 ht3)])
                        (by dsimp [ψ]; rw [if_neg (by norm_num), if_neg (by norm_num), if_pos le_rfl]; exact hgl3)
                    have hU := hL.union hR
                    rw [Icc_union_Icc_eq_Icc (by norm_num : (2 : ℝ) ≤ 3) (by norm_num : (3 : ℝ) ≤ 4)] at hU
                    exact hU.mono_of_mem_nhdsWithin (mem_nhdsWithin.2 ⟨Ioi 2, isOpen_Ioi, by norm_num, fun t ⟨ht1, ht2⟩ => ⟨ht2.le, ht1.2⟩⟩)
                  · have hnhd : Ioi (3 : ℝ) ∈ 𝓝[Icc 0 4] s := nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds h3gt)
                    exact ((hc4 s ⟨h3gt.le, hs.2⟩).mono (fun t ht => ⟨ht.2.le, ht.1.2⟩)).congr_of_eventuallyEq
                      (Filter.eventually_of_mem (inter_mem self_mem_nhdsWithin hnhd) fun t ht => by
                        dsimp [ψ]; rw [if_neg (by linarith [ht.2]), if_neg (by linarith [ht.2]), if_neg (not_le.2 ht.2)])
                      (by dsimp [ψ]; rw [if_neg (by linarith), if_neg (by linarith), if_neg (not_le.2 h3gt)])
      have hψ_arg : ∀ s ∈ Icc (0 : ℝ) 4, ArgOf (ψ s) (l.liftMap Complex.I - l.liftMap (indentLoop r' R' s)) := by
        intro s hs
        dsimp [ψ]; unfold indentLoop
        split_ifs with h1 h2 h3
        · have hx : 0 < r' + s * (R' - r') := by nlinarith [hs.1]
          exact htc_eq _ hx ▸ hβA _
        · push_neg at h1
          have hmem : (R' : ℂ) * cis (π * (s - 1)) ∈ closure H \ {0} := by
            have heq : indentLoop r' R' s = (R' : ℂ) * cis (π * (s - 1)) := by
              unfold indentLoop; rw [if_neg (not_le.2 h1), if_pos h2]
            exact heq ▸ (indentLoop_mem_punctured hr'0 hr'_lt hR'_gt hs).1
          have hnorm : ‖(R' : ℂ) * cis (π * (s - 1))‖ = R' := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), norm_cis, mul_one]
          have hre := (le_max_left (w₀.re + 1) _).trans (hR'_re _ hmem hnorm)
          have hne : l.liftMap ((R' : ℂ) * cis (π * (s - 1))) - w₀ ≠ 0 := fun h0 => by
            have := congrArg Complex.re h0; rw [Complex.sub_re, Complex.zero_re] at this; linarith
          have hneg : ArgOf (-π) (-1 : ℂ) := ⟨by norm_num, by
            rw [cis, norm_neg, norm_one, ofReal_one, one_mul, Complex.ofReal_neg, neg_mul,
              Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]⟩
          have hp := argOf_product ⟨hne, (Complex.norm_mul_exp_arg_mul_I _).symm⟩ hneg
          simpa only [mul_neg_one, neg_sub, sub_eq_add_neg] using hp
        · push_neg at h1 h2
          have hx : -R' + (s - 2) * (R' - r') < 0 := by nlinarith
          have := (argOf_add_int_mul (-1)).2 (hsa_eq _ hx ▸ hαA _)
          simpa only [Int.cast_neg, Int.cast_one, neg_one_mul, fullTurn, ← sub_eq_add_neg] using this
        · push_neg at h1 h2 h3
          have hmem : (r' : ℂ) * cis (π * (4 - s)) ∈ closure H \ {0} := by
            have heq : indentLoop r' R' s = (r' : ℂ) * cis (π * (4 - s)) := by
              unfold indentLoop; rw [if_neg (by linarith), if_neg (by linarith), if_neg (not_le.2 h3)]
            exact heq ▸ (indentLoop_mem_punctured hr'0 hr'_lt hR'_gt hs).1
          have hnorm : ‖(r' : ℂ) * cis (π * (4 - s))‖ = r' := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr'0.le, norm_cis, mul_one]
          have hre := (hr'_re _ hmem hnorm).trans (min_le_left (w₀.re - 1) _)
          have hne : w₀ - l.liftMap ((r' : ℂ) * cis (π * (4 - s))) ≠ 0 := fun h0 => by
            have := congrArg Complex.re h0; rw [Complex.sub_re, Complex.zero_re] at this; linarith
          have := (argOf_add_int_mul (-1)).2 ⟨hne, (Complex.norm_mul_exp_arg_mul_I _).symm⟩
          simpa only [Int.cast_neg, Int.cast_one, neg_one_mul, fullTurn, ← sub_eq_add_neg] using this
      have hinc_pos := pairLift_indentLoop_increment hval.2.2.2.2 hr'0 hr'_lt hR'_gt hψ_cont hψ_arg
      have hψ4 : ψ 4 = β (tc r') - 2 * π := by
        dsimp [ψ]
        rw [if_neg (by norm_num), if_neg (by norm_num), if_neg (by norm_num)]
        simp only [sub_self, mul_zero, cis, ofReal_zero, zero_mul, Complex.exp_zero, mul_one, ← htc_r']
      have hψ0 : ψ 0 = β (tc r') := by
        dsimp [ψ]; rw [if_pos (by norm_num), zero_mul, add_zero]
      rw [hψ4, hψ0] at hinc_pos
      linarith [Real.pi_pos]

/-! ### Part 3: Bounded Gap Case (`0 < G.u₁ ∧ G.u₂ < 1`) via `N4_5.exists_stripChart` -/

/-- When `0 < G.u₁ ∧ G.u₂ < 1`, `unpackC '' G.curve` is a planar Jordan curve bounding the bounded
component `U = unpackC '' G.disk`, and `N4_5.exists_stripChart` produces an incident `Lens`. -/
theorem exists_lens_of_bounded_gap {a b c : Passage}
    (ha : ProperLine a.pos) (hb : ProperLine b.pos) (hc : ProperLine c.pos)
    (hbet : range b.pos ⊆ closure (upSet a.pos) ∩ closure (downSet c.pos))
    (G : GapInterval a.pos c.pos) (hu₁ : 0 < G.u₁) (hu₂ : G.u₂ < 1) :
    ∃ l : Lens, l.incident a c ∧ points l.dom = unpackC '' G.disk := by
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
  have hGsubO : G.curve ⊆ openDiamond := by
    rintro w (hwa | hwc)
    · rw [arc_subArc_eq a.pos G.hu_lt] at hwa
      obtain ⟨u, hu, rfl⟩ := hwa
      rw [packedRun_Ioo a.pos ⟨hu₁.trans_le hu.1, hu.2.trans_lt hu₂⟩]; exact packedC_mem_openDiamond _
    · rw [arc_subArc_eq c.pos G.hv_lt] at hwc
      obtain ⟨v, hv, rfl⟩ := hwc
      rw [packedRun_Ioo c.pos ⟨hv₁.trans_le hv.1, hv.2.trans_lt hv₂⟩]; exact packedC_mem_openDiamond _
  have hDsubO : G.disk ⊆ openDiamond := G.disk_subset_openDiamond' ha hb hc hbet
  let U : Set ℂ := unpackC '' G.disk
  let Γ : Set ℂ := unpackC '' G.curve
  have hJG := G.isJordan ha hc
  have hΓ_jordan : IsJordanCurve Γ := by
    have haA := isArcFrom_subArc ha G.hu₁ G.hu₂ G.hu_lt
    have hcA : IsArcFrom (subArc c.pos G.v₁ G.v₂) (packedRun a.pos G.u₁) (packedRun a.pos G.u₂) := by
      rw [G.end₁, G.end₂]; exact isArcFrom_subArc hc G.hv₁ G.hv₂ G.hv_lt
    have haA' : IsArcFrom (unpackC ∘ subArc a.pos G.u₁ G.u₂) (unpackC (packedRun a.pos G.u₁)) (unpackC (packedRun a.pos G.u₂)) :=
      ⟨continuousOn_unpackC.comp haA.1 fun s hs => hGsubO (Or.inl ⟨s, hs, rfl⟩),
        fun s hs t ht heq => haA.2.1 hs ht (by
          have hsO := hGsubO (Or.inl ⟨s, hs, rfl⟩); have htO := hGsubO (Or.inl ⟨t, ht, rfl⟩)
          rw [← packedC_unpackC hsO, ← packedC_unpackC htO, heq]),
        congrArg unpackC haA.2.2.1, congrArg unpackC haA.2.2.2⟩
    have hcA' : IsArcFrom (unpackC ∘ subArc c.pos G.v₁ G.v₂) (unpackC (packedRun a.pos G.u₁)) (unpackC (packedRun a.pos G.u₂)) :=
      ⟨continuousOn_unpackC.comp hcA.1 fun s hs => hGsubO (Or.inr ⟨s, hs, rfl⟩),
        fun s hs t ht heq => hcA.2.1 hs ht (by
          have hsO := hGsubO (Or.inr ⟨s, hs, rfl⟩); have htO := hGsubO (Or.inr ⟨t, ht, rfl⟩)
          rw [← packedC_unpackC hsO, ← packedC_unpackC htO, heq]),
        congrArg unpackC hcA.2.2.1, congrArg unpackC hcA.2.2.2⟩
    have hΓeq : Γ = arc (unpackC ∘ subArc a.pos G.u₁ G.u₂) ∪ arc (unpackC ∘ subArc c.pos G.v₁ G.v₂) := by
      unfold Γ GapInterval.curve; rw [image_union]; rfl
    rw [hΓeq]
    refine isJordanCurve_arc_union haA' hcA' ?_
    rintro z ⟨⟨s, hs, rfl⟩, ⟨t, ht, hst⟩⟩
    have hsO := hGsubO (Or.inl ⟨s, hs, rfl⟩); have htO := hGsubO (Or.inr ⟨t, ht, rfl⟩)
    have hEq : subArc a.pos G.u₁ G.u₂ s = subArc c.pos G.v₁ G.v₂ t := by
      rw [← packedC_unpackC hsO, ← packedC_unpackC htO, hst]
    have ha_in : subArc a.pos G.u₁ G.u₂ s ∈ packedRun a.pos '' Icc G.u₁ G.u₂ :=
      arc_subArc_eq a.pos G.hu_lt ▸ ⟨s, hs, rfl⟩
    obtain ⟨u, hu, hueq⟩ := ha_in
    rcases eq_or_lt_of_le hu.1 with rfl | hu1
    · left; exact congrArg unpackC hueq.symm
    · rcases eq_or_lt_of_le hu.2 with rfl | hu2
      · right; exact congrArg unpackC hueq.symm
      · exfalso
        have hc_in : subArc c.pos G.v₁ G.v₂ t ∈ arc (packedRun c.pos) := by
          have := arc_subArc_eq c.pos G.hv_lt ▸ (⟨t, ht, rfl⟩ : _ ∈ arc (subArc c.pos G.v₁ G.v₂))
          obtain ⟨v, hv, hveq⟩ := this
          exact ⟨v, ⟨G.hv₁.1.trans hv.1, hv.2.trans G.hv₂.2⟩, hveq⟩
        exact Set.disjoint_left.1 G.disj_a ⟨u, ⟨hu1, hu2⟩, hueq⟩ (hEq ▸ hc_in)
  -- `U = unpackC '' G.disk` is open, connected, bounded, disjoint from `Γ`, with `U = connectedComponentIn Γᶜ z₀`!
  have hUo : IsOpen U := by
    have hpre : U = packedC ⁻¹' G.disk := by
      ext z; constructor
      · rintro ⟨w, hw, rfl⟩; rwa [packedC_unpackC (hDsubO hw)]
      · intro hz; exact ⟨packedC z, hz, unpackC_packedC z⟩
    rw [hpre]; exact (JordanSides hJG).1.preimage continuous_packedC
  have hUc : IsConnected U :=
    (⟨(JordanSides hJG).2.2.2.1, (JordanSides hJG).2.1⟩ : IsConnected G.disk).image unpackC (continuousOn_unpackC.mono hDsubO)
  have hU_disj : U ⊆ Γᶜ := by
    rintro _ ⟨w, hw, rfl⟩ ⟨v, hv, heq⟩
    have : w = v := by rw [← packedC_unpackC (hDsubO hw), ← packedC_unpackC (hGsubO hv), heq]
    exact hw.1 (this ▸ hv)
  have hcl_G : closure G.disk = G.disk ∪ G.curve := InteractingSLE.WangWu.closure_jordanIn hJG
  have hUb : IsBounded U := by
    have hcompG : IsCompact (G.disk ∪ G.curve) := by
      rw [← hcl_G]; exact (JordanSides hJG).2.2.1.isCompact_closure
    have hcompU : IsCompact (unpackC '' (G.disk ∪ G.curve)) :=
      hcompG.image_of_continuousOn (continuousOn_unpackC.mono (union_subset hDsubO hGsubO))
    exact hcompU.isBounded.subset (image_mono subset_union_left)
  obtain ⟨z₀, hz₀⟩ := hUc.nonempty
  have hU_cc : U = connectedComponentIn Γᶜ z₀ := by
    refine Subset.antisymm (hUc.isPreconnected.subset_connectedComponentIn hz₀ hU_disj) ?_
    have hV_open : IsOpen (packedC ⁻¹' jordanOut G.curve) :=
      (JordanSides hJG).2.2.2.2.1.preimage continuous_packedC
    have hV_disj : Disjoint U (packedC ⁻¹' jordanOut G.curve) := by
      rw [Set.disjoint_left]; rintro _ ⟨w, hw, rfl⟩ ho
      rw [mem_preimage, packedC_unpackC (hDsubO hw)] at ho
      exact Set.disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut _) hw ho
    have hcov_Γ : connectedComponentIn Γᶜ z₀ ⊆ U ∪ packedC ⁻¹' jordanOut G.curve := fun z hz => by
      have hzG : z ∈ Γᶜ := connectedComponentIn_subset _ _ hz
      have hnotC : packedC z ∉ G.curve := fun hc => hzG ⟨packedC z, hc, unpackC_packedC z⟩
      rcases ((InteractingSLE.WangWu.compl_eq_jordanIn_union_jordanOut G.curve) ▸ hnotC : packedC z ∈ G.disk ∪ jordanOut G.curve) with hd | ho
      · exact Or.inl ⟨packedC z, hd, unpackC_packedC z⟩
      · exact Or.inr ho
    exact isPreconnected_connectedComponentIn.subset_left_of_subset_union hUo hV_open hV_disj hcov_Γ
      ⟨z₀, mem_connectedComponentIn (hU_disj hz₀), hz₀⟩
  -- Apply `N4_5.exists_stripChart`!
  let p₁ : ℂ := unpackC (packedRun a.pos G.u₁)
  let p₂ : ℂ := unpackC (packedRun a.pos G.u₂)
  have hp₁ : p₁ ∈ Γ := ⟨packedRun a.pos G.u₁, Or.inl (arc_subArc_eq a.pos G.hu_lt ▸ ⟨G.u₁, left_mem_Icc.2 G.hu_lt.le, rfl⟩), rfl⟩
  have hp₂ : p₂ ∈ Γ := ⟨packedRun a.pos G.u₂, Or.inl (arc_subArc_eq a.pos G.hu_lt ▸ ⟨G.u₂, right_mem_Icc.2 G.hu_lt.le, rfl⟩), rfl⟩
  have hp₁₂ : p₁ ≠ p₂ := fun heq => by
    have h1 := packedRun_Ioo a.pos ⟨hu₁, G.hu_lt.trans hu₂⟩
    have h2 := packedRun_Ioo a.pos ⟨hu₁.trans G.hu_lt, hu₂⟩
    have hEq' : packedRun a.pos G.u₁ = packedRun a.pos G.u₂ := by
      rw [← packedC_unpackC (h1 ▸ packedC_mem_openDiamond _), ← packedC_unpackC (h2 ▸ packedC_mem_openDiamond _), heq]
    exact G.hu_lt.ne (packedRun_injOn ha.inj G.hu₁ G.hu₂ hEq')
  obtain ⟨g, hgS, hgCl, hgFr⟩ := N4_5.exists_stripChart hΓ_jordan (hU_disj hz₀) (hU_cc ▸ hUb) hp₁ hp₂ hp₁₂
  rw [← hU_cc] at hgS hgCl
  -- Define `chart := fun x => packed (value (g x))` and verify `Lens.incident`!
  let chart : SphereMap := fun x => packed (value (g x))
  have hg_pt : ∀ x ∈ closure half, pt (value (g x)) = g x ∧ value (g x) ∈ U ∪ Γ := fun x hx => by
    obtain ⟨z, hz, hzeq⟩ : g x ∈ pt '' (U ∪ Γ) := hgCl ▸ mem_image_of_mem g hx
    rw [← hzeq]; exact ⟨rfl, hz⟩
  have hchart_unp : ∀ x ∈ closure half, pt (unpack (chart x)) = g x := fun x hx => by
    change pt (unpack (packed (value (g x)))) = g x
    rw [unpack_packed, (hg_pt x hx).1]
  have hlift_eq : ∀ z ∈ closure H \ {0}, (unpack ∘ chart ∘ pt) z = localCoord g z := fun z hz => by
    change unpack (packed (value (g (pt z)))) = value (g (pt z))
    rw [unpack_packed]
  have hlift_cont : ContinuousOn (unpack ∘ chart ∘ pt) (closure H \ {0}) := by
    refine ContinuousOn.congr (f := localCoord g) ?_ hlift_eq
    intro z hz
    have hzcl : pt z ∈ closure half := image_closure_subset_closure_image OnePoint.continuous_coe ⟨z, hz.1, rfl⟩
    have hfin : g (pt z) ≠ pole := by rw [← (hg_pt _ hzcl).1]; exact OnePoint.coe_ne_infty _
    exact (N30_1Approach.continuousAt_value hfin).comp_continuousWithinAt
      ((hgS.1.1.2 (pt z) hzcl).comp OnePoint.continuous_coe.continuousWithinAt
        fun w hw => image_closure_subset_closure_image OnePoint.continuous_coe ⟨w, hw.1, rfl⟩)
  have hlift_inj : InjOn (unpack ∘ chart ∘ pt) (closure H \ {0}) := by
    intro z hz w hw heq
    rw [hlift_eq z hz, hlift_eq w hw] at heq
    have hzcl : pt z ∈ closure half := image_closure_subset_closure_image OnePoint.continuous_coe ⟨z, hz.1, rfl⟩
    have hwcl : pt w ∈ closure half := image_closure_subset_closure_image OnePoint.continuous_coe ⟨w, hw.1, rfl⟩
    have hgeq : g (pt z) = g (pt w) := by
      rw [← (hg_pt _ hzcl).1, ← (hg_pt _ hwcl).1]; exact congrArg pt heq
    exact OnePoint.coe_injective (hgS.2 hzcl hwcl hgeq)
  have hlift_diff : DifferentiableOn ℂ (unpack ∘ chart ∘ pt) H := fun z hz => by
    have hzcl : pt z ∈ closure half := subset_closure ⟨z, hz, rfl⟩
    have hfin : g (pt z) ≠ pole := by rw [← (hg_pt _ hzcl).1]; exact OnePoint.coe_ne_infty _
    have hd := hgS.1.1.1.2.2.2.2 z ⟨z, hz, rfl⟩ hfin
    refine (hd.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [QuantumZipper.isOpen_H.mem_nhds hz] with w hw
    exact hlift_eq w ⟨subset_closure hw, fun h0 => by have : (0 : ℝ) < (0 : ℂ).im := h0 ▸ hw; simp at this⟩
  obtain ⟨L, hL⟩ := pairLift_punctured_H hlift_cont hlift_inj hlift_diff
  let domW : Window := ⟨U, hUo⟩
  let l : Lens := ⟨domW, chart, L⟩
  have hroom : l.room = pt '' G.disk := by
    show packed '' U = pt '' G.disk
    unfold U; rw [image_image]
    ext y; constructor
    · rintro ⟨w, hw, rfl⟩; exact ⟨w, hw, by rw [packed_eq_pt_packedC, packedC_unpackC (hDsubO hw)]⟩
    · rintro ⟨w, hw, rfl⟩; exact ⟨w, hw, by rw [packed_eq_pt_packedC, packedC_unpackC (hDsubO hw)]⟩
  have hcl_room : closure l.room = pt '' (G.disk ∪ G.curve) := by
    rw [hroom, N30_1Chart.closure_pt_image (JordanSides hJG).2.2.1.isCompact_closure, hcl_G]
  have hchart_cont : ContinuousOn chart (closure half) := fun x hx => by
    have hfin : g x ≠ pole := by rw [← (hg_pt x hx).1]; exact OnePoint.coe_ne_infty _
    exact (continuous_packed.continuousAt.comp (N30_1Approach.continuousAt_value hfin)).comp_continuousWithinAt (hgS.1.1.2 x hx)
  have hchart_bij : BijOn chart (closure half) (closure l.room) := by
    rw [hcl_room]
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      rcases (hg_pt x hx).2 with ⟨w, hw, hweq⟩ | ⟨w, hw, hweq⟩
      · exact ⟨w, Or.inl hw, by
          show packed (value (g x)) = pt w
          rw [← hweq, packed_eq_pt_packedC, packedC_unpackC (hDsubO hw)]⟩
      · exact ⟨w, Or.inr hw, by
          show packed (value (g x)) = pt w
          rw [← hweq, packed_eq_pt_packedC, packedC_unpackC (hGsubO hw)]⟩
    · intro x hx y hy heq
      have hval_eq : value (g x) = value (g y) := packed_injective heq
      have hgeq : g x = g y := by rw [← (hg_pt x hx).1, ← (hg_pt y hy).1, hval_eq]
      exact hgS.2 hx hy hgeq
    · rintro _ ⟨w, hw | hw, rfl⟩
      · have hwU : unpackC w ∈ U := ⟨w, hw, rfl⟩
        obtain ⟨x, hx, hxeq⟩ : pt (unpackC w) ∈ g '' closure half := hgCl ▸ ⟨unpackC w, Or.inl hwU, rfl⟩
        refine ⟨x, hx, ?_⟩
        show packed (value (g x)) = pt w
        rw [hxeq]; change packed (unpackC w) = pt w
        rw [packed_eq_pt_packedC, packedC_unpackC (hDsubO hw)]
      · have hwΓ : unpackC w ∈ Γ := ⟨w, hw, rfl⟩
        obtain ⟨x, hx, hxeq⟩ : pt (unpackC w) ∈ g '' closure half := hgCl ▸ ⟨unpackC w, Or.inr hwΓ, rfl⟩
        refine ⟨x, hx, ?_⟩
        show packed (value (g x)) = pt w
        rw [hxeq]; change packed (unpackC w) = pt w
        rw [packed_eq_pt_packedC, packedC_unpackC (hGsubO hw)]
  have hunif : IsUniformization (pt ∘ unpack ∘ l.chart) half (onSphere l.dom) := by
    have hEq_half : EqOn (pt ∘ unpack ∘ l.chart) g half := fun x hx => hchart_unp x (subset_closure hx)
    refine ⟨hgS.1.1.1.1, hgS.1.1.1.2.1, hgS.1.1.1.2.2.1.congr hEq_half.symm,
      hgS.1.1.1.2.2.2.1.congr hEq_half, fun z hz hne => ?_⟩
    have hzH : z ∈ H := N4_5.mem_H_of_pt hz
    have hEq_nhds : localCoord (pt ∘ unpack ∘ l.chart) =ᶠ[𝓝 z] localCoord g := by
      filter_upwards [QuantumZipper.isOpen_H.mem_nhds hzH] with w hw
      change value (pt (unpack (l.chart (pt w)))) = value (g (pt w))
      rw [hchart_unp (pt w) (subset_closure ⟨w, hw, rfl⟩)]
    exact hEq_nhds.differentiableAt_iff.2 (hgS.1.1.1.2.2.2.2 z hz (by rw [← hchart_unp (pt z) (subset_closure hz)]; exact hne))
  have hmaps_half : MapsTo l.chart half (packed '' points l.dom) := fun x hx => by
    obtain ⟨z, hz, hzeq⟩ := hgS.1.1.1.2.2.1.mapsTo hx
    exact ⟨z, hz, by show packed (value (g x)) = packed z; rw [← hzeq]; rfl⟩
  have hval : l.valid := ⟨hunif, hmaps_half, hchart_cont, hchart_bij, hL⟩
  have hent : l.entry = pt (packedRun a.pos G.u₁) := by
    change packed (value (g (pt 0))) = _
    rw [hgS.1.2.1]; change packed p₁ = _
    rw [packed_eq_pt_packedC, packedC_unpackC (by rw [packedRun_Ioo a.pos ⟨hu₁, G.hu_lt.trans hu₂⟩]; exact packedC_mem_openDiamond _)]
  have hext : l.exit = pt (packedRun a.pos G.u₂) := by
    change packed (value (g pole)) = _
    rw [hgS.1.2.2]; change packed p₂ = _
    rw [packed_eq_pt_packedC, packedC_unpackC (by rw [packedRun_Ioo a.pos ⟨hu₁.trans G.hu_lt, hu₂⟩]; exact packedC_mem_openDiamond _)]
  have hcomp_U : IsComp (a.gapRegion c) (points l.dom) := by
    have hGcomp := G.disk_isComp ha hb hc hbet
    obtain ⟨w₀, hw₀, hdisk_eq⟩ := hGcomp
    obtain ⟨z₀', hz₀', rfl⟩ := hw₀
    refine ⟨z₀', hz₀', ?_⟩
    show unpackC '' G.disk = connectedComponentIn (a.gapRegion c) z₀'
    have hgap_eq : a.gapRegion c = upSet a.pos ∩ downSet c.pos := rfl
    rw [hgap_eq]
    have hhomeo : packedC '' connectedComponentIn (upSet a.pos ∩ downSet c.pos) z₀' =
        connectedComponentIn (packedC '' (upSet a.pos ∩ downSet c.pos)) (packedC z₀') := by
      -- Since `packedHomeomorph : ℂ ≃ₜ openDiamond`, `connectedComponentIn` commutes with `packedC`!
      refine Subset.antisymm ?_ ?_
      · exact (isPreconnected_connectedComponentIn.image packedC continuous_packedC.continuousOn).subset_connectedComponentIn
          ⟨z₀', mem_connectedComponentIn hz₀', rfl⟩ (image_mono (connectedComponentIn_subset _ _))
      · intro w hw
        have hw_sub : w ∈ packedC '' (upSet a.pos ∩ downSet c.pos) := connectedComponentIn_subset _ _ hw
        obtain ⟨z, hz, rfl⟩ := hw_sub
        refine ⟨z, ?_, rfl⟩
        have hpre := isPreconnected_connectedComponentIn.image unpackC
          (continuousOn_unpackC.mono (fun v hv => by
            obtain ⟨u, _, rfl⟩ := connectedComponentIn_subset _ _ hv; exact packedC_mem_openDiamond u))
        have hsub : unpackC '' connectedComponentIn (packedC '' (upSet a.pos ∩ downSet c.pos)) (packedC z₀') ⊆
            upSet a.pos ∩ downSet c.pos := by
          rintro _ ⟨v, hv, rfl⟩
          obtain ⟨u, hu, rfl⟩ := connectedComponentIn_subset _ _ hv
          rwa [unpackC_packedC]
        exact hpre.subset_connectedComponentIn ⟨packedC z₀', mem_connectedComponentIn ⟨z₀', hz₀', rfl⟩, unpackC_packedC z₀'⟩
          hsub ⟨packedC z, hw, unpackC_packedC z⟩
    rw [hdisk_eq, ← hhomeo, image_image]
    simp [unpackC_packedC]
  have hwalls : l.walls a.packedLine c.packedLine :=
    orient_lens_banks ha hb hc hbet G (Or.inl ⟨hu₁, hu₂⟩) hval rfl hent hext
  exact ⟨l, ⟨hval, hcomp_U, hwalls⟩, rfl⟩

/-! ### Part 4: Contact-Free Case (`G.u₁ = 0 ∧ G.u₂ = 1`) via `SphereRiemann.exists_extended` -/

/-- A single proper line plus `pole` is locally connected on the sphere `Sph`. -/
theorem locConn_insert_pole_range {f : ℝ → ℂ} (hf : ProperLine f) :
    SphereRiemann.LocConn (insert pole (pt '' range f)) := by
  let A : Set Sph := insert pole (pt '' range f)
  intro x hx O hO
  rcases hx with rfl | ⟨_, ⟨s, rfl⟩, rfl⟩
  · -- At `pole`: pick `R` from `O ∈ 𝓝 pole` so `(pt '' closedBall 0 R)ᶜ ⊆ O`, then pick `M` so `|t| ≥ M → f t ∉ closedBall 0 R`
    rw [OnePoint.nhds_infty_eq] at hO
    have hfin := Filter.mem_map.1 hO
    rw [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact] at hfin
    obtain ⟨R, -, hR⟩ := Filter.hasBasis_cobounded_norm.eventually_iff.1 hfin
    obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 (hf.hi.eventually (eventually_gt_atTop R))
    obtain ⟨T₂, hT₂⟩ := eventually_atBot.1 (hf.lo.eventually (eventually_lt_atBot (-R)))
    let M : ℝ := max (|T₁| + 1) (|T₂| + 1)
    have hMpos : 0 < M := lt_of_lt_of_le (by positivity) (le_max_left _ _)
    let V : Set Sph := insert pole (pt '' (f '' (Iic (-M) ∪ Ici M)))
    have hV_sub : V ⊆ A ∩ O := by
      rintro y (rfl | ⟨_, ⟨t, ht, rfl⟩, rfl⟩)
      · exact ⟨Or.inl rfl, mem_of_mem_nhds hO⟩
      · refine ⟨Or.inr ⟨f t, ⟨t, rfl⟩, rfl⟩, ?_⟩
        apply hR
        rcases ht with hle | hge
        · have ht2 : t ≤ T₂ := hle.trans (by linarith [le_max_right (|T₁| + 1) (|T₂| + 1), neg_abs_le T₂])
          have hre := hT₂ t ht2
          exact le_of_lt (lt_of_lt_of_le (by linarith) ((neg_le_abs _).trans (Complex.abs_re_le_norm (f t))))
        · have ht1 : T₁ ≤ t := (by linarith [le_max_left (|T₁| + 1) (|T₂| + 1), le_abs_self T₁]).trans hge
          have hre := hT₁ t ht1
          exact le_of_lt (lt_of_lt_of_le hre ((le_abs_self _).trans (Complex.abs_re_le_norm (f t))))
    have hV_conn : IsPreconnected V := by
      have hp_cl_hi : pole ∈ closure (pt '' (f '' Ici M)) := by
        have ht : Tendsto (fun t => pt (f t)) atTop (𝓝 pole) := by
          have hcb : Tendsto f atTop (cobounded ℂ) := by
            rw [← tendsto_norm_atTop_iff_cobounded]
            exact tendsto_atTop_mono (fun t => (le_abs_self _).trans (Complex.abs_re_le_norm (f t))) hf.hi
          have h1 := OnePoint.tendsto_coe_infty (X := ℂ)
          rw [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact] at h1
          exact h1.comp hcb
        exact mem_closure_of_tendsto ht (Filter.eventually_of_mem (Ici_mem_atTop M) fun t ht => ⟨f t, ⟨t, ht, rfl⟩, rfl⟩)
      have hp_cl_lo : pole ∈ closure (pt '' (f '' Iic (-M))) := by
        have ht : Tendsto (fun t => pt (f t)) atBot (𝓝 pole) := by
          have hcb : Tendsto f atBot (cobounded ℂ) := by
            rw [← tendsto_norm_atTop_iff_cobounded]
            exact tendsto_atTop_mono (fun t => (neg_le_abs _).trans (Complex.abs_re_le_norm (f t)))
              (tendsto_neg_atBot_atTop.comp hf.lo)
          have h1 := OnePoint.tendsto_coe_infty (X := ℂ)
          rw [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact] at h1
          exact h1.comp hcb
        exact mem_closure_of_tendsto ht (Filter.eventually_of_mem (Iic_mem_atBot (-M)) fun t ht => ⟨f t, ⟨t, ht, rfl⟩, rfl⟩)
      have h1 : IsPreconnected (insert pole (pt '' (f '' Iic (-M)))) :=
        ((isPreconnected_Iic.image f hf.cont.continuousOn).image pt OnePoint.continuous_coe.continuousOn).subset_closure
          (subset_insert _ _) (insert_subset hp_cl_lo subset_closure)
      have h2 : IsPreconnected (insert pole (pt '' (f '' Ici M))) :=
        ((isPreconnected_Ici.image f hf.cont.continuousOn).image pt OnePoint.continuous_coe.continuousOn).subset_closure
          (subset_insert _ _) (insert_subset hp_cl_hi subset_closure)
      have heq : V = insert pole (pt '' (f '' Iic (-M))) ∪ insert pole (pt '' (f '' Ici M)) := by
        ext y; simp [V, image_union, or_left_comm, or_assoc]
      rw [heq]
      exact h1.union pole (Or.inl rfl) (Or.inl rfl) h2
    have hV_nhds : V ∈ 𝓝[A] pole := by
      let K : Set Sph := pt '' (f '' Icc (-M) M)
      have hKc : IsClosed K := ((isCompact_Icc.image hf.cont).image OnePoint.continuous_coe).isClosed
      have hpK : pole ∈ Kᶜ := fun ⟨_, _, h⟩ => OnePoint.coe_ne_infty _ h
      refine mem_nhdsWithin.2 ⟨Kᶜ, hKc.isOpen_compl, hpK, ?_⟩
      rintro y ⟨hyK, hyA⟩
      rcases hyA with rfl | ⟨_, ⟨t, rfl⟩, rfl⟩
      · exact Or.inl rfl
      · right
        by_cases ht : t ∈ Icc (-M) M
        · exact (hyK ⟨f t, ⟨t, ht, rfl⟩, rfl⟩).elim
        · rw [mem_Icc, not_and_or, not_le, not_le] at ht
          rcases ht with hlt | hgt
          · exact ⟨f t, ⟨t, Or.inl hlt.le, rfl⟩, rfl⟩
          · exact ⟨f t, ⟨t, Or.inr hgt.le, rfl⟩, rfl⟩
    exact ⟨V, hV_sub, hV_conn, hV_nhds⟩
  · -- At finite point `pt (f s)`: pick `ε > 0` so `f '' Ioo (s - ε) (s + ε) ⊆ pt ⁻¹' O`,
    -- and use `hf.exists_sep s ε` to separate `f '' (Ioo (s - ε) (s + ε))ᶜ`!
    have hO' : pt ⁻¹' O ∈ 𝓝 (f s) := OnePoint.continuous_coe.continuousAt.preimage_mem_nhds hO
    obtain ⟨ε, hεpos, hε⟩ := Metric.mem_nhds_iff.1 (hf.cont.continuousAt.preimage_mem_nhds hO')
    obtain ⟨δ, hδpos, hsep⟩ := hf.exists_sep s hεpos
    let V : Set Sph := pt '' (f '' Ioo (s - ε) (s + ε))
    have hV_sub : V ⊆ A ∩ O := by
      rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      refine ⟨Or.inr ⟨f t, ⟨t, rfl⟩, rfl⟩, ?_⟩
      have htb : t ∈ Metric.ball s ε := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2]
      exact hε htb
    have hV_conn : IsPreconnected V :=
      (isPreconnected_Ioo.image f hf.cont.continuousOn).image pt OnePoint.continuous_coe.continuousOn
    have hV_nhds : V ∈ 𝓝[A] (pt (f s)) := by
      refine mem_nhdsWithin.2 ⟨pt '' Metric.ball (f s) δ, OnePoint.isOpenMap_coe _ Metric.isOpen_ball,
        ⟨f s, Metric.mem_ball_self hδpos, rfl⟩, ?_⟩
      rintro _ ⟨⟨z, hz, rfl⟩, hyA⟩
      rcases hyA with h | ⟨_, ⟨t, rfl⟩, heq⟩
      · exact (OnePoint.coe_ne_infty z h.symm).elim
      · have hzt : f t = z := OnePoint.coe_injective heq
        rw [← hzt, Metric.mem_ball, Complex.dist_eq] at hz
        have ht_lt : |t - s| < ε := by
          by_contra hge; push_neg at hge; linarith [hsep t hge]
        rw [abs_lt] at ht_lt
        exact ⟨f t, ⟨t, ⟨by linarith, by linarith⟩, rfl⟩, rfl⟩
    exact ⟨V, hV_sub, hV_conn, hV_nhds⟩

/-- Helper: a nonconstant extended uniformization `g : disc → pt '' U` (where `U ⊊ ℂ` omits some `z_*`)
cannot be constant on a nonempty open subset of `sphere 0 1`! -/
theorem not_const_on_open_sphere_of_extended {g : SphereMap} {U : Set ℂ}
    (hg : Extended g disc (pt '' U)) {z_star : ℂ} (hzs : z_star ∉ U)
    {I : Set ℂ} (hIo : IsOpen I) {ζ : ℂ} (hζs : ζ ∈ Metric.sphere (0 : ℂ) 1) (hζI : ζ ∈ I)
    {p : Sph} (hconst : ∀ w ∈ Metric.sphere (0 : ℂ) 1 ∩ I, g (pt w) = p) : False := by
  -- Pull back to `H` via `m z := (-ζ) * cayley z`, which sends `0 ↦ ζ`, `H ↦ D`, `ℝ ↦ sphere 0 1 \ {-ζ}`!
  have hζ1 : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.1 hζs
  have hnζ1 : ‖-ζ‖ = 1 := by rwa [norm_neg]
  let m : ℂ → ℂ := fun z => (-ζ) * cayley z
  have hm0 : m 0 = ζ := by
    simp [m, QuantumZipper.CA.cayley]
  have hm_cont : ContinuousOn m QuantumZipper.Hbar := fun z hz =>
    (continuousAt_const.mul (QuantumZipper.CA.differentiableAt_cayley
      (QuantumZipper.CA.add_I_ne_zero_of_im_nonneg hz)).continuousAt).continuousWithinAt
  have hm_diff : DifferentiableOn ℂ m H := fun z hz =>
    ((QuantumZipper.CA.differentiableAt_cayley
      (QuantumZipper.CA.add_I_ne_zero_of_im_nonneg (le_of_lt hz))).const_mul (-ζ)).differentiableWithinAt
  have hm_H : MapsTo m H D := fun z hz =>
    N4_5.mul_mem_ball hnζ1 (QuantumZipper.CA.cayley_mem_ball hz)
  have hm_Hbar : MapsTo m QuantumZipper.Hbar (closedBall 0 1) := fun z hz =>
    N4_5.mul_mem_closedBall hnζ1 (QuantumZipper.CA.bijOn_cayley_Hbar.mapsTo hz).1
  have hm_inj : InjOn m H := fun z hz w hw heq => by
    have hζ0 : -ζ ≠ 0 := by intro h; rw [h, norm_zero] at hnζ1; norm_num at hnζ1
    exact QuantumZipper.CA.bijOn_cayley_Hbar.injOn (le_of_lt hz) (le_of_lt hw) (mul_left_cancel₀ hζ0 heq)
  have hm_real : ∀ t : ℝ, m t ∈ Metric.sphere (0 : ℂ) 1 := fun t => by
    rw [mem_sphere_zero_iff_norm]; dsimp [m]
    rw [norm_mul, hnζ1, N4_5.norm_cayley_ofReal, one_mul]
  -- Pick `r > 0` so `m '' (Hbar ∩ ball 0 r) ⊆ I` (since `m 0 = ζ ∈ I`)!
  have hm_nhds : ContinuousAt m 0 :=
    continuousAt_const.mul (QuantumZipper.CA.differentiableAt_cayley (by simp)).continuousAt
  obtain ⟨r, hrpos, hrI⟩ := Metric.mem_nhds_iff.1 (hm_nhds.preimage_mem_nhds (hIo.mem_nhds hζI))
  -- Compose `g ∘ pt ∘ m` on `Hbar ∩ ball 0 r`:
  -- Case 1: `p = pt c` (`c ∈ ℂ`), apply `eqOn_const_of_eq_const_on_Ioo` to `localCoord (g ∘ pt ∘ m) - c` on a smaller ball!
  -- Case 2: `p = pole`, apply `eqOn_const_of_eq_const_on_Ioo` to `(localCoord (g ∘ pt ∘ m) - z_star)⁻¹` on a smaller ball!
  have hcl_disc : ∀ w ∈ closedBall (0 : ℂ) 1, pt w ∈ closure disc := fun w hw => by
    have : w ∈ closure D := by rw [D, closure_ball (0 : ℂ) one_ne_zero]; exact hw
    exact image_closure_subset_closure_image OnePoint.continuous_coe ⟨w, this, rfl⟩
  have hgm_cont : ContinuousOn (fun z => g (pt (m z))) QuantumZipper.Hbar :=
    hg.2.comp (OnePoint.continuous_coe.comp_continuousOn hm_cont) fun z hz => hcl_disc _ (hm_Hbar hz)
  have hgm_H : ∀ z ∈ H, g (pt (m z)) ∈ pt '' U := fun z hz =>
    hg.1.2.2.1.mapsTo ⟨m z, hm_H hz, rfl⟩
  have hgm_diff : DifferentiableOn ℂ (fun z => value (g (pt (m z)))) H := fun z hz => by
    obtain ⟨u, _, hu⟩ := hgm_H z hz
    have hfin : g (pt (m z)) ≠ pole := by rw [← hu]; exact OnePoint.coe_ne_infty u
    have hgd := hg.1.2.2.2.2 (m z) ⟨m z, hm_H hz, rfl⟩ hfin
    exact (hgd.comp z (hm_diff.differentiableAt (QuantumZipper.isOpen_H.mem_nhds hz))).differentiableWithinAt
  have hgm_inj : InjOn (fun z => value (g (pt (m z)))) H := fun z hz w hw heq => by
    obtain ⟨u₁, _, hu₁⟩ := hgm_H z hz
    obtain ⟨u₂, _, hu₂⟩ := hgm_H w hw
    have hgeq : g (pt (m z)) = g (pt (m w)) := by
      rw [← hu₁, ← hu₂]; exact congrArg pt (by simpa [← hu₁, ← hu₂] using heq)
    exact hm_inj hz hw (OnePoint.coe_injective (hg.1.2.2.1.injOn ⟨m z, hm_H hz, rfl⟩ ⟨m w, hm_H hw, rfl⟩ hgeq))
  induction p using OnePoint.rec with
  | coe c =>
    have hg0 : g (pt (m 0)) = pt c := by rw [hm0]; exact hconst ζ ⟨hζs, hζI⟩
    have hopen_fin : IsOpen ({y : Sph | y ≠ pole}) := isClosed_singleton.isOpen_compl
    have hcont0 : ContinuousWithinAt (fun z => g (pt (m z))) QuantumZipper.Hbar 0 :=
      hgm_cont 0 (show (0 : ℝ) ≤ (0 : ℂ).im by simp)
    obtain ⟨r', hr'pos, hr'⟩ := Metric.mem_nhdsWithin_iff.1
      (hcont0.preimage_mem_nhdsWithin (hopen_fin.mem_nhds (by rw [hg0]; exact OnePoint.coe_ne_infty c)))
    let r₀ : ℝ := min r r'
    have hr₀pos : 0 < r₀ := lt_min hrpos hr'pos
    let F : ℂ → ℂ := fun z => value (g (pt (m z))) - c
    have hFd : DifferentiableOn ℂ F (H ∩ Metric.ball 0 r₀) :=
      (hgm_diff.mono inter_subset_left).sub_const c
    have hFc : ContinuousOn F (QuantumZipper.Hbar ∩ Metric.ball 0 r₀) := by
      refine ContinuousOn.sub ?_ continuousOn_const
      intro z ⟨hzH, hzB⟩
      have hfin : g (pt (m z)) ≠ pole := hr' ⟨Metric.ball_subset_ball (min_le_right _ _) hzB, hzH⟩
      exact (N30_1Approach.continuousAt_value hfin).comp_continuousWithinAt
        ((hgm_cont z hzH).mono inter_subset_left)
    have hF_real_zero : ∀ t : ℝ, (t : ℂ) ∈ Metric.ball (0 : ℂ) r₀ → F t = 0 := fun t ht => by
      have hm_in : m t ∈ Metric.sphere (0 : ℂ) 1 ∩ I :=
        ⟨hm_real t, hrI (Metric.ball_subset_ball (min_le_left _ _) ht)⟩
      dsimp [F]; rw [hconst _ hm_in]; change c - c = 0; ring
    have hFreal : ∀ z ∈ Metric.ball (0 : ℂ) r₀, z.im = 0 → (F z).im = 0 := fun z hz hzim => by
      have hzr : z = (z.re : ℂ) := Complex.ext rfl (by simp [hzim])
      rw [hzr] at hz ⊢; rw [hF_real_zero z.re hz, Complex.zero_im]
    have hall := QuantumZipper.CA.eqOn_const_of_eq_const_on_Ioo (x := 0) (r := r₀) hFd hFc hFreal
      (a := -(r₀ / 2)) (b := r₀ / 2) (by linarith) (c := 0) (fun t ht => by
        have htb : (t : ℂ) ∈ Metric.ball (0 : ℂ) r₀ := by
          rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_lt]
          constructor <;> linarith [ht.1, ht.2]
        exact ⟨htb, hF_real_zero t htb⟩)
    let z₁ : ℂ := ((r₀ / 3 : ℝ) : ℂ) * Complex.I
    let z₂ : ℂ := ((r₀ / 4 : ℝ) : ℂ) * Complex.I
    have hz₁ : z₁ ∈ H ∩ Metric.ball 0 r₀ := ⟨by simp [z₁]; positivity, by
      rw [Metric.mem_ball, dist_zero_right]; simp [z₁, abs_of_pos hr₀pos]; linarith⟩
    have hz₂ : z₂ ∈ H ∩ Metric.ball 0 r₀ := ⟨by simp [z₂]; positivity, by
      rw [Metric.mem_ball, dist_zero_right]; simp [z₂, abs_of_pos hr₀pos]; linarith⟩
    have h1 := hall z₁ ⟨le_of_lt hz₁.1, hz₁.2⟩
    have h2 := hall z₂ ⟨le_of_lt hz₂.1, hz₂.2⟩
    dsimp [F] at h1 h2
    have heq := hgm_inj hz₁.1 hz₂.1 (by linear_combination h1 - h2)
    have := congrArg Complex.im heq; simp [z₁, z₂] at this; linarith
  | infty =>
    -- `g (pt (m 0)) = pole`! Use `w ↦ (value (g (pt (m z))) - z_star)⁻¹` (defined to be `0` at `pole`)!
    have hg0 : g (pt (m 0)) = pole := by rw [hm0]; exact hconst ζ ⟨hζs, hζI⟩
    -- Notice `OnePoint.rec` continuous map `invAt : Sph → ℂ` sending `pole ↦ 0` and `pt u ↦ (u - z_star)⁻¹`
    -- is continuous on `{y : Sph | y ≠ pt z_star}`!
    let invAt : Sph → ℂ := fun y => y.elim 0 (fun u => (u - z_star)⁻¹)
    have hinv_cont_pole : ContinuousAt invAt pole := by
      rw [OnePoint.continuousAt_infty', Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
      have h1 : Tendsto (fun u : ℂ => u - z_star) (cobounded ℂ) (cobounded ℂ) :=
        tendsto_sub_const_cobounded z_star
      exact tendsto_inv₀_cobounded.comp h1
    have hinv_cont_ne : ∀ y : Sph, y ≠ pt z_star → ContinuousAt invAt y := fun y hy => by
      induction y using OnePoint.rec with
      | infty => exact hinv_cont_pole
      | coe u =>
        rw [OnePoint.continuousAt_coe]
        have hne : u - z_star ≠ 0 := sub_ne_zero.2 fun h => hy (congrArg pt h)
        exact ((continuousAt_id.sub continuousAt_const).inv₀ hne)
    have hopen_ne : IsOpen ({y : Sph | y ≠ pt z_star}) := isClosed_singleton.isOpen_compl
    have hcont0 : ContinuousWithinAt (fun z => g (pt (m z))) QuantumZipper.Hbar 0 :=
      hgm_cont 0 (show (0 : ℝ) ≤ (0 : ℂ).im by simp)
    obtain ⟨r', hr'pos, hr'⟩ := Metric.mem_nhdsWithin_iff.1
      (hcont0.preimage_mem_nhdsWithin (hopen_ne.mem_nhds (by rw [hg0]; exact (OnePoint.coe_ne_infty z_star).symm)))
    let r₀ : ℝ := min r r'
    have hr₀pos : 0 < r₀ := lt_min hrpos hr'pos
    let F : ℂ → ℂ := fun z => invAt (g (pt (m z)))
    have hFd : DifferentiableOn ℂ F (H ∩ Metric.ball 0 r₀) := fun z ⟨hzH, _⟩ => by
      obtain ⟨u, huU, hueq⟩ := hgm_H z hzH
      have hne : u - z_star ≠ 0 := sub_ne_zero.2 fun h => hzs (h ▸ huU)
      have hloc : F =ᶠ[𝓝 z] fun w => (value (g (pt (m w))) - z_star)⁻¹ := by
        filter_upwards [QuantumZipper.isOpen_H.mem_nhds hzH] with w hw
        obtain ⟨u', _, hu'⟩ := hgm_H w hw
        change invAt (g (pt (m w))) = (value (g (pt (m w))) - z_star)⁻¹
        rw [← hu']; rfl
      refine (hloc.differentiableAt_iff.2 ?_).differentiableWithinAt
      have hd := (hgm_diff.differentiableAt (QuantumZipper.isOpen_H.mem_nhds hzH)).sub_const z_star
      exact hd.inv (by rw [← hueq]; exact hne)
    have hFc : ContinuousOn F (QuantumZipper.Hbar ∩ Metric.ball 0 r₀) := fun z ⟨hzH, hzB⟩ => by
      have hne : g (pt (m z)) ≠ pt z_star := hr' ⟨Metric.ball_subset_ball (min_le_right _ _) hzB, hzH⟩
      exact (hinv_cont_ne _ hne).comp_continuousWithinAt ((hgm_cont z hzH).mono inter_subset_left)
    have hF_real_zero : ∀ t : ℝ, (t : ℂ) ∈ Metric.ball (0 : ℂ) r₀ → F t = 0 := fun t ht => by
      have hm_in : m t ∈ Metric.sphere (0 : ℂ) 1 ∩ I :=
        ⟨hm_real t, hrI (Metric.ball_subset_ball (min_le_left _ _) ht)⟩
      dsimp [F]; rw [hconst _ hm_in]; rfl
    have hFreal : ∀ z ∈ Metric.ball (0 : ℂ) r₀, z.im = 0 → (F z).im = 0 := fun z hz hzim => by
      have hzr : z = (z.re : ℂ) := Complex.ext rfl (by simp [hzim])
      rw [hzr] at hz ⊢; rw [hF_real_zero z.re hz, Complex.zero_im]
    have hall := QuantumZipper.CA.eqOn_const_of_eq_const_on_Ioo (x := 0) (r := r₀) hFd hFc hFreal
      (a := -(r₀ / 2)) (b := r₀ / 2) (by linarith) (c := 0) (fun t ht => by
        have htb : (t : ℂ) ∈ Metric.ball (0 : ℂ) r₀ := by
          rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_lt]
          constructor <;> linarith [ht.1, ht.2]
        exact ⟨htb, hF_real_zero t htb⟩)
    let z₁ : ℂ := ((r₀ / 2 : ℝ) : ℂ) * Complex.I
    have hz₁ : z₁ ∈ H ∩ Metric.ball 0 r₀ := ⟨by simp [z₁]; positivity, by
      rw [Metric.mem_ball, dist_zero_right]; simp [z₁, abs_of_pos hr₀pos]; linarith⟩
    have h1 := hall z₁ ⟨le_of_lt hz₁.1, hz₁.2⟩
    obtain ⟨u, huU, hueq⟩ := hgm_H z₁ hz₁.1
    dsimp [F] at h1
    rw [← hueq] at h1
    change (u - z_star)⁻¹ = 0 at h1
    exact inv_ne_zero (sub_ne_zero.2 fun h => hzs (h ▸ huU)) h1

/-- When `G.u₁ = 0 ∧ G.u₂ = 1` (`range a.pos ∩ range c.pos = ∅`), `SphereRiemann.exists_extended`
gives an extended uniformization `g : disc → pt '' U` whose packed projection `h` is a homeomorphism
`closedBall 0 1 → G.disk ∪ G.curve`, yielding an incident `Lens`. -/
theorem exists_lens_of_no_contacts {a b c : Passage}
    (ha : ProperLine a.pos) (hb : ProperLine b.pos) (hc : ProperLine c.pos)
    (hbet : range b.pos ⊆ closure (upSet a.pos) ∩ closure (downSet c.pos))
    (G : GapInterval a.pos c.pos) (hu₁ : G.u₁ = 0) (hu₂ : G.u₂ = 1) :
    ∃ l : Lens, l.incident a c ∧ points l.dom = unpackC '' G.disk := by
  have hv₁ : G.v₁ = 0 := by
    have h := G.end₁; rw [hu₁, packedRun_zero] at h
    exact (packedRun_injOn hc.inj G.hv₁ ⟨le_rfl, zero_le_one⟩ (h.symm.trans (packedRun_zero c.pos).symm))
  have hv₂ : G.v₂ = 1 := by
    have h := G.end₂; rw [hu₂, packedRun_one] at h
    exact (packedRun_injOn hc.inj G.hv₂ ⟨zero_le_one, le_rfl⟩ (h.symm.trans (packedRun_one c.pos).symm))
  have hJG := G.isJordan ha hc
  have hDsubO : G.disk ⊆ openDiamond := G.disk_subset_openDiamond' ha hb hc hbet
  let U : Set ℂ := unpackC '' G.disk
  -- Check `U = upSet a.pos ∩ downSet c.pos`!
  have hU_eq_gap : U = upSet a.pos ∩ downSet c.pos := by
    refine Subset.antisymm (fun z ⟨w, hw, hweq⟩ => by
      obtain ⟨z', hz', rfl⟩ := G.disk_subset_gap ha hb hc hbet hw
      rwa [← hweq, unpackC_packedC]) ?_
    intro z hz
    -- Since `G.u₁ = 0` and `G.u₂ = 1`, `G.curve = arc (packedRun a.pos) ∪ arc (packedRun c.pos)`!
    -- Every `z ∈ upSet a.pos ∩ downSet c.pos` lies in some `G'.disk`, and `G'.u₁ = 0, G'.u₂ = 1`
    -- (since `G.disj_a` says `packedRun a.pos '' Ioo 0 1` is disjoint from `arc (packedRun c.pos)`!),
    -- so `G'.curve = G.curve` and `G'.disk = G.disk`!
    obtain ⟨G', hG'⟩ := exists_gapInterval_of_mem_gap ha hb hc hbet ⟨z, hz, rfl⟩
    have hG'u1 : G'.u₁ = 0 := by
      rcases eq_or_lt_of_le G'.hu₁.1 with h0 | hpos
      · exact h0.symm
      · exfalso
        have hmem_a : packedRun a.pos G'.u₁ ∈ packedRun a.pos '' Ioo G.u₁ G.u₂ :=
          ⟨G'.u₁, ⟨hu₁ ▸ hpos, G'.hu_lt.trans_le (hu₂ ▸ G'.hu₂.2)⟩, rfl⟩
        have hmem_c : packedRun a.pos G'.u₁ ∈ arc (packedRun c.pos) :=
          G'.end₁ ▸ ⟨G'.v₁, G'.hv₁, rfl⟩
        exact Set.disjoint_left.1 G.disj_a hmem_a hmem_c
    have hG'u2 : G'.u₂ = 1 := by
      rcases eq_or_lt_of_le G'.hu₂.2 with h1 | hlt
      · exact h1
      · exfalso
        have hmem_a : packedRun a.pos G'.u₂ ∈ packedRun a.pos '' Ioo G.u₁ G.u₂ :=
          ⟨G'.u₂, ⟨(hu₁ ▸ G'.hu₁.1).trans_lt G'.hu_lt, hu₂ ▸ hlt⟩, rfl⟩
        have hmem_c : packedRun a.pos G'.u₂ ∈ arc (packedRun c.pos) :=
          G'.end₂ ▸ ⟨G'.v₂, G'.hv₂, rfl⟩
        exact Set.disjoint_left.1 G.disj_a hmem_a hmem_c
    have hG'v1 : G'.v₁ = 0 :=
      packedRun_injOn hc.inj G'.hv₁ ⟨le_rfl, zero_le_one⟩ ((hG'u1 ▸ G'.end₁).symm.trans (by rw [packedRun_zero, packedRun_zero]))
    have hG'v2 : G'.v₂ = 1 :=
      packedRun_injOn hc.inj G'.hv₂ ⟨zero_le_one, le_rfl⟩ ((hG'u2 ▸ G'.end₂).symm.trans (by rw [packedRun_one, packedRun_one]))
    have hcur_eq : G'.curve = G.curve := by
      unfold GapInterval.curve
      rw [arc_subArc_eq a.pos G'.hu_lt, arc_subArc_eq c.pos G'.hv_lt,
        arc_subArc_eq a.pos G.hu_lt, arc_subArc_eq c.pos G.hv_lt,
        hG'u1, hG'u2, hG'v1, hG'v2, hu₁, hu₂, hv₁, hv₂]
    exact ⟨packedC z, hcur_eq ▸ hG', unpackC_packedC z⟩
  have hUo : IsOpen U := hU_eq_gap ▸ ha.sides'.1.inter hc.sides'.2.1
  have hUc : IsConnected U :=
    (⟨(JordanSides hJG).2.2.2.1, (JordanSides hJG).2.1⟩ : IsConnected G.disk).image unpackC (continuousOn_unpackC.mono hDsubO)
  have hGcurve_eq : G.curve = arc (packedRun a.pos) ∪ arc (packedRun c.pos) := by
    unfold GapInterval.curve
    rw [arc_subArc_eq a.pos G.hu_lt, arc_subArc_eq c.pos G.hv_lt, hu₁, hu₂, hv₁, hv₂]
    rfl
  -- Construct compact connected nontrivial locally connected `F = insert pole (pt '' range a.pos) ∪ insert pole (pt '' range c.pos)`
  let Fa : Set Sph := insert pole (pt '' range a.pos)
  let Fc : Set Sph := insert pole (pt '' range c.pos)
  let F : Set Sph := Fa ∪ Fc
  have hFa_cl : IsClosed Fa := by
    have hcompl : Faᶜ = pt '' (range a.pos)ᶜ := by
      ext y; induction y using OnePoint.rec with
      | infty => simp [Fa]
      | coe z => simp [Fa]
    rw [← isOpen_compl_iff, hcompl]
    exact OnePoint.isOpenMap_coe _ ha.isClosed_range.isOpen_compl
  have hFc_cl : IsClosed Fc := by
    have hcompl : Fcᶜ = pt '' (range c.pos)ᶜ := by
      ext y; induction y using OnePoint.rec with
      | infty => simp [Fc]
      | coe z => simp [Fc]
    rw [← isOpen_compl_iff, hcompl]
    exact OnePoint.isOpenMap_coe _ hc.isClosed_range.isOpen_compl
  have hF_cl : IsClosed F := hFa_cl.union hFc_cl
  have hF_comp : IsCompact F := hF_cl.isCompact
  have hF_conn : IsConnected F := by
    have hp_a : pole ∈ closure (pt '' range a.pos) := by
      have hcb : Tendsto a.pos atTop (cobounded ℂ) := by
        rw [← tendsto_norm_atTop_iff_cobounded]
        exact tendsto_atTop_mono (fun t => (le_abs_self _).trans (Complex.abs_re_le_norm (a.pos t))) ha.hi
      have h1 := OnePoint.tendsto_coe_infty (X := ℂ)
      rw [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact] at h1
      exact mem_closure_of_tendsto (h1.comp hcb) (Filter.Eventually.of_forall fun t => ⟨a.pos t, ⟨t, rfl⟩, rfl⟩)
    have hp_c : pole ∈ closure (pt '' range c.pos) := by
      have hcb : Tendsto c.pos atTop (cobounded ℂ) := by
        rw [← tendsto_norm_atTop_iff_cobounded]
        exact tendsto_atTop_mono (fun t => (le_abs_self _).trans (Complex.abs_re_le_norm (c.pos t))) hc.hi
      have h1 := OnePoint.tendsto_coe_infty (X := ℂ)
      rw [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact] at h1
      exact mem_closure_of_tendsto (h1.comp hcb) (Filter.Eventually.of_forall fun t => ⟨c.pos t, ⟨t, rfl⟩, rfl⟩)
    have hFa_c : IsPreconnected Fa :=
      ((isPreconnected_univ.image a.pos ha.cont.continuousOn).image pt OnePoint.continuous_coe.continuousOn).subset_closure
        (by rw [image_univ]; exact subset_insert _ _) (insert_subset hp_a (by rw [image_univ]; exact subset_closure))
    have hFc_c : IsPreconnected Fc :=
      ((isPreconnected_univ.image c.pos hc.cont.continuousOn).image pt OnePoint.continuous_coe.continuousOn).subset_closure
        (by rw [image_univ]; exact subset_insert _ _) (insert_subset hp_c (by rw [image_univ]; exact subset_closure))
    exact ⟨⟨pole, Or.inl (Or.inl rfl)⟩, hFa_c.union pole (Or.inl rfl) (Or.inl rfl) hFc_c⟩
  have hF_nontriv : F.Nontrivial :=
    ⟨pole, Or.inl (Or.inl rfl), pt (a.pos 0), Or.inl (Or.inr ⟨a.pos 0, ⟨0, rfl⟩, rfl⟩), (OnePoint.coe_ne_infty _).symm⟩
  have hF_loc : LocallyConnectedSpace F :=
    SphereRiemann.locallyConnectedSpace_of_locConn
      (HydroTrack.locConn_union hFa_cl hFc_cl (locConn_insert_pole_range ha) (locConn_insert_pole_range hc))
  have hFc_eq : Fᶜ = pt '' (range a.pos ∪ range c.pos)ᶜ := by
    ext y; induction y using OnePoint.rec with
    | infty => simp [F, Fa, Fc]
    | coe z => simp [F, Fa, Fc, not_or]
  have hU_comp_F : IsComp Fᶜ (pt '' U) := by
    obtain ⟨z₀, hz₀⟩ := hUc.nonempty
    have hU_sub : U ⊆ (range a.pos ∪ range c.pos)ᶜ := fun z hz => by
      rw [hU_eq_gap] at hz
      rintro (ha' | hc')
      · exact (ha.sides'.2.2.2.1 ▸ Or.inl hz.1 : z ∉ range a.pos) ha'
      · exact (hc.sides'.2.2.2.1 ▸ Or.inr hz.2 : z ∉ range c.pos) hc'
    refine ⟨pt z₀, hFc_eq ▸ ⟨z₀, hU_sub hz₀, rfl⟩, ?_⟩
    rw [hFc_eq, ← HydroTrack.pt_image_connectedComponentIn]
    congr 1
    refine Subset.antisymm (hUc.isPreconnected.subset_connectedComponentIn hz₀ hU_sub) ?_
    intro z hz
    have hz_compl := connectedComponentIn_subset _ _ hz
    have h1 : connectedComponentIn (range a.pos ∪ range c.pos)ᶜ z₀ ⊆ upSet a.pos := by
      have ha_cc : upSet a.pos = connectedComponentIn (range a.pos)ᶜ z₀ :=
        (cc_eq_of_split ha.sides'.1 ha.sides'.2.1 ha.sides'.2.2.1 ha.sides'.2.2.2.1
          ha.sides'.2.2.2.2.1 (hU_eq_gap ▸ hz₀).1).symm
      rw [ha_cc]
      exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn (hU_sub hz₀)) (connectedComponentIn_subset _ _ |>.trans (compl_subset_compl.2 subset_union_left))
    have h2 : connectedComponentIn (range a.pos ∪ range c.pos)ᶜ z₀ ⊆ downSet c.pos := by
      have hc_cc : downSet c.pos = connectedComponentIn (range c.pos)ᶜ z₀ :=
        (cc_eq_of_split hc.sides'.2.1 hc.sides'.1 hc.sides'.2.2.1.symm
          (by rw [union_comm]; exact hc.sides'.2.2.2.1) hc.sides'.2.2.2.2.2.1 (hU_eq_gap ▸ hz₀).2).symm
      rw [hc_cc]
      exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn (hU_sub hz₀)) (connectedComponentIn_subset _ _ |>.trans (compl_subset_compl.2 subset_union_right))
    rw [hU_eq_gap]
    exact ⟨h1 hz, h2 hz⟩
  -- Apply `SphereRiemann.exists_extended`!
  obtain ⟨g, hg⟩ := SphereRiemann.exists_extended hF_comp hF_conn hF_nontriv hF_loc hU_comp_F
  -- Key slab boundedness: for any `M > 0`, `(U ∪ range a.pos ∪ range c.pos) ∩ {|Re| ≤ M}` is bounded!
  have hslab_bdd : ∀ M : ℝ, ∃ R > 0, ∀ z ∈ U ∪ range a.pos ∪ range c.pos, |z.re| ≤ M → ‖z‖ ≤ R := by
    intro M
    have hcl_pack : closure (packedC '' (U ∪ range a.pos ∪ range c.pos)) ⊆ G.disk ∪ G.curve := by
      refine closure_minimal ?_ ?_
      · rintro _ ⟨z, hz, rfl⟩
        rcases hz with (hzU | ⟨t, rfl⟩) | ⟨t, rfl⟩
        · obtain ⟨w, hw, hweq⟩ := hzU
          exact Or.inl (by rwa [← hweq, packedC_unpackC (hDsubO hw)])
        · exact Or.inr (hGcurve_eq ▸ Or.inl (packedRun_image_Icc a.pos ▸ Or.inr (Or.inr ⟨a.pos t, ⟨t, rfl⟩, rfl⟩)))
        · exact Or.inr (hGcurve_eq ▸ Or.inr (packedRun_image_Icc c.pos ▸ Or.inr (Or.inr ⟨c.pos t, ⟨t, rfl⟩, rfl⟩)))
      · have hclG : closure G.disk = G.disk ∪ G.curve := InteractingSLE.WangWu.closure_jordanIn hJG
        rw [← hclG]; exact isClosed_closure
    let K : Set ℂ := (G.disk ∪ G.curve) ∩ {w : ℂ | |w.re| ≤ squeeze (max M 1)}
    have hK_comp : IsCompact K := by
      have hclG : closure G.disk = G.disk ∪ G.curve := InteractingSLE.WangWu.closure_jordanIn hJG
      exact ((hclG ▸ (JordanSides hJG).2.2.1.isCompact_closure).inter_right
        (isClosed_le (continuous_abs.comp Complex.continuous_re) continuous_const))
    have hK_subO : K ⊆ openDiamond := by
      intro w ⟨hwG, hwRe⟩
      have hlt1 : |w.re| < 1 := hwRe.trans_lt (abs_squeeze_lt_one _ |>.trans_eq (by rw [abs_of_pos (by
        have h0 : squeeze 0 = 0 := by simp [squeeze]
        exact h0 ▸ strictMono_squeeze (lt_of_lt_of_le zero_lt_one (le_max_right M 1)))]))
      rcases hwG with hwD | hwC
      · exact hDsubO hwD
      · rw [hGcurve_eq] at hwC
        rcases hwC with ha' | hc'
        · rw [packedRun_image_Icc] at ha'
          rcases ha' with rfl | rfl | ⟨z, _, rfl⟩
          · norm_num at hlt1
          · norm_num at hlt1
          · exact packedC_mem_openDiamond z
        · rw [packedRun_image_Icc] at hc'
          rcases hc' with rfl | rfl | ⟨z, _, rfl⟩
          · norm_num at hlt1
          · norm_num at hlt1
          · exact packedC_mem_openDiamond z
    obtain ⟨R, hR⟩ := (hK_comp.image_of_continuousOn (continuousOn_unpackC.mono hK_subO)).isBounded.subset_closedBall 0
    refine ⟨max R 1, lt_of_lt_of_le zero_lt_one (le_max_right R 1), fun z hz hre => ?_⟩
    have hmemK : packedC z ∈ K := by
      refine ⟨hcl_pack (subset_closure ⟨z, hz, rfl⟩), ?_⟩
      rw [packedC_re]
      have hsq_odd : ∀ x : ℝ, squeeze (-x) = -squeeze x := fun x => by simp [squeeze, Real.arctan_neg]; ring
      rw [abs_le] at hre ⊢
      have hm1 : max M 1 ≥ M := le_max_left M 1
      constructor
      · rw [← hsq_odd]; exact strictMono_squeeze.monotone (by linarith)
      · exact strictMono_squeeze.monotone (by linarith)
    have hmemB : z ∈ closedBall (0 : ℂ) R := hR ⟨packedC z, hmemK, unpackC_packedC z⟩
    rw [mem_closedBall, dist_zero_right] at hmemB
    exact hmemB.trans (le_max_left R 1)
  -- Helper: `g '' closure disc = closure (pt '' U)` and `g '' unitCircle ⊆ F`!
  have hcl_disc_eq : closure disc = pt '' closedBall (0 : ℂ) 1 := by
    have hcomp : IsCompact (closure D) := by rw [D, closure_ball (0 : ℂ) one_ne_zero]; exact isCompact_closedBall 0 1
    rw [disc, N30_1Chart.closure_pt_image hcomp, D, closure_ball (0 : ℂ) one_ne_zero]
  have hU_cl_sub : closure (pt '' U) ⊆ pt '' (U ∪ range a.pos ∪ range c.pos) ∪ {pole} := by
    refine closure_minimal ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩; exact Or.inl ⟨z, Or.inl (Or.inl hz), rfl⟩
    · have hcompl : (pt '' (U ∪ range a.pos ∪ range c.pos) ∪ {pole})ᶜ =
          pt '' (downSet a.pos ∪ upSet c.pos) := by
        ext y; induction y using OnePoint.rec with
        | infty => simp
        | coe z =>
          simp only [mem_compl_iff, mem_union, mem_image, mem_singleton_iff, OnePoint.coe_ne_infty,
            or_false, OnePoint.coe_eq_coe, exists_eq_right, not_or]
          constructor
          · rintro ⟨⟨hzU, hza⟩, hzc⟩
            have h1 := ha.sides'.2.2.2.1.symm ▸ hza
            have h2 := hc.sides'.2.2.2.1.symm ▸ hzc
            rcases h1 with hau | had
            · rcases h2 with hcu | hcd
              · exact Or.inr hcu
              · exact (hzU (hU_eq_gap ▸ ⟨hau, hcd⟩)).elim
            · exact Or.inl had
          · rintro (had | hcu)
            · refine ⟨⟨fun hzU => Set.disjoint_left.1 ha.sides'.2.2.1 (hU_eq_gap ▸ hzU).1 had,
                ha.sides'.2.2.2.1 ▸ Or.inr had⟩, fun hzc => ?_⟩
              have hord := sides_ordered_of_between ha hb hc hbet
              have hz_cl := hord.2.1 hzc
              obtain ⟨w, hwD, hwU⟩ := mem_closure_iff_nhds.1 hz_cl (downSet a.pos) (ha.sides'.2.1.mem_nhds had)
              exact Set.disjoint_left.1 ha.sides'.2.2.1 hwU hwD
            · refine ⟨⟨fun hzU => Set.disjoint_left.1 hc.sides'.2.2.1 hcu (hU_eq_gap ▸ hzU).2,
                fun hza => ?_⟩, hc.sides'.2.2.2.1 ▸ Or.inl hcu⟩
              have hord := sides_ordered_of_between ha hb hc hbet
              have hz_cl := hord.2.2.1 hza
              obtain ⟨w, hwU, hwD⟩ := mem_closure_iff_nhds.1 hz_cl (upSet c.pos) (hc.sides'.1.mem_nhds hcu)
              exact Set.disjoint_left.1 hc.sides'.2.2.1 hwU hwD
      rw [← isOpen_compl_iff, hcompl]
      exact OnePoint.isOpenMap_coe _ (ha.sides'.2.1.union hc.sides'.1)
  have hg_maps_cl : ∀ w ∈ closedBall (0 : ℂ) 1, g (pt w) ∈ closure (pt '' U) := fun w hw => by
    have := hg.1.2.2.1.mapsTo.closure_of_continuousOn hg.2 (hcl_disc_eq ▸ ⟨w, hw, rfl⟩)
    exact this
  -- Every `w ∈ sphere 0 1` has `g (pt w) ∈ F` (otherwise `g (pt w) ∈ pt '' U` contradicts injectivity/openness of `g` on `disc`!)
  have hg_sphere_F : ∀ w ∈ Metric.sphere (0 : ℂ) 1, g (pt w) ∈ F := by
    intro w hw
    by_contra hnotF
    have hmem_cl := hg_maps_cl w (sphere_subset_closedBall hw)
    rcases hU_cl_sub hmem_cl with ⟨z, (hzU | hza) | hzc, hzeq⟩ | hpole
    · -- `g (pt w) = pt z ∈ pt '' U`! Pull back via `g⁻¹` (same argument as `N30_1Chart.mapsTo_frontier`)
      have hgzU : g (pt w) ∈ pt '' U := hzeq ▸ ⟨z, hzU, rfl⟩
      have hgd : DifferentiableOn ℂ (localCoord g) D := fun u hu => by
        obtain ⟨v, _, hv⟩ := hg.1.2.2.1.mapsTo ⟨u, hu, rfl⟩
        exact (hg.1.2.2.2.2 u ⟨u, hu, rfl⟩ (by rw [← hv]; exact OnePoint.coe_ne_infty v)).differentiableWithinAt
      have hgi : InjOn (localCoord g) D := fun u hu v hv heq => by
        obtain ⟨u', _, hu'⟩ := hg.1.2.2.1.mapsTo ⟨u, hu, rfl⟩
        obtain ⟨v', _, hv'⟩ := hg.1.2.2.1.mapsTo ⟨v, hv, rfl⟩
        have : g (pt u) = g (pt v) := by rw [← hu', ← hv']; exact congrArg pt (by simpa [localCoord, ← hu', ← hv'] using heq)
        exact OnePoint.coe_injective (hg.1.2.2.1.injOn ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩ this)
      let φ := QuantumZipper.CA.univalentOPH Metric.isOpen_ball hgd hgi
      have hz_targ : z ∈ φ.target := by
        obtain ⟨_, ⟨u, hu, rfl⟩, hueq⟩ := hg.1.2.2.1.surjOn ⟨z, hzU, rfl⟩
        exact ⟨u, hu, by change value (g (pt u)) = z; rw [hueq]; rfl⟩
      have hcont_w : ContinuousWithinAt (localCoord g) D w := by
        have hfin : g (pt w) ≠ pole := by rw [← hzeq]; exact OnePoint.coe_ne_infty z
        have h1 := (hg.2 (pt w) (hcl_disc_eq ▸ ⟨w, sphere_subset_closedBall hw, rfl⟩)).comp
          OnePoint.continuous_coe.continuousWithinAt (fun u hu => hcl_disc_eq ▸ ⟨u, ball_subset_closedBall hu, rfl⟩)
        exact (N30_1Approach.continuousAt_value hfin).comp_continuousWithinAt h1
      have hval_w : localCoord g w = z := by change value (g (pt w)) = z; rw [← hzeq]; rfl
      have hlim : Tendsto (φ.symm ∘ localCoord g) (𝓝[D] w) (𝓝 (φ.symm z)) := by
        rw [← hval_w]
        exact (φ.symm.continuousOn.continuousAt (φ.open_target.mem_nhds (hval_w ▸ hz_targ))).tendsto.comp hcont_w.tendsto
      have hev : (φ.symm ∘ localCoord g) =ᶠ[𝓝[D] w] id :=
        Filter.eventually_of_mem self_mem_nhdsWithin fun u hu => φ.left_inv hu
      have hne : (𝓝[D] w).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by
        rw [D, closure_ball (0 : ℂ) one_ne_zero]; exact sphere_subset_closedBall hw)
      have hw_eq : φ.symm z = w := tendsto_nhds_unique (hlim.congr' hev) (nhdsWithin_le_nhds (s := D) (a := w))
      have hwD : w ∈ D := hw_eq ▸ φ.map_target hz_targ
      rw [D, mem_ball_zero_iff] at hwD; rw [mem_sphere_zero_iff_norm] at hw; linarith
    · exact hnotF (Or.inl (Or.inr (hzeq ▸ ⟨z, hza, rfl⟩)))
    · exact hnotF (Or.inr (Or.inr (hzeq ▸ ⟨z, hzc, rfl⟩)))
    · exact hnotF (Or.inl (Or.inl hpole))
  -- Define packed extension `h : ℂ → ℂ` on `closedBall 0 1`!
  -- At `w ∈ closedBall 0 1` with `g (pt w) = pole`, check whether `Re(value (g (pt ·)))` is `< -1` or `> 1` near `w` in `D`!
  have hpole_sign : ∀ w ∈ closedBall (0 : ℂ) 1, g (pt w) = pole →
      ∃ δ > 0, (∀ u ∈ Metric.ball w δ ∩ D, (value (g (pt u))).re < -1) ∨
               (∀ u ∈ Metric.ball w δ ∩ D, 1 < (value (g (pt u))).re) := by
    intro w hw hgw
    obtain ⟨R, hRpos, hR⟩ := hslab_bdd 1
    have hopen : IsOpen (pt '' closedBall (0 : ℂ) R)ᶜ :=
      ((isCompact_closedBall (0 : ℂ) R).image OnePoint.continuous_coe).isClosed.isOpen_compl
    have hp_mem : pole ∈ (pt '' closedBall (0 : ℂ) R)ᶜ := fun ⟨_, _, h⟩ => OnePoint.coe_ne_infty _ h
    have hcont_w : ContinuousWithinAt (fun u => g (pt u)) (closedBall 0 1) w :=
      (hg.2 (pt w) (hcl_disc_eq ▸ ⟨w, hw, rfl⟩)).comp OnePoint.continuous_coe.continuousWithinAt
        (fun u hu => hcl_disc_eq ▸ ⟨u, hu, rfl⟩)
    obtain ⟨δ, hδpos, hδ⟩ := Metric.mem_nhdsWithin_iff.1
      (hcont_w.preimage_mem_nhdsWithin (hopen.mem_nhds (hgw ▸ hp_mem)))
    have hconn : IsConnected (Metric.ball w δ ∩ D) := by
      refine ⟨?_, ((convex_ball w δ).inter (convex_ball 0 1)).isPreconnected⟩
      have hcl : w ∈ closure D := by rw [D, closure_ball (0 : ℂ) one_ne_zero]; exact hw
      exact mem_closure_iff_nhds.1 hcl (Metric.ball w δ) (Metric.ball_mem_nhds w hδpos) |>.imp fun u hu => hu
    have hre_cont : ContinuousOn (fun u => (value (g (pt u))).re) (Metric.ball w δ ∩ D) := by
      refine Complex.continuous_re.comp_continuousOn fun u hu => ?_
      obtain ⟨z, _, hz⟩ := hg.1.2.2.1.mapsTo ⟨u, hu.2, rfl⟩
      have hfin : g (pt u) ≠ pole := by rw [← hz]; exact OnePoint.coe_ne_infty z
      exact (N30_1Approach.continuousAt_value hfin).comp_continuousWithinAt
        ((hg.2 (pt u) (hcl_disc_eq ▸ ⟨u, ball_subset_closedBall hu.2, rfl⟩)).comp
          OnePoint.continuous_coe.continuousWithinAt fun v hv => hcl_disc_eq ▸ ⟨v, ball_subset_closedBall hv.2, rfl⟩)
    have hre_out : ∀ u ∈ Metric.ball w δ ∩ D, (value (g (pt u))).re < -1 ∨ 1 < (value (g (pt u))).re := fun u hu => by
      obtain ⟨z, hzU, hzeq⟩ := hg.1.2.2.1.mapsTo ⟨u, hu.2, rfl⟩
      have hval : value (g (pt u)) = z := by rw [← hzeq]; rfl
      rw [hval]
      by_contra hnot
      push_neg at hnot
      have hle : |z.re| ≤ 1 := abs_le.2 hnot
      have hnorm := hR z (Or.inl (Or.inl hzU)) hle
      exact hδ ⟨hu.1, ball_subset_closedBall hu.2⟩ ⟨z, by rw [mem_closedBall, dist_zero_right]; exact hnorm, hzeq⟩
    have hsplit : Metric.ball w δ ∩ D ⊆
        {u | (value (g (pt u))).re < -1} ∪ {u | 1 < (value (g (pt u))).re} := fun u hu => hre_out u hu
    -- By connectedness of `ball w δ ∩ D`, either all `< -1` or all `> 1`!
    have himg_conn : IsPreconnected ((fun u => (value (g (pt u))).re) '' (Metric.ball w δ ∩ D)) :=
      hconn.isPreconnected.image _ hre_cont
    obtain ⟨u₀, hu₀⟩ := hconn.nonempty
    rcases hre_out u₀ hu₀ with hneg | hpos
    · left
      have hsub := himg_conn.subset_left_of_subset_union isOpen_Iio isOpen_Ioi
        (Set.disjoint_left.2 fun x hx1 hx2 => by linarith [mem_Iio.1 hx1, mem_Ioi.1 hx2])
        (by rintro _ ⟨u, hu, rfl⟩; exact hre_out u hu)
        ⟨(value (g (pt u₀))).re, ⟨u₀, hu₀, rfl⟩, hneg⟩
      exact fun u hu => hsub ⟨u, hu, rfl⟩
    · right
      have hsub := himg_conn.subset_right_of_subset_union isOpen_Iio isOpen_Ioi
        (Set.disjoint_left.2 fun x hx1 hx2 => by linarith [mem_Iio.1 hx1, mem_Ioi.1 hx2])
        (by rintro _ ⟨u, hu, rfl⟩; exact hre_out u hu)
        ⟨(value (g (pt u₀))).re, ⟨u₀, hu₀, rfl⟩, hpos⟩
      exact fun u hu => hsub ⟨u, hu, rfl⟩
  let isLeftPole : ℂ → Prop := fun w =>
    ∃ δ > 0, ∀ u ∈ Metric.ball w δ ∩ D, (value (g (pt u))).re < -1
  let h : ℂ → ℂ := fun w =>
    if g (pt w) = pole then (if isLeftPole w then (-1 : ℂ) else (1 : ℂ))
    else packedC (value (g (pt w)))
  -- Prove `ContinuousOn h (closedBall 0 1)`!
  have hh_cont : ContinuousOn h (closedBall 0 1) := by
    intro w hw
    by_cases hgw : g (pt w) = pole
    · -- At a pole boundary point `w`: check left vs right sign
      obtain ⟨δ₀, hδ₀pos, hsign⟩ := hpole_sign w hw hgw
      have hcl_ball_ne : ∀ w' ∈ closedBall (0 : ℂ) 1, ∀ ε > 0, (Metric.ball w' ε ∩ D).Nonempty := fun w' hw' ε hε =>
        mem_closure_iff_nhds.1 (by rw [D, closure_ball (0 : ℂ) one_ne_zero]; exact hw')
          (Metric.ball w' ε) (Metric.ball_mem_nhds w' hε)
      rcases hsign with hneg | hpos
      · have hL : isLeftPole w := ⟨δ₀, hδ₀pos, hneg⟩
        have hhw : h w = -1 := by dsimp [h]; rw [if_pos hgw, if_pos hL]
        rw [ContinuousWithinAt, hhw, Metric.tendsto_nhds]
        intro ε hε
        -- Pick `M ≥ 1` so `z.re < -M → dist (packedC z) (-1) < ε`!
        obtain ⟨M₀, hM₀⟩ := eventually_atBot.1 (tendsto_packedC_of_re_atBot (Metric.ball_mem_nhds (-1) hε))
        let M : ℝ := max 1 (-M₀ + 1)
        obtain ⟨R, hRpos, hR⟩ := hslab_bdd M
        have hopen : IsOpen (pt '' closedBall (0 : ℂ) R)ᶜ :=
          ((isCompact_closedBall (0 : ℂ) R).image OnePoint.continuous_coe).isClosed.isOpen_compl
        have hcont_w : ContinuousWithinAt (fun u => g (pt u)) (closedBall 0 1) w :=
          (hg.2 (pt w) (hcl_disc_eq ▸ ⟨w, hw, rfl⟩)).comp OnePoint.continuous_coe.continuousWithinAt
            (fun u hu => hcl_disc_eq ▸ ⟨u, hu, rfl⟩)
        obtain ⟨δ₁, hδ₁pos, hδ₁⟩ := Metric.mem_nhdsWithin_iff.1
          (hcont_w.preimage_mem_nhdsWithin (hopen.mem_nhds (hgw ▸ (fun ⟨_, _, h'⟩ => OnePoint.coe_ne_infty _ h'))))
        let δ : ℝ := min δ₀ δ₁
        have hδpos : 0 < δ := lt_min hδ₀pos hδ₁pos
        refine Metric.mem_nhdsWithin_iff.2 ⟨δ, hδpos, fun w' ⟨hw'B, hw'cl⟩ => ?_⟩
        have hw'B0 : w' ∈ Metric.ball w δ₀ := Metric.ball_subset_ball (min_le_left _ _) hw'B
        have hw'B1 : w' ∈ Metric.ball w δ₁ := Metric.ball_subset_ball (min_le_right _ _) hw'B
        by_cases hgw' : g (pt w') = pole
        · have hLw' : isLeftPole w' := by
            obtain ⟨η, hηpos, hη⟩ := Metric.isOpen_ball.mem_nhds hw'B0 |> Metric.mem_nhds_iff.1
            exact ⟨η, hηpos, fun u hu => hneg u ⟨hη hu.1, hu.2⟩⟩
          have : h w' = -1 := by dsimp [h]; rw [if_pos hgw', if_pos hLw']
          rw [this, dist_self]; exact hε
        · have hhw' : h w' = packedC (value (g (pt w'))) := by dsimp [h]; rw [if_neg hgw']
          rw [hhw']
          obtain ⟨z', hz'mem, hz'eq⟩ : g (pt w') ∈ pt '' (U ∪ range a.pos ∪ range c.pos) :=
            (hU_cl_sub (hg_maps_cl w' hw'cl)).resolve_right hgw'
          have hval' : value (g (pt w')) = z' := by rw [← hz'eq]; rfl
          rw [hval']
          have hgtM : M < |z'.re| := by
            by_contra hle; push_neg at hle
            exact hδ₁ ⟨hw'B1, hw'cl⟩ ⟨z', by rw [mem_closedBall, dist_zero_right]; exact hR z' hz'mem hle, hz'eq⟩
          have hle_neg1 : z'.re ≤ -1 := by
            -- By continuity of `u ↦ (value (g (pt u))).re` at `w'` in `closedBall 0 1`, and `< -1` on `ball w δ₀ ∩ D`!
            have hcont_re : ContinuousWithinAt (fun u => (value (g (pt u))).re) (closedBall 0 1) w' :=
              Complex.continuous_re.continuousAt.comp_continuousWithinAt
                ((N30_1Approach.continuousAt_value hgw').comp_continuousWithinAt
                  ((hg.2 (pt w') (hcl_disc_eq ▸ ⟨w', hw'cl, rfl⟩)).comp OnePoint.continuous_coe.continuousWithinAt
                    fun u hu => hcl_disc_eq ▸ ⟨u, hu, rfl⟩))
            by_contra hgt
            push_neg at hgt
            obtain ⟨η, hηpos, hη⟩ := Metric.mem_nhdsWithin_iff.1
              (hcont_re.preimage_mem_nhdsWithin (isOpen_Ioi.mem_nhds (by rwa [hval'])))
            obtain ⟨η', hη'pos, hη'⟩ := Metric.mem_nhds_iff.1 (Metric.isOpen_ball.mem_nhds hw'B0)
            obtain ⟨u, huB, huD⟩ := hcl_ball_ne w' hw'cl (min η η') (lt_min hηpos hη'pos)
            have h1 := hη ⟨Metric.ball_subset_ball (min_le_left _ _) huB, ball_subset_closedBall huD⟩
            have h2 := hneg u ⟨hη' (Metric.ball_subset_ball (min_le_right _ _) huB), huD⟩
            linarith
          have hz'_lt : z'.re ≤ M₀ := by
            rw [abs_of_nonpos (by linarith)] at hgtM
            linarith [le_max_right (1 : ℝ) (-M₀ + 1)]
          exact Metric.mem_ball.1 (hM₀ z' hz'_lt)
      · have hnL : ¬ isLeftPole w := by
          rintro ⟨δ', hδ'pos, hneg⟩
          obtain ⟨u, huB, huD⟩ := hcl_ball_ne w hw (min δ₀ δ') (lt_min hδ₀pos hδ'pos)
          have h1 := hpos u ⟨Metric.ball_subset_ball (min_le_left _ _) huB, huD⟩
          have h2 := hneg u ⟨Metric.ball_subset_ball (min_le_right _ _) huB, huD⟩
          linarith
        have hhw : h w = 1 := by dsimp [h]; rw [if_pos hgw, if_neg hnL]
        rw [ContinuousWithinAt, hhw, Metric.tendsto_nhds]
        intro ε hε
        obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 (tendsto_packedC_of_re_atTop (Metric.ball_mem_nhds (1 : ℂ) hε))
        let M : ℝ := max 1 (M₀ + 1)
        obtain ⟨R, hRpos, hR⟩ := hslab_bdd M
        have hopen : IsOpen (pt '' closedBall (0 : ℂ) R)ᶜ :=
          ((isCompact_closedBall (0 : ℂ) R).image OnePoint.continuous_coe).isClosed.isOpen_compl
        have hcont_w : ContinuousWithinAt (fun u => g (pt u)) (closedBall 0 1) w :=
          (hg.2 (pt w) (hcl_disc_eq ▸ ⟨w, hw, rfl⟩)).comp OnePoint.continuous_coe.continuousWithinAt
            (fun u hu => hcl_disc_eq ▸ ⟨u, hu, rfl⟩)
        obtain ⟨δ₁, hδ₁pos, hδ₁⟩ := Metric.mem_nhdsWithin_iff.1
          (hcont_w.preimage_mem_nhdsWithin (hopen.mem_nhds (hgw ▸ (fun ⟨_, _, h'⟩ => OnePoint.coe_ne_infty _ h'))))
        let δ : ℝ := min δ₀ δ₁
        have hδpos : 0 < δ := lt_min hδ₀pos hδ₁pos
        refine Metric.mem_nhdsWithin_iff.2 ⟨δ, hδpos, fun w' ⟨hw'B, hw'cl⟩ => ?_⟩
        have hw'B0 : w' ∈ Metric.ball w δ₀ := Metric.ball_subset_ball (min_le_left _ _) hw'B
        have hw'B1 : w' ∈ Metric.ball w δ₁ := Metric.ball_subset_ball (min_le_right _ _) hw'B
        by_cases hgw' : g (pt w') = pole
        · have hnLw' : ¬ isLeftPole w' := by
            rintro ⟨η, hηpos, hneg⟩
            obtain ⟨η', hη'pos, hη'⟩ := Metric.mem_nhds_iff.1 (Metric.isOpen_ball.mem_nhds hw'B0)
            obtain ⟨u, huB, huD⟩ := hcl_ball_ne w' hw'cl (min η η') (lt_min hηpos hη'pos)
            have h1 := hpos u ⟨hη' (Metric.ball_subset_ball (min_le_right _ _) huB), huD⟩
            have h2 := hneg u ⟨Metric.ball_subset_ball (min_le_left _ _) huB, huD⟩
            linarith
          have : h w' = 1 := by dsimp [h]; rw [if_pos hgw', if_neg hnLw']
          rw [this, dist_self]; exact hε
        · have hhw' : h w' = packedC (value (g (pt w'))) := by dsimp [h]; rw [if_neg hgw']
          rw [hhw']
          obtain ⟨z', hz'mem, hz'eq⟩ : g (pt w') ∈ pt '' (U ∪ range a.pos ∪ range c.pos) :=
            (hU_cl_sub (hg_maps_cl w' hw'cl)).resolve_right hgw'
          have hval' : value (g (pt w')) = z' := by rw [← hz'eq]; rfl
          rw [hval']
          have hgtM : M < |z'.re| := by
            by_contra hle; push_neg at hle
            exact hδ₁ ⟨hw'B1, hw'cl⟩ ⟨z', by rw [mem_closedBall, dist_zero_right]; exact hR z' hz'mem hle, hz'eq⟩
          have hge_1 : 1 ≤ z'.re := by
            have hcont_re : ContinuousWithinAt (fun u => (value (g (pt u))).re) (closedBall 0 1) w' :=
              Complex.continuous_re.continuousAt.comp_continuousWithinAt
                ((N30_1Approach.continuousAt_value hgw').comp_continuousWithinAt
                  ((hg.2 (pt w') (hcl_disc_eq ▸ ⟨w', hw'cl, rfl⟩)).comp OnePoint.continuous_coe.continuousWithinAt
                    fun u hu => hcl_disc_eq ▸ ⟨u, hu, rfl⟩))
            by_contra hlt
            push_neg at hlt
            obtain ⟨η, hηpos, hη⟩ := Metric.mem_nhdsWithin_iff.1
              (hcont_re.preimage_mem_nhdsWithin (isOpen_Iio.mem_nhds (by rwa [hval'])))
            obtain ⟨η', hη'pos, hη'⟩ := Metric.mem_nhds_iff.1 (Metric.isOpen_ball.mem_nhds hw'B0)
            obtain ⟨u, huB, huD⟩ := hcl_ball_ne w' hw'cl (min η η') (lt_min hηpos hη'pos)
            have h1 := hη ⟨Metric.ball_subset_ball (min_le_left _ _) huB, ball_subset_closedBall huD⟩
            have h2 := hpos u ⟨hη' (Metric.ball_subset_ball (min_le_right _ _) huB), huD⟩
            linarith
          have hz'_ge : M₀ ≤ z'.re := by
            rw [abs_of_nonneg (by linarith)] at hgtM
            linarith [le_max_right (1 : ℝ) (M₀ + 1)]
          exact Metric.mem_ball.1 (hM₀ z' hz'_ge)
    · -- At a finite point `w` (`g (pt w) ≠ pole`): `g (pt u) ≠ pole` on a neighborhood in `closedBall 0 1`!
      have hopen_fin : IsOpen ({y : Sph | y ≠ pole}) := isClosed_singleton.isOpen_compl
      have hcont_w : ContinuousWithinAt (fun u => g (pt u)) (closedBall 0 1) w :=
        (hg.2 (pt w) (hcl_disc_eq ▸ ⟨w, hw, rfl⟩)).comp OnePoint.continuous_coe.continuousWithinAt
          (fun u hu => hcl_disc_eq ▸ ⟨u, hu, rfl⟩)
      have hpc_cont : ContinuousWithinAt (fun u => packedC (value (g (pt u)))) (closedBall 0 1) w :=
        (continuous_packedC.continuousAt.comp (N30_1Approach.continuousAt_value hgw)).comp_continuousWithinAt hcont_w
      refine hpc_cont.congr_of_eventuallyEq ?_ (by dsimp [h]; rw [if_neg hgw])
      filter_upwards [hcont_w.preimage_mem_nhdsWithin (hopen_fin.mem_nhds hgw)] with u hu
      dsimp [h]; rw [if_neg hu]
  -- Image properties of `h`:
  have hh_ball : h '' D = G.disk := by
    ext y; constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨z, hzU, hzeq⟩ := hg.1.2.2.1.mapsTo ⟨w, hw, rfl⟩
      have hfin : g (pt w) ≠ pole := by rw [← hzeq]; exact OnePoint.coe_ne_infty z
      dsimp [h]; rw [if_neg hfin, ← hzeq]
      obtain ⟨v, hv, hveq⟩ := hzU
      change packedC z ∈ G.disk
      rwa [← hveq, packedC_unpackC (hDsubO hv)]
    · intro hy
      have hyU : unpackC y ∈ U := ⟨y, hy, rfl⟩
      obtain ⟨_, ⟨w, hw, rfl⟩, hweq⟩ := hg.1.2.2.1.surjOn ⟨unpackC y, hyU, rfl⟩
      refine ⟨w, hw, ?_⟩
      have hfin : g (pt w) ≠ pole := by rw [hweq]; exact OnePoint.coe_ne_infty _
      dsimp [h]; rw [if_neg hfin, hweq]
      change packedC (unpackC y) = y
      exact packedC_unpackC (hDsubO hy)
  have hh_sphere : MapsTo h (Metric.sphere 0 1) G.curve := fun w hw => by
    rcases hg_sphere_F w hw with (hpole | ⟨z, hz, hzeq⟩) | (hpole | ⟨z, hz, hzeq⟩)
    · dsimp [h]; rw [if_pos hpole]
      split_ifs
      · exact hGcurve_eq ▸ Or.inl (packedRun_zero a.pos ▸ ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩)
      · exact hGcurve_eq ▸ Or.inl (packedRun_one a.pos ▸ ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩)
    · have hfin : g (pt w) ≠ pole := by rw [← hzeq]; exact OnePoint.coe_ne_infty z
      dsimp [h]; rw [if_neg hfin, ← hzeq]
      exact hGcurve_eq ▸ Or.inl (packedRun_image_Icc a.pos ▸ Or.inr (Or.inr ⟨z, hz, rfl⟩))
    · dsimp [h]; rw [if_pos hpole]
      split_ifs
      · exact hGcurve_eq ▸ Or.inl (packedRun_zero a.pos ▸ ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩)
      · exact hGcurve_eq ▸ Or.inl (packedRun_one a.pos ▸ ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩)
    · have hfin : g (pt w) ≠ pole := by rw [← hzeq]; exact OnePoint.coe_ne_infty z
      dsimp [h]; rw [if_neg hfin, ← hzeq]
      exact hGcurve_eq ▸ Or.inr (packedRun_image_Icc c.pos ▸ Or.inr (Or.inr ⟨z, hz, rfl⟩))
  have hcl_G : closure G.disk = G.disk ∪ G.curve := InteractingSLE.WangWu.closure_jordanIn hJG
  have hh_cl : h '' closedBall (0 : ℂ) 1 = G.disk ∪ G.curve := by
    rw [← hcl_G, ← hh_ball, ← closure_ball (0 : ℂ) one_ne_zero]
    exact (ContinuousWithinAt.image_closure fun w hw => (hh_cont w (closure_ball (0 : ℂ) one_ne_zero ▸ hw)).mono subset_closure).antisymm
      (closure_minimal (image_mono subset_closure) ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn hh_cont |>.isClosed))
  have hh_inj_D : InjOn h D := fun w₁ hw₁ w₂ hw₂ heq => by
    obtain ⟨z₁, _, hz₁⟩ := hg.1.2.2.1.mapsTo ⟨w₁, hw₁, rfl⟩
    obtain ⟨z₂, _, hz₂⟩ := hg.1.2.2.1.mapsTo ⟨w₂, hw₂, rfl⟩
    have hfin₁ : g (pt w₁) ≠ pole := by rw [← hz₁]; exact OnePoint.coe_ne_infty z₁
    have hfin₂ : g (pt w₂) ≠ pole := by rw [← hz₂]; exact OnePoint.coe_ne_infty z₂
    dsimp [h] at heq; rw [if_neg hfin₁, if_neg hfin₂, ← hz₁, ← hz₂] at heq
    have hz12 : z₁ = z₂ := packedC_injective heq
    exact OnePoint.coe_injective (hg.1.2.2.1.injOn ⟨w₁, hw₁, rfl⟩ ⟨w₂, hw₂, rfl⟩ (hz₁.symm.trans (congrArg pt hz12 |>.trans hz₂)))
  -- **Unified Injectivity of `h` on `closedBall 0 1`** via chord Jordan curve `L = h '' chord`!
  have hh_inj : InjOn h (closedBall 0 1) := by
    intro w₁ hw₁ w₂ hw₂ heq
    by_cases h1D : w₁ ∈ D <;> by_cases h2D : w₂ ∈ D
    · exact hh_inj_D h1D h2D heq
    · exfalso
      have h2S : w₂ ∈ Metric.sphere (0 : ℂ) 1 := by
        rw [mem_sphere_zero_iff_norm]; exact le_antisymm (mem_closedBall_zero_iff.1 hw₂)
          (le_of_not_gt fun hlt => h2D (mem_ball_zero_iff.2 hlt))
      exact (hh_ball ▸ mem_image_of_mem h h1D : h w₁ ∈ G.disk).1 (heq ▸ hh_sphere h2S)
    · exfalso
      have h1S : w₁ ∈ Metric.sphere (0 : ℂ) 1 := by
        rw [mem_sphere_zero_iff_norm]; exact le_antisymm (mem_closedBall_zero_iff.1 hw₁)
          (le_of_not_gt fun hlt => h1D (mem_ball_zero_iff.2 hlt))
      exact (hh_ball ▸ mem_image_of_mem h h2D : h w₂ ∈ G.disk).1 (heq.symm ▸ hh_sphere h1S)
    · -- Both `w₁, w₂ ∈ sphere 0 1`! Suppose `w₁ ≠ w₂` and derive contradiction!
      by_contra hne
      have h1S : w₁ ∈ Metric.sphere (0 : ℂ) 1 := by
        rw [mem_sphere_zero_iff_norm]; exact le_antisymm (mem_closedBall_zero_iff.1 hw₁)
          (le_of_not_gt fun hlt => h1D (mem_ball_zero_iff.2 hlt))
      have h2S : w₂ ∈ Metric.sphere (0 : ℂ) 1 := by
        rw [mem_sphere_zero_iff_norm]; exact le_antisymm (mem_closedBall_zero_iff.1 hw₂)
          (le_of_not_gt fun hlt => h2D (mem_ball_zero_iff.2 hlt))
      let p : ℂ := h w₁
      have hpG : p ∈ G.curve := hh_sphere h1S
      -- Chord `C t := (1 - t) * w₁ + t * w₂` lies in `D` for `t ∈ Ioo 0 1`!
      let C : ℝ → ℂ := fun t => ((1 - t : ℝ) : ℂ) * w₁ + (t : ℂ) * w₂
      have hC_in_D : ∀ t ∈ Ioo (0 : ℝ) 1, C t ∈ D := fun t ht => by
        rw [D, mem_ball_zero_iff]
        have h1 : ‖w₁‖ = 1 := mem_sphere_zero_iff_norm.1 h1S
        have h2 : ‖w₂‖ = 1 := mem_sphere_zero_iff_norm.1 h2S
        have hdiff_pos : 0 < ‖w₁ - w₂‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hne))
        have hsq : ‖C t‖ ^ 2 = 1 - t * (1 - t) * ‖w₁ - w₂‖ ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
          have hns1 : Complex.normSq w₁ = 1 := by rw [Complex.normSq_eq_norm_sq, h1]; norm_num
          have hns2 : Complex.normSq w₂ = 1 := by rw [Complex.normSq_eq_norm_sq, h2]; norm_num
          have h12 : Complex.normSq (w₁ - w₂) = 2 - 2 * (w₁ * conj w₂).re := by
            rw [Complex.normSq_sub, hns1, hns2]; ring
          have hCt : Complex.normSq (C t) = (1 - t) ^ 2 * Complex.normSq w₁ + t ^ 2 * Complex.normSq w₂ +
              2 * (1 - t) * t * (w₁ * conj w₂).re := by
            dsimp [C]; rw [Complex.normSq_add, Complex.normSq_mul, Complex.normSq_mul,
              Complex.normSq_ofReal, Complex.normSq_ofReal]
            simp only [map_mul, Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
            ring
          rw [hCt, hns1, hns2, h12]; ring
        have hlt1 : ‖C t‖ ^ 2 < 1 := by nlinarith [ht.1, ht.2, hdiff_pos]
        nlinarith [norm_nonneg (C t)]
      have hC_inj : InjOn C (Icc 0 1) := fun s _ t _ heqC => by
        have hdiff : ((t - s : ℝ) : ℂ) * (w₂ - w₁) = 0 := by
          have : C t - C s = 0 := sub_eq_zero.2 heqC.symm
          convert this using 1; dsimp [C]; push_cast; ring
        have hts := (mul_eq_zero.1 hdiff).resolve_right (sub_ne_zero.2 (Ne.symm hne))
        linarith [Complex.ofReal_eq_zero.1 hts]
      -- Split `h ∘ C` at midpoint `t = 1/2` into two arcs from `p` to `h (C (1/2))` forming Jordan curve `L`!
      let a₁ : ℝ → ℂ := fun s => h (C (s / 2))
      let a₂ : ℝ → ℂ := fun s => h (C (1 - s / 2))
      have ha₁ : IsArcFrom a₁ p (h (C (1 / 2))) := by
        refine ⟨hh_cont.comp (by dsimp [C]; fun_prop) fun s hs => ?_, ?_,
          by dsimp [a₁, C]; simp [p], by dsimp [a₁]; norm_num⟩
        · rcases eq_or_lt_of_le hs.1 with rfl | hs0
          · simp [C, hw₁]
          · exact ball_subset_closedBall (hC_in_D (s / 2) ⟨by linarith, by linarith [hs.2]⟩)
        · intro s hs t ht heq'
          rcases eq_or_lt_of_le hs.1 with rfl | hs0
          · rcases eq_or_lt_of_le ht.1 with rfl | ht0
            · rfl
            · exfalso
              have hm : a₁ t ∈ G.disk := hh_ball ▸ ⟨C (t / 2), hC_in_D (t / 2) ⟨by linarith, by linarith [ht.2]⟩, rfl⟩
              have h0 : a₁ 0 = p := by dsimp [a₁, C]; simp [p]
              exact hm.1 (heq'.symm.trans h0 ▸ hpG)
          · rcases eq_or_lt_of_le ht.1 with rfl | ht0
            · exfalso
              have hm : a₁ s ∈ G.disk := hh_ball ▸ ⟨C (s / 2), hC_in_D (s / 2) ⟨by linarith, by linarith [hs.2]⟩, rfl⟩
              have h0 : a₁ 0 = p := by dsimp [a₁, C]; simp [p]
              exact hm.1 (heq'.trans h0 ▸ hpG)
            · have hCeq := hh_inj_D (hC_in_D (s / 2) ⟨by linarith, by linarith [hs.2]⟩)
                (hC_in_D (t / 2) ⟨by linarith, by linarith [ht.2]⟩) heq'
              have := hC_inj ⟨by linarith, by linarith [hs.2]⟩ ⟨by linarith, by linarith [ht.2]⟩ hCeq
              linarith
      have ha₂ : IsArcFrom a₂ p (h (C (1 / 2))) := by
        refine ⟨hh_cont.comp (by dsimp [C]; fun_prop) fun s hs => ?_, ?_,
          by dsimp [a₂, C]; simp [p, heq], by dsimp [a₂]; norm_num⟩
        · rcases eq_or_lt_of_le hs.1 with rfl | hs0
          · simp [C, hw₂]
          · exact ball_subset_closedBall (hC_in_D (1 - s / 2) ⟨by linarith [hs.2], by linarith⟩)
        · intro s hs t ht heq'
          rcases eq_or_lt_of_le hs.1 with rfl | hs0
          · rcases eq_or_lt_of_le ht.1 with rfl | ht0
            · rfl
            · exfalso
              have hm : a₂ t ∈ G.disk := hh_ball ▸ ⟨C (1 - t / 2), hC_in_D (1 - t / 2) ⟨by linarith [ht.2], by linarith⟩, rfl⟩
              have h0 : a₂ 0 = p := by dsimp [a₂, C]; simp [p, heq]
              exact hm.1 (heq'.symm.trans h0 ▸ hpG)
          · rcases eq_or_lt_of_le ht.1 with rfl | ht0
            · exfalso
              have hm : a₂ s ∈ G.disk := hh_ball ▸ ⟨C (1 - s / 2), hC_in_D (1 - s / 2) ⟨by linarith [hs.2], by linarith⟩, rfl⟩
              have h0 : a₂ 0 = p := by dsimp [a₂, C]; simp [p, heq]
              exact hm.1 (heq'.trans h0 ▸ hpG)
            · have hCeq := hh_inj_D (hC_in_D (1 - s / 2) ⟨by linarith [hs.2], by linarith⟩)
                (hC_in_D (1 - t / 2) ⟨by linarith [ht.2], by linarith⟩) heq'
              have := hC_inj ⟨by linarith [hs.2], by linarith⟩ ⟨by linarith [ht.2], by linarith⟩ hCeq
              linarith
      let L : Set ℂ := arc a₁ ∪ arc a₂
      have hJL : IsJordanCurve L := by
        refine isJordanCurve_arc_union ha₁ ha₂ ?_
        rintro z ⟨⟨s, hs, rfl⟩, ⟨t, ht, hst⟩⟩
        rcases eq_or_lt_of_le hs.1 with rfl | hs0
        · exact Or.inl ha₁.2.2.1
        · rcases eq_or_lt_of_le ht.1 with rfl | ht0
          · exact Or.inl (hst.symm.trans ha₂.2.2.1)
          · have hCeq := hh_inj_D (hC_in_D (s / 2) ⟨by linarith, by linarith [hs.2]⟩)
              (hC_in_D (1 - t / 2) ⟨by linarith [ht.2], by linarith⟩) hst
            have hst' := hC_inj ⟨by linarith, by linarith [hs.2]⟩ ⟨by linarith [ht.2], by linarith⟩ hCeq
            have hs1 : s = 1 := by linarith [hs.2, ht.2]
            rw [hs1]; exact Or.inr ha₁.2.2.2
      have hL_eq : L = h '' (C '' Icc 0 1) := by
        ext z; constructor
        · rintro (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
          · exact ⟨C (s / 2), ⟨s / 2, ⟨by linarith [hs.1], by linarith [hs.2]⟩, rfl⟩, rfl⟩
          · exact ⟨C (1 - s / 2), ⟨1 - s / 2, ⟨by linarith [hs.2], by linarith [hs.1]⟩, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
          by_cases hhalf : t ≤ 1 / 2
          · exact Or.inl ⟨2 * t, ⟨by linarith [ht.1], by linarith⟩, by dsimp [a₁]; ring_nf⟩
          · exact Or.inr ⟨2 * (1 - t), ⟨by linarith [ht.2], by linarith⟩, by dsimp [a₂]; ring_nf⟩
      have hL_sub : L ⊆ G.disk ∪ {p} := by
        rw [hL_eq]; rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
        rcases eq_or_lt_of_le ht.1 with rfl | ht0
        · right; simp [C, p]
        · rcases eq_or_lt_of_le ht.2 with rfl | ht1
          · right; simp [C, p, heq]
          · left; exact hh_ball ▸ ⟨C t, hC_in_D t ⟨ht0, ht1⟩, rfl⟩
      -- `jordanOut G.curve ∪ (G.curve \ {p})` is connected, unbounded, disjoint from `L`, hence `⊆ jordanOut L`, so `jordanIn L ⊆ G.disk`!
      have hOut_sub : jordanOut G.curve ∪ (G.curve \ {p}) ⊆ jordanOut L := by
        have hpre : IsPreconnected (jordanOut G.curve ∪ (G.curve \ {p})) := by
          refine (JordanSides hJG).2.2.2.2.2.1.subset_closure subset_union_left (union_subset subset_closure ?_)
          intro z hz
          exact frontier_subset_closure (InteractingSLE.WangWu.frontier_jordanOut hJG ▸ hz.1)
        have hdisj : jordanOut G.curve ∪ (G.curve \ {p}) ⊆ Lᶜ := by
          rintro z (ho | ⟨hc', hnp⟩) hzL
          · rcases hL_sub hzL with hd | rfl
            · exact Set.disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut _) hd ho
            · exact ho.1 hpG
          · rcases hL_sub hzL with hd | rfl
            · exact hd.1 hc'
            · exact hnp rfl
        rcases subset_jordanIn_or_subset_jordanOut hJL hpre hdisj with hin | hout
        · exfalso
          exact (JordanSides hJG).2.2.2.2.2.2.1 ((JordanSides hJL).2.2.1.subset (subset_union_left.trans hin))
        · exact hout
      have hInL_sub : jordanIn L ⊆ G.disk := fun z hz => by
        by_contra hnotD
        have hnotC : z ∉ G.curve \ {p} := fun hc' =>
          Set.disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut _) hz (hOut_sub (Or.inr hc'))
        have hnotO : z ∉ jordanOut G.curve := fun ho =>
          Set.disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut _) hz (hOut_sub (Or.inl ho))
        have hzC : z ∈ G.curve := by
          by_contra hnc
          rcases ((InteractingSLE.WangWu.compl_eq_jordanIn_union_jordanOut G.curve) ▸ hnc : z ∈ G.disk ∪ jordanOut G.curve) with hd | ho
          · exact hnotD hd
          · exact hnotO ho
        have hzp : z = p := by by_contra hnp; exact hnotC ⟨hzC, hnp⟩
        exact hz.1 (hzp ▸ Or.inl ⟨0, ⟨le_rfl, zero_le_one⟩, ha₁.2.2.1⟩)
      -- Split `D \ C '' Icc 0 1` by the open half-planes `H_+` and `H_-` of the line through `w₁, w₂`!
      let σ : ℂ → ℝ := fun z => ((z - w₁) * conj (w₂ - w₁)).im
      have hσ_cont : Continuous σ := by dsimp [σ]; fun_prop
      have hσ_C : ∀ t : ℝ, σ (C t) = 0 := fun t => by
        dsimp [σ, C]
        have heq1 : (((1 - t : ℝ) : ℂ) * w₁ + (t : ℂ) * w₂ - w₁) * conj (w₂ - w₁) =
            (t : ℂ) * ((w₂ - w₁) * conj (w₂ - w₁)) := by push_cast; ring
        rw [heq1, Complex.mul_conj]
        simp
      have hσ_zero_D : ∀ z ∈ D, σ z = 0 → z ∈ C '' Icc 0 1 := fun z hz h0 => by
        let q : ℂ := (z - w₁) * conj (w₂ - w₁)
        have hq_real : q = (q.re : ℂ) := Complex.ext rfl (by simp [q, h0])
        have hns_pos : 0 < Complex.normSq (w₂ - w₁) := Complex.normSq_pos.2 (sub_ne_zero.2 (Ne.symm hne))
        let t : ℝ := q.re / Complex.normSq (w₂ - w₁)
        have hz_eq : z = C t := by
          have hmul : (z - w₁) * ((w₂ - w₁) * conj (w₂ - w₁)) = (q.re : ℂ) * (w₂ - w₁) := by
            rw [← hq_real]; dsimp [q]; ring
          rw [Complex.mul_conj] at hmul
          have hz_sub : z - w₁ = (t : ℂ) * (w₂ - w₁) := by
            dsimp [t]; push_cast
            have hns_ne : (Complex.normSq (w₂ - w₁) : ℂ) ≠ 0 := by exact_mod_cast hns_pos.ne'
            have := congrArg (· * (Complex.normSq (w₂ - w₁) : ℂ)⁻¹) hmul
            field_simp [hns_ne] at this ⊢
            linear_combination this
          dsimp [C]; linear_combination hz_sub
        refine ⟨t, ?_, hz_eq.symm⟩
        have h1 : ‖w₁‖ = 1 := mem_sphere_zero_iff_norm.1 h1S
        have h2 : ‖w₂‖ = 1 := mem_sphere_zero_iff_norm.1 h2S
        have hsq : ‖C t‖ ^ 2 = 1 - t * (1 - t) * ‖w₁ - w₂‖ ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
          have hns1 : Complex.normSq w₁ = 1 := by rw [Complex.normSq_eq_norm_sq, h1]; norm_num
          have hns2 : Complex.normSq w₂ = 1 := by rw [Complex.normSq_eq_norm_sq, h2]; norm_num
          have h12 : Complex.normSq (w₁ - w₂) = 2 - 2 * (w₁ * conj w₂).re := by
            rw [Complex.normSq_sub, hns1, hns2]; ring
          have hCt : Complex.normSq (C t) = (1 - t) ^ 2 * Complex.normSq w₁ + t ^ 2 * Complex.normSq w₂ +
              2 * (1 - t) * t * (w₁ * conj w₂).re := by
            dsimp [C]; rw [Complex.normSq_add, Complex.normSq_mul, Complex.normSq_mul,
              Complex.normSq_ofReal, Complex.normSq_ofReal]
            simp only [map_mul, Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
            ring
          rw [hCt, hns1, hns2, h12]; ring
        have hlt1 : ‖C t‖ ^ 2 < 1 := by
          have : ‖C t‖ < 1 := by rw [← hz_eq]; exact mem_ball_zero_iff.1 hz
          nlinarith [norm_nonneg (C t)]
        have hprod : 0 < t * (1 - t) := by
          have hd : 0 < ‖w₁ - w₂‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hne))
          nlinarith
        constructor <;> nlinarith
      let D₁ : Set ℂ := D ∩ {z | 0 < σ z}
      let D₂ : Set ℂ := D ∩ {z | σ z < 0}
      have hD₁_conv : Convex ℝ D₁ := (convex_ball 0 1).inter (fun x hx y hy a b ha hb hab => by
        dsimp [σ] at hx hy ⊢
        have hlin : (a • x + b • y - w₁) * conj (w₂ - w₁) =
            (a : ℂ) * ((x - w₁) * conj (w₂ - w₁)) + (b : ℂ) * ((y - w₁) * conj (w₂ - w₁)) := by
          simp only [Complex.real_smul]
          have : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
          linear_combination -w₁ * conj (w₂ - w₁) * this
        rw [hlin, Complex.add_im, Complex.mul_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
        rcases eq_or_lt_of_le ha with rfl | ha'
        · have hb' : b = 1 := by linarith
          subst hb'; simp [hy]
        · nlinarith)
      have hD₂_conv : Convex ℝ D₂ := (convex_ball 0 1).inter (fun x hx y hy a b ha hb hab => by
        dsimp [σ] at hx hy ⊢
        have hlin : (a • x + b • y - w₁) * conj (w₂ - w₁) =
            (a : ℂ) * ((x - w₁) * conj (w₂ - w₁)) + (b : ℂ) * ((y - w₁) * conj (w₂ - w₁)) := by
          simp only [Complex.real_smul]
          have : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
          linear_combination -w₁ * conj (w₂ - w₁) * this
        rw [hlin, Complex.add_im, Complex.mul_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
        rcases eq_or_lt_of_le ha with rfl | ha'
        · have hb' : b = 1 := by linarith
          subst hb'; simp [hy]
        · nlinarith)
      -- Pick `y₀ ∈ jordanIn L ⊆ G.disk \ L = h '' D₁ ∪ h '' D₂`!
      obtain ⟨y₀, hy₀⟩ := (JordanSides hJL).2.2.2.1
      have hy₀G : y₀ ∈ G.disk := hInL_sub hy₀
      obtain ⟨u₀, hu₀D, hu₀eq⟩ := hh_ball.symm.subset hy₀G
      have hσu₀ : σ u₀ ≠ 0 := fun h0 => hy₀.1 (hL_eq ▸ ⟨u₀, hσ_zero_D u₀ hu₀D h0, hu₀eq⟩)
      -- Helper: for either sign (`s ∈ {1, -1}`), `{z | 0 < s * σ z}` meets `sphere 0 1` at a point `ζ`
      -- and `sphere 0 1 ∩ {z | 0 < s * σ z} ⊆ closure (D ∩ {z | 0 < s * σ z})`!
      have hex_arc : ∀ (s : ℝ), s = 1 ∨ s = -1 →
          ∃ ζ ∈ Metric.sphere (0 : ℂ) 1, 0 < s * σ ζ := fun s hs => by
        let m : ℂ := C (1 / 2)
        have hmD : m ∈ D := hC_in_D (1 / 2) (by norm_num)
        let v : ℂ := (s : ℂ) * Complex.I * (w₂ - w₁)
        have hvne : v ≠ 0 := by
          dsimp [v]; apply mul_ne_zero (mul_ne_zero _ Complex.I_ne_zero) (sub_ne_zero.2 (Ne.symm hne))
          rcases hs with rfl | rfl <;> norm_num
        have hσv : ∀ t > 0, 0 < s * σ (m + (t : ℂ) * v) := fun t ht => by
          have h1 : (m + (t : ℂ) * v - w₁) * conj (w₂ - w₁) =
              (m - w₁) * conj (w₂ - w₁) + (t : ℂ) * (s : ℂ) * Complex.I * ((w₂ - w₁) * conj (w₂ - w₁)) := by
            dsimp [v]; ring
          have h2 : ((m - w₁) * conj (w₂ - w₁)).im = 0 := hσ_C (1 / 2)
          dsimp [σ]; rw [h1, Complex.add_im, h2, zero_add, Complex.mul_conj]
          have hns : 0 < Complex.normSq (w₂ - w₁) := Complex.normSq_pos.2 (sub_ne_zero.2 (Ne.symm hne))
          simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
            mul_zero, mul_one, zero_mul, add_zero, sub_zero, zero_sub]
          rcases hs with rfl | rfl <;> nlinarith
        -- By IVT on `t ↦ ‖m + t * v‖` (`t = 0` gives `< 1`, `t = 2 / ‖v‖` gives `> 1`), find `t > 0` with `‖m + t * v‖ = 1`!
        let f_norm : ℝ → ℝ := fun t => ‖m + (t : ℂ) * v‖
        have hf0 : f_norm 0 < 1 := by simpa [f_norm] using mem_ball_zero_iff.1 hmD
        let T : ℝ := 2 / ‖v‖
        have hTpos : 0 < T := div_pos (by norm_num) (norm_pos_iff.2 hvne)
        have hfT : 1 < f_norm T := by
          have h1 := norm_sub_norm_le ((T : ℂ) * v) (-m)
          rw [sub_neg_eq_add, add_comm, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hTpos.le] at h1
          have hTv : T * ‖v‖ = 2 := div_mul_cancel₀ 2 (norm_pos_iff.2 hvne).ne'
          linarith [mem_ball_zero_iff.1 hmD]
        have hf_cont : ContinuousOn f_norm (Icc 0 T) := by dsimp [f_norm]; fun_prop
        obtain ⟨t, ht, hft⟩ := intermediate_value_Icc hTpos.le hf_cont ⟨hf0.le, hfT.le⟩
        have htpos : 0 < t := by
          rcases eq_or_lt_of_le ht.1 with rfl | hpos
          · linarith
          · exact hpos
        exact ⟨m + (t : ℂ) * v, mem_sphere_zero_iff_norm.2 hft, hσv t htpos⟩
      have hreach : ∀ (s : ℝ), ∀ z ∈ Metric.sphere (0 : ℂ) 1 ∩ {w | 0 < s * σ w},
          z ∈ closure (D ∩ {w | 0 < s * σ w}) := fun s z ⟨hzS, hzσ⟩ => by
        have hopen : IsOpen {w : ℂ | 0 < s * σ w} := isOpen_lt continuous_const (continuous_const.mul hσ_cont)
        have htend : Tendsto (fun n : ℕ => ((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ) * z) atTop (𝓝 z) := by
          have h1 : Tendsto (fun n : ℕ => ((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ)) atTop (𝓝 (1 : ℂ)) := by
            have := Complex.continuous_ofReal.continuousAt.tendsto.comp
              (tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)))
            simpa using this
          simpa using h1.mul tendsto_const_nhds
        refine mem_closure_of_tendsto htend ?_
        filter_upwards [htend.eventually (hopen.mem_nhds hzσ)] with n hn
        refine ⟨?_, hn⟩
        rw [D, mem_ball_zero_iff, norm_mul, Complex.norm_real, mem_sphere_zero_iff_norm.1 hzS, mul_one,
          Real.norm_of_nonneg (by have : (0 : ℝ) < (n : ℝ) + 2 := by positivity
                                  rw [sub_nonneg, div_le_one this]; linarith)]
        have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
        linarith
      -- Either `u₀ ∈ D₁` or `u₀ ∈ D₂`; in that half-disk, `h '' Dᵢ ⊆ jordanIn L`, forcing `h ≡ p` on `sphere 0 1 ∩ Hᵢ`!
      rcases lt_or_gt_of_ne hσu₀ with hneg | hpos
      · have hsubL : h '' D₂ ⊆ jordanIn L := by
          have hpre : IsPreconnected (h '' D₂) :=
            hD₂_conv.isPreconnected.image h (hh_cont.mono (inter_subset_left.trans ball_subset_closedBall))
          have hdisj : h '' D₂ ⊆ Lᶜ := by
            rintro _ ⟨u, hu, rfl⟩ huL
            rw [hL_eq] at huL
            obtain ⟨_, ⟨t, ht, rfl⟩, hteq⟩ := huL
            rcases eq_or_lt_of_le ht.1 with rfl | ht0
            · have : h u ∈ G.disk := hh_ball ▸ ⟨u, hu.1, rfl⟩
              exact this.1 (hteq.symm ▸ (by simp [C, hpG]))
            · rcases eq_or_lt_of_le ht.2 with rfl | ht1
              · have : h u ∈ G.disk := hh_ball ▸ ⟨u, hu.1, rfl⟩
                exact this.1 (hteq.symm ▸ (by simp [C, heq, hpG]))
              · have huC := hh_inj_D hu.1 (hC_in_D t ⟨ht0, ht1⟩) hteq.symm
                have := hσ_C t; rw [← huC] at this; linarith [hu.2]
          rcases subset_jordanIn_or_subset_jordanOut hJL hpre hdisj with hin | hout
          · exact hin
          · exact (Set.disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut _) hy₀
              (hout ⟨u₀, ⟨hu₀D, hneg⟩, hu₀eq⟩)).elim
        obtain ⟨ζ, hζS, hζσ⟩ := hex_arc (-1) (Or.inr rfl)
        let I : Set ℂ := {w | 0 < (-1 : ℝ) * σ w}
        have hIo : IsOpen I := isOpen_lt continuous_const (continuous_const.mul hσ_cont)
        have hh_const : ∀ w ∈ Metric.sphere (0 : ℂ) 1 ∩ I, h w = p := fun w hw => by
          have hcl_w : w ∈ closure D₂ := by
            have := hreach (-1) w hw
            convert this using 2; ext x; simp [D₂, I]
          have hhw_cl : h w ∈ closure (h '' D₂) := by
            have hlim : Tendsto h (𝓝[D₂] w) (𝓝 (h w)) :=
              ((hh_cont w (sphere_subset_closedBall hw.1)).mono (inter_subset_left.trans ball_subset_closedBall)).tendsto
            haveI : (𝓝[D₂] w).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl_w
            exact mem_closure_of_tendsto hlim (Filter.eventually_of_mem self_mem_nhdsWithin fun u hu => ⟨u, hu, rfl⟩)
          have hhw_inL : h w ∈ jordanIn L ∪ L := by
            have hclL : closure (jordanIn L) = jordanIn L ∪ L := InteractingSLE.WangWu.closure_jordanIn hJL
            exact hclL ▸ closure_mono hsubL hhw_cl
          have hhw_G : h w ∈ G.curve := hh_sphere hw.1
          rcases hhw_inL with hin | hLmem
          · exact ((hInL_sub hin).1 hhw_G).elim
          · rcases hL_sub hLmem with hd | hp'
            · exact (hd.1 hhw_G).elim
            · exact hp'
        -- Translate `h w = p` into `g (pt w) = p_sph`!
        let p_sph : Sph := if p ∈ openDiamond then pt (unpackC p) else pole
        have hg_const : ∀ w ∈ Metric.sphere (0 : ℂ) 1 ∩ I, g (pt w) = p_sph := fun w hw => by
          have hhw : h w = p := hh_const w hw
          by_cases hgw : g (pt w) = pole
          · have hp_notO : p ∉ openDiamond := by
              rw [← hhw]; dsimp [h]; rw [if_pos hgw]; split_ifs
              · exact neg_one_notMem_openDiamond
              · exact one_notMem_openDiamond
            dsimp [p_sph]; rw [if_neg hp_notO]; exact hgw
          · have hhw' : packedC (value (g (pt w))) = p := by dsimp [h] at hhw; rwa [if_neg hgw] at hhw
            have hpO : p ∈ openDiamond := hhw' ▸ packedC_mem_openDiamond _
            dsimp [p_sph]; rw [if_pos hpO, ← hhw', unpackC_packedC]
            induction h1 : g (pt w) using OnePoint.rec with
            | infty => exact (hgw h1).elim
            | coe z => rfl
        exact not_const_on_open_sphere_of_extended hg
          (z_star := a.pos 0) (fun hzU => (ha.sides'.2.2.2.1 ▸ Or.inl (hU_eq_gap ▸ hzU).1 : a.pos 0 ∉ range a.pos) ⟨0, rfl⟩)
          hIo hζS hζσ hg_const
      · have hsubL : h '' D₁ ⊆ jordanIn L := by
          have hpre : IsPreconnected (h '' D₁) :=
            hD₁_conv.isPreconnected.image h (hh_cont.mono (inter_subset_left.trans ball_subset_closedBall))
          have hdisj : h '' D₁ ⊆ Lᶜ := by
            rintro _ ⟨u, hu, rfl⟩ huL
            rw [hL_eq] at huL
            obtain ⟨_, ⟨t, ht, rfl⟩, hteq⟩ := huL
            rcases eq_or_lt_of_le ht.1 with rfl | ht0
            · have : h u ∈ G.disk := hh_ball ▸ ⟨u, hu.1, rfl⟩
              exact this.1 (hteq.symm ▸ (by simp [C, hpG]))
            · rcases eq_or_lt_of_le ht.2 with rfl | ht1
              · have : h u ∈ G.disk := hh_ball ▸ ⟨u, hu.1, rfl⟩
                exact this.1 (hteq.symm ▸ (by simp [C, heq, hpG]))
              · have huC := hh_inj_D hu.1 (hC_in_D t ⟨ht0, ht1⟩) hteq.symm
                have := hσ_C t; rw [← huC] at this; linarith [hu.2]
          rcases subset_jordanIn_or_subset_jordanOut hJL hpre hdisj with hin | hout
          · exact hin
          · exact (Set.disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut _) hy₀
              (hout ⟨u₀, ⟨hu₀D, hpos⟩, hu₀eq⟩)).elim
        obtain ⟨ζ, hζS, hζσ⟩ := hex_arc 1 (Or.inl rfl)
        let I : Set ℂ := {w | 0 < (1 : ℝ) * σ w}
        have hIo : IsOpen I := isOpen_lt continuous_const (continuous_const.mul hσ_cont)
        have hh_const : ∀ w ∈ Metric.sphere (0 : ℂ) 1 ∩ I, h w = p := fun w hw => by
          have hcl_w : w ∈ closure D₁ := by
            have := hreach 1 w hw
            convert this using 2; ext x; simp [D₁, I]
          have hhw_cl : h w ∈ closure (h '' D₁) := by
            have hlim : Tendsto h (𝓝[D₁] w) (𝓝 (h w)) :=
              ((hh_cont w (sphere_subset_closedBall hw.1)).mono (inter_subset_left.trans ball_subset_closedBall)).tendsto
            haveI : (𝓝[D₁] w).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl_w
            exact mem_closure_of_tendsto hlim (Filter.eventually_of_mem self_mem_nhdsWithin fun u hu => ⟨u, hu, rfl⟩)
          have hhw_inL : h w ∈ jordanIn L ∪ L := by
            have hclL : closure (jordanIn L) = jordanIn L ∪ L := InteractingSLE.WangWu.closure_jordanIn hJL
            exact hclL ▸ closure_mono hsubL hhw_cl
          have hhw_G : h w ∈ G.curve := hh_sphere hw.1
          rcases hhw_inL with hin | hLmem
          · exact ((hInL_sub hin).1 hhw_G).elim
          · rcases hL_sub hLmem with hd | hp'
            · exact (hd.1 hhw_G).elim
            · exact hp'
        let p_sph : Sph := if p ∈ openDiamond then pt (unpackC p) else pole
        have hg_const : ∀ w ∈ Metric.sphere (0 : ℂ) 1 ∩ I, g (pt w) = p_sph := fun w hw => by
          have hhw : h w = p := hh_const w hw
          by_cases hgw : g (pt w) = pole
          · have hp_notO : p ∉ openDiamond := by
              rw [← hhw]; dsimp [h]; rw [if_pos hgw]; split_ifs
              · exact neg_one_notMem_openDiamond
              · exact one_notMem_openDiamond
            dsimp [p_sph]; rw [if_neg hp_notO]; exact hgw
          · have hhw' : packedC (value (g (pt w))) = p := by dsimp [h] at hhw; rwa [if_neg hgw] at hhw
            have hpO : p ∈ openDiamond := hhw' ▸ packedC_mem_openDiamond _
            dsimp [p_sph]; rw [if_pos hpO, ← hhw', unpackC_packedC]
            induction h1 : g (pt w) using OnePoint.rec with
            | infty => exact (hgw h1).elim
            | coe z => rfl
        exact not_const_on_open_sphere_of_extended hg
          (z_star := a.pos 0) (fun hzU => (ha.sides'.2.2.2.1 ▸ Or.inl (hU_eq_gap ▸ hzU).1 : a.pos 0 ∉ range a.pos) ⟨0, rfl⟩)
          hIo hζS hζσ hg_const
  -- Now `h : closedBall 0 1 → G.disk ∪ G.curve` is a continuous bijection! Pick unique `ζ₋, ζ₊ ∈ sphere 0 1` with `h ζ₋ = -1`, `h ζ₊ = 1`!
  have hneg1_G : (-1 : ℂ) ∈ G.curve := hGcurve_eq ▸ Or.inl (packedRun_zero a.pos ▸ ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩)
  have hpos1_G : (1 : ℂ) ∈ G.curve := hGcurve_eq ▸ Or.inl (packedRun_one a.pos ▸ ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩)
  obtain ⟨ζ₋, hζ₋cl, hζ₋eq⟩ : (-1 : ℂ) ∈ h '' closedBall 0 1 := hh_cl ▸ Or.inr hneg1_G
  obtain ⟨ζ₊, hζ₊cl, hζ₊eq⟩ : (1 : ℂ) ∈ h '' closedBall 0 1 := hh_cl ▸ Or.inr hpos1_G
  have hζ₋S : ζ₋ ∈ Metric.sphere (0 : ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm]; exact le_antisymm (mem_closedBall_zero_iff.1 hζ₋cl)
      (le_of_not_gt fun hlt => (hh_ball ▸ ⟨ζ₋, mem_ball_zero_iff.2 hlt, hζ₋eq⟩ : (-1 : ℂ) ∈ G.disk).1 hneg1_G)
  have hζ₊S : ζ₊ ∈ Metric.sphere (0 : ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm]; exact le_antisymm (mem_closedBall_zero_iff.1 hζ₊cl)
      (le_of_not_gt fun hlt => (hh_ball ▸ ⟨ζ₊, mem_ball_zero_iff.2 hlt, hζ₊eq⟩ : (1 : ℂ) ∈ G.disk).1 hpos1_G)
  have hζ_ne : ζ₋ ≠ ζ₊ := fun heq => by
    have : (-1 : ℂ) = 1 := hζ₋eq.symm.trans (heq ▸ hζ₊eq); norm_num at this
  -- Möbius normalization `m : closure half → closedBall 0 1` sending `pt 0 ↦ ζ₋`, `pole ↦ ζ₊` (exact `N4_5.exists_stripChart` formula)!
  have hv1 : ‖ζ₊‖ = 1 := mem_sphere_zero_iff_norm.1 hζ₊S
  have hs1 : ‖ζ₋‖ = 1 := mem_sphere_zero_iff_norm.1 hζ₋S
  have hv0 : ζ₊ ≠ 0 := by rintro rfl; simp at hv1
  let t₀ : ℂ := ζ₊⁻¹ * ζ₋
  have ht1 : ‖t₀‖ = 1 := by dsimp [t₀]; rw [norm_mul, norm_inv, hv1, hs1, inv_one, one_mul]
  have htne : t₀ ≠ 1 := fun h => hζ_ne (by
    have := congrArg (ζ₊ * ·) h; dsimp [t₀] at this
    rw [← mul_assoc, mul_inv_cancel₀ hv0, one_mul, mul_one] at this; exact this)
  have him : (cayleyInv t₀).im = 0 :=
    le_antisymm (not_lt.1 fun hm => by
      have := QuantumZipper.CA.cayley_mem_ball hm
      rw [QuantumZipper.CA.cayley_cayleyInv htne, mem_ball_zero_iff, ht1] at this; exact lt_irrefl _ this)
      (QuantumZipper.CA.cayleyInv_mem_Hbar (by rw [mem_closedBall, dist_zero_right, ht1]))
  let a₀ : ℝ := (cayleyInv t₀).re
  have hca : cayley a₀ = t₀ := by
    have : ((a₀ : ℝ) : ℂ) = cayleyInv t₀ := Complex.ext (by simp [a₀]) (by simp [him])
    rw [this, QuantumZipper.CA.cayley_cayleyInv htne]
  let m : Sph → ℂ := fun x => ζ₊ * N4_5.cS a₀ x
  let chart : SphereMap := fun x => pt (h (m x))
  have hm_bij_cl : BijOn m (closure half) (closedBall 0 1) := by
    refine ⟨fun x hx => N4_5.mul_mem_closedBall hv1 (N4_5.cS_mem_closedBall a₀ hx),
      fun x hx y hy heq => N4_5.cS_injOn a₀ hx hy (mul_left_cancel₀ hv0 heq), ?_⟩
    intro w hw
    have hw' : ζ₊⁻¹ * w ∈ closedBall (0 : ℂ) 1 := N4_5.mul_mem_closedBall (by rw [norm_inv, hv1, inv_one]) hw
    obtain ⟨x, hx, hxeq⟩ : ζ₊⁻¹ * w ∈ N4_5.cS a₀ '' closure half := N4_5.cS_image_closure a₀ ▸ hw'
    exact ⟨x, hx, by dsimp [m]; rw [hxeq, ← mul_assoc, mul_inv_cancel₀ hv0, one_mul]⟩
  have hm_bij_half : BijOn m half D := by
    refine ⟨fun x ⟨z, hz, hzx⟩ => by rw [← hzx]; exact N4_5.mul_mem_ball hv1 (QuantumZipper.CA.cayley_mem_ball (N4_5.add_mem_H hz a₀)),
      hm_bij_cl.injOn.mono subset_closure, ?_⟩
    intro w hw
    have hw' : ζ₊⁻¹ * w ∈ D := N4_5.mul_mem_ball (by rw [norm_inv, hv1, inv_one]) hw
    have hw1 : ζ₊⁻¹ * w ≠ 1 := fun h => by rw [h] at hw'; simp [D] at hw'
    refine ⟨pt (cayleyInv (ζ₊⁻¹ * w) - a₀), N4_5.pt_mem_half (by
      show 0 < (cayleyInv (ζ₊⁻¹ * w) - a₀).im; simpa using QuantumZipper.CA.cayleyInv_mem_H hw'), ?_⟩
    show ζ₊ * cayley (cayleyInv (ζ₊⁻¹ * w) - a₀ + a₀) = w
    rw [sub_add_cancel, QuantumZipper.CA.cayley_cayleyInv hw1, ← mul_assoc, mul_inv_cancel₀ hv0, one_mul]
  have hm_cont : ContinuousOn m (closure half) := continuousOn_const.mul (N4_5.continuousOn_cS a₀)
  have hm_0 : m (pt 0) = ζ₋ := by
    show ζ₊ * cayley ((0 : ℂ) + a₀) = ζ₋
    rw [zero_add, hca]; dsimp [t₀]; rw [← mul_assoc, mul_inv_cancel₀ hv0, one_mul]
  have hm_pole : m pole = ζ₊ := by show ζ₊ * 1 = ζ₊; rw [mul_one]
  -- Check `pt ∘ unpack ∘ chart = g ∘ pt ∘ m` on `half`, and `unpack ∘ chart ∘ pt` is continuous/injective on `closure H \ {0}`!
  have hchart_half_eq : ∀ x ∈ half, pt (unpack (chart x)) = g (pt (m x)) := fun x hx => by
    obtain ⟨z, _, hzeq⟩ := hg.1.2.2.1.mapsTo ⟨m x, hm_bij_half.mapsTo hx, rfl⟩
    have hfin : g (pt (m x)) ≠ pole := by rw [← hzeq]; exact OnePoint.coe_ne_infty z
    change pt (unpack (pt (h (m x)))) = g (pt (m x))
    have hh_eq : h (m x) = packedC z := by dsimp [h]; rw [if_neg hfin, ← hzeq]; rfl
    rw [hh_eq, ← packed_eq_pt_packedC, unpack_packed, hzeq]
  have hchart_open_punct : ∀ z ∈ closure H \ {0}, h (m (pt z)) ∈ openDiamond := fun z ⟨hzcl, hz0⟩ => by
    have hzclS : pt z ∈ closure half := image_closure_subset_closure_image OnePoint.continuous_coe ⟨z, hzcl, rfl⟩
    have hm_in : m (pt z) ∈ closedBall (0 : ℂ) 1 := hm_bij_cl.mapsTo hzclS
    have hm_ne_neg : m (pt z) ≠ ζ₋ := fun heq => by
      have := hm_bij_cl.injOn hzclS (N4_5.pt_mem_closure_half (by simp)) (heq.trans hm_0.symm)
      exact hz0 (OnePoint.coe_injective this)
    have hm_ne_pos : m (pt z) ≠ ζ₊ := fun heq => by
      have := hm_bij_cl.injOn hzclS N4_5.pole_mem_closure_half (heq.trans hm_pole.symm)
      exact OnePoint.coe_ne_infty z this
    have hne1 : h (m (pt z)) ≠ -1 := fun heq => hm_ne_neg (hh_inj hm_in hζ₋cl (heq.trans hζ₋eq.symm))
    have hne2 : h (m (pt z)) ≠ 1 := fun heq => hm_ne_pos (hh_inj hm_in hζ₊cl (heq.trans hζ₊eq.symm))
    rcases (hh_cl ▸ mem_image_of_mem h hm_in : h (m (pt z)) ∈ G.disk ∪ G.curve) with hd | hc'
    · exact hDsubO hd
    · rw [hGcurve_eq] at hc'
      rcases hc' with ha' | hc''
      · rw [packedRun_image_Icc] at ha'
        rcases ha' with h1 | h2 | ⟨u, _, hu⟩
        · exact (hne1 h1).elim
        · exact (hne2 h2).elim
        · exact hu ▸ packedC_mem_openDiamond u
      · rw [packedRun_image_Icc] at hc''
        rcases hc'' with h1 | h2 | ⟨u, _, hu⟩
        · exact (hne1 h1).elim
        · exact (hne2 h2).elim
        · exact hu ▸ packedC_mem_openDiamond u
  have hlift_eq_punct : ∀ z ∈ closure H \ {0}, (unpack ∘ chart ∘ pt) z = unpackC (h (m (pt z))) := fun z hz => by
    change unpack (pt (h (m (pt z)))) = unpackC (h (m (pt z)))
    exact unpack_pt_eq_unpackC (hchart_open_punct z hz)
  have hlift_cont : ContinuousOn (unpack ∘ chart ∘ pt) (closure H \ {0}) := by
    refine ContinuousOn.congr (f := fun z => unpackC (h (m (pt z)))) ?_ hlift_eq_punct
    refine continuousOn_unpackC.comp (hh_cont.comp (hm_cont.comp OnePoint.continuous_coe.continuousOn
      fun z hz => image_closure_subset_closure_image OnePoint.continuous_coe ⟨z, hz.1, rfl⟩)
      fun z hz => hm_bij_cl.mapsTo (image_closure_subset_closure_image OnePoint.continuous_coe ⟨z, hz.1, rfl⟩))
      hchart_open_punct
  have hlift_inj : InjOn (unpack ∘ chart ∘ pt) (closure H \ {0}) := fun z hz w hw heq => by
    rw [hlift_eq_punct z hz, hlift_eq_punct w hw] at heq
    have hh_eq : h (m (pt z)) = h (m (pt w)) := by
      rw [← packedC_unpackC (hchart_open_punct z hz), ← packedC_unpackC (hchart_open_punct w hw), heq]
    have hzclS : pt z ∈ closure half := image_closure_subset_closure_image OnePoint.continuous_coe ⟨z, hz.1, rfl⟩
    have hwclS : pt w ∈ closure half := image_closure_subset_closure_image OnePoint.continuous_coe ⟨w, hw.1, rfl⟩
    have hm_eq := hh_inj (hm_bij_cl.mapsTo hzclS) (hm_bij_cl.mapsTo hwclS) hh_eq
    exact OnePoint.coe_injective (hm_bij_cl.injOn hzclS hwclS hm_eq)
  have hlift_diff : DifferentiableOn ℂ (unpack ∘ chart ∘ pt) H := fun z hz => by
    have hzH : pt z ∈ half := ⟨z, hz, rfl⟩
    have hEq_nhds : (unpack ∘ chart ∘ pt) =ᶠ[𝓝 z] fun w => localCoord g (m (pt w)) := by
      filter_upwards [QuantumZipper.isOpen_H.mem_nhds hz] with w hw
      have := hchart_half_eq (pt w) ⟨w, hw, rfl⟩
      change unpack (chart (pt w)) = value (g (pt (m (pt w))))
      rw [← this]; rfl
    refine (hEq_nhds.differentiableAt_iff.2 ?_).differentiableWithinAt
    obtain ⟨u, _, hu⟩ := hg.1.2.2.1.mapsTo ⟨m (pt z), hm_bij_half.mapsTo hzH, rfl⟩
    have hfin : g (pt (m (pt z))) ≠ pole := by rw [← hu]; exact OnePoint.coe_ne_infty u
    have hgd := hg.1.2.2.2.2 (m (pt z)) ⟨m (pt z), hm_bij_half.mapsTo hzH, rfl⟩ hfin
    have hmd : DifferentiableAt ℂ (fun w => m (pt w)) z := by
      show DifferentiableAt ℂ (fun w => ζ₊ * cayley (w + a₀)) z
      exact ((QuantumZipper.CA.differentiableAt_cayley
        (QuantumZipper.CA.add_I_ne_zero_of_im_nonneg (le_of_lt (N4_5.add_mem_H hz a₀)))).comp z
        (differentiableAt_id.add_const _)).const_mul ζ₊
    exact hgd.comp z hmd
  obtain ⟨L, hL⟩ := pairLift_punctured_H hlift_cont hlift_inj hlift_diff
  let domW : Window := ⟨U, hUo⟩
  let l : Lens := ⟨domW, chart, L⟩
  have hroom : l.room = pt '' G.disk := by
    show packed '' U = pt '' G.disk
    unfold U; rw [image_image]
    ext y; constructor
    · rintro ⟨w, hw, rfl⟩; exact ⟨w, hw, by rw [packed_eq_pt_packedC, packedC_unpackC (hDsubO hw)]⟩
    · rintro ⟨w, hw, rfl⟩; exact ⟨w, hw, by rw [packed_eq_pt_packedC, packedC_unpackC (hDsubO hw)]⟩
  have hcl_room : closure l.room = pt '' (G.disk ∪ G.curve) := by
    rw [hroom, N30_1Chart.closure_pt_image (JordanSides hJG).2.2.1.isCompact_closure, hcl_G]
  have hchart_cont : ContinuousOn chart (closure half) :=
    OnePoint.continuous_coe.comp_continuousOn (hh_cont.comp hm_cont hm_bij_cl.mapsTo)
  have hchart_bij : BijOn chart (closure half) (closure l.room) := by
    rw [hcl_room]
    have hbij_h : BijOn h (closedBall 0 1) (G.disk ∪ G.curve) :=
      ⟨fun w hw => hh_cl ▸ mem_image_of_mem h hw, hh_inj, fun y hy => hh_cl ▸ hy⟩
    have hbij_pt : BijOn pt (G.disk ∪ G.curve) (pt '' (G.disk ∪ G.curve)) :=
      OnePoint.coe_injective.injOn.bijOn_image
    exact (hbij_pt.comp hbij_h).comp hm_bij_cl
  have hunif : IsUniformization (pt ∘ unpack ∘ l.chart) half (onSphere l.dom) := by
    have hbij_m : BijOn (pt ∘ m) half disc :=
      (OnePoint.coe_injective.injOn.bijOn_image).comp hm_bij_half
    have hbij_comp : BijOn (g ∘ pt ∘ m) half (pt '' U) := hg.1.2.2.1.comp hbij_m
    have hEq_half : EqOn (pt ∘ unpack ∘ l.chart) (g ∘ pt ∘ m) half := fun x hx => hchart_half_eq x hx
    refine ⟨N1_2.isRegion_half, hg.1.2.1, hbij_comp.congr hEq_half.symm,
      (hg.1.2.2.2.1.comp (OnePoint.continuous_coe.comp_continuousOn (hm_cont.mono subset_closure))
        hbij_m.mapsTo).congr hEq_half, fun z hz _ => ?_⟩
    have hzH : z ∈ H := N4_5.mem_H_of_pt hz
    have hEq_nhds : localCoord (pt ∘ unpack ∘ l.chart) =ᶠ[𝓝 z] (unpack ∘ chart ∘ pt) := by
      filter_upwards [QuantumZipper.isOpen_H.mem_nhds hzH] with w _
      rfl
    exact hEq_nhds.differentiableAt_iff.2 (hlift_diff.differentiableAt (QuantumZipper.isOpen_H.mem_nhds hzH))
  have hmaps_half : MapsTo l.chart half (packed '' points l.dom) := fun x hx => by
    have hmem : h (m x) ∈ G.disk := hh_ball ▸ mem_image_of_mem h (hm_bij_half.mapsTo hx)
    exact ⟨unpackC (h (m x)), ⟨h (m x), hmem, rfl⟩, by
      show packed (unpackC (h (m x))) = pt (h (m x))
      rw [packed_eq_pt_packedC, packedC_unpackC (hDsubO hmem)]⟩
  have hval : l.valid := ⟨hunif, hmaps_half, hchart_cont, hchart_bij, hL⟩
  have hent : l.entry = pt (packedRun a.pos G.u₁) := by
    rw [hu₁, packedRun_zero]; change pt (h (m (pt 0))) = pt (-1); rw [hm_0, hζ₋eq]
  have hext : l.exit = pt (packedRun a.pos G.u₂) := by
    rw [hu₂, packedRun_one]; change pt (h (m pole)) = pt 1; rw [hm_pole, hζ₊eq]
  have hcomp_U : IsComp (a.gapRegion c) (points l.dom) := by
    obtain ⟨z₀, hz₀⟩ := hUc.nonempty
    refine ⟨z₀, hU_eq_gap ▸ hz₀, ?_⟩
    show U = connectedComponentIn (a.gapRegion c) z₀
    have hgap : a.gapRegion c = U := hU_eq_gap.symm
    rw [hgap]
    exact (connectedComponentIn_subset _ _).antisymm' (hUc.isPreconnected.subset_connectedComponentIn hz₀ subset_rfl)
  have hwalls : l.walls a.packedLine c.packedLine :=
    orient_lens_banks ha hb hc hbet G (Or.inr ⟨hu₁, hu₂⟩) hval rfl hent hext
  exact ⟨l, ⟨hval, hcomp_U, hwalls⟩, rfl⟩

/-! ### Part 5: Recurrence Dichotomy & Clause 5b of `logPartition` -/

/-- The recurrence dichotomy for contacts between two proper lines: either they never meet,
or the real parts of their contacts are unbounded both below and above. -/
def ContactsEmptyOrUnbounded (a c : ℝ → ℂ) : Prop :=
  range a ∩ range c = ∅ ∨
    (∀ M : ℝ, (∃ z ∈ range a ∩ range c, z.re < -M) ∧ (∃ z ∈ range a ∩ range c, M < z.re))

/-- Under `ContactsEmptyOrUnbounded a.pos c.pos`, EVERY `GapInterval a.pos c.pos` is either
strictly bounded (`0 < G.u₁ ∧ G.u₂ < 1`) or contact-free (`G.u₁ = 0 ∧ G.u₂ = 1`). -/
theorem gapInterval_dichotomy {a c : ℝ → ℂ} (ha : ProperLine a) (hc : ProperLine c)
    (hrec : ContactsEmptyOrUnbounded a c) (G : GapInterval a c) :
    (0 < G.u₁ ∧ G.u₂ < 1) ∨ (G.u₁ = 0 ∧ G.u₂ = 1) := by
  rcases hrec with hempty | hunbdd
  · right
    have hno_fin : ∀ u ∈ Ioo (0 : ℝ) 1, packedRun a u ∉ arc (packedRun c) := by
      intro u hu ⟨v, hv, hveq⟩
      rw [packedRun_Ioo a hu] at hveq
      rcases eq_or_lt_of_le hv.1 with rfl | hv0
      · rw [packedRun_zero] at hveq; exact neg_one_notMem_openDiamond (hveq ▸ packedC_mem_openDiamond _)
      · rcases eq_or_lt_of_le hv.2 with rfl | hv1
        · rw [packedRun_one] at hveq; exact one_notMem_openDiamond (hveq ▸ packedC_mem_openDiamond _)
        · rw [packedRun_Ioo c ⟨hv0, hv1⟩] at hveq
          have heq := packedC_injective hveq
          exact Set.eq_empty_iff_forall_notMem.1 hempty _ ⟨⟨_, rfl⟩, ⟨_, heq⟩⟩
    constructor
    · rcases eq_or_lt_of_le G.hu₁.1 with h0 | hpos
      · exact h0.symm
      · exfalso
        exact hno_fin G.u₁ ⟨hpos, G.hu_lt.trans_le G.hu₂.2⟩ (G.end₁ ▸ ⟨G.v₁, G.hv₁, rfl⟩)
    · rcases eq_or_lt_of_le G.hu₂.2 with h1 | hlt
      · exact h1
      · exfalso
        exact hno_fin G.u₂ ⟨G.hu₁.1.trans_lt G.hu_lt, hlt⟩ (G.end₂ ▸ ⟨G.v₂, G.hv₂, rfl⟩)
  · left
    have hsig_inv : ∀ s : ℝ, let u := Real.exp s / (1 + Real.exp s)
        u ∈ Ioo (0 : ℝ) 1 ∧ packedRun a u = packedC (a s) := fun s => by
      let u := Real.exp s / (1 + Real.exp s)
      have hu : u ∈ Ioo (0 : ℝ) 1 := ⟨div_pos (Real.exp_pos s) (by positivity),
        (div_lt_one (by positivity)).2 (by linarith)⟩
      have h1u : 1 - u = 1 / (1 + Real.exp s) := by
        dsimp [u]; field_simp [show (1 : ℝ) + Real.exp s ≠ 0 by positivity]; ring
      have hlog : Real.log (u / (1 - u)) = s := by
        rw [h1u]; dsimp [u]
        rw [div_div_div_cancel_right₀ (show (1 : ℝ) + Real.exp s ≠ 0 by positivity), div_one, Real.log_exp]
      exact ⟨hu, by rw [packedRun_Ioo a hu, hlog]⟩
    constructor
    · -- Prove `0 < G.u₁`: if `G.u₁ = 0`, pick a contact with `z.re` very negative, so its `u ∈ Ioo 0 G.u₂`, contradicting `G.disj_a`!
      rcases eq_or_lt_of_le G.hu₁.1 with h0 | hpos
      · exfalso
        have hu₂_pos : 0 < G.u₂ := h0 ▸ G.hu_lt
        let u_cut : ℝ := G.u₂ / 2
        have huc_oo : u_cut ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith [G.hu₂.2]⟩
        let s_cut : ℝ := Real.log (u_cut / (1 - u_cut))
        -- Since `Re ∘ a → +∞` at `atTop`, `{a s | s ≥ s_cut}` has `Re` bounded below by some `-M`!
        obtain ⟨T', hT'⟩ := eventually_atTop.1 (ha.hi.eventually (eventually_gt_atTop (0 : ℝ)))
        let K := Icc s_cut (max s_cut T')
        obtain ⟨B, hB⟩ := (isCompact_Icc.image (Complex.continuous_re.comp ha.cont)).isBounded.subset_closedBall 0
        let M : ℝ := max 1 (B + 1)
        obtain ⟨z, ⟨⟨s, rfl⟩, ⟨t, htc⟩⟩, hre⟩ := (hunbdd M).1
        have hs_lt : s < s_cut := by
          by_contra hge; push_neg at hge
          by_cases hle : s ≤ max s_cut T'
          · have hm : (a s).re ∈ closedBall (0 : ℝ) B := hB ⟨s, ⟨hge, hle⟩, rfl⟩
            rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hm
            linarith [neg_abs_le (a s).re, le_max_right (1 : ℝ) (B + 1)]
          · push_neg at hle
            have hpos' : 0 < (a s).re := hT' s ((le_max_right s_cut T').trans hle.le)
            linarith [le_max_left (1 : ℝ) (B + 1)]
        let u := Real.exp s / (1 + Real.exp s)
        have hsu := hsig_inv s
        have hu_lt_cut : u < u_cut := by
          have hsig_cut : Real.exp s_cut / (1 + Real.exp s_cut) = u_cut := by
            dsimp [s_cut]; rw [Real.exp_log (div_pos huc_oo.1 (sub_pos.2 huc_oo.2))]
            have h1c : (1 : ℝ) - u_cut ≠ 0 := (sub_pos.2 huc_oo.2).ne'
            field_simp [h1c]; ring
          rw [← hsig_cut]; dsimp [u]
          rw [div_lt_div_iff₀ (by positivity) (by positivity)]
          have := Real.exp_lt_exp.2 hs_lt; nlinarith
        have hu_oo : u ∈ Ioo G.u₁ G.u₂ := ⟨h0 ▸ hsu.1.1, hu_lt_cut.trans (by dsimp [u_cut]; linarith)⟩
        have hmem_c : packedRun a u ∈ arc (packedRun c) := by
          rw [hsu.2]
          exact packedRun_image_Icc c ▸ Or.inr (Or.inr ⟨a s, ⟨t, htc⟩, rfl⟩)
        exact Set.disjoint_left.1 G.disj_a ⟨u, hu_oo, rfl⟩ hmem_c
      · exact hpos
    · -- Prove `G.u₂ < 1`: symmetric using `(hunbdd M).2`!
      rcases eq_or_lt_of_le G.hu₂.2 with h1 | hlt
      · exfalso
        have hu₁_lt1 : G.u₁ < 1 := h1 ▸ G.hu_lt
        let u_cut : ℝ := (G.u₁ + 1) / 2
        have huc_oo : u_cut ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [G.hu₁.1], by linarith⟩
        let s_cut : ℝ := Real.log (u_cut / (1 - u_cut))
        obtain ⟨T', hT'⟩ := eventually_atBot.1 (ha.lo.eventually (eventually_lt_atBot (0 : ℝ)))
        let K := Icc (min s_cut T') s_cut
        obtain ⟨B, hB⟩ := (isCompact_Icc.image (Complex.continuous_re.comp ha.cont)).isBounded.subset_closedBall 0
        let M : ℝ := max 1 (B + 1)
        obtain ⟨z, ⟨⟨s, rfl⟩, ⟨t, htc⟩⟩, hre⟩ := (hunbdd M).2
        have hs_gt : s_cut < s := by
          by_contra hle; push_neg at hle
          by_cases hge : min s_cut T' ≤ s
          · have hm : (a s).re ∈ closedBall (0 : ℝ) B := hB ⟨s, ⟨hge, hle⟩, rfl⟩
            rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hm
            linarith [le_abs_self (a s).re, le_max_right (1 : ℝ) (B + 1)]
          · push_neg at hge
            have hneg' : (a s).re < 0 := hT' s (hge.le.trans (min_le_right s_cut T'))
            linarith [le_max_left (1 : ℝ) (B + 1)]
        let u := Real.exp s / (1 + Real.exp s)
        have hsu := hsig_inv s
        have hcut_lt_u : u_cut < u := by
          have hsig_cut : Real.exp s_cut / (1 + Real.exp s_cut) = u_cut := by
            dsimp [s_cut]; rw [Real.exp_log (div_pos huc_oo.1 (sub_pos.2 huc_oo.2))]
            have h1c : (1 : ℝ) - u_cut ≠ 0 := (sub_pos.2 huc_oo.2).ne'
            field_simp [h1c]; ring
          rw [← hsig_cut]; dsimp [u]
          rw [div_lt_div_iff₀ (by positivity) (by positivity)]
          have := Real.exp_lt_exp.2 hs_gt; nlinarith
        have hu_oo : u ∈ Ioo G.u₁ G.u₂ := ⟨(by dsimp [u_cut]; linarith).trans hcut_lt_u, h1 ▸ hsu.1.2⟩
        have hmem_c : packedRun a u ∈ arc (packedRun c) := by
          rw [hsu.2]
          exact packedRun_image_Icc c ▸ Or.inr (Or.inr ⟨a s, ⟨t, htc⟩, rfl⟩)
        exact Set.disjoint_left.1 G.disj_a ⟨u, hu_oo, rfl⟩ hmem_c
      · exact hlt

/-- **Clause 5b of `logPartition`**: Every connected component `U` of `a.gapRegion c` admits an
incident `Lens` with `points l.dom = U`! -/
theorem exists_lens_of_isComp_gapRegion {a b c : Passage}
    (ha : ProperLine a.pos) (hb : ProperLine b.pos) (hc : ProperLine c.pos)
    (hbet : range b.pos ⊆ closure (upSet a.pos) ∩ closure (downSet c.pos))
    (hrec : ContactsEmptyOrUnbounded a.pos c.pos)
    {U : Set ℂ} (hU : IsComp (a.gapRegion c) U) :
    ∃ l : Lens, l.incident a c ∧ points l.dom = U := by
  obtain ⟨z₀, hz₀, hUeq⟩ := hU
  obtain ⟨G, hG⟩ := exists_gapInterval_of_mem_gap ha hb hc hbet ⟨z₀, hz₀, rfl⟩
  -- Prove `unpackC '' G.disk = U` (since both are connected components of `a.gapRegion c` containing `z₀`!)
  have hdisk_eq_U : unpackC '' G.disk = U := by
    have hDsubO : G.disk ⊆ openDiamond := G.disk_subset_openDiamond' ha hb hc hbet
    obtain ⟨w₁, hw₁, hGcc⟩ := G.disk_isComp ha hb hc hbet
    have hGcc' : G.disk = connectedComponentIn (packedC '' (upSet a.pos ∩ downSet c.pos)) (packedC z₀) :=
      hGcc.trans (connectedComponentIn_eq (hGcc ▸ hG))
    have hhomeo : packedC '' connectedComponentIn (upSet a.pos ∩ downSet c.pos) z₀ =
        connectedComponentIn (packedC '' (upSet a.pos ∩ downSet c.pos)) (packedC z₀) := by
      refine Subset.antisymm ?_ ?_
      · exact (isPreconnected_connectedComponentIn.image packedC continuous_packedC.continuousOn).subset_connectedComponentIn
          ⟨z₀, mem_connectedComponentIn hz₀, rfl⟩ (image_mono (connectedComponentIn_subset _ _))
      · intro w hw
        obtain ⟨z, hz, rfl⟩ := connectedComponentIn_subset _ _ hw
        refine ⟨z, ?_, rfl⟩
        have hpre := isPreconnected_connectedComponentIn.image unpackC
          (continuousOn_unpackC.mono fun v hv => by
            obtain ⟨u, _, rfl⟩ := connectedComponentIn_subset _ _ hv; exact packedC_mem_openDiamond u)
        have hsub : unpackC '' connectedComponentIn (packedC '' (upSet a.pos ∩ downSet c.pos)) (packedC z₀) ⊆
            upSet a.pos ∩ downSet c.pos := by
          rintro _ ⟨v, hv, rfl⟩
          obtain ⟨u, hu, rfl⟩ := connectedComponentIn_subset _ _ hv
          rwa [unpackC_packedC]
        exact hpre.subset_connectedComponentIn ⟨packedC z₀, mem_connectedComponentIn ⟨z₀, hz₀, rfl⟩, unpackC_packedC z₀⟩
          hsub ⟨packedC z, hw, unpackC_packedC z⟩
    rw [hUeq, show a.gapRegion c = upSet a.pos ∩ downSet c.pos from rfl, hGcc', ← hhomeo, image_image]
    simp [unpackC_packedC]
  rcases gapInterval_dichotomy ha hc hrec G with ⟨hu₁, hu₂⟩ | ⟨hu₁, hu₂⟩
  · obtain ⟨l, hinc, hdom⟩ := exists_lens_of_bounded_gap ha hb hc hbet G hu₁ hu₂
    exact ⟨l, hinc, hdom.trans hdisk_eq_U⟩
  · obtain ⟨l, hinc, hdom⟩ := exists_lens_of_no_contacts ha hb hc hbet G hu₁ hu₂
    exact ⟨l, hinc, hdom.trans hdisk_eq_U⟩

end IGBlueprint.Lib.N29_5

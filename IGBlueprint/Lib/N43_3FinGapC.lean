import IGBlueprint.Lib.N43_3FinGapB
import IGBlueprint.Lib.N43_3FinVerB
import IGBlueprint.Lib.N43_3FinInnC
import IGBlueprint.Lib.N27_6FinDefs

/-!
# Node 43.3: the gap at the first landing

`ae_gap`: at each landing of a ray `halfRay` off the changes, a wall gap exists on each side, and it obeys the bounds of 27.6.
`gapStep_of`: the step `GapStep` from the two parts `Geometry` and `Overshoot` of 27.6; `gapStep`: from 27.6.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N43_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N43_2Fin (Lands Xr Lv lands_iff ae_fine_half landStep closeStep version frontier_sub)
open IGBlueprint.Lib.N25_6Fin (Alive posAt)

variable {k θ : ℝ} {b : Steps} {z : ℂ}

/-- The sphere point `x - z` is on the frontier of the half-plane seen from `z`. -/
theorem frontier_around (x : ℝ) : pt ((x : ℂ) - z) ∈ frontier (onSphere (around hWin z)) := by
  have ho : IsOpen (onSphere (around hWin z)) := OnePoint.isOpenEmbedding_coe.isOpenMap _ (around hWin z).isOpen
  rw [ho.frontier_eq]
  have hc : (x : ℂ) - z ∈ closure (points (around hWin z)) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    refine ⟨x + (ε / 2 : ℝ) * Complex.I - z, N25_6Fin.mem_around_hWin.2 ?_, ?_⟩
    · show 0 < ((x : ℂ) + (ε / 2 : ℝ) * Complex.I - z + z).im
      rw [sub_add_cancel]; simp; linarith
    · rw [dist_eq_norm]
      have : (x : ℂ) - z - (x + (ε / 2 : ℝ) * Complex.I - z) = -((ε / 2 : ℝ) * Complex.I) := by ring
      rw [this, norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      linarith
  refine ⟨image_closure_subset_closure_image OnePoint.continuous_coe ⟨_, hc, rfl⟩, ?_⟩
  rintro ⟨u, hu, he⟩
  have h1 : u = (x : ℂ) - z := OnePoint.coe_injective he
  have h2 : 0 < (u + z).im := N25_6Fin.mem_around_hWin.1 hu
  rw [h1, sub_add_cancel] at h2
  simp at h2

/-- **The wall gaps at a landing**, from the two parts of 27.6. -/
theorem ae_gap (hG : N27_6Fin.Geometry) (hO : N27_6Fin.Overshoot) (hk : flowing k) (hb : b.valid) (hz : z ∈ IGBlueprint.H) :
    ∀ᵐ h ∂b.law, ∀ x : ℝ, x ∉ (b.changes : Set ℝ) → Lands k θ b z h (realPt x) → ∀ e : Side,
      ∃ d, (Passage.ray hWin z (halfRay k θ b z h) k θ).wallGap k x (b.value x) e d ∧
        e.sign * d ∈ Ioo (-(period k / 2)) (2 * lam k - period k / 2) := by
  have hz0 : 0 < z.im := hz
  have hs := N43_1Fin.sample_proper (h := id) N43_1Fin.half_greenian.2.1 (version (θ := θ) hk hb hz).2
  have hp : properData (around hWin z) (mz b z (θ * chi k)) :=
    N30_2Around.properData_around (θ * chi k) N43_1Fin.half_greenian.1 N43_1Fin.half_greenian.2.1 N43_1Fin.half_greenian.2.2.1
      (N25_6Fin.mean_spec hb).1 hz
  have hmap : ∀ {R : Ray → Prop}, (∀ᵐ γ ∂(maximal (.flow k 0 0) (around hWin z) (mz b z (θ * chi k))).map Prod.fst, R γ) →
      ∀ᵐ h ∂b.law, R (halfRay k θ b z h) := fun {R} hR => by
    have h1 := ae_of_ae_map measurable_fst.aemeasurable hR
    change ∀ᵐ y ∂maximal (.flow k 0 0) (around hWin z) (fun w => b.mean (w + z) + θ * (Seed.flow k 0 0).σ), R y.1 at h1
    rw [← hs.2] at h1
    exact ae_of_ae_map hs.1 h1
  -- countably many collars
  let r : ℕ → ℝ := fun n => min (1 / ((n : ℝ) + 1)) z.im
  have hr0 : ∀ n, 0 < r n := fun n => lt_min (by positivity) hz0
  have h1 : ∀ᵐ h ∂b.law, ∀ (q : ℚ) (n : ℕ), Disjoint (ball (q : ℝ) (2 * r n)) (b.changes : Set ℝ) →
      ∀ j x, (colr b z (θ * chi k) q (r n)).lands (around hWin z) (.flow k 0 0) (halfRay k θ b z h) j x → ∀ e : Side,
        (∃ d, ((colr b z (θ * chi k) q (r n)).arm (around hWin z) (.flow k 0 0) (halfRay k θ b z h) j).wallGap k x
          (colr b z (θ * chi k) q (r n)).value e d) ∧
        ∀ d, ((colr b z (θ * chi k) q (r n)).arm (around hWin z) (.flow k 0 0) (halfRay k θ b z h) j).wallGap k x
          (colr b z (θ * chi k) q (r n)).value e d →
            e.sign * d ∈ Ioo (-π * chi k) (2 * lam k - π * chi k) := by
    rw [ae_all_iff]; intro q
    rw [ae_all_iff]; intro n
    by_cases hd : Disjoint (ball (q : ℝ) (2 * r n)) (b.changes : Set ℝ)
    swap
    · exact ae_of_all _ fun h h' => absurd h' hd
    have hgood := good_colr (c := θ * chi k) hk.1 hb (hr0 n) (min_le_right _ _) (by linarith [hr0 n]) hd
    filter_upwards [hmap (hG _ _ _ _ (N28_4Fin.good hk) hk.2 hp hgood), hmap (hO _ _ _ _ (N28_4Fin.good hk) hk.2 hp hgood)]
      with h a1 a2 _ j x hl e
    exact ⟨(a1 j x hl e).1, fun d hd => a2 j x hl e d hd⟩
  filter_upwards [h1, ae_fine_half (θ := θ) hk hb hz] with h h2 hf x hx hl e
  -- a collar around `x`
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 b.changes.finite_toSet.isClosed.isOpen_compl x hx
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show (0 : ℝ) < δ / 4 by linarith)
  have hrn : r n < δ / 4 := (min_le_left _ _).trans_lt hn
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x < x + r n by linarith [hr0 n])
  have hdis : Disjoint (ball (q : ℝ) (2 * r n)) (b.changes : Set ℝ) := disjoint_left.2 fun y hy hyb => by
    refine hball ?_ hyb
    rw [mem_ball, Real.dist_eq, abs_lt] at hy ⊢
    constructor <;> linarith [hy.1, hy.2]
  have hval : b.value q = b.value x := by
    have h3 := N43_2Fin.value_const hb (x₀ := x) (r := δ) (disjoint_left.2 fun y hy hyb => hball hy hyb) (x := q)
      (by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
    exact h3
  have hw := hf.walks
  have hlim : Tendsto (fun t => posAt (around hWin z) (halfRay k θ b z h) t) (late (Alive (around hWin z) (halfRay k θ b z h)))
      (𝓝 ((x : ℂ) - z)) := by
    have h3 := lands_iff.1 hl
    have h4 : Tendsto (Xr k θ b z h) (late (Lv k θ b z h)) (𝓝 (x : ℂ)) :=
      (OnePoint.isOpenEmbedding_coe.isInducing.tendsto_nhds_iff).2 h3
    refine (h4.sub_const z).congr fun t => ?_
    show posAt _ _ t + z - z = _
    ring
  have hne : (Alive (around hWin z) (halfRay k θ b z h)).Nonempty := ⟨_, N25_6Fin.endTime_alive 0⟩
  have hP := N43_2Fin.path_of_fine hf
  obtain ⟨j, hj⟩ := N25_6Fin.exists_lands (W := colr b z (θ * chi k) q (r n)) (p := .flow k 0 0) (x := x - q)
    (ψ := fun u => u + z - q) hw
    (fun ζ hζ => (ContinuousAt.comp (f := fun ζ : ℂ => ζ + q - z) (Complex.continuousAt_arg (colr_slit (min_le_right _ _) hζ))
      (by fun_prop)).continuousWithinAt)
    (fun ζ hζ => N25_6Fin.argOf_arg (Complex.slitPlane_ne_zero (colr_slit (min_le_right _ _) hζ)))
    (fun a _ b _ hab => add_right_cancel (sub_left_injective hab))
    (by fun_prop) ⟨by show -r n < x - q; linarith, by show x - q < r n; linarith [hr0 n]⟩
    (by
      have h5 : ∀ᶠ t in late (Alive (around hWin z) (halfRay k θ b z h)),
          posAt (around hWin z) (halfRay k θ b z h) t + z - q ∈ ball (0 : ℂ) (r n) := by
        refine ((hlim.add_const z).sub_const (q : ℂ)).eventually (isOpen_ball.mem_nhds ?_)
        rw [mem_ball_zero_iff, sub_add_cancel, ← Complex.ofReal_ratCast, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
        constructor <;> linarith [hr0 n]
      obtain ⟨a, ha⟩ := hne
      filter_upwards [h5, N25_6Fin.late_mem ha] with t h6 h7
      refine ⟨⟨?_, h6⟩, ?_⟩
      · have : 0 < (posAt (around hWin z) (halfRay k θ b z h) t + z).im := hP.maps h7.1
        show 0 < (_ - (q : ℂ)).im
        rw [Complex.sub_im, Complex.ratCast_im, sub_zero]; exact this
      · show posAt (around hWin z) (halfRay k θ b z h) t + z - q + ((q : ℝ) : ℂ) - z = _
        push_cast; ring)
    (by
      have := (hlim.add_const z).sub_const (q : ℂ)
      rw [sub_add_cancel] at this
      push_cast; exact this)
    ⟨pt ((x : ℂ) - z), frontier_around x, N25_6Fin.lands_of_tendsto (by
      rw [N25_6Fin.around_zero]
      refine (OnePoint.continuous_coe.tendsto _).comp ?_
      simpa using hlim)⟩
  obtain ⟨⟨d, hd⟩, h3⟩ := h2 q n hdis j (x - q) hj e
  refine ⟨d, ?_, ?_⟩
  · have h4 := gap_of_arm hk.1 hw (min_le_right _ _) hj hd
    rwa [sub_add_cancel, hval] at h4
  · have h4 := h3 d hd
    have e1 : π * chi k = period k / 2 := by unfold period; ring
    rwa [neg_mul, e1] at h4

/-- **The gap at the first landing**, from the two parts of 27.6. -/
theorem gapStep_of (hG : N27_6Fin.Geometry) (hO : N27_6Fin.Overshoot) : GapStep := by
  intro K w z hK hw hz s
  have hk := dual_flowing hK
  have hK0 := K_pos hK
  filter_upwards [ae_gap (θ := s.θ) hG hO hk.1 (steps_valid K w) hz, landStep N31_2Fin.n31_2 (dual K) s.θ (w.unsigned K) z hk.1 (steps_valid K w) hz,
    ae_fine_half (θ := s.θ) hk.1 (steps_valid K w) hz] with h h1 ⟨q, hq, hl⟩ hf
  intro a x hx hfin
  have hfin' : (Ray.limitPath hWin z (halfRay (dual K) s.θ (w.unsigned K) z h)).finish = q := (closeStep z _ q hz hf hq hl).2.1
  have hqx : q = realPt x := hfin'.symm.trans hfin
  obtain ⟨d, h2, h3⟩ := h1 x hx (hqx ▸ hl) s.opp
  have hland : a.land s = x := by
    show (value (a.initial s).finish).re = x
    rw [hfin]; rfl
  have hl0 : 0 < lam (dual K) := N4_3.lam_pos hk.1.1
  have hl' : 0 < lam K := N4_3.lam_pos hK0
  have hkl : lam K = dual K / 4 * lam (dual K) := lam_K hK0
  have hP := period_dual _ hk.1.1
  have hKk := lam_mul hK0
  have hPc : π * chi (dual K) = period (dual K) / 2 := by unfold period; ring
  have hx0 : x ≠ 0 := fun h => hx (h ▸ zero_mem_breaks w)
  have hT1 : 2 * lam (dual K) ≤ period (dual K) := by rw [hP]; nlinarith [hk.2]
  have hT2 : period (dual K) + 4 * lam K = 4 * lam (dual K) := by rw [hP, hkl]; ring
  have hav : (K / 2 - 2) * lam K = period (dual K) / 2 := by linarith
  obtain ⟨J, hJ, hd⟩ := h2
  have hd' : d = -s.θ * chi (dual K) + J * period (dual K) + s.opp.select (-lam (dual K)) (lam (dual K) - period (dual K)) -
      (w.unsigned K).value x := by
    rw [hd]
    show -s.θ * chi (dual K) - ((0 : ℤ) : ℝ) * _ + _ + _ - _ = _
    rw [Int.cast_zero, zero_mul, sub_zero]
  obtain ⟨t, ht⟩ := side_of hx0
  have hval := value_unsigned (K := K) hw.1.1 ht hx
  have hcb := cum_bounds hw t x
  -- the gap in terms of the number of turns
  have key : s.opp.sign * d = s.opp.sign * (s.opp.sign * a.contactGap s) ∧
      (x ∈ s.opp.ray → w.cum s.opp |x| < 0 ∨ crit K < w.cum s.opp |x|) := by
    have hcg : a.contactGap s = if x ∈ s.ray then -w.cum s |x| * lam K else
        (2 + w.cum s.opp |x|) * lam K - if w.cum s.opp |x| < 0 then 0 else period (dual K) := by
      show (let x := a.land s; if x ∈ s.ray then _ else _) = _
      rw [hland]; rfl
    have hss : ∀ e : Side, e.sign * e.sign = 1 := fun e => by cases e <;> norm_num [Side.sign]
    rw [← mul_assoc, hss, one_mul, hcg]
    have hcrit : K / 2 - 2 - 2 = crit K := by unfold crit; ring
    have gen : ∀ n : ℤ, _ := fun n => gap_arith (l := lam (dual K)) (l' := lam K) (T := period (dual K)) (av := K / 2 - 2)
      (c := w.cum t |x|) (D := s.opp.sign * d) (n := n) hl0 hT1 hT2 hav hl' (by linarith) h3.1 h3.2 hcb.1 hcb.2
    rw [hcrit] at gen
    rw [hval] at hd'
    have hneg : ∀ {e : Side}, x ∈ e.ray → x ∉ e.opp.ray := fun {e} h h' => by
      have h6 : 0 < e.sign * x := h
      have h7 : 0 < e.opp.sign * x := h'
      cases e <;> simp only [Side.sign, Side.opp] at h6 h7 <;> linarith
    have sl : ∀ a b : ℝ, Side.left.select a b = a := fun a b => ite_eq_left rfl
    have sr : ∀ a b : ℝ, Side.right.select a b = b := fun a b => ite_eq_right (by decide)
    cases s <;> cases t
    · rw [ite_eq_left ht]
      refine ⟨(gen (J - 1)).1 ?_, fun h' => absurd h' (hneg ht)⟩
      simp only [Side.θ, Side.sign, Side.opp, sr] at hd' ⊢
      push_cast
      linear_combination hd' - (1 / 2) * hPc - (1 / 4) * hT2
    · rw [ite_eq_right (show x ∉ Side.left.ray from hneg (e := .right) ht)]
      refine ⟨((gen (J - 1)).2 ?_).2, fun _ => ((gen (J - 1)).2 ?_).1⟩ <;>
      · simp only [Side.θ, Side.sign, Side.opp, sr] at hd' ⊢
        push_cast
        linear_combination hd' - (1 / 2) * hPc - (1 / 4) * hT2
    · rw [ite_eq_right (show x ∉ Side.right.ray from hneg (e := .left) ht)]
      refine ⟨((gen (-J)).2 ?_).2, fun _ => ((gen (-J)).2 ?_).1⟩ <;>
      · simp only [Side.θ, Side.sign, Side.opp, sl] at hd' ⊢
        push_cast
        linear_combination -hd' - (1 / 2) * hPc - (1 / 4) * hT2
    · rw [ite_eq_left ht]
      refine ⟨(gen (-J)).1 ?_, fun h' => absurd h' (hneg ht)⟩
      simp only [Side.θ, Side.sign, Side.opp, sl] at hd' ⊢
      push_cast
      linear_combination -hd' - (1 / 2) * hPc - (1 / 4) * hT2
  have hss : ∀ e : Side, ∀ a b : ℝ, e.sign * a = e.sign * b → a = b := fun e a b h => by
    cases e <;> simp only [Side.sign] at h <;> linarith
  refine ⟨?_, key.2⟩
  have h5 : d = s.opp.sign * a.contactGap s := hss _ _ _ key.1
  show (Passage.ray hWin z (halfRay (dual K) s.θ (w.unsigned K) z h) (dual K) s.θ).wallGap (dual K) x ((w.unsigned K).value x) s.opp
    (s.opp.sign * a.contactGap s)
  rw [← h5]
  exact ⟨J, hJ, hd⟩

/-- **The gap at the first landing**, from 27.6. -/
theorem gapStep (h : Frozen27_6) : GapStep := by
  refine gapStep_of ?_ ?_
  · intro p U m W hp hk hu hw
    obtain ⟨_, -, h1⟩ := h p U m W hp hk hu hw
    filter_upwards [h1] with γ h2 j x hl e
    exact ⟨(h2 j x hl e).1, (h2 j x hl e).2.1⟩
  · intro p U m W hp hk hu hw
    obtain ⟨_, -, h1⟩ := h p U m W hp hk hu hw
    filter_upwards [h1] with γ h2 j x hl e d hd
    exact ((h2 j x hl e).2.2 d hd).1

end IGBlueprint.Lib.N43_3Fin

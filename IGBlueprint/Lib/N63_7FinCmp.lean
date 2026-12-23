import IGBlueprint.Lib.N63_7FinVal
import IGBlueprint.Lib.N63_7FinEvt
import IGBlueprint.Lib.N63_7FinRot
import IGBlueprint.Lib.N21_2PullRestrict

/-!
# Node 63.7: the outward arrivals before and after an early cut agree near the base

`cmp`: the two arrivals to one target are compatible in the half-disk of radius `2R` around `0`, for each early cut (`Chd`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N63_7Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N57_2Fin (neg_inv_mem)

variable {K : ℝ} {s : Side} {c : OneCut} {ρ R : ℝ}

/-- The outward data of the bare word on the side `s`. -/
theorem bare_outer (hK : narrow K) (s : Side) {y : ℝ} (hy : 0 < s.sign * y) : (Word.bare.outerSteps K).value y = s.rootHeight K - π * chi (dual K) := by
  have h3 : period (dual K) = 2 * (π * chi (dual K)) := by unfold period; ring
  have e : ∀ y : ℝ, Word.bare.heights K y = if y < 0 then -lam K else lam K := fun y => by
    have h0 : ∀ f : Fin 0 → ℝ, ∀ S : Finset (Fin 0), ∑ i ∈ S, f i = 0 := fun f S => by
      rw [Finset.eq_empty_of_isEmpty S, Finset.sum_empty]
    have h : Word.bare.heights K y = if y < 0 then -(π / Real.sqrt K) * (1 + 0) else π / Real.sqrt K * (1 + 0) := by
      unfold Word.heights InteractingSLE.forceBoundaryData
      split_ifs
      · congr 2
      · congr 2
    rw [h, add_zero, mul_one, mul_one]; rfl
  show -Word.bare.heights K (-y⁻¹) + (if y < 0 then -(-π * chi (dual K)) else -π * chi (dual K)) = _
  unfold Side.rootHeight
  cases s
  · have hy' : y < 0 := by have : 0 < (-1:ℝ) * y := hy; linarith
    have h1 : ¬ -y⁻¹ < 0 := by have := inv_neg''.2 hy'; linarith
    rw [e, ite_eq_right h1, ite_eq_left hy', h3]
    show _ = 2 * (π * chi (dual K)) - lam K - _; ring
  · have hy' : 0 < y := by have : 0 < (1:ℝ) * y := hy; linarith
    have h1 : -y⁻¹ < 0 := by have := inv_pos.2 hy'; linarith
    rw [e, ite_eq_left h1, ite_eq_right (not_lt.2 hy'.le)]
    show _ = lam K - _; ring

/-- The identity is a chart. -/
theorem id_bch (ρ : ℝ) : Bch (fun z => z) (fun _ => 0) ρ where
  cont := continuousOn_id
  inj := fun _ _ _ _ e => e
  hol := differentiableOn_id
  up := fun _ hz => hz.1
  re := fun _ _ h => h
  lift := ⟨continuousOn_const, fun z _ => by
    rw [show deriv (fun z : ℂ => z) z = 1 from deriv_id z]
    refine ⟨one_ne_zero, ?_⟩
    unfold cis; simp⟩
  arg0 := fun _ _ _ => tendsto_const_nhds

theorem Chd.bch (h : Chd s c ρ) : Bch (Gi c) (fun z => -ta c (Gi c z)) ρ :=
  ⟨h.hch.cont, h.hch.inj, h.hch.hol, h.hch.up, h.hch.re, h.Gi_lift, h.arg0⟩

/-- The shared end of the given arrival and that of the arrival after the cut. -/
def Ea (R : ℝ) : SharedEnd := shd (fun z => z) (fun _ => 0) R
def Eb (c : OneCut) (R : ℝ) : SharedEnd := shd (Gi c) (fun z => -ta c (Gi c z)) R

/-- **The fields agree.** -/
theorem field_cmp (hK : narrow K) (h : Chd s c ρ) (hR : 0 < R) (hRρ : 2 * R < ρ) (w : Word) (θ : ℝ) (g : HField) :
    (Ea R).field (outwardArrival K w c.u θ g) = (Eb c R).field (outwardArrival K .bare c.v θ (c.field K g)) := by
  have hR0 : (R:ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hR.ne'
  have hop : ∀ z ∈ points (hCap 2), (R:ℂ) * z ∈ halfDisk ρ := fun z hz => by
    rw [N63_6Fin.cap_points] at hz
    exact scale_half hR hz.1 (mem_ball_zero_iff.1 hz.2).le hRρ
  set A := centeredOut (dual K) g with hA
  set χ := chi (dual K) with hχ
  have hB := field_out h.cu (pos_of hK) g
  rw [← hA, ← hχ] at hB
  show pullAdd (hCap 2) (fun z => (R:ℂ) * z) (fun z => -χ * 0) (shift A ((θ - π) * χ)) =
    pullAdd (hCap 2) (fun z => Gi c (R * z)) (fun z => -χ * -ta c (Gi c (R * z))) (shift (centeredOut (dual K) (c.field K g)) ((θ - π) * χ))
  have m1 : DifferentiableOn ℂ (fun z : ℂ => (R:ℂ) * z) (points (hCap 2)) := by fun_prop
  have m2 : InjOn (fun z : ℂ => (R:ℂ) * z) (points (hCap 2)) := fun a _ b _ e => mul_left_cancel₀ hR0 e
  have m3 : MapsTo (fun z : ℂ => (R:ℂ) * z) (points (hCap 2)) (points hWin) := fun z hz => (hop z hz).1
  have n1 : DifferentiableOn ℂ (fun z => Gi c (R * z)) (points (hCap 2)) := h.hch.hol.comp m1 hop
  have n2 : InjOn (fun z => Gi c (R * z)) (points (hCap 2)) := fun a ha b hb e =>
    m2 ha hb (h.hch.inj (mem_half (hop a ha)) (mem_half (hop b hb)) e)
  have n3 : MapsTo (fun z => Gi c (R * z)) (points (hCap 2)) (points hWin) := fun z hz => h.hch.up (hop z hz)
  have n4 : ContinuousOn (fun z => -χ * -ta c (Gi c (R * z))) (points (hCap 2)) :=
    continuousOn_const.mul (h.Gi_lift.1.comp m1.continuousOn hop)
  rw [N21_2.pullAdd_shift_window m1 m2 m3 continuousOn_const, N21_2.pullAdd_shift_window n1 n2 n3 n4, hB]
  have hf := fo_conf h.cu
  rw [N4_6FieldCompose.pullAdd_comp (V := hWin) (U := hWin) hf.hol hf.inj hf.maps (a := fun z => -χ * ta c z) (continuousOn_const.mul (ta_cont h.cu)) n1 n2 n3 n4]
  congr 1
  refine N14_1.pullAdd_congrOn (fun z hz => ?_) (fun z hz => ?_) _
  · exact ((h.Gi_half (hop z hz)).2).symm
  · ring

/-- **The boundary heights agree.** -/
theorem germ_cmp (hK : narrow K) (h : Chd s c ρ) (hR : 0 < R) (hRρ : 2 * R < ρ) (θ : ℝ) (g g' : HField) {x : ℝ} (hx : x ∈ Ioo (-2:ℝ) 2)
    (h0 : R * x ≠ 0) :
    (Ea R).germ (outwardArrival K (s.rootWord K) c.u θ g) x = (Eb c R).germ (outwardArrival K .bare c.v θ g') x := by
  have hx' : (R:ℂ) * x ∈ hd0 ρ := scale_mem hR (a := 2) (by simp) (by rw [Complex.norm_real]; exact (abs_lt.2 hx).le) hRρ
  have h2 := h.side _ hx' (by simp)
  show (1:ℝ) * (((s.rootWord K).outerSteps K).value ((R:ℂ) * x).re + (θ - π) * chi (dual K)) =
    (1:ℝ) * ((Word.bare.outerSteps K).value (Gi c (R * x)).re + (θ - π) * chi (dual K))
  have e : ((R:ℂ) * x).re = R * x := by simp
  rw [bare_outer hK s h2, e, outer_value hK s h0]

/-- **The two arrivals are compatible** in the unit ball. -/
theorem cmp (hK : narrow K) (h : Chd s c ρ) (hR : 0 < R) (hRρ : 2 * R < ρ) (hu : ‖(c.u)⁻¹‖ < R) (θ : ℝ) (g : HField) :
    (Ea R).compatible (Eb c R) (pt '' ball (0:ℂ) 1) (outwardArrival K (s.rootWord K) c.u θ g) (outwardArrival K .bare c.v θ (c.field K g)) := by
  have hR0 : (R:ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hR.ne'
  refine ⟨valid_of (id_bch ρ) hR hRρ, valid_of h.bch hR hRρ, field_cmp hK h hR hRρ _ θ g, OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball, ?_, ?_, ?_⟩
  · refine inter_subset_left.trans ((closure_minimal (image_mono ball_subset_closedBall) (ball_closed 1)).trans (image_mono ?_))
    exact closedBall_subset_ball (by norm_num)
  · have hz := neg_inv_mem h.cu.u
    have e : (R:ℂ) * (-(c.u)⁻¹ / R) = -(c.u)⁻¹ := mul_div_cancel₀ _ hR0
    refine ⟨pt (-(c.u)⁻¹ / R), ⟨⟨_, mem_ball_zero_iff.2 ?_, rfl⟩, ⟨_, ?_, rfl⟩⟩, ?_, ?_⟩
    · rw [norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg hR.le, div_lt_one hR]; exact hu
    · show 0 < (-(c.u)⁻¹ / R).im
      rw [Complex.div_ofReal_im]; exact div_pos hz hR
    · exact congrArg pt e
    · show pt (Gi c ((R:ℂ) * (-(c.u)⁻¹ / R))) = pt (-(c.v)⁻¹)
      rw [e, h.centre]
  · intro x hx h1 _
    refine germ_cmp hK h hR hRρ θ g _ hx fun h0 => h1 ?_
    show ((R:ℂ) * x).re ∈ ((s.rootWord K).outerSteps K).changes
    rw [outer_changes]; simpa using h0

end IGBlueprint.Lib.N63_7Fin

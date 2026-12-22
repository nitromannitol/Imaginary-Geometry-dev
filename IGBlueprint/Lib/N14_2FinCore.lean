import IGBlueprint.Lib.N14_2FinWind
import QuantumZipper.Proofs.Complex.BasicsUnivalent

/-! Two boundary points of the half-plane with one common value are told apart by the turning of
a crosscut image about the boundary values between and outside them. No Jordan curve is used:
the argument of the divided difference is lifted over the square of two crosscuts. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric
open scoped Real

namespace IGBlueprint.Lib.N14_2Fin

open IGBlueprint IGBlueprint.Lib.N4_2 IGBlueprint.Lib.N5_3LiftBase IGBlueprint.Lib.N5_3LiftDivide

/-- The parabolic crosscut from `a` to `b`. -/
def bow (a b t : ℝ) : ℂ := ((a + (b - a) * t : ℝ) : ℂ) + ((t * (1 - t) : ℝ) : ℂ) * I

theorem bow_im (a b t : ℝ) : (bow a b t).im = t * (1 - t) := by simp [bow]

theorem bow_zero (a b : ℝ) : bow a b 0 = a := by simp [bow]

theorem bow_one (a b : ℝ) : bow a b 1 = b := by simp [bow]

theorem continuous_bow (a b : ℝ) : Continuous (bow a b) := by unfold bow; fun_prop

theorem bow_im_nonneg (a b : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 0 ≤ (bow a b t).im := by
  rw [bow_im]
  exact mul_nonneg ht.1 (sub_nonneg.2 ht.2)

theorem bow_mem (a b : ℝ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : bow a b t ∈ H := by
  show 0 < (bow a b t).im
  rw [bow_im]
  exact mul_pos ht.1 (sub_pos.2 ht.2)

theorem bow_cases (a b : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    bow a b t ∈ H ∨ bow a b t = a ∨ bow a b t = b := by
  rcases ht.1.eq_or_lt with h | h
  · exact Or.inr (Or.inl (by rw [← h, bow_zero]))
  rcases ht.2.eq_or_lt with h' | h'
  · exact Or.inr (Or.inr (by rw [h', bow_one]))
  · exact Or.inl (bow_mem a b ⟨h, h'⟩)

/-- The argument on the closed upper half-plane. -/
def upArg (z : ℂ) : ℝ := π / 2 + arg (-I * z)

theorem argOf_upArg {z : ℂ} (hz : z ≠ 0) : ArgOf (upArg z) z := by
  have h1 : ArgOf (π / 2) I := by simpa using argOf_arg I_ne_zero
  have h := N4_5X.argOf_mul h1 (argOf_arg (mul_ne_zero (neg_ne_zero.2 I_ne_zero) hz))
  have e : I * (-I * z) = z := by
    rw [← mul_assoc, mul_neg, I_mul_I, neg_neg, one_mul]
  rwa [e] at h

theorem continuousOn_upArg : ContinuousOn upArg {z | 0 ≤ z.im ∧ z ≠ 0} := by
  refine continuousOn_const.add (continuousOn_arg.comp (by fun_prop) ?_)
  rintro z ⟨hz, hz0⟩
  rw [mem_slitPlane_iff]
  have e1 : (-I * z).re = z.im := by simp
  have e2 : (-I * z).im = -z.re := by simp
  rw [e1, e2]
  rcases hz.lt_or_eq with h | h
  · exact Or.inl h
  · refine Or.inr fun h' => hz0 (Complex.ext ?_ h.symm)
    simpa using h'

theorem upArg_pos {x : ℝ} (hx : 0 < x) : upArg x = 0 := by
  have h : -I * (x : ℂ) = (x : ℂ) * (-I) := mul_comm _ _
  rw [upArg, h, arg_real_mul _ hx, arg_neg_I]
  ring

theorem upArg_neg {x : ℝ} (hx : x < 0) : upArg x = π := by
  have h : -I * (x : ℂ) = ((-x : ℝ) : ℂ) * I := by push_cast; ring
  rw [upArg, h, arg_real_mul _ (neg_pos.2 hx), arg_I]
  ring

theorem upArg_sub_pos {x y : ℝ} (h : y < x) : upArg ((x : ℂ) - y) = 0 := by
  rw [← ofReal_sub]; exact upArg_pos (sub_pos.2 h)

theorem upArg_sub_neg {x y : ℝ} (h : x < y) : upArg ((x : ℂ) - y) = π := by
  rw [← ofReal_sub]; exact upArg_neg (sub_neg.2 h)

theorem continuousOn_upArg_bow {a b x : ℝ} (hx : x ≠ a) (hx' : x ≠ b) :
    ContinuousOn (fun t => upArg (bow a b t - x)) (Icc 0 1) := by
  refine continuousOn_upArg.comp ((continuous_bow a b).sub continuous_const).continuousOn ?_
  intro t ht
  refine ⟨by simpa using bow_im_nonneg a b ht, sub_ne_zero.2 fun h => ?_⟩
  rcases bow_cases a b ht with h' | h' | h'
  · rw [h] at h'
    exact absurd (show (0 : ℝ) < (x : ℂ).im from h') (by simp)
  · exact hx (ofReal_injective (h.symm.trans h'))
  · exact hx' (ofReal_injective (h.symm.trans h'))

/-- **The turning about boundary values sees a doubled access.** -/
theorem no_double_access {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F H) (hi : InjOn F H)
    {a b u v : ℝ} (hau : a < u) (hub : u < b) (hbv : b < v)
    (hc : ContinuousOn F (H ∪ {(a : ℂ), (b : ℂ), (u : ℂ), (v : ℂ)}))
    (hab : F a = F b) (ha : ∀ z ∈ H, F z ≠ F a) (hu : ∀ z ∈ H, F z ≠ F u)
    (hv : ∀ z ∈ H, F z ≠ F v) (hua : F u ≠ F a) (hva : F v ≠ F a)
    (fu : Flat fun t => F (bow a b t) - F u) (fv : Flat fun t => F (bow a b t) - F v) :
    False := by
  have hHo : IsOpen H := QuantumZipper.isOpen_H
  set S : Set ℂ := H ∪ {(a : ℂ), (b : ℂ), (u : ℂ), (v : ℂ)} with hS
  have hq (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : bow u v s ∈ S := by
    rcases bow_cases u v hs with h | h | h
    · exact Or.inl h
    · exact Or.inr (by rw [h]; simp)
    · exact Or.inr (by rw [h]; simp)
  have hw (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : bow a b t ∈ S := by
    rcases bow_cases a b ht with h | h | h
    · exact Or.inl h
    · exact Or.inr (by rw [h]; simp)
    · exact Or.inr (by rw [h]; simp)
  have hreal (x : ℝ) : (x : ℂ) ∉ H := fun h => by
    have h' : (0 : ℝ) < (x : ℂ).im := h
    simp at h'
  -- a common value of the two crosscuts lies in the open half-plane
  have hdiag (s t : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
      (h : bow u v s = bow a b t) : bow a b t ∈ H := by
    rcases bow_cases a b ht with h1 | h1 | h1
    · exact h1
    all_goals
      exfalso
      rw [h1] at h
      rcases bow_cases u v hs with h2 | h2 | h2
      · rw [h] at h2; exact hreal _ h2
      all_goals
        rw [h] at h2
        have := ofReal_injective h2
        linarith
  let G : ℝ × ℝ → ℂ := fun p => dd F (bow u v p.1) (bow a b p.2)
  have hcq : Continuous fun p : ℝ × ℝ => bow u v p.1 := (continuous_bow u v).comp continuous_fst
  have hcw : Continuous fun p : ℝ × ℝ => bow a b p.2 := (continuous_bow a b).comp continuous_snd
  have hGc : ContinuousOn G (Icc 0 1 ×ˢ Icc 0 1) := by
    rintro ⟨s, t⟩ ⟨hs, ht⟩
    by_cases h : bow u v s = bow a b t
    · have hH := hdiag s t hs ht h
      have h1 : ContinuousAt (fun p : ℂ × ℂ => dd F p.1 p.2) (bow u v s, bow a b t) :=
        (continuousOn_dd hHo hF).continuousAt ((hHo.prod hHo).mem_nhds ⟨h ▸ hH, hH⟩)
      exact (ContinuousAt.comp (f := fun p : ℝ × ℝ => (bow u v p.1, bow a b p.2))
        (x := (s, t)) h1 (hcq.prodMk hcw).continuousAt).continuousWithinAt
    · have h1 : ContinuousWithinAt (fun p : ℝ × ℝ => F (bow u v p.1)) (Icc 0 1 ×ˢ Icc 0 1) (s, t) :=
        (hc _ (hq s hs)).comp (f := fun p : ℝ × ℝ => bow u v p.1) hcq.continuousWithinAt
          fun p hp => hq p.1 hp.1
      have h2 : ContinuousWithinAt (fun p : ℝ × ℝ => F (bow a b p.2)) (Icc 0 1 ×ˢ Icc 0 1) (s, t) :=
        (hc _ (hw t ht)).comp (f := fun p : ℝ × ℝ => bow a b p.2) hcw.continuousWithinAt
          fun p hp => hw p.2 hp.2
      refine ((h1.sub h2).div (hcq.sub hcw).continuousWithinAt
        (sub_ne_zero.2 h)).congr_of_eventuallyEq ?_ (ite_eq_right h)
      filter_upwards [nhdsWithin_le_nhds ((isOpen_ne_fun hcq hcw).mem_nhds h)] with p hp
      exact ite_eq_right hp
  have hne (s t : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
      (h : bow u v s ≠ bow a b t) : F (bow u v s) ≠ F (bow a b t) := by
    rcases bow_cases u v hs with h1 | h1 | h1 <;> rcases bow_cases a b ht with h2 | h2 | h2
    · exact fun e => h (hi h1 h2 e)
    · rw [h2]; exact ha _ h1
    · rw [h2, ← hab]; exact ha _ h1
    · rw [h1]; exact (hu _ h2).symm
    · rw [h1, h2]; exact hua
    · rw [h1, h2, ← hab]; exact hua
    · rw [h1]; exact (hv _ h2).symm
    · rw [h1, h2]; exact hva
    · rw [h1, h2, ← hab]; exact hva
  have hGn : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, G p ≠ 0 := by
    rintro ⟨s, t⟩ ⟨hs, ht⟩
    show dd F (bow u v s) (bow a b t) ≠ 0
    by_cases h : bow u v s = bow a b t
    · rw [dd, ite_eq_left h]
      exact QuantumZipper.CA.deriv_ne_zero_of_injOn hHo hF hi (hdiag s t hs ht h)
    · rw [dd, ite_eq_right h]
      exact div_ne_zero (sub_ne_zero.2 (hne s t hs ht h)) (sub_ne_zero.2 h)
  obtain ⟨Λ, hΛ, -, hΛ'⟩ := exists_arg_lift_convex ((convex_Icc (0 : ℝ) 1).prod (convex_Icc 0 1))
    hGc hGn (show ((0 : ℝ), (0 : ℝ)) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 from ⟨mem0, mem0⟩)
    (argOf_arg (hGn _ ⟨mem0, mem0⟩))
  have hrow (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : ContinuousOn (fun t => Λ (s, t)) (Icc 0 1) :=
    hΛ.comp (continuous_const.prodMk continuous_id).continuousOn fun t ht => ⟨hs, ht⟩
  have hcol (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ContinuousOn (fun s => Λ (s, t)) (Icc 0 1) :=
    hΛ.comp (continuous_id.prodMk continuous_const).continuousOn fun s hs => ⟨hs, ht⟩
  -- the argument of the product with one gap
  have hprod (s t : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
      (h : bow u v s ≠ bow a b t) :
      ArgOf (Λ (s, t) + upArg (bow a b t - bow u v s)) (F (bow a b t) - F (bow u v s)) ∧
      ArgOf (Λ (s, t) + upArg (bow u v s - bow a b t)) (F (bow u v s) - F (bow a b t)) := by
    have hL := hΛ' (s, t) ⟨hs, ht⟩
    have hG : G (s, t) = (F (bow u v s) - F (bow a b t)) / (bow u v s - bow a b t) := ite_eq_right h
    have h1 := N4_5X.argOf_mul hL (argOf_upArg (sub_ne_zero.2 h.symm))
    have h2 := N4_5X.argOf_mul hL (argOf_upArg (sub_ne_zero.2 h))
    have hd := sub_ne_zero.2 h
    rw [hG] at h1 h2
    refine ⟨?_, ?_⟩
    · convert h1 using 1
      rw [← neg_sub (bow u v s) (bow a b t), mul_neg, div_mul_cancel₀ _ hd, neg_sub]
    · convert h2 using 1
      rw [div_mul_cancel₀ _ hd]
  have hoff (x : ℝ) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) {a b : ℝ} (hx : x ≠ a) (hx' : x ≠ b) :
      (x : ℂ) ≠ bow a b t := fun h => by
    rcases bow_cases a b ht with h' | h' | h'
    · exact hreal x (h ▸ h')
    · exact hx (ofReal_injective (h.trans h'))
    · exact hx' (ofReal_injective (h.trans h'))
  -- the two horizontal sides
  have side0 : Λ (0, 1) - Λ (0, 0) = π := by
    obtain ⟨θ, h1, h2, h3⟩ := fu
    have h := turn_eq ((hrow 0 mem0).add (continuousOn_upArg_bow hau.ne' hub.ne)) h1
      (fun t ht => by
        have h := (hprod 0 t mem0 ht (by rw [bow_zero]; exact hoff u t ht hau.ne' hub.ne)).1
        rwa [bow_zero] at h) h2
    rw [Pi.add_apply, Pi.add_apply, bow_one, bow_zero, upArg_sub_pos hub, upArg_sub_neg hau] at h
    linarith
  have side1 : Λ (1, 1) - Λ (1, 0) = 0 := by
    obtain ⟨θ, h1, h2, h3⟩ := fv
    have hva' : v ≠ a := (hau.trans (hub.trans hbv)).ne'
    have h := turn_eq ((hrow 1 mem1).add (continuousOn_upArg_bow hva' hbv.ne')) h1
      (fun t ht => by
        have h := (hprod 1 t mem1 ht (by rw [bow_one]; exact hoff v t ht hva' hbv.ne')).1
        rwa [bow_one] at h) h2
    rw [Pi.add_apply, Pi.add_apply, bow_one, bow_zero, upArg_sub_neg hbv,
      upArg_sub_neg (hau.trans (hub.trans hbv))] at h
    linarith
  -- the two vertical sides carry the same function
  have hav : a < v := hau.trans (hub.trans hbv)
  have hvert := turn_eq
    (f := fun s => F (bow u v s) - F a)
    ((hcol 1 mem1).add (continuousOn_upArg_bow hub.ne' hbv.ne))
    ((hcol 0 mem0).add (continuousOn_upArg_bow hau.ne hav.ne))
    (fun s hs => by
      have h := (hprod s 1 hs mem1 (by
        rw [bow_one]; exact (hoff b s hs hub.ne' hbv.ne).symm)).2
      rwa [bow_one, ← hab] at h)
    (fun s hs => by
      have h := (hprod s 0 hs mem0 (by
        rw [bow_zero]; exact (hoff a s hs hau.ne hav.ne).symm)).2
      rwa [bow_zero] at h)
  rw [Pi.add_apply, Pi.add_apply, Pi.add_apply, Pi.add_apply, bow_one, bow_zero,
    upArg_sub_pos hbv, upArg_sub_neg hub, upArg_sub_pos hav,
    upArg_sub_pos hau] at hvert
  linarith [Real.pi_pos]

end IGBlueprint.Lib.N14_2Fin

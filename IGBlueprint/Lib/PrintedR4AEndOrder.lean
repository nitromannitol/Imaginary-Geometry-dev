import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Force points keep their order
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology Real

namespace IGBlueprint.PrintedIV.EndSigma

/-- A difference which cannot decrease while it is negative stays nonnegative. -/
theorem nonneg_of_increasing {D g : ℝ → ℝ} {T : ℝ} (hg : IntervalIntegrable g volume 0 T)
    (hD : ∀ t ∈ Icc (0 : ℝ) T, D t = D 0 + ∫ r in (0 : ℝ)..t, g r) (h0 : 0 ≤ D 0)
    (hpos : ∀ᵐ r : ℝ, r ∈ Icc (0 : ℝ) T → D r < 0 → 0 ≤ g r) :
    ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ D t := by
  intro t ht
  by_contra hneg
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hgt : ∀ x ∈ Icc (0 : ℝ) T, ∀ y ∈ Icc (0 : ℝ) T, IntervalIntegrable g volume x y :=
    fun x hx y hy => hg.mono_set (by
      rw [uIcc_of_le hT]
      exact uIcc_subset_Icc hx hy)
  have h00 : (0 : ℝ) ∈ Icc (0 : ℝ) T := left_mem_Icc.2 hT
  have hDc : ContinuousOn D (Icc 0 t) := by
    have h := intervalIntegral.continuousOn_primitive_interval' (hgt 0 h00 t ht)
      (left_mem_uIcc (a := (0 : ℝ)))
    rw [uIcc_of_le ht.1] at h
    exact (continuousOn_const.add h).congr fun r hr => hD r ⟨hr.1, hr.2.trans ht.2⟩
  set S := {r ∈ Icc (0 : ℝ) t | 0 ≤ D r} with hS
  have hSc : IsClosed S := hDc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hSne : S.Nonempty := ⟨0, left_mem_Icc.2 ht.1, h0⟩
  have hSb : BddAbove S := ⟨t, fun r hr => hr.1.2⟩
  set s := sSup S with hs
  have hsS : s ∈ S := hSc.csSup_mem hSne hSb
  have hsT : s ∈ Icc (0 : ℝ) T := ⟨hsS.1.1, hsS.1.2.trans ht.2⟩
  have hkey : D t - D s = ∫ r in s..t, g r := by
    rw [hD t ht, hD s hsT, add_sub_add_left_eq_sub,
      intervalIntegral.integral_interval_sub_left (hgt 0 h00 t ht) (hgt 0 h00 s hsT)]
  have hnn : 0 ≤ ∫ r in s..t, g r := by
    refine intervalIntegral.integral_nonneg_of_ae_restrict hsS.1.2 ?_
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hpos, Measure.ae_ne volume s] with r hr hrs hmem
    have hrt : r ∈ Icc (0 : ℝ) t := ⟨hsT.1.trans hmem.1, hmem.2⟩
    refine hr ⟨hrt.1, hrt.2.trans ht.2⟩ (not_le.1 fun hc => ?_)
    exact hrs (le_antisymm (le_csSup hSb ⟨hrt, hc⟩) hmem.1)
  have h2 := hsS.2
  linarith [not_le.1 hneg]

/-- Two force points of the same side keep their order. -/
theorem le_of_ode {w v₁ v₂ : ℝ → ℝ} {x₁ x₂ T s : ℝ} (hs : s = 1 ∨ s = -1)
    (h1 : ∀ t ∈ Icc (0 : ℝ) T, v₁ t = x₁ + ∫ r in (0 : ℝ)..t, 2 / (v₁ r - w r))
    (h2 : ∀ t ∈ Icc (0 : ℝ) T, v₂ t = x₂ + ∫ r in (0 : ℝ)..t, 2 / (v₂ r - w r))
    (i1 : IntervalIntegrable (fun r => (w r - v₁ r)⁻¹) volume 0 T)
    (i2 : IntervalIntegrable (fun r => (w r - v₂ r)⁻¹) volume 0 T)
    (p1 : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ s * (v₁ t - w t))
    (p2 : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ s * (v₂ t - w t))
    (n1 : ∀ᵐ r : ℝ, r ∈ Icc (0 : ℝ) T → v₁ r ≠ w r)
    (n2 : ∀ᵐ r : ℝ, r ∈ Icc (0 : ℝ) T → v₂ r ≠ w r) (hx : x₁ ≤ x₂) (hT : 0 ≤ T) :
    ∀ t ∈ Icc (0 : ℝ) T, v₁ t ≤ v₂ t := by
  have hi : ∀ v : ℝ → ℝ, IntervalIntegrable (fun r => (w r - v r)⁻¹) volume 0 T →
      IntervalIntegrable (fun r => 2 / (v r - w r)) volume 0 T := fun v h => by
    have e : (fun r => 2 / (v r - w r)) = fun r => (-2) * (w r - v r)⁻¹ := by
      funext r
      rw [div_eq_mul_inv, ← neg_sub (w r) (v r), inv_neg]
      ring
    rw [e]
    exact h.const_mul _
  have h00 : (0 : ℝ) ∈ Icc (0 : ℝ) T := left_mem_Icc.2 hT
  have e1 : v₁ 0 = x₁ := by simpa using h1 0 h00
  have e2 : v₂ 0 = x₂ := by simpa using h2 0 h00
  have key := nonneg_of_increasing (D := fun t => v₂ t - v₁ t)
    (g := fun r => 2 / (v₂ r - w r) - 2 / (v₁ r - w r)) (T := T)
    ((hi v₂ i2).sub (hi v₁ i1)) (fun t ht => by
      have hsub : uIcc (0 : ℝ) t ⊆ uIcc (0 : ℝ) T := by
        rw [uIcc_of_le hT, uIcc_of_le ht.1]
        exact Icc_subset_Icc_right ht.2
      rw [intervalIntegral.integral_sub ((hi v₂ i2).mono_set hsub) ((hi v₁ i1).mono_set hsub),
        h1 t ht, h2 t ht, e1, e2]
      ring) (by rw [e1, e2]; linarith) (by
      filter_upwards [n1, n2] with r m1 m2 hr hlt
      have hlt' : v₂ r < v₁ r := by linarith
      have a1 := p1 r hr
      have a2 := p2 r hr
      have b1 := sub_ne_zero.2 (m1 hr)
      have b2 := sub_ne_zero.2 (m2 hr)
      have hprod : 0 < (v₁ r - w r) * (v₂ r - w r) := by
        rcases hs with h | h <;> rw [h] at a1 a2
        · exact mul_pos (lt_of_le_of_ne (by linarith) b1.symm)
            (lt_of_le_of_ne (by linarith) b2.symm)
        · exact mul_pos_of_neg_of_neg (lt_of_le_of_ne (by linarith) b1)
            (lt_of_le_of_ne (by linarith) b2)
      rw [div_sub_div _ _ b2 b1]
      refine div_nonneg (by linarith) ?_
      rw [mul_comm]
      exact hprod.le)
  intro t ht
  linarith [key t ht]

end IGBlueprint.PrintedIV.EndSigma

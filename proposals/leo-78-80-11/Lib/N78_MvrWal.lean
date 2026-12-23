import IGBlueprint.Lib.N78_MvrSec

/-!
# Node 78.1, one seed line alone: the argument of the secants at the end of a wall

`wall_int`: the chart sends an interval next to `x₀` into the real line, and the argument of `f'` is `2 π m` there. Then the argument of the secant
from `x₀` to a point which is sent into the half-plane is the principal one plus `2 π m`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N78_Mvr

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib InteractingSLE IGBlueprint.Lib.N29_7Fin
open IGBlueprint.Lib.N29_8Fin (Edge exists_edge)
open IGBlueprint.Lib.N43_3Fin.Rst (real_ball)
local notation "QH" => QuantumZipper.H

variable {z : ℂ} {γ : Ray} {f : ℂ → ℂ} {s t u w x₀ : ℝ} {A : ℂ → ℝ} {Λ : ℂ × ℂ → ℝ} {m : ℤ}

theorem key_int {i j : ℤ} (h : ((i : ℝ) - j) * (2 * π) = 0) : i = j := by
  have h7 : (i : ℝ) = j := sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_right (by positivity))
  exact_mod_cast h7

/-- The integer near an inner point of the wall. -/
theorem wall_near (h : Cht z γ f s t) (hL : Sec f s t A Λ) {zf : ℝ → ℝ} (hE : Edge f u w zf) (hs : Ioo u w ⊆ Ioo s t)
    (hv : ∀ x ∈ Ioo u w, f (x : ℂ) = (zf x : ℂ)) {v₀ : ℝ} (h0 : v₀ ∈ Ioo u w) (hA : Tendsto A (𝓝[QH] (v₀ : ℂ)) (𝓝 (2 * π * m))) :
    ∃ ε > 0, ∀ v ∈ Ioo (v₀ - ε) (v₀ + ε), v ∈ Ioo u w → v ≠ v₀ → Λ ((v₀ : ℂ), (v : ℂ)) = m * (2 * π) := by
  obtain ⟨c, hc, hsl⟩ := hE.slope v₀ h0
  obtain ⟨ε, hε, h1⟩ := Metric.mem_nhdsWithin_iff.1 (((Complex.continuous_re.tendsto _).comp hsl).eventually
    (lt_mem_nhds (show (0 : ℝ) < ((c : ℝ) : ℂ).re by simpa using hc)))
  set B : Set ℂ := QH ∩ ball (v₀ : ℂ) ε with hB
  have hBH : B ⊆ QH := inter_subset_left
  have hre : ∀ p ∈ B ×ˢ B, 0 < (dslope f p.1 p.2).re := fun p hp => h1 ⟨by
    rw [mem_ball, Prod.dist_eq]; exact max_lt hp.1.2 hp.2.2, hp.1.1, hp.2.1⟩
  have hsub : B ×ˢ B ⊆ Dm f s t := fun p hp => Or.inl ⟨hBH hp.1, hBH hp.2⟩
  obtain ⟨i, hi⟩ := arg_const (S := B ×ˢ B)
    ((N29_7Fin.convex_H.inter (convex_ball _ _)).prod (N29_7Fin.convex_H.inter (convex_ball _ _))).isPreconnected
    (hL.cont.mono hsub) (y := fun p => (dslope f p.1 p.2).arg)
    (fun p hp => ContinuousAt.comp_continuousWithinAt (f := fun p : ℂ × ℂ => dslope f p.1 p.2) (x := p)
      (Complex.continuousAt_arg (Or.inl (hre p hp))) ((h.ds_cont p (hsub hp)).mono hsub))
    (fun p hp => hL.arg p (hsub hp)) (fun p hp => argOf_principal (h.ds_ne (hsub hp)))
  have hnb : (𝓝[QH] (v₀ : ℂ)).NeBot := nhds_H_neBot (by simp)
  have him : i = m := by
    have h2 : Tendsto (fun y : ℂ => (y, y)) (𝓝[QH] (v₀ : ℂ)) (𝓝[QH ×ˢ QH] ((v₀ : ℂ), (v₀ : ℂ))) :=
      tendsto_nhdsWithin_iff.2 ⟨((by fun_prop : Continuous fun y : ℂ => (y, y)).tendsto _).mono_left nhdsWithin_le_nhds, by
        filter_upwards [self_mem_nhdsWithin] with y hy using ⟨hy, hy⟩⟩
    have h3 := (Complex.continuousAt_arg (x := (c : ℂ)) (Or.inl (by simpa using hc))).tendsto.comp (hsl.comp h2)
    rw [Complex.arg_ofReal_of_nonneg hc.le] at h3
    have h4 := h3.add_const ((i : ℝ) * (2 * π))
    have h5 := tendsto_nhds_unique hA (h4.congr' (by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (v₀ : ℂ) hε)] with y a1 a2
      have h6 := hi (y, y) ⟨⟨a1, a2⟩, ⟨a1, a2⟩⟩
      rw [hL.diag y a1] at h6
      exact h6.symm))
    exact key_int (by linarith)
  refine ⟨ε, hε, fun v hvε hvw hne => ?_⟩
  have hBcl : ∀ x ∈ Ioo (v₀ - ε) (v₀ + ε), (x : ℂ) ∈ closure B := fun x hx => by
    rw [hB, inter_comm]
    exact isOpen_ball.inter_closure ⟨real_ball.2 hx, H_mem_closure (by simp)⟩
  have hnb2 : (𝓝[B ×ˢ B] ((v₀ : ℂ), (v : ℂ))).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by
    rw [closure_prod_eq]; exact ⟨hBcl v₀ ⟨by linarith, by linarith⟩, hBcl v hvε⟩)
  have hzz : zf v₀ ≠ zf v := fun h2 => hne (hE.mono.injOn h0 hvw h2).symm
  have hD : ((v₀ : ℂ), (v : ℂ)) ∈ Dm f s t := Or.inr ⟨cl_real (hs h0), cl_real (hs hvw), by
    show f v₀ ≠ f v
    rw [hv _ h0, hv _ hvw]; exact fun h2 => hzz (Complex.ofReal_injective h2)⟩
  have hval : dslope f (v₀ : ℂ) (v : ℂ) = (((zf v - zf v₀) / (v - v₀) : ℝ) : ℂ) := by
    rw [dslope_of_ne _ (fun h2 => hne (Complex.ofReal_injective h2)), slope_def_field, hv _ h0, hv _ hvw]; push_cast; rfl
  have hpos : 0 < (zf v - zf v₀) / (v - v₀) := by
    rcases lt_or_gt_of_ne hne with h2 | h2
    · exact div_pos_of_neg_of_neg (sub_neg.2 (hE.mono hvw h0 h2)) (sub_neg.2 h2)
    · exact div_pos (sub_pos.2 (hE.mono h0 hvw h2)) (sub_pos.2 h2)
  have l1 := ((hL.cont _ hD).mono hsub).tendsto
  have l2 := (Complex.continuousAt_arg (x := dslope f (v₀ : ℂ) (v : ℂ)) (Or.inl (by rw [hval, Complex.ofReal_re]; exact hpos))).tendsto.comp
    ((h.ds_cont _ hD).mono hsub).tendsto
  have h7 := tendsto_nhds_unique l1 ((l2.add_const ((i : ℝ) * (2 * π))).congr' (by
    filter_upwards [self_mem_nhdsWithin] with p hp using (hi p hp).symm))
  rw [h7, hval, Complex.arg_ofReal_of_nonneg hpos.le, him, zero_add]

/-- **The argument of the secants from the end of a wall.** The wall is `(u, w)`, and `x₀` is one of its ends. -/
theorem wall_int (h : Cht z γ f s t) (hm : MapsTo f QH QH) (hL : Sec f s t A Λ) (hx : x₀ ∈ Ioo s t) (hs : Ioo u w ⊆ Ioo s t) (huw : u < w)
    (hend : x₀ = u ∨ x₀ = w) (hy : (f x₀).im = 0) (hw : ∀ x ∈ Ioo u w, (f x).im = 0 ∧ Tendsto A (𝓝[QH] (x : ℂ)) (𝓝 (2 * π * m)))
    {x₁ : ℂ} (h1 : x₁ ∈ cl s t) (h1i : 0 < (f x₁).im) :
    Λ ((x₀ : ℂ), x₁) = (f x₁ - f x₀).arg - (x₁ - x₀).arg + m * (2 * π) := by
  obtain ⟨zf, hE⟩ := exists_edge h.diff hm h.inj (a := u) (b := w) fun x hx => by
    have := (Complex.continuous_im.tendsto _).comp (h.lim (hs hx))
    rwa [(hw x hx).1] at this
  have hv : ∀ x ∈ Ioo u w, f (x : ℂ) = (zf x : ℂ) := fun x hx => by
    have : (𝓝[QH] (x : ℂ)).NeBot := nhds_H_neBot (by simp)
    exact tendsto_nhds_unique (h.lim (hs hx)) (hE.lim x hx)
  obtain ⟨v₀, a1, a2⟩ := exists_between huw
  have h0 : v₀ ∈ Ioo u w := ⟨a1, a2⟩
  obtain ⟨ε, hε, hnear⟩ := wall_near h hL hE hs hv h0 (hw v₀ h0).2
  have hfc : ContinuousOn (fun x : ℝ => f x) (Ioo s t) :=
    h.cont.comp (f := fun x : ℝ => (x : ℂ)) Complex.continuous_ofReal.continuousOn fun x hx => cl_real hx
  have hlim : Tendsto (fun x : ℝ => (f x).re) (𝓝 x₀) (𝓝 (f x₀).re) :=
    (Complex.continuous_re.tendsto _).comp (hfc.continuousAt (isOpen_Ioo.mem_nhds hx)).tendsto
  have hreal : f x₀ = (((f x₀).re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [hy])
  -- positive quotients
  obtain ⟨v₁, hv1w, hv1ε, hv1n, hquo⟩ : ∃ v₁ ∈ Ioo u w, v₁ ∈ Ioo (v₀ - ε) (v₀ + ε) ∧ v₁ ≠ v₀ ∧
      ∀ v ∈ uIcc v₁ x₀, v ≠ v₀ ∧ ∃ ρ : ℝ, 0 < ρ ∧ f v - f v₀ = ρ * ((v : ℂ) - v₀) := by
    have hin : ∀ v ∈ Ioo u w, v ≠ v₀ → ∃ ρ : ℝ, 0 < ρ ∧ f v - f v₀ = ρ * ((v : ℂ) - v₀) := fun v hvw hne => by
      refine ⟨(zf v - zf v₀) / (v - v₀), ?_, ?_⟩
      · rcases lt_or_gt_of_ne hne with h2 | h2
        · exact div_pos_of_neg_of_neg (sub_neg.2 (hE.mono hvw h0 h2)) (sub_neg.2 h2)
        · exact div_pos (sub_pos.2 (hE.mono h0 hvw h2)) (sub_pos.2 h2)
      · have h3 : ((v : ℂ) - v₀) ≠ 0 := sub_ne_zero.2 fun h2 => hne (Complex.ofReal_injective h2)
        rw [hv v hvw, hv v₀ h0]; push_cast; field_simp
    rcases hend with he | he
    · -- the wall is to the right of `x₀`
      obtain ⟨v₁, b1, b2⟩ := exists_between (max_lt h0.1 (show v₀ - ε < v₀ by linarith))
      have hv1 : v₁ ∈ Ioo u w := ⟨(le_max_left _ _).trans_lt b1, b2.trans h0.2⟩
      refine ⟨v₁, hv1, ⟨(le_max_right _ _).trans_lt b1, by linarith⟩, b2.ne, fun v hv' => ?_⟩
      rw [uIcc_of_ge (he ▸ hv1.1.le)] at hv'
      have hvn : v ≠ v₀ := (hv'.2.trans_lt b2).ne
      refine ⟨hvn, ?_⟩
      rcases hv'.1.eq_or_lt with h2 | h2
      · have h3 : (f x₀).re ≤ zf v₁ := by
          refine le_of_tendsto (hlim.mono_left (nhdsWithin_le_nhds (s := Ioi x₀))) ?_
          filter_upwards [Ioo_mem_nhdsGT (show x₀ < v₁ from he ▸ hv1.1)] with y hy
          have hyw : y ∈ Ioo u w := ⟨he ▸ hy.1, hy.2.trans hv1.2⟩
          rw [hv y hyw, Complex.ofReal_re]
          exact (hE.mono hyw hv1 hy.2).le
        have h4 := hE.mono hv1 h0 b2
        have h5 : x₀ - v₀ < 0 := by rw [he]; linarith [h0.1]
        refine ⟨((f x₀).re - zf v₀) / (x₀ - v₀), div_pos_of_neg_of_neg (by linarith) h5, ?_⟩
        have h6 : ((x₀ : ℂ) - v₀) ≠ 0 := by exact_mod_cast h5.ne
        rw [← h2, hreal, hv v₀ h0]; push_cast; field_simp; rw [Complex.ofReal_re]
      · exact hin v ⟨he ▸ h2, hv'.2.trans_lt hv1.2⟩ hvn
    · obtain ⟨v₁, b1, b2⟩ := exists_between (lt_min h0.2 (show v₀ < v₀ + ε by linarith))
      have hv1 : v₁ ∈ Ioo u w := ⟨h0.1.trans b1, b2.trans_le (min_le_left _ _)⟩
      refine ⟨v₁, hv1, ⟨by linarith, b2.trans_le (min_le_right _ _)⟩, b1.ne', fun v hv' => ?_⟩
      rw [uIcc_of_le (he ▸ hv1.2.le)] at hv'
      have hvn : v ≠ v₀ := (b1.trans_le hv'.1).ne'
      refine ⟨hvn, ?_⟩
      rcases hv'.2.eq_or_lt with h2 | h2
      · have h3 : zf v₁ ≤ (f x₀).re := by
          refine ge_of_tendsto (hlim.mono_left (nhdsWithin_le_nhds (s := Iio x₀))) ?_
          filter_upwards [Ioo_mem_nhdsLT (show v₁ < x₀ from he ▸ hv1.2)] with y hy
          have hyw : y ∈ Ioo u w := ⟨hv1.1.trans hy.1, he ▸ hy.2⟩
          rw [hv y hyw, Complex.ofReal_re]
          exact (hE.mono hv1 hyw hy.1).le
        have h4 := hE.mono h0 hv1 b1
        have h5 : 0 < x₀ - v₀ := by rw [he]; linarith [h0.2]
        refine ⟨((f x₀).re - zf v₀) / (x₀ - v₀), div_pos (by linarith) h5, ?_⟩
        have h6 : ((x₀ : ℂ) - v₀) ≠ 0 := by exact_mod_cast h5.ne'
        rw [h2, hreal, hv v₀ h0]; push_cast; field_simp; rw [Complex.ofReal_re]
      · exact hin v ⟨hv1.1.trans_le hv'.1, he ▸ h2⟩ hvn
  have hKs : ∀ v ∈ uIcc v₁ x₀, v ∈ Ioo s t := fun v hv' => ordConnected_Ioo.uIcc_subset (hs hv1w) hx hv'
  have hsubne : ∀ v ∈ uIcc v₁ x₀, ((v : ℂ) - v₀) ≠ 0 := fun v hv' => sub_ne_zero.2 fun h2 => (hquo v hv').1 (Complex.ofReal_injective h2)
  have hDv : ∀ v ∈ uIcc v₁ x₀, ((v₀ : ℂ), (v : ℂ)) ∈ Dm f s t := fun v hv' => by
    refine Or.inr ⟨cl_real (hs h0), cl_real (hKs v hv'), fun h2 => ?_⟩
    obtain ⟨-, ρ, hρ, h3⟩ := hquo v hv'
    simp only at h2
    rw [← h2, sub_self] at h3
    exact mul_ne_zero (by exact_mod_cast hρ.ne') (hsubne v hv') h3.symm
  -- along the wall
  have hΛ0 : Λ ((v₀ : ℂ), (x₀ : ℂ)) = m * (2 * π) := by
    obtain ⟨i, hi⟩ := arg_const (isPreconnected_uIcc (a := v₁) (b := x₀)) (x := fun v : ℝ => Λ ((v₀ : ℂ), (v : ℂ))) (y := fun _ => 0)
      (z := fun v : ℝ => dslope f v₀ v) (hL.cont.comp (f := fun v : ℝ => ((v₀ : ℂ), (v : ℂ))) (by fun_prop) hDv) continuousOn_const
      (fun v hv' => hL.arg _ (hDv v hv')) fun v hv' => by
        obtain ⟨hne, ρ, hρ, h3⟩ := hquo v hv'
        rw [dslope_of_ne _ fun h2 => hne (Complex.ofReal_injective h2), slope_def_field, h3, mul_div_assoc, div_self (hsubne v hv'), mul_one]
        have := argOf_principal (show ((ρ : ℝ) : ℂ) ≠ 0 by exact_mod_cast hρ.ne')
        rwa [Complex.arg_ofReal_of_nonneg hρ.le] at this
    have h2 := hi v₁ left_mem_uIcc
    have h3 := hi x₀ right_mem_uIcc
    rw [h3, ← h2, hnear v₁ hv1ε hv1w hv1n]
  -- through the half-plane
  obtain ⟨hne0, ρ, hρ, hq0⟩ := hquo x₀ right_mem_uIcc
  have hsn := hsubne x₀ right_mem_uIcc
  have hf0 : f v₀ - f x₀ = ρ * ((v₀ : ℂ) - x₀) := by rw [← neg_sub (f x₀), hq0]; ring
  have hsn' : ((v₀ : ℂ) - x₀) ≠ 0 := by rw [← neg_sub]; exact neg_ne_zero.2 hsn
  have hfne : f v₀ - f x₀ ≠ 0 := by rw [hf0]; exact mul_ne_zero (by exact_mod_cast hρ.ne') hsn'
  set W : Set ℂ := insert x₁ (insert (v₀ : ℂ) QH) with hW
  have hWs : W ⊆ cl s t := insert_subset h1 (insert_subset (cl_real (hs h0)) subset_union_left)
  have hWp : IsPreconnected W := N29_7Fin.convex_H.isPreconnected.subset_closure ((subset_insert _ _).trans (subset_insert _ _))
    fun v hv' => H_mem_closure (cl_im (hWs hv'))
  have hWf : ∀ v ∈ W, 0 ≤ (f v - f x₀).im ∧ f v - f x₀ ≠ 0 := by
    have hup : ∀ v : ℂ, 0 < (f v).im → 0 ≤ (f v - f x₀).im ∧ f v - f x₀ ≠ 0 := fun v hv' => by
      have h2 : 0 < (f v - f x₀).im := by rw [Complex.sub_im, hy, sub_zero]; exact hv'
      exact ⟨h2.le, fun h3 => by rw [h3] at h2; simp at h2⟩
    rintro v (rfl | rfl | hv')
    · exact hup _ h1i
    · exact ⟨by rw [Complex.sub_im, hy, (hw v₀ h0).1, sub_zero], hfne⟩
    · exact hup v (hm hv')
  have hWv : ∀ v ∈ W, 0 ≤ (v - x₀).im ∧ v - x₀ ≠ 0 := fun v hv' => by
    refine ⟨by rw [Complex.sub_im, Complex.ofReal_im, sub_zero]; exact cl_im (hWs hv'), fun h2 => (hWf v hv').2 ?_⟩
    rw [sub_eq_zero.1 h2, sub_self]
  have hWD : ∀ v ∈ W, ((x₀ : ℂ), v) ∈ Dm f s t := fun v hv' => Or.inr ⟨cl_real hx, hWs hv', fun h2 => (hWf v hv').2 (by
    simp only at h2; rw [h2, sub_self])⟩
  obtain ⟨i, hi⟩ := arg_const hWp (x := fun v => Λ ((x₀ : ℂ), v)) (y := fun v => (f v - f x₀).arg - (v - x₀).arg)
    (z := fun v => dslope f x₀ v) (hL.cont.comp (f := fun v : ℂ => ((x₀ : ℂ), v)) (by fun_prop) hWD)
    ((contOn_arg.comp ((h.cont.mono hWs).sub continuousOn_const) hWf).sub (contOn_arg.comp (by fun_prop) hWv))
    (fun v hv' => hL.arg _ (hWD v hv')) fun v hv' => by
      rw [dslope_of_ne _ (sub_ne_zero.1 (hWv v hv').2), slope_def_field]
      exact argOf_div (argOf_principal (hWf v hv').2) (argOf_principal (hWv v hv').2)
  have h2 := hi v₀ (by simp [hW])
  rw [hL.symm (cl_real hx) (cl_real (hs h0)) (fun h3 => hfne (by rw [h3, sub_self])), hΛ0, hf0, Complex.arg_real_mul _ hρ, sub_self, zero_add] at h2
  rw [hi x₁ (mem_insert _ _), ← h2]

end IGBlueprint.Lib.N78_Mvr

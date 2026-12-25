import MoT.S13C0A
import MoT.S13C0Def

/-!
# 13.C0: between good walls the domain determines the piece up to a dilation of its chart
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology IGBlueprint

namespace MoT.S13C0

variable {K : Region} {A : Side → Curve} {p p' : Piece}

/-- The change of charts takes no point of the left bank to the right bank. -/
theorem no_cross (hA : NoReverse (A .left) (A .right)) (hp : IsPiece K A p) (hp' : IsPiece K A p')
    {a b c d : ℝ} (hdet : 0 < a * d - b * c)
    (h : ∀ t : ℝ, c * t + d ≠ 0 → p.F (realPt t) = p'.F (realPt ((a * t + b) / (c * t + d)))) :
    ∀ t < 0, (a * t + b) * (c * t + d) ≤ 0 := by
  intro t₀ ht₀
  by_contra hcon
  push Not at hcon
  have hd₀ : c * t₀ + d ≠ 0 := fun h0 => by simp [h0] at hcon
  -- an interval of points `-x` near `t₀` on which everything keeps its sign
  have hop : IsOpen {x : ℝ | 0 < x ∧ 0 < (a * -x + b) * (c * -x + d) ∧
      0 < (c * -x + d) * (c * t₀ + d)} :=
    (isOpen_lt (f := fun _ : ℝ => (0 : ℝ)) (g := fun x => x) (by fun_prop) (by fun_prop)).inter
      ((isOpen_lt (f := fun _ : ℝ => (0 : ℝ)) (g := fun x => (a * -x + b) * (c * -x + d))
        (by fun_prop) (by fun_prop)).inter (isOpen_lt (f := fun _ : ℝ => (0 : ℝ))
        (g := fun x => (c * -x + d) * (c * t₀ + d)) (by fun_prop) (by fun_prop)))
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 hop (-t₀)
    ⟨by linarith, by simpa using hcon, by simpa using mul_self_pos.2 hd₀⟩
  rw [Real.ball_eq_Ioo] at hsub
  obtain ⟨-, hl⟩ := hp.2 .left
  obtain ⟨-, hr⟩ := hp'.2 .right
  obtain ⟨l0, -, l1, lc, lm, li, lf⟩ := hl
  obtain ⟨r0, -, r1, rc, rm, ri, rf⟩ := hr
  let m : ℝ → ℝ := fun x => (a * -x + b) / (c * -x + d)
  have hne : ∀ x ∈ Ioo (-t₀ - ε) (-t₀ + ε), c * -x + d ≠ 0 := fun x hx h0 => by
    have h1 : 0 < (a * -x + b) * (c * -x + d) := (hsub hx).2.1
    rw [h0, mul_zero] at h1; exact lt_irrefl _ h1
  have hm : MapsTo m (Ioo (-t₀ - ε) (-t₀ + ε)) (Ioi 0) := fun x hx => by
    show 0 < (a * -x + b) / (c * -x + d)
    have := (hsub hx).2.1
    rcases lt_or_gt_of_ne (hne x hx) with h1 | h1
    · exact div_pos_of_neg_of_neg (neg_of_mul_pos_left this h1.le) h1
    · exact div_pos (pos_of_mul_pos_left this h1.le) h1
  have hmc : ContinuousOn m (Ioo (-t₀ - ε) (-t₀ + ε)) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) hne
  have hma : StrictAntiOn m (Ioo (-t₀ - ε) (-t₀ + ε)) := fun x hx y hy hxy => by
    show (a * -y + b) / (c * -y + d) < (a * -x + b) / (c * -x + d)
    have h1 : 0 < (c * -x + d) * (c * -y + d) := by
      have h2 := mul_pos (hsub hx).2.2 (hsub hy).2.2
      have h3 : 0 < (c * t₀ + d) * (c * t₀ + d) := mul_self_pos.2 hd₀
      refine pos_of_mul_pos_left (b := (c * t₀ + d) * (c * t₀ + d)) ?_ h3.le
      calc _ < _ := h2
        _ = _ := by ring
    rw [← sub_pos, div_sub_div _ _ (hne x hx) (hne y hy)]
    refine div_pos ?_ h1
    have := mul_pos hdet (sub_pos.2 hxy)
    calc _ < _ := this
      _ = _ := by ring
  have hpos : ∀ x ∈ Ioo (-t₀ - ε) (-t₀ + ε), x ∈ Ioi (0 : ℝ) := fun x hx => (hsub hx).1
  obtain ⟨x, hx, hxne⟩ := hA (-t₀ - ε) (-t₀ + ε) (p.u .left) (fun x => p'.u .right (m x)) (by linarith)
    (lc.mono hpos) (rc.comp hmc hm) (lm.mono hpos)
    (fun x hx y hy hxy => rm (hm hy) (hm hx) (hma hx hy hxy))
    (fun x hx => by
      have : p.u .left x ∈ Ioo (p.a .left) (p.b .left) := li ▸ mem_image_of_mem _ (hpos x hx)
      exact ⟨l0.trans this.1.le, this.2.le.trans l1⟩)
    (fun x hx => by
      have : p'.u .right (m x) ∈ Ioo (p'.a .right) (p'.b .right) := ri ▸ mem_image_of_mem _ (hm hx)
      exact ⟨r0.trans this.1.le, this.2.le.trans r1⟩)
  refine hxne ?_
  rw [← lf x (hpos x hx), ← rf (m x) (hm hx)]
  have := h (-x) (hne x hx)
  simpa [Side.sign, m] using this

/-- If the charts differ by a dilation, the times on a wall which is good differ by the same dilation. -/
theorem times_eq {s : Side} (hA : OnceDense (A s)) (hp : IsPiece K A p) (hp' : IsPiece K A p') {α : ℝ}
    (hα : 0 < α) (h : ∀ t : ℝ, p.F (realPt t) = p'.F (realPt (α * t))) :
    ∀ x > 0, p.u s x = p'.u s (α * x) := by
  obtain ⟨-, l0, -, l1, lc, lm, li, lf⟩ := hp.2 s
  obtain ⟨-, r0, -, r1, rc, rm, ri, rf⟩ := hp'.2 s
  intro x₀ hx₀
  by_contra hne
  have hmul : MapsTo (fun x : ℝ => α * x) (Ioi 0) (Ioi 0) := fun x hx => mul_pos hα hx
  have hg : ContinuousOn (fun x => p'.u s (α * x)) (Ioi 0) := rc.comp (by fun_prop) hmul
  have hev : ∀ᶠ x in 𝓝 x₀, p.u s x ≠ p'.u s (α * x) :=
    ((lc.continuousAt (Ioi_mem_nhds hx₀)).sub (hg.continuousAt (Ioi_mem_nhds hx₀))).eventually_ne
      (sub_ne_zero.2 hne) |>.mono fun _ => sub_ne_zero.1
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 hev
  have hx₁ : x₀ + ε / 2 ∈ Ioi (0 : ℝ) := by show 0 < x₀ + ε / 2; linarith [show 0 < x₀ from hx₀]
  have m0 : p.u s x₀ ∈ Ioo (p.a s) (p.b s) := li ▸ mem_image_of_mem _ hx₀
  have m1 : p.u s (x₀ + ε / 2) ∈ Ioo (p.a s) (p.b s) := li ▸ mem_image_of_mem _ hx₁
  obtain ⟨t, ht, hu⟩ := hA _ _ (l0.trans m0.1.le) (lm hx₀ hx₁ (by linarith)) (m1.2.le.trans l1)
  obtain ⟨x, hx, rfl⟩ : t ∈ p.u s '' Ioi 0 := li ▸ ⟨m0.1.trans ht.1, ht.2.trans m1.2⟩
  have h1 : x₀ < x := (lm.lt_iff_lt hx₀ hx).1 ht.1
  have h2 : x < x₀ + ε / 2 := (lm.lt_iff_lt hx hx₁).1 ht.2
  have hx' : p'.u s (α * x) ∈ Ioo (p'.a s) (p'.b s) := ri ▸ mem_image_of_mem _ (hmul hx)
  refine hb (y := x) (by rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith)
    (hu _ ⟨r0.trans hx'.1.le, hx'.2.le.trans r1⟩ ?_).symm
  rw [← rf _ (hmul hx), ← lf x hx, h]
  congr 2
  ring

/-- **The domain determines the piece up to a dilation of the chart**: two pieces between good walls with the
same domain have the same times at their marks, and their charts and bank times differ by one dilation. -/
theorem determined (hA : GoodWalls A) (hp : IsPiece K A p) (hp' : IsPiece K A p') (hU : p.U = p'.U)
    (hK : pole ∉ K) :
    ∃ α : ℝ, 0 < α ∧ (∀ z ∈ H, p.F (pt z) = p'.F (pt (α * z))) ∧
      (∀ t : ℝ, p.F (realPt t) = p'.F (realPt (α * t))) ∧
      (∀ s, ∀ x > 0, p.u s x = p'.u s (α * x)) ∧ p.a = p'.a ∧ p.b = p'.b := by
  have hpU : pole ∉ p.U := by
    obtain ⟨z, -, e⟩ := hp.1
    exact fun h => hK (connectedComponentIn_subset _ _ (e ▸ h)).1
  obtain ⟨a, b, c, d, hdet, h1, h2⟩ := exists_mobius (hp.2 .left).1 (hU ▸ (hp'.2 .left).1) hpU
  have h3 := no_cross hA.along hp hp' hdet h2
  have h4 : ∀ t > 0, 0 ≤ (a * t + b) * (c * t + d) := by
    intro t ht
    by_contra hcon
    push Not at hcon
    have hd : c * t + d ≠ 0 := fun h0 => by simp [h0] at hcon
    have hdet' : 0 < d * a - -b * -c := by linarith
    have h5 := no_cross hA.along hp' hp hdet' (fun s hs => ?_) ((a * t + b) / (c * t + d))
      (div_neg_iff.2 (by rcases mul_neg_iff.1 hcon with h | h <;> tauto))
    · have e1 : d * ((a * t + b) / (c * t + d)) + -b = (a * d - b * c) * t / (c * t + d) := by
        rw [mul_div_assoc', div_add' _ _ _ hd]; congr 1; ring
      have e2 : -c * ((a * t + b) / (c * t + d)) + a = (a * d - b * c) / (c * t + d) := by
        rw [mul_div_assoc', div_add' _ _ _ hd]; congr 1; ring
      rw [e1, e2, div_mul_div_comm] at h5
      have : 0 < (a * d - b * c) * t * (a * d - b * c) / ((c * t + d) * (c * t + d)) :=
        div_pos (mul_pos (mul_pos hdet ht) hdet) (mul_self_pos.2 hd)
      linarith
    · have e1 : c * ((d * s + -b) / (-c * s + a)) + d = (a * d - b * c) / (-c * s + a) := by
        rw [mul_div_assoc', div_add' _ _ _ hs]; congr 1; ring
      have e2 : a * ((d * s + -b) / (-c * s + a)) + b = (a * d - b * c) * s / (-c * s + a) := by
        rw [mul_div_assoc', div_add' _ _ _ hs]; congr 1; ring
      rw [h2 _ (by rw [e1]; exact div_ne_zero hdet.ne' hs), e1, e2]
      rw [div_div_div_cancel_right₀ hs, mul_div_cancel_left₀ _ hdet.ne']
  obtain ⟨rfl, rfl, hα⟩ := mobius_dilation hdet h3 h4
  have hd : d ≠ 0 := fun h => by simp [h] at hα
  have h5 : ∀ t : ℝ, p.F (realPt t) = p'.F (realPt (a / d * t)) := fun t => by
    rw [h2 t (by simpa using hd), add_zero, zero_mul, zero_add, div_mul_eq_mul_div]
  have h6 := fun s => times_eq (hA.once s) hp hp' hα h5
  have h7 : ∀ s, Ioo (p.a s) (p.b s) = Ioo (p'.a s) (p'.b s) := fun s => by
    obtain ⟨-, -, -, -, -, -, li, -⟩ := hp.2 s
    obtain ⟨-, -, -, -, -, -, ri, -⟩ := hp'.2 s
    rw [← li, ← ri]
    ext t
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨a / d * x, mul_pos hα hx, (h6 s x hx).symm⟩
    · rintro ⟨x, hx, rfl⟩
      refine ⟨(a / d)⁻¹ * x, mul_pos (inv_pos.2 hα) hx, ?_⟩
      rw [h6 s _ (mul_pos (inv_pos.2 hα) hx), mul_inv_cancel_left₀ hα.ne']
  refine ⟨a / d, hα, fun z hz => ?_, h5, h6, funext fun s => ?_, funext fun s => ?_⟩
  · rw [h1 z hz]; congr 2; push_cast; simp; ring
  · rw [← csInf_Ioo (hp.2 s).2.2.1, h7 s, csInf_Ioo (hp'.2 s).2.2.1]
  · rw [← csSup_Ioo (hp.2 s).2.2.1, h7 s, csSup_Ioo (hp'.2 s).2.2.1]

end MoT.S13C0

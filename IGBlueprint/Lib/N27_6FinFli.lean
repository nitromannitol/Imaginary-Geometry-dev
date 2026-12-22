import IGBlueprint.Lib.N27_6FinFlk

/-!
# Node 27.6: the index of the turning along the flank

`Flk.pairs`: on a short piece of the flank the turning of the sector is the argument of the arm, up to one index. That this
index is minus the terminal index of the arm is `Flk.index` in the next file.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N27_6Fin

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N2_2Integrand
open IGBlueprint.Lib.N25_6Fin (Alive posAt)
open IGBlueprint.Lib.N27_1Fin hiding argOf_diff argOf_arg argOf_im Wall Rig nst mem_H
open IGBlueprint.Lib.N28_2Fin (isOpen_alive)

variable {p : Seed} {U : Window} {m : ℂ → ℝ} {W : WallCollar} {γ : Ray} {j : ℤ} {x R : ℝ} {e : Side} {S : Sector} {α : ℂ → ℝ}
  {ω : ℝ → ℝ} {f : ℂ → ℂ}

/-- The point of the flank at distance `w` from the landing. -/
def fp (e : Side) (w : ℝ) : ℂ := ((e.sign * w : ℝ) : ℂ)

theorem fp_cont (e : Side) : Continuous (fp e) := by unfold fp; fun_prop

theorem fp_inj {e : Side} {u v : ℝ} (h : fp e u = fp e v) : u = v := by
  have h1 := Complex.ofReal_injective h
  have h2 : e.sign * (e.sign * u) = e.sign * (e.sign * v) := by rw [h1]
  rwa [← mul_assoc, ← mul_assoc, sign_sq, one_mul, one_mul] at h2

theorem fp_mem (e : Side) {R w : ℝ} (h : w ∈ Ioo 0 R) : fp e w ∈ closure (halfDisk R) :=
  real_mem (by rw [sign_abs, abs_of_pos h.1]; exact h.2)

theorem fp_arg {e : Side} {u v : ℝ} (h : u < v) : ArgOf (e.select 0 π) (fp e u - fp e v)⁻¹ := by
  have h1 : (fp e u - fp e v)⁻¹ = (((e.sign * (u - v))⁻¹ : ℝ) : ℂ) := by unfold fp; push_cast; ring
  have h2 : (fp e u - fp e v)⁻¹ ≠ 0 := inv_ne_zero (sub_ne_zero.2 fun h' => h.ne (fp_inj h'))
  have h3 := N29_7Fin.argOf_principal h2
  convert h3 using 1
  rw [h1]
  cases e
  · show (0 : ℝ) = _
    rw [Complex.arg_ofReal_of_nonneg]
    simp only [Side.sign, neg_mul, one_mul]
    exact inv_nonneg.2 (by linarith)
  · show π = _
    rw [Complex.arg_ofReal_of_neg]
    simp only [Side.sign, one_mul]
    exact inv_lt_zero.2 (by linarith)

theorem dd_exp_mul {u w : ℂ} (h : u ≠ w) : (w - u) * N4_2.dd Complex.exp u w = Complex.exp w - Complex.exp u := by
  unfold N4_2.dd
  rw [ite_eq_right h]
  have h1 : u - w ≠ 0 := sub_ne_zero.2 h
  field_simp
  ring

/-- The argument of the arm between two times. -/
theorem arm_argOf (hW : W.good p U m) (hN : N28_2Fin.Fine U γ) (F : Flk W U γ j e R f ω) {u v : ℝ} (hu : u ∈ Ioo 0 R)
    (hv : v ∈ Ioo 0 R) (huv : u < v) (hosc : |(lg U γ (ω u) - lg U γ (ω v)).im| < π) :
    ArgOf ((W.arm U p γ j).arg (ω v) (ω u)) (f (fp e u) - f (fp e v)) := by
  have ha := F.alive u hu
  have hb := F.alive v hv
  have hlt := F.anti hu hv huv
  obtain ⟨⟨-, h1⟩, -⟩ := (hN.logArc 0).spec
  have h2 := h1 (ω v, ω u) ⟨hb, ha, hlt⟩
  have hne : lg U γ (ω v) ≠ lg U γ (ω u) := fun h => hlt.ne ((hN.logArc 0).inj hb ha h)
  have h3 := N27_1Q5.argOf_expTurn (u := lg U γ (ω v)) (w := lg U γ (ω u)) hosc
  have h4 := N29_1.argOf_product h2 h3
  have hfu : f (fp e u) = W.inv (posAt U γ (ω u)) := F.pos u hu
  have hfv : f (fp e v) = W.inv (posAt U γ (ω v)) := F.pos v hv
  have hpne : posAt U γ (ω u) ≠ posAt U γ (ω v) := fun h => by
    have := h4.1
    have h5 := dd_exp_mul hne
    rw [lg_exp hN ha, lg_exp hN hb, h, sub_self] at h5
    exact this h5
  have hzne : f (fp e v) ≠ f (fp e u) := fun h => hpne (by
    have a1 := F.val u hu
    have a2 := F.val v hv
    unfold fp at h
    rw [← a1, ← a2, h])
  have h6 := (hW.2.2.1.2 _ (F.mem v hv) _ (F.mem u hu) hzne).1
  have h7 := N29_7Fin.argOf_div h4 h6
  rw [arm_arg hN hb ha, ← hfu, ← hfv, N29_1.argOf_add_int_mul]
  have h8 : (lg U γ (ω u) - lg U γ (ω v)) * N4_2.dd Complex.exp (lg U γ (ω v)) (lg U γ (ω u)) =
      posAt U γ (ω u) - posAt U γ (ω v) := by
    rw [dd_exp_mul hne, lg_exp hN ha, lg_exp hN hb]
  have h9 : posAt U γ (ω u) - posAt U γ (ω v) ≠ 0 := sub_ne_zero.2 hpne
  have h10 : f (fp e u) - f (fp e v) ≠ 0 := sub_ne_zero.2 hzne.symm
  have h11 : (lg U γ (ω u) - lg U γ (ω v)) * N4_2.dd Complex.exp (lg U γ (ω v)) (lg U γ (ω u)) /
      ((W.f (f (fp e u)) - W.f (f (fp e v))) / (f (fp e u) - f (fp e v))) = f (fp e u) - f (fp e v) := by
    have b1 : W.f (f (fp e u)) = posAt U γ (ω u) := F.val u hu
    have b2 : W.f (f (fp e v)) = posAt U γ (ω v) := F.val v hv
    rw [h8, b1, b2]; field_simp
  rw [← h11]
  exact h7

/-- Continuity of the argument of the arm. -/
theorem arm_arg_cont (hW : W.good p U m) (hN : N28_2Fin.Fine U γ) (F : Flk W U γ j e R f ω) (hf : ContinuousOn f (closure (halfDisk R)))
    {O : Set ℝ} (hO : O ⊆ Ioo 0 R) (hosc : ∀ u ∈ O, ∀ v ∈ O, |(lg U γ (ω u) - lg U γ (ω v)).im| < π) :
    ContinuousOn (fun q : ℝ × ℝ => (W.arm U p γ j).arg (ω q.2) (ω q.1)) {q | (q.1 ∈ O ∧ q.2 ∈ O) ∧ q.1 < q.2} := by
  set P : Set (ℝ × ℝ) := {q | (q.1 ∈ O ∧ q.2 ∈ O) ∧ q.1 < q.2} with hP
  have c1 : ContinuousOn (fun q : ℝ × ℝ => ω q.1) P := F.cont.comp continuousOn_fst fun q hq => hO hq.1.1
  have c2 : ContinuousOn (fun q : ℝ × ℝ => ω q.2) P := F.cont.comp continuousOn_snd fun q hq => hO hq.1.2
  have l1 : ContinuousOn (fun q : ℝ × ℝ => lg U γ (ω q.1)) P := (lg_cont hN).comp c1 fun q hq => F.alive _ (hO hq.1.1)
  have l2 : ContinuousOn (fun q : ℝ × ℝ => lg U γ (ω q.2)) P := (lg_cont hN).comp c2 fun q hq => F.alive _ (hO hq.1.2)
  have g1 : ContinuousOn (fun q : ℝ × ℝ => f (fp e q.1)) P := hf.comp ((fp_cont e).comp_continuousOn continuousOn_fst)
    fun q hq => fp_mem e (hO hq.1.1)
  have g2 : ContinuousOn (fun q : ℝ × ℝ => f (fp e q.2)) P := hf.comp ((fp_cont e).comp_continuousOn continuousOn_snd)
    fun q hq => fp_mem e (hO hq.1.2)
  obtain ⟨⟨h1, -⟩, -⟩ := (hN.logArc 0).spec
  have a1 := h1.comp (f := fun q : ℝ × ℝ => (ω q.2, ω q.1)) (c2.prodMk c1)
    fun q hq => ⟨F.alive _ (hO hq.1.2), F.alive _ (hO hq.1.1), F.anti (hO hq.1.1) (hO hq.1.2) hq.2⟩
  have a2 := N27_1Q5.expTurn_cont l2 l1 fun q hq => hosc _ hq.1.1 _ hq.1.2
  have a3 := hW.2.2.1.1.comp (f := fun q : ℝ × ℝ => (f (fp e q.2), f (fp e q.1))) (g2.prodMk g1) fun q hq =>
    ⟨F.mem _ (hO hq.1.2), F.mem _ (hO hq.1.1), fun h => by
      have h2 : posAt U γ (ω q.2) = posAt U γ (ω q.1) := by
        rw [← F.val _ (hO hq.1.2), ← F.val _ (hO hq.1.1)]; exact congrArg W.f h
      have h3 := arm_argOf (p := p) hW hN F (hO hq.1.1) (hO hq.1.2) hq.2 (hosc _ hq.1.1 _ hq.1.2)
      exact h3.1 (sub_eq_zero.2 h.symm)⟩
  refine (((a1.add a2).sub a3).add (continuousOn_const (c := (j : ℝ) * fullTurn))).congr fun q hq => ?_
  have hfu : f (fp e q.1) = W.inv (posAt U γ (ω q.1)) := F.pos _ (hO hq.1.1)
  have hfv : f (fp e q.2) = W.inv (posAt U γ (ω q.2)) := F.pos _ (hO hq.1.2)
  show (W.arm U p γ j).arg (ω q.2) (ω q.1) = _
  rw [arm_arg hN (F.alive _ (hO hq.1.2)) (F.alive _ (hO hq.1.1)), ← hfu, ← hfv]
  rfl

/-- **The index on a short piece.** -/
theorem Flk.pairs (F : Flk W U γ j e S.r S.f ω) (hW : W.good p U m) (hN : N28_2Fin.Fine U γ)
    (hS : W.sector U p γ j x e S α) {a b : ℝ} (hO : Ioo a b ⊆ Ioo 0 S.r)
    (hosc : ∀ u ∈ Ioo a b, ∀ v ∈ Ioo a b, |(lg U γ (ω u) - lg U γ (ω v)).im| < π) :
    ∃ n : ℤ, ∀ u ∈ Ioo a b, ∀ v ∈ Ioo a b, u < v →
      S.turn (fp e v) (fp e u) = (W.arm U p γ j).arg (ω v) (ω u) + e.select 0 π + n * fullTurn := by
  obtain ⟨-, -, hT, hSi, hSc, -⟩ := hS
  set P : Set (ℝ × ℝ) := {q | (q.1 ∈ Ioo a b ∧ q.2 ∈ Ioo a b) ∧ q.1 < q.2} with hP
  have hPc : Convex ℝ P := by
    have h1 : P = (Ioo a b ×ˢ Ioo a b) ∩ {q : ℝ × ℝ | q.1 < q.2} := rfl
    rw [h1]
    refine ((convex_Ioo a b).prod (convex_Ioo a b)).inter ?_
    intro q hq r hr s t hs ht hst
    have h2 : q.1 < q.2 := hq
    have h3 : r.1 < r.2 := hr
    show s * q.1 + t * r.1 < s * q.2 + t * r.2
    rcases hs.eq_or_lt with h | h
    · subst h; have : t = 1 := by linarith
      subst this; linarith
    · nlinarith [mul_lt_mul_of_pos_left h2 h, mul_le_mul_of_nonneg_left h3.le ht]
  obtain ⟨n, hn⟩ := N29_7Fin.arg_const hPc.isPreconnected (x := fun q => S.turn (fp e q.2) (fp e q.1))
    (y := fun q => (W.arm U p γ j).arg (ω q.2) (ω q.1) + e.select 0 π)
    (z := fun q => (S.f (fp e q.1) - S.f (fp e q.2)) / (fp e q.1 - fp e q.2))
    (hT.1.comp (f := fun q : ℝ × ℝ => (fp e q.2, fp e q.1))
      (((fp_cont e).comp_continuousOn continuousOn_snd).prodMk ((fp_cont e).comp_continuousOn continuousOn_fst))
      fun q hq => ⟨fp_mem e (hO hq.1.2), fp_mem e (hO hq.1.1), fun h => hq.2.ne (fp_inj h).symm⟩)
    ((arm_arg_cont hW hN F hSc hO hosc).add continuousOn_const)
    (fun q hq => (hT.2 _ (fp_mem e (hO hq.1.2)) _ (fp_mem e (hO hq.1.1)) fun h => hq.2.ne (fp_inj h).symm).1)
    (fun q hq => by
      rw [div_eq_mul_inv]
      exact N29_1.argOf_product (arm_argOf hW hN F (hO hq.1.1) (hO hq.1.2) hq.2 (hosc _ hq.1.1 _ hq.1.2)) (fp_arg hq.2))
  exact ⟨n, fun u hu v hv huv => hn (u, v) ⟨⟨hu, hv⟩, huv⟩⟩

theorem fullTurn_pos : 0 < fullTurn := by unfold fullTurn; positivity

theorem turn_int {a b : ℤ} (h : (a : ℝ) * fullTurn = b * fullTurn) : a = b := by
  exact_mod_cast mul_right_cancel₀ fullTurn_pos.ne' h

/-- The clock runs to the end. -/
theorem Flk.late (F : Flk W U γ j e R f ω) (hR : 0 < R) (hN : N28_2Fin.Fine U γ) : Tendsto ω (𝓝[>] 0) (late (Alive U γ)) := by
  intro A hA
  obtain ⟨T₀, hT₀, hnear⟩ := F.near R hR
  obtain ⟨a, ha, h1⟩ := (N43_2Fin.mem_late ⟨T₀, hT₀⟩).1 hA
  have hNB := late_nebot hN hT₀
  obtain ⟨c, ⟨hc, hac⟩, -, hTc⟩ := hNB.nonempty_of_mem (Filter.inter_mem (N25_6Fin.late_mem ha) (N25_6Fin.late_mem hT₀))
  obtain ⟨w₀, hw₀, -, he⟩ := hnear c hc hTc
  have h5 : ∀ᶠ w in 𝓝[>] (0 : ℝ), w ∈ Ioo 0 w₀ := Ioo_mem_nhdsGT hw₀.1
  rw [mem_map]
  filter_upwards [h5] with w hw
  have hw' : w ∈ Ioo 0 R := ⟨hw.1, hw.2.trans hw₀.2⟩
  refine h1 ⟨F.alive w hw', ?_⟩
  have := F.anti hw' hw₀ hw.2
  rw [he] at this
  exact lt_trans (show a < c from hac) this

end IGBlueprint.Lib.N27_6Fin

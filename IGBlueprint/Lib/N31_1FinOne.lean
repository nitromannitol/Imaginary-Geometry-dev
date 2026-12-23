import IGBlueprint.Lib.N31_1FinRec
import IGBlueprint.Lib.N31_1FinTrl
import IGBlueprint.Lib.N31_1FinM
import IGBlueprint.Lib.N31_1FinN1

/-!
# Node 31.1: one window with a good model landing gives a trial

`trial_of_sees`: the ray `b` from `0` has the record of `e`, and `y` is the seat of a window at a bank of `e`. If the helper
ray from the seat sees through the window a model ray which lands at the wall off the bad points, then the helper is a
trial with gap zero for `b` stopped at the capacity time `0`, inside the disc which contains the windows.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.Lib.N31_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N27_1Fin (Bk ph Ar hdk Sees Lands Reads)
open IGBlueprint.Lib.N29_7Fin (Psi Vis)

/-- The points of the model line over the points of the bank which are not isolated visits. -/
def badx (d : Side) (e : PlaneRay) (y : ℂ) : Set ℝ := {x | y.re + y.im * x ∈ Bk d e 0 ∧ ¬ Iso e 0 (y.re + y.im * x)}

variable {k θ Λ : ℝ} {d : Side} {e b : PlaneRay} {y : ℂ}

theorem badx_null (ha : 0 < y.im) (h : volume {t ∈ Bk d e 0 | ¬ Iso e 0 t} = 0) : volume (badx d e y) = 0 := by
  have h1 : badx d e y = (fun x : ℝ => y.im * x) ⁻¹' ((fun x : ℝ => y.re + x) ⁻¹' {t ∈ Bk d e 0 | ¬ Iso e 0 t}) := rfl
  rw [h1, Real.volume_preimage_mul_left ha.ne', measure_preimage_add, h, mul_zero]

/-- The plane ray is the receiver, up to every time. -/
theorem reads_seq (hb : Nice b) (hf : N29_7Fin.Fine b) (i : ℤ) (q : ℝ) :
    Reads ⊤ 0 (b.addIndex i).sequence (b.addIndex i) q := by
  have ht : around (⊤ : Window) (0 : ℂ) = ⊤ := N25_1Fin.around_top rfl 0
  refine ⟨hb.fine i 0, ?_, fun t _ => ?_⟩
  · rw [ht]; exact N29_1.live_sequence hf.log.toTipProps i q
  · rw [ht, N29_1.logPath_sequence hf.log.toTipProps i t, N29_1.tipLog_addIndex]

theorem trial_of_sees (hk : flowing k) (hrec : e.absolute 0 = b.absolute 0) (hb : Nice b) (hf : N29_7Fin.Fine b)
    (i : ℤ) (h : Win0 Λ d e y.re y.im) {C : ℝ}
    (hC : ∀ u : ℂ, Vis e 0 u → u.im ≤ 2 → cexp (Psi e 0 u) ∈ ball (0 : ℂ) C) {w : ℂ} {γ' g : Ray}
    (hγ : N28_2Fin.Fine (around ⊤ w) γ') (hg : N28_2Fin.Fine (around hWin I) g) (hL : Lands k d (univ \ badx d e y) g)
    (hS : Sees k ⊤ w θ (hCap 2) (wf e y.re y.im) (fun v => wa e y.re y.im v + i * (2 * π)) g γ') :
    (Passage.ray ⊤ 0 (b.addIndex i).sequence k θ).trial (Passage.ray ⊤ w γ' k θ) k d 0 (ball 0 C) := by
  have ha := h.pos
  have h4 := h.four
  have hbk : ∀ x : ℝ, |x| ≤ 4 * y.im → y.re + x ∈ Bk d e 0 := fun x hx =>
    h.bank x (hx.trans (mul_le_mul_of_nonneg_right h.big ha.le))
  have hbase : ∀ x ∈ Ioo (-(2 * y.im)) (2 * y.im), (y.re - i * (2 * π)) + x ∈ Bk d (b.addIndex i) 0 := fun x hx => by
    rw [bk_tr hrec i d, show y.re - i * (2 * π) + x + i * (2 * π) = y.re + x by ring]
    exact hbk x (abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  refine bankTrial hk (N := {t | t ∈ Bk d (b.addIndex i) 0 ∧ ¬ Iso (b.addIndex i) 0 t}) (y₀ := y.re - i * (2 * π))
    (a := y.im) (reads_seq hb hf i 0) (hf.addIndex i) hγ hg ha (by linarith) hbase
    (fun t ht => by_contra fun hn => ht.2 ⟨ht.1, hn⟩) isOpen_ball (fun _ _ => trivial) (fun v hv => ?_)
    (N31_1FinN1.Lands.mono (fun x hx => ?_) hL) ?_
  · rw [ph_tr hrec i, add_zero]
    refine hC _ ?_ ?_
    · rcases hv.1.eq_or_lt with h0 | h0
      · obtain ⟨T, hT⟩ := N27_1Fin.exists_times h.fine 0
        have hre : v = ((v.re : ℝ) : ℂ) := Complex.ext rfl (by rw [Complex.ofReal_im]; exact h0.symm)
        have h1 : |v.re| ≤ 4 * y.im := (Complex.abs_re_le_norm v).trans (by linarith [hv.2])
        have h2 := (hT.1 (y.re + v.re) (N27_1Fin.bk_sub (hbk v.re h1))).1
        rw [hre]
        push_cast at h2
        exact h2
      · refine N29_7Fin.vis_of_pos h.fine.gen 0 ?_
        rw [Complex.add_im, Complex.ofReal_im, zero_add]; exact h0
    · rw [Complex.add_im, Complex.ofReal_im, zero_add]
      have := (Complex.abs_im_le_norm v).trans hv.2.le
      linarith [(abs_le.1 this).2]
  · refine fun hn => hx.2 ?_
    have e1 : y.re - i * (2 * π) + y.im * x + i * (2 * π) = y.re + y.im * x := by ring
    have h1 := (bk_tr hrec i d _).1 hn.1
    have h2 := fun hh => hn.2 ((iso_tr hrec i _).2 hh)
    rw [e1] at h1 h2
    exact ⟨h1, h2⟩
  · have hff : (fun u : ℂ => ph (b.addIndex i) 0 (y.re - i * (2 * π)) (y.im * u) + 0) = wf e y.re y.im := by
      funext u; rw [ph_tr hrec i, add_zero]; rfl
    have hI : Ar (b.addIndex i) 0 (y.re - i * (2 * π)) (y.im * I) (y.im * I) = wa e y.re y.im I + i * (2 * π) :=
      ar_tr h.fine.gen hrec i y.re (by rw [Complex.im_ofReal_mul, Complex.I_im, mul_one]; exact ha)
    rw [hff]
    obtain ⟨ω, h1, h2, h3, h4, h5, G, g1, g2, g3, g5⟩ := hS
    exact ⟨ω, h1, h2, h3, h4, h5, G, g1, g2, g3.trans hI.symm, g5⟩

end IGBlueprint.Lib.N31_1Fin

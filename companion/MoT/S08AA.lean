import IGBlueprint.S05
import IGBlueprint.Lib.N7_2FinMeas
import IGBlueprint.Lib.N42_1FinFine
import MoT.Anc8Def

/-!
# Piece 8a, part A: the contacts of the chord are the zeros of the gap

`Chord a`: the almost sure facts about the chord (`ae_chord`). From them, without probability:
`zeros_eq` (contacts are zeros, for all times at once) and `strictMono_re`.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal

namespace MoT.S08A

open Anc8
open InteractingSLE.MartChar.RealFlow (rightImg Alive)

/-- The chord in good position: regular, simple, of infinite lifetime, off the negative ray (`Shore`), and the force
point is the image of `0⁺`. -/
structure Chord (a : Stage) : Prop where
  shore : N7_2Fin.Shore a .left
  force : ∀ t : ℝ≥0, a.V .right 0 t = rightImg a.toDrive.realDriver 0 t

theorem ae_chord {k w : ℝ} (hk0 : 0 < k) (hk : k < 4) (hw : 0 < w) :
    ∀ᵐ a ∂stageLaw k (.one .right 0 (w - 2)), Chord a := by
  have hko : ordinary k := ⟨hk0, hk.le⟩
  have hl : (Word.one .right 0 (w - 2)).legal := N23_1.legal_one_of_side (mem_insert _ _) (by linarith)
  have hav : ∀ᵐ c ∂chordal k (.one .right 0 (w - 2)), Disjoint c.trace Side.left.physicalRay := by
    have h := n5_1 k (.one .right 0 (w - 2)) .left (Iio 0) 0 hko (N5_2.ready_of_legal hl)
      ⟨isOpen_Iio, isConnected_Iio, fun x hx => by simpa [Side.ray, Side.sign] using hx,
        fun x _ => Finset.sum_eq_zero fun i _ => absurd i.2 (by simp [Word.atSide, Word.one, Side.select])⟩ (by unfold avoid; linarith)
    filter_upwards [h] with c hc
    refine disjoint_left.2 ?_
    rintro _ h1 ⟨x, hx, rfl⟩
    exact disjoint_left.1 hc h1 (by simpa [Side.ray, Side.sign] using hx)
  filter_upwards [N7_2Fin.ae_shore hko hl hav] with a ⟨hs, ht, _⟩
  refine ⟨hs, fun t => ?_⟩
  exact N42_1Fin.right_img hs.cont hs.zero ht (hs.lt t) (⟨0, by simp [Word.one, Side.select]⟩ : Fin (Word.one .right 0 (w - 2)).right.length)

variable {a : Stage}

theorem real_eq {t : ℝ≥0} (ht : (a.η t).im = 0) : a.η t = ((a.η t).re : ℂ) :=
  Complex.ext (by simp) (by simp [ht])

variable (h : Chord a)
include h

theorem Chord.cont : Continuous a.η := N2_5.continuous_eta_of_generated h.shore.gen

theorem Chord.inj : Function.Injective a.η := fun s t e => h.shore.simple.1 (h.shore.lt s) (h.shore.lt t) e

theorem Chord.start : a.η 0 = 0 := h.shore.gen.1.1

theorem Chord.im_nonneg (t : ℝ≥0) : 0 ≤ (a.η t).im := h.shore.gen.2.1 t (h.shore.lt t).le

theorem Chord.re_nonneg {t : ℝ≥0} (ht : (a.η t).im = 0) : 0 ≤ (a.η t).re := by
  by_contra! hn
  exact h.shore.not_mem (r := (a.η t).re) (by simpa [Side.ray, Side.sign] using hn) t (real_eq ht)

theorem Chord.re_pos {t : ℝ≥0} (h0 : 0 < t) (ht : (a.η t).im = 0) : 0 < (a.η t).re := by
  refine lt_of_le_of_ne (h.re_nonneg ht) fun e => h0.ne' (h.inj ?_)
  rw [real_eq ht, ← e, h.start, Complex.ofReal_zero]

/-- The chord is strictly increasing on its real contacts. -/
theorem Chord.re_lt {s t : ℝ≥0} (hst : s < t) (hs : (a.η s).im = 0) (ht : (a.η t).im = 0) :
    (a.η s).re < (a.η t).re := by
  have h0 : 0 < t := bot_le.trans_lt hst
  obtain ⟨e, h1, h2, h3⟩ := h.shore.simple.2.1 t h0 (h.shore.lt t) ht
  have := h.re_pos h0 ht
  cases e with
  | left => simp only [Side.ray, Side.sign, mem_ofPred_eq] at h2; linarith
  | right => simpa [Side.sign] using h3 s hst hs

/-- **The contacts with the real line are the zeros of the gap, for all times at once.** -/
theorem Chord.zeros_eq : zeros a = {t | (a.η t).im = 0} := by
  have hU := h.shore.cW
  have hU0 : N7_2Fin.drR a 0 = 0 := by simp [N7_2Fin.drR, h.shore.zero]
  ext t
  show a.V .right 0 t = a.W t ↔ (a.η t).im = 0
  rw [h.force t]
  rcases eq_or_lt_of_le (zero_le : 0 ≤ t) with rfl | h0
  · have h1 : rightImg (N7_2Fin.drR a) 0 0 = 0 := InteractingSLE.MartChar.RealFlow.rightImg_zero hU hU0 le_rfl
    simp only [h.start, Complex.zero_im, iff_true, h.shore.zero]
    exact_mod_cast h1
  constructor
  · intro e
    by_contra hne
    exact InteractingSLE.Restart.RetAux79.rightImg_ne_driver_of_tip_mem_H h.shore.cont h.shore.zero h.shore.gen.1 h0
      (h.shore.lt t).le (lt_of_le_of_ne (h.im_nonneg t) (Ne.symm hne)) 0 e
  · intro ht
    have hT : InteractingSLE.IsLoewnerTraceLT (N7_2Fin.drR a) t (fun r => a.η r.toNNReal) :=
      InteractingSLE.GB7a.isLoewnerTraceLT_of_agree h.shore.gen.1 (h.shore.lt t).le fun _ _ _ => rfl
    have h0' : (0 : ℝ) < t := h0
    have key := InteractingSLE.Theorem14.GW2Bh.rightImg_zero_eq_of_alive_tip hU hU0 h0' hT
      (h.cont.comp continuous_real_toNNReal).continuousOn (by simpa using ht) (x₀ := (a.η t).re) (h.re_pos h0 ht) (by simp)
      fun s hs => InteractingSLE.Theorem14.GW2Bh.alive_of_traceLT_off hU hU0 hT hs.1 hs.2 (h.re_pos h0 ht) fun r hr x hx e => by
        have h1 : r.toNNReal < t := (Real.toNNReal_lt_iff_lt_coe hr.1).2 (hr.2.trans_lt hs.2)
        have h2 : a.η r.toNNReal = x := e
        have h3 := h.re_lt h1 (by rw [h2]; simp) ht
        rw [h2, Complex.ofReal_re] at h3
        linarith
    rw [show a.toDrive.realDriver = N7_2Fin.drR a from rfl, key]; simp [N7_2Fin.drR]

end MoT.S08A

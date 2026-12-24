import IGBlueprint.Lib.N79_1FedBegInv
import IGBlueprint.Lib.N79_1FedBegLch
import IGBlueprint.Lib.N79_1Edge
import IGBlueprint.Lib.N37_3Opening

/-!
# `BeginStep` of node 79.1: the law of the field

`field_abs`: the field of `w`, read by `Φ` in the half disc, has a law which is absolutely continuous with respect to the field of the steps.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N79_1FedBeg

open IGBlueprint
open IGBlueprint.AnnularCut (halfDisc)
open IGBlueprint.Lib.N6_3Nest (semiNest)
open IGBlueprint.Lib.N79_1Fed (Cht Back)
open IGBlueprint.Lib.N79_1Edge (halfBall)
open IGBlueprint.Lib.N79_1PosSta (halfDisc_eq mem_half)

variable {Υ Φ : ℂ → ℂ} {a α : ℂ → ℝ} {δ c ε r s y q v₁ v₂ : ℝ} {b : Steps} {w : Word}

/-- The sign of the real point of `Φ`. -/
theorem side (h : Cht Υ 0 δ) (h0 : Υ 0 = ((-y : ℝ) : ℂ)) {x t : ℝ} (hx : |x| < δ) (e : Υ x = t) : (x < 0 ↔ t < -y) ∧ (x = 0 ↔ t = -y) := by
  have hs : 0 < δ / 4 := by linarith [h.pos]
  have hG := gee_flt h h0 hs (by linarith : 4 * (δ / 4) ≤ δ)
  have hx4 : x / (δ / 4) ∈ Ioo (-4 : ℝ) 4 := by
    rw [mem_Ioo, ← abs_lt, abs_div, abs_of_pos hs, div_lt_iff₀ hs]; linarith
  have m0 : (0 : ℝ) ∈ Ioo (-4 : ℝ) 4 := by norm_num
  have e1 : (gee Υ (δ / 4) y ((x / (δ / 4) : ℝ) : ℂ)).re = t + y := by
    unfold gee
    rw [← Complex.ofReal_mul, mul_div_cancel₀ _ hs.ne', e, ← Complex.ofReal_add, Complex.ofReal_re]
  have e0 : (gee Υ (δ / 4) y ((0 : ℝ) : ℂ)).re = 0 := by rw [Complex.ofReal_zero, hG.zero, Complex.zero_re]
  constructor
  · have k := hG.mono.lt_iff_lt hx4 m0
    simp only [e1, e0] at k
    rw [show x < 0 ↔ x / (δ / 4) < 0 by rw [div_lt_iff₀ hs, zero_mul], ← k]
    constructor <;> intro _ <;> linarith
  · have k := hG.mono.injOn.eq_iff hx4 m0
    simp only [e1, e0] at k
    rw [show x = 0 ↔ x / (δ / 4) = 0 by rw [div_eq_zero_iff, or_iff_left hs.ne'], ← k]
    constructor <;> intro _ <;> linarith

/-- **The law of the field.** -/
theorem field_abs (h : Cht Υ 0 δ) (hB : Back Υ Φ a 0 δ c ε) (h0 : Υ 0 = ((-y : ℝ) : ℂ)) (hb : b.valid)
    (hv : ∀ x ∉ b.changes, (x < -y → b.value x = v₁) ∧ (-y < x → b.value x = v₂))
    (hd : ∀ x : ℝ, |x| < δ → x ≠ 0 → x ∉ w.marks ∧ w.heights q x = if x < 0 then v₁ else v₂) :
    ((w.field q).map (coordField (halfDisc c ε) Φ a (chi q))) ≪ b.law.map (restrictField (halfDisc c ε)) := by
  have hε := hB.pos
  obtain ⟨hM, ⟨B, hBd⟩, hMl⟩ := N25_6Fin.mean_spec hb
  obtain ⟨hm, ⟨B', hBd'⟩, hml⟩ := N37_3.mean_spec q w
  obtain ⟨A, hA⟩ := arg_bdd (r := 3/2*ε) hB (by linarith)
  have hS : points (halfBall (-c) (3/2*ε)) ⊆ points (halfDisc c (2*ε)) := by
    rw [← halfDisc_eq]; exact disc_mono (by linarith)
  have hSd := hS.trans disc_dsc
  have hmap : MapsTo Φ (points (halfBall (-c) (3/2*ε))) (points hWin) := fun ζ hζ =>
    (phi_spec h hB (hSd hζ)).2.2.1 (mem_half.1 hζ).2
  have hlift : Lift (points (halfBall (-c) (3/2*ε))) Φ a := ⟨hB.lift.1.mono hS, fun z hz => hB.lift.2 z (hS hz)⟩
  have hF : ((b.changes : Set ℝ) ∪ {-y}).Finite := b.changes.finite_toSet.union (finite_singleton _)
  have key := N79_1Edge.equivalent_halfBall (x := -c) (ρ := 3/2*ε) (ε := ε) (σ := chi q) (U := hWin) (m := w.mean q) (M := b.mean)
    (a := a) (f := Φ) hε (by linarith) hF N6_4Fin.greenian_hWin hm ((phi_diff h hB).mono hSd) ((phi_inj h hB).mono hSd) hmap
    (N4_1.harmonicOnNhd_lift (halfBall (-c) (3/2*ε)).isOpen ((phi_diff h hB).mono hSd) hlift) hM ?_ ?_ ?_
  · rw [halfDisc_eq]; exact key.1
  · intro t ht K hK hKc
    obtain ⟨x, -, -, -, h4⟩ := phi_real h hB (t := t) (by rw [sub_neg_eq_add] at ht; linarith)
    have h5 : (x : ℂ) ∉ K := fun h6 => by
      have h7 : 0 < (x : ℂ).im := hK h6
      rw [Complex.ofReal_im] at h7; exact lt_irrefl _ h7
    exact (h4.mono_right nhdsWithin_le_nhds).eventually (hKc.isClosed.isOpen_compl.mem_nhds h5)
  · refine ⟨B' + |chi q| * A + B, fun ζ hζ => ?_⟩
    have h1 := hBd' _ (hmap hζ)
    have h2 := hBd ζ (mem_half.1 hζ).2
    have h3 := hA ζ (by rwa [halfDisc_eq])
    have h4 : |chi q * a ζ| ≤ |chi q| * A := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
    exact (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add h1 h4)) h2)
  · intro t ht htF
    rw [mem_union, not_or, mem_singleton_iff] at htF
    obtain ⟨k1, k2⟩ := htF
    have ht' : |t + c| < 2*ε := by rw [sub_neg_eq_add] at ht; linarith
    obtain ⟨x, x1, -, x3, x4⟩ := phi_real h hB ht'
    obtain ⟨s1, s2⟩ := side h h0 x1 x3
    have hx0 : x ≠ 0 := fun e => k2 (s2.1 e)
    obtain ⟨d1, d2⟩ := hd x x1 hx0
    have l1 := (hml x d1).comp x4
    have l2 : Tendsto a (𝓝[H] (t : ℂ)) (𝓝 0) := by
      have e : 𝓝[points (halfDisc c (2*ε))] (t : ℂ) = 𝓝[H] (t : ℂ) := by
        have e' : points (halfDisc c (2*ε)) = Dsc c (2*ε) ∩ H := by ext u; rw [mem_disc, and_comm]; rfl
        rw [e']
        refine nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (isOpen_dsc.mem_nhds ?_))
        show ‖(t : ℂ) + c‖ < 2*ε
        rwa [← Complex.ofReal_add, Complex.norm_real]
      rw [← e]; exact hB.zero t ht'
    have l3 := (l1.sub (l2.const_mul (chi q))).sub (hMl t k1)
    have e : w.heights q x - chi q * 0 - b.value t = 0 := by
      rw [d2]
      rcases lt_or_gt_of_ne hx0 with h1 | h1
      · rw [ite_eq_left h1, (hv t k1).1 (s1.1 h1)]; ring
      · have h2 : -y < t := lt_of_le_of_ne (not_lt.1 fun h3 => h1.not_gt (s1.2 h3)) (Ne.symm k2)
        rw [ite_eq_right h1.not_gt, (hv t k1).2 h2]; ring
    rw [e] at l3
    exact l3

end IGBlueprint.Lib.N79_1FedBeg

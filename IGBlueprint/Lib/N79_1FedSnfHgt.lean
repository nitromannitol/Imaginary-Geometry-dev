import IGBlueprint.Lib.N79_1FedHgt
import IGBlueprint.Lib.N24_1FinCalB
import IGBlueprint.Lib.N7_1Heights

/-!
# Second line of node 79.1: the data of the word of an opening, for any circle word

`cap_sum`: at a real point `x` of the cap which is no mark, the data of the word of the opening are given by the sum of the weights with a gap between the tip and `x`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N79_1FedSnf

open IGBlueprint IGBlueprint.Lib.N79_1Fed
open IGBlueprint.Lib.N24_1Fin (Rt sum_right sum_left)

variable {q : ℝ} {o : Opening} {x : ℝ}

theorem zero_mark (w : Word) : (0 : ℝ) ∈ w.marks := .inl rfl

/-- The position of the mark `i`. -/
theorem loc_eq (hv : o.valid) (i : o.a.Idx) : o.location i = o.z.re + o.z.im * Real.cot ((o.pivot - o.a.gap i) / 2) := by
  rw [N24_1Fin.location_eq o (N24_1Fin.geo_of_valid hv).z_pos (N24_1Fin.geo_of_valid hv).marks i, add_comm]

theorem cap_sum (hv : o.valid) (hx : |x| < 3 * o.R) (hm : x ∉ o.word.marks) :
    (x < 0 → (∀ i, o.a.gap i ≠ (o.lift x).im - o.a.w + 2 * π) ∧
      o.word.heights q x = -(lam q * (1 + ∑ i, if (o.lift x).im - o.a.w + 2 * π < o.a.gap i then o.a.ρ i else 0))) ∧
    (0 < x → (∀ i, o.a.gap i ≠ (o.lift x).im - o.a.w) ∧
      o.word.heights q x = lam q * (1 + ∑ i, if o.a.gap i < (o.lift x).im - o.a.w then o.a.ρ i else 0)) := by
  have g := N24_1Fin.geo_of_valid hv
  have hR := hv.2.1
  have hz := hv.2.2.1
  have hzp := g.z_pos
  obtain ⟨⟨b1, b2⟩, b3, b4⟩ := cap_side hR hz hx
  obtain ⟨hp1, -⟩ := N24_1.opening_pivot_spec o hzp
  obtain ⟨-, hf, -⟩ := N24_1.opening_real_arguments o hR hz x (abs_lt.1 hx)
  have hinv := (N29_1.opening_inv_f_real o hzp x).2
  set β := (o.lift x).im with hβ
  have hT : fullTurn = 2 * π := rfl
  rw [hT] at b1 hp1
  have hper : ∀ t : ℝ, cis (t + 2 * π) = cis t := fun t => by
    unfold cis
    rw [show (((t + 2 * π : ℝ)) : ℂ) * Complex.I = (t : ℂ) * Complex.I + 2 * π * Complex.I by push_cast; ring, Complex.exp_add,
      Complex.exp_two_pi_mul_I, mul_one]
  set F : ℝ → ℝ := fun θ => o.z.re + o.z.im * Real.cot ((o.pivot - θ) / 2) with hF
  obtain ⟨mono1, mono2⟩ := N24_1.strictMonoOn_cot_neg o hzp
  rw [hT] at mono2
  have hloc : ∀ i, o.location i = F (o.a.gap i) := loc_eq hv
  have hmi : ∀ i, x ≠ o.location i := fun i e => hm (e ▸ N24_1Fin.mem_marks g i)
  have hxF : ∀ θ : ℝ, θ ∈ Icc 0 (2 * π) → θ ≠ o.pivot → cis (o.a.w + θ) = cis β → x = F θ := by
    intro θ h3 h4 h5
    have h := N24_1.inv_cis_eq_cot o hzp h3 h4
    rw [h5, ← hf, hinv] at h
    exact_mod_cast h
  constructor
  · intro hn
    have h3 := b3 hn
    have hxe : x = F (β - o.a.w + 2 * π) := hxF _ ⟨by linarith [hp1.1], by linarith⟩ (by linarith) (by
      rw [show o.a.w + (β - o.a.w + 2 * π) = β + 2 * π by ring, hper])
    have a1 : β - o.a.w + 2 * π ∈ Ioc o.pivot (2 * π) := ⟨by linarith, by linarith⟩
    refine ⟨fun i e => hmi i (by rw [hloc, e]; exact hxe), ?_⟩
    unfold Word.heights InteractingSLE.forceBoundaryData
    rw [ite_eq_left hn]
    have key : (∑ i ∈ Finset.univ.filter fun i : Fin o.word.left.length => x < o.word.xL i, o.word.ρL i) =
        ∑ i, if β - o.a.w + 2 * π < o.a.gap i then o.a.ρ i else 0 := by
      rw [Finset.sum_filter]
      refine (sum_left o g.gap_ne fun m => if x < m.1 then m.2 else 0).trans (Finset.sum_congr rfl fun i _ => ?_)
      by_cases hi : Rt o i
      · rw [ite_eq_left hi, ite_eq_right (by have : o.a.gap i < o.pivot := hi; linarith)]
      · have a2 : o.a.gap i ∈ Ioc o.pivot (2 * π) := ⟨lt_of_le_of_ne (not_lt.1 hi) (g.gap_ne i).symm, (g.ordered.2 i).2⟩
        rw [ite_eq_right hi]
        refine if_congr ?_ rfl rfl
        show x < o.location i ↔ _
        rw [hxe, hloc]
        exact mono2.lt_iff_lt a1 a2
    rw [key]; unfold lam InteractingSLE.sleLambda; ring
  · intro hpos
    have h3 := b4 hpos
    have hxe : x = F (β - o.a.w) := hxF _ ⟨by linarith, by linarith [hp1.2]⟩ (by linarith) (by rw [show o.a.w + (β - o.a.w) = β by ring])
    have a1 : β - o.a.w ∈ Ico 0 o.pivot := ⟨by linarith, b2⟩
    refine ⟨fun i e => hmi i (by rw [hloc, e]; exact hxe), ?_⟩
    unfold Word.heights InteractingSLE.forceBoundaryData
    rw [ite_eq_right (not_lt.2 hpos.le)]
    have key : (∑ i ∈ Finset.univ.filter fun i : Fin o.word.right.length => o.word.xR i ≤ x, o.word.ρR i) =
        ∑ i, if o.a.gap i < β - o.a.w then o.a.ρ i else 0 := by
      rw [Finset.sum_filter]
      refine (sum_right o fun m => if m.1 ≤ x then m.2 else 0).trans (Finset.sum_congr rfl fun i _ => ?_)
      by_cases hi : Rt o i
      · have a2 : o.a.gap i ∈ Ico 0 o.pivot := ⟨(g.ordered.2 i).1, hi⟩
        rw [ite_eq_left hi]
        refine if_congr ?_ rfl rfl
        show o.location i ≤ x ↔ _
        rw [← mono1.lt_iff_lt a2 a1]
        have h5 := hmi i
        rw [hloc] at h5 ⊢
        rw [hxe] at h5 ⊢
        exact ⟨fun h => lt_of_le_of_ne h h5.symm, le_of_lt⟩
      · rw [ite_eq_right hi, ite_eq_right (by have := not_lt.1 hi; linarith)]
    rw [key]; unfold lam InteractingSLE.sleLambda; ring

/-- Near a real point off the marks there is no mark. -/
theorem off_marks (w : Word) (hx : x ∉ w.marks) : ∀ᶠ t in 𝓝 x, t ∉ w.marks := (N7_1H.finite_marks w).isClosed.isOpen_compl.mem_nhds hx

/-- Near 0 there is no other mark. -/
theorem off_marks_zero (w : Word) : ∀ᶠ t in 𝓝 (0:ℝ), t ≠ 0 → t ∉ w.marks := by
  have h := ((N7_1H.finite_marks w).subset (sdiff_subset (t := {0}))).isClosed.isOpen_compl.mem_nhds (show (0:ℝ) ∈ (w.marks \ {0})ᶜ from fun h => h.2 rfl)
  filter_upwards [h] with t ht h0 hm using ht ⟨hm, h0⟩

end IGBlueprint.Lib.N79_1FedSnf

import IGBlueprint.Lib.N59_1FinMap
import IGBlueprint.Lib.N62_8FinBkRead
import IGBlueprint.Lib.N62_4GraphReference
import IGBlueprint.Lib.N42_1FinFit

/-!
# Node 59.1: the field and its heights under a coordinate change

`trans_field`: the field in the chart `fA` is the field in the chart `fB`, in the coordinates of `trans fA fB`. `trans_turn`: near a
real point the difference of the arguments is the principal argument and a whole number of turns, and the heights of the field
change accordingly. `opening_eq`: when there is no turn at the tips, the two words have the same weights at the tips.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real ComplexConjugate

namespace IGBlueprint.Lib.N59_1Fin

open IGBlueprint.Lib.N27_4Fin (Plate)
open IGBlueprint.Lib.N59_2Fin (RH Germ LocalRead isOpen_uh points_half)
open IGBlueprint.Lib.N62_8Fin (Reads)
open QuantumZipper (Hbar)

variable {fA fB : ℂ → ℂ} {θA θB : ℂ → ℝ} {U : Set ℂ}

/-- The part of `U` in the half-plane, as a window. -/
def upWin (hU : IsOpen U) : Window := ⟨U ∩ H, hU.inter isOpen_uh⟩

theorem trans_field (hA : Plate fA θA) (hB : Plate fB θB) (hU : Over fA fB U) (σ : ℝ) (g : HField) :
    restrictField (upWin hU.isOpen) (coordField hWin fA θA σ g) =
      coordField (upWin hU.isOpen) (trans fA fB) (fun z => θA z - θB (trans fA fB z)) σ (coordField hWin fB θB σ g) := by
  have hle : upWin hU.isOpen ≤ hWin := fun z hz => hz.2
  have hm : MapsTo (trans fA fB) (points (upWin hU.isOpen)) (points hWin) := fun z hz => trans_mem hU hz.1 hz.2
  have hl := trans_lift hA hB hU
  have h1 : restrictField (upWin hU.isOpen) (coordField hWin fA θA σ g) = coordField (upWin hU.isOpen) fA θA σ g :=
    N21_2.restrictField_pullAdd (U := hWin) hle hA.hol hA.inj hA.up (continuousOn_const.mul hA.lift.1) g
  rw [h1]
  exact (N14_1.coordField_comp_on (U := hWin) (V := hWin) (W := upWin hU.isOpen) σ hB.hol hB.inj hB.up hB.lift.1
    ((trans_diff hA hB hU).mono fun z (hz : z ∈ U ∩ H) => hz.1)
    ((trans_inj hA hB hU).mono fun z (hz : z ∈ U ∩ H) => hz.1) hm hl.1
    (fun z (hz : z ∈ U ∩ H) => trans_eq hA hB hU hz.1 (H_sub hz.2)) (fun z _ => by ring) g).symm

/-- **The turn at a real point.** -/
theorem trans_turn (hA : Plate fA θA) (hB : Plate fB θB) (hU : Over fA fB U) {x : ℝ} (hx : (x : ℂ) ∈ U) :
    ∃ n : ℤ, Tendsto (fun z => θA z - θB (trans fA fB z)) (𝓝[H] (x : ℂ)) (𝓝 (n * (2 * π))) ∧
      (∃ V ∈ 𝓝 (x : ℂ), ∀ y : ℝ, (y : ℂ) ∈ V →
        Tendsto (fun z => θA z - θB (trans fA fB z)) (𝓝[H] (y : ℂ)) (𝓝 (n * (2 * π)))) ∧
      ∀ (χ : ℝ) (g : HField) (ε : ℝ) (b : Side → ℝ), 0 < ε → LocalRead fB θB (trans fA fB x).re ε χ g b →
        ∃ ε' > 0, LocalRead fA θA x ε' χ g fun s => b s - χ * (n * (2 * π)) := by
  obtain ⟨δ, hδ, hδU, h1, h2, h3⟩ := trans_local hA hB hU hx
  set G := trans fA fB with hG
  have hl := trans_lift hA hB hU
  set D := ball (x : ℂ) δ ∩ H with hD
  have hDU : D ⊆ U ∩ H := fun z hz => ⟨hδU hz.1, hz.2⟩
  have hDc : IsPreconnected D := ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have hcg : ContinuousOn (fun z => Complex.arg (deriv G z)) (ball (x : ℂ) δ) := N59_2Fin.continuousOn_arg_deriv h1 h3
  have hlift : ∀ z ∈ D, ArgOf (θA z - θB (G z)) (deriv G z) ∧ ArgOf (Complex.arg (deriv G z)) (deriv G z) := fun z hz =>
    ⟨hl.2 z (hDU hz), N59_2Fin.argOf_principal fun h => by have := h3 z hz.1; rw [h] at this; simp at this⟩
  set z0 : ℂ := x + (δ / 2 : ℝ) * Complex.I with hz0
  have hz0D : z0 ∈ D := by
    refine ⟨?_, ?_⟩
    · rw [mem_ball, Complex.dist_eq, hz0, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith
    · show 0 < z0.im
      simp [hz0, hδ]
  obtain ⟨n, hn⟩ := N4_1Gap.argOf_turns (hlift z0 hz0D).1 (hlift z0 hz0D).2
  have key : ∀ z ∈ D, θA z - θB (G z) = Complex.arg (deriv G z) + n * (2 * π) := fun z hz => by
    have h4 := N4_1Gap.lifts_sub_const hDc (hl.1.mono hDU) (hcg.mono inter_subset_left) hlift hz hz0D
    rw [hn] at h4
    linarith
  have hlim : ∀ y : ℝ, (y : ℂ) ∈ ball (x : ℂ) δ → Tendsto (fun z => θA z - θB (G z)) (𝓝[H] (y : ℂ)) (𝓝 (n * (2 * π))) := by
    intro y hy
    have h4 : ContinuousAt (fun z => Complex.arg (deriv G z)) (y : ℂ) := hcg.continuousAt (isOpen_ball.mem_nhds hy)
    have h5 := (h4.tendsto.mono_left (nhdsWithin_le_nhds (s := H))).add_const (n * (2 * π))
    simp only [N59_2Fin.arg_deriv_real h1 h3 y hy, zero_add] at h5
    refine h5.congr' ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_ball.mem_nhds hy)] with z hz hz'
    exact (key z ⟨hz', hz⟩).symm
  refine ⟨n, hlim x (mem_ball_self hδ), ⟨_, ball_mem_nhds _ hδ, hlim⟩, fun χ g ε b hε hb => ?_⟩
  obtain ⟨Ψ, r, ρ, hr, -, hg⟩ := N59_2Fin.exists_germ hδ h1 (fun z hz h => (im_sign hA hB hU (hδU hz)).2.1 h) h3
  exact N59_2Fin.read_transfer hb hε hg hr hδ n (fun z hz => (h2 z hz.1 (H_sub hz.2)).symm) fun z hz => by
    have := key z hz; linarith

/-- The heights at the tip of a sample. -/
theorem read_tip {f : ℂ → ℂ} {θ : ℂ → ℝ} (hp : Plate f θ) {k : ℝ} {w : Word} {g : HField}
    (hR : Reads k w (coordField hWin f θ (chi k) g)) :
    ∃ ε > 0, LocalRead f θ 0 ε (chi k) g fun s => s.sign * lam k * (1 + w.cum s 0) := by
  have hev : ∀ s : Side, ∃ ε > 0, ∀ r ∈ Ioo 0 ε, w.cum s r = w.cum s 0 := fun s => by
    obtain ⟨ε, hε, h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (N14_1.eventually_cum_zero w s)
    exact ⟨ε, hε, fun r hr => h hr⟩
  obtain ⟨ε₁, hε₁, h₁⟩ := hev .left
  obtain ⟨ε₂, hε₂, h₂⟩ := hev .right
  set ε := min ε₁ ε₂ with hε
  have hε0 : 0 < ε := lt_min hε₁ hε₂
  have hall : ∀ s : Side, ∀ r ∈ Ioo 0 ε, w.cum s r = w.cum s 0 := fun s r hr => by
    cases s
    · exact h₁ r ⟨hr.1, hr.2.trans_le (min_le_left _ _)⟩
    · exact h₂ r ⟨hr.1, hr.2.trans_le (min_le_right _ _)⟩
  have hUp := points_half 0 ε
  have hUH : points (win (ball ((0 : ℝ) : ℂ) ε ∩ H)) ⊆ H := by rw [hUp]; exact inter_subset_right
  refine ⟨ε, hε0, hp.inj.mono hUH, hp.up.mono_left hUH, ⟨hp.lift.1.mono hUH, fun z hz => hp.lift.2 z (hUH hz)⟩, fun s => ?_⟩
  have hsq : s.sign * s.sign = 1 := by cases s <;> simp [Side.sign]
  have hO : OpenReading w s {y | s.sign * (y - 0) ∈ Ioo 0 ε} (w.cum s 0) := by
    refine ⟨isOpen_Ioo.preimage (by fun_prop), ?_, fun x hx => ?_, fun x hx => ?_⟩
    · have : {y | s.sign * (y - 0) ∈ Ioo 0 ε} = (fun y => s.sign * y) '' Ioo 0 ε := by
        ext y; constructor
        · intro hy
          refine ⟨s.sign * (y - 0), hy, ?_⟩
          show s.sign * (s.sign * (y - 0)) = y
          rw [← mul_assoc, hsq]; ring
        · rintro ⟨x, hx, rfl⟩
          show s.sign * (s.sign * x - 0) ∈ Ioo 0 ε
          rwa [sub_zero, ← mul_assoc, hsq, one_mul]
      rw [this]
      exact (isConnected_Ioo hε0).image _ (by fun_prop)
    · have := hx.1; rwa [sub_zero] at this
    · have h3 : |x| = s.sign * (x - 0) := by
        have h4 : 0 < s.sign * (x - 0) := hx.1
        cases s <;> simp only [Side.sign, sub_zero, neg_one_mul, one_mul] at h4 ⊢
        · exact abs_of_neg (by linarith)
        · exact abs_of_pos h4
      rw [h3]; exact hall s _ hx
  have h1 : ∀ x : ℝ, s.sign * (x - 0) ∈ Ioo 0 ε → x ∈ Ioo (0 - ε) (0 + ε) := fun x hx => by
    cases s <;> simp only [Side.sign] at hx <;> constructor <;> linarith [hx.1, hx.2]
  have h2 := N62_8Fin.bv_restrict (N62_8Fin.win_le 0 ε) (I := {y | s.sign * (y - 0) ∈ Ioo 0 ε}) hUp (hR s _ _ hO) (fun x hx => hx) h1
  have h3 : restrictField (win (ball ((0 : ℝ) : ℂ) ε ∩ H)) (coordField hWin f θ (chi k) g) =
      coordField (win (ball ((0 : ℝ) : ℂ) ε ∩ H)) f θ (chi k) g :=
    N21_2.restrictField_pullAdd (U := hWin) (N62_8Fin.win_le 0 ε) hp.hol hp.inj hp.up (continuousOn_const.mul hp.lift.1) g
  rw [← h3]; exact h2

/-- **The weights at the tips.** -/
theorem opening_eq (hA : Plate fA θA) (hB : Plate fB θB) (hU : Over fA fB U) (h0 : (0 : ℂ) ∈ U) (ht : trans fA fB 0 = 0)
    (hG : ∀ V : Set ℂ, IsOpen V → (0 : ℂ) ∈ V → ∃ p : ℝ, (p : ℂ) ∈ V ∧
      Tendsto (fun z => θA z - θB (trans fA fB z)) (𝓝[H] (p : ℂ)) (𝓝 0)) {k : ℝ} (hk : 0 < k) {w₁ w₂ : Word} {g : HField}
    (h₁ : Reads k w₁ (coordField hWin fA θA (chi k) g)) (h₂ : Reads k w₂ (coordField hWin fB θB (chi k) g)) :
    N62_4.openingWord w₁ = N62_4.openingWord w₂ := by
  have h0' : ((0 : ℝ) : ℂ) ∈ U := by rwa [Complex.ofReal_zero]
  obtain ⟨n, -, ⟨V, hV, h1⟩, h2⟩ := trans_turn hA hB hU h0'
  have hn : (n : ℝ) * (2 * π) = 0 := by
    rw [Complex.ofReal_zero] at hV
    obtain ⟨p, hp, h3⟩ := hG (interior V) isOpen_interior (mem_interior_iff_mem_nhds.2 hV)
    have := N59_2Fin.neBot_uh p
    exact tendsto_nhds_unique (h1 p (interior_subset hp)) h3
  obtain ⟨ε₁, hε₁, r₁⟩ := read_tip hA h₁
  obtain ⟨ε₂, hε₂, r₂⟩ := read_tip hB h₂
  have h3 : (trans fA fB ((0 : ℝ) : ℂ)).re = 0 := by rw [Complex.ofReal_zero, ht]; simp
  obtain ⟨ε₃, hε₃, r₃⟩ := h2 _ _ _ (fun s => s.sign * lam k * (1 + w₂.cum s 0)) hε₂ (by rw [h3]; exact r₂)
  have hlam : 0 < lam k := N42_1Fin.lam_pos hk
  have key : ∀ s : Side, w₁.cum s 0 = w₂.cum s 0 := fun s => by
    have h4 := N59_2Fin.read_unique hε₁ hε₃ r₁ r₃ s
    simp only [hn, mul_zero, sub_zero] at h4
    have h5 : s.sign * lam k ≠ 0 := mul_ne_zero (by cases s <;> simp [Side.sign]) hlam.ne'
    have := mul_left_cancel₀ h5 h4
    linarith
  unfold N62_4.openingWord
  rw [key, key]

end IGBlueprint.Lib.N59_1Fin

import IGBlueprint.Lib.N77_4FinChtBnd
import IGBlueprint.Lib.N27_4_DiskAtlas

/-!
# Node 80.3, edge lemma, part 1: reflection at the left edge of a strip

`Pre m F`: `F` is holomorphic on the strip `0 < Re w < m`, has positive real part, which goes to 0 at the left edge, and takes a value
twice only at points which differ by a multiple of the period. `local_refl`: `F` extends by reflection to a univalent function on
the disc of radius 1 around every point of the left edge. `edge m F y` is the height of the boundary value at `y * I`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric Function
open scoped Real

namespace IGBlueprint.Lib.N80_3Fin.Edg

open N77_4Cht (openStrip Equiv')

local notation "per" => N77_4Cht.period

structure Pre (m : ℝ) (F : ℂ → ℂ) : Prop where
  dif : DifferentiableOn ℂ F (openStrip m)
  sep : ∀ w ∈ openStrip m, ∀ w' ∈ openStrip m, F w = F w' → ∃ k : ℤ, w' = w + k * per
  pos : ∀ w ∈ openStrip m, 0 < (F w).re
  edge : ∀ y : ℝ, Tendsto (fun w => (F w).re) (𝓝[openStrip m] (y * I)) (𝓝 0)

/-- Height of the boundary value at the left edge. -/
def bdry (m : ℝ) (F : ℂ → ℂ) (y : ℝ) : ℝ := (limUnder (𝓝[openStrip m] (y * I)) F).im

theorem mem_strip {m : ℝ} {w : ℂ} : w ∈ openStrip m ↔ 0 < w.re ∧ w.re < m := Iff.rfl

theorem isOpen_strip (m : ℝ) : IsOpen (openStrip m) := isOpen_Ioo.preimage continuous_re

variable {m : ℝ} {F : ℂ → ℂ}

theorem ball_re {y r : ℝ} {z : ℂ} (hz : z ∈ ball ((y : ℂ) * I) r) : |z.re| < r := by
  have h := abs_re_le_norm (z - y * I)
  rw [mem_ball, dist_eq_norm] at hz
  simp at h
  linarith

theorem ball_im {y r : ℝ} {z : ℂ} (hz : z ∈ ball ((y : ℂ) * I) r) : |z.im - y| < r := by
  have h := abs_im_le_norm (z - y * I)
  rw [mem_ball, dist_eq_norm] at hz
  simp at h
  linarith

theorem ball_strip (hm : 1 ≤ m) {y : ℝ} {z : ℂ} (hz : z ∈ ball ((y : ℂ) * I) 1) (h0 : 0 < z.re) : z ∈ openStrip m :=
  ⟨h0, by have := (abs_lt.1 (ball_re hz)).2; linarith⟩

theorem near_edge (hm : 1 ≤ m) (y : ℝ) : (𝓝[openStrip m] ((y : ℂ) * I)).NeBot := by
  refine mem_closure_iff_nhdsWithin_neBot.1 (Metric.mem_closure_iff.2 fun ε hε => ?_)
  refine ⟨((min (ε / 2) (1 / 2) : ℝ) : ℂ) + y * I, ?_, ?_⟩
  · have h1 : 0 < min (ε / 2) (1 / 2 : ℝ) := by positivity
    have h2 := min_le_right (ε / 2) (1 / 2 : ℝ)
    refine mem_strip.2 ⟨by simpa using h1, ?_⟩
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero]
    linarith
  · have h1 : 0 < min (ε / 2) (1 / 2 : ℝ) := by positivity
    rw [dist_eq_norm, sub_add_cancel_right, norm_neg, norm_real, Real.norm_of_nonneg h1.le]
    exact (min_le_left _ _).trans_lt (by linarith)

/-- Reflection at the left edge. -/
theorem local_refl (h : Pre m F) (hm : 1 ≤ m) (y : ℝ) : ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball ((y : ℂ) * I) 1) ∧
    InjOn G (ball ((y : ℂ) * I) 1) ∧ (∀ z ∈ ball ((y : ℂ) * I) 1, 0 < z.re → G z = F z) ∧
    (∀ z ∈ ball ((y : ℂ) * I) 1, z.re = 0 → (G z).re = 0) ∧ ∀ z ∈ ball ((y : ℂ) * I) 1, z.re < 0 → (G z).re < 0 := by
  have hc : ((-y : ℝ) : ℂ) = I * (y * I) := by push_cast; linear_combination (-(y : ℂ)) * I_sq
  have hto : ∀ z : ℂ, z ∈ ball ((y : ℂ) * I) 1 ↔ I * z ∈ ball ((-y : ℝ) : ℂ) 1 := fun z => by
    rw [hc, mem_ball, mem_ball, dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul, norm_I, one_mul]
  have hback : ∀ u : ℂ, I * (-I * u) = u := fun u => by linear_combination (-u) * I_sq
  have hbk : ∀ u : ℂ, -I * (I * u) = u := fun u => by linear_combination (-u) * I_sq
  have hfr : ∀ u : ℂ, u ∈ ball ((-y : ℝ) : ℂ) 1 → -I * u ∈ ball ((y : ℂ) * I) 1 := fun u hu => by
    rw [hto, hback]; exact hu
  have hre : ∀ u : ℂ, (-I * u).re = u.im := fun u => by simp
  have hS : ∀ u ∈ ball ((-y : ℝ) : ℂ) 1 ∩ QuantumZipper.H, -I * u ∈ openStrip m := fun u hu =>
    ball_strip hm (hfr u hu.1) (by rw [hre]; exact hu.2)
  obtain ⟨Ψ, h1, h2, h3, h4, h5⟩ := N27_4.exists_schwarz_inj_extension_of_im_zero (Φ := fun u => I * F (-I * u)) (x₀ := -y) one_pos
    ((h.dif.comp (by fun_prop) hS).const_mul I) (fun u hu => by simpa using h.pos _ (hS u hu))
    (by
      intro u hu v hv huv
      have e := mul_left_cancel₀ I_ne_zero huv
      obtain ⟨k, hk⟩ := h.sep _ (hS u hu) _ (hS v hv) e
      have hk0 : k = 0 := by
        have h6 := congrArg Complex.im hk
        have h7 := (abs_lt.1 (ball_im (hfr u hu.1)))
        have h8 := (abs_lt.1 (ball_im (hfr v hv.1)))
        simp only [add_im, mul_im, intCast_re, intCast_im, N77_4Cht.period_im, zero_mul, add_zero] at h6
        have h9 : |(k : ℝ) * (2 * π)| < 2 := by rw [abs_lt]; constructor <;> simp at * <;> linarith
        rw [abs_mul, abs_of_pos Real.two_pi_pos] at h9
        by_contra hk
        have : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
        nlinarith [Real.pi_gt_three]
      rw [hk0] at hk
      have := congrArg (I * ·) hk
      simpa [hback] using this.symm)
    (by
      intro t _
      have h6 := h.edge (-t)
      have h7 : Tendsto (fun u : ℂ => -I * u) (𝓝[QuantumZipper.H] (t : ℂ)) (𝓝[openStrip m] (((-t : ℝ) : ℂ) * I)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have : Tendsto (fun u : ℂ => -I * u) (𝓝 (t : ℂ)) (𝓝 (-I * t)) := (by fun_prop : Continuous fun u : ℂ => -I * u).tendsto _
          have e : ((-t : ℝ) : ℂ) * I = -I * t := by push_cast; ring
          rw [e]; exact this.mono_left nhdsWithin_le_nhds
        · have h8 : ∀ᶠ u : ℂ in 𝓝[QuantumZipper.H] (t : ℂ), u.im < 1 :=
            mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_im continuous_const).mem_nhds (by simp))
          filter_upwards [h8, self_mem_nhdsWithin] with u hu hu'
          exact ⟨by rw [hre]; exact hu', by rw [hre]; linarith⟩
      refine (h6.comp h7).congr fun u => ?_
      simp)
  refine ⟨fun z => -I * Ψ (I * z), ?_, ?_, ?_, ?_, ?_⟩
  · exact (h1.comp (by fun_prop) fun z hz => (hto z).1 hz).const_mul _
  · intro z hz z' hz' e
    have := h5 ((hto z).1 hz) ((hto z').1 hz') (mul_left_cancel₀ (neg_ne_zero.2 I_ne_zero) e)
    exact mul_left_cancel₀ I_ne_zero this
  · intro z hz h0
    have := h2 ⟨(hto z).1 hz, by show 0 < (I * z).im; simpa using h0⟩
    show -I * Ψ (I * z) = F z
    rw [this]; simp only [hbk]
  · intro z hz h0
    have := h3 _ ((hto z).1 hz) (by simpa using h0)
    simpa using this
  · intro z hz h0
    have := h4 _ ((hto z).1 hz) (by simpa using h0)
    simpa using this

end IGBlueprint.Lib.N80_3Fin.Edg

import IGBlueprint.Lib.N11_4SqfSep
import IGBlueprint.Lib.N11_4SqfPln

/-! # Node 11.4, the middle of a walk, `EdgeStep`: the closed line

`lin`: the closed line on `[-1, 1]`. `ln_of`: a chart of a part of the half plane gives a line along which loops separate. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Sqf
open IGBlueprint IGBlueprint.Lib

/-! ### The closed line -/

def lin (r : ℝ) : Sph := if |r| < 1 then realPt (r / (1 - |r|)) else pole

/-- The place of the real number `v` on `(-1, 1)`. -/
def prm (v : ℝ) : ℝ := v / (1 + |v|)

theorem lin_in {r : ℝ} (h : |r| < 1) : lin r = realPt (r / (1 - |r|)) := ite_eq_left h
theorem lin_out {r : ℝ} (h : ¬|r| < 1) : lin r = pole := ite_eq_right h

theorem prm_neg (v : ℝ) : prm (-v) = -prm v := by rw [prm, abs_neg, neg_div]; rfl

theorem prm_abs (v : ℝ) : |prm v| = |v| / (1 + |v|) := by rw [prm, abs_div, abs_of_pos (by positivity : 0 < 1 + |v|)]

theorem prm_lt (v : ℝ) : |prm v| < 1 := by rw [prm_abs, div_lt_one (by positivity)]; linarith

theorem lin_prm (v : ℝ) : lin (prm v) = realPt v := by
  rw [lin_in (prm_lt v), prm_abs, prm]
  congr 1
  have : 0 < 1 + |v| := by positivity
  field_simp
  ring

theorem lin_neg_one : lin (-1) = pole := lin_out (by norm_num)
theorem lin_one : lin 1 = pole := lin_out (by norm_num)
theorem lin_zero : lin 0 = pt 0 := by rw [lin_in (by norm_num), zero_div, N7_3Fin.realPt_zero]

/-- The place in the line grows. -/
theorem lin_mono {r r' : ℝ} (h : |r| < 1) (h' : |r'| < 1) (hr : r < r') : r / (1 - |r|) < r' / (1 - |r'|) := by
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  rcases abs_cases r with ⟨e, k⟩ | ⟨e, k⟩ <;> rcases abs_cases r' with ⟨e', k'⟩ | ⟨e', k'⟩ <;> rw [e, e'] <;> nlinarith [abs_lt.1 h, abs_lt.1 h']

theorem prm_mono : StrictMono prm := fun v w h => by
  by_contra k
  rcases (not_lt.1 k).eq_or_lt with e | e
  · have := lin_prm v; rw [← e, lin_prm w] at this
    have : (w : ℂ) = v := OnePoint.coe_injective this
    exact h.ne (by exact_mod_cast this.symm)
  · have h1 := lin_mono (prm_lt w) (prm_lt v) e
    have ev : ∀ u : ℝ, prm u / (1 - |prm u|) = u := fun u => by
      have h2 := lin_prm u
      rw [lin_in (prm_lt u)] at h2
      have : ((prm u / (1 - |prm u|) : ℝ) : ℂ) = u := OnePoint.coe_injective h2
      exact_mod_cast this
    rw [ev, ev] at h1
    exact absurd h1 (not_lt.2 h.le)

theorem prm_pos {v : ℝ} (h : 0 < v) : prm v ∈ Icc (0 : ℝ) 1 := ⟨by unfold prm; positivity, (le_abs_self _).trans (prm_lt v).le⟩

theorem lin_cl (r : ℝ) : lin r ∈ closure half := by
  unfold lin; split_ifs
  · exact Stp.real_cl _
  · exact N4_5.pole_mem_closure_half

theorem lin_cont : ContinuousOn lin (Icc (-1) 1) := by
  intro r hr
  have hrl := realPt_cont'
  by_cases h : |r| < 1
  · refine ContinuousAt.continuousWithinAt ?_
    have h1 : ContinuousAt (fun x : ℝ => realPt (x / (1 - |x|))) r :=
      hrl.continuousAt.comp (continuousAt_id.div (by fun_prop) (by linarith : (0 : ℝ) < 1 - |r|).ne')
    refine h1.congr ?_
    filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds h)] with x hx
    exact (lin_in hx).symm
  · have r1 : |r| = 1 := le_antisymm (abs_le.2 hr) (not_lt.1 h)
    have r0 : r ≠ 0 := fun k => by rw [k] at r1; norm_num at r1
    have h1 : ContinuousAt (fun x : ℝ => exchange (realPt (-((1 - |x|) / x)))) r :=
      N17_2Rev.continuous_exchange.continuousAt.comp (hrl.continuousAt.comp (ContinuousAt.div (by fun_prop) continuousAt_id r0).neg)
    refine h1.continuousWithinAt.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_ne.mem_nhds r0)] with x hx x0
      exact ex x hx x0
    · exact ex r hr r0
where
  realPt_cont' : Continuous realPt := OnePoint.continuous_coe.comp Complex.continuous_ofReal
  ex : ∀ x ∈ Icc (-1 : ℝ) 1, x ≠ 0 → lin x = exchange (realPt (-((1 - |x|) / x))) := by
    intro x hx x0
    by_cases h : |x| < 1
    · rw [lin_in h, DefectA03.exchange_realPt (neg_ne_zero.2 (div_ne_zero (by linarith) x0))]
      congr 1
      rw [neg_inv, neg_neg, inv_div] 
    · have : |x| = 1 := le_antisymm (abs_le.2 hx) (not_lt.1 h)
      rw [lin_out h, this, sub_self, zero_div, neg_zero, N7_3Fin.realPt_zero, N15_7.stripChart_exchange.1.2.1]

/-- A chart gives a line along which loops separate. -/
theorem ln_of {T : SphereMap} {D : Region} (hT : Extended T half D) (hD : D ⊆ half) (hb : ∀ r, T (lin r) ∉ D) : Ln D fun r => T (lin r) where
  cont := hT.2.comp lin_cont fun r _ => lin_cl r
  ends := by simp only [lin_neg_one, lin_one]
  sep r₁ r r₂ h0 h1 h2 h3 e K k1 k2 k3 k4 k5 := by
    simp only [lin_one] at k5
    have a1 : |r₁| < 1 := by
      by_contra h
      rw [lin_out h] at k3; exact k3 k5
    have a2 : |r₂| < 1 := by
      by_contra h
      rw [e, lin_out h] at k3; exact k3 k5
    have a : |r| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
    have hb1 := hb r₁
    rw [lin_in a1] at e k3 hb1
    rw [lin_in a2] at e
    rw [lin_in a] at k4
    exact loop_sep hT hD (lin_mono a1 a h1) (lin_mono a a2 h2) rfl e.symm hb1 k1 k2 k3 k4 k5

theorem Ln.sgn {D : Set Sph} {H : ℝ → Sph} (h : Ln D H) (s : Side) : Ln D fun r => H (s.sign * r) := by
  cases s
  · have : (fun r => H (Side.left.sign * r)) = fun r => H (-r) := by ext r; simp [Side.sign]
    rw [this]; exact h.neg
  · have : (fun r => H (Side.right.sign * r)) = H := by ext r; simp [Side.sign]
    rw [this]; exact h

end IGBlueprint.Lib.N11_4Sqf

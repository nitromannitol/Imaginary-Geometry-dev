import IGBlueprint.Lib.N72_8FinTteArg
import Mathlib.Analysis.RCLike.TangentCone

/-!
# Node 72.8, `TubeExists`: the order of the flat pieces

`Ord ψ J p Γ`: an injective map `ψ` of the closed half-plane into itself which has the value `p` at infinity and is holomorphic with a positive derivative at the real points in `J`; from
`p` the path `Γ` goes to infinity in the half-plane, off the image. Then `ψ` is increasing on the real points with real values (`Ord.mono`), and one argument of `ψ'` has the limit `0` at
all points of `J` (`Ord.lift`). Proof: the quotient `(ψ z - ψ w) / (z - w)` has a continuous argument on all pairs. Seen from one real point it is a difference of principal arguments up
to a multiple of `2π`, and the path `Γ` shows that the multiple is the same for all real points.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N72_8Fin.Tsn.Tte

open IGBlueprint

/-- The closed half-plane. -/
def Pc : Set ℂ := {z | 0 ≤ z.im}

theorem H_sub_Pc : H ⊆ Pc := fun z (hz : 0 < z.im) => hz.le

theorem isOpen_H : IsOpen H := QuantumZipper.isOpen_H

theorem Pc_convex : Convex ℝ Pc := convex_halfSpace_im_ge 0

structure Ord (ψ : ℂ → ℂ) (J : Set ℝ) (p : ℂ) (Γ : ℝ → ℂ) : Prop where
  cont : ContinuousOn ψ Pc
  inj : InjOn ψ Pc
  maps : MapsTo ψ H H
  up : MapsTo ψ Pc Pc
  lim : Tendsto ψ (Bornology.cobounded ℂ ⊓ 𝓟 Pc) (𝓝 p)
  loc : ∀ a : ℂ, (a ∈ H ∨ ∃ x ∈ J, (x : ℂ) = a) → ∃ r > 0, ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball a r) ∧ EqOn ψ g (Pc ∩ ball a r) ∧ deriv g a ≠ 0
  real : ∀ x ∈ J, (ψ x).im = 0
  pos : ∀ x ∈ J, ∃ c : ℝ, 0 < c ∧ derivWithin ψ Pc x = c
  path : ContinuousOn Γ (Ici 0)
  zero : Γ 0 = p
  pH : ∀ t, 0 ≤ t → Γ t ∈ H
  off : ∀ t, 0 ≤ t → ∀ z ∈ Pc, ψ z ≠ Γ t
  inf : Tendsto (fun t => ‖Γ t‖) atTop atTop

/-- The pairs. -/
def Prs (J : Set ℝ) : Set (ℂ × ℂ) := {e | e.1 ∈ Pc ∧ e.2 ∈ Pc ∧ (e.1 = e.2 → e.1 ∈ H ∨ ∃ x ∈ J, (x : ℂ) = e.1)}

/-- The quotient. -/
def quo (ψ : ℂ → ℂ) (e : ℂ × ℂ) : ℂ := open Classical in if e.1 = e.2 then derivWithin ψ Pc e.1 else (ψ e.1 - ψ e.2) / (e.1 - e.2)

theorem quo_ne {ψ : ℂ → ℂ} {z w : ℂ} (h : z ≠ w) : quo ψ (z, w) = (ψ z - ψ w) / (z - w) := ite_eq_right h
theorem quo_eq {ψ : ℂ → ℂ} (z : ℂ) : quo ψ (z, z) = derivWithin ψ Pc z := ite_eq_left rfl

theorem prs_star (J : Set ℝ) : StarConvex ℝ (Complex.I, Complex.I) (Prs J) := by
  rintro ⟨z, w⟩ ⟨hz, hw, h⟩ a b ha hb hab
  have hz : 0 ≤ z.im := hz
  have hw : 0 ≤ w.im := hw
  rcases eq_or_lt_of_le ha with h0 | h0
  · have : b = 1 := by linarith
    rw [← h0, this, zero_smul, one_smul, zero_add]; exact ⟨hz, hw, h⟩
  · have e1 : ∀ u : ℂ, (a • Complex.I + b • u).im = a + b * u.im := fun u => by simp
    refine ⟨?_, ?_, fun _ => Or.inl ?_⟩
    · show 0 ≤ (a • Complex.I + b • z).im; rw [e1]; positivity
    · show 0 ≤ (a • Complex.I + b • w).im; rw [e1]; positivity
    · show 0 < (a • Complex.I + b • z).im; rw [e1]; positivity

theorem prs_center (J : Set ℝ) : (Complex.I, Complex.I) ∈ Prs J :=
  ⟨by simp [Pc], by simp [Pc], fun _ => Or.inl (show 0 < Complex.I.im by simp)⟩

namespace Ord
variable {ψ : ℂ → ℂ} {J : Set ℝ} {p : ℂ} {Γ : ℝ → ℂ} (F : Ord ψ J p Γ)
include F

theorem deriv_near {a : ℂ} (ha : a ∈ Pc) {r : ℝ} {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball a r)) (h : EqOn ψ g (Pc ∩ ball a r)) {z : ℂ} (hz : z ∈ Pc ∩ ball a r) :
    derivWithin ψ Pc z = deriv g z := by
  have hu : UniqueDiffWithinAt ℂ Pc z := by
    exact uniqueDiffOn_convex_of_isRCLikeNormedField Pc_convex ⟨Complex.I, mem_interior.2 ⟨H, H_sub_Pc, isOpen_H, show 0 < Complex.I.im by simp⟩⟩ z hz.1
  have h1 : HasDerivAt g (deriv g z) z := (hg.differentiableAt (isOpen_ball.mem_nhds hz.2)).hasDerivAt
  refine HasDerivWithinAt.derivWithin ?_ hu
  refine h1.hasDerivWithinAt.congr_of_eventuallyEq ?_ (h hz)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hz.2)] with y h2 h3 using h ⟨h2, h3⟩

theorem quo_ne0 {e : ℂ × ℂ} (he : e ∈ Prs J) : quo ψ e ≠ 0 := by
  obtain ⟨z, w⟩ := e
  obtain ⟨hz, hw, h⟩ := he
  by_cases h1 : z = w
  · subst h1
    obtain ⟨r, hr, g, hg, h2, h3⟩ := F.loc z (h rfl)
    rw [quo_eq, F.deriv_near hz hg h2 ⟨hz, mem_ball_self hr⟩]; exact h3
  · rw [quo_ne h1]
    exact div_ne_zero (sub_ne_zero.2 fun h2 => h1 (F.inj hz hw h2)) (sub_ne_zero.2 h1)

theorem quo_cont : ContinuousOn (quo ψ) (Prs J) := by
  rintro ⟨z, w⟩ ⟨hz, hw, h⟩
  have hz : z ∈ Pc := hz
  have hw : w ∈ Pc := hw
  by_cases h1 : z = w
  · subst h1
    obtain ⟨r, hr, g, hg, h2, -⟩ := F.loc z (h rfl)
    have hB : ball z r ∈ 𝓝 z := ball_mem_nhds z hr
    have h3 : HasStrictDerivAt g (deriv g z) z := (hg.analyticAt hB).hasStrictDerivAt
    have h4 : ContinuousAt (deriv g) z := (hg.analyticAt hB).deriv.continuousAt
    show Tendsto (quo ψ) (𝓝[Prs J] (z, z)) (𝓝 (quo ψ (z, z)))
    rw [quo_eq, F.deriv_near hz hg h2 ⟨hz, mem_ball_self hr⟩, Metric.tendsto_nhds]
    intro ε hε
    have k1 : ∀ᶠ e : ℂ × ℂ in 𝓝 (z, z), ‖g e.1 - g e.2 - (e.1 - e.2) • deriv g z‖ ≤ ε / 2 * ‖e.1 - e.2‖ := by
      have := h3.isLittleO.def (half_pos hε)
      simpa using this
    have k2 : ∀ᶠ e : ℂ × ℂ in 𝓝 (z, z), dist (deriv g e.1) (deriv g z) < ε := (continuous_fst.tendsto (z, z)).eventually (Metric.tendsto_nhds.1 h4 ε hε)
    have k3 : ∀ᶠ e : ℂ × ℂ in 𝓝 (z, z), e.1 ∈ ball z r ∧ e.2 ∈ ball z r := ((continuous_fst.tendsto (z, z)).eventually hB).and ((continuous_snd.tendsto (z, z)).eventually hB)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds k1, mem_nhdsWithin_of_mem_nhds k2, mem_nhdsWithin_of_mem_nhds k3] with e m0 m1 m2 m3
    obtain ⟨u, v⟩ := e
    by_cases h5 : u = v
    · subst h5
      rw [quo_eq, F.deriv_near hz hg h2 ⟨m0.1, m3.1⟩]; exact m2
    · rw [quo_ne h5, h2 ⟨m0.1, m3.1⟩, h2 ⟨m0.2.1, m3.2⟩, dist_eq_norm]
      have h6 : 0 < ‖u - v‖ := norm_pos_iff.2 (sub_ne_zero.2 h5)
      have h7 : (g u - g v) / (u - v) - deriv g z = (g u - g v - (u - v) • deriv g z) / (u - v) := by
        rw [sub_div (g u - g v), smul_eq_mul, mul_div_cancel_left₀ _ (sub_ne_zero.2 h5)]
      rw [h7, norm_div, div_lt_iff₀ h6]
      have m1 : ‖g u - g v - (u - v) • deriv g z‖ ≤ ε / 2 * ‖u - v‖ := m1
      nlinarith
  · have h2 : ContinuousWithinAt (fun e : ℂ × ℂ => (ψ e.1 - ψ e.2) / (e.1 - e.2)) (Prs J) (z, w) := by
      refine ContinuousWithinAt.div (ContinuousWithinAt.sub ?_ ?_) (continuous_fst.sub continuous_snd).continuousWithinAt (sub_ne_zero.2 h1)
      · exact (F.cont z hz).comp continuous_fst.continuousWithinAt fun e he => he.1
      · exact (F.cont w hw).comp continuous_snd.continuousWithinAt fun e he => he.2.1
    refine h2.congr_of_eventuallyEq ?_ (quo_ne h1)
    have h3 : ∀ᶠ e : ℂ × ℂ in 𝓝 (z, w), e.1 ≠ e.2 := (isOpen_ne_fun continuous_fst continuous_snd).mem_nhds h1
    filter_upwards [mem_nhdsWithin_of_mem_nhds h3] with e he
    exact quo_ne he

/-- The argument of the quotient. -/
theorem exists_arg : ∃ Θ : ℂ × ℂ → ℝ, ContinuousOn Θ (Prs J) ∧ ∀ e ∈ Prs J, ArgOf (Θ e) (quo ψ e) :=
  star_arg (prs_center J) (prs_star J) F.quo_cont fun _ => F.quo_ne0

end Ord

theorem quo_swap (ψ : ℂ → ℂ) (z w : ℂ) : quo ψ (z, w) = quo ψ (w, z) := by
  by_cases h : z = w
  · rw [h]
  · rw [quo_ne h, quo_ne (Ne.symm h), ← neg_sub (ψ w), ← neg_sub w, neg_div_neg_eq]

/-- The closed half-plane without a real point is starlike. -/
theorem pc_diff_star (x : ℝ) : StarConvex ℝ ((x : ℂ) + Complex.I) (Pc \ {(x : ℂ)}) := by
  rintro w ⟨hw, hne⟩ a b ha hb hab
  have hw : 0 ≤ w.im := hw
  rcases eq_or_lt_of_le ha with h0 | h0
  · have : b = 1 := by linarith
    rw [← h0, this, zero_smul, one_smul, zero_add]; exact ⟨hw, hne⟩
  · have e1 : (a • ((x : ℂ) + Complex.I) + b • w).im = a + b * w.im := by simp
    have h2 : 0 < (a • ((x : ℂ) + Complex.I) + b • w).im := by rw [e1]; positivity
    exact ⟨h2.le, fun h => by rw [mem_singleton_iff.1 h, Complex.ofReal_im] at h2; exact lt_irrefl _ h2⟩

end IGBlueprint.Lib.N72_8Fin.Tsn.Tte

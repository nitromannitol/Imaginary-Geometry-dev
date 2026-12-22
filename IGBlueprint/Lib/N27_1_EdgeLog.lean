import IGBlueprint.Lib.N27_1Pieces
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N27_1.Q025
open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 IGBlueprint.Lib.N25_6
namespace Items

variable {U : Window} {b : PlaneRay} {T s d q : ℝ}

open N4_2

/-- IG 27.1 piece 7.12: along the closed flank the exterior logarithm is the tip logarithm. -/
theorem edgeLog {e : Side} {a : ℝ} {p : ℝ → ℝ} {ψ : ℂ → ℂ}
    (h : ExitReg U b T) (hc : CleanSlit b T s d q)
    (hp : Flank b q s d e a p) (hl : LogExterior b q ψ) :
    ∀ x ∈ uIcc (-b.U q) a, ψ (edgeW b q x) = b.tipLog (p x) := by
  obtain ⟨hpc, hpq, hpa, -, hpm, hpe⟩ := hp
  obtain ⟨-, hsq, hqT, -⟩ := hc
  obtain ⟨-, -, -, -, hbd, hψ0⟩ := hl
  have hgeo := h.1.1
  have htc : ContinuousOn b.tipLog (Iic T) := h.2.2.2.1
  have hexpt : ∀ t ≤ T, Complex.exp (b.tipLog t) = b.η t := h.2.2.2.2.2.1
  set J := uIcc (-b.U q) a with hJ
  have h0J : -b.U q ∈ J := left_mem_uIcc
  have haJ : a ∈ J := right_mem_uIcc
  have hsign : 0 < e.sign * (a - (-b.U q)) :=
    (hpm a haJ _ h0J).1 (by rw [hpq]; exact hpa.trans hsq)
  have hple : ∀ x ∈ J, p x ≤ q := by
    intro x hx
    by_contra hlt
    rw [not_le] at hlt
    have h2 : 0 < e.sign * (-b.U q - x) := (hpm _ h0J x hx).1 (by rwa [hpq])
    rcases mem_uIcc.1 hx with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> cases e <;>
      simp only [Side.sign, Side.select] at hsign h2 <;> linarith
  have hpT : ∀ x ∈ J, p x ≤ T := fun x hx => (hple x hx).trans hqT.le
  have hw : ∀ x, (edgeW b q x).re = 0 := by
    intro x
    simp [edgeW]
  have hζ : ∀ x, Complex.exp (-(b.U q : ℂ)*I - edgeW b q x) = cis x := by
    intro x
    show _ = Complex.exp ((x : ℂ) * I)
    congr 1
    simp only [edgeW]
    push_cast
    ring
  have htip : b.inv q (cpt (-b.U q)) = pt (b.η q) := by
    have h1 := (hgeo.2.2.2 q hqT.le).2.1.2
    have harg : cis (cis (b.U q)).arg = cis (b.U q) := by
      have h3 := Complex.norm_mul_exp_arg_mul_I (cis (b.U q))
      rw [show ‖cis (b.U q)‖ = 1 from Complex.norm_exp_ofReal_mul_I _, Complex.ofReal_one,
        one_mul] at h3
      exact h3
    have key : ∀ u : ℝ, cis (-u) = (cis u)⁻¹ := fun u => by
      simp [cis, ← Complex.exp_neg]
    have h2 : cpt (b.w q) = cpt (-b.U q) := by
      show pt (cis (-(cis (b.U q)).arg)) = pt (cis (-b.U q))
      rw [key, key, harg]
    rwa [h2] at h1
  have hz : ∀ x ∈ J, diskLogPt b q (edgeW b q x) = b.η (p x) := by
    intro x hx
    have hx' : b.inv q (cpt x) = pt (b.η (p x)) := by
      by_cases h0 : x = -b.U q
      · rw [h0, hpq]
        exact htip
      · exact (hpe x hx h0).2
    show value (b.inv q (pt (Complex.exp (-(b.U q : ℂ)*I - edgeW b q x)))) = b.η (p x)
    rw [hζ, show pt (cis x) = cpt x from rfl, hx']
    rfl
  have hne : ∀ x ∈ J, diskLogPt b q (edgeW b q x) ≠ 0 := by
    intro x hx
    rw [hz x hx, ← hexpt _ (hpT x hx)]
    exact Complex.exp_ne_zero _
  have hψc : ContinuousOn (fun x => ψ (edgeW b q x)) J := by
    have hew : Continuous (edgeW b q) := by
      unfold edgeW
      fun_prop
    intro x hx
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨δ, hδ, hδb⟩ := Metric.continuousWithinAt_iff.1 (hbd _ (hne x hx) (hw x)).1
      (ε/2) (half_pos hε)
    obtain ⟨η, hη, hηb⟩ := Metric.continuous_iff.1 hew x (δ/2) (half_pos hδ)
    refine ⟨η, hη, fun y hy hxy => ?_⟩
    have h1 := hηb y hxy
    have hcy := (hbd _ (hne y hy) (hw y)).1.mono (subset_insert _ _)
    have hnb : (𝓝[rightHP] (edgeW b q y)).NeBot := by
      apply mem_closure_iff_nhdsWithin_neBot.1
      rw [show rightHP = {z : ℂ | 0 < z.re} from rfl, Complex.closure_setOf_lt_re]
      show 0 ≤ (edgeW b q y).re
      rw [hw]
    have h2 : dist (ψ (edgeW b q y)) (ψ (edgeW b q x)) ≤ ε/2 := by
      refine le_of_tendsto (hcy.tendsto.dist tendsto_const_nhds) ?_
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Metric.ball_mem_nhds (edgeW b q y) (half_pos hδ))] with z hz1 hz2
      refine (hδb (mem_insert_of_mem _ hz1) ?_).le
      have h3 := dist_triangle z (edgeW b q y) (edgeW b q x)
      have h4 := mem_ball.1 hz2
      linarith
    exact h2.trans_lt (half_lt_self hε)
  have htc' : ContinuousOn (fun x => b.tipLog (p x)) J := htc.comp hpc (fun x hx => hpT x hx)
  set g : ℝ → ℂ := fun x => ψ (edgeW b q x) - b.tipLog (p x) with hg
  have hgc : ContinuousOn g J := hψc.sub htc'
  have hgn : ∀ x ∈ J, ∃ n : ℤ, g x = n * (2 * π * I) := by
    intro x hx
    rw [← Complex.exp_eq_one_iff, hg]
    simp only
    rw [Complex.exp_sub, (hbd _ (hne x hx) (hw x)).2, hz x hx, hexpt _ (hpT x hx)]
    exact div_self (by rw [← hexpt _ (hpT x hx)]; exact Complex.exp_ne_zero _)
  have hg0 : g (-b.U q) = 0 := by
    have h1 : edgeW b q (-b.U q) = 0 := by simp [edgeW]
    rw [hg]
    simp only [h1, hψ0, hpq, sub_self]
  intro x hx
  obtain ⟨n, hn⟩ := hgn x hx
  have him : ∀ y ∈ J, ∀ m : ℤ, g y = m * (2 * π * I) → (g y).im / (2 * π) = m := by
    intro y _ m hm
    rw [hm]
    simp
  have hn0 : n = 0 := by
    by_contra hn0
    have hic : ContinuousOn (fun y => (g y).im / (2 * π)) J :=
      (Complex.continuous_im.comp_continuousOn hgc).div_const _
    have hmid : (n.sign : ℝ)/2 ∈ uIcc ((g (-b.U q)).im / (2 * π)) ((g x).im / (2 * π)) := by
      rw [hg0, him x hx n hn]
      simp only [Complex.zero_im, zero_div]
      rcases lt_or_gt_of_ne hn0 with h1 | h1
      · have h2 : (n:ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h1
        rw [Int.sign_eq_neg_one_of_neg h1, uIcc_of_ge (by linarith)]
        constructor <;> push_cast <;> linarith
      · have h2 : (1:ℝ) ≤ n := by exact_mod_cast h1
        rw [Int.sign_eq_one_of_pos h1, uIcc_of_le (by linarith)]
        constructor <;> push_cast <;> linarith
    have hsub : uIcc (-b.U q) x ⊆ J := uIcc_subset_uIcc_left hx
    obtain ⟨y, hy, hym⟩ := intermediate_value_uIcc (hic.mono hsub) hmid
    obtain ⟨m, hm⟩ := hgn y (hsub hy)
    have h3 : (m:ℝ) = (n.sign:ℝ)/2 := (him y (hsub hy) m hm).symm.trans hym
    have h4 : 2*m = n.sign := by exact_mod_cast (show (2:ℝ)*m = n.sign by linarith)
    have h5 : n.sign = 1 ∨ n.sign = -1 := by
      rcases lt_or_gt_of_ne hn0 with h1 | h1
      · exact Or.inr (Int.sign_eq_neg_one_of_neg h1)
      · exact Or.inl (Int.sign_eq_one_of_pos h1)
    omega
  have h1 : g x = 0 := by rw [hn, hn0]; simp
  exact sub_eq_zero.1 h1

end Items
end IGBlueprint.Lib.N27_1.Q025

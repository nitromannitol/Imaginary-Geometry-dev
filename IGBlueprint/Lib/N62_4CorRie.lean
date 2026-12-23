import IGBlueprint.Lib.N5_2FinA
import InteractingSLE.Foundations.Loewner.HullExists
import InteractingSLE.Foundations.Complex.Kernel
import Mathlib.Analysis.Convex.Contractible

/-! Symmetric conformal maps of the unit disc onto a disc from which the real line is taken away,
except for one open interval. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped ComplexConjugate

namespace IGBlueprint.Lib.N62_4Cor

open IGBlueprint IGBlueprint.Lib.N5_2Fin InteractingSLE
open SupercriticalConformalCovariance (IsConformalBijection)

/-- The disc of radius `r` without the real points outside `(l, u)`. -/
def slitDisc (r l u : ℝ) : Set ℂ := {z | z ∈ ball (0 : ℂ) r ∧ (z.im = 0 → z.re ∈ Ioo l u)}

theorem isOpen_slitDisc (r l u : ℝ) : IsOpen (slitDisc r l u) := by
  have : slitDisc r l u = ball 0 r ∩ ({z : ℂ | z.im ≠ 0} ∪ {z : ℂ | z.re ∈ Ioo l u}) := by
    ext z; simp only [slitDisc, mem_ofPred_eq, mem_inter_iff, mem_union, ne_eq]; tauto
  rw [this]
  exact isOpen_ball.inter ((isOpen_ne_fun continuous_im continuous_const).union
    (isOpen_Ioo.preimage continuous_re))

theorem conj_mem_slitDisc {r l u : ℝ} {z : ℂ} : conj z ∈ slitDisc r l u ↔ z ∈ slitDisc r l u := by
  simp [slitDisc]

theorem star_slitDisc {r l u c : ℝ} (hc : c ∈ Ioo l u) (hcr : |c| < r) :
    StarConvex ℝ (c : ℂ) (slitDisc r l u) := by
  intro z hz a b ha hb hab
  refine ⟨convex_ball (0 : ℂ) r (Sym.mem_ball_real.2 hcr) hz.1 ha hb hab, fun him => ?_⟩
  simp only [real_smul, add_im, mul_im, ofReal_re, ofReal_im, zero_mul, mul_zero, add_zero,
    zero_add] at him
  simp only [real_smul, add_re, mul_re, ofReal_re, ofReal_im, zero_mul, mul_zero, sub_zero]
  rcases mul_eq_zero.1 him with h | h
  · have : a = 1 := by linarith
    rw [h, this]; simpa using hc
  · exact convex_Ioo l u hc (hz.2 h) ha hb hab

theorem exists_slitMap {r l u c : ℝ} (hc : c ∈ Ioo l u) (hl : -r ≤ l) (hu : u ≤ r) :
    ∃ Q, Sym 1 Q ∧ ∀ w, (∃ z ∈ ball (0 : ℂ) 1, (c : ℂ) + Q z = w) ↔ w ∈ slitDisc r l u := by
  have hcr : |c| < r := abs_lt.2 ⟨by linarith [hc.1], by linarith [hc.2]⟩
  have hr : 0 < r := (abs_nonneg c).trans_lt hcr
  set U := slitDisc r l u with hU
  have hUo : IsOpen U := isOpen_slitDisc r l u
  have hcU : (c : ℂ) ∈ U := ⟨Sym.mem_ball_real.2 hcr, fun _ => by simpa using hc⟩
  have hst : StarConvex ℝ (c : ℂ) U := star_slitDisc hc hcr
  have hUc : IsConnected U := (hst.isPathConnected hcU).isConnected
  have hsc : IsSimplyConnected U := by
    let _ := hst.contractibleSpace ⟨_, hcU⟩
    change SimplyConnectedSpace U
    infer_instance
  have hne : U ≠ univ := fun h => by
    have : ((r : ℝ) : ℂ) ∈ U := h ▸ mem_univ _
    have := Sym.mem_ball_real.1 this.1
    exact (le_abs_self r).not_gt this
  obtain ⟨F, ⟨hF, hF0, hF'⟩, hG, hG0, hG'⟩ := exists_isConformalBijection_ball_and_inv hUo hUc hsc hne hcU
  obtain ⟨hFre, hFim⟩ := Complex.pos_iff.1 hF'
  -- symmetry of `F`
  have hsym : ∀ w ∈ U, F (conj w) = conj (F w) := by
    set K : ℂ → ℂ := conj ∘ F ∘ conj with hK
    have hKb : IsConformalBijection K U (ball 0 1) := by
      refine ⟨fun w hw => ?_, fun w hw => ?_, fun w hw w' hw' h => ?_, fun v hv => ?_⟩
      · have hd : DifferentiableAt ℂ F (conj w) :=
          hF.1.differentiableAt (hUo.mem_nhds (conj_mem_slitDisc.2 hw))
        exact (differentiableAt_conj_conj_iff.2 hd).differentiableWithinAt
      · have := hF.2.mapsTo (conj_mem_slitDisc.2 hw)
        simp only [hK, Function.comp_apply, mem_ball_zero_iff, Complex.norm_conj] at this ⊢
        exact this
      · simp only [hK, Function.comp_apply] at h
        have := hF.2.injOn (conj_mem_slitDisc.2 hw) (conj_mem_slitDisc.2 hw')
          (by simpa using congrArg conj h)
        simpa using congrArg conj this
      · have hcu : conj v ∈ ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff, Complex.norm_conj]; exact mem_ball_zero_iff.1 hv
        obtain ⟨y, hy, hyu⟩ := hF.2.surjOn hcu
        refine ⟨conj y, conj_mem_slitDisc.2 hy, ?_⟩
        simp [hK, hyu]
    have hK0 : K c = 0 := by simp [hK, hF0]
    have hdK : deriv K c = conj (deriv F c) := by
      rw [hK, deriv_conj_conj]; simp
    have hEq := isConformalBijection_unique_of_deriv_pos hUo hcU hF hKb hF0 hK0 hFre hFim.symm
      (by rw [hdK, conj_re]; exact hFre) (by rw [hdK, conj_im, ← hFim, neg_zero])
    intro w hw
    have := hEq (conj_mem_slitDisc.2 hw)
    simp only [hK, Function.comp_apply, conj_conj] at this
    exact this
  set G := Function.invFunOn F U with hGd
  have hGF : ∀ z ∈ ball (0 : ℂ) 1, F (G z) = z := fun z hz =>
    Function.invFunOn_eq (hF.2.surjOn hz)
  have hGs : ∀ z ∈ ball (0 : ℂ) 1, G (conj z) = conj (G z) := fun z hz => by
    have hcz : conj z ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_conj]; exact mem_ball_zero_iff.1 hz
    refine hF.2.injOn (hG.2.mapsTo hcz) (conj_mem_slitDisc.2 (hG.2.mapsTo hz)) ?_
    rw [hGF _ hcz, hsym _ (hG.2.mapsTo hz), hGF _ hz]
  have hGr : ∀ z ∈ ball (0 : ℂ) 1, (G z).im = 0 → z.im = 0 := fun z hz h => by
    have h1 : conj (G z) = G z := conj_eq_iff_im.2 h
    have h2 := hsym _ (hG.2.mapsTo hz)
    rw [h1, hGF z hz] at h2
    exact conj_eq_iff_im.1 h2.symm
  have hd0 : HasDerivAt G (deriv G 0) 0 :=
    (hG.1.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasDerivAt
  obtain ⟨hre, -⟩ := Complex.pos_iff.1 hG'
  refine ⟨fun z => G z - c, ⟨one_pos, hG.1.sub_const _, fun z hz w hw h => ?_, fun x hx => ?_, ?_, ?_⟩, ?_⟩
  · exact hG.2.injOn hz hw (sub_left_injective h)
  · have := hGs x (Sym.mem_ball_real.2 hx)
    rw [conj_ofReal] at this
    simpa using conj_eq_iff_im.1 this.symm
  · -- the upper side
    obtain ⟨ε, hε, hεb, hεG⟩ : ∃ ε : ℝ, 0 < ε ∧ (ε : ℂ) * I ∈ ball (0 : ℂ) 1 ∧
        0 < (G ((ε : ℂ) * I)).im := by
      have h1 := hd0.tendsto_slope_zero
      have h2 : Tendsto (fun ε : ℝ => (ε : ℂ) * I) (𝓝[>] 0) (𝓝[≠] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have : Tendsto (fun ε : ℝ => (ε : ℂ) * I) (𝓝 0) (𝓝 ((0 : ℝ) * I)) :=
            (continuous_ofReal.mul continuous_const).tendsto 0
          simpa using this.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with ε hε
          exact mul_ne_zero (ofReal_ne_zero.2 (ne_of_gt hε)) I_ne_zero
      have h4 := ((Complex.continuous_re.tendsto _).comp (h1.comp h2)).eventually (lt_mem_nhds hre)
      have h5 : ∀ᶠ ε : ℝ in 𝓝[>] 0, (ε : ℂ) * I ∈ ball (0 : ℂ) 1 :=
        (h2.mono_right nhdsWithin_le_nhds).eventually (isOpen_ball.mem_nhds (mem_ball_self one_pos))
      obtain ⟨ε, ⟨hε4, hε5⟩, hεpos⟩ := (h4.and h5).and self_mem_nhdsWithin |>.exists
      refine ⟨ε, hεpos, hε5, ?_⟩
      simp only [Function.comp_apply, zero_add, hG0, smul_eq_mul] at hε4
      have : ((ε : ℂ) * I)⁻¹ * (G ((ε : ℂ) * I) - c) =
          (G ((ε : ℂ) * I) - c) * (-I) * ((ε⁻¹ : ℝ) : ℂ) := by
        rw [mul_inv, Complex.inv_I, ofReal_inv]; ring
      rw [this] at hε4
      simp only [mul_re, mul_im, neg_re, neg_im, I_re, I_im, ofReal_re, ofReal_im, sub_im, sub_re] at hε4
      have : 0 < (G ((ε : ℂ) * I)).im * ε⁻¹ := by linarith
      exact (mul_pos_iff_of_pos_right (inv_pos.2 hεpos)).1 this
    have hconn : IsPreconnected (ball (0 : ℂ) 1 ∩ {z | 0 < z.im}) :=
      ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected
    have hsub : G '' (ball (0 : ℂ) 1 ∩ {z | 0 < z.im}) ⊆ {v : ℂ | 0 < v.im} ∪ {v : ℂ | v.im < 0} := by
      rintro _ ⟨w, ⟨hw, hwH⟩, rfl⟩
      rcases lt_trichotomy (G w).im 0 with h | h | h
      · exact Or.inr h
      · exact absurd (hGr w hw h) (ne_of_gt hwH)
      · exact Or.inl h
    have hdisj : Disjoint {v : ℂ | 0 < v.im} {v : ℂ | v.im < 0} := by
      rw [Set.disjoint_left]; intro v h1 h2; exact lt_asymm (show 0 < v.im from h1) h2
    have hεH : (ε : ℂ) * I ∈ ball (0 : ℂ) 1 ∩ {z | 0 < z.im} := ⟨hεb, by simpa using hε⟩
    intro z hz hzi
    rcases (hconn.image G (hG.1.continuousOn.mono inter_subset_left)).subset_or_subset
        (isOpen_lt continuous_const continuous_im) (isOpen_lt continuous_im continuous_const)
        hdisj hsub with h | h
    · simpa using h ⟨z, ⟨hz, hzi⟩, rfl⟩
    · exact absurd (show (G ((ε : ℂ) * I)).im < 0 from h ⟨_, hεH, rfl⟩) (not_lt.2 hεG.le)
  · show G 0 - c = 0
    rw [hG0, sub_self]
  · intro w
    constructor
    · rintro ⟨z, hz, rfl⟩
      show (c : ℂ) + (G z - c) ∈ U
      rw [add_sub_cancel]; exact hG.2.mapsTo hz
    · intro hw
      obtain ⟨z, hz, rfl⟩ := hG.2.surjOn hw
      exact ⟨z, hz, by simp⟩

end IGBlueprint.Lib.N62_4Cor

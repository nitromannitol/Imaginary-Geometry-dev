import IGBlueprint.Lib.N29_1TurnConstant
import IGBlueprint.Lib.N29_1ArgExp
import IGBlueprint.Lib.N29_1W
import IGBlueprint.Lib.N27_5Deck
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Convex.Contractible

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace IGBlueprint.Lib.N29_1
open IGBlueprint

/-- The directed secants of a proper line have the normalization used by `logSecants`.
A logarithm exists on the convex time triangle. On any rectangle of sufficiently early first
times, its argument differs from the principal argument by one constant integer turn. -/
theorem logSecants_spec {f : ℝ → ℂ} (hf : ProperLine f) :
    liftedSecants univ f (logSecants univ f) ∧
      ∀ t : ℝ, ∀ᶠ s in atBot, logSecants univ f s t = (f t - f s).arg := by
  let D : Set (ℝ × ℝ) := {p | p.1 < p.2}
  let B : ℝ × ℝ → ℂ := fun p => f p.2 - f p.1
  have hDo : IsOpen D := isOpen_lt continuous_fst continuous_snd
  have hDc : Convex ℝ D := by
    intro x hx y hy a b ha hb _
    change x.1 < x.2 at hx
    change y.1 < y.2 at hy
    change a * x.1 + b * y.1 < a * x.2 + b * y.2
    rcases eq_or_lt_of_le ha with h | h
    · have hb' : 0 < b := by linarith
      simpa [← h] using mul_lt_mul_of_pos_left hy hb'
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx h) (mul_le_mul_of_nonneg_left hy.le hb)
  have : ContractibleSpace D := hDc.contractibleSpace ⟨(0, 1), by norm_num [D]⟩
  have hBc : Continuous B := (hf.cont.comp continuous_snd).sub (hf.cont.comp continuous_fst)
  have hne : ∀ p ∈ D, B p ≠ 0 := fun p hp => sub_ne_zero.2 (hf.inj.ne hp.ne')
  obtain ⟨L, hL, hLexp⟩ := Complex.exists_continuousOn_eqOn_exp_comp
    (U := D) (show SimplyConnectedSpace D from inferInstance) hDo hBc.continuousOn (by
      rintro ⟨p, hp, h⟩
      exact hne p hp h)
  let G : Set (ℝ × ℝ) := {p ∈ D | 0 < (B p).re}
  let d : ℝ × ℝ → ℝ := fun p => (L p).im - (B p).arg
  have hd : ContinuousOn d G :=
    (Complex.continuous_im.comp_continuousOn (hL.mono inter_subset_left)).sub
      (Complex.continuousOn_arg.comp hBc.continuousOn fun p hp =>
        Complex.mem_slitPlane_iff.2 (Or.inl hp.2))
  have hint : ∀ p ∈ G, ∃ j : ℤ, d p = j * fullTurn := by
    intro p hp
    have heq : Complex.exp (L p) = Complex.exp (Complex.log (B p)) :=
      (hLexp hp.1).trans (Complex.exp_log (hne p hp.1)).symm
    obtain ⟨j, hj⟩ := Complex.exp_eq_exp_iff_exists_int.1 heq
    refine ⟨j, ?_⟩
    have him := congrArg Complex.im hj
    simp [Complex.mul_im, Complex.log_im] at him
    simp only [d, fullTurn]
    linarith
  have low (t : ℝ) : ∃ m : ℝ, Iio m ×ˢ uIcc 0 t ⊆ G := by
    obtain ⟨v, hv, hmin⟩ := isCompact_uIcc.exists_isMinOn nonempty_uIcc
      (Complex.continuous_re.comp hf.cont).continuousOn
    obtain ⟨m, hm⟩ := eventually_atBot.1 (hf.lo.eventually (eventually_lt_atBot (f v).re))
    refine ⟨min m (min 0 t), fun p hp => ?_⟩
    have hpm : p.1 < m := hp.1.trans_le (min_le_left _ _)
    have hpt : p.1 < p.2 := (hp.1.trans_le (min_le_right _ _)).trans_le hp.2.1
    have hpos : (f p.1).re < (f p.2).re := (hm p.1 hpm.le).trans_le (hmin hp.2)
    exact ⟨hpt, by simpa [B, Complex.sub_re] using sub_pos.2 hpos⟩
  obtain ⟨m₀, hm₀⟩ := low 0
  let p₀ : ℝ × ℝ := (m₀ - 1, 0)
  have hp₀ : p₀ ∈ Iio m₀ ×ˢ uIcc 0 0 :=
    ⟨by change m₀ - 1 < m₀; linarith, left_mem_uIcc⟩
  let a : ℝ → ℝ → ℝ := fun s t => (L (s, t)).im - d p₀
  have hnormalize (t : ℝ) : ∀ᶠ s in atBot, a s t = (f t - f s).arg := by
    obtain ⟨m, hm⟩ := low t
    filter_upwards [eventually_lt_atBot m, eventually_lt_atBot m₀] with s hs hs₀
    have h1 : d (s, t) = d (s, 0) := connected_turn_constant
      (isPreconnected_Iio.prod isPreconnected_uIcc) (hd.mono hm)
      (fun p hp => hint p (hm hp)) ⟨hs, right_mem_uIcc⟩ ⟨hs, left_mem_uIcc⟩
    have h2 : d (s, 0) = d p₀ := connected_turn_constant
      (isPreconnected_Iio.prod isPreconnected_uIcc) (hd.mono hm₀)
      (fun p hp => hint p (hm₀ hp)) ⟨hs₀, left_mem_uIcc⟩ hp₀
    have h := h1.trans h2
    change (L (s, t)).im - (f t - f s).arg = d p₀ at h
    change (L (s, t)).im - d p₀ = (f t - f s).arg
    linarith
  obtain ⟨j, hj⟩ := hint p₀ (hm₀ hp₀)
  have hdomain : secantDomain (univ : Set ℝ) = D := by ext p; simp [secantDomain, D]
  have ha : liftedSecants univ f a := by
    unfold liftedSecants
    rw [hdomain]
    refine ⟨(Complex.continuous_im.comp_continuousOn hL).sub continuousOn_const, fun p hp => ?_⟩
    have hexp : Complex.exp (L p) = B p := hLexp hp
    have hnorm : ‖B p‖ = Real.exp (L p).re := by rw [← hexp, Complex.norm_exp]
    have harg : ArgOf (L p).im (B p) := by
      refine ⟨hne p hp, ?_⟩
      rw [hnorm, ← hexp, Complex.exp_eq_exp_re_mul_sin_add_cos, cis,
        Complex.exp_mul_I]
      simp
    have ha' : a p.1 p.2 = (L p).im + (-j : ℤ) * fullTurn := by
      simp [a, hj, sub_eq_add_neg]
    rw [ha']
    exact (argOf_add_int_mul (-j)).2 harg
  have hchoice := Classical.epsilon_spec (p := fun a => liftedSecants univ f a ∧
    ∀ t ∈ (univ : Set ℝ), ∀ᶠ s in atBot, a s t = (f t - f s).arg)
    ⟨a, ha, fun t _ => hnormalize t⟩
  exact ⟨hchoice.1, fun t => hchoice.2 t (mem_univ _)⟩

/-- A proper line with the normalized secants is a local arc at every finite time. -/
end IGBlueprint.Lib.N29_1

import IGBlueprint.Lib.N29_1TurnConstant
import IGBlueprint.Lib.N29_1ArgExp
import IGBlueprint.Lib.N27_2Turn
import IGBlueprint.Lib.N29_1V
import IGBlueprint.Lib.N27_1WallGap

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric

private theorem ordConnected_of_down136 {I : Set ℝ} (hId : ∀ t ∈ I, Iic t ⊆ I) : I.OrdConnected :=
  ⟨fun _ _ _ hy => Icc_subset_Iic_self.trans (hId _ hy)⟩

private theorem argOf_turn136 {x : ℝ} {w : ℂ} (j : ℤ) (h : ArgOf x w) :
    ArgOf (x + j * fullTurn) w := by
  refine ⟨h.1, h.2.trans ?_⟩
  congr 1
  unfold cis
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨-j, ?_⟩
  simp only [fullTurn]
  push_cast
  ring

theorem LiveLift {I : Set ℝ} {v : ℝ → ℂ} (ho : IsOpen I) (hn : I.Nonempty)
    (hd : ∀ t ∈ I, Iic t ⊆ I) (hc : ContinuousOn v I) (hi : InjOn v I)
    (ht : Tendsto (Complex.re ∘ v) atBot atBot) :
    liftedSecants I v (logSecants I v) ∧
    ∀ t ∈ I, ∀ᶠ s in atBot, logSecants I v s t = (v t - v s).arg := by
  obtain ⟨b, hb⟩ := hn
  let D : Set (ℝ × ℝ) := secantDomain I
  let B : ℝ × ℝ → ℂ := fun p => v p.2 - v p.1
  have hIc : Convex ℝ I := convex_iff_ordConnected.2 (ordConnected_of_down136 hd)
  have hDo : IsOpen D := (ho.preimage continuous_fst).inter
    ((ho.preimage continuous_snd).inter (isOpen_lt continuous_fst continuous_snd))
  have hDc : Convex ℝ D := by
    intro x hx y hy a c ha hc' hac
    refine ⟨?_, ?_, ?_⟩
    · simpa using hIc hx.1 hy.1 ha hc' hac
    · simpa using hIc hx.2.1 hy.2.1 ha hc' hac
    · have hx' : x.1 < x.2 := hx.2.2
      have hy' : y.1 < y.2 := hy.2.2
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      rcases eq_or_lt_of_le ha with h | h
      · have hc'' : 0 < c := by linarith
        simpa [← h] using mul_lt_mul_of_pos_left hy' hc''
      · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx' h)
          (mul_le_mul_of_nonneg_left hy'.le hc')
  have hb1 : b - 1 ∈ I := hd b hb (show b - 1 ≤ b by linarith)
  have : ContractibleSpace D :=
    hDc.contractibleSpace ⟨(b - 1, b), hb1, hb, show b - 1 < b by linarith⟩
  have hBc : ContinuousOn B D :=
    (hc.comp continuous_snd.continuousOn fun p hp => hp.2.1).sub
      (hc.comp continuous_fst.continuousOn fun p hp => hp.1)
  have hne : ∀ p ∈ D, B p ≠ 0 := fun p hp => sub_ne_zero.2 (hi.ne hp.2.1 hp.1 hp.2.2.ne')
  obtain ⟨L, hL, hLexp⟩ := Complex.exists_continuousOn_eqOn_exp_comp
    (U := D) (show SimplyConnectedSpace D from inferInstance) hDo hBc (by
      rintro ⟨p, hp, h⟩
      exact hne p hp h)
  let G : Set (ℝ × ℝ) := {p ∈ D | 0 < (B p).re}
  let d : ℝ × ℝ → ℝ := fun p => (L p).im - (B p).arg
  have hdG : ContinuousOn d G :=
    (Complex.continuous_im.comp_continuousOn (hL.mono inter_subset_left)).sub
      (Complex.continuousOn_arg.comp (hBc.mono inter_subset_left) fun p hp =>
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
  have low (t : ℝ) (htI : t ∈ I) : ∃ m : ℝ, Iio m ×ˢ uIcc b t ⊆ G := by
    have hK : uIcc b t ⊆ I := (ordConnected_of_down136 hd).uIcc_subset hb htI
    obtain ⟨w, hw, hmin⟩ := isCompact_uIcc.exists_isMinOn nonempty_uIcc
      (Complex.continuous_re.comp_continuousOn (hc.mono hK))
    obtain ⟨m, hm⟩ := eventually_atBot.1 (ht.eventually (eventually_lt_atBot (v w).re))
    refine ⟨min m (min b t), fun p hp => ?_⟩
    have hpm : p.1 < m := hp.1.trans_le (min_le_left _ _)
    have hp1 : p.1 < min b t := hp.1.trans_le (min_le_right _ _)
    have hmin2 : min b t ≤ p.2 := by
      rcases Set.mem_uIcc.1 hp.2 with h | h
      · exact min_le_iff.2 (Or.inl h.1)
      · exact min_le_iff.2 (Or.inr h.1)
    have hp1I : p.1 ∈ I := hd b hb (hp1.le.trans (min_le_left _ _))
    have hpos : (v p.1).re < (v p.2).re :=
      (hm p.1 hpm.le).trans_le (hmin hp.2)
    exact ⟨⟨hp1I, hK hp.2, hp1.trans_le hmin2⟩, by simpa [B, Complex.sub_re] using sub_pos.2 hpos⟩
  obtain ⟨m₀, hm₀⟩ := low b hb
  let p₀ : ℝ × ℝ := (m₀ - 1, b)
  have hp₀ : p₀ ∈ Iio m₀ ×ˢ uIcc b b := ⟨by change m₀ - 1 < m₀; linarith, left_mem_uIcc⟩
  let a : ℝ → ℝ → ℝ := fun s t => (L (s, t)).im - d p₀
  have hnormalize : ∀ t ∈ I, ∀ᶠ s in atBot, a s t = (v t - v s).arg := by
    intro t htI
    obtain ⟨m, hm⟩ := low t htI
    filter_upwards [eventually_lt_atBot m, eventually_lt_atBot m₀] with s hs hs₀
    have h1 : d (s, t) = d (s, b) := N29_1.connected_turn_constant
      (isPreconnected_Iio.prod isPreconnected_uIcc) (hdG.mono hm)
      (fun p hp => hint p (hm hp)) ⟨hs, right_mem_uIcc⟩ ⟨hs, left_mem_uIcc⟩
    have h2 : d (s, b) = d p₀ := N29_1.connected_turn_constant
      (isPreconnected_Iio.prod isPreconnected_uIcc) (hdG.mono hm₀)
      (fun p hp => hint p (hm₀ hp)) ⟨hs₀, left_mem_uIcc⟩ hp₀
    have h := h1.trans h2
    change (L (s, t)).im - (v t - v s).arg = d p₀ at h
    change (L (s, t)).im - d p₀ = (v t - v s).arg
    linarith
  obtain ⟨j, hj⟩ := hint p₀ (hm₀ hp₀)
  have ha : liftedSecants I v a := by
    refine ⟨(Complex.continuous_im.comp_continuousOn hL).sub continuousOn_const, fun p hp => ?_⟩
    have hexp : Complex.exp (L p) = B p := hLexp hp
    have hnorm : ‖B p‖ = Real.exp (L p).re := by rw [← hexp, Complex.norm_exp]
    have harg : ArgOf (L p).im (B p) := by
      refine ⟨hne p hp, ?_⟩
      rw [hnorm, ← hexp, Complex.exp_eq_exp_re_mul_sin_add_cos, cis, Complex.exp_mul_I]
      simp
    have ha' : a p.1 p.2 = (L p).im + (-j : ℤ) * fullTurn := by
      simp [a, hj, sub_eq_add_neg]
    rw [ha']
    exact argOf_turn136 (-j) harg
  exact Classical.epsilon_spec (p := fun a => liftedSecants I v a ∧
    ∀ t ∈ I, ∀ᶠ s in atBot, a s t = (v t - v s).arg) ⟨a, ha, hnormalize⟩

end IGBlueprint.Lib.N27_1

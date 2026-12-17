import IGBlueprint.Lib.N29_1Deck
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Convex.Contractible

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N29_1

open IGBlueprint

private theorem connected_turn_constant {X : Type} [TopologicalSpace X] {U : Set X}
    (hU : IsPreconnected U) {d : X → ℝ} (hd : ContinuousOn d U)
    (hint : ∀ x ∈ U, ∃ j : ℤ, d x = j * fullTurn) {x y : X} (hx : x ∈ U) (hy : y ∈ U) :
    d x = d y := by
  have hturn : 0 < fullTurn := by unfold fullTurn; positivity
  let j := fun z => ⌊d z / fullTurn⌋
  have hj : ∀ z ∈ U, (j z : ℝ) = d z / fullTurn := by
    intro z hz
    obtain ⟨n, hn⟩ := hint z hz
    have h : d z / fullTurn = n := by rw [hn, mul_div_cancel_right₀ _ hturn.ne']
    simp [j, h]
  have hjc : ContinuousOn j U := Int.isClosedEmbedding_coe_real.isEmbedding.continuousOn_iff.2
    ((hd.div_const _).congr hj)
  have heq := hU.constant hjc hx hy
  have := (hj x hx).symm.trans ((congrArg (fun k : ℤ => (k : ℝ)) heq).trans (hj y hy))
  exact (div_left_inj' hturn.ne').mp this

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
theorem localArc_of_logSecants {a : Passage} (hI : a.I = univ) (ha : ProperLine a.pos)
    (harg : a.arg = logSecants a.I a.pos) (s : ℝ) : a.localArc s := by
  have h := (logSecants_spec ha).1
  rw [← hI, ← harg] at h
  have hsub : Icc (s - 1) (s + 1) ⊆ a.I := by rw [hI]; exact subset_univ _
  have hsec : secantDomain (Icc (s - 1) (s + 1)) ⊆ secantDomain a.I :=
    fun _ hp => ⟨hsub hp.1, hsub hp.2.1, hp.2.2⟩
  exact ⟨1, zero_lt_one, hsub, ha.cont.continuousOn, ha.inj.injOn,
    h.1.mono hsec, fun p hp => h.2 p (hsec hp)⟩

private theorem exp_slope_pos : ∃ ε > (0 : ℝ), ∀ z : ℂ, ‖z‖ < ε → z ≠ 0 →
    0 < ((Complex.exp z - 1) / z).re := by
  let Q := Function.update (fun z : ℂ => (Complex.exp z - Complex.exp 0) / (z - 0)) 0
    (Complex.exp 0)
  have hQ : ContinuousAt Q 0 := (Complex.hasDerivAt_exp 0).continuousAt_div
  have hQ0 : 0 < (Q 0).re := by simp [Q]
  have hpos : ∀ᶠ z in 𝓝 (0 : ℂ), (0 : ℝ) < (Q z).re :=
    (Complex.continuous_re.continuousAt.comp hQ).preimage_mem_nhds (Ioi_mem_nhds hQ0)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hpos
  refine ⟨ε, hε, fun z hz hz0 => ?_⟩
  have h := hball (show dist z 0 < ε by simpa using hz)
  simpa [Q, Function.update_of_ne hz0] using h

private theorem argOf_product {x y : ℝ} {z w : ℂ} (hz : ArgOf x z) (hw : ArgOf y w) :
    ArgOf (x + y) (z * w) := by
  refine ⟨mul_ne_zero hz.1 hw.1, ?_⟩
  rw [norm_mul, Complex.ofReal_mul, N21_2.cis_add, ← mul_mul_mul_comm, ← hz.2, ← hw.2]

private theorem argOf_exp_im (z : ℂ) : ArgOf z.im (Complex.exp z) := by
  refine ⟨Complex.exp_ne_zero _, ?_⟩
  rw [Complex.norm_exp, cis, Complex.exp_mul_I, Complex.ofReal_exp]
  exact Complex.exp_eq_exp_re_mul_sin_add_cos z

/-- Projection preserves the local arc property of a proper log line, with exactly the
`expTurn` correction in the frozen projected secants. -/
theorem project_localArc_of_logSecants {a : Passage} (hI : a.I = univ) (ha : ProperLine a.pos)
    (harg : a.arg = logSecants a.I a.pos) (z : ℂ) (s : ℝ) : (a.project z).localArc s := by
  have h := (logSecants_spec ha).1
  rw [← hI, ← harg] at h
  obtain ⟨ε, hε, hpos⟩ := exp_slope_pos
  let r := min 1 (ε / 3)
  have hr : 0 < r := lt_min one_pos (by linarith)
  have hr₁ : r ≤ 1 := min_le_left _ _
  have hrε : r ≤ ε / 3 := min_le_right _ _
  obtain ⟨δ, hδ, hδc⟩ := Metric.continuousAt_iff.1 ha.cont.continuousAt r hr
  let J := Icc (s - δ / 2) (s + δ / 2)
  have hJ : J ⊆ a.I := by rw [hI]; exact subset_univ _
  have hrad (t : ℝ) (ht : t ∈ J) : dist (a.pos t) (a.pos s) < r := by
    apply hδc
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  have hJball : MapsTo a.pos J (Metric.ball (a.pos s) 1) := fun t ht => (hrad t ht).trans_le hr₁
  have hpc : Continuous (a.project z).pos := (Complex.continuous_exp.comp ha.cont).add continuous_const
  have hinj : InjOn (a.project z).pos J := fun x hx y hy hxy =>
    ha.inj (exp_injOn_ball _ (hJball hx) (hJball hy) (add_right_cancel hxy))
  have hsub : secantDomain J ⊆ secantDomain a.I := fun p hp => ⟨hJ hp.1, hJ hp.2.1, hp.2.2⟩
  let d := fun p : ℝ × ℝ => a.pos p.2 - a.pos p.1
  let q := fun p => (Complex.exp (d p) - 1) / d p
  have hdc : Continuous d := (ha.cont.comp continuous_snd).sub (ha.cont.comp continuous_fst)
  have hdne (p : ℝ × ℝ) (hp : p ∈ secantDomain J) : d p ≠ 0 :=
    sub_ne_zero.2 (ha.inj.ne hp.2.2.ne')
  have hdlt (p : ℝ × ℝ) (hp : p ∈ secantDomain J) : ‖d p‖ < ε := by
    calc
      ‖d p‖ ≤ dist (a.pos p.2) (a.pos s) + dist (a.pos p.1) (a.pos s) := by
        simpa [d, dist_eq_norm, norm_sub_rev] using dist_triangle (a.pos p.2) (a.pos s) (a.pos p.1)
      _ < ε := by linarith [hrad p.2 hp.2.1, hrad p.1 hp.1]
  have hqc : ContinuousOn q (secantDomain J) :=
    (((Complex.continuous_exp.comp hdc).sub continuous_const).continuousOn).div hdc.continuousOn hdne
  have hqpos (p : ℝ × ℝ) (hp : p ∈ secantDomain J) : 0 < (q p).re := hpos _ (hdlt p hp) (hdne p hp)
  have hqarg : ContinuousOn (fun p => (q p).arg) (secantDomain J) :=
    Complex.continuousOn_arg.comp hqc fun p hp => Complex.mem_slitPlane_iff.2 (Or.inl (hqpos p hp))
  have hrewrite (p : ℝ × ℝ) (hp : p ∈ secantDomain J) :
      (a.project z).arg p.1 p.2 = a.arg p.1 p.2 + ((a.pos p.1).im + (q p).arg) := by
    simp [Passage.project, expTurn, q, d, ha.inj.ne hp.2.2.ne]
  refine ⟨δ / 2, by linarith, hJ, hpc.continuousOn, hinj, ?_, fun p hp => ?_⟩
  · exact ((h.1.mono hsub).add ((Complex.continuous_im.comp (ha.cont.comp continuous_fst)).continuousOn.add
      hqarg)).congr hrewrite
  · rw [hrewrite p hp]
    have heq : (a.project z).pos p.2 - (a.project z).pos p.1 =
        d p * (Complex.exp (a.pos p.1) * q p) := by
      change Complex.exp (a.pos p.2) + z - (Complex.exp (a.pos p.1) + z) = _
      have hne := hdne p hp
      dsimp only [d, q] at hne ⊢
      rw [Complex.exp_sub]
      field_simp [hne, Complex.exp_ne_zero]
      ring
    rw [heq]
    have hqne : q p ≠ 0 := fun he => by simpa [he] using hqpos p hp
    exact argOf_product (h.2 p (hsub hp))
      (argOf_product (argOf_exp_im _) ⟨hqne, (Complex.norm_mul_exp_arg_mul_I _).symm⟩)

end IGBlueprint.Lib.N29_1

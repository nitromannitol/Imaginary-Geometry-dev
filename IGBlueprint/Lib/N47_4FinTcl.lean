import IGBlueprint.Lib.N47_4FinTrs
import IGBlueprint.Lib.N29_7FinPhase
import IGBlueprint.Lib.N25_6FinCollar

/-!
# Node 47.4, the last cell: the lifts of the divided differences

The chart `F` factors through the charts `G n` off small half-discs, `F = G n ∘ φ n`. If the lifts `T n` for `G n` agree at one real pair, there is a lift for `F` which is
`T n` at the real pairs (`exists_turn`, `turn_real`), and the arguments of the derivatives converge (`arg_conv`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology
open scoped Real

namespace IGBlueprint.Lib.N47_4Fin

open IGBlueprint IGBlueprint.Lib

/-- The value of a lift at the diagonal. -/
def dg (T : ℂ → ℂ → ℝ) (z : ℂ) : ℝ := limUnder (𝓝[≠] z) (T z)

theorem lift_dg {F : ℂ → ℂ} {T : ℂ → ℂ → ℝ} (hd : DifferentiableOn ℂ F H) (hi : InjOn F H) (hT : PairLift (closure H) F T) :
    Lift H F (dg T) ∧ ∀ z ∈ H, Tendsto (T z) (𝓝[≠] z) (𝓝 (dg T z)) := by
  obtain ⟨Θ, h1, h2, h3⟩ := N29_7Fin.turn_diag hd hi (N27_3Fin.pairLift_mono hT subset_closure)
  have h4 : ∀ z ∈ H, Tendsto (T z) (𝓝[≠] z) (𝓝 (Θ (z, z))) := fun z hz => by
    have h5 : ContinuousAt (fun w : ℂ => Θ (z, w)) z :=
      ContinuousAt.comp (f := fun w : ℂ => (z, w)) (h1.continuousAt ((QuantumZipper.isOpen_H.prod QuantumZipper.isOpen_H).mem_nhds ⟨hz, hz⟩))
        (by fun_prop)
    refine (h5.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (QuantumZipper.isOpen_H.mem_nhds hz)] with w hw hwH
    exact (h3 (z, w) ⟨hz, hwH⟩ (Ne.symm hw)).symm
  have h5 : ∀ z ∈ H, dg T z = Θ (z, z) := fun z hz => (h4 z hz).limUnder_eq
  refine ⟨⟨ContinuousOn.congr (h1.comp (f := fun z : ℂ => (z, z)) (by fun_prop) fun z hz => ⟨hz, hz⟩) h5, fun z hz => ?_⟩, fun z hz => by
    rw [h5 z hz]; exact h4 z hz⟩
  rw [h5 z hz]
  have := h2 (z, z) ⟨hz, hz⟩
  rwa [dslope_same] at this

theorem Trans.cl {φ : ℂ → ℂ} {r : ℝ} (h : Trans φ r) {z : ℂ} (hz : z ∈ Ann r) : φ z ∈ closure H := by
  rcases (clH.1 hz.1).eq_or_lt with h1 | h1
  · have h2 : z = ((z.re : ℝ) : ℂ) := Complex.ext rfl h1.symm
    have h3 := hz.2
    rw [h2, Complex.norm_real, Real.norm_eq_abs] at h3
    rw [clH, h2, h.real _ h3]
  · exact subset_closure (h.up z h1 hz.2)

/-- The quotient of the divided differences. -/
def quo (φ : ℂ → ℂ) (z w : ℂ) : ℂ := (φ w - φ z) / (w - z)

theorem quo_near {φ : ℂ → ℂ} {z w : ℂ} {ε : ℝ} (h : ‖φ w - φ z - (w - z)‖ ≤ ε * ‖w - z‖) (hzw : z ≠ w) : ‖quo φ z w - 1‖ ≤ ε := by
  have h1 : w - z ≠ 0 := sub_ne_zero.2 hzw.symm
  have h2 : quo φ z w - 1 = (φ w - φ z - (w - z)) / (w - z) := by unfold quo; field_simp
  rw [h2, norm_div]
  exact (div_le_iff₀ (norm_pos_iff.2 h1)).2 h

theorem re_pos_of_near {q : ℂ} (h : ‖q - 1‖ ≤ 1 / 2) : 0 < q.re := by
  have h1 := (Complex.abs_re_le_norm (q - 1)).trans h
  rw [Complex.sub_re, Complex.one_re] at h1
  linarith [(abs_le.1 h1).1]

theorem argOf_arg {q : ℂ} (h : q ≠ 0) : ArgOf q.arg q := ⟨h, (Complex.norm_mul_exp_arg_mul_I q).symm⟩

variable {F : ℂ → ℂ} {G φ : ℕ → ℂ → ℂ} {r : ℕ → ℝ} {T : ℕ → ℂ → ℂ → ℝ} {z₀ : ℂ}

/-- The data of a chart which factors through a sequence of charts. -/
structure Fac (F : ℂ → ℂ) (G φ : ℕ → ℂ → ℂ) (r : ℕ → ℝ) (T : ℕ → ℂ → ℂ → ℝ) (z₀ : ℂ) : Prop where
  cont : ContinuousOn F (closure H)
  inj : InjOn F (closure H)
  hol : DifferentiableOn ℂ F H
  holG : ∀ n, DifferentiableOn ℂ (G n) H
  injG : ∀ n, InjOn (G n) (closure H)
  tr : ∀ n, Trans (φ n) (r n)
  lim : Tendsto r atTop (𝓝 0)
  mem : z₀ ∈ H
  one : ‖z₀‖ = 1
  keep : ∀ n, ‖φ n z₀‖ = 1
  fac : ∀ n, ∀ z ∈ Ann (r n), F z = G n (φ n z)
  lift : ∀ n, PairLift (closure H) (G n) (T n)

namespace Fac

variable (h : Fac F G φ r T z₀)
include h

theorem near {ρ ε : ℝ} (hρ : 0 < ρ) (hε : 0 < ε) : ∀ᶠ n in atTop, r n < ρ ∧ ∀ z ∈ Ann ρ, ∀ w ∈ Ann ρ, z ≠ w → ‖quo (φ n) z w - 1‖ ≤ ε := by
  filter_upwards [Trans.near h.tr h.lim h.mem h.one h.keep hρ hε] with n hn
  exact ⟨hn.1, fun z hz w hw hzw => quo_near (hn.2 z hz.1 w hw.1 hz.2.le hw.2.le) hzw⟩

omit h in
theorem quo_cont {ρ s : ℝ} {φ : ℂ → ℂ} (ht : Trans φ s) (hs : s < ρ) : ContinuousOn (fun p : ℂ × ℂ => quo φ p.1 p.2) (Off (Ann ρ)) := by
  have hsub : Ann ρ ⊆ Ann s := fun z hz => ⟨hz.1, hs.trans hz.2⟩
  have h1 : ContinuousOn φ (Ann ρ) := ht.cont.mono hsub
  exact ((h1.comp continuousOn_snd fun p hp => hp.2.1).sub (h1.comp continuousOn_fst fun p hp => hp.1)).div
    (continuousOn_snd.sub continuousOn_fst) fun p hp => sub_ne_zero.2 hp.2.2.symm

omit h in
theorem quo_real {φ : ℂ → ℂ} {s : ℝ} (ht : Trans φ s) {x y : ℝ} (hx : s < |x|) (hy : s < |y|) (hn : ‖quo φ x y - 1‖ ≤ 1 / 2) : (quo φ x y).arg = 0 := by
  have h1 := re_pos_of_near hn
  refine Complex.arg_eq_zero_iff.2 ⟨h1.le, ?_⟩
  have e1 : φ x = (((φ x).re : ℝ) : ℂ) := Complex.ext rfl (ht.real x hx)
  have e2 : φ y = (((φ y).re : ℝ) : ℂ) := Complex.ext rfl (ht.real y hy)
  unfold quo
  rw [e1, e2, ← Complex.ofReal_sub, ← Complex.ofReal_sub, ← Complex.ofReal_div, Complex.ofReal_im]

/-- **The lift of the limiting chart.** -/
theorem exists_turn {x₀ y₀ c : ℝ} (hx : x₀ ≠ 0) (hy : y₀ ≠ 0) (hxy : x₀ ≠ y₀) (hc : ∀ᶠ n in atTop, T n (φ n x₀) (φ n y₀) = c) :
    ∃ L : ℂ → ℂ → ℝ, PairLift (closure H) F L ∧ ∀ ρ : ℝ, 0 < ρ → ∀ᶠ n in atTop, r n < ρ ∧ ∀ z ∈ Ann ρ, ∀ w ∈ Ann ρ, z ≠ w →
      φ n z ≠ φ n w ∧ L z w = T n (φ n z) (φ n w) + (quo (φ n) z w).arg := by
  obtain ⟨L₀, hL₀⟩ := N29_5Fin.exists_pairLift N47_2FinLaw.convex_H QuantumZipper.isOpen_H ⟨z₀, h.mem⟩ subset_closure Subset.rfl h.hol h.cont h.inj
  have hint : ∀ {n : ℕ} {ρ : ℝ}, r n < ρ → (∀ z ∈ Ann ρ, ∀ w ∈ Ann ρ, z ≠ w → ‖quo (φ n) z w - 1‖ ≤ 1 / 2) → ∀ z ∈ Ann ρ, ∀ w ∈ Ann ρ, z ≠ w →
      φ n z ≠ φ n w ∧ ∃ k : ℤ, L₀ z w - (T n (φ n z) (φ n w) + (quo (φ n) z w).arg) = k * fullTurn := by
    intro n ρ hn hnear z hz w hw hzw
    have hz' : z ∈ Ann (r n) := ⟨hz.1, hn.trans hz.2⟩
    have hw' : w ∈ Ann (r n) := ⟨hw.1, hn.trans hw.2⟩
    have hq := re_pos_of_near (hnear z hz w hw hzw)
    have hq0 : quo (φ n) z w ≠ 0 := fun e => by rw [e] at hq; exact lt_irrefl _ hq
    have hne : φ n z ≠ φ n w := fun e => hq0 (by unfold quo; rw [e, sub_self, zero_div])
    refine ⟨hne, N27_1Fin.argOf_diff (w := (F w - F z) / (w - z)) (hL₀.2 z hz.1 w hw.1 hzw).1 ?_⟩
    have h1 := N25_6Fin.argOf_mul ((h.lift n).2 _ ((h.tr n).cl hz') _ ((h.tr n).cl hw') hne).1 (argOf_arg hq0)
    have e : (G n (φ n w) - G n (φ n z)) / (φ n w - φ n z) * quo (φ n) z w = (F w - F z) / (w - z) := by
      unfold quo
      rw [h.fac n z hz', h.fac n w hw', div_mul_div_cancel₀ (sub_ne_zero.2 hne.symm)]
    rwa [e] at h1
  obtain ⟨m, hm0, hmx, hmy⟩ : ∃ m : ℝ, 0 < m ∧ m < |x₀| ∧ m < |y₀| := by
    have := lt_min (abs_pos.2 hx) (abs_pos.2 hy)
    exact ⟨min |x₀| |y₀| / 2, by linarith, by linarith [min_le_left |x₀| |y₀|], by linarith [min_le_right |x₀| |y₀|]⟩
  have hxy' : (x₀ : ℂ) ≠ y₀ := fun e => hxy (Complex.ofReal_injective e)
  have hA : ∀ {ρ x : ℝ}, ρ < |x| → (x : ℂ) ∈ Ann ρ := fun hx => ⟨clH.2 (by simp), by rwa [Complex.norm_real, Real.norm_eq_abs]⟩
  have hreal : ∀ᶠ n in atTop, L₀ x₀ y₀ - (T n (φ n x₀) (φ n y₀) + (quo (φ n) x₀ y₀).arg) = L₀ x₀ y₀ - c := by
    filter_upwards [hc, h.near hm0 one_half_pos] with n h1 h2
    rw [h1, quo_real (h.tr n) (h2.1.trans hmx) (h2.1.trans hmy) (h2.2 _ (hA hmx) _ (hA hmy) hxy'), add_zero]
  obtain ⟨n₀, h1, h2, h3⟩ := (hreal.and (h.near hm0 one_half_pos)).exists
  obtain ⟨k, hk⟩ := (hint h2 h3 _ (hA hmx) _ (hA hmy) hxy').2
  rw [h1] at hk
  refine ⟨fun z w => L₀ z w - k * (2 * π), N29_7Fin.pairLift_sub hL₀ k, fun ρ hρ => ?_⟩
  set ρ' := min ρ m with hρ'
  have hρ0 : 0 < ρ' := lt_min hρ hm0
  filter_upwards [hreal, h.near hρ0 one_half_pos] with n h4 h5
  obtain ⟨h5, h6⟩ := h5
  refine ⟨h5.trans_le (min_le_left _ _), fun z hz w hw hzw => ?_⟩
  have hz' : z ∈ Ann ρ' := ⟨hz.1, (min_le_left _ _).trans_lt hz.2⟩
  have hw' : w ∈ Ann ρ' := ⟨hw.1, (min_le_left _ _).trans_lt hw.2⟩
  refine ⟨(hint h5 h6 z hz' w hw' hzw).1, ?_⟩
  have hsub : Ann ρ' ⊆ Ann (r n) := fun z hz => ⟨hz.1, h5.trans hz.2⟩
  have hφc : ContinuousOn (φ n) (Ann ρ') := (h.tr n).cont.mono hsub
  have key := ann_const hρ0 (D := fun z w => L₀ z w - (T n (φ n z) (φ n w) + (quo (φ n) z w).arg)) ?_ ?_ (fun z hz w hw hzw => (hint h5 h6 z hz w hw hzw).2)
    hz' hw' hzw (hA ((min_le_right _ _).trans_lt hmx)) (hA ((min_le_right _ _).trans_lt hmy)) hxy'
  · have key' : L₀ z w - (T n (φ n z) (φ n w) + (quo (φ n) z w).arg) = L₀ x₀ y₀ - (T n (φ n x₀) (φ n y₀) + (quo (φ n) x₀ y₀).arg) := key
    rw [h4, hk] at key'
    unfold fullTurn at key'
    linarith
  · refine (hL₀.1.mono fun p hp => ⟨hp.1.1, hp.2.1.1, hp.2.2⟩).sub (ContinuousOn.add ?_ ?_)
    · exact (h.lift n).1.comp (f := fun p : ℂ × ℂ => (φ n p.1, φ n p.2))
        ((hφc.comp continuousOn_fst fun p hp => hp.1).prodMk (hφc.comp continuousOn_snd fun p hp => hp.2.1))
        fun p hp => ⟨(h.tr n).cl (hsub hp.1), (h.tr n).cl (hsub hp.2.1), (hint h5 h6 _ hp.1 _ hp.2.1 hp.2.2).1⟩
    · intro p hp
      have h7 := re_pos_of_near (h6 _ hp.1 _ hp.2.1 hp.2.2)
      exact ContinuousAt.comp_continuousWithinAt (f := fun p : ℂ × ℂ => quo (φ n) p.1 p.2) (g := Complex.arg) (Complex.continuousAt_arg (Or.inl h7)) (quo_cont (h.tr n) h5 p hp)
  · intro z hz w hw hzw
    have e1 : quo (φ n) z w = quo (φ n) w z := by unfold quo; rw [← neg_sub (φ n z), ← neg_sub z w, neg_div_neg_eq]
    show L₀ z w - _ = L₀ w z - _
    rw [(hL₀.2 z hz.1 w hw.1 hzw).2, e1, ((h.lift n).2 _ ((h.tr n).cl (hsub hz)) _ ((h.tr n).cl (hsub hw)) (hint h5 h6 z hz w hw hzw).1).2]

/-- At real pairs nothing changes. -/
theorem turn_real {L : ℂ → ℂ → ℝ} (hL : ∀ ρ : ℝ, 0 < ρ → ∀ᶠ n in atTop, r n < ρ ∧ ∀ z ∈ Ann ρ, ∀ w ∈ Ann ρ, z ≠ w →
      φ n z ≠ φ n w ∧ L z w = T n (φ n z) (φ n w) + (quo (φ n) z w).arg) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ n in atTop, r n < ρ ∧ ∀ x y : ℝ, ρ < |x| → ρ < |y| → x ≠ y → L x y = T n (φ n x) (φ n y) := by
  filter_upwards [hL ρ hρ, h.near hρ one_half_pos] with n h1 h2
  refine ⟨h1.1, fun x y hx hy hxy => ?_⟩
  have hA : ∀ {x : ℝ}, ρ < |x| → (x : ℂ) ∈ Ann ρ := fun hx => ⟨clH.2 (by simp), by rwa [Complex.norm_real, Real.norm_eq_abs]⟩
  have hxy' : (x : ℂ) ≠ y := fun e => hxy (Complex.ofReal_injective e)
  rw [(h1.2 _ (hA hx) _ (hA hy) hxy').2, quo_real (h.tr n) (h1.1.trans hx) (h1.1.trans hy) (h2.2 _ (hA hx) _ (hA hy) hxy'), add_zero]

/-- **The arguments of the derivatives converge.** -/
theorem arg_conv {L : ℂ → ℂ → ℝ} (hLp : PairLift (closure H) F L) (hL : ∀ ρ : ℝ, 0 < ρ → ∀ᶠ n in atTop, r n < ρ ∧ ∀ z ∈ Ann ρ, ∀ w ∈ Ann ρ, z ≠ w →
      φ n z ≠ φ n w ∧ L z w = T n (φ n z) (φ n w) + (quo (φ n) z w).arg) {ρ η : ℝ} (hρ : 0 < ρ) (hη : 0 < η) :
    ∀ᶠ n in atTop, ∀ z ∈ H, ρ < ‖z‖ → |dg L z - dg (T n) (φ n z)| ≤ η := by
  obtain ⟨ε, hε, hε'⟩ : ∃ ε > 0, ∀ q : ℂ, ‖q - 1‖ ≤ ε → |q.arg| ≤ η := by
    have h1 : ContinuousAt Complex.arg 1 := Complex.continuousAt_arg (Or.inl (by simp))
    obtain ⟨δ, hδ, h2⟩ := Metric.continuousAt_iff.1 h1 η hη
    refine ⟨δ / 2, by positivity, fun q hq => ?_⟩
    have := h2 (x := q) (by rw [dist_eq_norm]; linarith)
    rw [Complex.arg_one, dist_zero_right] at this
    exact this.le
  filter_upwards [hL ρ hρ, h.near hρ hε] with n h1 h2 z hz hzρ
  have hzA : z ∈ Ann ρ := ⟨subset_closure hz, hzρ⟩
  have hU : IsOpen {w : ℂ | w ∈ H ∧ ρ < ‖w‖} := QuantumZipper.isOpen_H.inter (isOpen_lt continuous_const continuous_norm)
  have h3 : Tendsto (L z) (𝓝[≠] z) (𝓝 (dg L z)) := (lift_dg h.hol (h.inj.mono subset_closure) hLp).2 z hz
  have hφz : φ n z ∈ H := (h.tr n).up z hz (h1.1.trans hzρ)
  have h4 : Tendsto (T n (φ n z)) (𝓝[≠] φ n z) (𝓝 (dg (T n) (φ n z))) := (lift_dg (h.holG n) ((h.injG n).mono subset_closure) (h.lift n)).2 _ hφz
  have hev : ∀ᶠ w in 𝓝[≠] z, w ∈ H ∧ ρ < ‖w‖ := nhdsWithin_le_nhds (hU.mem_nhds ⟨hz, hzρ⟩)
  have h5 : Tendsto (φ n) (𝓝[≠] z) (𝓝[≠] φ n z) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h6 : ContinuousAt (φ n) z := ((h.tr n).hol.continuousOn.mono fun w hw => ⟨hw.1, h1.1.trans hw.2⟩).continuousAt (hU.mem_nhds ⟨hz, hzρ⟩)
      exact h6.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin, hev] with w hw hwU
      exact (h1.2 z hzA w ⟨subset_closure hwU.1, hwU.2⟩ (Ne.symm hw)).1.symm
  refine le_of_tendsto (h3.sub (h4.comp h5)).abs ?_
  filter_upwards [self_mem_nhdsWithin, hev] with w hw hwU
  have hwA : w ∈ Ann ρ := ⟨subset_closure hwU.1, hwU.2⟩
  show |L z w - T n (φ n z) (φ n w)| ≤ η
  rw [(h1.2 z hzA w hwA (Ne.symm hw)).2, add_sub_cancel_left]
  exact hε' _ (h2.2 z hzA w hwA (Ne.symm hw))

end Fac

end IGBlueprint.Lib.N47_4Fin

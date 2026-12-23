import IGBlueprint.Lib.N27_1FinIdxB

/-!
# Node 27.1: the landing index of a path from the tip to the wall

`Corr.index`: a log path that runs from the tip of the hull through the corridor to a wall point has
the terminal argument given by the wall integer `n`, raised by one for a wall on the left.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N27_1Fin

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N24_3Fin

/-- A path from the tip through the corridor to the wall point `x`, in the corridor coordinate. -/
structure Reach (K : Set ℂ) (o : Opening) (G : ℂ → ℂ) (v q : ℝ → ℂ) (τ τe x : ℝ) : Prop where
  lt : τ < τe
  cont : ContinuousOn q (Icc τ τe)
  inj : InjOn q (Icc τ τe)
  zero : q τ = 0
  fin : q τe = x
  up : ∀ t ∈ Ioo τ τe, q t ∈ H
  read : ∀ t ∈ Ioo τ τe, Complex.exp (v t) = phys K o (G (q t))

section

variable {K : Set ℂ} {o : Opening} {s : ℝ} {G k₀ Q : ℂ → ℂ} {δ : ℝ} (C : Corr K o s G k₀ Q δ)
  {ℓ₁ ℓ₂ ℓ₃ : ℂ → ℂ} (L : Logs o G k₀ δ ℓ₁ ℓ₂ ℓ₃)
include C L

/-- The log path is the log chart along the path. -/
theorem Corr.log_read {v q : ℝ → ℂ} {τ τe x : ℝ} (hv : LogArc (Iio τe) v)
    (hvτ : Tendsto (Lg (capOf K) (mapOf K)) (𝓝[H] (o.a.w : ℂ)) (𝓝 (v τ)))
    (R : Reach K o G v q τ τe x) : ∀ t ∈ Ioo τ τe, v t = phiL K ℓ₁ (q t) := by
  have hφc := (C.phiL_diff L).continuousOn
  have hqc : ContinuousOn q (Ioo τ τe) := R.cont.mono Ioo_subset_Icc_self
  have hexp : ∀ t ∈ Ioo τ τe, Complex.exp (v t - phiL K ℓ₁ (q t)) = 1 := fun t ht => by
    rw [Complex.exp_sub, C.exp_phiL L (R.up t ht), ← R.read t ht, div_self (Complex.exp_ne_zero _)]
  have hint : ∀ t ∈ Ioo τ τe, ∃ j : ℤ, v t - phiL K ℓ₁ (q t) = j * (2 * π * Complex.I) := fun t ht =>
    Complex.exp_eq_one_iff.1 (hexp t ht)
  have hc : ContinuousOn (fun t => v t - phiL K ℓ₁ (q t)) (Ioo τ τe) :=
    (hv.cont.mono fun t ht => ht.2).sub (hφc.comp hqc R.up)
  have hτmem : Ioo τ τe ∈ 𝓝[>] τ := Ioo_mem_nhdsGT R.lt
  have hqτ : Tendsto q (𝓝[>] τ) (𝓝[H] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, mem_of_superset hτmem R.up⟩
    have := (R.cont τ ⟨le_rfl, R.lt.le⟩).tendsto
    rw [R.zero] at this
    exact this.mono_left (nhdsWithin_le_iff.2 (mem_of_superset hτmem Ioo_subset_Icc_self))
  have hzet : Tendsto (zet ℓ₁) (𝓝[H] 0) (𝓝[H] (o.a.w : ℂ)) := by
    have hz0 : zet ℓ₁ 0 = (o.a.w : ℂ) := by
      unfold zet; rw [L.n1]; linear_combination (-(o.a.w : ℂ)) * Complex.I_sq
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun z hz => C.zet_mem L hz⟩
    have := (contAt_S0 L.zet_diff (zero_mem_S0 C.chart.pos)).tendsto
    rw [hz0] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun t => v t - phiL K ℓ₁ (q t)) (𝓝[>] τ) (𝓝 0) := by
    have h1 : Tendsto v (𝓝[>] τ) (𝓝 (v τ)) :=
      ((hv.cont.continuousAt (isOpen_Iio.mem_nhds R.lt)).tendsto).mono_left nhdsWithin_le_nhds
    have := h1.sub ((hvτ.comp hzet).comp hqτ)
    rwa [sub_self] at this
  have hs := fun (a c : ℝ) (ha : a ∈ Ioo τ τe) (hc' : c ∈ Ioo τ τe) =>
    connected_turn_constant (x := a) (y := c) (convex_Ioo τ τe).isPreconnected
    (Complex.continuous_im.comp_continuousOn hc) (fun t ht => by
      obtain ⟨j, hj⟩ := hint t ht
      refine ⟨j, ?_⟩
      show (v t - phiL K ℓ₁ (q t)).im = _
      rw [hj]; simp [fullTurn]) ha hc'
  intro t ht
  have h2 : (v t - phiL K ℓ₁ (q t)).im = 0 := by
    have h3 := (Complex.continuous_im.tendsto _).comp hlim
    rw [Complex.zero_im] at h3
    exact tendsto_nhds_unique (tendsto_const_nhds (x := (v t - phiL K ℓ₁ (q t)).im))
      (h3.congr' (by
        filter_upwards [hτmem] with u hu
        exact hs u t hu ht))
  have h3 : (v t - phiL K ℓ₁ (q t)).re = 0 := by
    have := congrArg norm (hexp t ht)
    rwa [Complex.norm_exp, norm_one, Real.exp_eq_one_iff] at this
  exact sub_eq_zero.1 (Complex.ext h3 h2)

theorem Corr.index {n : ℤ} {v q : ℝ → ℂ} {τ τe x : ℝ} (hv : LogArc (Iio τe) v)
    (hKv : ∀ u ≤ τ, Complex.exp (v u) ∈ K)
    (hvτ : Tendsto (Lg (capOf K) (mapOf K)) (𝓝[H] (o.a.w : ℂ)) (𝓝 (v τ)))
    (R : Reach K o G v q τ τe x) (hx : x ∈ Ioo (s - δ) (s + δ)) (hx0 : x ≠ 0)
    (hw : Tendsto (aC K ℓ₁ ℓ₂ ℓ₃) (𝓝[H] (x : ℂ)) (𝓝 (n * fullTurn))) :
    ∀ᶠ u in 𝓝[<] τe, Tendsto (fun t => logSecants (Iio τe) v u t + expTurn (v u) (v t)) (𝓝[<] τe)
      (𝓝 ((((Q x).re : ℂ) - Complex.I - Complex.exp (v u)).arg +
        (n * fullTurn + if x < 0 then fullTurn else 0))) := by
  obtain ⟨Λ, hΛc, hΛa, hΛd, hΛt⟩ := C.pair L
  obtain ⟨r, hr, m, hm, hrm⟩ := C.wall_args L hΛc hΛa hΛd hx hw
  have hlog := C.log_read L hv hvτ R
  have hlt := R.lt
  set b := τe - τ with hb
  have hb0 : 0 < b := sub_pos.2 hlt
  have hadd : ∀ t ∈ Icc 0 b, τ + t ∈ Icc τ τe := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨l, hlc, hla, hl0, hl1⟩ := chord_lift (c := fun t => q (τ + t)) (x := x) hb0
    (R.cont.comp (by fun_prop) hadd) (fun a ha c hc h => by
      have := R.inj (hadd a ha) (hadd c hc) h; linarith) (by simp [R.zero])
    (by simp [hb, R.fin]) hx0 (fun t ht => R.up _ ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have hqH := R.up
  have hqc : ContinuousOn q (Ioo τ τe) := R.cont.mono Ioo_subset_Icc_self
  -- the decomposition of the secant argument
  let T : Set (ℝ × ℝ) := {p | τ < p.1 ∧ p.1 < p.2 ∧ p.2 < τe}
  have hTv : Convex ℝ T := by
    have h3 : T = (Ioi τ ×ˢ Iio τe) ∩ secantDomain univ := by
      ext p; simp only [T, secantDomain, mem_ofPred_eq, mem_inter_iff, mem_prod, mem_Iio, mem_Ioi, mem_univ]
      tauto
    rw [h3]
    refine ((convex_Ioi τ).prod (convex_Iio τe)).inter ?_
    have h4 : secantDomain (univ : Set ℝ) = (fun p : ℝ × ℝ => p.2 - p.1) ⁻¹' Ioi 0 := by
      ext p; simp [secantDomain]
    rw [h4]
    exact (convex_Ioi (0 : ℝ)).is_linear_preimage
      ⟨fun p q => by simp; ring, fun r p => by simp; ring⟩
  have hTs : T ⊆ secantDomain (Iio τe) := fun p hp => ⟨hp.2.1.trans hp.2.2, hp.2.2, hp.2.1⟩
  have hT1 : ∀ p ∈ T, p.1 ∈ Ioo τ τe := fun p hp => ⟨hp.1, hp.2.1.trans hp.2.2⟩
  have hT2 : ∀ p ∈ T, p.2 ∈ Ioo τ τe := fun p hp => ⟨hp.1.trans hp.2.1, hp.2.2⟩
  let R₀ : ℝ × ℝ → ℝ := fun p => Λ (q p.1, q p.2) + l (p.1 - τ, p.2 - τ)
  have hRc : ContinuousOn R₀ T := by
    refine ContinuousOn.add (hΛc.comp (f := fun p : ℝ × ℝ => (q p.1, q p.2))
      ((hqc.comp continuousOn_fst hT1).prodMk (hqc.comp continuousOn_snd hT2))
      fun p hp => ⟨hqH _ (hT1 p hp), hqH _ (hT2 p hp)⟩)
      (hlc.comp (f := fun p : ℝ × ℝ => (p.1 - τ, p.2 - τ)) (by fun_prop) fun p hp => ?_)
    exact ⟨by linarith [hp.1], by linarith [hp.2.1], by linarith [hp.2.2]⟩
  have hRa : ∀ p ∈ T, ArgOf (R₀ p) (v p.2 - v p.1) := by
    intro p hp
    have h1 := hqH _ (hT1 p hp)
    have h2 := hqH _ (hT2 p hp)
    have h3 := hla (p.1 - τ, p.2 - τ) (by linarith [hp.1]) (by linarith [hp.2.1]) (by linarith [hp.2.2])
    beta_reduce at h3
    rw [add_sub_cancel, add_sub_cancel] at h3
    have h4 := N27_2.arg_mul (hΛa (q p.1, q p.2) ⟨h1, h2⟩) h3
    have hne : q p.1 ≠ q p.2 := fun h => hp.2.1.ne
      (R.inj (Ioo_subset_Icc_self (hT1 p hp)) (Ioo_subset_Icc_self (hT2 p hp)) h)
    have e : N4_2.dd (phiL K ℓ₁) (q p.1) (q p.2) * (q p.2 - q p.1) = v p.2 - v p.1 := by
      rw [hlog _ (hT1 p hp), hlog _ (hT2 p hp)]
      unfold N4_2.dd
      rw [ite_eq_right hne]
      have := sub_ne_zero.2 hne
      field_simp; ring
    rw [e] at h4
    exact h4
  have hSec := hv.spec.1
  have hdec : ∀ p ∈ T, logSecants (Iio τe) v p.1 p.2 = R₀ p := by
    have hdc : ContinuousOn (fun p => logSecants (Iio τe) v p.1 p.2 - R₀ p) T :=
      (hSec.1.mono hTs).sub hRc
    have hint : ∀ p ∈ T, ∃ j : ℤ, logSecants (Iio τe) v p.1 p.2 - R₀ p = j * fullTurn := fun p hp =>
      argOf_diff (hSec.2 p (hTs hp)) (hRa p hp)
    intro p hp
    have ht := hT2 p hp
    have hτmem : Ioo τ p.2 ∈ 𝓝[>] τ := Ioo_mem_nhdsGT ht.1
    have h1 : Tendsto (fun u => logSecants (Iio τe) v u p.2) (𝓝[>] τ) (𝓝 (logSecants (Iio τe) v τ p.2)) := by
      have h2 : ContinuousAt (Function.uncurry (logSecants (Iio τe) v)) (τ, p.2) :=
        hSec.1.continuousAt (hv.dom_open.mem_nhds ⟨hlt, ht.2, ht.1⟩)
      exact (h2.tendsto.comp ((by fun_prop : Continuous fun u : ℝ => (u, p.2)).tendsto τ)).mono_left
        nhdsWithin_le_nhds
    have hqτ : Tendsto q (𝓝[>] τ) (𝓝[H] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, mem_of_superset hτmem fun u hu =>
        R.up u ⟨hu.1, hu.2.trans ht.2⟩⟩
      have := (R.cont τ ⟨le_rfl, R.lt.le⟩).tendsto
      rw [R.zero] at this
      exact this.mono_left (nhdsWithin_le_iff.2 (mem_of_superset hτmem fun u hu =>
        ⟨hu.1.le, (hu.2.trans ht.2).le⟩))
    have h3 := (hΛt hv ht.2 ht.1 hKv hvτ (q p.2) (hqH _ ht) (hlog _ ht)).comp hqτ
    have h4 : Tendsto (fun u => l (u - τ, p.2 - τ)) (𝓝[>] τ) (𝓝 (q p.2).arg) := by
      have h5 := hl0 (p.2 - τ) ⟨by linarith [ht.1], by linarith [ht.2]⟩
      beta_reduce at h5
      rw [add_sub_cancel] at h5
      refine h5.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · have := (by fun_prop : Continuous fun u : ℝ => u - τ).tendsto τ
        rw [sub_self] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with u hu
        exact sub_pos.2 (show τ < u from hu)
    have h6 := h1.sub (h3.add h4)
    have e : logSecants (Iio τe) v τ p.2 - (logSecants (Iio τe) v τ p.2 - (q p.2).arg + (q p.2).arg) = 0 := by
      ring
    rw [e] at h6
    have h7 := tendsto_nhds_unique (h6.congr' (f₂ := fun _ => logSecants (Iio τe) v p.1 p.2 - R₀ p) (by
      filter_upwards [hτmem] with u hu
      exact connected_turn_constant hTv.isPreconnected hdc hint
        (show (u, p.2) ∈ T from ⟨hu.1, hu.2, ht.2⟩) hp)) tendsto_const_nhds
    linarith
  -- times close to the end
  have hqe : Tendsto q (𝓝[<] τe) (𝓝 (x : ℂ)) := by
    have := (R.cont τe ⟨R.lt.le, le_rfl⟩).tendsto
    rw [R.fin] at this
    exact this.mono_left (nhdsWithin_le_iff.2 (mem_of_superset (Ioo_mem_nhdsLT hlt) Ioo_subset_Icc_self))
  have hnear : ∀ᶠ t in 𝓝[<] τe, q t ∈ H ∩ ball (x : ℂ) r := by
    filter_upwards [hqe.eventually (ball_mem_nhds (x : ℂ) hr), Ioo_mem_nhdsLT hlt] with t h1 h2
    exact ⟨hqH t h2, h1⟩
  filter_upwards [hnear, Ioo_mem_nhdsLT hlt] with u hu hu'
  have hphys : Tendsto (fun t => phys K o (G (q t))) (𝓝[<] τe) (𝓝 (((Q x).re : ℂ) - Complex.I)) :=
    (C.wall_tendsto hx).comp (tendsto_nhdsWithin_iff.2 ⟨hqe, hnear.mono fun t ht => ht.1⟩)
  set A := ((Q x).re : ℂ) - Complex.I - phys K o (G (q u)) with hA
  set B := (x : ℂ) - q u with hB
  have hBim : B.im < 0 := by
    have : 0 < (q u).im := hqH u hu'
    rw [hB]; simpa using this
  have hAim : A.im < 0 := by
    have := (C.conf (q u) (hqH u hu')).1
    rw [hA]; simp; linarith
  have hB0 : B ≠ 0 := fun h => by rw [h] at hBim; simp at hBim
  have hdd : Tendsto (fun t => N4_2.dd (fun u => phys K o (G u)) (q u) (q t)) (𝓝[<] τe) (𝓝 (A / B)) := by
    refine ((hphys.sub_const (phys K o (G (q u)))).div (hqe.sub_const (q u)) hB0).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hu'.2, Ioo_mem_nhdsLT hlt] with t ht ht'
    have hne : q u ≠ q t := fun h => ht.1.ne
      (R.inj (Ioo_subset_Icc_self hu') (Ioo_subset_Icc_self ht') h)
    unfold N4_2.dd
    rw [ite_eq_right hne]
    show (phys K o (G (q t)) - phys K o (G (q u))) / (q t - q u) = (phys K o (G (q u)) - phys K o (G (q t))) / _
    rw [← neg_sub (phys K o (G (q u))), ← neg_sub (q u), neg_div_neg_eq]
  have hABre : 0 < (A / B).re := by
    refine hm.trans_le (ge_of_tendsto ((Complex.continuous_re.tendsto _).comp hdd) ?_)
    filter_upwards [hnear] with t ht
    exact (hrm _ hu _ ht).1.le
  have harg := (Complex.continuousAt_arg (x := A / B)
    (Complex.mem_slitPlane_iff.2 (Or.inl hABre))).tendsto.comp hdd
  have hl2 : Tendsto (fun t => l (u - τ, t - τ)) (𝓝[<] τe)
      (𝓝 (B.arg + if x < 0 then fullTurn else 0)) := by
    have h5 := hl1 (u - τ) ⟨by linarith [hu'.1], by linarith [hu'.2]⟩
    beta_reduce at h5
    rw [add_sub_cancel] at h5
    refine h5.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · exact ((by fun_prop : Continuous fun u : ℝ => u - τ).tendsto τe).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have : t < τe := ht
      show t - τ < b
      linarith
  have hfin := (harg.add_const (n * fullTurn)).add hl2
  have e1 : (A / B).arg + n * fullTurn + (B.arg + if x < 0 then fullTurn else 0) =
      A.arg + (n * fullTurn + if x < 0 then fullTurn else 0) := by
    rw [← arg_small_sum hAim hBim hABre]; ring
  rw [e1] at hfin
  have e2 : ((Q x).re : ℂ) - Complex.I - Complex.exp (v u) = A := by rw [R.read u hu']
  rw [e2]
  refine hfin.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT hu'.2, Ioo_mem_nhdsLT hlt, hnear] with t ht ht' htn
  have h8 := hdec (u, t) ⟨hu'.1, ht.1, ht.2⟩
  have h9 := (hrm _ hu _ htn).2
  have h10 : logSecants (Iio τe) v u t = R₀ (u, t) := h8
  rw [h10, hlog u hu', hlog t ht']
  show (N4_2.dd (fun u => phys K o (G u)) (q u) (q t)).arg + n * fullTurn + l (u - τ, t - τ) =
    Λ (q u, q t) + l (u - τ, t - τ) + _
  linarith

end

end IGBlueprint.Lib.N27_1Fin

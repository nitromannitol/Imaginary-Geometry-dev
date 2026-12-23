import IGBlueprint.Lib.N72_0FinTwi
import IGBlueprint.Lib.N25_6LandExt

/-!
# Node 72.0: the sheet of the image of a ray

`gap_trace`: for the trace of a ray the exterior logarithms, the logarithm of the chart and the lift of the image map fit together on one
sheet. A hull near the source is moved to a disk (`gap_small`); a small disk and its image are star shaped, so all angles are small there.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real ComplexConjugate

namespace IGBlueprint.Lib.N72_0Fin.Cov

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N24_3Fin
open IGBlueprint.Lib.N21_3 (chart puncDisc recipChart HConv)

/-- The way from a hull to a disk. -/
def mix (K : Set ℂ) (ρ s : ℝ) : Set ℂ :=
  (fun p : ℂ × ℂ => (1-s : ℝ) * p.1 + (s * ρ : ℝ) * p.2) '' (K ×ˢ closedBall 0 1)

theorem mix_zero (K : Set ℂ) (ρ : ℝ) : mix K ρ 0 = K := by
  ext z; constructor
  · rintro ⟨p, hp, rfl⟩; simpa using hp.1
  · intro hz; exact ⟨(z, 0), ⟨hz, by simp⟩, by simp⟩

theorem mix_one {K : Set ℂ} (h : Hull K) {ρ : ℝ} (hρ : 0 < ρ) : mix K ρ 1 = closedBall 0 ρ := by
  ext z; constructor
  · rintro ⟨p, hp, rfl⟩
    have := hp.2
    rw [mem_closedBall_zero_iff] at this ⊢
    simp only [sub_self, Complex.ofReal_zero, zero_mul, zero_add, one_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le]
    exact mul_le_of_le_one_right hρ.le this
  · intro hz
    have hρ0 : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.ne'
    refine ⟨(0, z/ρ), ⟨h.zero, ?_⟩, ?_⟩
    · rw [mem_closedBall_zero_iff] at hz ⊢
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hρ.le]
      exact (div_le_one hρ).2 hz
    · simp only [sub_self, Complex.ofReal_zero, zero_mul, zero_add, one_mul]; field_simp

theorem mix_sub {K : Set ℂ} {ρ : ℝ} (hK : K ⊆ closedBall 0 ρ) (hρ : 0 < ρ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    mix K ρ s ⊆ closedBall 0 ρ := by
  rintro _ ⟨p, hp, rfl⟩
  have h1 := mem_closedBall_zero_iff.1 (hK hp.1)
  have h2 := mem_closedBall_zero_iff.1 hp.2
  rw [mem_closedBall_zero_iff]
  refine (norm_add_le _ _).trans ?_
  have h3 : 0 ≤ 1 - s := by linarith [hs.2]
  have h4 : 0 ≤ s * ρ := mul_nonneg hs.1 hρ.le
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg h3, Real.norm_of_nonneg h4]
  nlinarith [mul_le_mul_of_nonneg_left h1 h3, mul_le_mul_of_nonneg_left h2 h4]

theorem mix_hull {K : Set ℂ} (h : Hull K) {ρ : ℝ} (hρ : 0 < ρ) (s : ℝ) : Hull (mix K ρ s) := by
  have hc : Continuous fun p : ℂ × ℂ => ((1-s : ℝ) : ℂ) * p.1 + ((s * ρ : ℝ) : ℂ) * p.2 := by fun_prop
  have hB : IsCompact (closedBall (0 : ℂ) 1) := isCompact_closedBall _ _
  refine ⟨(h.comp.prod hB).image hc, ⟨(0, 0), ⟨h.zero, by simp⟩, by simp⟩,
    (h.conn.prod ((convex_closedBall (0 : ℂ) 1).isConnected ⟨0, by simp⟩)).image _ hc.continuousOn, ?_, ?_⟩
  · have h0 : (0 : ℂ) ∈ mix K ρ s := ⟨(0, 0), ⟨h.zero, by simp⟩, by simp⟩
    suffices hne : ∃ y ∈ mix K ρ s, y ≠ 0 by
      obtain ⟨y, hy, hy0⟩ := hne
      exact ⟨y, hy, 0, h0, hy0⟩
    by_cases hs : s = 1
    · exact ⟨ρ, ⟨(0, 1), ⟨h.zero, by simp⟩, by simp [hs]⟩, Complex.ofReal_ne_zero.2 hρ.ne'⟩
    · obtain ⟨x, hx, hx0⟩ := h.nontriv.exists_ne 0
      exact ⟨(1-s : ℝ) * x, ⟨(x, 0), ⟨hx, by simp⟩, by simp⟩,
        mul_ne_zero (Complex.ofReal_ne_zero.2 (sub_ne_zero.2 (Ne.symm hs))) hx0⟩
  · have : LocallyConnectedSpace K := SphereRiemann.locallyConnectedSpace_of_locConn h.lc
    have : CompactSpace K := isCompact_iff_compactSpace.1 h.comp
    have : CompactSpace (closedBall (0 : ℂ) 1) := isCompact_iff_compactSpace.1 hB
    have : LocallyConnectedSpace (closedBall (0 : ℂ) 1) :=
      SphereRiemann.locallyConnectedSpace_of_locConn (N25_6Land.locConn_of_convex (convex_closedBall _ _))
    have h1 := N77_3Fin.locConn_range (f := fun q : K × closedBall (0 : ℂ) 1 => ((1-s : ℝ) : ℂ) * (q.1 : ℂ) + ((s * ρ : ℝ) : ℂ) * (q.2 : ℂ))
      (by fun_prop)
    convert h1 using 1
    ext z; constructor
    · rintro ⟨p, hp, rfl⟩; exact ⟨(⟨p.1, hp.1⟩, ⟨p.2, hp.2⟩), rfl⟩
    · rintro ⟨q, rfl⟩; exact ⟨(q.1, q.2), ⟨q.1.2, q.2.2⟩, rfl⟩

theorem mix_conv {K : Set ℂ} (h : Hull K) {ρ : ℝ} (hρ : 0 < ρ) {u : ℕ → ℝ} {s : ℝ} (hu : Tendsto u atTop (𝓝 s)) :
    HConv (fun n => mix K ρ (u n)) (mix K ρ s) := by
  obtain ⟨M, hM⟩ := h.comp.isBounded.exists_norm_le
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 h.zero)
  have key : ∀ p ∈ K ×ˢ closedBall (0 : ℂ) 1, ∀ r r' : ℝ,
      dist (((1-r : ℝ) : ℂ) * p.1 + ((r * ρ : ℝ) : ℂ) * p.2) (((1-r' : ℝ) : ℂ) * p.1 + ((r' * ρ : ℝ) : ℂ) * p.2) ≤ |r-r'| * (M+ρ) := by
    intro p hp r r'
    have e : ((1-r : ℝ) : ℂ) * p.1 + ((r * ρ : ℝ) : ℂ) * p.2 - (((1-r' : ℝ) : ℂ) * p.1 + ((r' * ρ : ℝ) : ℂ) * p.2) =
      ((r-r' : ℝ) : ℂ) * (ρ * p.2 - p.1) := by push_cast; ring
    rw [dist_eq_norm, e, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (abs_nonneg _)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le]
    have h1 := hM _ hp.1
    have h2 := mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hp.2) hρ.le
    linarith
  intro ε hε
  have h1 : ∀ᶠ n in atTop, |u n - s| * (M+ρ) < ε := by
    have h2 : Tendsto (fun n => |u n - s| * (M+ρ)) atTop (𝓝 (|s-s| * (M+ρ))) := ((hu.sub_const s).abs).mul_const _
    rw [sub_self, abs_zero, zero_mul] at h2
    exact h2.eventually (gt_mem_nhds hε)
  filter_upwards [h1] with n hn
  constructor
  · rintro _ ⟨p, hp, rfl⟩; exact ⟨_, ⟨p, hp, rfl⟩, (key p hp _ _).trans_lt hn⟩
  · rintro _ ⟨p, hp, rfl⟩; exact ⟨_, ⟨p, hp, rfl⟩, (key p hp _ _).trans_lt hn⟩

/-- A continuous function on an interval with values in `2πiℤ` is constant. -/
theorem const_of_exp {G : ℝ → ℂ} {I : Set ℝ} (hI : IsPreconnected I) (hG : ∀ s ∈ I, ∀ u : ℕ → ℝ, (∀ n, u n ∈ I) → Tendsto u atTop (𝓝 s) →
    Tendsto (fun n => G (u n)) atTop (𝓝 (G s))) (he : ∀ s ∈ I, Complex.exp (G s) = 1) {s s' : ℝ} (hs : s ∈ I) (hs' : s' ∈ I) : G s = G s' := by
  have hc : ContinuousOn G I := by
    intro x hx
    refine tendsto_of_seq_tendsto fun u hu => ?_
    rw [tendsto_nhdsWithin_iff] at hu
    obtain ⟨N, hN⟩ := hu.2.exists_forall_of_atTop
    refine (tendsto_add_atTop_iff_nat N).1 (hG x hx (fun n => u (n+N)) (fun n => hN _ (Nat.le_add_left _ _)) (hu.1.comp (tendsto_add_atTop_nat N)))
  exact eqOn_of_exp hI hc (continuousOn_const (c := G s')) (fun x hx => by rw [he x hx, he s' hs']) hs' rfl hs

variable {U V : Set ℂ} {f g : ℂ → ℂ} {a : ℂ → ℝ} (c : Ch U V f g a) {C O : Set ℂ} {h : ℝ} (cl : Collar U C O h)
  {ℓ : ℂ → ℂ} (t : Twist U f a ℓ)

include c cl t in
/-- The gap of a star shaped hull with star shaped image is zero. -/
theorem gap_star {K : Set ℂ} (hK : Hull K) (hKC : K ⊆ C) (hs : Star K) (hs' : Star (f '' K))
    (ha : ∀ z ∈ K, |a (f z) + (ℓ z).im| < π/4) {ζ : ℂ} (hζ : ζ ∈ S h) : gap f a h ℓ K ζ = 0 := by
  have hp := Real.pi_pos
  have hK' := c.hull hK (cl.KU hKC)
  have l := Lam_spec c cl hK hKC (a := a)
  obtain ⟨A, hA, -, hA0, hA1⟩ := l.branch
  -- a point near the circle
  have hy : Tendsto (fun y : ℝ => (y : ℂ) * Complex.I) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun y : ℝ => (y : ℂ) * Complex.I := by fun_prop
    have h1 := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using h1
  have hyS : ∀ᶠ y : ℝ in 𝓝[>] 0, (y : ℂ) * Complex.I ∈ S h := by
    filter_upwards [Ioo_mem_nhdsGT cl.pos] with y hy
    exact ⟨by simpa using hy.1, by simpa using hy.2⟩
  have h1 : ∀ᶠ y : ℝ in 𝓝[>] 0, |(A (y * Complex.I)).im| < π/4 := by
    have h2 : ContinuousAt A ((0 : ℝ) : ℂ) := hA.continuousOn.continuousAt ((isOpen_T h).mem_nhds (ofReal_mem_T cl.pos 0))
    rw [Complex.ofReal_zero] at h2
    have h3 := ((Complex.continuous_im.tendsto _).comp (h2.tendsto.comp hy)).abs
    have h4 : (A 0).im = 0 := by simpa using hA0 0
    rw [h4, abs_zero] at h3
    exact h3.eventually (gt_mem_nhds (by linarith))
  have h1' : ∀ᶠ y : ℝ in 𝓝[>] 0, |a (f (F K (E (y * Complex.I)))) + (ℓ (F K (E (y * Complex.I)))).im| < π/4 := by
    have hE1 : E 0 = 1 := by simp [E]
    have h2 : Tendsto (fun y : ℝ => E (y * Complex.I)) (𝓝[>] 0) (𝓝[closedBall 0 1 \ {0}] 1) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have := (E_cont.tendsto 0).comp hy; rwa [hE1] at this
      · filter_upwards [hyS] with y hy
        have := Col_sub (E_mem hy)
        exact ⟨ball_subset_closedBall this.1, this.2⟩
    have h3 : Tendsto (fun y : ℝ => F K (E (y * Complex.I))) (𝓝[>] 0) (𝓝 (F K 1)) :=
      (hK.F_cont 1 ⟨by simp, one_ne_zero⟩).tendsto.comp h2
    have h4 : F K 1 ∈ K := hK.F_circle (by simp)
    have hU := cl.KU hKC h4
    have h5 : ContinuousAt (fun z => a (f z) + (ℓ z).im) (F K 1) :=
      (ContinuousAt.comp (g := a) (c.acont.continuousAt (c.oV.mem_nhds (c.fmem hU))) (c.fd.continuousOn.continuousAt (c.oU.mem_nhds hU))).add
        (Complex.continuous_im.continuousAt.comp (t.diff.continuousOn.continuousAt (c.oU.mem_nhds hU)))
    exact (h5.tendsto.comp h3).abs.eventually (gt_mem_nhds (ha _ h4))
  obtain ⟨y, hyS, hy1, hy2⟩ := (hyS.and (h1.and h1')).exists
  set η : ℂ := y * Complex.I
  rw [gap_const c cl t hK hKC hζ hyS]
  have hw := E_mem hyS
  have b1 := star_arg hK hs (Col_sub hw).1
  have b2 := star_arg hK' hs' (LL_mem c cl hK hKC hw).1
  have hkap := hA1 η hyS
  have hT : ∀ {S : Set ℂ}, Hull S → ∀ {w : ℂ}, w ∈ (puncDisc : Set ℂ) →
      turn S (F S w) = (logD (denL S) w).im - 2 * (logD (denQ S) w).im := fun hS w hw => by rw [turn, hS.J_F hw]; rfl
  have k1 : turn (f '' K) (f (F K (E η))) = (logD (denL (f '' K)) (LL f K (E η))).im - 2 * (logD (denQ (f '' K)) (LL f K (E η))).im := rfl
  have him : (gap f a h ℓ K η).im = -(A η).im - ((logD (denL (f '' K)) (LL f K (E η))).im - (logD (denQ (f '' K)) (LL f K (E η))).im) +
      ((logD (denL K) (E η)).im - (logD (denQ K) (E η)).im) - (a (f (F K (E η))) + (ℓ (F K (E η))).im) := by
    rw [kap, k1, hT hK (Col_sub hw)] at hkap
    have e1 : (gap f a h ℓ K η).im = -(logD (denQ (f '' K)) (LL f K (E η))).im + (logD (denQ K) (E η)).im - (ℓ (F K (E η))).im -
        (Lam f a h K η - η).re := by
      simp only [gap, Complex.sub_im, Complex.add_im, Complex.neg_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.sub_re]
      ring
    rw [e1, Complex.sub_re]
    rw [Complex.sub_re] at hkap
    linarith
  have hsm : |(gap f a h ℓ K η).im| < 2*π := by
    rw [him]
    rw [abs_le] at b1 b2
    rw [abs_lt] at hy1 hy2 ⊢
    constructor <;> linarith [b1.1, b1.2, b2.1, b2.2, hy1.1, hy1.2, hy2.1, hy2.2]
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 (gap_exp c cl t hK hKC hyS)
  rw [hn] at hsm ⊢
  have h6 : ((n : ℂ) * (2 * π * Complex.I)).im = n * (2*π) := by simp
  rw [h6, abs_mul, abs_of_pos (by linarith : 0 < 2*π)] at hsm
  have h7 : |(n : ℝ)| < 1 := by by_contra h; nlinarith [not_lt.1 h]
  have h8 : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h7)
  rw [h8]; simp

include c cl t in
theorem gap_small {K : Set ℂ} (hK : Hull K) {ρ : ℝ} (hρ : 0 < ρ) (hKρ : K ⊆ closedBall 0 ρ) (hC : closedBall 0 ρ ⊆ C)
    (hs : Star (f '' closedBall 0 ρ)) (ha : ∀ z ∈ closedBall (0 : ℂ) ρ, |a (f z) + (ℓ z).im| < π/4) {ζ : ℂ} (hζ : ζ ∈ S h) :
    gap f a h ℓ K ζ = 0 := by
  have hh : (h/4 : ℝ) * Complex.I ∈ S (h/2) := by have := cl.pos; constructor <;> simp <;> linarith
  have hh' : (h/4 : ℝ) * Complex.I ∈ S h := ⟨hh.1, hh.2.trans (half_lt_self cl.pos)⟩
  have hu := fun s => mix_hull hK hρ s
  have hsC : ∀ s ∈ Icc (0 : ℝ) 1, mix K ρ s ⊆ C := fun s hs => (mix_sub hKρ hρ hs).trans hC
  have h1 := const_of_exp (I := Icc 0 1) (G := fun s => gap f a h ℓ (mix K ρ s) ((h/4 : ℝ) * Complex.I)) isPreconnected_Icc
    (fun s hs u hu' ht => gap_tendsto c cl t (fun n => hu _) (fun n => hsC _ (hu' n)) (hu s) (hsC s hs) (mix_conv hK hρ ht) hh)
    (fun s hs => gap_exp c cl t (hu s) (hsC s hs) hh') (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  simp only [mix_zero, mix_one hK hρ] at h1
  have hKC := hKρ.trans hC
  rw [gap_const c cl t hK hKC hζ hh', h1]
  have hB : Hull (closedBall (0 : ℂ) ρ) := mix_one hK hρ ▸ hu 1
  refine gap_star c cl t hB hC (fun x hx s hs => ?_) hs ha hh'
  rw [mem_closedBall_zero_iff] at hx ⊢
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans hx

end IGBlueprint.Lib.N72_0Fin.Cov

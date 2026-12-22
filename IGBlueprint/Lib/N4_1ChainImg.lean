import IGBlueprint.Lib.N4_1ChainStage
import InteractingSLE.Spec.ZhanGT4.DualSeedInstSource

/-!
# The image chain of a `Duo`

For the image chain (`N4_1Chain`): the local chart around a time (`Setup.near`), the behaviour at the two ends of the
interval, the uniform bounds, and `Duo.stage`, the image chain in the abstract setting of a `Duo`.
-/

set_option autoImplicit false

noncomputable section

open Set Metric Filter Topology Complex
open scoped ComplexConjugate NNReal ENNReal
open InteractingSLE hiding isMapOut_mapOut
open InteractingSLE.ConformalImage
open QuantumZipper (H Hbar fwdHull fwdMap IsForwardSol)
open IGBlueprint.Lib.N4_1Parts (flow)

namespace IGBlueprint.Lib.N4_1Chain

/-- The part of the real line seen at time `t`. -/
def see (L R : ℝ) (a : Stage) (t : ℝ≥0) : Set ℝ := Icc (flow a t L).re (flow a t R).re

/-- The abstract form of `N4_1Parts.ChartNear`. -/
def Near (Ω : Set ℂ) (L R : ℝ) (a : Stage) (S : ℝ≥0) (f : ℝ≥0 → ℂ → ℂ) (t₀ : ℝ≥0) : Prop :=
  ∃ (O : Set ℂ) (δ : ℝ), IsOpen O ∧ Convex ℝ O ∧ 0 < δ ∧
    (∀ t ≤ S, |(t : ℝ) - t₀| < δ →
      (∀ x ∈ see L R a t, (x : ℂ) ∈ O) ∧ DifferentiableOn ℂ (f t) O ∧ InjOn (f t) O ∧
      (∀ x : ℝ, (x : ℂ) ∈ O → (f t x).im = 0) ∧
      ∀ y ∈ O, 0 < y.im → ∃ z ∈ Ω ∩ H, z ∉ a.toDrive.hull t ∧ flow a t z = y) ∧
    (∀ k ≤ 2, ContinuousOn (fun p : ℝ≥0 × ℂ => iteratedDeriv k (f p.1) p.2)
      ({t : ℝ≥0 | t ≤ S ∧ |(t : ℝ) - t₀| < δ} ×ˢ O)) ∧
    ∀ t₁ t₂ : ℝ≥0, t₁ ≤ t₂ → t₂ ≤ S → |(t₁ : ℝ) - t₀| < δ → |(t₂ : ℝ) - t₀| < δ →
      ∀ z ∈ O, z.im ≠ 0 → f t₂ z = f t₁ z + ∫ u in (t₁ : ℝ)..t₂,
        (2 * deriv (f u.toNNReal) (a.W u.toNNReal) ^ 2 /
            (f u.toNNReal z - f u.toNNReal (a.W u.toNNReal)) -
          2 * deriv (f u.toNNReal) z / (z - a.W u.toNNReal))

/-- The abstract form of `N4_1Parts.ImageChart`. -/
structure Img (Ω C : Set ℂ) (L R L' R' : ℝ) (ψ : ℂ → ℂ) (Q : ℝ) (a b : Stage) (S : ℝ≥0) (s : ℝ≥0 → ℝ≥0)
    (f : ℝ≥0 → ℂ → ℂ) : Prop where
  life' : b.life = (s S : ℝ≥0∞)
  zero : s 0 = 0
  mono : StrictMonoOn s (Iic S)
  cont : ContinuousOn s (Iic S)
  trace : ∀ t ≤ S, b.η (s t) = ψ (a.η t)
  sub : ∀ t ≤ S, a.toDrive.hull t ⊆ C ∩ H
  hull : ∀ t ≤ S, b.toDrive.hull (s t) = ψ '' a.toDrive.hull t
  chart : ∀ t ≤ S, ∀ z ∈ Ω ∩ H, z ∉ a.toDrive.hull t → f t (flow a t z) = flow b (s t) (ψ z)
  endL : a.toDrive.exposed L S ∧ b.toDrive.exposed L' (s S) ∧ ∀ t ≤ S, f t (flow a t L) = flow b (s t) L'
  endR : a.toDrive.exposed R S ∧ b.toDrive.exposed R' (s S) ∧ ∀ t ≤ S, f t (flow a t R) = flow b (s t) R'
  near : ∀ t₀ ≤ S, Near Ω L R a S f t₀
  driver : ∀ t ≤ S, f t (a.W t) = b.W (s t)
  clock : ∀ t ≤ S, (s t : ℝ) = ∫ u in (0 : ℝ)..t, (deriv (f u.toNNReal) (a.W u.toNNReal)).re ^ 2
  bound : ∀ t ≤ S, ∀ x ∈ see L R a t, Q⁻¹ ≤ (deriv (f t) x).re ∧ (deriv (f t) x).re ≤ Q ∧
    ‖iteratedDeriv 2 (f t) x‖ ≤ Q ∧ ‖iteratedDeriv 3 (f t) x‖ ≤ Q
  gap : ∀ t ≤ S, Q⁻¹ ≤ a.W t - (flow a t L).re ∧ Q⁻¹ ≤ (flow a t R).re - a.W t
  size : (S : ℝ) ≤ Q ∧ ∀ t ≤ S, ∀ x ∈ see L R a t, |x| ≤ Q

variable {Ω C Ω' C' : Set ℂ} {p L R q p' L' R' q' : ℝ} {ψ φ : ℂ → ℂ} {ρ M κ : ℝ} {a : Stage} {S : ℝ≥0}

namespace Setup

variable (h : Setup Ω C p L R q Ω' C' p' L' R' q' ψ φ ρ M κ a S)
include h

theorem flow_real {x : ℝ} (hx : IsFree C x) (hx0 : x ≠ 0) {t : ℝ≥0} (ht : t ≤ S) :
    a.toDrive.exposed x S ∧ flow a t x = (bv (fwdHull a.realDriver t) x : ℂ) := by
  have hW := continuous_realDriver h.contW
  have hW0 := realDriver_zero h.zero
  obtain ⟨u, hu⟩ := alive hW hW0 S.coe_nonneg (hx.mono (h.chain.sub S (mem_Icc_coe le_rfl))) hx0
  refine ⟨⟨u, hu⟩, ?_⟩
  rw [← (bv_fwdHull hW hW0 hu (mem_Icc_coe ht)).2, realDriver_coe]; rfl

theorem flow_realB {x : ℝ} (hx : IsFree C' x) (hx0 : x ≠ 0) {t : ℝ≥0} (ht : t ≤ S) :
    (imgStage ψ a S).toDrive.exposed x (clk ψ a S) ∧
      flow (imgStage ψ a S) (clk ψ a t) x = (bv (ψ '' fwdHull a.realDriver t) x : ℂ) := by
  have hW := h.continuous_img
  have hW0 := realDriver_zero h.img_zero
  have hfree : IsFree (fwdHull (imgStage ψ a S).realDriver (clk ψ a S)) x := by
    rw [h.hullB le_rfl]
    exact hx.mono (h.chain.duo.image_core (h.chain.sub S (mem_Icc_coe le_rfl)))
  obtain ⟨u, hu⟩ := alive hW hW0 (clk ψ a S).coe_nonneg hfree hx0
  refine ⟨⟨u, hu⟩, ?_⟩
  have hts : clk ψ a t ≤ clk ψ a S := h.clk_strictMono.monotoneOn ht (le_refl S) ht
  rw [← h.hullB ht, ← (bv_fwdHull hW hW0 hu (mem_Icc_coe hts)).2, realDriver_coe]; rfl

theorem flow_L {t : ℝ≥0} (ht : t ≤ S) : flow a t L = (bv (fwdHull a.realDriver t) L : ℂ) :=
  (h.flow_real h.chain.duo.A.free_L h.chain.duo.A.L_neg.ne ht).2

theorem flow_R {t : ℝ≥0} (ht : t ≤ S) : flow a t R = (bv (fwdHull a.realDriver t) R : ℂ) :=
  (h.flow_real h.chain.duo.A.free_R h.chain.duo.A.R_pos.ne' ht).2

theorem see_eq {t : ℝ≥0} (ht : t ≤ S) :
    see L R a t = Icc (bv (fwdHull a.realDriver t) L) (bv (fwdHull a.realDriver t) R) := by
  rw [see, h.flow_L ht, h.flow_R ht, Complex.ofReal_re, Complex.ofReal_re]

/-- **The local chart** around a time. -/
theorem near {t₀ : ℝ≥0} (ht₀ : t₀ ≤ S) : Near Ω L R a S (fun t => rf ψ (fwdHull a.realDriver t)) t₀ := by
  have hρ := h.chain.ρpos
  obtain ⟨δ₁, hδ₁, h₁⟩ := h.chain.exists_rect_sub (show ρ / 16 < ρ / 8 by linarith)
  obtain ⟨δ₂, hδ₂, h₂⟩ := h.chain.exists_rect_sub (show ρ / 32 < ρ / 16 by linarith)
  set P := Chain.P (fun t => fwdHull a.realDriver t) L R with hP
  have hin : ∀ t : ℝ, t ∈ Icc (0 : ℝ) S → |t - t₀| < min δ₁ δ₂ → P t₀ (ρ / 16) ⊆ P t (ρ / 8) := fun t ht hd =>
    h₁ t₀ (mem_Icc_coe ht₀) t ht (hd.le.trans (min_le_left _ _))
  have h8 : ∀ t : ℝ, P t (ρ / 8) ⊆ P t ρ := fun t => Aux10.rect_mono (by linarith)
  refine ⟨P t₀ (ρ / 16), min δ₁ δ₂, Aux10.isOpen_rect _ _ _, Aux10.convex_rect _ _ _, lt_min hδ₁ hδ₂,
    fun t ht hd => ?_, fun k _ => ?_, fun t₁ t₂ h12 h2 hd₁ hd₂ z hz h0 => ?_⟩
  · have htS := mem_Icc_coe ht
    have hsub := (hin t htS hd).trans (h8 t)
    have hR := h.chain.refl htS
    refine ⟨fun x hx => ?_, hR.diff.mono hsub, hR.inj.mono hsub, fun x hx => hR.real x (hsub hx), fun y hy h0 => ?_⟩
    · rw [h.see_eq ht] at hx
      exact h₂ t htS t₀ (mem_Icc_coe ht₀) (by rw [abs_sub_comm]; exact hd.le.trans (min_le_right _ _))
        (ball_subset_rect hx (mem_ball_self (by positivity)))
    · obtain ⟨h1, h3⟩ := inv_spec (h.chain.grow.isHPHull t htS) h0
      exact ⟨_, ⟨h.chain.memΩ htS (hsub hy) h0, h1.1⟩, h1.2, by rw [h.flowA h1]; exact h3⟩
  · have hc := h.chain.continuousOn_iteratedDeriv k (t₀ := t₀) (σ := ρ / 16)
      (T := {t : ℝ | t ∈ Icc (0 : ℝ) S ∧ |t - t₀| < min δ₁ δ₂}) (fun t ht => ht.1) fun t ht => hin t ht.1 ht.2
    have hm : Continuous fun x : ℝ≥0 × ℂ => ((x.1 : ℝ), x.2) :=
      (NNReal.continuous_coe.comp continuous_fst).prodMk continuous_snd
    have hmaps : MapsTo (fun x : ℝ≥0 × ℂ => ((x.1 : ℝ), x.2)) ({t : ℝ≥0 | t ≤ S ∧ |(t : ℝ) - t₀| < min δ₁ δ₂} ×ˢ
        P t₀ (ρ / 16)) ({t : ℝ | t ∈ Icc (0 : ℝ) S ∧ |t - t₀| < min δ₁ δ₂} ×ˢ P t₀ (ρ / 16)) :=
      fun x hx => ⟨⟨mem_Icc_coe hx.1.1, hx.1.2⟩, hx.2⟩
    have h5 := hc.comp hm.continuousOn hmaps
    have h6 : ContinuousOn (fun x : ℝ≥0 × ℂ => iteratedDeriv k (rf ψ (fwdHull a.realDriver x.1)) x.2)
        ({t : ℝ≥0 | t ≤ S ∧ |(t : ℝ) - t₀| < min δ₁ δ₂} ×ˢ P t₀ (ρ / 16)) := h5
    exact h6
  · have hcap : ∀ t ∈ Icc (0 : ℝ) S, hcapSet (fwdHull a.realDriver t) = 2 * t := fun t ht =>
      hcapSet_fwdHull (continuous_realDriver h.contW) (realDriver_zero h.zero) ht.1
    have h12' : (t₁ : ℝ) ≤ t₂ := by exact_mod_cast h12
    have h2' : (t₂ : ℝ) ≤ S := by exact_mod_cast h2
    have := h.chain.flow_integral hcap t₁.coe_nonneg h12' h2' (z := z) (fun t ht => by
      refine hin t ⟨t₁.coe_nonneg.trans ht.1, ht.2.trans h2'⟩ ?_ hz
      rw [abs_lt] at hd₁ hd₂ ⊢
      exact ⟨by linarith [ht.1, hd₁.1], by linarith [ht.2, hd₂.2]⟩) h0
    refine this.trans (congrArg _ ?_)
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le h12'] at hu
    have hu0 : (0 : ℝ) ≤ u := t₁.coe_nonneg.trans hu.1
    simp only [Chain.rhs, Real.coe_toNNReal u hu0, Drive.realDriver]

theorem clock {t : ℝ≥0} (ht : t ≤ S) : (clk ψ a t : ℝ) = ∫ u in (0 : ℝ)..t,
    (deriv (rf ψ (fwdHull a.realDriver u.toNNReal)) (a.W u.toNNReal)).re ^ 2 := by
  have hcap : ∀ t ∈ Icc (0 : ℝ) S, hcapSet (fwdHull a.realDriver t) = 2 * t := fun t ht =>
    hcapSet_fwdHull (continuous_realDriver h.contW) (realDriver_zero h.zero) ht.1
  rw [h.coe_clk ht, h.chain.cap_integral hcap (mem_Icc_coe ht)]
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [uIcc_of_le t.coe_nonneg] at hu
  simp only [Chain.A, Real.coe_toNNReal u hu.1, Drive.realDriver]

end Setup

/-- **The image chain** in the abstract setting. -/
theorem Duo.stage (h : Duo Ω C p L R q Ω' C' p' L' R' q' ψ φ) (h0 : (0 : ℂ) ∈ closure (C ∩ H)) :
    ∃ Q : ℝ, 1 ≤ Q ∧ ∀ (a : Stage) (S : ℝ≥0), Continuous a.W → a.W 0 = 0 → Continuous a.η → a.generated →
      (S : ℝ≥0∞) ≤ a.life → (∀ t ≤ S, a.η t ∈ C) →
      ∃ (b : Stage) (s : ℝ≥0 → ℝ≥0) (f : ℝ≥0 → ℂ → ℂ), Continuous b.W ∧ b.W 0 = 0 ∧ Continuous b.η ∧ b.generated ∧
        Img Ω C L R L' R' ψ Q a b S s f := by
  obtain ⟨ρ, M, κ, hρ, hM, hκ, hf⟩ := h.frame
  obtain ⟨_, m, _, _, hm, _, _, hclear⟩ := h.A.clear
  obtain ⟨r, hr⟩ := h.A.comp.isBounded.subset_closedBall ((0 : ℝ) : ℂ)
  have gapof : ∀ x : ℝ, IsFree C x → ∃ c > 0, ∀ (W : ℝ → ℝ) (T : ℝ), Continuous W → 0 ≤ T → W 0 = 0 →
      fwdHull W T ⊆ C ∩ H → ∀ t ∈ Icc 0 T, c ≤ |(fwdMap W t x).re| := by
    rintro x ⟨e, he, hd⟩
    obtain ⟨c, _, hc, _, hcC⟩ := ZhanGT4.exists_source_gap_bounds_of_enclosure h.A.hullC he
      (hd.mono_right inter_subset_left)
    exact ⟨c, hc, fun W T hW hT hW0 hsub t ht =>
      ((hcC W T hW hT (by rw [hW0, Complex.ofReal_zero]; exact h0) hsub).2 t ht).1⟩
  obtain ⟨c₁, hc₁, hL⟩ := gapof L h.A.free_L
  obtain ⟨c₂, hc₂, hR⟩ := gapof R h.A.free_R
  set D : ℕ → ℝ := fun n => n.factorial * M / (ρ / 4) ^ n with hD
  have hDpos : ∀ n, 0 < D n := fun n => by
    have : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
    positivity
  set Q : ℝ := 1 + κ⁻¹ + D 1 + D 2 + D 3 + c₁⁻¹ + c₂⁻¹ + r ^ 2 + m with hQ
  have i1 : 0 < κ⁻¹ := inv_pos.2 hκ
  have i2 : 0 < c₁⁻¹ := inv_pos.2 hc₁
  have i3 : 0 < c₂⁻¹ := inv_pos.2 hc₂
  have i4 : 0 ≤ r ^ 2 := sq_nonneg r
  have d1 := hDpos 1
  have d2 := hDpos 2
  have d3 := hDpos 3
  have hinv : ∀ x : ℝ, 0 < x → x⁻¹ ≤ Q → Q⁻¹ ≤ x := fun x hx hxQ => by
    rw [← inv_inv x]; exact inv_anti₀ (inv_pos.2 hx) hxQ
  refine ⟨Q, by rw [hQ]; linarith, fun a S hW hW0 hη hg hS hcore => ?_⟩
  have hs := h.setup hρ hM hκ hf hW hW0 hη hg hS hcore
  have hWc := continuous_realDriver hW
  have hWz := realDriver_zero hW0
  have hsubH : ∀ t ≤ S, fwdHull a.realDriver t ⊆ C ∩ H := fun t ht z hz =>
    ⟨hs.chain.sub t (mem_Icc_coe ht) hz, hz.1⟩
  refine ⟨imgStage ψ a S, clk ψ a, fun t => rf ψ (fwdHull a.realDriver t), hs.continuous_imgW, hs.img_zero,
    hs.continuous_ηB, hs.generated, ?_⟩
  have hsee : ∀ t ≤ S, ∀ x ∈ see L R a t, x ∈ Icc (bv (fwdHull a.realDriver t) L) (bv (fwdHull a.realDriver t) R) :=
    fun t ht x hx => by rwa [← hs.see_eq ht]
  have hcl := fun t (ht : t ≤ S) => hclear _ (hs.chain.grow.isHPHull t (mem_Icc_coe ht)) (hs.chain.sub t (mem_Icc_coe ht))
  exact
    { life' := rfl
      zero := hs.clk_zero
      mono := hs.clk_strictMono
      cont := hs.clk_continuousOn
      trace := fun t ht => hs.ηB ht
      sub := hsubH
      hull := fun t ht => hs.hullB ht
      chart := fun t ht z hz hzt => hs.chart ht hz.1 ⟨hz.2, hzt⟩
      endL := ⟨(hs.flow_real h.A.free_L h.A.L_neg.ne le_rfl).1, (hs.flow_realB h.B.free_L h.B.L_neg.ne le_rfl).1,
        fun t ht => by
          rw [hs.flow_L ht, (hs.flow_realB h.B.free_L h.B.L_neg.ne ht).2]
          exact (hf _ (hs.chain.grow.isHPHull t (mem_Icc_coe ht)) (hs.chain.sub t (mem_Icc_coe ht))
            (hs.chain.img t (mem_Icc_coe ht))).2.2.1⟩
      endR := ⟨(hs.flow_real h.A.free_R h.A.R_pos.ne' le_rfl).1, (hs.flow_realB h.B.free_R h.B.R_pos.ne' le_rfl).1,
        fun t ht => by
          rw [hs.flow_R ht, (hs.flow_realB h.B.free_R h.B.R_pos.ne' ht).2]
          exact (hf _ (hs.chain.grow.isHPHull t (mem_Icc_coe ht)) (hs.chain.sub t (mem_Icc_coe ht))
            (hs.chain.img t (mem_Icc_coe ht))).2.2.2.1⟩
      near := fun t₀ ht₀ => hs.near ht₀
      driver := fun t ht => hs.driver ht
      clock := fun t ht => hs.clock ht
      bound := fun t ht x hx => by
        have hx' := hsee t ht x hx
        have hxr : (x : ℂ) ∈ Aux10.rect (bv (fwdHull a.realDriver t) L) (bv (fwdHull a.realDriver t) R) (ρ / 2) :=
          ball_subset_rect hx' (mem_ball_self (by positivity))
        have hR := hs.chain.refl (mem_Icc_coe ht)
        have b0 := (hf _ (hs.chain.grow.isHPHull t (mem_Icc_coe ht)) (hs.chain.sub t (mem_Icc_coe ht))
            (hs.chain.img t (mem_Icc_coe ht))).2.2.2.2 x hx'
        have b1 : ‖deriv (rf ψ (fwdHull a.realDriver t)) x‖ ≤ D 1 := by
          rw [← iteratedDeriv_one]; exact hR.norm_iteratedDeriv_le 1 hxr
        have b2 : ‖iteratedDeriv 2 (rf ψ (fwdHull a.realDriver t)) x‖ ≤ D 2 := hR.norm_iteratedDeriv_le 2 hxr
        have b3 : ‖iteratedDeriv 3 (rf ψ (fwdHull a.realDriver t)) x‖ ≤ D 3 := hR.norm_iteratedDeriv_le 3 hxr
        refine ⟨(hinv κ hκ (by rw [hQ]; linarith)).trans b0, ?_, b2.trans (by rw [hQ]; linarith),
          b3.trans (by rw [hQ]; linarith)⟩
        exact ((Complex.re_le_norm _).trans b1).trans (by rw [hQ]; linarith)
      gap := fun t ht => by
        obtain ⟨u, hu⟩ := (hs.flow_real h.A.free_L h.A.L_neg.ne ht).1
        obtain ⟨v, hv⟩ := (hs.flow_real h.A.free_R h.A.R_pos.ne' ht).1
        have g1 := hL _ S hWc S.coe_nonneg hWz (hsubH S le_rfl) t (mem_Icc_coe ht)
        have g2 := hR _ S hWc S.coe_nonneg hWz (hsubH S le_rfl) t (mem_Icc_coe ht)
        have n1 := ZhanGT4.A1EightFin.re_forwardSol_lt_zero hWc hu (by rw [hWz]; exact h.A.L_neg) (mem_Icc_coe ht)
        have n2 := ZhanGT4.A1EightFin.re_forwardSol_pos hWc hv (by rw [hWz]; exact h.A.R_pos) (mem_Icc_coe ht)
        rw [InteractingSLE.fwdMap_eq_of_isForwardSol hWc hu (mem_Icc_coe ht), abs_of_neg n1] at g1
        rw [InteractingSLE.fwdMap_eq_of_isForwardSol hWc hv (mem_Icc_coe ht), abs_of_pos n2] at g2
        rw [hs.flow_L ht, hs.flow_R ht, Complex.ofReal_re, Complex.ofReal_re,
          (bv_fwdHull hWc hWz hu (mem_Icc_coe ht)).1, (bv_fwdHull hWc hWz hv (mem_Icc_coe ht)).1, realDriver_coe]
        have q1 := hinv c₁ hc₁ (by rw [hQ]; linarith)
        have q2 := hinv c₂ hc₂ (by rw [hQ]; linarith)
        exact ⟨by linarith, by linarith⟩
      size := by
        refine ⟨?_, fun t ht x hx => ?_⟩
        · have h1 := hcapSet_fwdHull hWc hWz S.coe_nonneg
          rw [hcapSet_eq (isHPHull_fwdHull hWc S.coe_nonneg)] at h1
          have h2 := HPHull.hcap_le_rad_sq ⟨_, isHPHull_fwdHull hWc S.coe_nonneg⟩
            ((hsubH S le_rfl).trans (inter_subset_left.trans hr))
          rw [h1] at h2
          have := S.coe_nonneg
          rw [hQ]; linarith
        · have hx' := hsee t ht x hx
          obtain ⟨-, -, e1, e2, -⟩ := hcl t ht
          rw [abs_le] at e1 e2 ⊢
          rw [hQ]
          exact ⟨by linarith [hx'.1, e1.1], by linarith [hx'.2, e2.2]⟩ }

end IGBlueprint.Lib.N4_1Chain

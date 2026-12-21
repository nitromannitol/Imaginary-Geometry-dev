import IGBlueprint.Lib.MathlibAll
import QuantumZipper.Proofs.Complex.CaraExtModulus
import QuantumZipper.Proofs.Complex.BasicsCayley

/-! # Node 8.2, row 15 (C3): Pommerenke's Corollary 2.4, proved

`pommerenke_cor_2_4` proves Pommerenke, *Boundary Behaviour of Conformal Maps* (1992),
Corollary 2.4, from Leo's quantitative Carathéodory modulus. It is stated with the hypotheses of
`N8_2.PommerenkeCor24` written out, so that `N8_2Kernel` can import this file and prove
`N8_2.pommerenkeCor24` from it. The External theorem `External.Pommerenke.cor_2_4` (a `sorry`)
is not used.

The modulus is `QuantumZipper.CA.Car.exists_modulus` and `exists_radius_infty`, Pommerenke's
Prop. 2.3 in half-plane form. They are uniform over all maps `ψ : ℍ → D` satisfying `CarHyp`
whose boundary set `E` has a given ULC modulus at the relevant scale.

* `ballRetract`: the radial retraction onto `closedBall 0 ρ`. It is nonexpansive
  (`dist_ballRetract_le`, from the projection inequality `inner_ballRetract_le`).
* `ulcAt_compl_inter`: it carries the ULC continua of `(G n)ᶜ` into
  `E n = (G n)ᶜ ∩ closedBall 0 R`, at the same scales, because `G n ⊆ ball 0 R`.
* `carHyp_cayley`: `φ n ∘ cayley` satisfies `CarHyp` with `D = G n` and `E = E n`. Its value at
  `i` is `φ n 0 = 0`, at distance at least `r` from `E n` (`le_infDist_zero`).
* `disk_modulus`: transport back through the inverse Cayley map gives one modulus of continuity
  on the disk for all `n`. Points near `1` go to points near `∞`.
* `pommerenke_cor_2_4`: the pointwise limit inherits the modulus. A finite net of the disk then
  upgrades pointwise convergence to uniform convergence.
-/

set_option autoImplicit false

noncomputable section

open Set Metric Filter Topology

namespace IGBlueprint.Lib.N8_2Cor24

open QuantumZipper QuantumZipper.CA

/-- The radial retraction of `ℂ` onto `closedBall 0 ρ`. -/
def ballRetract (ρ : ℝ) (z : ℂ) : ℂ := if ‖z‖ ≤ ρ then z else (ρ / ‖z‖) • z

theorem ballRetract_of_le {ρ : ℝ} {z : ℂ} (h : ‖z‖ ≤ ρ) : ballRetract ρ z = z := if_pos h

theorem ballRetract_of_lt {ρ : ℝ} {z : ℂ} (h : ρ < ‖z‖) :
    ballRetract ρ z = (ρ / ‖z‖) • z :=
  if_neg (not_le.2 h)

theorem norm_ballRetract_of_lt {ρ : ℝ} (hρ : 0 ≤ ρ) {z : ℂ} (h : ρ < ‖z‖) :
    ‖ballRetract ρ z‖ = ρ := by
  have hz : 0 < ‖z‖ := hρ.trans_lt h
  rw [ballRetract_of_lt h, norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hρ hz.le),
    div_mul_cancel₀ ρ hz.ne']

theorem norm_ballRetract_le {ρ : ℝ} (hρ : 0 ≤ ρ) (z : ℂ) : ‖ballRetract ρ z‖ ≤ ρ := by
  rcases le_or_gt ‖z‖ ρ with h | h
  · rw [ballRetract_of_le h]
    exact h
  · exact (norm_ballRetract_of_lt hρ h).le

/-- **The projection inequality** for the radial retraction. -/
theorem inner_ballRetract_le {ρ : ℝ} (hρ : 0 ≤ ρ) (z c : ℂ) (hc : ‖c‖ ≤ ρ) :
    inner ℝ (z - ballRetract ρ z) (c - ballRetract ρ z) ≤ 0 := by
  rcases le_or_gt ‖z‖ ρ with h | h
  · simp only [ballRetract_of_le h, sub_self, inner_zero_left, le_refl]
  · have hz : 0 < ‖z‖ := hρ.trans_lt h
    have hz0 : ‖z‖ ≠ 0 := hz.ne'
    rw [ballRetract_of_lt h]
    have ht1 : ρ / ‖z‖ ≤ 1 := (div_le_one hz).2 h.le
    have heq : z - (ρ / ‖z‖) • z = (1 - ρ / ‖z‖) • z := by rw [sub_smul, one_smul]
    rw [heq, real_inner_smul_left, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    have hcs := real_inner_le_norm z c
    have hk : ρ / ‖z‖ * ‖z‖ ^ 2 = ρ * ‖z‖ := by
      rw [div_mul_eq_mul_div, div_eq_iff hz0]
      ring
    have h3 : ‖z‖ * ‖c‖ ≤ ‖z‖ * ρ := mul_le_mul_of_nonneg_left hc hz.le
    have h2 : inner ℝ z c - ρ / ‖z‖ * ‖z‖ ^ 2 ≤ 0 := by
      rw [hk]
      linarith
    nlinarith [mul_nonneg (sub_nonneg.2 ht1) (neg_nonneg.2 h2)]

/-- **The radial retraction is nonexpansive.** -/
theorem dist_ballRetract_le {ρ : ℝ} (hρ : 0 ≤ ρ) (x y : ℂ) :
    dist (ballRetract ρ x) (ballRetract ρ y) ≤ dist x y := by
  have V1 := inner_ballRetract_le hρ x (ballRetract ρ y) (norm_ballRetract_le hρ y)
  have V2 := inner_ballRetract_le hρ y (ballRetract ρ x) (norm_ballRetract_le hρ x)
  have CS := real_inner_le_norm (x - y) (ballRetract ρ x - ballRetract ρ y)
  have N := norm_sub_sq_real (ballRetract ρ x) (ballRetract ρ y)
  simp only [inner_sub_left, inner_sub_right, real_inner_self_eq_norm_sq] at V1 V2 CS
  rw [real_inner_comm (ballRetract ρ x) (ballRetract ρ y)] at V2
  have key : ‖ballRetract ρ x - ballRetract ρ y‖ ^ 2 ≤
      ‖x - y‖ * ‖ballRetract ρ x - ballRetract ρ y‖ := by linarith
  rw [dist_eq_norm, dist_eq_norm]
  rcases eq_or_lt_of_le (norm_nonneg (ballRetract ρ x - ballRetract ρ y)) with h0 | hpos
  · rw [← h0]
    exact norm_nonneg _
  · nlinarith [key, hpos, norm_nonneg (x - y)]

theorem continuous_ballRetract {ρ : ℝ} (hρ : 0 ≤ ρ) : Continuous (ballRetract ρ) :=
  (LipschitzWith.of_dist_le' (f := ballRetract ρ) (K := 1) fun x y => by
    rw [one_mul]
    exact dist_ballRetract_le hρ x y).continuous

/-- **ULC of the truncated complement.** Continua of `Gᶜ` are retracted into
`Gᶜ ∩ closedBall 0 R` without increasing their diameter. -/
theorem ulcAt_compl_inter {G : Set ℂ} {R : ℝ} (hR : 0 ≤ R) (hGR : G ⊆ ball 0 R) {ε δ : ℝ}
    (hU : ∀ a ∈ Gᶜ, ∀ b ∈ Gᶜ, ‖a - b‖ < δ →
      ∃ B ⊆ Gᶜ, IsCompact B ∧ IsConnected B ∧ B.Nontrivial ∧ a ∈ B ∧ b ∈ B ∧ diam B < ε) :
    Car.ULCAt (Gᶜ ∩ closedBall 0 R) ε δ := by
  intro a ha b hb hab
  rw [dist_eq_norm] at hab
  obtain ⟨B, hBG, hBc, hBconn, -, haB, hbB, hBd⟩ := hU a ha.1 b hb.1 hab
  have hmaps : ∀ x ∈ B, ballRetract R x ∈ Gᶜ ∩ closedBall 0 R := by
    intro x hx
    refine ⟨?_, mem_closedBall_zero_iff.2 (norm_ballRetract_le hR x)⟩
    rcases le_or_gt ‖x‖ R with h | h
    · rw [ballRetract_of_le h]
      exact hBG hx
    · rw [mem_compl_iff]
      intro hxG
      have h1 := hGR hxG
      rw [mem_ball_zero_iff, norm_ballRetract_of_lt hR h] at h1
      exact lt_irrefl R h1
  refine ⟨ballRetract R '' B, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hmaps x hx
  · exact hBconn.isPreconnected.image _ (continuous_ballRetract hR).continuousOn
  · exact ⟨a, haB, ballRetract_of_le (mem_closedBall_zero_iff.1 ha.2)⟩
  · exact ⟨b, hbB, ballRetract_of_le (mem_closedBall_zero_iff.1 hb.2)⟩
  · refine diam_le_of_forall_dist_le (diam_nonneg.trans hBd.le) ?_
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact (dist_ballRetract_le hR x y).trans
      ((dist_le_diam_of_mem hBc.isBounded hx hy).trans hBd.le)

/-- **The standing hypotheses** for `φ ∘ cayley`, with the truncated complement. -/
theorem carHyp_cayley {G : Set ℂ} {φ : ℂ → ℂ} {R : ℝ} (hGo : IsOpen G) (hGR : G ⊆ ball 0 R)
    (hφd : DifferentiableOn ℂ φ (ball 0 1)) (hφi : InjOn φ (ball 0 1))
    (hφim : φ '' ball 0 1 = G) :
    Car.CarHyp (φ ∘ cayley) G (Gᶜ ∩ closedBall 0 R) R := by
  have hbij : BijOn φ (ball 0 1) G := by
    rw [← hφim]
    exact hφi.bijOn_image
  refine ⟨hφd.comp (differentiableOn_cayley_Hbar.mono H_subset_Hbar) bijOn_cayley_H.mapsTo,
    hbij.comp bijOn_cayley_H, hGo, hGR, hGo.isClosed_compl.inter isClosed_closedBall, ?_,
    inter_subset_left, inter_subset_right⟩
  intro x hx
  refine ⟨?_, (closure_mono hGR).trans closure_ball_subset_closedBall (frontier_subset_closure hx)⟩
  rw [hGo.frontier_eq] at hx
  exact hx.2

/-- The image of `i` is far from the truncated complement. -/
theorem le_infDist_zero {G : Set ℂ} {r R : ℝ} (hr : 0 ≤ r) (hrR : r ≤ R)
    (hrG : ball 0 r ⊆ G) (hGR : G ⊆ ball 0 R) : r ≤ infDist 0 (Gᶜ ∩ closedBall 0 R) := by
  have hR : 0 ≤ R := hr.trans hrR
  have hnR : ‖((R : ℝ) : ℂ)‖ = R := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hR]
  have hne : (Gᶜ ∩ closedBall (0 : ℂ) R).Nonempty := by
    refine ⟨((R : ℝ) : ℂ), ?_, ?_⟩
    · rw [mem_compl_iff]
      intro h
      have h1 := hGR h
      rw [mem_ball_zero_iff, hnR] at h1
      exact lt_irrefl R h1
    · exact mem_closedBall_zero_iff.2 hnR.le
  rw [le_infDist hne]
  intro y hy
  rw [dist_comm, dist_zero_right]
  by_contra h
  exact absurd (hrG (mem_ball_zero_iff.2 (not_le.1 h))) hy.1

/-- Points near `1` have inverse Cayley images near `∞`. -/
theorem norm_cayleyInv_gt {Rb τ : ℝ} (hτ : (Rb + 1) * τ < 2) (hRb : 0 < Rb) {u : ℂ}
    (hu : ‖1 - u‖ < τ) (hu1 : u ≠ 1) : Rb < ‖cayleyInv u‖ := by
  have h1u : 0 < ‖1 - u‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hu1))
  have hnorm : ‖cayleyInv u‖ = ‖1 + u‖ / ‖1 - u‖ := by
    simp only [cayleyInv]
    rw [norm_div, norm_mul, Complex.norm_I, one_mul]
  rw [hnorm, lt_div_iff₀ h1u]
  have h2 : ‖(1 + u) + (1 - u)‖ = 2 := by
    rw [show (1 + u) + (1 - u) = ((2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have htri := norm_add_le (1 + u) (1 - u)
  rw [h2] at htri
  have h3 : (Rb + 1) * ‖1 - u‖ < (Rb + 1) * τ := mul_lt_mul_of_pos_left hu (by linarith)
  linarith

theorem cayleyInv_sub {u v : ℂ} (hu : u ≠ 1) (hv : v ≠ 1) :
    cayleyInv u - cayleyInv v = 2 * Complex.I * (u - v) / ((1 - u) * (1 - v)) := by
  have hu' : (1 - u) ≠ 0 := sub_ne_zero.2 (Ne.symm hu)
  have hv' : (1 - v) ≠ 0 := sub_ne_zero.2 (Ne.symm hv)
  simp only [cayleyInv]
  rw [div_sub_div _ _ hu' hv']
  congr 1
  ring

theorem norm_cayleyInv_sub {u v : ℂ} (hu : u ≠ 1) (hv : v ≠ 1) :
    ‖cayleyInv u - cayleyInv v‖ = 2 * ‖u - v‖ / (‖1 - u‖ * ‖1 - v‖) := by
  rw [cayleyInv_sub hu hv, norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one,
    RCLike.norm_two]

theorem ne_one_of_mem_ball {u : ℂ} (hu : u ∈ ball (0 : ℂ) 1) : u ≠ 1 := by
  intro h
  rw [h, mem_ball_zero_iff, norm_one] at hu
  exact lt_irrefl _ hu

/-- **One modulus of continuity on the disk for all `n`** (Pommerenke 1992, Prop. 2.3, through
Leo's half-plane form). -/
theorem disk_modulus {G : ℕ → Set ℂ} {φ : ℕ → ℂ → ℂ} {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hG : ∀ n, IsOpen (G n)) (hB : ∀ n, ball 0 r ⊆ G n ∧ G n ⊆ ball 0 R)
    (hU : ∀ ε > 0, ∃ δ > 0, ∀ n, ∀ a ∈ (G n)ᶜ, ∀ b ∈ (G n)ᶜ, ‖a - b‖ < δ →
      ∃ B ⊆ (G n)ᶜ, IsCompact B ∧ IsConnected B ∧ B.Nontrivial ∧ a ∈ B ∧ b ∈ B ∧ diam B < ε)
    (hφ : ∀ n, DifferentiableOn ℂ (φ n) (ball 0 1) ∧ InjOn (φ n) (ball 0 1) ∧
      φ n '' ball 0 1 = G n ∧ φ n 0 = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ κ > 0, ∀ n, ∀ u ∈ ball (0 : ℂ) 1, ∀ v ∈ ball (0 : ℂ) 1, dist u v < κ →
      dist (φ n u) (φ n v) ≤ ε := by
  have hR : 0 ≤ R := by linarith
  obtain ⟨δU, hδU, hUδ⟩ := hU (min (ε / 8) (r / 4))
    (lt_min (div_pos hε (by norm_num)) (div_pos hr (by norm_num)))
  have hulc : ∀ n, Car.ULCAt ((G n)ᶜ ∩ closedBall 0 R) (min (ε / 8) (r / 4)) δU := fun n =>
    ulcAt_compl_inter hR (hB n).2 (hUδ n)
  have hcar : ∀ n, Car.CarHyp (φ n ∘ cayley) (G n) ((G n)ᶜ ∩ closedBall 0 R) R := fun n =>
    carHyp_cayley (hG n) (hB n).2 (hφ n).1 (hφ n).2.1 (hφ n).2.2.1
  have hc : cayley Complex.I = 0 := by simp [cayley]
  have hη : ∀ n, r ≤ infDist ((φ n ∘ cayley) Complex.I) ((G n)ᶜ ∩ closedBall 0 R) := fun n => by
    rw [Function.comp_apply, hc, (hφ n).2.2.2]
    exact le_infDist_zero hr.le hrR.le (hB n).1 (hB n).2
  obtain ⟨δ, hδ, hmod⟩ := Car.exists_modulus R r ε δU hr hε hδU
  obtain ⟨Rb, hRb, hinf⟩ := Car.exists_radius_infty R r ε δU hr hε hδU
  obtain ⟨τ, hτ0, hτ2⟩ : ∃ τ : ℝ, 0 < τ ∧ (Rb + 1) * τ < 2 :=
    ⟨2 / (Rb + 2), div_pos two_pos (by linarith), by
      rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
      linarith⟩
  refine ⟨min (τ / 4) (δ * τ ^ 2 / 32),
    lt_min (div_pos hτ0 (by norm_num)) (div_pos (mul_pos hδ (pow_pos hτ0 2)) (by norm_num)), ?_⟩
  intro n u hu v hv huv
  have hu1 : u ≠ 1 := ne_one_of_mem_ball hu
  have hv1 : v ≠ 1 := ne_one_of_mem_ball hv
  have hzH := cayleyInv_mem_H hu
  have hwH := cayleyInv_mem_H hv
  have hφu : φ n u = (φ n ∘ cayley) (cayleyInv u) := by
    rw [Function.comp_apply, cayley_cayleyInv hu1]
  have hφv : φ n v = (φ n ∘ cayley) (cayleyInv v) := by
    rw [Function.comp_apply, cayley_cayleyInv hv1]
  rw [hφu, hφv]
  have hκ1 : dist u v < τ / 4 := lt_of_lt_of_le huv (min_le_left _ _)
  have hκ2 : dist u v < δ * τ ^ 2 / 32 := lt_of_lt_of_le huv (min_le_right _ _)
  rw [dist_eq_norm] at hκ1 hκ2
  have htri : ‖1 - v‖ ≤ ‖1 - u‖ + ‖u - v‖ := by
    have h := norm_add_le (1 - u) (u - v)
    rwa [show 1 - u + (u - v) = 1 - v by ring] at h
  have htri' : ‖1 - u‖ ≤ ‖1 - v‖ + ‖u - v‖ := by
    have h := norm_add_le (1 - v) (v - u)
    rw [show 1 - v + (v - u) = 1 - u by ring, norm_sub_rev v u] at h
    exact h
  rcases lt_or_ge ‖1 - u‖ (τ / 2) with h | h
  · refine hinf _ _ _ (hcar n) (hulc n) (hη n) _ hzH _ hwH ?_ ?_
    · exact norm_cayleyInv_gt hτ2 hRb (by linarith) hu1
    · exact norm_cayleyInv_gt hτ2 hRb (by linarith) hv1
  · refine hmod _ _ _ (hcar n) (hulc n) (hη n) _ hzH _ hwH ?_
    have hv' : τ / 4 ≤ ‖1 - v‖ := by linarith
    have hpos : 0 < ‖1 - u‖ * ‖1 - v‖ := mul_pos (by linarith) (by linarith)
    rw [dist_eq_norm, norm_cayleyInv_sub hu1 hv1, div_lt_iff₀ hpos]
    have hprod : τ / 2 * (τ / 4) ≤ ‖1 - u‖ * ‖1 - v‖ :=
      mul_le_mul h hv' (by linarith) (norm_nonneg _)
    have hδprod : δ * (τ / 2 * (τ / 4)) ≤ δ * (‖1 - u‖ * ‖1 - v‖) :=
      mul_le_mul_of_nonneg_left hprod hδ.le
    have hδτ : 0 < δ * τ ^ 2 := mul_pos hδ (pow_pos hτ0 2)
    linarith

/-- **Pommerenke, Boundary Behaviour of Conformal Maps (1992), Corollary 2.4**, proved without
the External `cor_2_4`. Let `G n` be open connected sets with `B(0,r) ⊆ G n ⊆ B(0,R)` and with
`ℂ \ G n` uniformly locally connected. Let `φ n` map `𝔻` conformally onto `G n` with `φ n 0 = 0`.
If `φ n → ψ` pointwise on `𝔻`, then the convergence is uniform on `𝔻`. These are the hypotheses of
`N8_2.PommerenkeCor24`, with `N8_2.UnifLocConn` unfolded. -/
theorem pommerenke_cor_2_4 {G : ℕ → Set ℂ} {φ : ℕ → ℂ → ℂ} {ψ : ℂ → ℂ} {r R : ℝ}
    (hr : 0 < r) (hrR : r < R) (hG : ∀ n, IsOpen (G n) ∧ IsConnected (G n))
    (hB : ∀ n, ball 0 r ⊆ G n ∧ G n ⊆ ball 0 R)
    (hU : ∀ ε > 0, ∃ δ > 0, ∀ n, ∀ a ∈ (G n)ᶜ, ∀ b ∈ (G n)ᶜ, ‖a - b‖ < δ →
      ∃ B ⊆ (G n)ᶜ, IsCompact B ∧ IsConnected B ∧ B.Nontrivial ∧ a ∈ B ∧ b ∈ B ∧ diam B < ε)
    (hφ : ∀ n, DifferentiableOn ℂ (φ n) (ball 0 1) ∧ InjOn (φ n) (ball 0 1) ∧
      φ n '' ball 0 1 = G n ∧ φ n 0 = 0)
    (hlim : ∀ z ∈ ball (0 : ℂ) 1, Tendsto (fun n => φ n z) atTop (𝓝 (ψ z))) :
    TendstoUniformlyOn φ ψ atTop (ball 0 1) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨κ, hκ, hmodn⟩ :=
    disk_modulus hr hrR (fun n => (hG n).1) hB hU hφ (div_pos hε (by norm_num) : 0 < ε / 4)
  have hmodψ : ∀ u ∈ ball (0 : ℂ) 1, ∀ v ∈ ball (0 : ℂ) 1, dist u v < κ →
      dist (ψ u) (ψ v) ≤ ε / 4 := fun u hu v hv huv =>
    le_of_tendsto' ((hlim u hu).dist (hlim v hv)) fun n => hmodn n u hu v hv huv
  have htb : TotallyBounded (ball (0 : ℂ) 1) :=
    (isCompact_closedBall (0 : ℂ) 1).totallyBounded.subset ball_subset_closedBall
  obtain ⟨t, hts, htf, hcov⟩ := finite_approx_of_totallyBounded htb κ hκ
  have hev : ∀ᶠ n in atTop, ∀ y ∈ t, dist (φ n y) (ψ y) < ε / 4 :=
    (eventually_all_finite htf).2 fun y hy =>
      Metric.tendsto_nhds.1 (hlim y (hts hy)) (ε / 4) (div_pos hε (by norm_num))
  filter_upwards [hev] with n hn z hz
  obtain ⟨y, hyt, hzy⟩ := mem_iUnion₂.1 (hcov hz)
  have hzy' : dist z y < κ := mem_ball.1 hzy
  have h1 : dist (ψ z) (ψ y) ≤ ε / 4 := hmodψ z hz y (hts hyt) hzy'
  have h2 : dist (ψ y) (φ n y) < ε / 4 := by
    rw [dist_comm]
    exact hn y hyt
  have h3 : dist (φ n y) (φ n z) ≤ ε / 4 := by
    rw [dist_comm]
    exact hmodn n z hz y (hts hyt) hzy'
  calc dist (ψ z) (φ n z)
      ≤ dist (ψ z) (ψ y) + dist (ψ y) (φ n y) + dist (φ n y) (φ n z) := dist_triangle4 _ _ _ _
    _ < ε := by linarith

end IGBlueprint.Lib.N8_2Cor24

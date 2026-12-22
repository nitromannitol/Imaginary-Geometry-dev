import IGBlueprint.Lib.MathlibAll
import QuantumZipper.Proofs.Complex.CaraExtModulus
import QuantumZipper.Proofs.Complex.BasicsCayley

set_option autoImplicit false

/-!
# Pommerenke, *Boundary Behaviour of Conformal Maps* (1992), Corollary 2.4

`cor_2_4` proves the statement of `IGBlueprint.External.Pommerenke.cor_2_4` with the same type.

The quantitative form of Carathéodory's continuity theorem in the `QuantumZipper` library
(`CA.Car.exists_modulus`, `CA.Car.exists_radius_infty`; Pommerenke, Thm 2.1 and Prop. 2.3) bounds
the oscillation of a conformal map of `ℍ` onto a bounded domain in terms of the outer radius, the
distance of the image of `i` to the complement and one scale of uniform local connectedness of a
bounded closed set `E` with `∂D ⊆ E ⊆ ℂ \ D`. We take `E = closedBall 0 (R + 2) \ G n`
(`ulcAt_trunc`), transport by the Cayley transform (`carHyp_trunc`), and obtain a finite set
`F ⊆ 𝔻` such that every `z ∈ 𝔻` has a `p ∈ F` with `|φₙ z - φₙ p| ≤ ε` for all `n`
(`exists_finite_net`). Pointwise convergence on `F` then gives uniform convergence on `𝔻`.
-/

noncomputable section

open Set Filter Topology Metric Complex
open QuantumZipper (H)
open QuantumZipper.CA.Car (CarHyp ULCAt exists_modulus exists_radius_infty)

namespace IGBlueprint.Lib.ExtPommerenke

/-- The complement of `G ⊆ B(0,R)`, truncated to `closedBall 0 (R + 2)`, is uniformly locally
connected at the scales `(ε, min δ (min ε 1))`, if `Gᶜ` is so at the scales `(min ε 1, δ)`.
Near `G` the continuum of `Gᶜ` has diameter `< 1` and stays in the big ball; away from `G`
a segment is used. -/
theorem ulcAt_trunc {G : Set ℂ} {R ε δ : ℝ} (hGR : G ⊆ ball 0 R)
    (hU : ∀ a ∈ Gᶜ, ∀ b ∈ Gᶜ, ‖a - b‖ < δ → ∃ B ⊆ Gᶜ, IsCompact B ∧ IsConnected B ∧
      B.Nontrivial ∧ a ∈ B ∧ b ∈ B ∧ diam B < min ε 1) :
    ULCAt (closedBall 0 (R + 2) \ G) ε (min δ (min ε 1)) := by
  intro a ha b hb hab
  rw [lt_min_iff, lt_min_iff] at hab
  obtain ⟨hab1, hab2, hab3⟩ := hab
  by_cases haR : ‖a‖ ≤ R + 1
  · obtain ⟨B, hB, hBc, hBconn, -, haB, hbB, hBd⟩ :=
      hU a ha.2 b hb.2 (by rwa [← dist_eq_norm])
    rw [lt_min_iff] at hBd
    refine ⟨B, fun w hw => ⟨?_, hB hw⟩, hBconn.isPreconnected, haB, hbB, hBd.1.le⟩
    have h1 := dist_le_diam_of_mem hBc.isBounded hw haB
    rw [dist_eq_norm] at h1
    rw [mem_closedBall_zero_iff]
    linarith [hBd.2, norm_sub_norm_le w a]
  · push Not at haR
    have hseg : segment ℝ a b ⊆ closedBall a (dist a b) :=
      (convex_closedBall a _).segment_subset (mem_closedBall_self dist_nonneg)
        (by rw [mem_closedBall, dist_comm])
    refine ⟨segment ℝ a b, fun w hw =>
      ⟨(convex_closedBall (0 : ℂ) _).segment_subset ha.1 hb.1 hw, fun hwG => ?_⟩,
      (convex_segment a b).isPreconnected, left_mem_segment ℝ a b, right_mem_segment ℝ a b, ?_⟩
    · have h1 := hseg hw
      have h2 := hGR hwG
      rw [mem_ball_zero_iff] at h2
      rw [mem_closedBall, dist_eq_norm, norm_sub_rev] at h1
      linarith [norm_sub_norm_le a w]
    · rw [← convexHull_pair, convexHull_diam, diam_pair]
      exact hab2.le

/-- The standing hypotheses `CarHyp` for `φ ∘ cayley` with the truncated complement. -/
theorem carHyp_trunc {G : Set ℂ} {φ : ℂ → ℂ} {R : ℝ} (hG : IsOpen G) (hGR : G ⊆ ball 0 R)
    (hφ : DifferentiableOn ℂ φ (ball 0 1)) (hinj : InjOn φ (ball 0 1))
    (him : φ '' ball 0 1 = G) :
    CarHyp (φ ∘ QuantumZipper.CA.cayley) G (closedBall 0 (R + 2) \ G) (R + 2) where
  holo := hφ.comp (fun z hz => (QuantumZipper.CA.differentiableAt_cayley
    (QuantumZipper.CA.add_I_ne_zero_of_im_nonneg (le_of_lt hz))).differentiableWithinAt)
    QuantumZipper.CA.bijOn_cayley_H.mapsTo
  bij := (him ▸ hinj.bijOn_image : BijOn φ (ball 0 1) G).comp QuantumZipper.CA.bijOn_cayley_H
  isOpen := hG
  bdd := hGR.trans (ball_subset_ball (by linarith))
  isClosed := isClosed_closedBall.sdiff hG
  frontier_sub := fun w hw => by
    rw [hG.frontier_eq] at hw
    refine ⟨?_, hw.2⟩
    exact closedBall_subset_closedBall (by linarith)
      (closure_ball_subset_closedBall (closure_mono hGR hw.1))
  sub_compl := fun _ hw => hw.2
  E_bdd := sdiff_subset

/-- **Equi-oscillation on a finite cover.** Under the hypotheses of `cor_2_4` there is, for each
`ε > 0`, a finite set `F ⊆ B(0,1)` such that every `z ∈ B(0,1)` has a `p ∈ F` with
`|φₙ z - φₙ p| ≤ ε` for all `n`. -/
theorem exists_finite_net (G : ℕ → Set ℂ) (φn : ℕ → ℂ → ℂ) (r R : ℝ) (hr : 0 < r)
    (hG : ∀ n, IsOpen (G n)) (hB : ∀ n, ball 0 r ⊆ G n ∧ G n ⊆ ball 0 R)
    (hU : ∀ ε > 0, ∃ δ > 0, ∀ n, ∀ a ∈ (G n)ᶜ, ∀ b ∈ (G n)ᶜ, ‖a - b‖ < δ →
      ∃ B ⊆ (G n)ᶜ, IsCompact B ∧ IsConnected B ∧ B.Nontrivial ∧ a ∈ B ∧ b ∈ B ∧ diam B < ε)
    (hφ : ∀ n, DifferentiableOn ℂ (φn n) (ball 0 1) ∧ InjOn (φn n) (ball 0 1) ∧
      φn n '' ball 0 1 = G n ∧ φn n 0 = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Set ℂ, F.Finite ∧ F ⊆ ball 0 1 ∧
      ∀ z ∈ ball (0 : ℂ) 1, ∃ p ∈ F, ∀ n, dist (φn n z) (φn n p) ≤ ε := by
  have hε' : 0 < min (ε / 8) (r / 4) := lt_min (by positivity) (by positivity)
  obtain ⟨δ, hδ, hδU⟩ := hU (min (min (ε / 8) (r / 4)) 1) (lt_min hε' one_pos)
  have hδ' : 0 < min δ (min (min (ε / 8) (r / 4)) 1) := lt_min hδ (lt_min hε' one_pos)
  have hC : ∀ n, CarHyp (φn n ∘ QuantumZipper.CA.cayley) (G n) (closedBall 0 (R + 2) \ G n)
      (R + 2) := fun n =>
    carHyp_trunc (hG n) (hB n).2 (hφ n).1 (hφ n).2.1 (hφ n).2.2.1
  have hULC : ∀ n, ULCAt (closedBall 0 (R + 2) \ G n) (min (ε / 8) (r / 4))
      (min δ (min (min (ε / 8) (r / 4)) 1)) := fun n => ulcAt_trunc (hB n).2 (hδU n)
  have hdist : ∀ n, r ≤ infDist ((φn n ∘ QuantumZipper.CA.cayley) I)
      (closedBall 0 (R + 2) \ G n) := by
    intro n
    have h0 : (φn n ∘ QuantumZipper.CA.cayley) I = 0 := by
      simp [QuantumZipper.CA.cayley, (hφ n).2.2.2]
    have hR : ball (0 : ℂ) r ⊆ ball 0 R := (hB n).1.trans (hB n).2
    have h0R : (0 : ℂ) ∈ ball 0 R := hR (mem_ball_self hr)
    have hRpos : 0 < R := by simpa using h0R
    have hne : (closedBall (0 : ℂ) (R + 2) \ G n).Nonempty := by
      refine ⟨((R + 1 : ℝ) : ℂ), ?_, fun hmem => ?_⟩
      · rw [mem_closedBall_zero_iff, norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
        linarith
      · have := (hB n).2 hmem
        rw [mem_ball_zero_iff, norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)] at this
        linarith
    rw [h0, le_infDist hne]
    intro y hy
    by_contra hlt
    exact hy.2 ((hB n).1 (by rw [mem_ball, dist_comm]; exact not_le.1 hlt))
  obtain ⟨d, hd, hmod⟩ := exists_modulus (R + 2) r ε _ hr hε hδ'
  obtain ⟨Rb, hRb, hinf⟩ := exists_radius_infty (R + 2) r ε _ hr hε hδ'
  have htb : TotallyBounded (H ∩ closedBall (0 : ℂ) Rb) :=
    (isCompact_closedBall (0 : ℂ) Rb).totallyBounded.subset inter_subset_right
  obtain ⟨t, htH, htf, htc⟩ := finite_approx_of_totallyBounded htb d hd
  have hq : (((Rb + 1 : ℝ) : ℂ) * I) ∈ H := by
    show 0 < (((Rb + 1 : ℝ) : ℂ) * I).im
    simp only [mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero]
    linarith
  have hqn : Rb < ‖((Rb + 1 : ℝ) : ℂ) * I‖ := by
    rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    linarith
  have hsub : insert (((Rb + 1 : ℝ) : ℂ) * I) t ⊆ H :=
    insert_subset hq fun w hw => (htH hw).1
  refine ⟨QuantumZipper.CA.cayley '' insert (((Rb + 1 : ℝ) : ℂ) * I) t, (htf.insert _).image _,
    (image_mono hsub).trans QuantumZipper.CA.bijOn_cayley_H.mapsTo.image_subset, ?_⟩
  intro z hz
  obtain ⟨ζ, hζ, rfl⟩ := QuantumZipper.CA.bijOn_cayley_H.surjOn hz
  by_cases hζR : ‖ζ‖ ≤ Rb
  · obtain ⟨p, hp, hζp⟩ := mem_iUnion₂.1 (htc ⟨hζ, mem_closedBall_zero_iff.2 hζR⟩)
    exact ⟨_, mem_image_of_mem _ (mem_insert_of_mem _ hp), fun n =>
      hmod _ _ _ (hC n) (hULC n) (hdist n) ζ hζ p (htH hp).1 hζp⟩
  · exact ⟨_, mem_image_of_mem _ (mem_insert _ _), fun n =>
      hinf _ _ _ (hC n) (hULC n) (hdist n) ζ hζ _ hq (not_le.1 hζR) hqn⟩

/-- **Pommerenke, Boundary Behaviour of Conformal Maps (1992), Corollary 2.4.** Same type as
`IGBlueprint.External.Pommerenke.cor_2_4`. -/
theorem cor_2_4 (G : ℕ → Set ℂ) (φn : ℕ → ℂ → ℂ) (φ : ℂ → ℂ) (r R : ℝ) (hr : 0 < r)
    (hrR : r < R) (hG : ∀ n, IsOpen (G n) ∧ IsConnected (G n) ∧ Bornology.IsBounded (G n))
    (hB : ∀ n, ball 0 r ⊆ G n ∧ G n ⊆ ball 0 R)
    (hU : ∀ ε > 0, ∃ δ > 0, ∀ n, ∀ a ∈ (G n)ᶜ, ∀ b ∈ (G n)ᶜ, ‖a - b‖ < δ →
      ∃ B ⊆ (G n)ᶜ, IsCompact B ∧ IsConnected B ∧ B.Nontrivial ∧ a ∈ B ∧ b ∈ B ∧ diam B < ε)
    (hφ : ∀ n, DifferentiableOn ℂ (φn n) (ball 0 1) ∧ InjOn (φn n) (ball 0 1) ∧
      φn n '' ball 0 1 = G n ∧ φn n 0 = 0)
    (hlim : ∀ z ∈ ball (0 : ℂ) 1, Tendsto (fun n => φn n z) atTop (𝓝 (φ z))) :
    TendstoUniformlyOn φn φ atTop (ball 0 1) := by
  have _ := hrR
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨F, hFf, hF, hnet⟩ := exists_finite_net G φn r R hr (fun n => (hG n).1) hB hU hφ
    (show 0 < ε / 4 by positivity)
  have hev : ∀ᶠ n in atTop, ∀ p ∈ F, dist (φn n p) (φ p) < ε / 4 :=
    (hFf.eventually_all).2 fun p hp =>
      (Metric.tendsto_nhds.1 (hlim p (hF hp))) (ε / 4) (by positivity)
  filter_upwards [hev] with n hn z hz
  obtain ⟨p, hp, hzp⟩ := hnet z hz
  have h1 : dist (φ z) (φ p) ≤ ε / 4 :=
    le_of_tendsto ((hlim z hz).dist (hlim p (hF hp))) (Eventually.of_forall hzp)
  calc dist (φ z) (φn n z) ≤ dist (φ z) (φ p) + dist (φ p) (φn n p) + dist (φn n p) (φn n z) :=
        dist_triangle4 _ _ _ _
    _ < ε := by
        have h2 := hn p hp
        have h3 := hzp n
        rw [dist_comm] at h2 h3
        linarith

end IGBlueprint.Lib.ExtPommerenke

import IGBlueprint.Lib.N72_8FinGorTwA
import IGBlueprint.Lib.N59_1FinOvr
import IGBlueprint.Lib.N59_1FinFld
import IGBlueprint.Lib.N47_2FinLawBr

/-!
# Node 72.8, `TwinStep`: two tips in two planes

`Bri ψ α y r`: a conformal map between the planes of two walks near the real point `y`, real and increasing on the line, without turn there. `fA`, `fB` are charts with the
tips `x` and `ψ x`, and the closed sets agree near `y` through `ψ`. Then `ψ ∘ fA` runs near the tip over the domain of `fB` (`bri_over`), and the coordinate change
`fB⁻¹ ∘ ψ ∘ fA` fixes the tip and the free ray (`bri_zero`, `bri_ray`), has no turn on the free ray (`bri_flat`) and carries the fields (`bri_field`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real ComplexConjugate ComplexOrder

namespace IGBlueprint.Lib.N72_8Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N59_1Fin
open IGBlueprint.Lib.N27_4Fin (Plate)
open IGBlueprint.Lib.N59_2Fin (RH isOpen_uh)
open QuantumZipper (Hbar)

/-- **A map between the planes of two walks** near the real point `y`. -/
structure Bri (ψ : ℂ → ℂ) (α : ℂ → ℝ) (y r : ℝ) : Prop where
  pos : 0 < r
  diff : DifferentiableOn ℂ ψ (ball (y : ℂ) r)
  inj : InjOn ψ (ball (y : ℂ) r)
  cj : ∀ w ∈ ball (y : ℂ) r, ψ (conj w) = conj (ψ w)
  up : ∀ w ∈ ball (y : ℂ) r, w ∈ H → ψ w ∈ H
  mono : ∀ v w : ℝ, (v : ℂ) ∈ ball (y : ℂ) r → (w : ℂ) ∈ ball (y : ℂ) r → v < w → (ψ v).re < (ψ w).re
  lift : Lift (ball (y : ℂ) r ∩ H) ψ α
  flat : ∀ x : ℝ, (x : ℂ) ∈ ball (y : ℂ) r → Tendsto α (𝓝[H] (x : ℂ)) (𝓝 0)

variable {ψ : ℂ → ℂ} {α : ℂ → ℝ} {y r x x' : ℝ} {σ : Side} {T T' : Set ℂ} {fA fB : ℂ → ℂ} {θA θB : ℂ → ℝ}

theorem Bri.real (h : Bri ψ α y r) {v : ℝ} (hv : (v : ℂ) ∈ ball (y : ℂ) r) : ψ v = ((ψ v).re : ℂ) := by
  refine real_of ?_
  have := h.cj v hv
  rw [Complex.conj_ofReal] at this
  exact Complex.conj_eq_iff_im.1 this.symm

theorem Bri.bar (h : Bri ψ α y r) {w : ℂ} (hw : w ∈ ball (y : ℂ) r) (h0 : w ∈ Hbar) : ψ w ∈ Hbar := by
  rcases (show (0 : ℝ) ≤ w.im from h0).eq_or_lt with h1 | h1
  · rw [real_of h1.symm] at hw ⊢; rw [h.real hw]; exact real_mem _
  · exact H_sub (h.up w hw h1)

theorem Bri.up_iff (h : Bri ψ α y r) {w : ℂ} (hw : w ∈ ball (y : ℂ) r) (h0 : w ∈ Hbar) (h1 : ψ w ∈ H) : w ∈ H := by
  rcases (show (0 : ℝ) ≤ w.im from h0).eq_or_lt with h2 | h2
  · exfalso
    rw [real_of h2.symm] at hw h1
    have h3 : 0 < (ψ (w.re : ℂ)).im := h1
    rw [h.real hw, Complex.ofReal_im] at h3; exact lt_irrefl _ h3
  · exact h2

/-- The order on the side `σ`. -/
theorem Bri.side (h : Bri ψ α y r) {v w : ℝ} (hv : (v : ℂ) ∈ ball (y : ℂ) r) (hw : (w : ℂ) ∈ ball (y : ℂ) r) (hs : 0 < σ.sign * (w - v)) :
    0 < σ.sign * ((ψ w).re - (ψ v).re) := by
  cases σ <;> simp only [Side.sign] at hs ⊢
  · have := h.mono w v hw hv (by linarith); linarith
  · have := h.mono v w hv hw (by linarith); linarith

/-- The chart `ψ ∘ fA`. -/
theorem bri_loc (h : Bri ψ α y r) (hA : Plate fA θA) : Loc (ψ ∘ fA) (fun z => α (fA z) + θA z) (zone fA y r) := by
  have hm : MapsTo fA (zone fA y r ∩ H) (ball (y : ℂ) r ∩ H) := fun z hz => ⟨zone_up hz.1 (H_sub hz.2), hA.up hz.2⟩
  have hd : DifferentiableOn ℂ fA (zone fA y r ∩ H) := hA.hol.mono inter_subset_right
  refine ⟨h.diff.continuousOn.comp (hA.cont.mono inter_subset_right) fun z hz => zone_up hz.1 hz.2, h.diff.comp hd fun z hz => (hm hz).1,
    fun z hz w hw e => hA.inj hz.2 hw.2 (h.inj (hm hz).1 (hm hw).1 e), (h.lift.1.comp hd.continuousOn hm).add (hA.lift.1.mono inter_subset_right), fun z hz => ?_⟩
  have h1 : deriv (ψ ∘ fA) z = deriv ψ (fA z) * deriv fA z :=
    deriv_comp z (h.diff.differentiableAt (isOpen_ball.mem_nhds (hm hz).1)) (hA.hol.differentiableAt (isOpen_uh.mem_nhds hz.2))
  rw [h1]
  exact N47_2FinLaw.argMul (h.lift.2 _ (hm hz)) (hA.lift.2 z hz.2)

variable (h : Bri ψ α y r) (hA : Tip 0 σ T x fA θA) (hB : Tip 0 σ T' x' fB θB) (hx : (x : ℂ) ∈ ball (y : ℂ) r) (hxx : ψ x = x')
  (hT : ∀ z ∈ ball (y : ℂ) r, z ∈ Hbar → (z ∈ T ↔ ψ z ∈ T'))

include h hA hB hx hxx in
/-- The images of the free rays. -/
theorem bri_common {s : ℝ} (hs : 0 < s) (hU : ((σ.sign * s : ℝ) : ℂ) ∈ zone fA y r) : ∃ s' > 0, fB ((σ.sign * s' : ℝ) : ℂ) = ψ (fA ((σ.sign * s : ℝ) : ℂ)) := by
  have h1 := zone_up hU (real_mem _)
  have h2 := real_of (hA.im_ray (ray_of σ hs))
  rw [h2] at h1
  have h3 : 0 < σ.sign * ((ψ ((fA ((σ.sign * s : ℝ) : ℂ)).re : ℂ)).re - (ψ x).re) := h.side hx h1 (hA.pos_pos hs)
  obtain ⟨s', hs', he⟩ := hB.pos_surj h3
  have hσ : σ.sign ≠ 0 := by cases σ <;> simp [Side.sign]
  refine ⟨s', hs', ?_⟩
  rw [h2, h.real h1]
  refine Complex.ext ?_ ((hB.im_ray (ray_of σ hs')).trans (Complex.ofReal_im _).symm)
  have := mul_left_cancel₀ hσ he
  rw [hxx, Complex.ofReal_re] at this
  rw [Complex.ofReal_re]; linarith

include h hA hB hx hxx hT in
/-- **The first chart runs over the domain of the second chart.** -/
theorem bri_over : Over (ψ ∘ fA) fB (zone fA y r) := by
  have h0 : fA 0 ∈ ball (y : ℂ) r := by rw [hA.tip]; exact hx
  set U := zone fA y r with hU
  have hUo : IsOpen U := zone_open hA.plate
  have h0U : (0 : ℂ) ∈ U := zone_zero h0
  have hfU : ∀ {w : ℂ}, w ∈ U → fold w ∈ U := fun {w} hw => by
    rcases le_total 0 w.im with h | h
    · rwa [fold_of h]
    · rw [fold_neg h]; exact zone_symm hw
  have hfb : ∀ {w : ℂ}, w ∈ U → fA (fold w) ∈ ball (y : ℂ) r := fun hw => zone_sub hw
  set O : Set ℂ := {z | ∀ᶠ w in 𝓝 z, w.im ≠ 0 → ψ (fA (fold w)) ∈ fB '' H} with hO
  have hOo : IsOpen O := isOpen_setOfPred_eventually_nhds
  have hs : IsPreconnected (U ∩ Hbar) := by
    have : U ∩ Hbar = fold '' U := by
      ext z; constructor
      · exact fun h => ⟨z, h.1, fold_of h.2⟩
      · rintro ⟨w, hw, rfl⟩
        exact ⟨hfU hw, fold_mem w⟩
    rw [this]; exact isPreconnected_connectedComponentIn.image _ continuous_fold.continuousOn
  have hcl : closure O ∩ (U ∩ Hbar) ⊆ O := by
    rintro z ⟨h1, h2, h3⟩
    obtain ⟨ε, hε, hs⟩ := Metric.isOpen_iff.1 hUo z h2
    have hf : ∀ w ∈ ball z ε, fold w ∈ ball z ε := fun w hw => by
      have := fold_dist w z
      rw [fold_of h3] at this; exact this.trans_lt hw
    obtain ⟨v, hv1, hv2⟩ := mem_closure_iff.1 h1 _ isOpen_ball (mem_ball_self hε)
    obtain ⟨w, hw1, hw2, hw3⟩ : ∃ w, w ∈ ball z ε ∧ w.im ≠ 0 ∧ ψ (fA (fold w)) ∈ fB '' H := by
      have h4 : Dense {w : ℂ | w.im ≠ 0} := by
        have h5 : Dense ({0}ᶜ : Set ℝ) := dense_compl_singleton 0
        exact h5.preimage Complex.isOpenMap_im
      obtain ⟨w, hw, h6⟩ := mem_closure_iff_nhds.1 (h4 v) _ (inter_mem hv2 (isOpen_ball.mem_nhds hv1))
      exact ⟨w, hw.2, h6, hw.1 h6⟩
    have h4 : IsPreconnected ((ψ ∘ fA) '' (ball z ε ∩ H)) :=
      ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected.image _ ((bri_loc h hA.plate).cont.mono fun w hw => ⟨hs hw.1, H_sub hw.2⟩)
    have h5 : (ψ ∘ fA) '' (ball z ε ∩ H) ⊆ fB '' H := by
      refine hB.grab h4 ?_ ?_ ⟨_, mem_image_of_mem _ ⟨hf w hw1, fold_up hw2⟩, hw3⟩
      · rintro _ ⟨u, hu, rfl⟩; exact h.up _ (zone_up (hs hu.1) (H_sub hu.2)) (hA.plate.up hu.2)
      · rintro _ ⟨u, hu, rfl⟩ h6
        exact hA.disj u hu.2 ((hT _ (zone_up (hs hu.1) (H_sub hu.2)) (H_sub (hA.plate.up hu.2))).2 h6)
    filter_upwards [ball_mem_nhds z hε] with u hu hu'
    exact h5 (mem_image_of_mem _ ⟨hf u hu, fold_up hu'⟩)
  have hne : ((U ∩ Hbar) ∩ O).Nonempty := by
    obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 hUo 0 h0U
    have hs0 : 0 < δ / 2 := by positivity
    have hpU : ((σ.sign * (δ / 2) : ℝ) : ℂ) ∈ U := hb (by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_mul, show |σ.sign| = 1 by cases σ <;> simp [Side.sign],
        one_mul, abs_of_pos hs0]; linarith)
    obtain ⟨s', hs', he⟩ := bri_common h hA hB hx hxx hs0 hpU
    set p : ℝ := σ.sign * (δ / 2) with hp
    have hv : fA p = ((fA p).re : ℂ) := real_of (hA.im_ray (ray_of σ hs0))
    have hvb := zone_up hpU (real_mem p)
    rw [hv] at hvb
    have hvr := h.real hvb
    have hn : ((ψ ((fA p).re : ℂ)).re : ℂ) ∉ T' := fun h' => hA.free p (ray_of σ hs0) (by
      rw [hv]; exact (hT _ hvb (real_mem _)).2 (by rw [hvr]; exact h'))
    obtain ⟨ε, hε, h1⟩ := hB.half_disk (x := σ.sign * s') (w := (ψ ((fA p).re : ℂ)).re) (by rw [he, ← hvr, ← hv]) hn
    refine ⟨p, ⟨hpU, real_mem p⟩, ?_⟩
    have h2 : Tendsto (fun z => ψ (fA (fold z))) (𝓝 (p : ℂ)) (𝓝 ((ψ ((fA p).re : ℂ)).re : ℂ)) := by
      have h3 := (cont_fold hA.plate).tendsto (p : ℂ)
      rw [fold_real, hv] at h3
      rw [← hvr]
      exact ((h.diff.continuousOn.continuousAt (isOpen_ball.mem_nhds hvb)).tendsto).comp h3
    filter_upwards [h2.eventually (ball_mem_nhds _ hε), hUo.mem_nhds hpU] with w hw hwU hw'
    exact h1 ⟨hw, h.up _ (hfb hwU) (hA.plate.up (fold_up hw'))⟩
  have hsub := hs.subset_of_closure_inter_subset hOo hne hcl
  refine ⟨hUo, fun z hz => zone_symm hz, fun z hz h' => ?_, fun p hp h' => ?_⟩
  · have h1 : ∀ᶠ w in 𝓝 z, w.im ≠ 0 → ψ (fA (fold w)) ∈ fB '' H := hsub ⟨hz, H_sub h'⟩
    have h2 := h1.self_of_nhds (show (0 : ℝ) < z.im from h').ne'
    rwa [fold_of (H_sub h')] at h2
  · obtain ⟨u, hu, he⟩ := h'
    have hb := zone_up hp (real_mem p)
    have hbar := hA.plate.maps (real_mem p)
    have h1 : fA p ∈ H := h.up_iff hb hbar (by
      rw [show ψ (fA p) = fB u from he.symm]; exact hB.plate.up hu)
    have h2 : fA p ∉ T := fun h2 => hB.disj u hu (by rw [he]; exact (hT _ hb hbar).1 h2)
    have h3 : 0 < (fA p).im := h1
    rw [(hA.free_real h2).2.1] at h3
    exact lt_irrefl _ h3

end IGBlueprint.Lib.N72_8Fin

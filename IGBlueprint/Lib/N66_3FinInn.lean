import IGBlueprint.Lib.N66_3FinCir
import IGBlueprint.Lib.N66_3FinRng

/-!
# Node 66.3: the values of the mean between the edges of the past

`inner_lim`: let `G` be the inclusion of the half-plane of the path in the disk of the radial path, and let the word function of the chart of the
half-plane be the mean of the circular word at `G`, corrected by the angle of `G`. Then its values between the edges are `± λ`, up to one integer
multiple of the period `(K - 4) λ`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N66_3Fin

open IGBlueprint IGBlueprint.Lib

theorem inner_lim {K : ℝ} (hK : 0 < K) {w : Word} (hw : w.ordered) {u : ℂ} (hu : u ∈ H) {d : CircleWord} (ht : d.total = K - 6)
    (hne : Nonempty d.Idx) (hv : ∀ i, d.v i ∈ Ioo d.w (d.w + 2 * π)) {G : ℂ → ℂ} {β : ℂ → ℝ} {f : ℂ → ℝ} {k : ℤ} {L R W : ℝ}
    (hc : ContinuousOn G {z | 0 ≤ z.im}) (hd : DifferentiableOn ℂ G H) (hm : MapsTo G H D) (hβ : Lift H G β)
    (hf : ∀ y ∈ H, f y = d.harmonic K (w.diskConstant K u) (G y) - chi K * (β y + k * (2 * π)))
    (hC : ∀ y ∈ Ioo L R, G y ∈ circle) (hW : W ∈ Icc L R) (hWω : G W = cis d.w) (hn : ∀ i, ∀ y ∈ Ioo L R, G y ≠ cis (d.v i)) :
    ∃ n : ℤ, ∀ y ∈ Ioo L R, y ≠ W → Tendsto f (𝓝[H] (y : ℂ)) (𝓝 ((if y < W then -lam K else lam K) + n * ((K - 4) * lam K))) := by
  obtain ⟨θ, h1, h2, h3⟩ := arc_lift hc hd hm hβ hC
  obtain ⟨m, h4⟩ := arc_range (v := d.v) hc h1 h2 (fun y hy => (h3 y hy).1) hW hWω hv hn
  refine ⟨1 + m + k, fun y hy hyW => ?_⟩
  obtain ⟨g1, g2⟩ := h3 y hy
  have hG : Tendsto G (𝓝[H] (y : ℂ)) (𝓝 (cis (θ y - m * (2 * π)))) := by
    have e : cis (θ y - m * (2 * π)) = G y := by
      rw [g1, ← cis_turns (θ y) (-m)]; congr 1; push_cast; ring
    rw [e]
    exact (hc y (by simp)).mono_left (nhdsWithin_mono _ fun z hz => le_of_lt (show 0 < z.im from hz))
  have hcl := chi_lam hK
  have fin : ∀ s : Side, s.sign * (θ y - m * (2 * π) - d.w) ∈ Ioo 0 (2 * π) → (∀ i, d.v i ∈ Ioo (θ y - m * (2 * π)) (θ y - m * (2 * π) + 2 * π)) →
      Tendsto f (𝓝[H] (y : ℂ)) (𝓝 (s.sign * lam K + ((1 + m + k : ℤ) : ℝ) * ((K - 4) * lam K))) := fun s a1 a2 => by
    have b1 := (disk_lim hK hw hu ht s a1 a2).comp hG
    have b2 := b1.sub ((g2.add_const (k * (2 * π))).const_mul (chi K))
    have e : chi K * (θ y - m * (2 * π) - 3 * π / 2) + s.sign * lam K - chi K * (θ y + π / 2 + k * (2 * π)) =
        s.sign * lam K + ((1 + m + k : ℤ) : ℝ) * ((K - 4) * lam K) := by
      push_cast; linear_combination (-(1 + m + k : ℝ)) * hcl
    rw [e] at b2
    refine b2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz using (hf z hz).symm
  obtain ⟨p1, p2⟩ := h4 y hy
  have hp := Real.pi_pos
  obtain ⟨i⟩ := hne
  rcases lt_or_gt_of_ne hyW with h | h
  · obtain ⟨q1, q2⟩ := p1 h
    rw [if_pos h]
    have := fin .left ⟨by show 0 < (-1 : ℝ) * _; linarith, by show (-1 : ℝ) * _ < _; linarith [q2 i, (hv i).1]⟩
      fun j => ⟨by linarith [(hv j).1], by linarith [q2 j]⟩
    rwa [show Side.left.sign * lam K = -lam K by show (-1 : ℝ) * _ = _; ring] at this
  · obtain ⟨q1, q2⟩ := p2 h
    rw [if_neg (not_lt.2 h.le)]
    have := fin .right ⟨by show 0 < (1 : ℝ) * _; linarith, by show (1 : ℝ) * _ < _; linarith [q2 i, (hv i).2]⟩
      fun j => ⟨q2 j, by linarith [(hv j).2]⟩
    rwa [show Side.right.sign * lam K = lam K by show (1 : ℝ) * _ = _; ring] at this

end IGBlueprint.Lib.N66_3Fin

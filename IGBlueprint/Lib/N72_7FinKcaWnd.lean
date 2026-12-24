import IGBlueprint.Lib.N72_7FinKcaPic

/-!
# Node 72.7, `CarryP`: the sign of the turn

`wind_walk`: in the frame of the walk of the right side the bank turns by `+π` against the chart on the lap. `Fnr.wind_of` asks for a picture on the negative side of the root and a
turn `e` which tends to `0`. The outward coordinate is moved so that the foot is at `1`, and `e` is replaced by `e + 2π`: this gives `(a + 2π) - π`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_7Fin.Kca

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (T Good real_cl)
open IGBlueprint.Lib.N9_3Fin (Cht)
open IGBlueprint.Lib.N72_5Fin (SecantLift)
open IGBlueprint.Lib.N72_7Fin.Fot (oc)
open IGBlueprint.Lib.N72_7Fin.Fnr
open QuantumZipper (H)

variable {p : ConeProfile} {S : WalkTests} {x : DiskPair} {d : ConeCollision} {ψ : SphereMap} {e : ℂ → ℝ} {Q : ℝ}

theorem tr_cht (s : ℝ) : Cht (translate (s : ℂ)) := by
  have t := N47_2Fin.turn_translate s
  exact ⟨t.cont.continuousOn, t.inj.injOn, t.maps, (differentiable_id.add_const (s : ℂ)).differentiableOn⟩

/-- The picture with the outward coordinate moved by `s`. -/
def mvo (s : ℝ) (ψ : SphereMap) : SphereMap := ψ ∘ exchange ∘ translate (s : ℂ) ∘ exchange

theorem mvo_ex (s : ℝ) (y : Sph) : (mvo s ψ ∘ exchange) y = (ψ ∘ exchange) (translate (s : ℂ) y) := by
  show ψ (exchange (translate (s : ℂ) (exchange (exchange y)))) = _
  rw [N3_2.exchange_exchange]; rfl

theorem mvo_cht (s : ℝ) (h : Cht ψ) : Cht (mvo s ψ) := h.comp (N9_3Fin.cht_exchange.comp ((tr_cht s).comp N9_3Fin.cht_exchange))

theorem mvo_real (s : ℝ) {y : ℝ} (h1 : y ≠ 0) (h2 : -y⁻¹ + s ≠ 0) : mvo s ψ (realPt y) = ψ (realPt (-(-y⁻¹ + s)⁻¹)) := by
  show ψ (exchange (translate (s : ℂ) (exchange (pt (y : ℂ))))) = _
  rw [N33_1Fin.exchange_pt (by exact_mod_cast h1)]
  have h3 : translate (s : ℂ) (pt (-(y : ℂ)⁻¹)) = pt ((-y⁻¹ + s : ℝ) : ℂ) := by show pt (-(y : ℂ)⁻¹ + s) = _; push_cast; rfl
  rw [h3, N33_1Fin.exchange_pt (by exact_mod_cast h2)]
  congr 2; push_cast; rfl

theorem argOf_turn {θ : ℝ} {z : ℂ} (h : ArgOf θ z) : ArgOf (θ + 2 * π) z := by
  refine ⟨h.1, h.2.trans ?_⟩
  congr 1
  unfold cis
  push_cast
  rw [show ((θ : ℂ) + 2 * π) * Complex.I = θ * Complex.I + 2 * π * Complex.I by ring, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

theorem argOf_back {θ : ℝ} {z : ℂ} (h : ArgOf θ z) : ArgOf (θ - 2 * π) z := by
  refine ⟨h.1, h.2.trans ?_⟩
  congr 1
  unfold cis
  push_cast
  rw [show ((θ : ℂ) - 2 * π) * Complex.I = θ * Complex.I - 2 * π * Complex.I by ring, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]

/-- **The turn of the bank on the lap, in the frame of the walk.** -/
theorem wind_walk (hg : Good p x.1) (hs : shape p x (banks p x)) (hd : Cur p S x d) (hψ : Cht ψ) (hQ : 0 < Q) (hfoot : ψ (realPt Q) = realPt d.foot)
    (hline : ∃ ε > 0, ∀ y ∈ Icc (Q - ε) (Q + ε), ψ (realPt y) ∈ realPt '' Ioo (-1) 0) (hturn : Lift H (localCoord (ψ ∘ exchange)) e)
    (hflat : Tendsto e (𝓝[H] ((-Q⁻¹ : ℝ) : ℂ)) (𝓝 (-(2 * π)))) (x₀ : ℝ) :
    ∃ α, SecantLift (banks p x .right) α ∧ ∃ ρ > 0, ∃ A : ℂ × ℂ → ℝ, (∀ z ∈ H, A (z, z) = arF x.1.W (T p x.1) (localCoord (ψ ∘ exchange)) e (z + x₀)) ∧
      ContinuousOn A (Dl (-Q⁻¹ - x₀) ρ) ∧ (∀ z ∈ Dl (-Q⁻¹ - x₀) ρ, z.1 ≠ z.2 →
        ArgOf (A z) ((localCoord (oc d ψ ∘ translate (x₀ : ℂ)) z.2 - localCoord (oc d ψ ∘ translate (x₀ : ℂ)) z.1) / (z.2 - z.1))) ∧
      ∀ y₁ y₂ : ℝ, y₂ < y₁ → y₁ ≤ -Q⁻¹ - x₀ → -Q⁻¹ - x₀ - ρ < y₂ → ∀ t₁ ∈ Ioo (0 : ℝ) 1, ∀ t₂ ∈ Ioo (0 : ℝ) 1,
        (banks p x .right).run t₁ = (oc d ψ ∘ translate (x₀ : ℂ)) (realPt y₁) → (banks p x .right).run t₂ = (oc d ψ ∘ translate (x₀ : ℂ)) (realPt y₂) →
          α t₁ t₂ = A (y₁, y₂) + π := by
  set c := -Q⁻¹ with hc
  have hc0 : c < 0 := neg_lt_zero.2 (inv_pos.2 hQ)
  have hcQ : -c⁻¹ = Q := by rw [hc, inv_neg, neg_neg, inv_inv]
  set s := c - 1 with hs'
  have cφ := mvo_cht s hψ
  have e1 : (-(-1 : ℝ)⁻¹) = 1 := by norm_num
  have sH : ∀ {z : ℂ}, z ∈ H → z + (s : ℂ) ∈ H := fun hz => tr_H s hz
  have zc : ∀ z : ℂ, localCoord (mvo s ψ ∘ exchange) z = localCoord (ψ ∘ exchange) (z + s) := fun z => by
    show value ((mvo s ψ ∘ exchange) (pt z)) = _; rw [mvo_ex]; rfl
  have k1 : mvo s ψ (realPt (-1)) = realPt d.foot := by
    rw [mvo_real s (by norm_num) (by rw [e1, hs']; linarith [hc0.ne]), e1, show 1 + s = c by rw [hs']; ring, hcQ, hfoot]
  have k2 : ∃ ε > 0, ∀ y ∈ Icc (-1 - ε) (-1 + ε), mvo s ψ (realPt y) ∈ realPt '' Ioo (-1) 0 := by
    obtain ⟨ε, hε, h1⟩ := hline
    have c1 : ContinuousAt (fun y : ℝ => -y⁻¹ + s) (-1) := (continuousAt_inv₀ (by norm_num)).neg.add continuousAt_const
    have v1 : -(-1 : ℝ)⁻¹ + s = c := by rw [e1, hs']; ring
    have c2 : ContinuousAt (fun y : ℝ => -(-y⁻¹ + s)⁻¹) (-1) := (c1.inv₀ (show -(-1 : ℝ)⁻¹ + s ≠ 0 by rw [v1]; exact hc0.ne)).neg
    have q1 : ∀ᶠ y : ℝ in 𝓝 (-1), y ≠ 0 := isOpen_ne.mem_nhds (by norm_num)
    have q2 : ∀ᶠ y : ℝ in 𝓝 (-1), -y⁻¹ + s ≠ 0 := c1.eventually (isOpen_ne.mem_nhds (show -(-1 : ℝ)⁻¹ + s ≠ 0 by rw [v1]; exact hc0.ne))
    have q3 : ∀ᶠ y : ℝ in 𝓝 (-1), -(-y⁻¹ + s)⁻¹ ∈ Icc (Q - ε) (Q + ε) :=
      c2.eventually (Icc_mem_nhds (by dsimp only; rw [v1, hcQ]; linarith) (by dsimp only; rw [v1, hcQ]; linarith))
    obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1 (q1.and (q2.and q3))
    refine ⟨δ / 2, half_pos hδ, fun y hy => ?_⟩
    obtain ⟨g1, g2, g3⟩ := h2 (y := y) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2])
    rw [mvo_real s g1 g2]; exact h1 _ g3
  have k3 : Lift H (localCoord (mvo s ψ ∘ exchange)) (fun z => e (z + s) + 2 * π) := by
    refine ⟨(hturn.1.comp (by fun_prop) fun z hz => sH hz).add continuousOn_const, fun z hz => argOf_turn ?_⟩
    rw [show localCoord (mvo s ψ ∘ exchange) = fun z => localCoord (ψ ∘ exchange) (z + s) from funext zc, deriv_comp_add_const]
    exact hturn.2 _ (sH hz)
  have k4 : Tendsto (fun z : ℂ => e (z + s) + 2 * π) (𝓝[H] ((-(-1 : ℝ)⁻¹ : ℝ) : ℂ)) (𝓝 0) := by
    rw [e1]
    have h1 : Tendsto (fun z : ℂ => z + (s : ℂ)) (𝓝[H] ((1 : ℝ) : ℂ)) (𝓝[H] (c : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, by filter_upwards [self_mem_nhdsWithin] with z hz using sH hz⟩
      have h2 : Continuous fun z : ℂ => z + (s : ℂ) := by fun_prop
      have h3 := (h2.tendsto ((1 : ℝ) : ℂ)).mono_left (nhdsWithin_le_nhds (s := H))
      rwa [show ((1 : ℝ) : ℂ) + (s : ℂ) = (c : ℂ) by rw [hs']; push_cast; ring] at h3
    have h4 := (hflat.comp h1).add_const (2 * π)
    rwa [neg_add_cancel] at h4
  obtain ⟨α, hα, ρ, hρ, A, a1, ⟨a2, a3⟩, a4⟩ := wind_of (φ := mvo s ψ) (q := -1) (e := fun z => e (z + s) + 2 * π)
    (a := fun z => arF x.1.W (T p x.1) (localCoord (ψ ∘ exchange)) e (z + s) + 2 * π) hg hs hd (N14_1FinTrcFwd.cht_ext cφ) cφ.inj cφ.up.image_subset (by norm_num) k1 k2 k3 k4
    (fun z _ => by rw [zc z]; unfold arF; ring)
  rw [e1] at a2 a3 a4
  set r := x₀ - s with hr
  have er : c - x₀ + r = 1 := by rw [hr, hs']; ring
  have ec : ((c - x₀ : ℝ) : ℂ) + (r : ℂ) = ((1 : ℝ) : ℂ) := by rw [← er]; push_cast; ring
  have mp : ∀ y : ℂ, (oc d (mvo s ψ)) (pt (y + r)) = (oc d ψ ∘ translate (x₀ : ℂ)) (pt y) := fun y => by
    show d.embed ((mvo s ψ ∘ exchange) (pt (y + r))) = d.embed ((ψ ∘ exchange) (pt (y + x₀)))
    rw [mvo_ex]; show d.embed ((ψ ∘ exchange) (pt (y + r + s))) = _
    congr 3; rw [hr]; push_cast; ring
  have mb : ∀ z ∈ Bl (c - x₀) ρ, z + (r : ℂ) ∈ Bl 1 ρ := fun z hz => ⟨by
    show 0 ≤ (z + (r : ℂ)).im; rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact hz.1, by
      show ‖z + (r : ℂ) - ((1 : ℝ) : ℂ)‖ < ρ
      rw [← ec, add_sub_add_right_eq_sub]; exact hz.2⟩
  have md : ∀ z ∈ Dl (c - x₀) ρ, (z.1 + (r : ℂ), z.2 + (r : ℂ)) ∈ Dl 1 ρ := fun z hz => ⟨mb _ hz.1, mb _ hz.2.1, hz.2.2.imp (fun h1 h2 => h1 (add_right_cancel h2)) fun h1 => by
    show 0 < (z.1 + (r : ℂ)).im; rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact h1⟩
  refine ⟨α, hα, ρ, hρ, fun z => A (z.1 + r, z.2 + r) - 2 * π, fun z hz => ?_, ?_, fun z hz hne => ?_, fun y₁ y₂ h1 h2 h3 t₁ ht₁ t₂ ht₂ f1 f2 => ?_⟩
  · dsimp only
    rw [a1 _ (tr_H r hz), add_sub_cancel_right]
    congr 1; rw [hr]; push_cast; ring
  · exact (ContinuousOn.comp a2 (by fun_prop) md).sub continuousOn_const
  · have h1 := a3 _ (md z hz) (fun h2 => hne (add_right_cancel h2))
    have h2 := argOf_back h1
    have h4 : ∀ y : ℂ, localCoord (oc d (mvo s ψ)) (y + r) = localCoord (oc d ψ ∘ translate (x₀ : ℂ)) y := fun y => congrArg value (mp y)
    dsimp only at h2 ⊢
    rwa [h4, h4, add_sub_add_right_eq_sub] at h2
  · have m : ∀ y : ℝ, (oc d ψ ∘ translate (x₀ : ℂ)) (realPt y) = oc d (mvo s ψ) (realPt (y + r)) := fun y => by
      rw [show realPt (y + r) = pt ((y : ℂ) + r) by show pt _ = pt _; push_cast; rfl, mp]; rfl
    have h4 := a4 (y₁ + r) (y₂ + r) (by linarith) (by linarith) (by linarith) t₁ ht₁ t₂ ht₂ (f1.trans (m y₁)) (f2.trans (m y₂))
    rw [h4]; push_cast; ring

end IGBlueprint.Lib.N72_7Fin.Kca

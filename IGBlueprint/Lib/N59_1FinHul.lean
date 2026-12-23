import IGBlueprint.Lib.N59_1FinLeg
import IGBlueprint.Lib.N59_1FinOvr

/-!
# Node 59.1: the filled piece of a walk in the chart of a restart

`leg_fill`: the part of the path before a later time lies in a compact connected set without holes, symmetric, inside the zone of
the tip, which meets the real line only at the tip and on the free ray.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped ComplexConjugate

namespace IGBlueprint.Lib.N59_1Fin

open IGBlueprint.Lib.N27_4Fin (Plate)
open QuantumZipper (Hbar)

variable {A S c : Curve} {u t q r x y ρ τ : ℝ} {σ : Side} {f : ℂ → ℂ} {θ : ℂ → ℝ} {F : SphereMap} {φ : ℝ → ℝ}

theorem leg_fill (hA : A.Simple) (h0 : 0 ≤ u) (hq : q ≤ 1) (hf : Tip r σ (seen S A u) x f θ)
    (hc0 : c.start = pt 0) (hφ : Param A (fun s => F (c.run s)) φ u q) (hτ : τ ∈ Ico (0 : ℝ) 1)
    (hleg : ∀ s ∈ Icc 0 τ, φ s ∈ Icc u t ∧ ∃ z ∈ Hbar, c.run s = pt z ∧ f z ∈ ball (y : ℂ) ρ ∧ pt (f z) = A.run (φ s))
    (hS : ∀ z ∈ ball (y : ℂ) ρ, pt z ∉ S.trace) (hside : ∀ v : ℝ, (v : ℂ) ∈ ball (y : ℂ) ρ → 0 < σ.sign * (v - r)) :
    ∃ K : Set ℂ, IsCompact K ∧ IsPreconnected K ∧ (0 : ℂ) ∈ K ∧ IsPreconnected Kᶜ ∧ MapsTo conj K K ∧
      (∀ s ∈ Icc 0 τ, ∀ z, c.run s = pt z → z ∈ K) ∧ K ⊆ zone f y ρ ∧ ∀ v : ℝ, (v : ℂ) ∈ K → v = 0 ∨ v ∈ σ.ray := by
  have h01 : ∀ s ∈ Icc 0 τ, s ∈ Icc (0 : ℝ) 1 := fun s hs => ⟨hs.1, hs.2.trans hτ.2.le⟩
  have hI0 : (0 : ℝ) ∈ Icc 0 τ := ⟨le_rfl, hτ.1⟩
  set Y : Set ℂ := (fun s => value (c.run s)) '' Icc 0 τ with hY
  have memY : ∀ s ∈ Icc 0 τ, ∀ z, c.run s = pt z → z ∈ Y := fun s hs z hz => ⟨s, hs, by show value (c.run s) = z; rw [hz]; rfl⟩
  have ofY : ∀ z ∈ Y, ∃ s ∈ Icc 0 τ, c.run s = pt z ∧ z ∈ Hbar ∧ f z ∈ ball (y : ℂ) ρ ∧ pt (f z) = A.run (φ s) := by
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨-, z, hz, h1, h2, h3⟩ := hleg s hs
    have : value (c.run s) = z := by rw [h1]; rfl
    refine ⟨s, hs, ?_⟩
    rw [show (fun s => value (c.run s)) s = z from this]
    exact ⟨h1, hz, h2, h3⟩
  have hcont : ContinuousOn (fun s => value (c.run s)) (Icc 0 τ) := by
    intro s hs
    obtain ⟨-, z, -, h1, -⟩ := hleg s hs
    refine ContinuousAt.continuousWithinAt ?_
    refine ContinuousAt.comp (g := value) (by rw [h1]; exact N1_1.continuousAt_value z) (N17_2Window.continuous_run c).continuousAt
  have hYk : IsCompact Y := isCompact_Icc.image_of_continuousOn hcont
  have hYc : IsPreconnected Y := isPreconnected_Icc.image _ hcont
  have hY0 : (0 : ℂ) ∈ Y := memY 0 hI0 0 hc0
  have hYH : Y ⊆ Hbar := fun z hz => by obtain ⟨-, -, -, h, -⟩ := ofY z hz; exact h
  -- the greatest distance
  have hfY : ContinuousOn (fun z => ‖f z - y‖) Y := ((hf.plate.cont.mono hYH).sub continuousOn_const).norm
  obtain ⟨z₀, hz₀, hmax⟩ := hYk.exists_isMaxOn ⟨0, hY0⟩ hfY
  set ρ₁ := ‖f z₀ - y‖ with hρ₁
  have hρ : ρ₁ < ρ := by
    obtain ⟨-, -, -, -, h, -⟩ := ofY z₀ hz₀
    rwa [mem_ball, dist_eq_norm] at h
  have h1 : ∀ z ∈ Y, ‖f z - y‖ ≤ ρ₁ := fun z hz => hmax hz
  -- real points
  have hreal : ∀ v : ℝ, (v : ℂ) ∈ Y → v = 0 ∨ v ∈ σ.ray := by
    intro v hv
    obtain ⟨s, hs, h2, -, h3, h4⟩ := ofY _ hv
    rcases hs.1.eq_or_lt with e | e
    · left
      have h5 : c.run 0 = pt 0 := hc0
      rw [← e, h5] at h2
      exact Complex.ofReal_injective ((OnePoint.coe_injective h2).symm.trans Complex.ofReal_zero.symm)
    · right
      have h5 : u < φ s := by rw [← hφ.zero]; exact hφ.mono ⟨le_rfl, zero_le_one⟩ (h01 s hs) e
      have h6 : φ s ≤ 1 := by
        refine le_trans ?_ hq
        rw [← hφ.one]; exact hφ.mono.monotoneOn (h01 s hs) ⟨zero_le_one, le_rfl⟩ (h01 s hs).2
      have h7 : f v ∉ seen S A u := fun h => h5.ne' (not_seen hA h0 h5.le h6 h4 (hS _ h3) h)
      obtain ⟨h8, h9, h10⟩ := hf.free_real h7
      rcases side_cases σ h8 with h11 | ⟨s', h11, h12⟩
      · exact h11
      · exfalso
        have h13 := h10 s' h11
        rw [real_of h9] at h3
        have h14 := hside _ h3
        rw [h12] at h13; linarith
  -- the last real point
  set M : Set ℝ := {s | ((σ.sign * s : ℝ) : ℂ) ∈ Y} with hM
  have hMc : IsCompact M := by
    have hcl : IsClosed M := hYk.isClosed.preimage (by fun_prop : Continuous fun s : ℝ => ((σ.sign * s : ℝ) : ℂ))
    obtain ⟨R, hR⟩ := hYk.isBounded.exists_norm_le
    refine Metric.isCompact_of_isClosed_isBounded hcl ((isBounded_iff_forall_norm_le).2 ⟨R, fun s hs => ?_⟩)
    have := hR _ hs
    rwa [Complex.norm_real, norm_mul, show ‖σ.sign‖ = 1 by cases σ <;> simp [Side.sign], one_mul] at this
  obtain ⟨m, hm, hmm⟩ := hMc.exists_isGreatest ⟨0, by show ((σ.sign * 0 : ℝ) : ℂ) ∈ Y; simpa using hY0⟩
  have hm0 : 0 ≤ m := hmm (by show ((σ.sign * 0 : ℝ) : ℂ) ∈ Y; simpa using hY0)
  have hYr : ∀ v : ℝ, (v : ℂ) ∈ Y → σ.sign * v ∈ Icc 0 m := fun v hv => by
    refine ⟨?_, hmm (by show ((σ.sign * (σ.sign * v) : ℝ) : ℂ) ∈ Y; rwa [of_ray])⟩
    rcases hreal v hv with h | h
    · rw [h, mul_zero]
    · exact le_of_lt h
  have hposv : ∀ s : ℝ, 0 ≤ s → f ((σ.sign * s : ℝ) : ℂ) = ((x + σ.sign * pos σ f x s : ℝ) : ℂ) := by
    intro s hs
    have him : (f ((σ.sign * s : ℝ) : ℂ)).im = 0 := by
      rcases hs.eq_or_lt with e | e
      · rw [← e, mul_zero, Complex.ofReal_zero, hf.tip, Complex.ofReal_im]
      · exact hf.im_ray (ray_of σ e)
    rw [real_of him]
    congr 1
    unfold pos
    rw [of_ray]; ring
  have h2 : ∀ v : ℝ, σ.sign * v ∈ Icc 0 m → ‖f v - y‖ ≤ ρ₁ := by
    intro v hv
    set s := σ.sign * v with hs
    have hv' : v = σ.sign * s := (of_ray).symm
    rw [hv', hposv s hv.1, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have h3 := h1 _ hm
    rw [hposv m hm0, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h3
    have h4 := h1 _ hY0
    rw [hf.tip, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h4
    have h5 := hf.pos_mono le_rfl hv.1
    rw [hf.pos_zero] at h5
    have h6 := hf.pos_mono hv.1 hv.2
    rw [abs_le] at h3 h4 ⊢
    cases σ <;> simp only [Side.sign, neg_one_mul, one_mul] at * <;> constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]
  obtain ⟨K, k1, k2, k3, k4, k5, k6, k7, k8⟩ := exists_fill hf.plate.cont hf.plate.hol hYk hYc hY0 hYH (sign_sq σ) hm0 hYr h1 h2
  refine ⟨K, k1, k2, k3, k4, k5, fun s hs z hz => k6 (memY s hs z hz), ?_, fun v hv => ?_⟩
  · refine sub_zone k2 k3 fun z hz => ?_
    rw [mem_ball, dist_eq_norm]; exact (k7 z hz).trans_lt hρ
  · rcases (k8 v hv).1.eq_or_lt with e | e
    · left
      rcases mul_eq_zero.1 e.symm with h | h
      · cases σ <;> simp [Side.sign] at h
      · exact h
    · exact Or.inr e

end IGBlueprint.Lib.N59_1Fin

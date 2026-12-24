import IGBlueprint.Lib.N72_8FinRidMee
import IGBlueprint.Lib.N72_8FinRidStp
import IGBlueprint.Lib.N72_8FinRidAsm
import IGBlueprint.Lib.N72_8FinGoiAsm

/-!
# Node 72.8: `Goi.TwinStep` and `GoInner`

`twinStep`: two simple curves with a common past, which ride at its end on two strands of one field and one angle, go on together. `goInner`: the step of node 72.8 at an inner tip.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_8Fin.Rid

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N43_1Fin (tr)
open IGBlueprint.Lib.N59_1Fin (Ahead)

/-- **Two rides at the end of a common past go on together.** -/
theorem twinStep : Goi.TwinStep := by
  rintro k - C - hR hC θ W g A B - hB t ht t' ht' hp ⟨v, X, h₁, φ₁, a₁, s₁, ρ₁, ε₁, κ₁, r₁⟩ ⟨w, Y, h₂, φ₂, a₂, s₂, ρ₂, ε₂, κ₂, r₂⟩
  obtain ⟨Ψ, α, s₀, δ, μ, h, hμ, -, -, -, hφ⟩ := exists_link r₁ r₂ hB ht ht' hp
  obtain ⟨b, hb, q, q', c1, m1, z1, c2, m2, z2, hrun⟩ := h.next hR hC r₂.ready
  rw [hμ] at z2
  have hε₁ := r₁.eps
  have hε₂ := r₂.eps
  have h0 : (0 : ℝ) ∈ Icc 0 b := ⟨le_rfl, hb.le⟩
  -- a short piece on which both rides are defined
  have e1 : ∀ᶠ u in 𝓝[Icc 0 b] (0 : ℝ), q u < s₁ + ε₁ := (c1 0 h0).eventually (gt_mem_nhds (by rw [z1]; linarith))
  have e2 : ∀ᶠ u in 𝓝[Icc 0 b] (0 : ℝ), q' u < s₂ + ε₂ := (c2 0 h0).eventually (gt_mem_nhds (by rw [z2]; linarith))
  obtain ⟨d, hd, e3⟩ := Metric.mem_nhdsWithin_iff.1 (e1.and e2)
  set c := min b (d / 2) with hc
  have hc0 : 0 < c := lt_min hb (by positivity)
  have hsub : Icc 0 c ⊆ Icc 0 b := Icc_subset_Icc le_rfl (min_le_left _ _)
  have hin : ∀ u ∈ Icc 0 c, q u ∈ Icc (s₁ - ε₁) (s₁ + ε₁) ∧ q' u ∈ Icc (s₂ - ε₂) (s₂ + ε₂) := fun u hu => by
    obtain ⟨f1, f2⟩ := e3 ⟨by rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_nonneg hu.1]; linarith [hu.2, min_le_right b (d / 2)], hsub hu⟩
    have f3 := m1.monotoneOn h0 (hsub hu) hu.1
    have f4 := m2.monotoneOn h0 (hsub hu) hu.1
    rw [z1] at f3; rw [z2] at f4
    exact ⟨⟨by linarith, le_of_lt f1⟩, ⟨by linarith, le_of_lt f2⟩⟩
  have hc' : c ∈ Icc 0 c := ⟨hc0.le, le_rfl⟩
  have h0' : (0 : ℝ) ∈ Icc 0 c := ⟨le_rfl, hc0.le⟩
  have n1 : StrictMonoOn (fun u => κ₁ (q u)) (Icc 0 c) := r₁.mono.comp (m1.mono hsub) fun u hu => (hin u hu).1
  have n2 : StrictMonoOn (fun u => κ₂ (q' u)) (Icc 0 c) := r₂.mono.comp (m2.mono hsub) fun u hu => (hin u hu).2
  have p1 := N47_2Fin.part_of (d := A) (G := fun u => pt (φ₁ (tr X (q u)))) hc0.le (r₁.cont.comp (c1.mono hsub) fun u hu => (hin u hu).1) n1.monotoneOn
    fun u hu => (r₁.run _ (hin u hu).1).2
  have p2 := N47_2Fin.part_of (d := B) (G := fun u => pt (φ₁ (tr X (q u)))) hc0.le (r₂.cont.comp (c2.mono hsub) fun u hu => (hin u hu).2) n2.monotoneOn
    fun u hu => by
      obtain ⟨f1, f2⟩ := hrun u (hsub hu)
      refine (r₂.run _ (hin u hu).2).2.trans (congrArg pt ?_)
      show φ₂ (tr Y (q' u)) = _
      rw [f2, (hφ _ f1).2]
  have p3 : A.part (κ₁ (q 0)) (κ₁ (q c)) = B.part (κ₂ (q' 0)) (κ₂ (q' c)) := p1.trans p2.symm
  rw [z1, z2, r₁.at_, r₂.at_] at p3
  refine ⟨κ₁ (q c), ⟨?_, (r₁.mem (hin c hc').1).2.le⟩, κ₂ (q' c), ⟨?_, (r₂.mem (hin c hc').2).2.le⟩, p3⟩
  · have := n1 h0' hc' hc0
    dsimp only at this
    rwa [z1, r₁.at_] at this
  · have := n2 h0' hc' hc0
    dsimp only at this
    rwa [z2, r₂.at_] at this

/-- **`GoInner` of node 72.8.** -/
theorem goInner : GoInner := Goi.goInner_of rideStep twinStep

/-- **Two curves which ride at the end of a common past go on together**, in the form with the rides of the walk. -/
theorem goOfRid : GoOfRid := goOfRid_of twinStep

end IGBlueprint.Lib.N72_8Fin.Rid

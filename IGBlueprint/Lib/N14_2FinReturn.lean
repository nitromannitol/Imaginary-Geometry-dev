import IGBlueprint.Lib.N14_2FinLoop
import IGBlueprint.Lib.N15_3Good
import IGBlueprint.Lib.SphereTopology
import IGBlueprint.Lib.N3_2Star
import IGBlueprint.Lib.N19_2

/-! A curve read in a complementary chart of another curve does not return to its start, once the
other curve is accessible from infinity in the complement of the first on a dense set. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric
open scoped Real

namespace IGBlueprint.Lib.N14_2Fin

open IGBlueprint IGBlueprint.Lib.N3_2 IGBlueprint.Lib.N15_3P

local notation "I'" => unitInterval

/-- `p` is joined to points of arbitrarily large modulus off the trace of `A`, by finite
connected unions of rational disks. -/
def Far (A : Curve) (p : ℂ) : Prop :=
  ∀ n : ℕ, ∃ s : Finset (ℚ × ℚ × ℚ),
    (IsPreconnected (rUnion s) ∧ ∃ q ∈ rUnion s, (n : ℝ) < ‖q‖) ∧
    (∀ b ∈ s, Disjoint A.trace (pt '' rball b)) ∧ p ∈ rUnion s

/-- A loop in the trace has no net turn about such a point. -/
theorem far_flat {A : Curve} {p : ℂ} (h : Far A p) {c : ℝ → ℂ} (hc : ContinuousOn c (Icc 0 1))
    (h01 : c 0 = c 1) (hcA : ∀ t ∈ Icc (0 : ℝ) 1, pt (c t) ∈ A.trace) :
    (∀ t ∈ Icc (0 : ℝ) 1, c t ≠ p) ∧ Flat fun t => c t - p := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  obtain ⟨n, hn⟩ := exists_nat_gt M
  obtain ⟨s, ⟨hs, q, hq, hqn⟩, hsA, hp⟩ := h n
  have hoff (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : c t ∉ rUnion s := fun h => by
    obtain ⟨b, hb, hcb⟩ := mem_iUnion₂.1 h
    exact Set.disjoint_left.1 (hsA b hb) (hcA t ht) ⟨_, hcb, rfl⟩
  refine ⟨fun t ht h => hoff t ht (h ▸ hp), flat_connected hc h01 hs hoff hq hp ?_⟩
  exact flat_far hc h01 fun t ht => (hM t ht).trans_lt (hn.trans hqn)

/-- The times of a curve read in a chart. -/
theorem map_time {γ : Curve} {f : SphereMap} (hγ : γ.trace ⊆ closure half)
    (hf : ContinuousOn f (closure half)) (hne : f γ.start ≠ f γ.finish) :
    ∃ φ : I' → I', Monotone φ ∧ φ 0 = 0 ∧ φ 1 = 1 ∧ Function.Surjective φ ∧
      ∀ t : I', (γ.map f).run (φ t) = f (γ.run t) := by
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  set p := N17_2Chart.comp f γ.rep hf (fun u => hγ (N17_2Chart.rep_mem_trace γ u)) with hp
  have hpa (u : I') : p u = f (γ.run u) := by rw [N1_2.run_eq_rep]; rfl
  have hL : 0 < Curve.clock p 1 := by
    rcases (N4_3Rep.clock_nonneg p 1).lt_or_eq with h | h
    · exact h
    · exfalso
      apply hne
      have h01 := N4_3Rep.eq_of_clock_eq p (zero_le_one : (0 : I') ≤ 1)
        (by rw [N4_3Rep.clock_zero, ← h])
      rw [hpa, hpa] at h01
      simpa [Curve.start, Curve.finish] using h01
  have hm : γ.map f = Curve.ofRaw p := N17_2Chart.map_eq hK hγ hf
  refine ⟨N4_3Rep.Phi p, N4_3Rep.Phi_mono p, N4_3Rep.Phi_zero p hL, N4_3Rep.Phi_one p hL,
    N4_3Rep.Phi_surj p hL, fun t => ?_⟩
  rw [hm, N1_2.run_eq_rep, N1_1.rep_ofRaw hL, N4_3Rep.q_Phi, hpa]

theorem mem_half_iff {z : ℂ} : pt z ∈ half ↔ z ∈ H :=
  ⟨fun ⟨_, hw, h⟩ => OnePoint.coe_injective h ▸ hw, fun h => ⟨z, h, rfl⟩⟩

theorem pt_value_eq {x : Sph} (h : x ≠ pole) : pt (value x) = x := by
  induction x using OnePoint.rec with
  | infty => exact absurd rfl h
  | coe z => rfl

/-- The finite boundary values of a chart lie off its domain. -/
theorem boundary_notMem {f : SphereMap} {U : Region} (hU : pole ∉ U) (hf : Extended f half U)
    {x : ℝ} (hx : f (realPt x) ≠ pole) : f (realPt x) ∉ U := by
  intro hxU
  have hbij := hf.1.2.2.1
  have hfin (z : ℂ) (hz : z ∈ H) : f (pt z) ≠ pole := fun h =>
    hU (h ▸ hbij.mapsTo (mem_half_iff.2 hz))
  have hF : DifferentiableOn ℂ (localCoord f) H := fun z hz =>
    (hf.1.2.2.2.2 z (mem_half_iff.2 hz) (hfin z hz)).differentiableWithinAt
  have hi : InjOn (localCoord f) H := fun z hz w hw h => by
    have h' : f (pt z) = f (pt w) := by
      rw [← pt_value_eq (hfin z hz), ← pt_value_eq (hfin w hw)]
      exact congrArg pt h
    exact OnePoint.coe_injective (hbij.injOn (mem_half_iff.2 hz) (mem_half_iff.2 hw) h')
  obtain ⟨_, ⟨z, hz, rfl⟩, hzx⟩ := hbij.surjOn hxU
  have hzH : z ∈ H := hz
  have hz0 : (0 : ℝ) < z.im := hz
  let B : Set ℂ := ball z (z.im / 2)
  have hBH : B ⊆ H := fun w hw => by
    have h1 := (Complex.abs_im_le_norm (w - z)).trans_lt (by rwa [← dist_eq_norm])
    rw [sub_im, abs_lt] at h1
    show 0 < w.im
    linarith [h1.1]
  have hO : IsOpen (localCoord f '' B) :=
    QuantumZipper.CA.isOpen_image_of_injOn QuantumZipper.isOpen_H hF hi isOpen_ball hBH
  have hxcl : realPt x ∈ closure half := N1_1.pt_mem_cl (by simp)
  have hcx : ContinuousWithinAt (localCoord f) H (x : ℂ) := by
    have h1 : ContinuousWithinAt (fun z : ℂ => f (pt z)) H (x : ℂ) :=
      ContinuousWithinAt.comp (t := closure half) (f := pt) (hf.2 (pt (x : ℂ)) hxcl)
        OnePoint.continuous_coe.continuousWithinAt
        fun w hw => subset_closure (mem_half_iff.2 hw)
    exact ContinuousAt.comp_continuousWithinAt (g := value) (f := fun z : ℂ => f (pt z))
      (N4_5.continuousAt_value hx) h1
  have hval : localCoord f (x : ℂ) = localCoord f z := congrArg value hzx.symm
  have hmem : localCoord f '' B ∈ 𝓝 (localCoord f (x : ℂ)) := by
    rw [hval]
    exact hO.mem_nhds ⟨z, mem_ball_self (half_pos hz0), rfl⟩
  have hxH : (x : ℂ) ∈ closure H := by
    rw [show closure H = QuantumZipper.Hbar from by
      simp [IGBlueprint.H, QuantumZipper.H, QuantumZipper.Hbar]]
    show (0 : ℝ) ≤ (x : ℂ).im
    simp
  have : (𝓝[H] (x : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hxH
  have hev : ∀ᶠ w in 𝓝[H] (x : ℂ), localCoord f w ∈ localCoord f '' B ∧ w ∈ H ∧
      w ∈ ball (x : ℂ) (z.im / 2) :=
    (hcx.eventually hmem).and (eventually_mem_nhdsWithin.and
      (nhdsWithin_le_nhds (ball_mem_nhds _ (half_pos hz0))))
  obtain ⟨w, ⟨w', hw', he⟩, hwH, hwx⟩ := hev.exists
  have hww : w' = w := hi (hBH hw') hwH he
  subst hww
  have h1 := (Complex.abs_im_le_norm (w' - z)).trans_lt (by rwa [← dist_eq_norm])
  have h2 := (Complex.abs_im_le_norm (w' - x)).trans_lt (by rwa [← dist_eq_norm])
  rw [sub_im, abs_lt] at h1 h2
  rw [ofReal_im] at h2
  linarith [h1.1, h2.2]

end IGBlueprint.Lib.N14_2Fin

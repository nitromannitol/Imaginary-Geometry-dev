import IGBlueprint.Lib.N79_1FogDrv
import IGBlueprint.Lib.N34_2_Restart

/-!
# Node 79.1, second line: the pair of a marked path and a field is the disk kernel

`pair_law`: a pair of a path with marks and a field of the right law, whose conditional characters and projections at the times `m/(n+1)` are those of
the survivor mean, has the law `diskK`. Cards 26 and 27 of node 34.2 for a general word.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Fog

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N34_2

variable {q C : ℝ} {a : CircleWord}

/-- The tests of the field at the time `t`: orthogonal projections and conditional characters on the surviving disc. -/
def TestsAt (q C : ℝ) (a : CircleWord) (M : Measure DiskPair) (t : ℝ≥0) : Prop :=
  ProjectionTest M (readSigma M (fun x : DiskPair => x.1.record a t)) (fun x : DiskPair => x.2) 0 (fun x : DiskPair => x.1.dom t) ∧
    ∀ φ : DiskTest, ∀ᵐ x ∂M, tsupport φ ⊆ x.1.dom t →
      condExp (readSigma M (fun x : DiskPair => x.1.record a t)) M (fun y => cis (y.2 φ)) x =
        charGaussian (against (x.1.survivorMean a q 0 C t) φ) (greenCov (x.1.dom t) φ φ)

/-- A seed with the variance `q`, no radial part, and the constant `C`. -/
theorem exists_seed (hq : 0 < q) (C : ℝ) : ∃ p : Seed, p.q = q ∧ p.b = 0 ∧ p.C + p.P = C := by
  have hs : Real.sqrt q ≠ 0 := (Real.sqrt_pos.2 hq).ne'
  let P0 : ℝ := (⟨q, 0, 0⟩ : Seed).P
  let ρ : ℝ := (π * chi q / 2 + P0 - C) * (2 * Real.sqrt q) / π
  refine ⟨⟨q, ρ, 0⟩, rfl, rfl, ?_⟩
  change π * chi q / 2 - ρ * π / (2 * Real.sqrt q) + P0 = C
  have : ρ * π / (2 * Real.sqrt q) = π * chi q / 2 + P0 - C := by
    simp only [ρ]; field_simp
  rw [this]; ring

/-- The path of the pair has the radial law. -/
theorem marginal (hq : 0 < q) (ha : a.ordered) (M : Measure DiskPair) [IsProbabilityMeasure M] (hc : ∀ᵐ x ∂M, Marked x.1 a)
    (h19 : ∀ t : ℝ≥0, ∀ φ : DiskTest, ∀ᵐ x ∂M, tsupport φ ⊆ x.1.dom t →
      condExp (readSigma M (fun x : DiskPair => x.1.record a t)) M (fun y => cis (y.2 φ)) x =
        charGaussian (against (x.1.survivorMean a q 0 C t) φ) (greenCov (x.1.dom t) φ φ)) :
    M.map Prod.fst = radial q (0 / Real.sqrt q) a := by
  obtain ⟨F, hF, hB⟩ := noise hq M hc h19
  have hlaw : RadialLaw q (0 / Real.sqrt q) a (M.map Prod.fst) :=
    ⟨⟨DiskPair, inferInstance, M⟩, F, Prod.fst, drv q a,
      ⟨inferInstanceAs (IsProbabilityMeasure M), measurable_fst, hB, hF, hc.mono fun x hx => hx.solves hq⟩,
      measurable_fst.aemeasurable, rfl⟩
  exact N21_1Pair.radialLaw_unique hq hlaw
    (Classical.epsilon_spec (N21_1Pair.existsUnique_radialLaw_all hq ha).exists)

/-- **The pair is the disk kernel.** -/
theorem pair_law (hq : 0 < q) (ha : a.legal) (M : Measure DiskPair) [IsProbabilityMeasure M]
    (hsnd : M.map Prod.snd = gffLaw dWin (a.harmonic q C)) (hc : ∀ᵐ x ∂M, Marked x.1 a)
    (ht : ∀ m n : ℕ, TestsAt q C a M ((m : ℝ≥0) / (n + 1))) : M = diskK q 0 C a := by
  obtain ⟨p, rfl, hb, rfl⟩ := exists_seed hq C
  have hcont : ∀ᵐ x ∂M, Continuous x.1.W ∧ ∀ i, Continuous (x.1.V i) := hc.mono fun x hx => ⟨hx.1.1, hx.1.2.1⟩
  have hstop : ∀ τ : Radial → ℝ≥0, RecordStop (M.map Prod.fst) Radial.past τ →
      ProjectionTest M (readSigma M (fun x : DiskPair => x.1.record a (τ x.1))) (fun x : DiskPair => x.2) 0
          (fun x : DiskPair => x.1.dom (τ x.1)) ∧
        ∀ φ : DiskTest, ∀ᵐ x ∂M, tsupport φ ⊆ x.1.dom (τ x.1) →
          condExp (readSigma M (fun x : DiskPair => x.1.record a (τ x.1))) M (fun y => cis (y.2 φ)) x =
            charGaussian (against (x.1.survivorMean a p.q 0 (p.C + p.P) (τ x.1)) φ) (greenCov (x.1.dom (τ x.1)) φ φ) := by
    intro τ hτ
    have h := Stopping (p := p) a M hcont (by rw [hb]; exact ht) τ hτ
    rwa [hb] at h
  have h19 : ∀ t : ℝ≥0, ∀ φ : DiskTest, ∀ᵐ x ∂M, tsupport φ ⊆ x.1.dom t →
      condExp (readSigma M (fun x : DiskPair => x.1.record a t)) M (fun y => cis (y.2 φ)) x =
        charGaussian (against (x.1.survivorMean a p.q 0 (p.C + p.P) t) φ) (greenCov (x.1.dom t) φ φ) := fun t =>
    (hstop (fun _ => t) ⟨aemeasurable_const, fun s =>
      ⟨{_r | t ≤ s}, @MeasurableSet.const _ (observed (fun r : Radial => r.past s)) (t ≤ s), ae_of_all _ fun _ => Iff.rfl⟩⟩).2
  refine (n24_2 p.q 0 (p.C + p.P) a hq ha M ⟨inferInstance, ⟨marginal hq ha.1 M hc h19, hsnd⟩, hc.mono fun x hx => hx.2.1,
    fun τ hτ => ⟨?_, (hstop τ hτ).2⟩⟩).2
  have hz : LocallyIntegrableOn (0 : ℂ → ℝ) (points dWin) := locallyIntegrableOn_zero
  have e1 : ∀ {k : ℕ} (v : Fin k → DiskTest),
      coefficients (U := dWin) v (a.harmonic p.q (p.C + p.P)) = coefficients (U := dWin) v 0 := by
    intro k v
    funext g i
    have h0 : regular dWin (0 : ℂ → ℝ) (dirTest (v i)) = 0 := by
      rw [IGBlueprint.Lib.N25_2.regular_apply hz]
      simp
    unfold coefficients
    simp only [sub_apply, N21_1Pair.disk_regular_dirTest_zero, h0]
  have e2 : ∀ {k : ℕ} (v : Fin k → DiskTest),
      remainder (U := dWin) v (a.harmonic p.q (p.C + p.P)) = remainder (U := dWin) v 0 := by
    intro k v
    funext g
    unfold remainder
    rw [e1]
  intro k v hv u
  rw [e1, e2]
  exact (hstop τ hτ).1 k v hv u

end IGBlueprint.Lib.N79_1Fog

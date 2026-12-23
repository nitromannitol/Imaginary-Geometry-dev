import IGBlueprint.Lib.N80_1ZFre
import IGBlueprint.Lib.N80_1ZCpl
import IGBlueprint.Lib.N80_1ZOnc

/-! Taken over from the other group (`80.1/Root80Top.lean`, commit 2e96c945), texts and names unchanged. -/


set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped ENNReal Real

/-! # 80.1: the root with `Sep` and `Fresh` reduced

Open: `Grow`, the nesting of the lines of one field, the coupling with the radial run (in `n80_1_lines`:
`ref_follows` as `LinesFollow`). `Once` follows from these (`once_of_parts`). -/

namespace IGBlueprint.QSep80
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.QRoot80

theorem n80_1_reduced (p : PairParameters) (hp : p.good) (M : OuterObservation) (hM : M.good) (hm : M.matched p)
    (gr : Grow p M)
    (nest : ∀ I : AnnularCut, I.marked → I.separated → I.outer = M → ∀ᵐ h ∂I.gaussian p, ∀ A B,
      I.lineBefore p h false A → I.lineBefore p h false B → A.Prefix B ∨ B.Prefix A)
    (coup : ∀ I : AnnularCut, I.marked → I.separated → I.outer = M → ∀ x ∈ Ioo 0 I.modulus, RefCoupling p I x) :
    (∃ c s₀, 0 < c ∧ ∀ I : AnnularCut, I.marked → I.outer = M → s₀ ≤ I.modulus →
      let K := pt ⁻¹' I.fill
      let U := win (pt ⁻¹' M.region)
      |I.modulus+I.time-Real.log I.radius| ≤ c*Real.exp I.time ∧
      Metric.diam ((localCoord (InverseOn M.diskChart disc)) '' K) ≤ 8*Real.exp (-I.modulus) ∧
      ENNReal.ofReal I.modulus =
        sInf {v | ∃ ν : Measure ℂ, IsProbabilityMeasure ν ∧ ν Kᶜ = 0 ∧ v = greenEnergy U ν}) ∧
    (∀ (C : ℝ → AnnularCut) (a b : ℝ),
      (∀ t ∈ Icc a b, (C t).marked ∧ (C t).time = t ∧ (C t).outer = M) →
      (∀ t u, t ∈ Icc a b → u ∈ Icc a b → t < u → (C t).stub.StrictPrefix (C u).stub) →
      annClockLaw M C a b ∧
        ∀ E ⊆ Icc a b, volume E = 0 → volume ((fun t => (C t).modulus) '' E) = 0) ∧
    ∀ I : AnnularCut, I.marked → I.separated → I.outer = M →
      ∀ᵐ s ∂(volume.restrict (Ioo 0 I.modulus)),
        ∀ᵐ h ∂I.gaussian p,
          let J := I.unselectedGrowth p s h
          J.separated ∧ J.stub.finish ∉ I.fill ∧
            ∀ A, I.lineBefore p h false A → ((A.map (I.logPoint ∘ value)).times J.stub.finish).encard ≤ 1 := by
  have f := sep_fresh_of_coupling p hp M (IGBlueprint.QLines.gaussian_prob p) gr nest coup
  exact n80_1_root p hp M hM hm gr f.1 f.2 (IGBlueprint.QOnce.once_of_parts p hp M gr nest coup)

/-- `ref_follows`, for the cuts of 80.1: in the reference, the line built from the radial run is the line of the
field. -/
def LinesFollow (p : PairParameters) (M : OuterObservation) : Prop :=
  ∀ I : AnnularCut, I.marked → I.separated → I.outer = M → ∀ x ∈ Ioo 0 I.modulus, IGBlueprint.QLines.TipRead I →
    ∀ L : CircleWord → Measure DiskPair,
      IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (IGBlueprint.QLines.refC p) L →
      ∀ᵐ y ∂L (IGBlueprint.QLines.refWord p I), ∀ A : Curve, IGBlueprint.QLines.RefLine I x y.1 A → ∀ h : Fld I.window,
        restrictField (IGBlueprint.QLines.collar I (IGBlueprint.QLines.mid I x)) h
          = IGBlueprint.QLines.toCollar p I (IGBlueprint.QLines.mid I x) y.2 → I.follows p h false A

theorem n80_1_lines (p : PairParameters) (hp : p.good) (M : OuterObservation) (hM : M.good) (hm : M.matched p)
    (gr : Grow p M)
    (nest : ∀ I : AnnularCut, I.marked → I.separated → I.outer = M → ∀ᵐ h ∂I.gaussian p, ∀ A B,
      I.lineBefore p h false A → I.lineBefore p h false B → A.Prefix B ∨ B.Prefix A)
    (fol : LinesFollow p M) :
    (∃ c s₀, 0 < c ∧ ∀ I : AnnularCut, I.marked → I.outer = M → s₀ ≤ I.modulus →
      let K := pt ⁻¹' I.fill
      let U := win (pt ⁻¹' M.region)
      |I.modulus+I.time-Real.log I.radius| ≤ c*Real.exp I.time ∧
      Metric.diam ((localCoord (InverseOn M.diskChart disc)) '' K) ≤ 8*Real.exp (-I.modulus) ∧
      ENNReal.ofReal I.modulus =
        sInf {v | ∃ ν : Measure ℂ, IsProbabilityMeasure ν ∧ ν Kᶜ = 0 ∧ v = greenEnergy U ν}) ∧
    (∀ (C : ℝ → AnnularCut) (a b : ℝ),
      (∀ t ∈ Icc a b, (C t).marked ∧ (C t).time = t ∧ (C t).outer = M) →
      (∀ t u, t ∈ Icc a b → u ∈ Icc a b → t < u → (C t).stub.StrictPrefix (C u).stub) →
      annClockLaw M C a b ∧
        ∀ E ⊆ Icc a b, volume E = 0 → volume ((fun t => (C t).modulus) '' E) = 0) ∧
    ∀ I : AnnularCut, I.marked → I.separated → I.outer = M →
      ∀ᵐ s ∂(volume.restrict (Ioo 0 I.modulus)),
        ∀ᵐ h ∂I.gaussian p,
          let J := I.unselectedGrowth p s h
          J.separated ∧ J.stub.finish ∉ I.fill ∧
            ∀ A, I.lineBefore p h false A → ((A.map (I.logPoint ∘ value)).times J.stub.finish).encard ≤ 1 := by
  refine n80_1_reduced p hp M hM hm gr nest (fun I hI hs hO x hx => ?_)
  exact coupling_of p hp I hI hs x hx (fol I hI hs hO x hx)

end IGBlueprint.QSep80

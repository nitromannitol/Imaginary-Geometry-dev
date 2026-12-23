import IGBlueprint.Lib.N62_6FinDefsB
import IGBlueprint.Lib.N62_6FinTwo

/-!
# Node 62.6: the two steps of the right side, final form

* `Passes`: the probe from `v` runs to the landing point `x`, and until then it stays where the data are the constant of `x`.
* `WestStepX`: the arrival from the west; the held stages live on `HField × HField`, the second coordinate is an extension of the field at the western corner.
* `EastStepX`: the departure to the east; it does not mention the held stages of `WestStepX`.
* `CornerStep`: for lines with constant data, the lines from rational points near the left end of a pocket join the boundary of the pocket near this end. It is used for
  `EastStepX` and stands alone.

The compiled assembly is `Lib/N62_6FinAsmC.lean`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N62_6Fin

open IGBlueprint

/-- The probe from `v` runs to the landing point, near this point. -/
structure Passes (a : Arrival) (b v τ : ℝ) : Prop where
  lt : v < a.x
  simple : (probe a .right b v).Simple
  time : τ ∈ Ioo (0 : ℝ) 1
  lands : (probe a .right b v).run τ = realPt a.x
  near : ∃ R > 0, a.x - R < v ∧ Disjoint (closedBall a.x R) (a.b.changes : Set ℝ) ∧
    ∀ s ∈ Icc 0 τ, (probe a .right b v).run s ∈ pt '' closedBall (a.x : ℂ) R

/-- **The arrival from the west.** The probes `f` of the incoming stage are a function of the record. For almost every sample `h` one of the countably many
kernels `K i` works. -/
def WestStepX (k : ℝ) : Prop :=
  ∀ (d : Steps) (z : ℂ) (θ b : ℝ) (f : Curve × ℤ × ℝ → ℕ → ℝ), d.valid → z ∈ H → 0 < b → Measurable f →
    let a := fun h => (⟨k,θ,d,z,h⟩ : Arrival)
    ∃ (I : Type) (_ : Countable I) (K : I → Kernel HField HField) (D : I → ℚ → HField × HField → HeldStage),
      (∀ i, IsMarkovKernel (K i)) ∧ (∀ i v, heldLaw k (d.law ⊗ₘ K i) (D i v)) ∧
        ∀ᵐ h ∂d.law, (a h).regularHit → (a h).jumpLaw → -2 < low (a h) b → ∃ i, ∀ᵐ g ∂K i h,
          ∀ ε > 0, ∃ v : ℚ, (a h).x-ε < v ∧ ∃ E ρ t₀ t₁ τ, West (a h) b (f (a h).record) v (D i v (h,g)) E ρ t₀ t₁ τ ∧ Passes (a h) b v τ

/-- **The departure to the east.** -/
def EastStepX (k : ℝ) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (d : Steps) (z : ℂ) (θ b : ℝ) (h : Ω → HField) (B : Ω → HeldStage),
    let a := fun x => (⟨k,θ,d,z,h x⟩ : Arrival)
    IsProbabilityMeasure P → d.valid → z ∈ H → HasLawOn P h d.law → 0 < b → heldLaw k P B →
      ∀ᵐ x ∂P, (a x).regularHit → (a x).jumpLaw → -2 < low (a x) b →
        (B x).w.cum .right 0 = low (a x) b → (B x).w.cum .left 0 = b/lam k →
        ∀ r (G' : EndChart), G'.sector r .right (pt 0) → G'.pull k r (B x).h = restrictField (hCap r) (slitF (a x) b) →
          ∀ (v : ℚ) τ, Passes (a x) b v τ →
            ∃ τ' ∈ Ioo τ 1, ∃ u ∈ Ioo (0 : ℝ) 1, ((B x).X.path.part 0 u).trace ⊆ G'.f '' EndChart.base r ∧
              ContinuousOn ((a x).place .right ∘ G'.inv r) ((B x).X.path.part 0 u).trace ∧
              InjOn ((a x).place .right ∘ G'.inv r) ((B x).X.path.part 0 u).trace ∧
              ((B x).X.path.part 0 u).map ((a x).place .right ∘ G'.inv r) = (probe (a x) .right b v).part τ τ'

/-- **The left end of a pocket.** The data are the constant `c₀`, and `c` is the line from `v`, moved to the root `0`. For every bounded pocket `p` of `c` on the
right side, and near its entry `c.run p.first`, the line from some rational point `v'` in the base of `p` joins the arc of `p`. The arc may touch the real line left of
the root. -/
def CornerStep (k : ℝ) : Prop :=
  ∀ c₀ φ : ℝ, |c₀+φ*chi k| < lam k → ∀ v : ℚ, ∀ᵐ h ∂(two c₀ c₀).law,
    let c := chd (two c₀ c₀) k v φ h
    ∀ p : Pocket, p.ofChord c → p.side = .right → p.last < 1 → ∀ U ∈ 𝓝 (c.run p.first),
      ∃ v' : ℚ, realPt (v'-v) ∈ p.base ∧ let D := ((two c₀ c₀).line k v' φ h).map (translate (-((v : ℝ) : ℂ)))
        ∃ r ∈ Ioo p.first p.last, ∃ t ∈ Ioo (0 : ℝ) 1, D.run t = c.run r ∧ c.run '' Icc p.first r ⊆ U ∧ D.run '' Icc 0 t ⊆ U

end IGBlueprint.Lib.N62_6Fin

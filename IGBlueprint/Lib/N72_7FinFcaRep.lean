import IGBlueprint.Lib.N72_7FinFotAsm

/-!
# Node 72.7, `CarryStep`: the missing hypothesis, and the assembly with it

`CarryStep` asks for every field `g`. The bare path `bp K g` is a chosen version, known only almost surely, so for a given `g` it need not stay in the closed half-plane.
There the chart `φ` of `Near` is not controlled, and `map_junk` shows that the clause `Near.path` then says nothing about the path. `CarryStepH` is the text with the one
hypothesis `(bp p.K g).trace ⊆ closure half`. `footStep_of_partsH`: `FootStep` follows from it in the same way, since `NearStep` gives the field in any given full set.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin.Fca

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N72_7Fin.Fot
open IGBlueprint.Lib.N72_3Fin (Fit T)
open IGBlueprint.Lib.N72_5Fin (WalkTests Full)

/-- If the image of the run is not continuous, the image curve is one fixed curve, whatever `c` and `φ` are. -/
theorem map_junk {c : Curve} {φ : SphereMap} (h : ¬ ContinuousOn (φ ∘ c.run) unitInterval) :
    c.map φ = Curve.ofRaw (Classical.epsilon fun _ : RawCurve => False) := by
  unfold Curve.map Curve.ofFun
  congr 2
  funext p
  refine propext ⟨fun hp => h ?_, False.elim⟩
  rw [continuousOn_iff_continuous_domRestrict]
  exact p.continuous.congr hp

/-- `CarryStep` with the hypothesis that the bare path stays in the closed half-plane. -/
def CarryStepH : Prop := ∀ p (S : WalkTests) (x : DiskPair) (d : ConeCollision), Fit p → N72_3Fin.Good p x.1 → shape p x (banks p x) → Cur p S x d →
  ∀ (g : HField) (φ : SphereMap) (a : ℂ → ℝ) (V : Window) (O : Region) (q v₀ v₁ σ₀ σ₁ : ℝ), (bp p.K g).trace ⊆ closure half → Near p x d g φ a V O q v₀ v₁ σ₀ σ₁ →
    (∀ A, Outer (bp p.K g) q v₁ A → Walked p.K S g q A) →
      ∀ t ∈ Ioo (0 : ℝ) 1, (banks p x .right).run t = d.embed (realPt d.foot) → Visit p S x .right (banks p x .right) t

/-- **The passage through the foot, with `CarryStepH` for `CarryStep`.** -/
theorem footStep_of_partsH (h1 : TurnStep) (h2 : SideStep) (h3 : NearStep) (h4 : CarryStepH) : FootStep := fun p hp S hS => by
  have hK : 4 < p.K := hp.1.1
  have hG : ∀ᵐ g ∂(Word.bare).field p.K, (∀ q v₀ v₁ : ℝ, Extreme (bp p.K g) q v₀ v₁ → ∀ A, Outer (bp p.K g) q v₁ A → Walked p.K S g q A) ∧
      (bp p.K g).trace ⊆ closure half := by
    filter_upwards [walked_ae h1 h2 hK hS, N49_3Fin.graph_side (by linarith : (0 : ℝ) < p.K) bare_ok] with g a1 a2 using ⟨a1, a2.2.2⟩
  filter_upwards [h3 p hp _ hG S hS, N72_3Fin.pairStep p hp _ (N72_3Fin.ae_good N72_3Fin.used72 hp)] with x hx hg hf hs d hd t ht e
  obtain ⟨g, hG, φ, a, V, O, q, v₀, v₁, σ₀, σ₁, hN⟩ := hx hf hs d hd
  exact h4 p S x d hp (hg hf) hs hd g φ a V O q v₀ v₁ σ₀ σ₁ hG.2 hN (hG.1 q v₀ v₁ hN.extr) t ht e

end IGBlueprint.Lib.N72_7Fin.Fca

import IGBlueprint.Lib.N72_8FinTsnDefs

/-!
# Node 72.8, `TurnPlane`: its two parts (U8HO)

* `LapStep`: the stage which stands on the right of the lap `X₁` stands also on the right of the path `XL` of a partner, seen in a tube chart; the word of the partner has no mark on the
  right, and the turned path `XR` of the partner is a sample of a full set which was given before.
* `SideStep`: the base ahead of the stage, seen in the one pocket on the right of `XL`, in the pocket sample of `XR`.
The assembly is in `N72_8FinTtl`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Ttl

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N72_8Fin
open IGBlueprint.Lib.N62_4 (openingWord)
open IGBlueprint.Lib.N72_8Fin.Tsn

/-- The text of `turnSet` for given paths: `XL` is the path of `h`, `XR` the path of `h - d`. -/
def Turned (E : Set StS) (k d : ℝ) (w : Word) (h : HField) (XL XR : Stage) : Prop :=
  (w, (XL, h)) ∈ E ∧ (Tsn.low k d w, (XR, shift h (-d))) ∈ E ∧ XL.path.Simple ∧ halfChord XL.path ∧ XR.path.Simple ∧ halfChord XR.path ∧
  ∀ P : Pocket, P.ofChord XL.path → P.side = .right → ∃ P' : Pocket, P'.ofChord XL.path ∧ P'.side = .right ∧ P'.dom = P.dom ∧ P'.follows XR.path ∧
    ∃ (v : Word) (XP : Stage), P'.readsWord (Tsn.low k d w) v (d / lam k - 2) ∧ v.ready ∧ XP.path = P'.branch XR.path ∧ (v, (XP, P'.inPocket k (shift h (-d)))) ∈ E

theorem mem_turnSet {E : Set StS} {k d : ℝ} {w : Word} {h : HField} : h ∈ turnSet E k d w ↔ ∃ XL XR, Turned E k d w h XL XR := Iff.rfl

/-- The word has no mark on the right, and the height `λ` there. -/
def Clean (k : ℝ) (v : Word) : Prop := ∀ y > 0, y ∉ v.marks ∧ v.heights k y = lam k

/-- **The partner of the lap**: `CapSlit` for `(w₁, X₁, h)` gives, through a tube chart, `CapSlit` for a partner `(v, XL, h')` with a clean word, whose turned path is in `E₁`. The new
chart `Γ₁` of the stage satisfies `Γ = ψ ∘ Γ₁` on a smaller half disc, and its real points are in the good part of the tube. -/
def LapStep : Prop := TurnLaw → TubePartner → LocalGo → TubeExists → ∀ k, flowing k → ∀ E₁, FullS k E₁ → ∀ ℋ 𝒟 : Set ℝ, ℋ.Countable → 𝒟.Countable →
  ∃ E, FullS k E ∧ ∀ w₁ X₁ h, (w₁, (X₁, h)) ∈ E → ∀ w Y g, ∀ d ∈ 𝒟, 0 < d → d < 2 * lam k →
    ∀ Γ a r q T₁ t t₁ y₀ ν, CapSlit k d ℋ w₁ X₁ h w Y g Γ a r q T₁ t t₁ y₀ ν →
      ∃ τ : Tsn.Tube, τ.Good ∧ ∃ v XL XR h', v.legal ∧ (Tsn.low k d v).legal ∧ Clean k v ∧ Turned E₁ k d v h' XL XR ∧
        restrictField τ.V h' = coordField τ.V τ.ψ τ.β (chi k) h ∧
        ∃ Γ₁ a₁ R T₂ ν₁, R ≤ r ∧ CapSlit k d ℋ v XL h' w Y g Γ₁ a₁ R q T₂ t t₁ y₀ ν₁ ∧
          (∀ z : ℂ, 0 ≤ z.im → ‖z‖ < R → 0 ≤ (Γ₁ z).im ∧ τ.ψ (Γ₁ z) = Γ z ∧
            ∀ y : ℝ, Γ₁ z = y → y ∈ τ.J ∧ ∃ r' > 0, H ∩ ball (y : ℂ) r' ⊆ points τ.V)

/-- A change of clock on `[0, 1)`. -/
structure Tick (c : ℝ → ℝ) : Prop where
  cont : ContinuousOn c (Ico 0 1)
  mono : StrictMonoOn c (Ico 0 1)
  maps : MapsTo c (Ico 0 1) (Ico 0 1)
  zero : c 0 = 0

/-- **The base ahead, seen from the right side of the lap.** The word of the lap is clean, so there is one pocket on its right, and the turned path `XR` is there the path of a sample
`(vP, XP, gP)`. Near the base ahead (up to the radius `R`), and near the root, the stage and this sample stand in a common chart `Φ` as in `Match`; `XP` is `XR` in the clock `c`. The points
of the base ahead which are not in `J` are marks of one of the words; they are not visited. -/
def SideStep : Prop := ∀ k, flowing k → ∀ E₀, FullS k E₀ → ∃ E₁, FullS k E₁ ∧ E₁ ⊆ E₀ ∧ ∀ d, 0 < d → d < 2 * lam k →
  ∀ v XL XR h', v.legal → (Tsn.low k d v).legal → Clean k v → Turned E₁ k d v h' XL XR → ∀ w Y g, (w, (Y, g)) ∈ E₁ →
    ∀ ℋ Γ a r q T₁ t t₁ y₀ ν, CapSlit k d ℋ v XL h' w Y g Γ a r q T₁ t t₁ y₀ ν → ∀ R ∈ Ioo 0 r,
      ∃ vP XP gP, (vP, (XP, gP)) ∈ E₀ ∧ openingWord w = openingWord vP ∧ ∃ Φ b W J, Match k w vP g gP Φ b W J ∧ (0 : ℝ) ∈ J ∧ Φ 0 = 0 ∧
        W ⊆ halfDisk r ∧ J ⊆ Ioo (-r) r ∧
        (∀ x ∈ Ioo (-R) 0, x ∈ J ∨ (∀ u ∈ Ioo (0 : ℝ) 1, Y.path.run u ≠ realPt x) ∨ ∀ u ∈ Ioo (0 : ℝ) 1, XR.path.run u ≠ pt (Γ x)) ∧
        ∃ c c' : ℝ → ℝ, Tick c ∧ Tick c' ∧ (∀ s ∈ Ico (0 : ℝ) 1, c (c' s) = s ∧ c' (c s) = s) ∧
          ∀ s ∈ Ico (0 : ℝ) 1, ∀ z ∈ W ∪ Complex.ofReal '' J, XP.path.run s = pt (Φ z) ↔ XR.path.run (c s) = pt (Γ z)

end IGBlueprint.Lib.N72_8Fin.Ttl

import IGBlueprint.Targets
import IGBlueprint.S23

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
def areaLength (U : Window) := (volume (points U)).toReal

def areaClock (U : Window) (c : Curve) (a : ℝ → Sph) :=
  let T := areaLength U
  Continuous a ∧ (∀ t ≤ 0, a t = c.start) ∧ (∀ t ≥ T, a t = c.finish) ∧
  Curve.ofFun (fun u => a (T*u)) = c ∧
  ∀ s t, 0 ≤ s → s ≤ t → t ≤ T →
    volume (points U ∩ pt ⁻¹' (a '' Icc s t)) = ENNReal.ofReal (t-s)

def areaPath (U : Window) (c : Curve) := Classical.epsilon (areaClock U c)

def Curve.fillsByArea (c : Curve) (U : Window) :=
  c.trace = closure (onSphere U) ∧ (∃! a, areaClock U c a) ∧
    volume (points U ∩ pt ⁻¹' c.multiple) = 0

def Curve.noHoles (c : Curve) :=
  ∀ s ∈ Ico (0 : ℝ) 1, IsConnected (half \ (c.part 0 s).trace)

def fieldIn (U : Window) (f : SphereMap) (a : ℂ → ℝ) (K : ℝ) (h : HField) :=
  coordField U (localCoord (InverseOn f half)) a (chi K) h

def mutualChord (P : Measure (Curve × HField)) (K : ℝ) (f : SphereMap) (U : Window) :=
  let Y := fun x : Curve × HField => x.1.map f
  Recovers P Prod.snd Y ∧ Recovers P Y Prod.snd ∧
  ∀ a, Lift (points U) (localCoord (InverseOn f half)) a →
    let H₀ := fun x : Curve × HField => fieldIn U f a K x.2
    Recovers P Y H₀ ∧ Recovers P H₀ Y

def filledTargets (K : ℝ) (w : Word) :=
  let P := paired K w
  FieldGraph K w (graphPath K w) ∧
  (∀ᵐ x ∂P, x.1.noHoles ∧ x.1.times pole = {1}) ∧
  (∀ e : ℝ, e ≠ 0 →
    (w.retarget K e).legal ∧
    HasLawOn P (fun x => ((x.1.through {realPt e}).map (targetMap (-e)),
      targetField K e x.2)) (paired K (w.retarget K e)) ∧
    ∀ᵐ x ∂P, x.1.through {realPt e} = boundaryTarget K w e x.2) ∧
  ∀ u ∈ H, interiorGraph K w u ∧
    ∀ᵐ x ∂P, x.1.through {pt u} = interiorTarget K w u x.2

/-- 33.1. All targets in the original half-plane chart. Compose
with f to read the physical projection. The area excludes the whole
boundary, even for a positive-area Jordan curve. -/
theorem n33_1 (K : ℝ) (w : Word) (hK : 8 ≤ K) (hw : w.filling K)
    (U : Window) (x y : Sph) (f : SphereMap) (hb : Bornology.IsBounded (points U))
    (hf : StripChart f (onSphere U) x y) :
    filledTargets K w ∧ mutualChord (paired K w) K f U ∧
    AEMeasurable (areaPath U) (chordIn f K w) ∧
    (∀ᵐ c ∂chordIn f K w, c.fillsByArea U ∧
      (w.nonneg → ∀ t, areaPath U c.rev t = areaPath U c (areaLength U-t))) ∧
    (w.nonneg → HasLawOn (chordIn f K w)
      (fun c t => areaPath U c (areaLength U-t))
      ((chordIn (f ∘ exchange) K (w.complement K)).map (areaPath U))) := by
  sorry

end IGBlueprint

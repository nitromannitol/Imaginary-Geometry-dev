import IGBlueprint.S31Inverse
import IGBlueprint.S34Projection
import IGBlueprint.Lib.N35_2FusionGiven
import IGBlueprint.Lib.N35_2ClusterConvergence

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- 35.1. One fixed angle. The constant is prescribed and h
itself is recovered, with its height fixed. -/
theorem n35_1 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (a : ℂ) (R m θ : ℝ)
    (hr : 0 < R) (z : ℕ → ℂ) (h : Ω → Fld (win {v | R < ‖v-a‖}))
    (γ : Ω → ℕ → Ray) (hd : denseRays P (fun _ => m) 2 θ z h γ) :
    Recovers P (fun x => geometries (win {v | R < ‖v-a‖}) z (γ x)) h := by
  sorry

namespace Radial

def fullFusion (r : Radial) (a : CircleWord) (t : ℝ≥0) :=
  ∀ i : a.Idx, r.gap a i t = 0

def fuseTime (r : Radial) (a : CircleWord) := sInf {t | r.fullFusion a t}

def fuses (r : Radial) (a : CircleWord) :=
  IsLeast {t | r.fullFusion a t} (r.fuseTime a)

/-- If the initial list is empty the comparison adds a geometric
zero mark. Otherwise all labels have identical translated paths. -/
def fusedPath (r : Radial) (a : CircleWord) (f : Radial) :=
  let Y := r.rest (r.fuseTime a)
  r.fuses a ∧ Y.W = f.W ∧ Y.life = f.life ∧
    ∀ i : a.Idx, ∀ t, Y.V i.val t + a.offset i = f.V 0 t

end Radial

def CircleWord.fusedConstant (a : CircleWord) (K C : ℝ) :=
  C + (∑ i, a.ρ i * a.offset i)/(2*Real.sqrt K)

def lastFusion (K b C : ℝ) (a : CircleWord) :=
  let T := fun r : Radial => r.fuseTime a
  let P := diskK K b C a
  RecordStop (P.map Prod.fst) Radial.past T ∧
  ∃ F : Radial → Radial,
    AEMeasurable F (P.map Prod.fst) ∧ (∀ᵐ x ∂P, x.1.fusedPath a (F x.1)) ∧
    Given P (fun x => x.1.record a (T x.1)) (fun x =>
        (F x.1,x.1.rechart (a.strength K) (chi K) b (T x.1) x.2))
      (fun z => diskK K b (a.fusedConstant K C) (.one z.2.2.w z.2.2.w a.total))

/-- 35.2. b is arbitrary. The angular drift is √K b. -/
theorem n35_2 (K b C : ℝ) (a : CircleWord) (hK : 0 < K)
    (ha : a.legal) (hc : -2 < a.total) :
    (∀ᵐ r ∂radial K (b/Real.sqrt K) a,
      r.life = ⊤ ∧ r.valid ∧ Tendsto r.tip atTop (𝓝 0)) ∧
    (a.total < K/2-2 → lastFusion K b C a) := by
  refine ⟨?_, fun hsub => ⟨
    (IGBlueprint.Lib.N35_2.diskK_fusion_given (b := b) (C := C) hK ha hc hsub).1,
    IGBlueprint.Lib.N35_2.diskK_normalized_fusion_given (b := b) (C := C) hK ha hc hsub⟩⟩
  filter_upwards [IGBlueprint.Lib.N35_2.legal_radial_global (μ := b/Real.sqrt K) hK ha,
    IGBlueprint.Lib.N35_2.ae_allword_tip_convergence (μ := b/Real.sqrt K) hK ha hc] with r hr ht
  exact ⟨hr.1, hr.2, ht⟩

end IGBlueprint

import IGBlueprint.Lib.N76_1IndexProcess
import IGBlueprint.Lib.N76_1ZeroWidth

/-! Countably many cofinal analytic classes give one common event for
all chart scales. Raw zero-width values are identified canonically and
hence agree across classes. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric LQGMetric
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N76_1CommonReadings

open N76_1CircleIndex N76_1IndexProcess N76_1ZeroWidth

abbrev Parameters := Fin 5→ℕ

def extensionRadius (p : Parameters) : ℝ≥0 := 1+((p 0:ℝ≥0)+1)⁻¹
def imageBound (p : Parameters) : ℕ := p 1+1
def bufferWidth (p : Parameters) : ℝ := ((p 2:ℝ)+1)⁻¹
def comparisonFactor (p : Parameters) : ℝ := (p 3:ℝ)+4
def chordBound (p : Parameters) : ℝ := (2*comparisonFactor p*((p 4:ℝ)+1))⁻¹

def analyticClass (U : Window) (p : Parameters) (n : ℕ) :=
  good U (extensionRadius p) (imageBound p) (bufferWidth p) (chordBound p) n

/-- A countable simultaneous certificate, with constants allowed to
depend on each analytic analyticClass but uniform across all its dyadic scales. -/
def Common (U : Window) (g : Fld U) : Prop :=
  ∀ p : Parameters,∃ M : ℝ,0<M ∧ ∀ n : ℕ,
    ∃ G : closure (analyticClass U p n)→ℝ,UniformContinuous G ∧
      (∀ x : analyticClass U p n,G ⟨x.val,subset_closure x.property⟩=g (test (by unfold bufferWidth;positivity) x)) ∧
      (∀ x y,dist x y≤(comparisonFactor p-2)*(1/2:ℝ)^(2*n)→
        dist (G x) (G y)≤2*(M*(15/16:ℝ)^n/(1-15/16))+M*(15/16:ℝ)^n)

/-- All the cofinal classes are simultaneously good for the actual
bounded-domain sample. -/
theorem ae_common {U : Window} (hU : ZBAdmissible U) : ∀ᵐ g∂gffLaw U (fun _=>0),Common U g := by
  have h (p : Parameters) := ae_index_readings (R:=extensionRadius p) hU
    (by unfold extensionRadius;push_cast;positivity : 1<(extensionRadius p:ℝ)) (imageBound p)
    (a:=bufferWidth p) (m:=chordBound p) (K:=comparisonFactor p)
    (by unfold bufferWidth;positivity)
    (by
      unfold bufferWidth imageBound
      push_cast
      have h1 : 1≤(p 2:ℝ)+1 := by positivity
      have h2 : ((p 2:ℝ)+1)⁻¹≤1 := inv_le_one_of_one_le₀ h1
      exact h2.trans (by positivity))
    (by unfold chordBound comparisonFactor;positivity)
    (by unfold comparisonFactor;positivity)
    (by
      unfold chordBound
      have hK : 0<comparisonFactor p := by unfold comparisonFactor;positivity
      have h1 : 1≤(p 4:ℝ)+1 := by positivity
      rw [mul_inv_le_iff₀ (by positivity : 0<2*comparisonFactor p*((p 4:ℝ)+1))]
      simpa using mul_le_mul_of_nonneg_left h1 (show 0≤2*comparisonFactor p by positivity))
  exact ae_all_iff.2 h

/-- Coherent canonical zero-width comparisons for every pair of curves
in the same analyticClass at the required shrinking scale. -/
theorem common_raw_modulus {U : Window} {g : Fld U} (hg : Common U g) (p : Parameters) :
    ∃ M : ℝ,0<M ∧ ∀ n : ℕ,∀ c d : CurveIndex,∀ s t : ℝ,
      (c,s)∈analyticClass U p n→(d,t)∈analyticClass U p n→
      dist c d≤(comparisonFactor p-2)*(1/2:ℝ)^(2*n)→
      dist (rawRead g c) (rawRead g d)≤2*(M*(15/16:ℝ)^n/(1-15/16))+M*(15/16:ℝ)^n := by
  obtain ⟨M,hM,hall⟩ := hg p
  refine ⟨M,hM,fun n c d s t hc hd hdist=>?_⟩
  obtain ⟨G,hGc,he,hmod⟩ := hall n
  have ha : 0<bufferWidth p := by unfold bufferWidth;positivity
  rw [rawRead_eq_extension ha g G hGc.continuous he hc,rawRead_eq_extension ha g G hGc.continuous he hd]
  apply hmod
  change dist (c,(0:ℝ)) (d,(0:ℝ))≤_
  rw [Prod.dist_eq,dist_self,max_eq_left dist_nonneg]
  exact hdist

end IGBlueprint.Lib.N76_1CommonReadings

#print axioms IGBlueprint.Lib.N76_1CommonReadings.Parameters
#print axioms IGBlueprint.Lib.N76_1CommonReadings.extensionRadius
#print axioms IGBlueprint.Lib.N76_1CommonReadings.imageBound
#print axioms IGBlueprint.Lib.N76_1CommonReadings.bufferWidth
#print axioms IGBlueprint.Lib.N76_1CommonReadings.comparisonFactor
#print axioms IGBlueprint.Lib.N76_1CommonReadings.chordBound
#print axioms IGBlueprint.Lib.N76_1CommonReadings.analyticClass
#print axioms IGBlueprint.Lib.N76_1CommonReadings.Common
#print axioms IGBlueprint.Lib.N76_1CommonReadings.ae_common
#print axioms IGBlueprint.Lib.N76_1CommonReadings.common_raw_modulus

import IGBlueprint.S28ReturnsData
import IGBlueprint.Lib.N28_2Access
import IGBlueprint.Lib.N28_2Bridge
import IGBlueprint.Lib.N28_2Iterate
import IGBlueprint.Lib.N28_2Seam
import IGBlueprint.Lib.N28_2Prescribed
import IGBlueprint.Lib.N28_2Copies
import IGBlueprint.Lib.N27_5Sites
import IGBlueprint.Lib.N27_5BankMain
import IGBlueprint.Lib.N27_5OrdinaryPair
import IGBlueprint.Lib.N27_5Transfer
import IGBlueprint.Lib.N27_3_Confined
import IGBlueprint.Lib.N27_3_FirstRule
import IGBlueprint.Lib.N27_3IndexedJoint
import IGBlueprint.Lib.N27_3JointNear
import IGBlueprint.Lib.N27_3StrictBounds
import IGBlueprint.Lib.N27_3_GatesLink
import IGBlueprint.Lib.N27_1Final

/-! Node 28.2 from its pieces. Continuation at a matched meeting (node 27.3) and the
comparison at the contacts are the two hypotheses. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N28_2
open IGBlueprint.Lib.N27_5

theorem link
    (continue_at : ∀ {k : ℝ}, flowing k → N27_3.ContinueAt k)
    (contact_step : ∀ {p : Seed}, p.good → p.q < 4 → p.ρ < avoid p.q → ∀ {F : Frame},
      F.valid p → ∀ {τ : PlaneRay → ℝ}, RecordStop p.rayLaw PlaneRay.past τ →
      F.Works p fun x _ y => F.Contact p x y (τ x.1))
    (p : Seed) (hp : p.good) (hk : p.q < 4) (hc : p.ρ < avoid p.q) :
    representsReturns p ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (b : Background) (P : Measure Ω)
      (θ : Fin 2 → ℝ) (h : Ω → Fld b.U) (γ : Ω → Fin 2 → Ray),
      RayFamily b p P (fun _ => 0) θ h γ →
      ∀ (O : Window) (l : Sheet), O ≤ b.U → l.z = 0 → l.«over» O →
      ∀ T, Typical p.q T →
      ∀ᵐ x ∂P, ∀ (m n : ℤ) (s t : ℝ),
        let a := Passage.fromRay b.U 0 (γ x 0) p (θ 0) m
        let c := Passage.fromRay b.U 0 (γ x 1) p (θ 1) n
        a.pairedAt c s t → a.pos s ∈ points O →
        l.marked b.U (γ x 0) s m → l.marked b.U (γ x 1) t n →
          LocalRule p.q T (l.field O p (h x)) a c s t := by
  have hf : flowing p.q := ⟨hp.1, hk⟩
  have hg : ∀ {k : ℝ}, flowing k → Typical k (fun g => {h |
      N27_3.BoundedGap k g h ∧ N27_3.Outcomes k g h}) :=
    fun hf => N27_3.gates hf (N27_3.strictBounds hf)
  have first_rule : ∀ {k : ℝ}, flowing k → N27_3.First k :=
    fun hf => N27_3.firstRule hf (N27_3.joint hf) (hg hf)
  have hs : ShortHelpers p.q :=
    N27_3.confined hf (N27_1.Q025.n27_1_strict p.q hf).2 (first_rule hf) (continue_at hf)
  obtain ⟨R, hr⟩ := N27_5.sites hf
  have hb : Bridge p R := bridge_root first_rule continue_at contact_step hp hk hc hr
  have hplane : PlaneAll p R := iterate hp hk hc hr hs (access hp hk hc) hb
  have ha : AllVisits p R := seam hp hk hr hplane
  refine ⟨prescribed hp hk hr hs ha, ?_⟩
  intro Ω m b P θ h γ hF O l ho hz hl T ht
  have hB : Banks p.q := @N27_5.banks p.q hf
  have hOrd : Ordinary p.q T :=
    @N27_5.ordinaryPair p.q hf T ht hB hs (first_rule hf) (continue_at hf)
      (N27_3.jointNear hf) (hg hf)
  filter_upwards [copies hp hk hr ha b P θ h γ hF O l ho hz hl T ht hB hOrd] with x hx
  intro i j s t a d hst hm hi hj
  exact N27_5.transfer hf hst (hx i j s t hst hm hi hj)

end IGBlueprint.Lib.N28_2

import IGBlueprint.Lib.N28_2ContactStep
import IGBlueprint.Lib.N28_2PushCap
import IGBlueprint.Lib.N34_4AtlasBorel
import IGBlueprint.Lib.N34_4PolicyCont
import IGBlueprint.Lib.N34_4PhysicalTests
import IGBlueprint.Lib.N34_4Covers

/-! Node 28.2: the contact step with one fixed policy, `policy44`. Its two hypotheses are the open
pieces `Null44` (node 34.4) and `Marked28`, the reading of the marked strand under one policy. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_4
open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.Lib.N27_3 IGBlueprint.Lib.N27_4

/-- The physical atlas of the fixed policy. -/
theorem atlas_policy44 {k : ℝ} (hk : flowing k) : Atlas44 k policy44 := by
  refine ⟨borel_policy44, fun g hg X _ C W hW hm ha ht => ?_⟩
  have h0 := ae_iff.1 (covers_all44 hk g hg)
  set bad := toMeasurable g.steps.law {h | ¬ ∀ C : GateChart, h ∈ covers44 k policy44 g C}
    with hbad
  have hb0 : g.steps.law bad = 0 := by rw [hbad, measure_toMeasurable]; exact h0
  refine ⟨Prod.snd ⁻¹' badᶜ, measurable_snd (measurableSet_toMeasurable _ _).compl,
    fun _ => ?_, fun r h hr => ?_⟩
  · refine ae_iff.2 (measure_mono_null (fun h hh => ?_) hb0)
    simpa using hh
  · by_contra hc
    exact hr (subset_toMeasurable _ _ (fun hall => hc (hall (C r))))

end IGBlueprint.Lib.N34_4

namespace IGBlueprint.Lib.N28_2
open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.Lib.N27_3
open IGBlueprint.Lib.N34_4
open IGBlueprint.Lib.N27_5 (Lab Draw diskLaw0)

/-- The statement of the open piece `markedPolicy28`: the reading of the marked strand under one
fixed policy. -/
def Marked28 : Prop :=
  ∀ {p : Seed} (hp : p.good) (hk : p.q < 4) (hc : p.ρ < avoid p.q)
    {F : Frame} (hv : F.valid p) {τ : PlaneRay → ℝ} (hτ : RecordStop p.rayLaw PlaneRay.past τ)
    {D : Policy44} (hd : Borel44 D) (hdc : Cont44 D) {G : Readers44} (hg : Right44 p.q G),
    ∀ᵐ x ∂entrance p, ∀ i : ℤ, (x.1.addIndex i).aligned p x.2.rep →
      let t := τ x.1
      let A := strand p x i (F.m 0)
      let B := strand p x i (F.m 1)
      ∀ c u d S : ℝ,
        Before x.1 c u t → x.1.intervalRule t → u < d → d < t → t < S →
        InjOn x.1.η (Icc t S) →
        (∀ v ∈ Ioc t S, x.1.η v ∈ x.1.η '' Icc u t → x.1.η v ∈ x.1.η '' Ioo u d) →
        ∀ a b s w : ℝ, a ∈ Ioo c u → b ∈ Ioo d t → s ∈ Ico t S →
        MapsTo x.1.η (Icc a d ∪ Icc b S) (points F.O) →
        (∀ v ∈ Icc a d, F.l.marked ⊤ (x.1.addIndex i).sequence v (F.m 0)) →
        (∀ v ∈ Icc b S, F.l.marked ⊤ (x.1.addIndex i).sequence v (F.m 1)) →
        ((s = t ∧ w = u) ∨ (t < s ∧ w ∈ Ioo u d ∧ A.pos w = B.pos s)) →
        ∃ r > 0, ∀ e : Side, ∀ R : RecordCap,
          planeSlot28 D F.O x.1 e A B a u d b t w s S r R →
          G e p.ρ (pullAdd (hCap 2) R.chart.f
            (fun z => -B.offset - chi p.q * R.arg z) (F.l.field F.O p x.2.rep)) = R.segment B

/-- The contact step, from the two open pieces. -/
theorem contact_step (null44 : Null44) (markedPolicy28 : Marked28) {p : Seed} (hp : p.good)
    (hk : p.q < 4) (hc : p.ρ < avoid p.q) {F : Frame} (hv : F.valid p) {τ : PlaneRay → ℝ}
    (hτ : RecordStop p.rayLaw PlaneRay.past τ) :
    F.Works p fun x _ y => F.Contact p x y (τ x.1) :=
  have hf : flowing p.q := ⟨hp.1, hk⟩
  contact_step_of hp hk hc hv hτ
    (fun hg _ hd hdc => physicalTests44_of_null44 null44 hf hg hd hdc)
    ⟨policy44, atlas_policy44 hf, cont_policy44⟩
    (fun hd hdc _ hg => markedPolicy28 hp hk hc hv hτ hd hdc hg)
    (push_cap hp hk hc hv hτ)

end IGBlueprint.Lib.N28_2

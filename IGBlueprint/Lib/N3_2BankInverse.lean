import IGBlueprint.Lib.N3_2Select
import IGBlueprint.Lib.N1_1LiftMeas
import IGBlueprint.Lib.N4_6CompactInverse

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Classical
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N3_2
open IGBlueprint InteractingSLE QuantumZipper
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
local instance : CompactSpace BankDomain := isCompact_iff_compactSpace.mp isClosed_closure.isCompact

/-- Inverses of the jointly Borel family of continuous injective closed
bank charts have a common measurable reader on their images. -/
theorem exists_bank_inverse : ∃ g : BankMap × Sph→Sph,Measurable g ∧
    ∀ (f : BankMap) (z : BankDomain),Function.Injective f → g (f,f z)=z.val := by
  letI : Nonempty BankDomain := ⟨⟨pole,N17_2Chart.pole_mem⟩⟩
  obtain ⟨g,hgm,hg⟩ := N4_6CompactInverse.exists_measurable_compact_inverse (X:=BankDomain) (Y:=Sph)
  exact ⟨fun p=>(g p).val,measurable_subtype_coe.comp hgm,fun f z hf=>congrArg Subtype.val (hg f hf z)⟩

/-- A chart inverse in complex coordinates, extended by zero off the
closed chart image. In particular off-pocket rational observations add
no upper-half-plane points. -/
def bankInverseValue (p : BankMap × ℂ ) : ℂ :=
  if pt p.2∈range p.1 then value (exists_bank_inverse.choose (p.1,pt p.2)) else 0

theorem measurable_bankInverseValue : Measurable bankInverseValue := by
  have hC : IsClosed {p : BankMap × Sph | p.2∈range p.1} := closed_hits (f:=fun p : BankMap × Sph=>p.1) (g:=Prod.snd)
    (continuous_eval.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)) continuous_snd
  have hm : Measurable (fun p : BankMap × ℂ =>(p.1,pt p.2)) := measurable_fst.prodMk (PathMeasurable.measurable_pt.comp measurable_snd)
  exact Measurable.ite (hC.measurableSet.preimage hm)
    (N1_1.measurable_value.comp (exists_bank_inverse.choose_spec.1.comp hm)) measurable_const

theorem bankInverseValue_eq {f : BankMap} (hf : Function.Injective f) {z : ℂ} (u : BankDomain)
    (he : f u=pt z) : bankInverseValue (f,z)=value u.val := by
  unfold bankInverseValue
  rw [if_pos ⟨u,he⟩,←he,exists_bank_inverse.choose_spec.2 f u hf]

end IGBlueprint.Lib.N3_2

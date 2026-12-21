import IGBlueprint.Lib.N27_5SampleLiveLog
import IGBlueprint.Lib.N22_1ExitWitnessComplete
import IGBlueprint.S22

/-! Assemble the actual proper-prefix logarithmic carrier from the
unconditional full marked exit witness of 22.1. The strengthened
witness retains the probability law and the entire absolute record
already present in its construction. -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory

namespace IGBlueprint.Lib.N27_5ProperLogAssembly
open N27_5MarkedLogLaw N27_5SampleLiveLog N22_1

theorem ae_proper_exit_prefix {p : Seed} {U V : Window} {m : ℂ→ℝ}
    (hp : p.good) (hq : p.q<4) (hU : properData U m) (hV : exitWindow V U) :
    ∀ᵐ y∂exitJoint p m V U,PrefixLogGood y.1 (y.1.exitTime V) := by
  obtain ⟨Ω,mΩ,bΩ,nΩ,ν,hν,hν₀,Φ,g,hΦ,hg,hProb,hLaw,hgLaw,hMarked⟩ :=
    exitFullWitness p hp U V m hU hV
  letI := mΩ
  letI := bΩ
  letI := nΩ
  letI := hν
  letI := hν₀
  letI := hProb
  exact ae_proper_marked_prefix_of_witness hp hq hV ν Φ g hΦ hg
    (by rw [hLaw];exact Measure.AbsolutelyContinuous.rfl) hgLaw hMarked

theorem proper_sample_prefix_data {p : Seed} {U : Window} {m : ℂ→ℝ}
    (hp : p.good) (hq : p.q<4) (hU : properData U m) :
    Exhausts U (exhauster U) ∧
    Maximal p U m (exhauster U) (maximal p U m) ∧
    ∀ n,∀ᵐ y∂exitJoint p m (exhauster U n) U,PrefixLogGood y.1 (y.1.exitTime (exhauster U n)) := by
  have h22 := n22_1 p U m hp hU
  have hEx : Exhausts U (exhauster U) := Classical.epsilon_spec h22.2.1
  have hMax : Maximal p U m (exhauster U) (maximal p U m) :=
    Classical.epsilon_spec (h22.2.2.1 _ hEx).exists
  exact ⟨hEx,hMax,fun n=>ae_proper_exit_prefix hp hq hU (hEx.1 n).1⟩

theorem ae_proper_sample_live_log_actual {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {b : Background} {p : Seed} {z : ℂ} {θ : ℝ} {h : Ω→Fld b.U} {γ : Ω→Ray}
    (hp : p.good) (hq : p.q<4)
    (hU : b.U≠⊤) (hs : RaySample b p P z θ h γ)
    (hData : properData (around b.U z) (fun w=>b.m (w+z)+θ*p.σ)) :
    ∀ᵐ ω∂P,LiveLogGood (around b.U z) (γ ω) := by
  obtain ⟨hEx,hMax,hGood⟩ := proper_sample_prefix_data hp hq hData
  exact ae_proper_sample_live_log hU hs hEx hMax hGood

end IGBlueprint.Lib.N27_5ProperLogAssembly

#print axioms IGBlueprint.Lib.N27_5ProperLogAssembly.ae_proper_exit_prefix
#print axioms IGBlueprint.Lib.N27_5ProperLogAssembly.proper_sample_prefix_data
#print axioms IGBlueprint.Lib.N27_5ProperLogAssembly.ae_proper_sample_live_log_actual

import IGBlueprint.Lib.N50_2FinOne
import IGBlueprint.Lib.N50_2FinZFin

/-!
# Node 50.2: the final theorem

`act_free`: each clean host carries an intersection host, from the proved steps. `n50_2_of`: node 50.2 from 34.2, 34.3, 34.4 and 35.3. The first clause is
`early_law` with `lawStep`, the second `sampled_of`, the third `lastStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N50_2Fin

open IGBlueprint IGBlueprint.Lib

/-- **Each clean host carries an intersection host.** -/
theorem act_free (I : Inp) : Every fun d => ∃ A : IntersectionHost, A.host = d ∧ actual A d.K d.q d.g := by
  intro K z L R hK hR
  filter_upwards [siteStep I K z L R hK hR, resStep I K z L R hK hR, pathStep I K z L R hK hR, bandStep I K z L R hK hR] with h a b c e i j hc
  obtain ⟨F, C, hF⟩ := covStep _ hK hc (a i j hc) (b i j hc)
  obtain ⟨Z, hB⟩ := e i j hc F C hF (c i j hc F C hF)
  obtain ⟨α, ha, he⟩ := fldStep _ F C hK hc (a i j hc) (b i j hc) hF
  exact host_of hc (a i j hc) (b i j hc) hF ha he (c i j hc F C hF) hB

/-- **50.2** from the inputs of the steps. -/
theorem statement_inp (I : Inp) (h49 : Dev49_5) : Statement := by
  intro K u hK hu
  have h7 : ∀ u ∈ H, earlyBanks K .bare u := fun u hu => early_law lawStep I h49 hK hu
  have h8 : sampledHosts K := sampled_of hK fun z L R hR => by
    filter_upwards [act_free I K z L R hK hR] with h a i j hc
    exact a i j hc
  exact ⟨h7 u hu, h8, lastStep I K hK h7 h8 u hu⟩

/-- **50.2**. -/
theorem n50_2_of (h2 : Open34_2) (h3 : Open34_3) (h4 : Open34_4) (h35 : Open35_3) : Statement :=
  statement_inp (inps_of (by intro _ _ _ _ _ P; exact h2 P) h3 h4 h35) (N49_5Fin.n49_5_of h35)

end IGBlueprint.Lib.N50_2Fin

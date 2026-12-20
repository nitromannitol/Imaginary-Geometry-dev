import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas

set_option autoImplicit false
noncomputable section
open Set Topology

namespace IGBlueprint.Lib.N15_4

/-- A continuous approach from below to above a height has a first positive
height crossing with its entire preceding parameter interval below that height. -/
theorem first_height_cut {f : ℝ→ℝ} (hf : ContinuousOn f (Icc 0 1)) {h : ℝ}
    (h0 : f 0<h) (h1 : h<f 1) :
    ∃ t∈Ioo (0:ℝ) 1, f t=h ∧ ∀ s∈Icc 0 t,f s ≤ h := by
  let S := {s∈Icc (0:ℝ) 1 | f s=h}
  have hSc : IsCompact S := isCompact_Icc.of_isClosed_subset
    (hf.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_singleton (x:=h))) (fun _ (hs : _∈S)=>hs.1)
  have hSn : S.Nonempty := by
    obtain ⟨t,ht,he⟩ := intermediate_value_Icc zero_le_one hf ⟨h0.le,h1.le⟩
    exact ⟨t,ht,he⟩
  let t := sInf S
  have ht : t∈S := hSc.sInf_mem hSn
  have ht0 : 0<t := lt_of_le_of_ne ht.1.1 (fun e=>h0.ne (by rw [e]; exact ht.2))
  have ht1 : t<1 := lt_of_le_of_ne ht.1.2 (fun e=>h1.ne (by rw [←e]; exact ht.2.symm))
  refine ⟨t,⟨ht0,ht1⟩,ht.2,?_⟩
  intro s hs
  by_contra! hn
  obtain ⟨v,hv,hve⟩ := intermediate_value_Icc hs.1 (hf.mono (Icc_subset_Icc_right (hs.2.trans ht.1.2))) ⟨h0.le,hn.le⟩
  have hvS : v∈S := ⟨⟨hv.1,hv.2.trans (hs.2.trans ht.1.2)⟩,hve⟩
  have htv : t ≤ v := csInf_le ⟨0,fun _ hz=>hz.1.1⟩ hvS
  have hs_eq : s=t := le_antisymm hs.2 (htv.trans hv.2)
  exact hn.ne (by rw [hs_eq]; exact ht.2.symm)

end IGBlueprint.Lib.N15_4

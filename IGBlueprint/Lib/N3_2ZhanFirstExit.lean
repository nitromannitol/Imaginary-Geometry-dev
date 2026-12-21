import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.MetricSpace.Basic

set_option autoImplicit false
noncomputable section
open Set Filter Topology

namespace IGBlueprint.Lib.N3_2

/-- A continuous path cannot leave the interior of a closed domain if
every closed-domain prefix ends in its interior. This is the deterministic
continuation step for the clipped intermediate evolution. -/
theorem stays_interior_of_prefix {E : Type} [TopologicalSpace E] {X : ℝ→E} {C : Set E} {T : ℝ}
    (hT : 0≤T) (hX : ContinuousOn X (Icc 0 T)) (hC : IsClosed C) (h0 : X 0∈interior C)
    (hkeep : ∀ t∈Icc (0:ℝ) T,MapsTo X (Icc 0 t) C→X t∈interior C) :
    MapsTo X (Icc 0 T) (interior C) := by
  intro t ht
  by_contra hbad
  let S := Icc (0:ℝ) t ∩ X ⁻¹' (interior C)ᶜ
  have hS : IsClosed S := (hX.mono (Icc_subset_Icc_right ht.2)).preimage_isClosed_of_isClosed isClosed_Icc isOpen_interior.isClosed_compl
  have hSn : S.Nonempty := ⟨t,⟨ht.1,le_rfl⟩,hbad⟩
  have hSb : BddBelow S := ⟨0,fun _ hz=>hz.1.1⟩
  let a := sInf S
  have ha : a∈S := hS.csInf_mem hSn hSb
  have ha0 : 0<a := ha.1.1.lt_of_ne (by intro h; exact ha.2 (h ▸ h0))
  have hbefore (s : ℝ) (hs : s∈Ico (0:ℝ) a) : X s∈interior C := by
    by_contra hn
    have hm : s∈S := ⟨⟨hs.1,hs.2.le.trans ha.1.2⟩,hn⟩
    exact hs.2.not_ge (csInf_le hSb hm)
  have hclose : a∈closure (Ico (0:ℝ) a) := by rw [closure_Ico ha0.ne]; exact ⟨ha0.le,le_rfl⟩
  have hXa : X a∈C := by
    have hcl : a∈Icc (0:ℝ) T := ⟨ha0.le,ha.1.2.trans ht.2⟩
    have hc : ContinuousOn X (closure (Ico (0:ℝ) a)) := by
      rw [closure_Ico ha0.ne]
      exact hX.mono (Icc_subset_Icc_right hcl.2)
    have hmem : X a∈closure (X '' Ico (0:ℝ) a) := hc.image_closure (mem_image_of_mem _ hclose)
    exact closure_minimal (by rintro _ ⟨s,hs,rfl⟩; exact interior_subset (hbefore s hs)) hC hmem
  have hprefix : MapsTo X (Icc (0:ℝ) a) C := by
    intro s hs
    rcases hs.2.lt_or_eq with h|rfl
    · exact interior_subset (hbefore s ⟨hs.1,h⟩)
    · exact hXa
  exact ha.2 (hkeep a ⟨ha0.le,ha.1.2.trans ht.2⟩ hprefix)

end IGBlueprint.Lib.N3_2

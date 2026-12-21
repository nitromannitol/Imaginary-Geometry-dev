import IGBlueprint.Lib.N5_4PrefixLanding
import IGBlueprint.Lib.N1_1Join

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- A directed prefix that persists at every positive common
interior cut continues until at least one of the two simple
traversals ends. The endpoint of the first traversal need not
coincide in advance with the endpoint of the second. -/
theorem exists_terminal_common_prefix {c d : Curve} (hc : c.Simple)
    (h0 : c.start = d.start)
    (hstart : ∃ t ∈ Ioo (0 : ℝ) 1, ∃ s ∈ Ioo (0 : ℝ) 1, c.part 0 t = d.part 0 s)
    (hnext : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ s ∈ Ioo (0 : ℝ) 1, c.part 0 t = d.part 0 s →
      ∃ b ∈ Ioc t 1, ∃ e ∈ Ioc s 1, c.part 0 b = d.part 0 e) :
    ∃ t ∈ Ioc (0 : ℝ) 1, ∃ s ∈ Ioc (0 : ℝ) 1,
      (t = 1 ∨ s = 1) ∧ c.part 0 t = d.part 0 s := by
  let E := {z : ℝ × ℝ | z.1 ∈ Icc (0 : ℝ) 1 ∧ z.2 ∈ Icc (0 : ℝ) 1 ∧
    c.part 0 z.1 = d.part 0 z.2}
  have hE : IsCompact E := by
    let A := {z : ℝ × ℝ | c.part 0 z.1 = d.part 0 z.2}
    have hA : IsClosed A := isClosed_eq ((N5_4.continuous_prefix c).comp continuous_fst)
      ((N5_4.continuous_prefix d).comp continuous_snd)
    have he : E = (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∩ A := by
      ext z; simp only [E,A,mem_setOf_eq,mem_inter_iff,mem_prod,and_assoc]
    rw [he]
    exact (isCompact_Icc.prod isCompact_Icc).inter_right hA
  obtain ⟨t₀,ht₀,s₀,hs₀,hinit⟩ := hstart
  have hEne : E.Nonempty := ⟨(t₀,s₀),Ioo_subset_Icc_self ht₀,Ioo_subset_Icc_self hs₀,hinit⟩
  obtain ⟨⟨t,s⟩,⟨ht,hs,hpre⟩,hmax⟩ := hE.exists_isMaxOn hEne continuous_fst.continuousOn
  have ht0 : 0 < t := ht₀.1.trans_le ((isMaxOn_iff.1 hmax) (t₀,s₀) (show (t₀,s₀) ∈ E from
    ⟨Ioo_subset_Icc_self ht₀,Ioo_subset_Icc_self hs₀,hinit⟩))
  have hs0 : 0 < s := by
    by_contra hn
    have he : s = 0 := le_antisymm (le_of_not_gt hn) hs.1
    have hh := congrArg Curve.finish hpre
    rw [N1_1J.part_finish,N1_1J.part_finish,he] at hh
    change c.run t = d.start at hh
    rw [← h0] at hh
    exact ht0.ne' (hc ht ⟨le_rfl,zero_le_one⟩ hh)
  refine ⟨t,⟨ht0,ht.2⟩,s,⟨hs0,hs.2⟩,?_,hpre⟩
  by_contra he
  have ht1 : t < 1 := lt_of_le_of_ne ht.2 (fun h => he (Or.inl h))
  have hs1 : s < 1 := lt_of_le_of_ne hs.2 (fun h => he (Or.inr h))
  obtain ⟨b,hb,e,he',hnext'⟩ := hnext t ⟨ht0,ht1⟩ s ⟨hs0,hs1⟩ hpre
  have hmem : (b,e) ∈ E := ⟨⟨ht.1.trans hb.1.le,hb.2⟩,⟨hs.1.trans he'.1.le,he'.2⟩,hnext'⟩
  exact (not_lt_of_ge ((isMaxOn_iff.1 hmax) (b,e) hmem)) hb.1

end IGBlueprint.Lib.N28_2

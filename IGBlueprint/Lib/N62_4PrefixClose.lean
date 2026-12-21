import IGBlueprint.Lib.N14_1GraphAgreement
import IGBlueprint.Lib.N62_4LaunchExtend

set_option autoImplicit false
noncomputable section
open Set Topology
namespace IGBlueprint.Lib.N62_4

/-- It suffices to find longer identical directed prefixes at every
positive agreement; their subsequent pieces agree because the canonical
simple parameter of the earlier endpoint is unique. -/
theorem eq_of_longer_common_prefix {c d : Curve} (hc : c.Simple) (hd : d.Simple)
    (h0 : c.start=d.start) (h1 : c.finish=d.finish)
    (hstart : ∃ t∈Ioo (0:ℝ) 1,∃ s∈Ioo (0:ℝ) 1,c.part 0 t=d.part 0 s)
    (hnext : ∀ t∈Ioo (0:ℝ) 1,∀ s∈Ioo (0:ℝ) 1,c.part 0 t=d.part 0 s →
      ∃ b e,t<b ∧ b≤1 ∧ s<e ∧ e≤1 ∧ c.part 0 b=d.part 0 e) : c=d := by
  apply N14_1.eq_of_prefix_extension hc hd h0 h1 hstart
  intro t ht s hs hpre
  obtain ⟨b,e,htb,hb,hse,he,heq⟩ := hnext t ht s hs hpre
  have hb0 : 0<b := ht.1.trans htb
  have he0 : 0<e := hs.1.trans hse
  have hratio₁ : t/b∈unitInterval := ⟨(div_pos ht.1 hb0).le,((div_lt_one hb0).mpr htb).le⟩
  have hratio₂ : s/e∈unitInterval := ⟨(div_pos hs.1 he0).le,((div_lt_one he0).mpr hse).le⟩
  have hp : c.run t=d.run s := by
    have hh := congrArg Curve.finish hpre
    rwa [N1_1J.part_finish,N1_1J.part_finish] at hh
  have hv₁ : (c.part 0 b).run (t/b)=c.run t := by
    rw [N14_1.run_prefix ⟨hb0.le,hb⟩ hratio₁]
    congr 1
    field_simp
  have hv₂ : (c.part 0 b).run (s/e)=d.run s := by
    rw [heq,N14_1.run_prefix ⟨he0.le,he⟩ hratio₂]
    congr 1
    field_simp
  have hEqRatio : t/b=s/e := by
    have heq' := hv₁.trans (hp.trans hv₂.symm)
    rw [N14_1.run_prefix ⟨hb0.le,hb⟩ hratio₁,N14_1.run_prefix ⟨hb0.le,hb⟩ hratio₂] at heq'
    exact mul_left_cancel₀ hb0.ne' (hc
      ⟨mul_nonneg hb0.le hratio₁.1,(mul_le_of_le_one_right hb0.le hratio₁.2).trans hb⟩
      ⟨mul_nonneg hb0.le hratio₂.1,(mul_le_of_le_one_right hb0.le hratio₂.2).trans hb⟩ heq')
  refine ⟨b,e,htb,hb,hse,he,?_⟩
  rw [←N14_1.part_prefix_tail ht.1 htb hb,←N14_1.part_prefix_tail hs.1 hse he,heq,hEqRatio]

end IGBlueprint.Lib.N62_4

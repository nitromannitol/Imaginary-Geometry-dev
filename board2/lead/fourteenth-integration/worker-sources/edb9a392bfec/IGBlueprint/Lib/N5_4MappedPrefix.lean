import IGBlueprint.Lib.N5_4PrefixLanding
import IGBlueprint.Lib.N4_6TailPrefix
import IGBlueprint.Lib.N6_1C9M

/-! The canonical clock of an injectively mapped curve is strictly increasing and preserves every directed initial cut. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology

namespace IGBlueprint.Lib.N5_4

open N4_3Rep

local notation "I" => unitInterval

theorem mapped_prefix_clock {c : Curve} {F : SphereMap} {K : Set Sph}
    (hK : IsCompact K) (hc : c.trace ⊆ K) (hF : ContinuousOn F K)
    (hFi : InjOn F K) (hne : ¬ c.trace.Subsingleton) :
    let p := N17_2Chart.comp F c.rep hF (fun u => hc (N17_2Chart.rep_mem_trace c u))
    StrictMono (Phi p) ∧ Continuous (Phi p) ∧ Function.Surjective (Phi p) ∧
      Phi p 0 = 0 ∧ Phi p 1 = 1 ∧
      (∀ u : I, (c.map F).run (Phi p u) = F (c.run u)) ∧
      (∀ u : I, (c.part 0 u).map F = (c.map F).part 0 (Phi p u)) := by
  intro p
  have hLc : 0 < N1_1.Lc c := by
    rcases (N1_1.Lc_nonneg c).lt_or_eq with h | h
    · exact h
    exfalso
    apply hne
    rintro _ ⟨s,hs,rfl⟩ _ ⟨t,ht,rfl⟩
    rw [N1_2.run_eq_rep c ⟨s,hs⟩,N1_2.run_eq_rep c ⟨t,ht⟩,
      N6_2.const_of_clock_one h.symm ⟨s,hs⟩,N6_2.const_of_clock_one h.symm ⟨t,ht⟩]
  have hL : 0 < Curve.clock p 1 := by
    rcases (clock_nonneg p 1).lt_or_eq with h | h
    · exact h
    exfalso
    obtain ⟨u,hu₀,hu₁,hne'⟩ := N1_1.rep_ne_on_interval c hLc (show (0:I) < 1 by norm_num)
    apply hne'
    exact hFi (hc (N17_2Chart.rep_mem_trace c u)) (hc (N17_2Chart.rep_mem_trace c 0))
      (N6_2.const_of_clock_one h.symm u)
  have hstrict : StrictMono (Phi p) := by
    intro a b hab
    apply lt_of_le_of_ne (Phi_mono p hab.le)
    intro he
    obtain ⟨u,ha,hb,hne'⟩ := N1_1.rep_ne_on_interval c hLc hab
    have hu : Phi p u = Phi p a :=
      le_antisymm ((Phi_mono p hb).trans (le_of_eq he.symm)) (Phi_mono p ha)
    exact hne' (hFi (hc (N17_2Chart.rep_mem_trace c u)) (hc (N17_2Chart.rep_mem_trace c a))
      (eq_of_Phi_eq p hL hu))
  refine ⟨hstrict,Phi_continuous p,Phi_surj p hL,Phi_zero p hL,Phi_one p hL,?_,fun u => ?_⟩
  · intro u
    rw [N1_2.run_eq_rep,N17_2Chart.map_eq hK hc hF,N1_1.rep_ofRaw_Phi hL]
    change F (c.rep u) = F (c.run u)
    rw [N1_2.run_eq_rep]
  · have htrace : (c.part 0 u).trace ⊆ K := by
      rw [N15_1.trace_part c le_rfl u.2.1 u.2.2]
      exact fun z hz => hc (by obtain ⟨t,ht,rfl⟩ := hz; exact ⟨t,⟨ht.1,ht.2.trans u.2.2⟩,rfl⟩)
    rw [N17_2Chart.map_eq hK htrace hF,N17_2Chart.map_eq hK hc hF,
      ← N4_6TailPrefix.raw_cut_eq_part hL]
    congr 1
    ext v
    change F ((c.part 0 u).rep v) = p (N6_1C.tmul u v)
    rw [N1_1.rep_part c u.2]
    rfl

end IGBlueprint.Lib.N5_4

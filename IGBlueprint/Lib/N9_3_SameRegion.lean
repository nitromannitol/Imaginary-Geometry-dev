import IGBlueprint.Lib.N7_3
import IGBlueprint.Lib.N7_2Pocket
import IGBlueprint.Lib.N5_3LiftBase
import IGBlueprint.Lib.HydroBdry
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N9_3_StripEdges
import IGBlueprint.Lib.N9_3_BankTurn
import IGBlueprint.Lib.N9_3_StripInterior

set_option autoImplicit false

/-! 9.3/58. Equal banks give equal strip regions. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N9_3
open IGBlueprint IGBlueprint.Lib InteractingSLE LQGMetric Complex
open IGBlueprint.Lib.N7_3Geometry IGBlueprint.Lib.N7_3Base IGBlueprint.Lib.N7_2Algebra
open IGBlueprint.Lib.SphereTopology IGBlueprint.Lib.SphereRiemann

theorem SameRegion {f g : SphereMap} {U V : Region} (hf : StripChart f U (pt 0) pole)
    (hg : StripChart g V (pt 0) pole) (he : ∀ s, bank f s = bank g s) :
    U = V := by
  have hU : IsRegion U := hf.1.1.1.2.1
  have hV : IsRegion V := hg.1.1.1.2.1
  have hfr : frontier U = frontier V := by
    rw [(StripEdges hf).2.1, (StripEdges hg).2.1, he, he]
  by_cases hUV : (U ∩ V).Nonempty
  · have key : ∀ X Y : Region, IsRegion X → IsRegion Y → frontier X = frontier Y →
        (X ∩ Y).Nonempty → X ⊆ Y := by
      intro X Y hX hY h hne
      refine hX.2.isPreconnected.subset_left_of_subset_union hY.1
        isClosed_closure.isOpen_compl (disjoint_compl_right.mono_left subset_closure)
        (fun q hq => ?_) hne
      by_cases hc : q ∈ closure Y
      · left
        by_contra hn
        have h1 : q ∈ frontier X := by rw [h, hY.1.frontier_eq]; exact ⟨hc, hn⟩
        rw [hX.1.frontier_eq] at h1
        exact h1.2 hq
      · exact Or.inr hc
    exact subset_antisymm (key U V hU hV hfr hUV)
      (key V U hV hU hfr.symm (by rwa [inter_comm]))
  · exfalso
    have hd : Disjoint U V := Set.disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 hUV)
    have hIhalf : pt Complex.I ∈ half :=
      ⟨_, show 0 < Complex.I.im by simp, rfl⟩
    have hfin : ∀ (h : SphereMap) (W : Region), StripChart h W (pt 0) pole →
        pt (localCoord h Complex.I) = h (pt Complex.I) ∧ h (pt Complex.I) ∈ W := by
      intro h W hh
      have hne : h (pt Complex.I) ≠ pole := by
        intro e
        exact OnePoint.coe_ne_infty _ (hh.2 (subset_closure hIhalf) N1_1.pole_mem_closure_half
          (e.trans hh.1.2.2.symm))
      exact ⟨N17_2Chart.pt_value hne, hh.1.1.1.2.2.1.mapsTo hIhalf⟩
    set a := localCoord f Complex.I with ha
    set b := localCoord g Complex.I with hb'
    have hbU : pt b ∉ closure U := by
      intro h
      have h1 : pt b ∈ V := (hfin g V hg).1 ▸ (hfin g V hg).2
      exact Set.disjoint_left.1 (hd.closure_left hV.1) h h1
    have haV : pt a ∉ closure V := by
      intro h
      have h1 : pt a ∈ U := (hfin f U hf).1 ▸ (hfin f U hf).2
      exact Set.disjoint_left.1 (hd.closure_right hU.1) h1 h
    obtain ⟨d, hd'⟩ := BankTurn hf hbU
    obtain ⟨e, he'⟩ := BankTurn hg haV
    have key : ∀ s : Side, d + e + 2 * s.sign * π = 0 := by
      intro s
      obtain ⟨A, hAc, hAt, hA⟩ := hd' s
      obtain ⟨B, hBc, hBt, hB⟩ := he' s
      set K := bank f s ∪ {pt 0,pole} with hK
      have hKg : bank g s ∪ {pt 0,pole} = K := by rw [hK, he]
      rw [hKg] at hBc hB
      have h0K : pt 0 ∈ K := Or.inr (Or.inl rfl)
      have h1K : pole ∈ K := Or.inr (Or.inr rfl)
      have hKc : IsPreconnected K := by
        rw [hK, bank_ends_eq hf]
        have hR : IsPreconnected s.physicalRay := by
          refine IsPreconnected.image ?_ _
            (OnePoint.continuous_coe.comp Complex.continuous_ofReal).continuousOn
          have : s.ray = Ioi 0 ∨ s.ray = Iio 0 := by
            cases s
            · right
              ext x
              simp [Side.ray, Side.sign]
            · left
              ext x
              simp [Side.ray, Side.sign]
          rcases this with h | h <;> rw [h]
          · exact isPreconnected_Ioi
          · exact isPreconnected_Iio
        have hK' : IsPreconnected (s.physicalRay ∪ {pt 0,pole}) := by
          refine hR.subset_closure subset_union_left (union_subset subset_closure ?_)
          rintro q (h | h)
          · rw [h]; exact pt_zero_mem_closure_ray s
          · rw [mem_singleton_iff.1 h]; exact pole_mem_closure_ray s
        exact hK'.image _ (hf.1.1.2.mono (ray_ends_subset s))
      have hone : ∀ y ∈ K, ArgOf (A y + B y) (1:ℂ) := by
        intro y hy
        have h1 := hA y hy
        have h2 := hB y hy
        have h := arg_mul h1 h2
        by_cases hp : y = pole
        · rw [if_pos hp, if_pos hp, one_mul] at h
          exact h
        · simp only [if_neg hp, ← ha, ← hb'] at h1 h2 h
          have n1 := h1.1
          have n2 := h2.1
          rw [div_ne_zero_iff] at n1 n2
          have e1 : (value y - a) / (value y - b) * ((value y - b) / (value y - a)) = 1 := by
            have := n1.1
            have := n1.2
            field_simp
          rwa [e1] at h
      have heq : EqOn (fun y => A y + B y) (fun _ => A pole + B pole) K :=
        N5_3LiftBase.arg_lifts_eqOn (f := fun _ => (1:ℂ)) hKc (hAc.add hBc) continuousOn_const
          hone (fun _ _ => hone pole h1K) h1K rfl
      have h0 : A (pt 0) + B (pt 0) = A pole + B pole := heq h0K
      linarith
    have h1 := key .left
    have h2 := key .right
    simp only [Side.sign] at h1 h2
    linarith [Real.pi_pos]

end IGBlueprint.Lib.N9_3

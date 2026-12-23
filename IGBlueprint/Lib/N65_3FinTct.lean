import IGBlueprint.Lib.N65_3FinTcu
import IGBlueprint.Lib.N63_3FinACut

/-!
# Node 65.3, `CutStep`: cuts arbitrarily close to the fusion

`bareAt_ae`: the properties `BareAt` hold for almost every field of the bare word. `cutStep`: the step `CutStep` from the inputs `Inp` of the assembly.
At a rational time shortly before the fusion with all marks off the tip a cap of 61.3 contains the rest of the path; the pole is a rational point of the old
arc, so all null sets belong to countably many times, poles and caps.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N65_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N61_3Fin (Chc SS HH Ym vY lst gp rr Clr rst bw)

variable {K : ℝ}

theorem bareAt_ae (hi : N66_3Fin.Inp) (hK : narrow K) {v : ℂ} (hv : v ∈ H) : ∀ᵐ h ∂Word.bare.field K, BareAt K v h := by
  have hw := N36_2Fin.bare_branching hK.1
  filter_upwards [N65_4Fin.facts_ae hi hK hw hv, hi.banks_ae hK hw hv, N60_2Fin.pathStep (N51_1Fin.diskLaw hi.h35) K _ hK hw v hv,
    N63_3Fin.bare_cuts hi.h35 hK hv] with h h1 h2 ⟨h3, h4⟩ h5
  exact ⟨h3.whole, h3.gen, h4, h5, h2.1, h2.2, h1.1⟩

/-- **There are cuts arbitrarily close to the fusion**, from the inputs of the assembly. -/
theorem cutStep (hi : N66_3Fin.Inp) : CutStep := by
  intro K w u hK hw hu Q hQ
  have h35 := hi.h35
  have hK0 : 0 < K := by linarith [hK.1]
  obtain ⟨hleg, htot, -⟩ := N35_3.circular35 K w hK.1 hw u hu
  have hoff := N51_1Fin.circ_off w K u
  have hn : (w.circular K u).data ≠ [] := by rw [N35_3.circ_data]; simp
  have hpos := List.length_pos_of_ne_nil hn
  have hYm : ∀ y : ℚ, Measurable fun _ : N61_2Fin.Pst => (y : ℝ) := fun y => measurable_const
  obtain ⟨ε, hε, hgood⟩ := N61_2Fin.good_ae h35 hK hw hu
  have a1 := ae_all_iff.2 fun q : ℚ => (N61_3Fin.given_past h35 hK hw hu (q : ℝ).toNNReal).2
  have a2 : ∀ᵐ g ∂w.field K, ∀ q y : ℚ, (y : ℝ) ∈ Ioo 0 (2 * π) → ∀ c : Chc,
      (radialTarget K w u g).past (q : ℝ).toNNReal ∈ SS (w.circular K u) (q : ℝ).toNNReal (fun _ => (y : ℝ)) c →
      Q (vY y) (cmpAt K w u g (q : ℝ).toNNReal y c) ∧ BareAt K (vY y) (cmpAt K w u g (q : ℝ).toNNReal y c) := by
    refine ae_all_iff.2 fun q => ae_all_iff.2 fun y => ?_
    by_cases hy : (y : ℝ) ∈ Ioo 0 (2 * π)
    · have hv := (N61_3Fin.vY_mem hy).1
      exact (N61_3Fin.ae_of_bare h35 hK hw hu (q : ℝ).toNNReal (hYm y) ((hQ _ hv).and (bareAt_ae hi hK hv))).mono fun g h _ => h
    · exact Eventually.of_forall fun g h => absurd h hy
  have a3 := ae_all_iff.2 fun q : ℚ => ae_all_iff.2 fun y : ℚ => N61_3Fin.cut_far h35 hK hw hu (q : ℝ).toNNReal (hYm y)
  have a4 := ae_all_iff.2 fun q : ℚ => ae_all_iff.2 fun y : ℚ => N61_3Fin.cut_cmp h35 hK hw hu (q : ℝ).toNNReal (hYm y)
  filter_upwards [hgood, (N61_2Fin.n61_2_of h35 K w u hK hw hu).1, N60_2Fin.pathStep (N51_1Fin.diskLaw h35) K w hK hw u hu, a1, a2, a3, a4]
    with g ⟨hR, hV, hC, hG⟩ h61 ⟨_, h0⟩ a1 a2 a3 a4
  intro d t₀ ht₀
  have hT := hV.2.1.1
  obtain ⟨t₁, ht₁, hlate⟩ := N61_3Fin.late_avoid hR hC hn hoff (fun t => ((N21_1Pair.ordered_cut_iff _ _ _).1 (hG.cut t).ord).1)
    (N61_3Fin.tip_in hu hR h61.1)
  obtain ⟨s, hs, -, htend⟩ := N61_2Fin.tendStep _ _ hR
  obtain ⟨q, hq, hqT, hgap⟩ := htend (max t₀ t₁) (max_lt ht₀ ht₁)
  obtain ⟨hlt, hav⟩ := hlate q ((le_max_right _ _).trans_lt hq) hqT hgap
  set τ := (q : ℝ).toNNReal with hτ
  have hGq := a1 q
  have hfu : ∃ s, τ ≤ s ∧ (radialTarget K w u g).allFused (w.circular K u) s := ⟨_, hqT.le, hT⟩
  have hCq : (radialTarget K w u g).past τ ∈ Clr (w.circular K u) τ := fun i hi => by
    have h1 := hgap ⟨i, hi⟩
    rw [N61_3Fin.gp_past]
    have h2 : (radialTarget K w u g).gap (w.circular K u) ⟨i, hi⟩ τ = (radialTarget K w u g).V i τ - (radialTarget K w u g).W τ := by
      show _ + _ - _ = _; rw [hoff, add_zero]
    rw [← h2]; exact h1
  obtain ⟨hb, hbw, -⟩ := N61_3Fin.wd_past (K := K) hoff htot hn hGq hCq
  obtain ⟨c, j, hSc, hin⟩ := N61_3Fin.late_choice hR hoff hb hGq hCq (hbw.trans (N61_3Fin.drv_past _ _)) hfu hT hqT.le hlt hav
  obtain ⟨-, hS1, hS2, hS3, -, -, hok⟩ := hSc
  obtain ⟨y, hy1, hy2⟩ := exists_rat_btwn hS1
  have hS : (radialTarget K w u g).past τ ∈ SS (w.circular K u) τ (fun _ => (y : ℝ)) c :=
    ⟨hCq, hS1, hS2, hS3, ⟨hy1.le, (hy2.trans hS2).le⟩, hy2.ne, hok⟩
  have hy : (y : ℝ) ∈ Ioo 0 (2 * π) := ⟨(hCq 0 hpos).1.trans hy1, (hy2.trans hS2).trans (hCq (lst _) (by unfold lst; omega)).2⟩
  have hρ := N61_3Fin.rr_nonneg (N61_3Fin.SS_ok hS) j
  obtain ⟨b1, b2⟩ := a2 q y hy c hS
  exact ⟨τ, (le_max_left _ _).trans_lt hq, vY y, cmpAt K w u g τ y c, cutAt K w u g τ y, OutOv K w u g τ y c, b1,
    cutting_of hK hw hu hR h0 hGq hS hqT (a3 q y c hS hfu _ hρ (N61_3Fin.rr_lt _ j) hin)
      (a4 q y c hS hfu _ hρ (N61_3Fin.rr_lt _ j) hin (fun _ => c) rfl) b2⟩

/-- `CutStep` is no longer a hypothesis of `KeepJoint`. -/
theorem keepJoint_of_cut (hi : N66_3Fin.Inp) (h2 : MatchStep) (h3 : SideStep) (h4 : WallStep) (h5 : PortStep) : KeepJoint :=
  keepJoint_of hi (cutStep hi) h2 h3 h4 h5

end IGBlueprint.Lib.N65_3Fin

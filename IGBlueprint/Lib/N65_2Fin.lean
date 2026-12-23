import IGBlueprint.Lib.N65_2FinOld
import IGBlueprint.Lib.N65_2FinNew
import IGBlueprint.Lib.N61_2Fin
import IGBlueprint.Lib.N64_1Fin

/-!
# Node 65.2: native and translated original boundary sheets

`n65_2_of`: the statement of 65.2 (`Statement` in `N65_2FinDefs`), from 35.3, 47.2, 59.1, 64.4 and 65.1 in the same
wording. `statement_of`: the same from 60.4 in place of 59.1. 42.2 is not used.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N65_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N23_1 (radialCoverTip)

/-- **The facts on the fusion** which come from 35.3. The chart is injective on the closed half-plane by 60.4. -/
theorem good_ae (h35 : Open35_3) {K : ℝ} {w : Word} {u : ℂ} (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) : ∀ᵐ g ∂w.field K,
    let d := fusedAt K w g u
    (∀ t < Fusion.time d, (radialTarget K w u g).beforeFusion (w.circular K u) t) ∧ (∀ s I T, oldLap d s I T → s = Fusion.side d) ∧
      (InjOn (Fusion.chart d) (closure half) → Good d) := by
  obtain ⟨ε, hε, hgood⟩ := N61_2Fin.good_ae h35 hK hw hu
  filter_upwards [hgood, N60_2Fin.n60_2 K w u hK hw hu, N51_1Fin.markStep h35 K w hK hw u hu,
    N60_2Fin.pathStep (N51_1Fin.diskLaw h35) K w hK hw u hu, N64_1Fin.n64_1_of h35 K w u hK hw hu, (N61_2Fin.n61_2_of h35 K w u hK hw hu).1]
    with g ⟨hR, hv, hC, hG⟩ hone hmark ⟨_, h0⟩ hturned ⟨hin, _⟩
  set d := fusedAt K w g u with hd
  refine ⟨fun t ht s hs h => absurd (hv.2.1.2 h) (not_le.2 (hs.trans_lt ht)), hturned.2.2.2.2.1, fun hinj => ?_⟩
  have hne : (w.circular K u).data ≠ [] := by simp [Word.circular]
  obtain ⟨p, hp, hpT, e1, e2⟩ := N64_1Fin.minusStep d hu hR h0 hv.1 hone
  obtain ⟨s1, s2⟩ := N64_1Fin.signStep (w.circular K u) (Fusion.r d) hne (N51_1Fin.circ_off w K u)
    (fun t => ((N21_1Pair.ordered_cut_iff _ _ _).1 (hG.cut t).ord).1) hR hC p hp hpT
  obtain ⟨g1, g2⟩ := N64_1Fin.side_gaps hmark
  have hL : radialCoverTip (Fusion.r d).W (Fusion.time d) = radialCoverTip (Fusion.r d).W p + (Fusion.side d).sign * (2 * π) := by
    cases hs : Fusion.side d with
    | right => refine (s1 (g1 hs)).trans ?_; simp only [Side.sign]; push_cast; ring
    | left => refine (s2 (g2 hs)).trans ?_; simp only [Side.sign]; push_cast; ring
  exact ⟨hu, hR, h0, hv.1, hmark, hinj, hin, p, hp, hpT, e1, e2, hL⟩

/-- **65.2 from 60.4.** -/
theorem statement_of (h35 : Open35_3) (h47 : N47_2Fin.Statement) (h60 : N60_4Fin.Statement) (h64 : Open64_4) (h65 : Open65_1) : Statement := by
  intro K w u hK hw hu
  obtain ⟨hfam, -⟩ := N60_1Fin.family_ae h47 hK hw hu
  filter_upwards [good_ae h35 hK hw hu, N60_4Fin.good_ae h35 h47 (L := ∅) hK hw hu countable_empty (fun _ h => absurd h (notMem_empty _)),
    h60 K w u ∅ hK hw hu countable_empty (fun _ h => absurd h (notMem_empty _)), hfam.2.2, h64 K w u hK hw hu, h65 K w u hK hw hu]
    with g ⟨hbf, hside, hgood⟩ ⟨hG, hlate⟩ ⟨⟨s, I, T, hlap⟩, _⟩ hcm ⟨_, _, _, _, _, _, _, hmarks, _⟩ hpar
  set d := fusedAt K w g u with hd
  have h : Good d := hgood hlap.2.1.2.2.1
  obtain rfl := hside s I T hlap
  obtain ⟨h1, h2⟩ := old_sheets h hG hlap.1 fun a ha => by
    obtain ⟨b, hb, hb'⟩ := exists_between ha
    obtain ⟨v, hv, c, hc, hrep⟩ := hcm a b hb (hbf b hb')
    exact ⟨v, ⟨hv.1, hv.2.trans hb'⟩, c, hc, hrep, hlate c (Or.inr hc) v (hv.2.trans hb') hrep⟩
  exact ⟨h1, fun e => h.new_sheets (sheetStep d I T h hG.fused hlap (h2 _)) e (hmarks e).1 (hpar e)⟩

/-- **65.2, native and translated original boundary sheets**, from 35.3, 47.2, 59.1, 64.4 and 65.1. -/
theorem n65_2_of (h35 : Open35_3) (h47 : N47_2Fin.Statement) (h59 : N60_3Fin.Open59_1) (h64 : Open64_4) (h65 : Open65_1) :
    ∀ (K : ℝ) (w : Word) (u : ℂ) (_hK : narrow K) (_hw : w.branching K) (_hu : u ∈ H), ∀ᵐ g ∂w.field K, genuineSheets (fusedAt K w g u) :=
  statement_of h35 h47 (N60_4Fin.n60_4_of h35 h47 h59) h64 h65

example (h35 : Open35_3) (h47 : N47_2Fin.Statement) (h59 : N60_3Fin.Open59_1) (h64 : Open64_4) (h65 : Open65_1) : Statement :=
  n65_2_of h35 h47 h59 h64 h65

end IGBlueprint.Lib.N65_2Fin

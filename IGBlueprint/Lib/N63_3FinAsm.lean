import IGBlueprint.Lib.N63_3FinBExt
import IGBlueprint.Lib.N63_3FinBIdx
import IGBlueprint.Lib.N50_2FinErl
import IGBlueprint.Lib.N63_1Fin

/-!
# Node 63.3: the assembly over all targets

`goal_host`: the node from the comparison in one host (`HostStep`). The target `u` is fixed before the sample. The labels are typical targets of clean hosts
(50.2 `TypStep`, `ExStep`) other than `u`. By `TailStep` of 50.2 there is a curve `A g s` which begins with the stem of `u` and ends with the tail of the bank
of a late label; by `joins_ae` it is the completion of `u`; by 49.5 it is the bank of `u`. The stem of a label is used only for a label which is fixed before
the sample. `goal_of`: the node from the twelve steps.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N63_3Fin

open IGBlueprint IGBlueprint.Lib

variable {K : ℝ} {u : ℂ}

/-- A dense list without one point. -/
theorem list_off {z : SeedList} (hz : inHalf z) (u : ℂ) : ∃ z' : SeedList, inHalf z' ∧ ∀ i, z' i ∈ range z ∧ z' i ≠ u := by
  obtain ⟨z', h1, h2⟩ := N50_2Fin.mk_list (A := range z \ {u}) (sdiff_subset.trans hz.1.1) (fun y hy => by
    rw [mem_closure_iff]
    intro U hU hyU
    have h1 : IsOpen (U ∩ H) := hU.inter N1_1.isOpen_H
    have h2 : (U ∩ H ∩ {u}ᶜ).Nonempty := by
      have h3 : Dense ({u}ᶜ : Set ℂ) := dense_compl_singleton u
      exact h3.inter_open_nonempty _ h1 ⟨y, hyU, hy⟩
    obtain ⟨w, ⟨h3, h4⟩, h5⟩ := h2
    obtain ⟨x, ⟨h6, h7⟩, h8⟩ := mem_closure_iff.1 (hz.1.2 h4) _ (h1.inter isOpen_compl_singleton) ⟨⟨h3, h4⟩, h5⟩
    exact ⟨x, h6.1, h8, h7⟩) ((countable_range z).mono sdiff_subset)
  exact ⟨z', h1, fun i => ⟨(h2 i).1, (h2 i).2⟩⟩

/-- What is used about a label `q`. -/
def Gd (K : ℝ) (u q : ℂ) (g : HField) : Prop := ∀ s, (outwardArrival K .bare u (s.θ+π) g).regularHit ∧ Joins K u q g s

/-- **The labels**: typical targets, other than `u`, whose tails are the tails of the completion of `u`. -/
theorem labels (hB : BankStep) (hP : PlaneStep) (hR : ReturnStep) (hH : HostStep) (I : Inp) (I₁ : N63_1Fin.Statement) (I₂ : N62_6Fin.Goal62_6)
    (hK : narrow K) (hu : u ∈ H) : ∃ z : SeedList, inHalf z ∧ u ∉ range z ∧ ∀ i, ∀ᵐ g ∂Word.bare.field K, Gd K u (z i) g := by
  have e1 : ∀ z L R, Rays K z L R → N50_2Fin.Cln K z L R fun d => Gd K u d.q d.g := fun z L R hRy => by
    filter_upwards [joins_ae hB hP hR hH I I₁ I₂ hu K z L R hK hRy] with h a i j hc
    exact a i j hc
  have e2 : ∀ z L R, Rays K z L R → N50_2Fin.Cln K z L R fun d => ∀ᵐ g ∂Word.bare.field K, Gd K u d.q g := N50_2Fin.typStep I K (Gd K u) hK e1
  obtain ⟨z, hz, h1⟩ := N50_2Fin.exStep I K (fun q => ∀ᵐ g ∂Word.bare.field K, Gd K u q g) hK e2
  obtain ⟨z', h2, h3⟩ := list_off hz u
  refine ⟨z', h2, ?_, fun i => ?_⟩
  · rintro ⟨i, e⟩; exact (h3 i).2 e
  · obtain ⟨⟨j, e⟩, -⟩ := h3 i
    rw [← e]; exact h1 j

/-- **The bank is the completion**, at each target. -/
theorem bank_eq (hB : BankStep) (hP : PlaneStep) (hR : ReturnStep) (hH : HostStep) (I : Inp) (h50 : N57_2Fin.Used50_2) (I₁ : N63_1Fin.Statement)
    (I₂ : N62_6Fin.Goal62_6) (h49 : Dev49_5) (hK : narrow K) (hu : u ∈ H) : ∀ᵐ g ∂Word.bare.field K, ∀ s,
      (outwardArrival K .bare u (s.θ+π) g).regularHit ∧
        completed (outwardArrival K .bare u (s.θ+π) g) = (geometricBanks K .bare u g s).map (coverOut u) := by
  obtain ⟨z, hz, hn, h1⟩ := labels hB hP hR hH I I₁ I₂ hK hu
  have hE : ∀ i, earlyBanks K .bare (z i) := fun i => h50 K _ hK (hz.1.1 (mem_range_self i))
  obtain ⟨A, hA⟩ := N50_2Fin.tailStep I K z u hK hz hu hn hE
  have h2 := (h49 K .bare z u hK (Or.inl rfl) hz hu A hE (Or.inr hA)).2
  obtain ⟨j, hj⟩ := hA
  filter_upwards [h2, hj, ae_all_iff.2 h1, ae_all_iff.2 fun i => (hE i).2.2] with g g1 g2 g3 g4 s
  obtain ⟨n, -, g5⟩ := g2.exists
  obtain ⟨-, -, e1, -, -, p, hp, q, hq, e2, e3, -, -, e4, e5, -⟩ := g5 s
  refine ⟨(g3 (j n) s).1, ?_⟩
  refine Eq.trans ?_ (g1 s).symm
  refine ((g3 (j n) s).2 (A g s) p hp q hq e1 e2 e3 ?_ e5).symm
  have e6 := (g4 (j n)).2.2 s
  rw [show (bnk K (z (j n)) g s).through (frontier half) = _ from e6]; exact e4

/-- **Node 63.3 from the comparison in one host.** -/
theorem goal_host (hB : BankStep) (hP : PlaneStep) (hR : ReturnStep) (hH : HostStep) (I : Inp) (h50 : N57_2Fin.Used50_2) (I₁ : N63_1Fin.Statement)
    (I₂ : N62_6Fin.Goal62_6) (h49 : Dev49_5) : Goal := by
  intro K u hK hu
  have h1 := bank_eq hB hP hR hH I h50 I₁ I₂ h49 hK hu
  refine ⟨(h50 K u hK hu).1, fun s => ⟨⟨law_bare hK hu s, ?_⟩, fun h6 => ?_⟩⟩
  · have h2 := (law_bare hK hu s).2 (bare_range hK)
    have h3 := ae_imp_of_ae_restrict h2.2
    filter_upwards [h1, jump_bare hK hu (s.θ + π), h3] with g g1 g2 g3
    exact ⟨(g1 s).1, g2 (g1 s).1, (g3 (g1 s).1).1, (g1 s).2⟩
  · filter_upwards [h1, jump_bare hK hu (s.θ + π)] with g g1 g2
    exact idx_bare hK h6 (g1 s).1 (g2 (g1 s).1)

/-- **Node 63.3 from the twelve steps**, 50.2 (first clause), 62.6 and the inputs. -/
theorem goal_of (h1 : BankStep) (h2 : PlaneStep) (h3 : SwitchStep) (h4 : RecordStep) (h5 : ReturnStep) (h6 : CopyStep) (h7 : JointStep) (h8 : LandStep)
    (h9 : AgainstStep) (h10 : OrderStep) (h11 : LaunchStep) (h12 : FreshStep) (I : Inp) (h50 : N57_2Fin.Used50_2) (h626 : N62_6Fin.Goal62_6) : Goal :=
  goal_host h1 h2 h5 (hostStep_of h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12) I h50 (N63_1Fin.statement_inp I) h626 (N49_5Fin.n49_5_of I.h353)

end IGBlueprint.Lib.N63_3Fin

import IGBlueprint.Lib.N64_2FinExc
import IGBlueprint.Lib.N58_1Fin
import IGBlueprint.Lib.N49_4FinDefs
import IGBlueprint.Lib.N60_4FinSuf

/-!
# Node 64.2: the assembly of the steps

`statement_of`: the corrected statement from the steps of `Lib/N64_2FinDefs.lean`. Of 58.1 the proof from 35.3 is used.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N64_2Fin

open IGBlueprint IGBlueprint.Lib

/-- The cell of the reduction, for one field. -/
theorem reduces_of (sF : FrameStep) (sE : CellEqStep) {d : TargetFrame} {C : Chamber} {D₀ : RoundCell} {u : ℂ} (hK : narrow d.K)
    (he : d.e ∈ frontier half) (he0 : d.e ≠ pt 0) (hB : Banded d) (hs : d.surrounds C u) (hc : Celled d C D₀)
    (hA : Amb d.K d.w d.e u d.g (X d)) (h : Eqs d D₀ u) : reduces d u C D₀ := by
  obtain ⟨f1, f2, -, f4⟩ := sF d C D₀ u hK he he0 hA.hu hB hs hc
  obtain ⟨h0, h1, hp, h2, h3⟩ := h
  obtain ⟨e1, e2⟩ := sE d C D₀ u hK he he0 hB hs hc hA h0 h1 hp
  have hl : lead d D₀ = entered d C := by unfold lead entered; rw [f1]
  rw [hl] at h1 h3 e2
  exact ⟨hc.data, hc.fill, hc.crit, hc.drawn, f2, f4, e2, h1, e1, h2, h3⟩

/-- The past lies in the closed half-plane. -/
theorem inner_sub {K : ℝ} {b : Word} {q : ℂ} {h : HField} (hA : Inn K b q h) :
    (Fusion.past (fusedAt K b h q)).trace ⊆ closure half ∧ (Fusion.past (fusedAt K b h q)).start = pt 0 := by
  refine ⟨(N49_3Fin.halfStep (fusedAt K b h q) hA.1.hu hA.1.run).2.2, ?_⟩
  obtain ⟨t, -, h2⟩ := hA.2.2
  rw [← h2, N60_4Fin.part_start]
  exact hA.1.start

/-- **The first clause.** -/
theorem first_of (sA : FactStep) (sB : BandStep) (sM : MissStep) (sC : CellStep) (sN : MeasStep) (sF : FrameStep) (s1 : CutStep)
    (s2 : SideStep) (s3 : TailStep) (sE : CellEqStep) (h35 : Open35_3) {K : ℝ} {w : Word} {u : ℂ} (hK : narrow K) (hw : w.branching K)
    (hu : u ∈ H) {e : Sph} (he : e ∈ frontier half) (he0 : e ≠ pt 0) (hf : ¬ (wordAt K w e).filling K) :
    ∀ᵐ g ∂w.field K, reduction (TargetFrame.mk K w e g) u := by
  obtain ⟨D₀, hP⟩ := sC K w e u hK hw he he0 hu hf
  have hb : ∀ b : Word, b.filling K → b.branching K := fun b hb => N49_4Fin.filling_branching hK hb
  have hF := (sA h35 K w hK hw u hu).1 e he he0
  have hB := sB K w e hK hw he he0
  have hM := sM K w e u hK hw he he0 hu
  have key := hP.cond (Inn K) {g | let d := TargetFrame.mk K w e g
      (∃ C, d.surrounds C u) → Eqs d (D₀ g) u} (fun b q hf hq => (sA h35 K b hK (hb b hf) q hq).2 hf)
    (sN h35 K w e u D₀ hK hw he he0 hu hP) (by
      filter_upwards [hF, hB, hM, hP.cell] with g g1 g2 g3 g4
      intro d
      rintro ⟨C, hC⟩ hI -
      have hS : Setup (TargetFrame.mk K w e g) C (D₀ g) u := ⟨hK, he, he0, hw, g2, g3.1, hC, g4 C hC, g1, hI⟩
      obtain ⟨a1, a0⟩ := s1 _ _ _ _ hS
      have a2 := s2 _ _ _ _ hS a1
      exact fun _ => ⟨inner_sub hI, a1, a0, a2, s3 _ _ _ _ hS a1 a2⟩)
  filter_upwards [hF, hB, hM, hP.cell, key] with g g1 g2 g3 g4 g5
  exact ⟨g2.1, g2.2, g3.1, fun C hC => ⟨D₀ g, reduces_of sF sE hK he he0 g2 hC (g4 C hC) g1 (g5 ⟨C, hC⟩ ⟨C, hC⟩)⟩⟩

/-- **64.2, corrected, from the steps.** -/
theorem statement_of (sA : FactStep) (sB : BandStep) (sM : MissStep) (sC : CellStep) (sN : MeasStep) (sF : FrameStep) (s1 : CutStep)
    (s2 : SideStep) (s3 : TailStep) (sE : CellEqStep) (sW : WitStep) : Open35_3 → Fixed := by
  intro h35 K w u hK hw hu
  have h1 : ∀ e ∈ frontier half, e ≠ pt 0 → ¬ (wordAt K w e).filling K → ∀ᵐ g ∂w.field K, reduction (TargetFrame.mk K w e g) u :=
    fun e he he0 hf => first_of sA sB sM sC sN sF s1 s2 s3 sE h35 hK hw hu he he0 hf
  refine ⟨fun e he => h1 e he.1 he.2, fun E hE => ?_⟩
  have hmem := fun i => hE.1 (mem_range_self i)
  have h2 : ∀ᵐ g ∂w.field K, ∀ i, E i ≠ pt 0 → ¬ (wordAt K w (E i)).filling K → reduction (TargetFrame.mk K w (E i) g) u ∧
      Amb K w (E i) u g (targetBranch K w (E i) g) ∧ (let d := TargetFrame.mk K w (E i) g
       pt u ∉ d.toParent '' d.Z.rim) := ae_all_iff.2 fun i => by
    by_cases h0 : E i = pt 0
    · exact Eventually.of_forall fun g h => absurd h0 h
    by_cases hf : (wordAt K w (E i)).filling K
    · exact Eventually.of_forall fun g _ h => absurd hf h
    · filter_upwards [h1 (E i) (hmem i) h0 hf, (sA h35 K w hK hw u hu).1 (E i) (hmem i) h0, sM K w (E i) u hK hw (hmem i) h0 hu] with g hg hg' hg'' _ _
        using ⟨hg, hg', hg''.2⟩
  filter_upwards [h2, (N58_1Fin.n58_1_of h35 K w E hK hw hE).1 u hu] with g g1 ⟨_, a, b, hab, hi⟩
  obtain ⟨x, hx, i, hxi, h0, hf⟩ := exists_free (K := K) (w := w) hE hab
  have hw' := hi.2 (E i) ⟨⟨x, hx, hxi.symm⟩, i, rfl⟩
  obtain ⟨hr, r1, r2⟩ := g1 i h0 hf
  exact ⟨i, hw', hr, sW (TargetFrame.mk K w (E i) g) u (hmem i) h0 ⟨hr.1, hr.2.1⟩ r1 r2 hw'.2.2.1.1⟩

end IGBlueprint.Lib.N64_2Fin

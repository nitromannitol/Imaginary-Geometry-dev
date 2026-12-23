import IGBlueprint.Lib.N66_3FinUsdMst
import IGBlueprint.Lib.N66_3FinUsdMir
import IGBlueprint.Lib.N66_3FinUsdOld
import IGBlueprint.Lib.N64_6FinFot
import IGBlueprint.Lib.N64_6FinIng
import IGBlueprint.Lib.N64_5Fin
import IGBlueprint.Lib.N64_4Fin
import IGBlueprint.Lib.N57_2Fin
import IGBlueprint.Lib.N65_3FinRoo

/-!
# Node 66.3, used part: almost surely there is no double region

`root_of_fusion`: what holds at the fusions of one word with the side `s`, holds for the root law of the side `s`, if this side occurs. For the plain word
the first clause of 50.2 gives proper banks; these are the glued banks, so the cover is injective on them and there is no double region (`Dbl.not_inj`).
Both sides occur for the plain word (`side_occurs`). So there is no double region for both root laws, hence at each fusion of each branching word.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N66_3Fin

open IGBlueprint IGBlueprint.Lib
export IGBlueprint.Lib.N36_2Fin (Open35_3)
export IGBlueprint.Lib.N56_9Fin (fullLift properShape geometricBanks liftedGeometry)
open IGBlueprint.Lib.N64_6Fin (Base)
open IGBlueprint.Fusion (Y)
open IGBlueprint.Fusion (joined X)

variable {K : ℝ} {w : Word} {u : ℂ}

theorem I_mem : Complex.I ∈ H := by show (0:ℝ) < Complex.I.im; simp

/-- **From the fusions of a word to the root law of a side which occurs.** -/
theorem root_of_fusion (h35 : Open35_3) (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) {s : Side} {R : HField → Prop}
    (hm : NullMeasurableSet {h | R h} (s.rootLaw K)) (ho : ¬ ∀ᵐ g ∂w.field K, Fusion.side (fusedAt K w g u) ≠ s)
    (h : ∀ᵐ g ∂w.field K, Fusion.side (fusedAt K w g u) = s → R (Fusion.unsigned (fusedAt K w g u))) : ∀ᵐ h ∂s.rootLaw K, R h := by
  obtain ⟨Z, _, _, ζ, σ, D, hσ, G, hD, hd⟩ := N51_1Fin.lawStep h35 K w hK hw u hu
  obtain ⟨B, hB, hBm, hBe⟩ := hm.compl.exists_measurable_subset_ae_eq
  have hA : MeasurableSet (σ ⁻¹' {s}) := hσ (measurableSet_singleton s)
  have h1 := G.2.2.2.2 (σ ⁻¹' {s}) B hA hBm
  have h3 : NullMeasurableSet (ζ ⁻¹' (σ ⁻¹' {s})) (w.field K) := G.1.nullMeasurableSet_preimage hA
  have h0 : w.field K {g | ζ g ∈ σ ⁻¹' {s} ∧ Fusion.unsigned (fusedAt K w g u) ∈ B} = 0 := by
    have : ∀ᵐ g ∂w.field K, ¬ (ζ g ∈ σ ⁻¹' {s} ∧ Fusion.unsigned (fusedAt K w g u) ∈ B) := by
      filter_upwards [hD, h] with g h4 h5 h6
      exact hB h6.2 (h5 ((hd g h4).1.symm.trans h6.1))
    simpa only [ae_iff, not_not] using this
  have h2 : ∫⁻ g in ζ ⁻¹' (σ ⁻¹' {s}), (σ (ζ g)).rootLaw K B ∂w.field K = s.rootLaw K B * w.field K (ζ ⁻¹' (σ ⁻¹' {s})) := by
    rw [← setLIntegral_const]
    refine lintegral_congr_ae ((ae_restrict_iff'₀ h3).2 (ae_of_all _ fun g hg => ?_))
    have : σ (ζ g) = s := hg
    show (σ (ζ g)).rootLaw K B = _
    rw [this]
  rw [h0, h2] at h1
  rcases mul_eq_zero.1 h1.symm with h4 | h4
  · rw [ae_iff]; exact (measure_congr hBe).symm.trans h4
  · refine absurd ?_ ho
    have h5 : ∀ᵐ g ∂w.field K, ζ g ∉ σ ⁻¹' {s} := measure_eq_zero_iff_ae_notMem.1 h4
    filter_upwards [hD, h5] with g h6 h7 h8
    exact h7 ((hd g h6).1.trans h8)

/-- Without a double region the cover is injective on the joined band. -/
theorem inj_det {d : Fusion} (hb : Base d) (hg : N65_2Fin.Good d) (hg' : N60_4Fin.Good d) (hD : ¬ Dbl (Fusion.side d) (Y d)) :
    InjOn (coverDisk d.u) (joined d).occupied :=
  inj_of hb hg hD fun _ ha _ hb' ha1 hb1 e => old_inj hg' hb.oldShape ha hb' ha1 hb1 e

/-- The nodes which are used: 35.3, 47.2, 50.2 (first clause, the input of 57.2) and 63.7. -/
structure Inp : Prop where
  h35 : Open35_3
  h47 : N47_2Fin.Statement
  h50 : N57_2Fin.Used50_2
  h63 : N63_7Fin.Goal

namespace Inp

variable (hi : Inp)
include hi

theorem h57 : N57_2Fin.Statement := N57_2Fin.n57_2_of hi.h35 hi.h50
theorem h60 : N60_4Fin.Statement := N60_4Fin.n60_4_of hi.h35 hi.h47 N59_1Fin.n59_1
theorem h64 : N65_2Fin.Open64_4 := N64_4Fin.n64_4_of hi.h35 hi.h57 hi.h63
theorem h645 : N64_6Fin.Open64_5 := N64_5Fin.n64_5_of hi.h35 hi.h47 hi.h57 hi.h64

/-- The deterministic facts on the fusion. -/
theorem fact_ae (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) : ∀ᵐ g ∂w.field K,
    Base (fusedAt K w g u) ∧ N65_2Fin.Good (fusedAt K w g u) ∧ N60_4Fin.Good (fusedAt K w g u) := by
  filter_upwards [hi.h645 K w u hK hw hu, N64_6Fin.innerGraphStep hi.h35 hi.h57 K w u hK hw hu,
    N64_6Fin.footStep hi.h35 hi.h47 hi.h57 hi.h60 hi.h645 (N64_4Fin.nullStep hi.h35 (N64_4Fin.rootLift_of hi.h57) hi.h63) K w u hK hw hu,
    N64_5Fin.baseStep hi.h35 hi.h47 hi.h57 hi.h60 hi.h64 K w u hK hw hu,
    N60_4Fin.good_ae hi.h35 hi.h47 (L := ∅) hK hw hu countable_empty (fun c hc => absurd hc (notMem_empty c))] with g g1 g3 g5 g6 g7
  exact ⟨⟨g1, g3.1.1, g3.1.2.1, g3.1.2.2, g5⟩, g6.good, g7.1⟩

/-- **At the fusions of the plain word there is no double region.** -/
theorem bare_ae (hK : narrow K) : ∀ᵐ g ∂Word.bare.field K, ¬ Dbl (Fusion.side (fusedAt K .bare g Complex.I)) (Y (fusedAt K .bare g Complex.I)) := by
  filter_upwards [hi.fact_ae hK (N36_2Fin.bare_branching hK.1) I_mem, (hi.h50 K Complex.I hK I_mem).1.2.2] with g ⟨hb, hg, _⟩ h1 hD
  have h2 := h1.1.2.2.2.2
  have h3 := joined_encloses hb
  have e : joined (fusedAt K .bare g Complex.I) = geometricBanks K .bare Complex.I g :=
    N57_2Fin.banks_eq h3.1 h2.1.1 rfl rfl (X_ends hb).1 (h3.2.1.trans h2.1.2.1.symm)
  refine Dbl.not_inj hb hg hD ?_
  rw [e]; exact h2.2.2.1

/-- The lift of the root path is measurable. -/
theorem lift_meas (hK : narrow K) (s : Side) : AEMeasurable (fun h => fullLift K (s.rootWord K) Complex.I (rootSigned K 0 h)) (s.rootLaw K) := by
  obtain ⟨hE, hL, -⟩ := ((hi.h57 K hK).1 s Complex.I I_mem).1
  have h1 := hE.1.2.1
  rw [← hL.2, show -Complex.I⁻¹ = Complex.I by simp] at h1
  exact h1.comp_aemeasurable hL.1

/-- **For the root laws there is no double region.** -/
theorem root_ae (hK : narrow K) (s : Side) : ∀ᵐ h ∂s.rootLaw K, ¬ Dbl s (fullLift K (s.rootWord K) Complex.I (rootSigned K 0 h)) := by
  refine root_of_fusion hi.h35 hK (N36_2Fin.bare_branching hK.1) I_mem ?_ (side_occurs hi.h35 hK s) ?_
  · exact ((hi.lift_meas hK s).nullMeasurableSet_preimage (meas_dbl s)).compl
  · filter_upwards [hi.bare_ae hK] with g h1 h2
    rw [← h2]; exact h1

/-- **Almost surely there is no double region at a fusion.** -/
theorem dbl_ae (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) : ∀ᵐ g ∂w.field K, ¬ Dbl (Fusion.side (fusedAt K w g u)) (Y (fusedAt K w g u)) :=
  N65_3Fin.root_law hi.h35 hK hw hu (p := fun s h => ¬ Dbl s (fullLift K (s.rootWord K) Complex.I (rootSigned K 0 h))) fun s => hi.root_ae hK s

/-- **Almost surely the cover is injective on the joined band.** -/
theorem inj_ae (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) : ∀ᵐ g ∂w.field K,
    InjOn (coverDisk (fusedAt K w g u).u) (joined (fusedAt K w g u)).occupied :=
  (hi.fact_ae hK hw hu).mp ((hi.dbl_ae hK hw hu).mono fun _ hD h => inj_det h.1 h.2.1 h.2.2 hD)

end Inp

end IGBlueprint.Lib.N66_3Fin

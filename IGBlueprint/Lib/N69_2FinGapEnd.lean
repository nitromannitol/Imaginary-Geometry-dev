import IGBlueprint.Lib.N69_2FinGapRun

/-!
# Node 69.2: the step `GapStep`

`climb`: an event which is sure on the fibres of the banks under the conditional laws given a coarser record is almost sure.
**`gapStep_of_bank`**: `GapStep` from the inputs `N68_1Fin.Inps` and the step `BankStep`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N69_2Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N66_3Fin
open IGBlueprint.Lib.N47_2FinLaw
open IGBlueprint.Lib.N47_2Fin (gaps)

/-- **From the fibres to almost every field.** -/
theorem climb {P : Measure HField} [IsProbabilityMeasure P] {A B : Type} [MeasurableSpace A] [MeasurableSpace B] {Z : HField → A} {V : HField → B}
    {κ : A → Measure HField} {κ' : B → Measure HField} (hV : Given P V id κ') (hn : ∀ᵐ g ∂P, Given (κ' (V g)) Z id κ) {T : Set HField}
    (hT : NullMeasurableSet T P) (h : ∀ᵐ g₀ ∂P, ∀ᵐ g₁ ∂κ' (V g₀), ∀ᵐ g ∂κ (Z g₁), g ∈ T) : ∀ᵐ g ∂P, g ∈ T := by
  have hne : Nonempty HField := ⟨0⟩
  obtain ⟨T', -, hT', he⟩ := hT.exists_measurable_superset_ae_eq
  have h1 : ∀ᵐ g₀ ∂P, ∀ᵐ g ∂κ' (V g₀), g ∈ T := by
    filter_upwards [hn, h, given_fib hV he.mem_iff, ae_of_ae_map hV.1 hV.2.2.2.1] with g₀ a1 a2 a3 a4
    have hT1 : NullMeasurableSet T (κ' (V g₀)) := hT'.nullMeasurableSet.congr (by filter_upwards [a3] with g hg using propext hg)
    filter_upwards [a2, N64_6Fin.fam_fib (ι := Unit) a1 (T := fun _ => T) fun _ => hT1] with g₁ b1 b2 using b2 () b1
  filter_upwards [h1, N64_6Fin.fam_fib (ι := Unit) hV (T := fun _ => T) fun _ => hT] with g b1 b2 using b2 () b1

variable {K : ℝ} {w : Word} {u : ℂ}

/-- **The event of the pieces is almost sure.** -/
theorem evg_ae (I : N68_1Fin.Inps) (hB : BankStep) (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) (i : ℕ) : ∀ᵐ g ∂w.field K, g ∈ Evg K w u i := by
  have hprob : IsProbabilityMeasure (w.field K) := N7_1F.isProb_word K w
  have hsb : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  obtain ⟨⟨hZ, hX, hgeo⟩, -⟩ := I.h66 K w u hK hw hu
  obtain ⟨κ, hκ⟩ := N62_5Fin.exists_id hZ
  obtain ⟨vV, -, -, -, vG⟩ := vee_good (w := w) hK hw hu i
  obtain ⟨κ', hκ'⟩ := N62_5Fin.exists_id vV
  obtain ⟨q, T₀, Mr, s, b, hs, hsd, hq, hb, hbZ, hkb, hfib⟩ := fib_with I hK hw hu hZ hκ
  have hgd := gd_ae I hB hK hw hu
  have hnic : ∀ᵐ g ∂w.field K, Nic K w u g := by
    filter_upwards [hgd, hgeo, hfib] with g a1 a2 a3 using ⟨a1, a2.1.2.2.2.2.1.1, a3.2.occ, a3.1⟩
  have hne : Nonempty BankPair := ⟨geometricBanks K w u 0⟩
  have hneR : Nonempty (Bool × Rec) := ⟨vee K w u i 0⟩
  obtain ⟨b₀, hb₀, e₀⟩ := factor hZ vV (G := {g | Gd K w u g}) hgd fun g hg g' hg' e => vee_same hu hg hg' e i
  have hker := fib_kern hκ' hkb (p := b₀ ∘ b) (hb₀.comp hb) (by
    filter_upwards [hbZ, e₀] with g a1 a2
    show b₀ (b _) = _
    rw [a1, a2])
  have hnest := nest hκ hκ' hb₀ e₀
  refine climb hκ' hnest (evg_null hK hw hu hX i) ?_
  filter_upwards [hnic, vG κ' hκ', hker, fib_same hκ', fib_prob hκ', given_fib hκ' hnic, given_fib hκ' hkb.isOpen, fdC_fib hK hw hu i hκ', hnest,
    given_fib hκ' hfib] with g₀ a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
  by_cases hg₀ : g₀ ∈ Reg K w u
  · obtain ⟨hI, hG⟩ := a2 hg₀
    have hreg : ∀ᵐ g ∂κ' (vee K w u i g₀), Nic K w u g ∧ g ∈ Reg K w u ∧ vee K w u i g = vee K w u i g₀ := by
      filter_upwards [a4, a6] with g c1 c2
      refine ⟨c2, ?_, c1⟩
      by_contra hn
      have h1 := vee_out (i := i) hn
      rw [c1, vee_in hg₀] at h1
      exact absurd h1 (by simp)
    choose cd hcd using fun n : {n // ∃ c, Cds K w u i g₀ n c} => n.2
    have hm := ae_all_iff.2 fun n => mean_all hK hu hg₀ hreg hq a3.1 a3.2 a7 (a8 (hreg.mono fun g hg => hg.2.1)) hG (hcd n)
    filter_upwards [hreg, given_fib a9 hreg, given_fib a9 hm, a10] with g₁ c1 c2 c3 c4
    exact run_one hK hw hu hs hsd c4.2 c1.1 c1.2.1 a1 hg₀ c1.2.2 hI hG c2 hcd c3
  · have hreg : ∀ᵐ g ∂κ' (vee K w u i g₀), g ∉ Reg K w u := by
      filter_upwards [a4] with g c1 hn
      have h1 := vee_out (i := i) hg₀
      rw [← c1, vee_in hn] at h1
      exact absurd h1 (by simp)
    filter_upwards [given_fib a9 hreg] with g₁ c1
    filter_upwards [c1] with g d1 d2 using absurd d2 d1

/-- **`GapStep`** from the inputs and the step `BankStep`. -/
theorem gapStep_of_bank (I : N68_1Fin.Inps) (hB : BankStep) : GapStep := by
  intro K w u hK hw hu
  have hprob : IsProbabilityMeasure (w.field K) := N7_1F.isProb_word K w
  have hv : ∀ᵐ g ∂w.field K, ∀ i, g ∈ Reg K w u → Into (wkC K w u i g).1 (wkC K w u i g).2 ∧
      ∃ ν, GoodAt K ((stC K w u i g).word (dual K) 0 0, 0) (wkC K w u i g).1 (wkC K w u i g).2 ν := by
    refine ae_all_iff.2 fun i => ?_
    obtain ⟨vV, -, -, -, vG⟩ := vee_good (w := w) hK hw hu i
    obtain ⟨κ', hκ'⟩ := N62_5Fin.exists_id vV
    filter_upwards [vG κ' hκ'] with g h hg using ⟨(h hg).1, _, (h hg).2⟩
  filter_upwards [ae_all_iff.2 fun i => evg_ae I hB hK hw hu i, hv, ownStep hK hw hu] with g h1 h2 h3 _ l Ψ hS hU i hi _
  have hg : g ∈ Reg K w u := hS.hit
  obtain ⟨hI, ν, hG⟩ := h2 i hg
  have e : cpyN (low K w u g) i = i := min_eq_left hi
  have h4 := gap_of (i := i) hS hU (own_tri rfl (h3 hS.hit _ (min_le_right _ _))) hI hG (h1 i hg)
  rwa [e] at h4

end IGBlueprint.Lib.N69_2Fin

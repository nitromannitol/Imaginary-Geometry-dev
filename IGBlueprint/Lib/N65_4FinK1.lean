import IGBlueprint.Lib.N65_4FinIDefs
import IGBlueprint.Lib.N65_4FinAsm
import IGBlueprint.Lib.N57_2FinInC
import IGBlueprint.Lib.N51_1FinKrnOne

/-!
# Node 65.4, `RideStep`: `LowStep` and `DropStep`

`lowStep`: what holds at the root words holds at the next level (`N57_2Fin.avg_ae` and the law of the signed field).
`dropStep`: the unsigned field has the root law given the cut (`N51_1Fin.lawStep`), and the cut determines the time of the fusion (`cod_det`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N65_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (Open35_3)
open IGBlueprint.Lib.N49_2Fin (law_root meas_rs word_ok)

variable {K : ℝ} {w : Word} {u : ℂ}

theorem K_pos (hK : narrow K) : 0 < K := by linarith [hK.1]

/-- **`LowStep`.** -/
theorem lowStep (h35 : Open35_3) : LowStep := by
  intro K w u hK hw hu R hR
  exact N57_2Fin.avg_ae h35 hK hw hu (R := fun s h => R s (rootSigned K 0 h)) fun s => by
    have h1 := law_root (s := s) (K_pos hK) 0
    have h2 : ∀ᵐ g ∂(s.rootLaw K).map (rootSigned K 0), R s g := by rw [h1.2]; exact hR s
    exact ae_of_ae_map h1.1 h2

/-- The set of small times has probability below one. -/
theorem small_time (h35 : Open35_3) (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) :
    ∃ δ : ℝ≥0, 0 < δ ∧ w.field K {g | Fusion.time (fusedAt K w g u) ≤ δ} < 1 := by
  by_contra hn
  push Not at hn
  have := N7_1F.isProb_word K w
  have hT := (N51_1Fin.Tre.pth_of h35 hK hw hu).mT
  have h1 : ∀ n : ℕ, ∀ᵐ g ∂w.field K, Fusion.time (fusedAt K w g u) ≤ 1 / ((n : ℝ≥0) + 1) := fun n =>
    (prob_compl_eq_zero_iff₀ (nullMeasurableSet_le hT aemeasurable_const)).2 (le_antisymm prob_le_one (hn (1 / ((n : ℝ≥0) + 1)) (by positivity)))
  have h2 : ∀ᵐ g ∂w.field K, False := by
    filter_upwards [ae_all_iff.2 h1, N51_1Fin.Krn.tgt_ae h35 hK hw hu] with g a1 a2
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (NNReal.coe_pos.2 a2.val.1)
    have h3 := NNReal.coe_le_coe.2 (a1 n)
    push_cast at h3
    exact absurd h3 (not_le.2 hn)
  exact (h2.exists).elim fun _ h => h

/-- **The time of the fusion is a function of the cut.** -/
theorem time_code (h35 : Open35_3) (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) {Z : Type} [MeasurableSpace Z] [StandardBorelSpace Z]
    {ζ : HField → Z} (hζ : AEMeasurable ζ (w.field K)) {D : Set HField} (hD : ∀ᵐ g ∂w.field K, g ∈ D)
    (h : ∀ g ∈ D, ∀ g' ∈ D, ζ g = ζ g' → Fusion.past (fusedAt K w g u) = Fusion.past (fusedAt K w g' u)) :
    ∃ F : Z → ℝ≥0, Measurable F ∧ ∀ᵐ g ∂w.field K, F (ζ g) = Fusion.time (fusedAt K w g u) := by
  obtain ⟨ζ', hm, e⟩ := hζ
  obtain ⟨-, F, hF, hFe⟩ := recovers_of (P := w.field K) (f := fun g => Fusion.time (fusedAt K w g u)) hm (N51_1Fin.Tre.pth_of h35 hK hw hu).mT
    (G := {g | g ∈ D ∧ ζ g = ζ' g ∧ N51_1Fin.Krn.Tgt K w u g ∧ N51_1Fin.Krn.Mks (w.circular K u) (radialTarget K w u g)})
    (by filter_upwards [hD, e, N51_1Fin.Krn.tgt_ae h35 hK hw hu, N51_1Fin.Krn.mks_ae h35 hK hw hu] with g h1 h2 h3 h4 using ⟨h1, h2, h3, h4⟩)
    fun x hx y hy hxy => (N51_1Fin.Krn.cod_det hx.2.2.1 hy.2.2.1 hx.2.2.2 hy.2.2.2
      (h x hx.1 y hy.1 (hx.2.1.trans (hxy.trans hy.2.1.symm)))).1
  refine ⟨F, hF, ?_⟩
  filter_upwards [hFe, e] with g h1 h2
  rw [h2]; exact h1

/-- **The next level given the time of the fusion.** -/
theorem drop_le (h35 : Open35_3) (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) (δ : ℝ≥0) (B : Side → Set HField) :
    w.field K {g | Fusion.time (fusedAt K w g u) ≤ δ ∧ lowField (fusedAt K w g u) ∈ B (Fusion.side (fusedAt K w g u))} ≤
      w.field K {g | Fusion.time (fusedAt K w g u) ≤ δ} * max ((Side.left.rootWord K).field K (B .left)) ((Side.right.rootWord K).field K (B .right)) := by
  obtain ⟨Z, _, _, ζ, σ, D, hσ, G, hD, hd⟩ := N51_1Fin.lawStep h35 K w hK hw u hu
  obtain ⟨F, hF, hFe⟩ := time_code h35 hK hw hu G.1 hD fun g hg g' hg' e => ((hd g hg).2 g' hg' e).1
  set M := max ((Side.left.rootWord K).field K (B .left)) ((Side.right.rootWord K).field K (B .right)) with hM
  let E : Side → Set HField := fun s => rootSigned K 0 ⁻¹' toMeasurable ((s.rootWord K).field K) (B s)
  have hEm : ∀ s, MeasurableSet (E s) := fun s => (meas_rs K 0) (measurableSet_toMeasurable _ _)
  have hE : ∀ s : Side, s.rootLaw K (E s) ≤ M := fun s => by
    have h1 := law_root (s := s) (K_pos hK) 0
    rw [show s.rootLaw K (E s) = ((s.rootLaw K).map (rootSigned K 0)) (toMeasurable ((s.rootWord K).field K) (B s)) from
      (Measure.map_apply (meas_rs K 0) (measurableSet_toMeasurable _ _)).symm, h1.2, measure_toMeasurable]
    cases s
    · exact le_max_left _ _
    · exact le_max_right _ _
  let A : Set Z := F ⁻¹' Iic δ
  have hA : MeasurableSet A := hF measurableSet_Iic
  have hAs : ∀ s : Side, MeasurableSet (A ∩ σ ⁻¹' {s}) := fun s => hA.inter (hσ (measurableSet_singleton s))
  have key : ∀ s : Side, w.field K {g | ζ g ∈ A ∩ σ ⁻¹' {s} ∧ Fusion.unsigned (fusedAt K w g u) ∈ E s} ≤ w.field K (ζ ⁻¹' (A ∩ σ ⁻¹' {s})) * M := fun s => by
    rw [G.2.2.2.2 _ (E s) (hAs s) (hEm s)]
    have h3 : NullMeasurableSet (ζ ⁻¹' (A ∩ σ ⁻¹' {s})) (w.field K) := G.1.nullMeasurableSet_preimage (hAs s)
    calc ∫⁻ g in ζ ⁻¹' (A ∩ σ ⁻¹' {s}), (σ (ζ g)).rootLaw K (E s) ∂w.field K
        ≤ ∫⁻ _ in ζ ⁻¹' (A ∩ σ ⁻¹' {s}), M ∂w.field K := by
          refine lintegral_mono_ae ((ae_restrict_iff'₀ h3).2 (ae_of_all _ fun g hg => ?_))
          have : σ (ζ g) = s := hg.2
          rw [this]; exact hE s
      _ = _ := by rw [lintegral_const, Measure.restrict_apply_univ, mul_comm]
  have hsub : {g | Fusion.time (fusedAt K w g u) ≤ δ ∧ lowField (fusedAt K w g u) ∈ B (Fusion.side (fusedAt K w g u))} ≤ᵐ[w.field K]
      ({g | ζ g ∈ A ∩ σ ⁻¹' {Side.left} ∧ Fusion.unsigned (fusedAt K w g u) ∈ E .left} ∪
        {g | ζ g ∈ A ∩ σ ⁻¹' {Side.right} ∧ Fusion.unsigned (fusedAt K w g u) ∈ E .right} : Set HField) := by
    filter_upwards [hD, hFe] with g h1 h2 h3
    have e := (hd g h1).1
    have h4 : ζ g ∈ A := by show F (ζ g) ≤ δ; rw [h2]; exact h3.1
    have h5 : Fusion.unsigned (fusedAt K w g u) ∈ E (Fusion.side (fusedAt K w g u)) := subset_toMeasurable _ _ h3.2
    rw [← e] at h5
    rcases hs : σ (ζ g) with _ | _
    · rw [hs] at h5; exact Or.inl ⟨⟨h4, hs⟩, h5⟩
    · rw [hs] at h5; exact Or.inr ⟨⟨h4, hs⟩, h5⟩
  have htot : w.field K (ζ ⁻¹' (A ∩ σ ⁻¹' {Side.left})) + w.field K (ζ ⁻¹' (A ∩ σ ⁻¹' {Side.right})) ≤ w.field K {g | Fusion.time (fusedAt K w g u) ≤ δ} := by
    rw [← measure_union₀ (G.1.nullMeasurableSet_preimage (hAs .right)) (Disjoint.aedisjoint (Set.disjoint_left.2 fun g h1 h2 => by
      have a1 : σ (ζ g) = .left := h1.2
      have a2 : σ (ζ g) = .right := h2.2
      rw [a1] at a2; cases a2))]
    refine measure_mono_ae ?_
    filter_upwards [hFe] with g h2 h3
    show _ ≤ δ
    rw [← h2]
    rcases h3 with h3 | h3 <;> exact h3.1
  calc _ ≤ _ := measure_mono_ae hsub
    _ ≤ _ := measure_union_le _ _
    _ ≤ _ := add_le_add (key .left) (key .right)
    _ = _ := (add_mul _ _ _).symm
    _ ≤ _ := by gcongr

/-- **`DropStep`.** -/
theorem dropStep (h35 : Open35_3) : DropStep := by
  intro K hK
  have hI : Complex.I ∈ H := by show 0 < Complex.I.im; simp
  have hw : ∀ s : Side, (s.rootWord K).branching K := fun s => (word_ok hK).1
  obtain ⟨a, ha, h1⟩ := small_time h35 hK (hw .left) hI
  obtain ⟨b, hb, h2⟩ := small_time h35 hK (hw .right) hI
  refine ⟨min a b, lt_min ha hb, _, max_lt h1 h2, fun s B => (drop_le h35 hK (hw s) hI (min a b) B).trans ?_⟩
  gcongr
  cases s
  · exact le_max_of_le_left (measure_mono fun g (hg : _ ≤ min a b) => hg.trans (min_le_left _ _))
  · exact le_max_of_le_right (measure_mono fun g (hg : _ ≤ min a b) => hg.trans (min_le_right _ _))

end IGBlueprint.Lib.N65_4Fin

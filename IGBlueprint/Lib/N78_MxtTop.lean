import IGBlueprint.Lib.N78_MxtPrt

/-!
# Node 78.1: `TipStep`, the Markov property in the lens of the tip of the stub

The chords in the lenses of `F` are independent (`split_law`), the stub and the chords fix each other (`stub_of_chords`, `chords_of_stub`), so `rest_law` applies.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N78_Mxt

open IGBlueprint IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N78_Muf

theorem exists_j {F B : Curve} (G : Good F B) {m₀ : ℕ} (hm : m₀ ∈ lensIdx F) :
    ∃ j : Sph → Sph, Measurable j ∧ ∀ x ∈ half, j (atInfinity (lensAt F m₀).project x) = x :=
  have h : InjOn (atInfinity (lensAt F m₀).project) half ∧ ContinuousOn (atInfinity (lensAt F m₀).project) half := proj_facts G.ov ⟨m₀, hm⟩
  exists_read h.1 h.2

theorem Yf_meas {M : Measure Curve} {s : ℝ} {F : Curve} {m₀ : ℕ} {j : Sph → Sph} (mj : Measurable j) (mC : AEMeasurable (chd F m₀) M)
    (mS : AEMeasurable (fun B => orderedPrefix B s) M) : AEMeasurable (Yf F m₀ s j) M := by
  have h : AEMeasurable (fun B => (chd F m₀ B, j (orderedPrefix B s).finish)) M := mC.prodMk (mj.comp_aemeasurable (fin_meas mS))
  have h2 := through_meas.comp_aemeasurable h
  exact h2

/-- `rest_law` for the chords. -/
theorem core {p : PairParameters} (hp : p.good) {s : ℝ} {F : Curve} {M : Measure Curve} [IsProbabilityMeasure M] (hpc : pairComponents p.swap F M)
    (mS : AEMeasurable (fun B => orderedPrefix B s) M) {m₀ : ℕ} (hm : m₀ ∈ lensIdx F) (aG : ∀ᵐ B ∂M, B ∈ {B | Good F B}) {j : Sph → Sph}
    (mj : Measurable j) (hj : ∀ x ∈ half, j (atInfinity (lensAt F m₀).project x) = x) :
    ∃ L : Kernel Curve Curve, IsMarkovKernel L ∧
      AEMeasurable (fun B => (chd F m₀ B).after (Yf F m₀ s j B)) (M.restrict {B | TipIn F m₀ (orderedPrefix B s)}) ∧
      (∀ᵐ B ∂M, B ∈ {B | TipIn F m₀ (orderedPrefix B s)} → L (orderedPrefix B s) =
        chordIn (StrongMarkov.segChart (Yf F m₀ s j B)) p.q (StrongMarkov.segWord p.swap.word (Yf F m₀ s j B))) ∧
      ∀ Φ : Curve × (ℕ → Curve) × Curve → ℝ≥0∞, Measurable Φ →
        ∫⁻ B in {B | TipIn F m₀ (orderedPrefix B s)}, Φ (orderedPrefix B s, laterT F m₀ B, (chd F m₀ B).after (Yf F m₀ s j B)) ∂M =
          ∫⁻ B in {B | TipIn F m₀ (orderedPrefix B s)}, ∫⁻ l, ∫⁻ c, Φ (orderedPrefix B s, l, c) ∂L (orderedPrefix B s) ∂laterLaw p F m₀ ∂M := by
  have hC : StandardBorelSpace Curve := N56_3Fin.borel_curve
  have hF : Full F := hpc.1
  obtain ⟨B₀, G₀⟩ := aG.exists
  obtain ⟨mX, mC, mV, hpr, law⟩ := law_parts hpc hm (irr G₀ hm)
  have hw := swap_weights hp
  have mY := Yf_meas (s := s) mj mC mS
  exact rest_law (S := fun B => orderedPrefix B s) (T := {B | TipIn F m₀ (orderedPrefix B s)}) (G := {B | Good F B})
    ⟨hp.1.1, hp.1.2.le⟩ (N37_3.adjacent_ready hw.1 hw.2) (adj_sumL hw.1) (adj_sumR hw.2) mX mC mV mS mY (tip_meas mS F m₀) law aG
    (fun B G hT => geo_head hF hm hj G hT) (fun B _ B' _ hT e => by rw [mem_ofPred_eq] at hT ⊢; exact e ▸ hT)
    (fun B G B' G' hT hX hP => geo_one hF hm hj G G' hT hX hP) (fun B G B' G' hT e => geo_two hF hm hj G G' hT e)

/-! ### The theorem -/

theorem tipStep : TipStep := by
  intro p hp s F M _ hF hpc hB mS m₀ hm
  have aG : ∀ᵐ B ∂M, B ∈ {B | Good F B} := by
    filter_upwards [hB, hpc.2.2.2] with B h1 h2
    exact ⟨h2.1, h1.1, h1.2.1⟩
  obtain ⟨B₀, G₀⟩ := aG.exists
  obtain ⟨j, mj, hj⟩ := exists_j G₀ hm
  obtain ⟨L, hL, m1, h1, h2⟩ := core hp hpc mS hm aG mj hj
  have mT := tip_meas mS F m₀
  have hfull : Full F := hpc.1
  have ae2 : ∀ᵐ B ∂(M.restrict {B | TipIn F m₀ (orderedPrefix B s)}), (chd F m₀ B).after (Yf F m₀ s j B) = restT F m₀ (orderedPrefix B s) B := by
    rw [ae_restrict_iff'₀ mT]
    exact aG.mono fun B G hT => by rw [Yf_eq hfull hm hj G hT]; rfl
  refine ⟨L, hL, mT, m1.congr ae2, ?_, fun Φ mΦ => ?_⟩
  · filter_upwards [h1, aG] with B h G hT
    rw [h hT, Yf_eq hfull hm hj G hT]; rfl
  · rw [← lintegral_congr_ae (ae2.mono fun B h => congrArg (fun c => Φ (orderedPrefix B s, laterT F m₀ B, c)) h)]
    exact h2 Φ mΦ

end IGBlueprint.Lib.N78_Mxt

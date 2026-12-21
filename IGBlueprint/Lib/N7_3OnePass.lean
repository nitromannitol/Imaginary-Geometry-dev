import IGBlueprint.Lib.N7_3Geometry

/-!
# Node 7.3, Module 4: Single-pass induction (`good` and `Pass.fresh`)

Proves:
1. `lintegral_comp_of_given`: general disintegration identity `∫⁻ ω, f (F ω, G ω) ∂P =
   ∫⁻ ω, (∫⁻ y, f (F ω, y) ∂K (F ω)) ∂P` from `Given P F G K` via `Measure.ext_prod` +
   `Measure.lintegral_compProd`.
2. `given_map_deterministic`: pushing `Given` forward under a fiberwise measurable map `T x`.
3. `given_step_active`: pushing `Given` forward across one `Cursor.step` (splitting into the
   `¬ w.ready` connect branch via `hasLawOn_translate_word` and the `w.ready` active branch via
   `active_step_disintegration.1`).
4. `one_pass_good_and_fresh`: simultaneous induction on `n : ℕ` proving `Pass.fresh` at every step,
   `CursorGeom`, deterministic termination within `data.n + 1` steps, `p.good`, the `u ≥ 0 →
   remaining = 0` vanishing property, and the terminal `Pass.fresh.2` via countable partition over
   `p.length = N + 1`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N7_3OnePass

open IGBlueprint InteractingSLE LQGMetric
open IGBlueprint.Lib IGBlueprint.Lib.N7_3Base IGBlueprint.Lib.N7_3ActiveStep IGBlueprint.Lib.N7_3Geometry

/-! ### 0. Null-measurable indicator integration helpers -/

theorem lintegral_indicator_one_of_nullMeasurableSet {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : Set Ω} (hS : NullMeasurableSet S μ) :
    ∫⁻ ω, S.indicator (1 : Ω → ℝ≥0∞) ω ∂μ = μ S := by
  obtain ⟨T, hTm, hTae⟩ := hS
  rw [measure_congr hTae, ← lintegral_indicator_one hTm]
  exact lintegral_congr_ae (hTae.mono fun ω hω => by
    change S.indicator (1 : Ω → ℝ≥0∞) ω = T.indicator 1 ω
    by_cases h : ω ∈ S
    · have hT : ω ∈ T := by simpa [h] using hω
      simp [h, hT]
    · have hT : ω ∉ T := by simpa [h] using hω
      simp [h, hT])

theorem setLIntegral_eq_lintegral_indicator_of_nullMeasurableSet {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} {S : Set Ω} (hS : NullMeasurableSet S μ) (f : Ω → ℝ≥0∞) :
    ∫⁻ ω in S, f ω ∂μ = ∫⁻ ω, S.indicator f ω ∂μ := by
  obtain ⟨T, hTm, hTae⟩ := hS
  rw [setLIntegral_congr hTae, ← lintegral_indicator hTm]
  exact lintegral_congr_ae (hTae.mono fun ω hω => by
    by_cases h : ω ∈ S
    · have hT : ω ∈ T := by simpa [h] using hω
      simp [h, hT]
    · have hT : ω ∉ T := by simpa [h] using hω
      simp [h, hT])

/-! ### 1. Disintegration utility for `Given` -/

/-- General Fubini/disintegration identity from `Given P F G K`: for any measurable `f : X × Y → ℝ≥0∞`,
`∫⁻ ω, f (F ω, G ω) ∂P = ∫⁻ ω, (∫⁻ y, f (F ω, y) ∂K (F ω)) ∂P`. -/
theorem lintegral_comp_of_given {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] {P : Measure Ω} [IsFiniteMeasure P]
    {F : Ω → X} {G : Ω → Y} {K : X → Measure Y}
    (hG : Given P F G K) {f : X × Y → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, f (F ω, G ω) ∂P = ∫⁻ ω, (∫⁻ y, f (F ω, y) ∂K (F ω)) ∂P := by
  by_cases hP0 : P = 0
  · simp [hP0]
  have hF := hG.1
  have hGm := hG.2.1
  have hKm := hG.2.2.1
  have hKprob := hG.2.2.2.1
  have hrect := hG.2.2.2.2
  let F' := hF.mk F
  let G' := hGm.mk G
  have hF'm : Measurable F' := hF.measurable_mk
  have hG'm : Measurable G' := hGm.measurable_mk
  have hF'ae : F =ᵐ[P] F' := hF.ae_eq_mk
  have hG'ae : G =ᵐ[P] G' := hGm.ae_eq_mk
  have hmap_eq : P.map F = P.map F' := Measure.map_congr hF'ae
  have hKm' : AEMeasurable K (P.map F') := hmap_eq ▸ hKm
  let K' := hKm'.mk K
  have hK'm : Measurable K' := hKm'.measurable_mk
  have hK'ae : K =ᵐ[P.map F'] K' := hKm'.ae_eq_mk
  have hK'prob : ∀ᵐ x ∂P.map F', IsProbabilityMeasure (K' x) := by
    filter_upwards [hmap_eq ▸ hKprob, hK'ae] with x h1 h2
    rwa [← h2]
  -- Pick a fallback probability measure `μ₀ : Measure Y` from the non-null measure `P.map F'`!
  have hPF_ne : P.map F' ≠ 0 := by
    intro h0
    have : P univ = 0 := by
      have := congrArg (fun m : Measure X => m univ) h0
      rw [Measure.map_apply hF'm MeasurableSet.univ, preimage_univ] at this
      exact this
    exact hP0 (Measure.measure_univ_eq_zero.1 this)
  have hex_prob : ∃ x₀ : X, IsProbabilityMeasure (K' x₀) := by
    by_contra hnone; push_neg at hnone
    have hnull : (P.map F') univ = 0 := by
      have : ∀ᵐ x ∂P.map F', False := hK'prob.mono fun x hx => hnone x hx
      rw [ae_iff] at this; simpa using this
    exact hPF_ne (Measure.measure_univ_eq_zero.1 hnull)
  obtain ⟨x₀, hx₀⟩ := hex_prob
  -- Define a genuine `IsMarkovKernel` `κ : Kernel X Y` agreeing with `K` a.e. under `P.map F'`!
  let S_prob : Set X := {x | K' x univ = 1}
  have hS_m : MeasurableSet S_prob :=
    measurableSet_eq_fun ((Measure.measurable_coe MeasurableSet.univ).comp hK'm) measurable_const
  let κ_fn : X → Measure Y := fun x => if x ∈ S_prob then K' x else K' x₀
  have hκ_m : Measurable κ_fn := Measurable.ite hS_m hK'm measurable_const
  let κ : ProbabilityTheory.Kernel X Y := ⟨κ_fn, hκ_m⟩
  haveI : ProbabilityTheory.IsMarkovKernel κ := ⟨fun x => ⟨by
    show κ_fn x univ = 1
    dsimp only [κ_fn]; split_ifs with hx
    · exact hx
    · exact hx₀.measure_univ⟩⟩
  have hκ_ae : ∀ᵐ x ∂P.map F', κ x = K x := by
    filter_upwards [hK'prob, hK'ae] with x h1 h2
    have hxS : x ∈ S_prob := h1.measure_univ
    show κ_fn x = K x
    simp [κ_fn, hxS, h2]
  -- Compare `μ_joint = P.map (fun ω => (F' ω, G' ω))` with `ν_joint = (P.map F').compProd κ`!
  haveI : IsFiniteMeasure (P.map F') := Measure.isFiniteMeasure_map P F'
  haveI : IsFiniteMeasure (P.map (fun ω => (F' ω, G' ω))) :=
    Measure.isFiniteMeasure_map P (fun ω => (F' ω, G' ω))
  have hjoint_eq : P.map (fun ω => (F' ω, G' ω)) = (P.map F').compProd κ := by
    refine Measure.ext_prod fun A B hA hB => ?_
    rw [Measure.map_apply (hF'm.prodMk hG'm) (hA.prod hB), Measure.compProd_apply_prod hA hB]
    have hpre_ae : (fun ω => F' ω ∈ A ∧ G' ω ∈ B) =ᵐ[P] (fun ω => F ω ∈ A ∧ G ω ∈ B) := by
      filter_upwards [hF'ae, hG'ae] with ω h1 h2; simp [h1, h2]
    have h1 : P ((fun ω => (F' ω, G' ω)) ⁻¹' (A ×ˢ B)) = P {ω | F ω ∈ A ∧ G ω ∈ B} :=
      measure_congr hpre_ae
    rw [h1, hrect A B hA hB]
    have h2 : ∫⁻ x in A, κ x B ∂P.map F' = ∫⁻ ω in F' ⁻¹' A, κ (F' ω) B ∂P :=
      setLIntegral_map hA ((Measure.measurable_coe hB).comp hκ_m) hF'm
    rw [h2]
    have hset_ae : (F ⁻¹' A : Set Ω) =ᵐ[P] (F' ⁻¹' A : Set Ω) := by
      filter_upwards [hF'ae] with ω h1; show (F ω ∈ A) = (F' ω ∈ A); rw [h1]
    rw [setLIntegral_congr hset_ae]
    refine setLIntegral_congr_fun_ae (hF'm hA) ?_
    have hκ_P : ∀ᵐ ω ∂P, κ (F' ω) = K (F' ω) := ae_of_ae_map hF'm.aemeasurable hκ_ae
    filter_upwards [hκ_P, hF'ae] with ω h1 h2 _
    rw [h1, h2]
  -- Now evaluate both sides via `hjoint_eq` and `Measure.lintegral_compProd`!
  have hLHS : ∫⁻ ω, f (F ω, G ω) ∂P = ∫⁻ p, f p ∂(P.map (fun ω => (F' ω, G' ω))) := by
    rw [lintegral_map hf (hF'm.prodMk hG'm)]
    refine lintegral_congr_ae ?_
    filter_upwards [hF'ae, hG'ae] with ω h1 h2; rw [h1, h2]
  rw [hLHS, hjoint_eq, Measure.lintegral_compProd hf]
  rw [lintegral_map (hf.lintegral_kernel_prod_right') hF'm]
  refine lintegral_congr_ae ?_
  have hκ_P : ∀ᵐ ω ∂P, κ (F' ω) = K (F' ω) := ae_of_ae_map hF'm.aemeasurable hκ_ae
  filter_upwards [hκ_P, hF'ae] with ω h1 h2
  rw [h1, h2]

/-- Pushing `Given` forward through a deterministic fiberwise measurable map `T : X → Y → Z`
whose fiber pushforwards match `K' (φ x)`. -/
theorem given_map_deterministic {Ω X Y X' Z : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace X'] [MeasurableSpace Z]
    {P : Measure Ω} [IsFiniteMeasure P]
    {F : Ω → X} {G : Ω → Y} {K : X → Measure Y}
    (hG : Given P F G K)
    {φ : X → X'} (hφ : Measurable φ)
    {T : X → Y → Z} (hT : Measurable (Function.uncurry T))
    {K' : X' → Measure Z} (hK'm : AEMeasurable K' (P.map (φ ∘ F)))
    (hK'prob : ∀ᵐ x' ∂P.map (φ ∘ F), IsProbabilityMeasure (K' x'))
    (hlaw : ∀ᵐ x ∂P.map F, (K x).map (T x) = K' (φ x)) :
    Given P (φ ∘ F) (fun ω => T (F ω) (G ω)) K' := by
  have hF' : AEMeasurable (φ ∘ F) P := hφ.comp_aemeasurable hG.1
  have hG' : AEMeasurable (fun ω => T (F ω) (G ω)) P :=
    hT.comp_aemeasurable (hG.1.prodMk hG.2.1)
  refine ⟨hF', hG', hK'm, hK'prob, fun A B hA hB => ?_⟩
  have hset_m : MeasurableSet ((φ ⁻¹' A ×ˢ univ) ∩ (Function.uncurry T ⁻¹' B)) :=
    ((hφ hA).prod MeasurableSet.univ).inter (hT hB)
  have h1 : P {ω | φ (F ω) ∈ A ∧ T (F ω) (G ω) ∈ B} =
      ∫⁻ ω, ((φ ⁻¹' A ×ˢ univ) ∩ (Function.uncurry T ⁻¹' B)).indicator 1 (F ω, G ω) ∂P := by
    have hpre : (fun ω => (F ω, G ω)) ⁻¹' ((φ ⁻¹' A ×ˢ univ) ∩ (Function.uncurry T ⁻¹' B)) =
        {ω | φ (F ω) ∈ A ∧ T (F ω) (G ω) ∈ B} := by ext ω; simp
    rw [← hpre]
    have hind : (fun ω => ((φ ⁻¹' A ×ˢ univ) ∩ (Function.uncurry T ⁻¹' B)).indicator (1 : X × Y → ℝ≥0∞) (F ω, G ω)) =
        ((fun ω => (F ω, G ω)) ⁻¹' ((φ ⁻¹' A ×ˢ univ) ∩ (Function.uncurry T ⁻¹' B))).indicator 1 := by
      ext ω; by_cases h : (F ω, G ω) ∈ (φ ⁻¹' A ×ˢ univ) ∩ (Function.uncurry T ⁻¹' B) <;> simp [h]
    rw [hind, lintegral_indicator_one_of_nullMeasurableSet ((hG.1.prodMk hG.2.1).nullMeasurable hset_m)]
  rw [h1, lintegral_comp_of_given hG (measurable_const.indicator hset_m)]
  have hae : ∀ᵐ ω ∂P, (K (F ω)).map (T (F ω)) = K' (φ (F ω)) := ae_of_ae_map hG.1 hlaw
  have heq : (fun ω => ∫⁻ y, ((φ ⁻¹' A ×ˢ univ) ∩ (Function.uncurry T ⁻¹' B)).indicator 1 (F ω, y) ∂K (F ω)) =ᵐ[P]
      ((φ ∘ F) ⁻¹' A).indicator (fun ω => K' (φ (F ω)) B) := by
    filter_upwards [hae] with ω hω
    by_cases hAω : φ (F ω) ∈ A
    · rw [Set.indicator_of_mem hAω]
      have hpre : (fun y => ((φ ⁻¹' A ×ˢ univ) ∩ (Function.uncurry T ⁻¹' B)).indicator (1 : X × Y → ℝ≥0∞) (F ω, y)) =
          (T (F ω) ⁻¹' B).indicator 1 := by
        ext y; by_cases hy : T (F ω) y ∈ B <;> simp [hAω, hy]
      rw [hpre, lintegral_indicator (hT.of_uncurry_left hB)]
      simp only [Pi.one_apply, lintegral_const, one_mul]
      rw [← Measure.map_apply hT.of_uncurry_left hB, hω]
    · rw [Set.indicator_of_notMem hAω]
      have h0 : (fun y => ((φ ⁻¹' A ×ˢ univ) ∩ (Function.uncurry T ⁻¹' B)).indicator (1 : X × Y → ℝ≥0∞) (F ω, y)) =
          fun _ => 0 := by ext y; simp [hAω]
      rw [h0, lintegral_zero]
  rw [lintegral_congr_ae heq]
  have hmk : ((φ ∘ F) ⁻¹' A : Set Ω) =ᵐ[P] ((hF'.mk (φ ∘ F)) ⁻¹' A : Set Ω) := by
    filter_upwards [hF'.ae_eq_mk] with ω hω; show (φ (F ω) ∈ A) = (hF'.mk (φ ∘ F) ω ∈ A); rw [hω]
  rw [← setLIntegral_congr hmk, ← lintegral_indicator (hF'.measurable_mk hA)]
  refine lintegral_congr_ae ?_
  filter_upwards [hF'.ae_eq_mk] with ω hω
  by_cases h : φ (F ω) ∈ A <;> simp [h, ← hω]

/-- Restricting a `Given P F G K` to a measurable event `E` determined by `F` (`E = F ⁻¹' S`)
preserves `Given` on `P.restrict E`. -/
theorem given_restrict_preimage {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] {P : Measure Ω} [IsFiniteMeasure P]
    {F : Ω → X} {G : Ω → Y} {K : X → Measure Y}
    (hG : Given P F G K) {S : Set X} (hS : MeasurableSet S) :
    Given (P.restrict (F ⁻¹' S)) F G K := by
  have hF := hG.1.mono_measure Measure.restrict_le_self
  have hGm := hG.2.1.mono_measure Measure.restrict_le_self
  have hmap_le : (P.restrict (F ⁻¹' S)).map F ≤ P.map F :=
    Measure.le_iff.2 fun T hT => by
      rw [Measure.map_apply_of_aemeasurable hF hT, Measure.map_apply_of_aemeasurable hG.1 hT]
      exact Measure.restrict_le_self _
  refine ⟨hF, hGm, hG.2.2.1.mono_measure hmap_le, hG.2.2.2.1.filter_mono (Measure.ae_mono hmap_le),
    fun A B hA hB => ?_⟩
  rw [Measure.restrict_apply₀' (hG.1.nullMeasurable hS)]
  have h1 := hG.2.2.2.2 (A ∩ S) B (hA.inter hS) hB
  have heq_set : {ω | F ω ∈ A ∧ G ω ∈ B} ∩ F ⁻¹' S = {ω | F ω ∈ A ∩ S ∧ G ω ∈ B} := by
    ext ω; simp [and_assoc, and_comm]
  rw [heq_set, h1, Measure.restrict_restrict₀' (hG.1.nullMeasurable hS)]
  rfl

/-- Congruence of `Given` under a.e. equality of `F` and `G`. -/
theorem given_congr_ae {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] {P : Measure Ω} {F F' : Ω → X} {G G' : Ω → Y} {K : X → Measure Y}
    (hG : Given P F G K) (hF : F =ᵐ[P] F') (hGe : G =ᵐ[P] G') :
    Given P F' G' K := by
  have hmap : P.map F' = P.map F := Measure.map_congr hF.symm
  refine ⟨hG.1.congr hF, hG.2.1.congr hGe, hmap ▸ hG.2.2.1, hmap ▸ hG.2.2.2.1, fun A B hA hB => ?_⟩
  have h1 : {ω | F' ω ∈ A ∧ G' ω ∈ B} =ᵐ[P] {ω | F ω ∈ A ∧ G ω ∈ B} := by
    filter_upwards [hF, hGe] with ω h1 h2; exact propext (by simp [h1, h2])
  have h2 : (F' ⁻¹' A : Set Ω) =ᵐ[P] (F ⁻¹' A : Set Ω) := by
    filter_upwards [hF] with ω h1; exact propext (by simp [h1])
  rw [measure_congr h1, hG.2.2.2.2 A B hA hB, setLIntegral_congr h2]
  refine setLIntegral_congr_fun_ae (hG.1.nullMeasurable hA) ?_
  filter_upwards [hF] with ω h1 _; rw [h1]

/-- Any `E_n = {done_n = false}` carrying a `Given` with `hGn` is `NullMeasurableSet` when `done_n` is
`AEMeasurable` on `P` (via `hcode_ae`). -/
theorem nullMeasurableSet_done_false {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {F : Ω → Pass} {n : ℕ}
    (hdone_ae : AEMeasurable (fun ω => ((F ω).cursor n).done) P) :
    NullMeasurableSet {ω | ((F ω).cursor n).done = false} P :=
  hdone_ae.nullMeasurable (measurableSet_singleton false)

/-- Countable dense enumeration of `ℚ × ℚ₊` in `QuantumZipper.H`. -/
def qH (m : ℕ) : ℂ :=
  ((Encodable.decode (α := ℚ) (Nat.unpair m).1 |>.getD 0 : ℚ) : ℝ) +
  (((posRat (Nat.unpair m).2 : ℝ) : ℂ) * Complex.I)

theorem qH_mem_H (m : ℕ) : qH m ∈ QuantumZipper.H := by
  show 0 < (qH m).im
  simp [qH, posRat_pos]

theorem exists_qH_near {w : ℂ} (hw : w ∈ QuantumZipper.H) {r : ℝ} (hr : 0 < r) :
    ∃ m : ℕ, ‖qH m - w‖ < r := by
  let ε := min (r / 2) (w.im / 2)
  have hε : 0 < ε := lt_min (by positivity) (by have : 0 < w.im := hw; positivity)
  obtain ⟨qx, hqx1, hqx2⟩ := exists_rat_btwn (show w.re < w.re + ε by linarith)
  obtain ⟨qy, hqy1, hqy2⟩ := exists_rat_btwn (show w.im < w.im + ε by linarith)
  have hqy_pos : (0 : ℚ) < qy := by
    have : (0 : ℝ) < (qy : ℝ) := by have : 0 < w.im := hw; linarith
    exact_mod_cast this
  let a := qy.num.toNat - 1; let b := qy.den - 1
  have hqy_eq : posRat (Nat.pair a b) = (qy : ℝ) := by
    have hnum : 0 < qy.num := Rat.num_pos.2 hqy_pos
    have hden : 0 < qy.den := qy.pos
    have ha : (a : ℝ) + 1 = (qy.num : ℝ) := by
      dsimp only [a]; have : 1 ≤ qy.num.toNat := by omega
      rw [← Nat.cast_add_one, Nat.sub_add_cancel this]; exact_mod_cast Int.toNat_of_nonneg hnum.le
    have hb : (b : ℝ) + 1 = (qy.den : ℝ) := by
      dsimp only [b]; have : 1 ≤ qy.den := hden
      rw [← Nat.cast_add_one, Nat.sub_add_cancel this]
    unfold posRat; rw [Nat.unpair_pair, ha, hb, ← Rat.cast_def]
  let m := Nat.pair (Encodable.encode qx) (Nat.pair a b)
  refine ⟨m, ?_⟩
  have hqm : qH m = ((qx : ℝ) : ℂ) + ((qy : ℝ) : ℂ) * Complex.I := by
    simp [qH, m, Nat.unpair_pair, Encodable.encodek, hqy_eq]
  rw [hqm]
  have h1 : ‖(((qx : ℝ) : ℂ) + ((qy : ℝ) : ℂ) * Complex.I) - w‖ ≤ |(qx : ℝ) - w.re| + |(qy : ℝ) - w.im| := by
    have heq : (((qx : ℝ) : ℂ) + ((qy : ℝ) : ℂ) * Complex.I) - w =
        (((qx : ℝ) - w.re : ℝ) : ℂ) + (((qy : ℝ) - w.im : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    rw [heq]
    calc ‖(((qx : ℝ) - w.re : ℝ) : ℂ) + (((qy : ℝ) - w.im : ℝ) : ℂ) * Complex.I‖
        ≤ ‖(((qx : ℝ) - w.re : ℝ) : ℂ)‖ + ‖(((qy : ℝ) - w.im : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = |(qx : ℝ) - w.re| + |(qy : ℝ) - w.im| := by simp
  have h2 : |(qx : ℝ) - w.re| < ε := by rw [abs_of_pos (by linarith)]; linarith
  have h3 : |(qy : ℝ) - w.im| < ε := by rw [abs_of_pos (by linarith)]; linarith
  linarith [min_le_left (r / 2) (w.im / 2)]

/-- Borel measurable extractor `invAtI (g₁, g₂) = (lam_s, y₀)` solving
`g₂ (pt I) = g₁ (pt (y₀ + lam_s * I))` from two chart codes `g₁, g₂ : C(K, Sph)`! -/
def invAtI (p : C(N42_1ChartRead.K, Sph) × C(N42_1ChartRead.K, Sph)) : ℝ × ℝ :=
  letI := CurveBorel.sphMetric
  let pick : ℕ → ℕ := fun n =>
    sInf {m : ℕ | dist (p.1 ⟨pt (qH m), N1_1.pt_mem_cl (le_of_lt (qH_mem_H m))⟩)
      (p.2 ⟨pt Complex.I, N1_1.pt_mem_cl (by simp)⟩) < 1 / ((n : ℝ) + 1)}
  let w : ℂ := limUnder atTop fun n => qH (pick n)
  (w.im, w.re)

theorem measurable_invAtI : Measurable invAtI := by
  letI := CurveBorel.sphMetric
  have hpick : ∀ n : ℕ, Measurable fun p : C(N42_1ChartRead.K, Sph) × C(N42_1ChartRead.K, Sph) =>
      sInf {m : ℕ | dist (p.1 ⟨pt (qH m), N1_1.pt_mem_cl (le_of_lt (qH_mem_H m))⟩)
        (p.2 ⟨pt Complex.I, N1_1.pt_mem_cl (by simp)⟩) < 1 / ((n : ℝ) + 1)} := fun n => by
    refine measurable_to_countable fun k => ?_
    have hpred : ∀ m : ℕ, MeasurableSet {p : C(N42_1ChartRead.K, Sph) × C(N42_1ChartRead.K, Sph) |
        dist (p.1 ⟨pt (qH m), N1_1.pt_mem_cl (le_of_lt (qH_mem_H m))⟩)
          (p.2 ⟨pt Complex.I, N1_1.pt_mem_cl (by simp)⟩) < 1 / ((n : ℝ) + 1)} := fun m => by
      have hd : Continuous fun p : C(N42_1ChartRead.K, Sph) × C(N42_1ChartRead.K, Sph) =>
          dist (p.1 ⟨pt (qH m), N1_1.pt_mem_cl (le_of_lt (qH_mem_H m))⟩)
            (p.2 ⟨pt Complex.I, N1_1.pt_mem_cl (by simp)⟩) :=
        ((ContinuousMap.continuous_eval_const _).comp continuous_fst).dist
          ((ContinuousMap.continuous_eval_const _).comp continuous_snd)
      exact (isOpen_Iio.preimage hd).measurableSet
    by_cases hk0 : k = 0
    · subst hk0
      have heq : {p : C(N42_1ChartRead.K, Sph) × C(N42_1ChartRead.K, Sph) | sInf _ = 0} =
          {p | dist (p.1 ⟨pt (qH 0), N1_1.pt_mem_cl (le_of_lt (qH_mem_H 0))⟩)
            (p.2 ⟨pt Complex.I, N1_1.pt_mem_cl (by simp)⟩) < 1 / ((n : ℝ) + 1)} ∪
          ⋂ m, {p | ¬ dist (p.1 ⟨pt (qH m), N1_1.pt_mem_cl (le_of_lt (qH_mem_H m))⟩)
            (p.2 ⟨pt Complex.I, N1_1.pt_mem_cl (by simp)⟩) < 1 / ((n : ℝ) + 1)} := by
        ext p; simp only [mem_setOf_eq, mem_union, mem_iInter]
        by_cases hne : {m : ℕ | dist (p.1 ⟨pt (qH m), N1_1.pt_mem_cl (le_of_lt (qH_mem_H m))⟩)
            (p.2 ⟨pt Complex.I, N1_1.pt_mem_cl (by simp)⟩) < 1 / ((n : ℝ) + 1)}.Nonempty
        · constructor
          · intro h0; left; exact h0 ▸ Nat.sInf_mem hne
          · rintro (h0 | hall)
            · exact Nat.eq_zero_of_le_zero (Nat.sInf_le h0)
            · obtain ⟨m, hm⟩ := hne; exact (hall m hm).elim
        · rw [Set.not_nonempty_iff_eq_empty] at hne
          simp [hne]; intro m hm; have : m ∈ (∅ : Set ℕ) := hne ▸ hm; exact this
      rw [heq]; exact (hpred 0).union (MeasurableSet.iInter fun m => (hpred m).compl)
    · have heq : {p : C(N42_1ChartRead.K, Sph) × C(N42_1ChartRead.K, Sph) | sInf _ = k} =
          {p | dist (p.1 ⟨pt (qH k), N1_1.pt_mem_cl (le_of_lt (qH_mem_H k))⟩)
            (p.2 ⟨pt Complex.I, N1_1.pt_mem_cl (by simp)⟩) < 1 / ((n : ℝ) + 1)} ∩
          ⋂ j ∈ Finset.range k, {p | ¬ dist (p.1 ⟨pt (qH j), N1_1.pt_mem_cl (le_of_lt (qH_mem_H j))⟩)
            (p.2 ⟨pt Complex.I, N1_1.pt_mem_cl (by simp)⟩) < 1 / ((n : ℝ) + 1)} := by
        ext p; simp only [mem_setOf_eq, mem_inter_iff, mem_iInter, Finset.mem_range]
        constructor
        · intro hk_eq
          have hne : {m : ℕ | dist (p.1 ⟨pt (qH m), N1_1.pt_mem_cl (le_of_lt (qH_mem_H m))⟩)
              (p.2 ⟨pt Complex.I, N1_1.pt_mem_cl (by simp)⟩) < 1 / ((n : ℝ) + 1)}.Nonempty := by
            by_contra h; rw [Set.not_nonempty_iff_eq_empty.1 h] at hk_eq; simp at hk_eq; exact hk0 hk_eq.symm
          refine ⟨hk_eq ▸ Nat.sInf_mem hne, fun j hj hlt => by have := Nat.sInf_le hlt; omega⟩
        · rintro ⟨hk_t, hlt_f⟩
          refine le_antisymm (Nat.sInf_le hk_t) ?_
          by_contra hlt; push_neg at hlt
          exact hlt_f _ hlt (Nat.sInf_mem (⟨k, hk_t⟩ : Set.Nonempty _))
      rw [heq]; exact (hpred k).inter (MeasurableSet.biInter (Finset.countable_toSet _) fun j _ => (hpred j).compl)
  have hw_m : Measurable fun p : C(N42_1ChartRead.K, Sph) × C(N42_1ChartRead.K, Sph) =>
      limUnder atTop fun n => qH (sInf {m : ℕ | dist (p.1 ⟨pt (qH m), N1_1.pt_mem_cl (le_of_lt (qH_mem_H m))⟩)
        (p.2 ⟨pt Complex.I, N1_1.pt_mem_cl (by simp)⟩) < 1 / ((n : ℝ) + 1)}) :=
    (StronglyMeasurable.limUnder fun n => ((measurable_from_top.comp (hpick n)).stronglyMeasurable)).measurable
  exact (Complex.continuous_im.measurable.comp hw_m).prodMk (Complex.continuous_re.measurable.comp hw_m)

theorem invAtI_eq {g₁ g₂ : C(N42_1ChartRead.K, Sph)} {f₁ f₂ : SphereMap}
    {lam_s y₀ : ℝ} (hlam : 0 < lam_s)
    (hg₁ : ∀ z : N42_1ChartRead.K, g₁ z = f₁ z)
    (hg₂ : ∀ z : N42_1ChartRead.K, g₂ z = f₂ z)
    (hdiff₁ : DifferentiableOn ℂ (localCoord f₁) QuantumZipper.H)
    (hinj₁ : InjOn (localCoord f₁) QuantumZipper.H)
    (hfin₁ : ∀ z ∈ QuantumZipper.H, f₁ (pt z) ≠ pole)
    (hfin₂ : f₂ (pt Complex.I) ≠ pole)
    (hfac : ∀ z ∈ QuantumZipper.H, localCoord f₂ z = localCoord f₁ ((lam_s : ℂ) * z + (y₀ : ℂ))) :
    invAtI (g₁, g₂) = (lam_s, y₀) := by
  letI := CurveBorel.sphMetric
  let w₀ : ℂ := (lam_s : ℂ) * Complex.I + (y₀ : ℂ)
  have hw₀_H : w₀ ∈ QuantumZipper.H := by show 0 < w₀.im; simp [w₀, hlam]
  have hI_H : Complex.I ∈ QuantumZipper.H := by show 0 < Complex.I.im; simp
  have hf_eq : g₂ ⟨pt Complex.I, N1_1.pt_mem_cl (by simp)⟩ = g₁ ⟨pt w₀, N1_1.pt_mem_cl (le_of_lt hw₀_H)⟩ := by
    rw [hg₂, hg₁, (N17_2Chart.pt_value hfin₂).symm, (N17_2Chart.pt_value (hfin₁ w₀ hw₀_H)).symm]
    exact congrArg pt (hfac Complex.I hI_H)
  have hne : ∀ n : ℕ, {m : ℕ | dist (g₁ ⟨pt (qH m), N1_1.pt_mem_cl (le_of_lt (qH_mem_H m))⟩)
      (g₂ ⟨pt Complex.I, N1_1.pt_mem_cl (by simp)⟩) < 1 / ((n : ℝ) + 1)}.Nonempty := fun n => by
    have htend : Tendsto (fun z : ℂ => g₁ ⟨pt (if 0 ≤ z.im then z else w₀),
        N1_1.pt_mem_cl (by split_ifs with h; exact h; exact le_of_lt hw₀_H)⟩) (𝓝 w₀)
        (𝓝 (g₂ ⟨pt Complex.I, N1_1.pt_mem_cl (by simp)⟩)) := by
      rw [hf_eq]
      have hmap : ContinuousAt (fun z : ℂ => (⟨pt (if 0 ≤ z.im then z else w₀),
          N1_1.pt_mem_cl (by split_ifs with h; exact h; exact le_of_lt hw₀_H)⟩ : N42_1ChartRead.K)) w₀ := by
        have hev : (fun z : ℂ => (⟨pt (if 0 ≤ z.im then z else w₀),
            N1_1.pt_mem_cl (by split_ifs with h; exact h; exact le_of_lt hw₀_H)⟩ : N42_1ChartRead.K)) =ᶠ[𝓝 w₀]
            fun z : ℂ => ⟨pt (Complex.mk z.re (max z.im 0)), N1_1.pt_mem_cl (by simp)⟩ := by
          filter_upwards [N1_1.isOpen_H.mem_nhds hw₀_H] with z hz
          have h0 : 0 ≤ z.im := le_of_lt hz
          refine Subtype.ext (congrArg pt ?_)
          rw [if_pos h0]; exact Complex.ext rfl (by simp [max_eq_left h0])
        refine ContinuousAt.congr ?_ hev.symm
        exact (Continuous.subtype_mk (OnePoint.continuous_coe.comp
          (Complex.continuous_ofReal.comp Complex.continuous_re |>.add
            ((Complex.continuous_ofReal.comp (Complex.continuous_im.max continuous_const)).mul continuous_const))) _).continuousAt
      exact (g₁.continuous.continuousAt.comp hmap).congr (Eventually.of_forall fun _ => rfl)
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1
      (Filter.inter_mem (htend (Metric.ball_mem_nhds _ (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity))) (N1_1.isOpen_H.mem_nhds hw₀_H))
    obtain ⟨m, hm⟩ := exists_qH_near hw₀_H hr
    refine ⟨m, ?_⟩
    have h1 := (hball (by rwa [dist_eq_norm])).1
    have him : 0 ≤ (qH m).im := le_of_lt (qH_mem_H m)
    simpa [Metric.mem_ball, him] using h1
  let pick : ℕ → ℕ := fun n =>
    sInf {m : ℕ | dist (g₁ ⟨pt (qH m), N1_1.pt_mem_cl (le_of_lt (qH_mem_H m))⟩)
      (g₂ ⟨pt Complex.I, N1_1.pt_mem_cl (by simp)⟩) < 1 / ((n : ℝ) + 1)}
  have hpick_tend_sph : Tendsto (fun n => g₁ ⟨pt (qH (pick n)), N1_1.pt_mem_cl (le_of_lt (qH_mem_H (pick n)))⟩)
      atTop (𝓝 (f₁ (pt w₀))) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn => ?_⟩
    have hmem : dist (g₁ ⟨pt (qH (pick n)), N1_1.pt_mem_cl (le_of_lt (qH_mem_H (pick n)))⟩)
        (g₂ ⟨pt Complex.I, N1_1.pt_mem_cl (by simp)⟩) < 1 / ((n : ℝ) + 1) := Nat.sInf_mem (hne n)
    have hle : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
    rw [hf_eq, hg₁] at hmem; linarith
  have hpick_tend_val : Tendsto (fun n => localCoord f₁ (qH (pick n))) atTop (𝓝 (localCoord f₁ w₀)) := by
    have hv := (N4_5.continuousAt_value (hfin₁ w₀ hw₀_H)).tendsto.comp hpick_tend_sph
    exact hv.congr fun n => by rw [hg₁]; rfl
  have hbij : SupercriticalConformalCovariance.IsConformalBijection (localCoord f₁) QuantumZipper.H (localCoord f₁ '' QuantumZipper.H) :=
    ⟨hdiff₁, hinj₁.bijOn_image⟩
  have hinv := InteractingSLE.isConformalBijection_invFunOn N1_1.isOpen_H hbij
  have hopen_img : IsOpen (localCoord f₁ '' QuantumZipper.H) :=
    SmallGammaGeodesics.CC.isOpen_image_conf N1_1.isOpen_H hdiff₁ hinj₁
  have hpick_tend_w₀ : Tendsto (fun n => qH (pick n)) atTop (𝓝 w₀) := by
    have hinv_at := (hinv.1.continuousOn _ (mem_image_of_mem _ hw₀_H)).continuousAt (hopen_img.mem_nhds (mem_image_of_mem _ hw₀_H))
    have hcomp := hinv_at.tendsto.comp hpick_tend_val
    rw [hinj₁.leftInvOn_invFunOn hw₀_H] at hcomp
    exact hcomp.congr fun n => hinj₁.leftInvOn_invFunOn (qH_mem_H (pick n))
  have hlim : limUnder atTop (fun n => qH (pick n)) = w₀ := hpick_tend_w₀.limUnder_eq
  unfold invAtI; dsimp only; rw [hlim]
  exact Prod.ext (by simp [w₀]) (by simp [w₀])

/-- Borel measurable real-affine field pullback `affPull (h, (a, b))`! -/
def affPull (p : HField × (ℝ × ℝ)) : HField :=
  pullAdd hWin (fun z => ((if 0 < p.2.1 then p.2.1 else 1 : ℝ) : ℂ) * z + (p.2.2 : ℂ)) (fun _ => 0) p.1

theorem measurable_affPull : Measurable affPull := by
  refine N29_2.measurable_pullAdd_chartFamily (U := hWin) (V := hWin)
    (f := fun q : ℝ × ℝ => fun z : ℂ => ((if 0 < q.1 then q.1 else 1 : ℝ) : ℂ) * z + (q.2 : ℂ))
    (g := fun _ _ => (0 : ℝ))
    (fun q => (differentiableOn_const _ |>.mul differentiableOn_id).add (differentiableOn_const _))
    (fun q z₁ _ z₂ _ he => by
      have hpos : (0 : ℝ) < if 0 < q.1 then q.1 else 1 := by split_ifs with h; exact h; exact one_pos
      exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hpos.ne') (add_right_cancel he))
    (fun q z hz => by
      have hpos : (0 : ℝ) < if 0 < q.1 then q.1 else 1 := by split_ifs with h; exact h; exact one_pos
      show 0 < (((if 0 < q.1 then q.1 else 1 : ℝ) : ℂ) * z + (q.2 : ℂ)).im
      simp [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re]; exact mul_pos hpos hz)
    (fun z _ => ((Complex.continuous_ofReal.measurable.comp
      (Measurable.ite (measurableSet_lt measurable_const measurable_fst) measurable_fst measurable_const)).mul
      measurable_const).add (Complex.continuous_ofReal.measurable.comp measurable_snd))
    (fun _ => continuousOn_const) (fun _ _ => measurable_const)

/-- Slice rectangle identity on `E_N = {done_N = false ∧ done_{N+1} = true}` for `Pass.fresh.2`:
disintegrates `hG N` via `lintegral_comp_of_given` and applies `terminal_connect_affine` +
`hasLawOn_pullAdd_H` on `¬ w_N.ready` and `terminal_active_affine_of_cursor` + `active_step_disintegration.2` +
`hasLawOn_pullAdd_H` on `w_N.ready`. -/
theorem slice_terminal_noise {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} [IsProbabilityMeasure P] {k : ℝ} (hk : ordinary k) (s : Side)
    {prior : Ω → X} {u_of : X → Wall} (hu_m : Measurable u_of)
    (F : Ω → Pass) (hFk : ∀ ω, (F ω).k = k) (hFs : ∀ ω, (F ω).side = s)
    (hFdata : ∀ᵐ ω ∂P, (F ω).data = u_of (prior ω))
    (hu_valid : ∀ᵐ ω ∂P, (F ω).data.valid) (hterm : ∀ᵐ ω ∂P, (F ω).terminates)
    (N : ℕ)
    (hGN : Given (P.restrict {ω | ((F ω).cursor N).done = false})
      (fun ω => (prior ω, (F ω).history N, ((F ω).cursor N).w))
      (fun ω => ((F ω).cursor N).h) (fun z => z.2.2.field k))
    (hgeomN : ∀ᵐ ω ∂P, CursorGeom k s (F ω).data (F ω).field ((F ω).cursor N))
    (hgeomDone : ∀ᵐ ω ∂P, CursorGeom k s (F ω).data (F ω).field ((F ω).cursor (N + 1)))
    (hregN : ∀ᵐ ω ∂P, ((F ω).cursor N).done = false → ((F ω).cursor N).w.ready →
      let a := sampleStage (k, ((F ω).cursor N).w, ((F ω).cursor N).h)
      a.generated ∧ Continuous a.W ∧ a.W 0 = 0 ∧ a.path.Simple ∧
      Disjoint a.path.trace s.opp.physicalRay ∧ (a.life = ⊤ → a.path.finish = pole))
    {A : Set (X × (ℕ → Curve × Word × Bool × (Sph → Sph)) × Side × Wall)} {B : Set HField}
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hE0_m : NullMeasurableSet {ω | ((F ω).cursor N).done = false} P)
    (hEN_m : NullMeasurableSet {ω | ((F ω).cursor N).done = false ∧ ((F ω).cursor (N + 1)).done = true} P)
    (hS_m : NullMeasurableSet {ω | (prior ω, (F ω).endHistory, (F ω).side, (F ω).remaining) ∈ A ∧ (F ω).noise ∈ B} P)
    (hA_pre_m : NullMeasurableSet ((fun ω => (prior ω, (F ω).endHistory, (F ω).side, (F ω).remaining)) ⁻¹' A) P) :
    let E_N : Set Ω := {ω | ((F ω).cursor N).done = false ∧ ((F ω).cursor (N + 1)).done = true}
    (P.restrict E_N) {ω | (prior ω, (F ω).endHistory, (F ω).side, (F ω).remaining) ∈ A ∧ (F ω).noise ∈ B} =
    ∫⁻ ω in (fun ω => (prior ω, (F ω).endHistory, (F ω).side, (F ω).remaining)) ⁻¹' A,
      ((passWord k (F ω).side (F ω).remaining).field k) B ∂P.restrict E_N := by
  intro E_N
  set E_0 : Set Ω := {ω | ((F ω).cursor N).done = false}
  set Z := X × (ℕ → Curve × Word × Bool × (Sph → Sph)) × Word
  let FN : Ω → Z := fun ω => (prior ω, (F ω).history N, ((F ω).cursor N).w)
  obtain ⟨toCode, htoCode_m, htoCode_eq⟩ := N4_6ChartCode.exists_continuous_code
    (f := fun (g : Sph → Sph) (z : N42_1ChartRead.K) => g z)
    (fun z => measurable_pi_apply (z : Sph))
  obtain ⟨E_pock, hE_pock_m, hE_pock_eq⟩ := N7_3Pocket.exists_pocket_field_code k s.opp
  obtain ⟨GoodReg, hGood_m, hGood_sub, hGood_full⟩ := N7_3ActiveStep.exists_measurable_regular_set hk s
  -- Jointly Borel observables on `Z × HField` matching `done_{N+1}`, `endHistory`, `remaining`, `noise` on `E_N`!
  let cN_code : Z → C(N42_1ChartRead.K, Sph) := fun z => toCode (z.2.1 N).2.2.2
  have hcN_m : Measurable cN_code :=
    htoCode_m.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp ((measurable_pi_apply N).comp (measurable_fst.comp measurable_snd)))))
  let stOf : Z × HField → CodedCursor × HField := fun p =>
    stepCode k s ((cN_code p.1, p.1.2.2, false, (p.1.2.1 N).1), p.2)
  have hst_m : Measurable stOf :=
    (measurable_stepCode k s).comp
      (((hcN_m.comp measurable_fst).prodMk ((measurable_snd.comp (measurable_snd.comp measurable_fst)).prodMk
        (measurable_const.prodMk (measurable_fst.comp ((measurable_pi_apply N).comp (measurable_fst.comp (measurable_snd.comp measurable_fst))))))).prodMk measurable_snd)
  let doneOf : Z × HField → Bool := fun p => (stOf p).1.2.2.1
  have hdone_m : Measurable doneOf := measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_fst.comp hst_m)))
  let endHistOf : Z × HField → ℕ → Curve × Word × Bool × (Sph → Sph) := fun p i =>
    if i ≤ N then p.1.2.1 i else recordCode (stOf p).1
  have hend_m : Measurable endHistOf := measurable_pi_iff.2 fun i => by
    by_cases hi : i ≤ N
    · simp only [endHistOf, hi, ↓reduceIte]; exact (measurable_pi_apply i).comp (measurable_fst.comp (measurable_snd.comp measurable_fst))
    · simp only [endHistOf, hi, ↓reduceIte]; exact measurable_recordCode.comp (measurable_fst.comp hst_m)
  let remOf : Z × HField → Wall := fun p => remCode_joint s (u_of p.1.1, endHistOf p)
  have hrem_m : Measurable remOf :=
    (measurable_remCode_joint s).comp ((hu_m.comp (measurable_fst.comp measurable_fst)).prodMk hend_m)
  let arcOfS : Z × HField → Curve := fun p => (stOf p).1.2.2.2
  have harcS_m : Measurable arcOfS := measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_fst.comp hst_m)))
  let retCodeOf : Z × HField → C(N42_1ChartRead.K, Sph) := fun p => N7_3Pocket.wallChartAt s.opp s.opp.sign (arcOfS p)
  have hretC_m : Measurable retCodeOf := (N7_3Pocket.measurable_wallChartAt s.opp s.opp.sign).comp harcS_m
  let aStageOf : Z × HField → Stage := fun p => sampleStage (k, p.1.2.2, p.2)
  have haS_m : Measurable aStageOf :=
    sampler_sampleStage.1.comp (measurable_const.prodMk ((measurable_snd.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd))
  let qCodeOf : Z × HField → C(N42_1ChartRead.K, Sph) := fun p =>
    N7_3Pocket.wallChartAt s.opp s.opp.sign (Curve.ofRaw (PathMeasurable.raw (aStageOf p)))
  have hqC_m : Measurable qCodeOf :=
    (N7_3Pocket.measurable_wallChartAt s.opp s.opp.sign).comp (PathMeasurable.measurable_path'.comp haS_m)
  let noiseCodeOf : Z × HField → HField := fun p =>
    if p.1.2.2.ready then
      affPull (E_pock (qCodeOf p, p.2), invAtI (N42_1RecordOperations.compCode (cN_code p.1, qCodeOf p), retCodeOf p))
    else
      affPull (p.2, invAtI (cN_code p.1, retCodeOf p))
  have hnoiseC_m : Measurable noiseCodeOf :=
    Measurable.ite (N7_3Base.measurableSet_word_ready.preimage (measurable_snd.comp (measurable_snd.comp measurable_fst)))
      (measurable_affPull.comp ((hE_pock_m.comp (hqC_m.prodMk measurable_snd)).prodMk
        (measurable_invAtI.comp ((N42_1RecordOperations.measurable_compCode.comp ((hcN_m.comp measurable_fst).prodMk hqC_m)).prodMk hretC_m))))
      (measurable_affPull.comp (measurable_snd.prodMk (measurable_invAtI.comp ((hcN_m.comp measurable_fst).prodMk hretC_m))))
  let obsOf : Z × HField → X × (ℕ → Curve × Word × Bool × (Sph → Sph)) × Side × Wall := fun p =>
    (p.1.1, endHistOf p, s, remOf p)
  have hobs_m : Measurable obsOf :=
    (measurable_fst.comp measurable_fst).prodMk (hend_m.prodMk (measurable_const.prodMk hrem_m))
  -- Jointly Borel integrands `ΨL, ΨR : Z × HField → ℝ≥0∞`!
  let SL : Set (Z × HField) := {p | doneOf p = true ∧ obsOf p ∈ A ∧ noiseCodeOf p ∈ B}
  have hSL_m : MeasurableSet SL :=
    (measurableSet_eq_fun hdone_m measurable_const).inter ((hobs_m hA).inter (hnoiseC_m hB))
  let SR : Set (Z × HField) := {p | doneOf p = true ∧ obsOf p ∈ A}
  have hSR_m : MeasurableSet SR :=
    (measurableSet_eq_fun hdone_m measurable_const).inter (hobs_m hA)
  let ΨL : Z × HField → ℝ≥0∞ := SL.indicator 1
  have hΨL_m : Measurable ΨL := measurable_const.indicator hSL_m
  let ΨR : Z × HField → ℝ≥0∞ := SR.indicator fun p => (passWord k s (remOf p)).field k B
  have hΨR_m : Measurable ΨR :=
    ((N7_3Base.measurable_word_field_apply hk.1 hB).comp ((measurable_passWord k s).comp hrem_m)).indicator hSR_m
  -- Real-affine GFF pushforward identity `hpull_aff`!
  have hpull_aff : ∀ {lam_s y₀ : ℝ} (hlam : 0 < lam_s) {m₁ m₂ : ℂ → ℝ},
      (∀ z ∈ QuantumZipper.H, m₁ ((lam_s : ℂ) * z + (y₀ : ℂ)) = m₂ z) →
      (gffLaw hWin m₁).map (pullAdd hWin (fun z => (lam_s : ℂ) * z + (y₀ : ℂ)) (fun _ => 0)) =
      gffLaw hWin m₂ := fun {lam_s y₀} hlam {m₁ m₂} hm => by
    have hlaw := hasLawOn_pullAdd_H (U := hWin) (V := hWin)
      (f := fun z => (lam_s : ℂ) * z + (y₀ : ℂ)) (g := fun _ => (0 : ℝ))
      (differentiableOn_id.const_mul _ |>.add (differentiableOn_const _))
      (fun z₁ _ z₂ _ heq => mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hlam.ne') (add_right_cancel heq))
      (by
        ext w; constructor
        · rintro ⟨z, hz, rfl⟩
          change 0 < ((lam_s : ℂ) * z + (y₀ : ℂ)).im
          simp [QuantumZipper.H] at hz ⊢; exact mul_pos hlam hz
        · intro hw
          refine ⟨((lam_s : ℂ)⁻¹) * (w - (y₀ : ℂ)), ?_, by field_simp [Complex.ofReal_ne_zero.2 hlam.ne']; ring⟩
          change 0 < (((lam_s : ℂ)⁻¹) * (w - (y₀ : ℂ))).im
          simp [QuantumZipper.H] at hw ⊢; exact mul_pos (inv_pos.2 hlam) hw)
      continuousOn_const m₁
    exact hlaw.2.trans (by congr 1; funext z; by_cases hz : z ∈ QuantumZipper.H; simpa using hm z hz; simp)
  -- Helper: on any `ω ∈ E_0` with `hgeomN`, `cN_code (FN ω) z = ((F ω).cursor N).chart z` on `K`!
  have hcN_eq : ∀ ω, ω ∈ E_0 → CursorGeom k s (F ω).data (F ω).field ((F ω).cursor N) →
      ∀ z : N42_1ChartRead.K, cN_code (FN ω) z = ((F ω).cursor N).chart z := fun ω hE0 hgN z => by
    obtain ⟨_, _, _, hcont, _⟩ := hgN.chart_spec hE0
    have hrec_ch : ∀ w : N42_1ChartRead.K, (((F ω).history N) N).2.2.2 w = ((F ω).cursor N).chart w := fun w => by
      simp [Pass.history, Cursor.record, w.2]
    have hcont_rec : Continuous (fun w : N42_1ChartRead.K => (((F ω).history N) N).2.2.2 w) := by
      have : (fun w : N42_1ChartRead.K => (((F ω).history N) N).2.2.2 w) = fun w => ((F ω).cursor N).chart w :=
        funext hrec_ch
      rw [this]; exact hcont.restrict
    exact (congrFun (htoCode_eq _ hcont_rec) z).trans (hrec_ch z)
  -- Step 1: Identify LHS and RHS with `∫⁻ ω, ΨL (FN ω, h_N ω) ∂P.restrict E_0` and `∫⁻ ω, ΨR (FN ω, h_N ω) ∂P.restrict E_0`!
  have hae_match : ∀ᵐ ω ∂P.restrict E_0,
      (doneOf (FN ω, ((F ω).cursor N).h) = true ↔ ω ∈ E_N) ∧
      (ω ∈ E_N → endHistOf (FN ω, ((F ω).cursor N).h) = (F ω).endHistory ∧
        remOf (FN ω, ((F ω).cursor N).h) = (F ω).remaining ∧
        noiseCodeOf (FN ω, ((F ω).cursor N).h) = (F ω).noise) := by
    have hae_all : ∀ᵐ ω ∂P.restrict E_0,
        (F ω).data = u_of (prior ω) ∧ (F ω).data.valid ∧ (F ω).terminates ∧
        CursorGeom k s (F ω).data (F ω).field ((F ω).cursor N) ∧
        CursorGeom k s (F ω).data (F ω).field ((F ω).cursor (N + 1)) ∧
        (((F ω).cursor N).done = false → ((F ω).cursor N).w.ready →
          let a := sampleStage (k, ((F ω).cursor N).w, ((F ω).cursor N).h)
          a.generated ∧ Continuous a.W ∧ a.W 0 = 0 ∧ a.path.Simple ∧
          Disjoint a.path.trace s.opp.physicalRay ∧ (a.life = ⊤ → a.path.finish = pole)) :=
      Measure.ae_restrict_of_ae (hFdata.and (hu_valid.and (hterm.and (hgeomN.and (hgeomDone.and hregN)))))
    have hae_E0 : ∀ᵐ ω ∂P.restrict E_0, ω ∈ E_0 := by
      rw [ae_restrict_iff' hE0_m]; exact Eventually.of_forall fun _ h => h
    filter_upwards [hae_all, hae_E0] with ω ⟨hdata, hval, htermω, hgN, hgD, hrN⟩ hE0
    have hndN : ((F ω).cursor N).done = false := hE0
    have hcN := hcN_eq ω hE0 hgN
    obtain ⟨_, _, _, hcontN, hmapsN, hdiffN, hinjN, hdomN, hpoleN, _⟩ := hgN.chart_spec hndN
    -- Check `stOf (FN ω, cN.h)` matches `(F ω).cursor (N + 1)`!
    have hstep_cur : (F ω).cursor (N + 1) = ((F ω).cursor N).step k s := by
      change ((F ω).cursor N).step (F ω).k (F ω).side = _; rw [hFk ω, hFs ω]
    have hst_done : doneOf (FN ω, ((F ω).cursor N).h) = ((F ω).cursor (N + 1)).done := by
      rw [hstep_cur]; unfold doneOf stOf stepCode Cursor.step
      simp only [FN, hndN, Bool.false_eq_true, ↓reduceIte]
      by_cases hrdy : ((F ω).cursor N).w.ready
      · simp only [hrdy, ↓reduceIte, Cursor.activeStep]; split_ifs <;> rfl
      · simp only [hrdy, ↓reduceIte, Cursor.connect]; split_ifs <;> rfl
    refine ⟨by rw [hst_done]; exact ⟨fun ht => ⟨hndN, ht⟩, fun h => h.2⟩, fun hEN => ?_⟩
    have hlen : (F ω).length = N + 1 := by
      have hle : (F ω).length ≤ N + 1 := Nat.sInf_le hEN.2
      have hgt : N < (F ω).length := by
        by_contra hleN; push_neg at hleN
        have hmono : ∀ a b, a ≤ b → ((F ω).cursor a).done = true → ((F ω).cursor b).done = true := by
          intro a b hab; induction hab with
          | refl => exact id
          | step _ ih => intro ht; change ((F ω).cursor _).step _ _ |> Cursor.done = _; unfold Cursor.step; rw [if_pos (ih ht)]; exact ih ht
        rw [hmono _ _ hleN (Nat.sInf_mem htermω)] at hndN; exact Bool.noConfusion hndN
      omega
    have hgood := (pass_good_of_cursorGeom hk (hFk ω) hval htermω (hlen ▸ hgD)).1
    have hst_rec : recordCode (stOf (FN ω, ((F ω).cursor N).h)).1 = ((F ω).cursor (N + 1)).record ∧
        arcOfS (FN ω, ((F ω).cursor N).h) = (F ω).arc := by
      have harc_eq : (F ω).arc = ((F ω).cursor (N + 1)).past := by simp [Pass.arc, hlen]
      rw [harc_eq, hstep_cur]
      unfold stOf arcOfS stepCode Cursor.step recordCode
      simp only [FN, hndN, Bool.false_eq_true, ↓reduceIte, Pass.history, min_self, Cursor.record]
      by_cases hrdy : ((F ω).cursor N).w.ready
      · obtain ⟨hgen, hW, hW0, _, _, _⟩ := hrN hndN hrdy
        have ha_top : (sampleStage (k, ((F ω).cursor N).w, ((F ω).cursor N).h)).life = ⊤ := by
          by_contra hne
          have h1 := hEN.2; rw [hstep_cur] at h1; unfold Cursor.step Cursor.activeStep at h1
          simp only [hndN, hrdy, hne, ↓reduceIte] at h1; exact Bool.noConfusion h1
        have hd_eq : N42_1RecordOperations.mapCurve (cN_code (FN ω))
            (Curve.ofRaw (PathMeasurable.raw (sampleStage (k, ((F ω).cursor N).w, ((F ω).cursor N).h)))) =
            (sampleStage (k, ((F ω).cursor N).w, ((F ω).cursor N).h)).path.map ((F ω).cursor N).chart := by
          rw [← PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated hgen)]
          exact N42_1RecordOperations.mapCurve_eq hcontN hcN (path_in_closure_half hgen)
        simp only [hrdy, ha_top, ↓reduceIte, Cursor.activeStep, Cursor.complete, Cursor.record, hd_eq]
        refine ⟨Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_)), rfl⟩
        funext z; unfold N42_1ChartRead.eval; split_ifs with hz; exact hcN ⟨z, hz⟩; rfl
      · have hE : ((F ω).cursor N).w.sites s ∩ s.ray = ∅ := by
          by_contra hne
          have h1 := hEN.2; rw [hstep_cur] at h1; unfold Cursor.step Cursor.connect at h1
          simp only [hndN, hrdy, hne, ↓reduceIte] at h1; exact Bool.noConfusion h1
        have hd_eq : N42_1RecordOperations.mapCurve (cN_code (FN ω)) (alongRay s) =
            (alongRay s).map ((F ω).cursor N).chart :=
          N42_1RecordOperations.mapCurve_eq hcontN hcN (by
            rintro _ ⟨r, _, rfl⟩; unfold alongRay; split_ifs
            · exact N4_5J.realPt_mem_closure _
            · exact N1_1.pole_mem_closure_half)
        simp only [hrdy, hE, ↓reduceIte, Cursor.connect, Cursor.complete, Cursor.record, hd_eq]
        refine ⟨Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_)), rfl⟩
        funext z; unfold N42_1ChartRead.eval; split_ifs with hz; exact hcN ⟨z, hz⟩; rfl
    have hend_eq : endHistOf (FN ω, ((F ω).cursor N).h) = (F ω).endHistory := by
      funext i; unfold endHistOf Pass.endHistory
      split_ifs with hi
      · simp [FN, Pass.history, min_eq_left hi]
      · rw [hst_rec.1]
        have hge : N + 1 ≤ i := by omega
        have hstay : ∀ m, (F ω).cursor (N + 1 + m) = (F ω).cursor (N + 1) := by
          intro m; induction m with
          | zero => rfl
          | succ m ih =>
            change ((F ω).cursor (N + 1 + m)).step _ _ = _; rw [ih]; unfold Cursor.step; rw [if_pos hEN.2]
        have := hstay (i - (N + 1)); rwa [Nat.add_sub_cancel' hge] at this
    have hrem_eq : remOf (FN ω, ((F ω).cursor N).h) = (F ω).remaining := by
      unfold remOf; rw [hend_eq, ← hdata]
      exact remCode_eq_remaining (hFs ω) rfl hgood
    have hret_chart : ∀ z : N42_1ChartRead.K, retCodeOf (FN ω, ((F ω).cursor N).h) z = (F ω).retained.chart z := by
      have hfp_p := N7_3Pocket.full_ray_pocket hgood.2.2.1 hgood.2.1 hgood.2.2.2.1
      have hspec : N9_8.ispec (F ω).arc s.opp.sign (F ω).retained := by
        simpa [hFs ω] using hfp_p.1
      have hfit := (N7_3Pocket.wallChartAt_and_fit (s := s.opp) (x := s.opp.sign)
        (by show 0 < s.opp.sign * s.opp.sign; rw [Side.sign_sq]; norm_num) hspec).1
      intro z; unfold retCodeOf; rw [hst_rec.2]
      have h1 := hfit z.2; rwa [N7_3Pocket.fill_at _ z.2] at h1
    have hret_fin_I : (F ω).retained.chart (pt Complex.I) ≠ pole := fun hp => by
      have hpf := N4_5J.pocket_facts hgood.2.2.2.2.1
      have : localCoord (F ω).retained.chart Complex.I = 0 := by simp [localCoord, hp, value]
      have hm := hpf.2.1 (show Complex.I ∈ QuantumZipper.H by show 0 < Complex.I.im; simp)
      rw [this] at hm; simp [QuantumZipper.H] at hm
    refine ⟨hend_eq, hrem_eq, ?_⟩
    unfold noiseCodeOf
    by_cases hrdy : ((F ω).cursor N).w.ready
    · simp only [FN, hrdy, ↓reduceIte]
      obtain ⟨hgen, hW, hW0, hasimp, hadisj, htop_fin⟩ := hrN hndN hrdy
      have ha_top : (sampleStage (k, ((F ω).cursor N).w, ((F ω).cursor N).h)).life = ⊤ := by
        by_contra hne
        have h1 := hEN.2; rw [hstep_cur] at h1; unfold Cursor.step Cursor.activeStep at h1
        simp only [hndN, hrdy, hne, ↓reduceIte] at h1; exact Bool.noConfusion h1
      have hachord : halfChord (sampleStage (k, ((F ω).cursor N).w, ((F ω).cursor N).h)).path :=
        ⟨N4_3Start.path_start hgen, htop_fin ha_top, path_in_closure_half hgen⟩
      obtain ⟨lam_s, y₀, hlam, hfac, hnoise_eq, _⟩ := terminal_active_affine hk (hFk ω) hval N hlen
        (hFs ω ▸ hgN) (hFs ω ▸ hgD) hndN hrdy ⟨hgen, hW, hW0, hasimp, hachord, hFs ω ▸ hadisj⟩
      set aN := sampleStage (k, ((F ω).cursor N).w, ((F ω).cursor N).h)
      set qN := incident aN.path s.opp.sign
      have hqfp := N7_3Pocket.full_ray_pocket hasimp hachord hadisj
      have hqof : qN.ofChord aN.path := hqfp.1.1
      have hqpf := N4_5J.pocket_facts hqof
      have hq_spec : N9_8.ispec aN.path s.opp.sign qN := hqfp.1
      have hq_chart : ∀ z : N42_1ChartRead.K, qCodeOf (FN ω, ((F ω).cursor N).h) z = qN.chart z := fun z => by
        unfold qCodeOf aStageOf; simp only [FN]
        rw [← PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated hgen)]
        have hfit := (N7_3Pocket.wallChartAt_and_fit (s := s.opp) (x := s.opp.sign)
          (by show 0 < s.opp.sign * s.opp.sign; rw [Side.sign_sq]; norm_num) hq_spec).1 z.2
        rwa [N7_3Pocket.fill_at _ z.2] at hfit
      have hq_maps : ∀ z : N42_1ChartRead.K, qCodeOf (FN ω, ((F ω).cursor N).h) z ∈ closure half := fun z => by
        rw [hq_chart z]
        have hm : MapsTo qN.chart half half := by
          rintro _ ⟨w, hw, rfl⟩
          have hne : qN.chart (pt w) ≠ pole := fun hp =>
            OnePoint.coe_ne_infty w (hqof.2.2.2.2.1.2 (N1_1.pt_mem_cl (le_of_lt hw)) N1_1.pole_mem_closure_half
              (hp.trans (by have := hqof.2.2.2.2.1.1.2.2; rwa [hqfp.2.2.2.2.2, hachord.2.1] at this).symm))
          exact ⟨localCoord qN.chart w, hqpf.2.1 hw, N17_2Chart.pt_value hne⟩
        exact hm.closure_of_continuousOn hqof.2.2.2.2.1.1.1.2 z.2
      have hcomp_eq : ∀ z : N42_1ChartRead.K,
          N42_1RecordOperations.compCode (cN_code (FN ω), qCodeOf (FN ω, ((F ω).cursor N).h)) z =
          (((F ω).cursor N).chart ∘ qN.chart) z := fun z => by
        rw [N42_1RecordOperations.compCode_eq hq_maps z, hcN, hq_chart]; rfl
      have hq_fin_H : ∀ z ∈ QuantumZipper.H, qN.chart (pt z) ≠ pole := fun z hz hp =>
        OnePoint.coe_ne_infty z (hqof.2.2.2.2.1.2 (N1_1.pt_mem_cl (le_of_lt hz)) N1_1.pole_mem_closure_half
          (hp.trans (by have := hqof.2.2.2.2.1.1.2.2; rwa [hqfp.2.2.2.2.2, hachord.2.1] at this).symm))
      have hcomp_lc : ∀ z ∈ QuantumZipper.H, localCoord (((F ω).cursor N).chart ∘ qN.chart) z =
          localCoord ((F ω).cursor N).chart (localCoord qN.chart z) := fun z hz => by
        simp only [localCoord, Function.comp_apply, (N17_2Chart.pt_value (hq_fin_H z hz)).symm]
      have hinv_eq : invAtI (N42_1RecordOperations.compCode (cN_code (FN ω), qCodeOf (FN ω, ((F ω).cursor N).h)),
          retCodeOf (FN ω, ((F ω).cursor N).h)) = (lam_s, y₀) :=
        invAtI_eq hlam hcomp_eq hret_chart
          ((hdiffN.comp hqpf.1 hqpf.2.1).congr fun z hz => hcomp_lc z hz)
          (fun z₁ h1 z₂ h2 he => by rw [hcomp_lc z₁ h1, hcomp_lc z₂ h2] at he; exact hqpf.2.2.1 h1 h2 (hinjN (hqpf.2.1 h1) (hqpf.2.1 h2) he))
          (fun z hz => by
            show ((F ω).cursor N).chart (qN.chart (pt z)) ≠ pole
            rw [(N17_2Chart.pt_value (hq_fin_H z hz)).symm]; exact hgN.finite_on_cl hndN _ (le_of_lt (hqpf.2.1 hz)))
          hret_fin_I (by simpa [hFs ω] using hfac)
      have hpock_eq : E_pock (qCodeOf (FN ω, ((F ω).cursor N).h), ((F ω).cursor N).h) = qN.inPocket k ((F ω).cursor N).h := by
        unfold qCodeOf aStageOf; simp only [FN]
        rw [← PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated hgen)]
        exact (hE_pock_eq _ aN.path qN hqof hqfp.2.2.2.1
          (N7_3Pocket.wallChartAt_spec (by show 0 < s.opp.sign * s.opp.sign; rw [Side.sign_sq]; norm_num) hq_spec)
          ((F ω).cursor N).h).symm
      rw [hinv_eq, hpock_eq, affPull, if_pos hlam]
      simpa [hFs ω] using hnoise_eq.symm
    · simp only [FN, hrdy, ↓reduceIte]
      obtain ⟨lam_s, y₀, hlam, hfac, hnoise_eq, _⟩ := terminal_connect_affine hk (hFk ω) hval N hlen
        (hFs ω ▸ hgN) (hFs ω ▸ hgD) hndN hrdy
      have hinv_eq : invAtI (cN_code (FN ω), retCodeOf (FN ω, ((F ω).cursor N).h)) = (lam_s, y₀) :=
        invAtI_eq hlam hcN hret_chart hdiffN hinjN
          (fun z hz => hgN.finite_on_cl hndN z (le_of_lt hz)) hret_fin_I hfac
      rw [hinv_eq, affPull, if_pos hlam, hnoise_eq]
  -- Apply `lintegral_comp_of_given hGN` to `ΨL` and `ΨR` and equate fiber integrals!
  have hsub : E_N ⊆ E_0 := fun _ h => h.1
  have hLHS_eq : (P.restrict E_N) {ω | (prior ω, (F ω).endHistory, (F ω).side, (F ω).remaining) ∈ A ∧ (F ω).noise ∈ B} =
      ∫⁻ ω, ΨL (FN ω, ((F ω).cursor N).h) ∂P.restrict E_0 := by
    have hm1 : (P.restrict E_N) {ω | (prior ω, (F ω).endHistory, (F ω).side, (F ω).remaining) ∈ A ∧ (F ω).noise ∈ B} =
        (P.restrict E_0) ({ω | (prior ω, (F ω).endHistory, (F ω).side, (F ω).remaining) ∈ A ∧ (F ω).noise ∈ B} ∩ E_N) := by
      rw [Measure.restrict_apply₀' hEN_m, Measure.restrict_apply₀' hE0_m, inter_assoc, inter_eq_left.2 hsub]
    rw [hm1, ← lintegral_indicator_one_of_nullMeasurableSet ((hS_m.inter hEN_m).mono_ac Measure.restrict_le_self.absolutelyContinuous)]
    refine lintegral_congr_ae (hae_match.mono fun ω ⟨hd_iff, hrest⟩ => ?_)
    by_cases hEN : ω ∈ E_N
    · obtain ⟨h1, h2, h3⟩ := hrest hEN
      simp only [ΨL, SL, Set.indicator_apply, mem_setOf_eq, mem_inter_iff, hEN, and_true, hd_iff.2 hEN,
        true_and, obsOf, FN, h1, h2, h3, hFs ω, Pi.one_apply]
    · simp only [ΨL, SL, Set.indicator_apply, mem_setOf_eq, mem_inter_iff, hEN, and_false, ↓reduceIte,
        show ¬ (doneOf (FN ω, ((F ω).cursor N).h) = true) from fun ht => hEN (hd_iff.1 ht), false_and]
  have hRHS_eq : ∫⁻ ω in (fun ω => (prior ω, (F ω).endHistory, (F ω).side, (F ω).remaining)) ⁻¹' A,
      ((passWord k (F ω).side (F ω).remaining).field k) B ∂P.restrict E_N =
      ∫⁻ ω, ΨR (FN ω, ((F ω).cursor N).h) ∂P.restrict E_0 := by
    -- Use `setLIntegral_eq_lintegral_indicator_of_nullMeasurableSet` cleanly:
    have hrest_eq : (P.restrict E_N).restrict ((fun ω => (prior ω, (F ω).endHistory, (F ω).side, (F ω).remaining)) ⁻¹' A) =
        (P.restrict E_0).restrict (((fun ω => (prior ω, (F ω).endHistory, (F ω).side, (F ω).remaining)) ⁻¹' A) ∩ E_N) := by
      rw [Measure.restrict_restrict₀' hEN_m, Measure.restrict_restrict₀' hE0_m, inter_assoc, inter_eq_left.2 hsub]
    rw [hrest_eq, setLIntegral_eq_lintegral_indicator_of_nullMeasurableSet
      ((hA_pre_m.inter hEN_m).mono_ac Measure.restrict_le_self.absolutelyContinuous)]
    refine lintegral_congr_ae (hae_match.mono fun ω ⟨hd_iff, hrest⟩ => ?_)
    by_cases hEN : ω ∈ E_N
    · obtain ⟨h1, h2, _⟩ := hrest hEN
      simp only [ΨR, SR, Set.indicator_apply, mem_setOf_eq, mem_inter_iff, mem_preimage, hEN, and_true,
        hd_iff.2 hEN, true_and, obsOf, FN, h1, h2, hFs ω]
    · simp only [ΨR, SR, Set.indicator_apply, mem_setOf_eq, mem_inter_iff, mem_preimage, hEN, and_false,
        ↓reduceIte, show ¬ (doneOf (FN ω, ((F ω).cursor N).h) = true) from fun ht => hEN (hd_iff.1 ht), false_and]
  rw [hLHS_eq, hRHS_eq, lintegral_comp_of_given hGN hΨL_m, lintegral_comp_of_given hGN hΨR_m]
  -- Step 2: Equate the fiberwise integrals under `((F ω).cursor N).w.field k` for a.e. `ω ∈ E_0`!
  have hae_E0 : ∀ᵐ ω ∂P.restrict E_0, ω ∈ E_0 := by
    rw [ae_restrict_iff' hE0_m]; exact Eventually.of_forall fun _ h => h
  refine lintegral_congr_ae ?_
  filter_upwards [hae_E0, Measure.ae_restrict_of_ae (hFdata.and (hu_valid.and (hterm.and (hgeomN.and hgeomDone))))] with
    ω hE0 ⟨hdata, hval, htermω, hgN, hgD⟩
  set cN := (F ω).cursor N
  set w := cN.w
  have hndN : cN.done = false := hE0
  have hwok : PassWordOK k s w := hgN.word_ok
  haveI : IsProbabilityMeasure (w.field k) := isProbabilityMeasure_word_field hk.1 hwok.1
  have hcN := hcN_eq ω hE0 hgN
  obtain ⟨_, _, _, hcontN, hmapsN, hdiffN, hinjN, hdomN, hpoleN, _⟩ := hgN.chart_spec hndN
  by_cases hrdy : w.ready
  · -- Active branch (`w.ready`): disintegrate over `a = sampleStage (k, w, y)` via `active_step_disintegration.2`!
    let aFn : HField → Stage := fun y => sampleStage (k, w, y)
    have haFn_m : Measurable aFn :=
      sampler_sampleStage.1.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    let E_top : Set HField := {y | (aFn y).life = ⊤}
    have hEtop_m : MeasurableSet E_top :=
      measurableSet_eq_fun (PathMeasurable.measurable_life.comp haFn_m) measurable_const
    -- Every `Stage`-only observable on the fiber `FN ω`:
    let arcA : Stage → Curve := fun a =>
      cN.past.join (N42_1RecordOperations.mapCurve (cN_code (FN ω)) (Curve.ofRaw (PathMeasurable.raw a)))
    have harcA_m : Measurable arcA :=
      CurveMeasCore.measurable_join.comp (measurable_const.prodMk
        (N42_1RecordOperations.measurable_mapCurve.comp (measurable_const.prodMk PathMeasurable.measurable_path')))
    let recA : Stage → Curve × Word × Bool × (Sph → Sph) := fun a =>
      recordCode (cN_code (FN ω), w, true, arcA a)
    have hrecA_m : Measurable recA :=
      measurable_recordCode.comp (measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk harcA_m)))
    let endHistA : Stage → ℕ → Curve × Word × Bool × (Sph → Sph) := fun a i =>
      if i ≤ N then (F ω).history N i else recA a
    have hendA_m : Measurable endHistA := measurable_pi_iff.2 fun i => by
      by_cases hi : i ≤ N
      · simp only [endHistA, hi, ↓reduceIte]; exact measurable_const
      · simp only [endHistA, hi, ↓reduceIte]; exact hrecA_m
    let remA : Stage → Wall := fun a => remCode_joint s (u_of (prior ω), endHistA a)
    have hremA_m : Measurable remA := (measurable_remCode_joint s).comp (measurable_const.prodMk hendA_m)
    let obsA : Stage → X × (ℕ → Curve × Word × Bool × (Sph → Sph)) × Side × Wall := fun a =>
      (prior ω, endHistA a, s, remA a)
    have hobsA_m : Measurable obsA :=
      measurable_const.prodMk (hendA_m.prodMk (measurable_const.prodMk hremA_m))
    let retA : Stage → C(N42_1ChartRead.K, Sph) := fun a => N7_3Pocket.wallChartAt s.opp s.opp.sign (arcA a)
    have hretA_m : Measurable retA := (N7_3Pocket.measurable_wallChartAt s.opp s.opp.sign).comp harcA_m
    let qA : Stage → C(N42_1ChartRead.K, Sph) := fun a =>
      N7_3Pocket.wallChartAt s.opp s.opp.sign (Curve.ofRaw (PathMeasurable.raw a))
    have hqA_m : Measurable qA := (N7_3Pocket.measurable_wallChartAt s.opp s.opp.sign).comp PathMeasurable.measurable_path'
    let affA : Stage → ℝ × ℝ := fun a => invAtI (N42_1RecordOperations.compCode (cN_code (FN ω), qA a), retA a)
    have haffA_m : Measurable affA :=
      measurable_invAtI.comp ((N42_1RecordOperations.measurable_compCode.comp (measurable_const.prodMk hqA_m)).prodMk hretA_m)
    -- Jointly measurable target integrand `φL (a, h_pock)` on `Stage × HField`:
    let φL : Stage × HField → ℝ≥0∞ :=
      ({p : Stage × HField | obsA p.1 ∈ A ∧ affPull (p.2, affA p.1) ∈ B}).indicator 1
    have hφL_m : Measurable φL :=
      measurable_const.indicator (((hobsA_m.comp measurable_fst) hA).inter
        ((measurable_affPull.comp (measurable_snd.prodMk (haffA_m.comp measurable_fst))) hB))
    let qMeanA : Stage → ℂ → ℝ := fun a =>
      Classical.epsilon (InteractingSLE.IsBoundedHarmonicExtension
        ((incident a.path s.opp.sign).pocketHeights w k) ((incident a.path s.opp.sign).changes w))
    -- On `GoodReg ∩ E_top`, `terminal_active_affine_of_cursor` identifies `(affA a, remA a, qMeanA a)`!
    have hgood_y : ∀ y : HField, (w, y) ∈ GoodReg → y ∈ E_top →
        let a := aFn y
        let qN := incident a.path s.opp.sign
        let ta : TermArc := ⟨k, s, (F ω).data, (F ω).field, cN.past.join (a.path.map cN.chart)⟩
        E_pock (qA a, y) = qN.inPocket k y ∧
        remA a = ta.remaining ∧
        (∃ (lam_s y₀ : ℝ), 0 < lam_s ∧ affA a = (lam_s, y₀) ∧
          (∀ z ∈ QuantumZipper.H, qMeanA a ((lam_s : ℂ) * z + (y₀ : ℂ)) = (passWord k s ta.remaining).mean k z) ∧
          IsProbabilityMeasure (gffLaw hWin (qMeanA a)) ∧
          (gffLaw hWin (qMeanA a)).map (fun h => affPull (h, affA a)) = (passWord k s (remA a)).field k ∧
          ((passWord k s (remA a)).field k).map (fun h => affPull (h, (lam_s⁻¹, -y₀ / lam_s))) = gffLaw hWin (qMeanA a)) := by
      intro y hyReg hyTop
      obtain ⟨hgen, hW, hW0, hasimp, hadisj, htop_fin, _, _⟩ := hGood_sub hyReg hrdy
      set a := aFn y
      set qN := incident a.path s.opp.sign
      set ta : TermArc := ⟨k, s, (F ω).data, (F ω).field, cN.past.join (a.path.map cN.chart)⟩
      have hachord : halfChord a.path := ⟨N4_3Start.path_start hgen, htop_fin hyTop, path_in_closure_half hgen⟩
      have hpiece := pieceSpec_terminal_active_of_cursor hk hval hgN hndN hrdy ⟨hgen, hW, hW0, hasimp, hachord, hadisj⟩
      obtain ⟨lam_s, y₀, hlam, hfac, _, hmean⟩ :=
        terminal_active_affine_of_cursor hk hval hgN hndN hrdy hyTop ⟨hgen, hW, hW0, hasimp, hachord, hadisj⟩ hpiece
      have hta_fin : ta.arc.finish = pole := by simp [ta, N7_3Base.curve_finish_join, Curve.finish, hachord.2.1, hpoleN]
      have hta_good := termArc_good_of_pieceSpec hk hta_fin hpiece
      have harc_eq : arcA a = ta.arc := by
        show cN.past.join (N42_1RecordOperations.mapCurve (cN_code (FN ω)) (Curve.ofRaw (PathMeasurable.raw a))) = _
        rw [← PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated hgen)]
        exact congrArg (cN.past.join ·) (N42_1RecordOperations.mapCurve_eq hcontN hcN (path_in_closure_half hgen))
      have hsInf_eq : sInf {n : ℕ | (endHistA a n).2.2.1 = true} = N + 1 := by
        refine le_antisymm (Nat.sInf_le (by simp [endHistA, recA, recordCode])) ?_
        by_contra hlt; push_neg at hlt
        have hmem := Nat.sInf_mem (⟨N + 1, by simp [endHistA, recA, recordCode]⟩ : Set.Nonempty _)
        have hleN : sInf {n : ℕ | (endHistA a n).2.2.1 = true} ≤ N := Nat.lt_succ_iff.1 hlt
        simp only [endHistA, hleN, ↓reduceIte, Pass.history, min_eq_left hleN, Cursor.record] at hmem
        have hmono : ∀ j ≤ N, ((F ω).cursor j).done = true → ((F ω).cursor N).done = true := fun j hj => by
          induction hj with
          | refl => exact id
          | step _ ih => intro ht; change ((F ω).cursor _).step _ _ |> Cursor.done = _; unfold Cursor.step; rw [if_pos (ih ht)]; exact ih ht
        rw [hmono _ hleN hmem] at hndN; exact Bool.noConfusion hndN
      have hrem_eq : remA a = ta.remaining := by
        unfold remA; rw [← hdata]
        exact remCode_eq_termArc rfl rfl hta_good (by rw [hsInf_eq]; simp [endHistA, recA, recordCode, harc_eq])
      have hqfp := N7_3Pocket.full_ray_pocket hasimp hachord hadisj
      have hqof : qN.ofChord a.path := hqfp.1.1
      have hqpf := N4_5J.pocket_facts hqof
      have hq_spec : N9_8.ispec a.path s.opp.sign qN := hqfp.1
      have hpock_eq : E_pock (qA a, y) = qN.inPocket k y := by
        unfold qA; rw [← PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated hgen)]
        exact (hE_pock_eq _ a.path qN hqof hqfp.2.1
          (N7_3Pocket.wallChartAt_spec (by show 0 < s.opp.sign * s.opp.sign; rw [Side.sign_sq]; norm_num) hq_spec) y).symm
      have hq_chart : ∀ z : N42_1ChartRead.K, qA a z = qN.chart z := fun z => by
        unfold qA; rw [← PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated hgen)]
        have hfit := (N7_3Pocket.wallChartAt_and_fit (s := s.opp) (x := s.opp.sign)
          (by show 0 < s.opp.sign * s.opp.sign; rw [Side.sign_sq]; norm_num) hq_spec).1 z.2
        rwa [N7_3Pocket.fill_at _ z.2] at hfit
      have hret_chart : ∀ z : N42_1ChartRead.K, retA a z = ta.retained.chart z := fun z => by
        have hfp_p := N7_3Pocket.full_ray_pocket hta_good.2.2.1 hta_good.2.1 hta_good.2.2.2.1
        have hspec : N9_8.ispec ta.arc s.opp.sign ta.retained := hfp_p.1
        have hfit := (N7_3Pocket.wallChartAt_and_fit (s := s.opp) (x := s.opp.sign)
          (by show 0 < s.opp.sign * s.opp.sign; rw [Side.sign_sq]; norm_num) hspec).1 z.2
        unfold retA; rw [harc_eq]; rwa [N7_3Pocket.fill_at _ z.2] at hfit
      have hq_maps : ∀ z : N42_1ChartRead.K, qA a z ∈ closure half := fun z => by
        rw [hq_chart z]
        have hm : MapsTo qN.chart half half := by
          rintro _ ⟨w', hw', rfl⟩
          have hne : qN.chart (pt w') ≠ pole := fun hp =>
            OnePoint.coe_ne_infty w' (hqof.2.2.2.2.1.2 (N1_1.pt_mem_cl (le_of_lt hw')) N1_1.pole_mem_closure_half
              (hp.trans (by have := hqof.2.2.2.2.1.1.2.2; rwa [hqfp.2.2.2.2.2, hachord.2.1] at this).symm))
          exact ⟨localCoord qN.chart w', hqpf.2.1 hw', N17_2Chart.pt_value hne⟩
        exact hm.closure_of_continuousOn hqof.2.2.2.2.1.1.1.2 z.2
      have hcomp_eq : ∀ z : N42_1ChartRead.K,
          N42_1RecordOperations.compCode (cN_code (FN ω), qA a) z = (cN.chart ∘ qN.chart) z := fun z => by
        rw [N42_1RecordOperations.compCode_eq hq_maps z, hcN, hq_chart]; rfl
      have hq_fin_H : ∀ z ∈ QuantumZipper.H, qN.chart (pt z) ≠ pole := fun z hz hp =>
        OnePoint.coe_ne_infty z (hqof.2.2.2.2.1.2 (N1_1.pt_mem_cl (le_of_lt hz)) N1_1.pole_mem_closure_half
          (hp.trans (by have := hqof.2.2.2.2.1.1.2.2; rwa [hqfp.2.2.2.2.2, hachord.2.1] at this).symm))
      have hcomp_lc : ∀ z ∈ QuantumZipper.H, localCoord (cN.chart ∘ qN.chart) z =
          localCoord cN.chart (localCoord qN.chart z) := fun z hz => by
        simp only [localCoord, Function.comp_apply, (N17_2Chart.pt_value (hq_fin_H z hz)).symm]
      have hret_fin_I : ta.retained.chart (pt Complex.I) ≠ pole := fun hp => by
        have hpf := N4_5J.pocket_facts hta_good.2.2.2.2.1
        have : localCoord ta.retained.chart Complex.I = 0 := by simp [localCoord, hp, value]
        have hm := hpf.2.1 (show Complex.I ∈ QuantumZipper.H by show 0 < Complex.I.im; simp)
        rw [this] at hm; simp [QuantumZipper.H] at hm
      have haff_eq : affA a = (lam_s, y₀) :=
        invAtI_eq hlam hcomp_eq hret_chart
          ((hdiffN.comp hqpf.1 hqpf.2.1).congr fun z hz => hcomp_lc z hz)
          (fun z₁ h1 z₂ h2 he => by rw [hcomp_lc z₁ h1, hcomp_lc z₂ h2] at he; exact hqpf.2.2.1 h1 h2 (hinjN (hqpf.2.1 h1) (hqpf.2.1 h2) he))
          (fun z hz => by
            show cN.chart (qN.chart (pt z)) ≠ pole
            rw [(N17_2Chart.pt_value (hq_fin_H z hz)).symm]; exact hgN.finite_on_cl hndN _ (le_of_lt (hqpf.2.1 hz)))
          hret_fin_I hfac
      have hfwd : (gffLaw hWin (qMeanA a)).map (fun h => affPull (h, affA a)) = (passWord k s (remA a)).field k := by
        rw [haff_eq, hrem_eq]
        have heq_f : (fun h : HField => affPull (h, (lam_s, y₀))) =
            pullAdd hWin (fun z => (lam_s : ℂ) * z + (y₀ : ℂ)) (fun _ => 0) := by
          funext h; simp [affPull, hlam]
        rw [heq_f]; exact hpull_aff hlam hmean
      have hinv_p : ((passWord k s (remA a)).field k).map (fun h => affPull (h, (lam_s⁻¹, -y₀ / lam_s))) =
          gffLaw hWin (qMeanA a) := by
        rw [hrem_eq]
        have hlam_inv : 0 < lam_s⁻¹ := inv_pos.2 hlam
        have heq_f : (fun h : HField => affPull (h, (lam_s⁻¹, -y₀ / lam_s))) =
            pullAdd hWin (fun z => (lam_s⁻¹ : ℂ) * z + ((-y₀ / lam_s : ℝ) : ℂ)) (fun _ => 0) := by
          funext h; simp [affPull, hlam_inv]
        rw [heq_f]
        refine hpull_aff hlam_inv fun z hz => ?_
        have harg_H : (lam_s⁻¹ : ℂ) * z + ((-y₀ / lam_s : ℝ) : ℂ) ∈ QuantumZipper.H := by
          show 0 < ((lam_s⁻¹ : ℂ) * z + ((-y₀ / lam_s : ℝ) : ℂ)).im
          simp [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re]; exact mul_pos hlam_inv hz
        have hmul : (lam_s : ℂ) * ((lam_s⁻¹ : ℂ) * z + ((-y₀ / lam_s : ℝ) : ℂ)) + (y₀ : ℂ) = z := by
          have hl : (lam_s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hlam.ne'
          push_cast; field_simp [hl]; ring
        have := hmean _ harg_H; rwa [hmul] at this
      have hprob_rem : IsProbabilityMeasure ((passWord k s (remA a)).field k) := by
        rw [hrem_eq]; exact isProbabilityMeasure_word_field hk.1 (passWord_ok hk s hta_good.2.2.2.2.2.2.1.1).1
      have hprob_q : IsProbabilityMeasure (gffLaw hWin (qMeanA a)) := by
        rw [← hinv_p]; exact (Measure.isProbabilityMeasure_map_iff (measurable_affPull.comp (measurable_id.prodMk measurable_const)).aemeasurable).2 inferInstance
      exact ⟨hpock_eq, hrem_eq, lam_s, y₀, hlam, haff_eq, hmean, hprob_q, hfwd, hinv_p⟩
    -- Build `Given ((w.field k).restrict E_top) aFn (fun y => E_pock (qA (aFn y), y)) (fun a => gffLaw hWin (qMeanA a))`!
    let P_top : Measure HField := (w.field k).restrict E_top
    haveI : IsFiniteMeasure P_top := inferInstance
    let invParams : ℝ × ℝ → ℝ × ℝ := fun p => (p.1⁻¹, -p.2 / p.1)
    have hinvParams_m : Measurable invParams :=
      (measurable_fst.inv).prodMk (measurable_snd.neg.div measurable_fst)
    let K_surr : Stage → Measure HField := fun a =>
      ((passWord k s (remA a)).field k).map (fun h => affPull (h, invParams (affA a)))
    have hKsurr_m : Measurable K_surr := by
      refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
      have hset_m : MeasurableSet {p : HField × (ℝ × ℝ) | affPull p ∈ S} := measurable_affPull hS
      have hker_m : Measurable fun a : Stage => (passWord k s (remA a)).field k :=
        (N7_3Base.measurable_word_field k).comp ((measurable_passWord k s).comp hremA_m)
      have heval : (fun a : Stage => K_surr a S) = fun a =>
          ∫⁻ h, ({p : (ℝ × ℝ) × HField | affPull (p.2, p.1) ∈ S}).indicator 1 (invParams (affA a), h)
            ∂(passWord k s (remA a)).field k := by
        funext a
        rw [Measure.map_apply (measurable_affPull.comp (measurable_id.prodMk measurable_const)) hS,
          ← lintegral_indicator_one ((measurable_affPull.comp (measurable_id.prodMk measurable_const)) hS)]
        refine lintegral_congr fun h => ?_
        by_cases hh : affPull (h, invParams (affA a)) ∈ S <;> simp [hh]
      rw [heval]
      let κ : ProbabilityTheory.Kernel Stage HField := ⟨fun a => (passWord k s (remA a)).field k, hker_m⟩
      haveI : ProbabilityTheory.IsSFiniteKernel κ :=
        ProbabilityTheory.IsFiniteKernel.isSFiniteKernel (κ := κ) (by
          refine ⟨1, fun a => ?_⟩
          have : (passWord k s (remA a)).field k univ ≤ 1 := by
            by_cases hvalid : (remA a).valid
            · exact (isProbabilityMeasure_word_field hk.1 (passWord_ok hk s hvalid).1).measure_univ.le
            · -- `gffLaw hWin m` is ALWAYS a probability measure for every `m : ℂ → ℝ`!
              exact (N25_2.isProbabilityMeasure_gffLaw _ _).measure_univ.le
          exact this.trans_lt ENNReal.one_lt_top)
      have hf_m : Measurable fun p : Stage × HField =>
          ({q : (ℝ × ℝ) × HField | affPull (q.2, q.1) ∈ S}).indicator (1 : (ℝ × ℝ) × HField → ℝ≥0∞)
            (invParams (affA p.1), p.2) :=
        (measurable_const.indicator
          ((measurable_affPull.comp (measurable_snd.prodMk measurable_fst)) hS)).comp
          ((hinvParams_m.comp (haffA_m.comp measurable_fst)).prodMk measurable_snd)
      exact hf_m.lintegral_kernel_prod_right'
    have hae_top_good : ∀ᵐ y ∂P_top, (w, y) ∈ GoodReg ∧ y ∈ E_top :=
      (Measure.ae_restrict_of_ae (hGood_full hwok)).and (ae_restrict_mem hEtop_m)
    have hK_ae : (fun a => gffLaw hWin (qMeanA a)) =ᵐ[P_top.map aFn] K_surr := by
      refine ae_map_of_ae haFn_m.aemeasurable (hae_top_good.mono fun y ⟨hy1, hy2⟩ => ?_)
      obtain ⟨_, _, lam_s, y₀, _, haff, _, _, _, hinv_p⟩ := hgood_y y hy1 hy2
      show gffLaw hWin (qMeanA (aFn y)) = K_surr (aFn y)
      unfold K_surr; rw [haff]; exact hinv_p.symm
    have hG_top : Given P_top aFn (fun y => E_pock (qA (aFn y), y)) (fun a => gffLaw hWin (qMeanA a)) := by
      refine ⟨haFn_m.aemeasurable, (hE_pock_m.comp ((hqA_m.comp haFn_m).prodMk measurable_id)).aemeasurable,
        hKsurr_m.aemeasurable.congr hK_ae.symm,
        ae_map_of_ae haFn_m.aemeasurable (hae_top_good.mono fun y ⟨hy1, hy2⟩ => (hgood_y y hy1 hy2).2.2.choose_spec.choose_spec.2.2.2.1),
        fun A_s B_s hAs hBs => ?_⟩
      have hdis := (active_step_disintegration hk hwok hrdy).2 A_s B_s hAs hBs
      rw [Measure.restrict_apply' hEtop_m, Measure.restrict_restrict' hEtop_m]
      have h1 : P_top {y | aFn y ∈ A_s ∧ E_pock (qA (aFn y), y) ∈ B_s} =
          (w.field k) {y | aFn y ∈ A_s ∧ (aFn y).life = ⊤ ∧ (incident (aFn y).path s.opp.sign).inPocket k y ∈ B_s} := by
        rw [Measure.restrict_apply' hEtop_m]
        refine measure_congr ?_
        filter_upwards [hGood_full hwok] with y hy
        exact propext (by
          by_cases htop : (aFn y).life = ⊤
          · have hp := (hgood_y y hy htop).1; simp [E_top, htop, hp]
          · simp [E_top, htop])
      rw [← Measure.restrict_apply' hEtop_m, h1, hdis]
      have hset : (aFn ⁻¹' A_s) ∩ E_top = {y | aFn y ∈ A_s ∧ (aFn y).life = ⊤} := by ext y; simp [E_top]
      rw [hset]
    -- Rewrite LHS and RHS on `w.field k` to integrals over `P_top` and apply `lintegral_comp_of_given hG_top`!
    have hL_top : ∫⁻ y, ΨL (FN ω, y) ∂w.field k = ∫⁻ y, φL (aFn y, E_pock (qA (aFn y), y)) ∂P_top := by
      rw [setLIntegral_eq_lintegral_indicator_of_nullMeasurableSet hEtop_m.nullMeasurableSet]
      refine lintegral_congr_ae (Eventually.of_forall fun y => ?_)
      by_cases htop : (aFn y).life = ⊤
      · have hdone_t : doneOf (FN ω, y) = true := by
          unfold doneOf stOf stepCode; simp [FN, hrdy, aFn, htop]
        have hobs_eq : obsOf (FN ω, y) = obsA (aFn y) := by
          simp [obsOf, obsA, endHistOf, endHistA, remOf, remA, stOf, stepCode, FN, hrdy, aFn, htop, recA, arcA]
        have hnoise_eq : noiseCodeOf (FN ω, y) = affPull (E_pock (qA (aFn y), y), affA (aFn y)) := by
          simp [noiseCodeOf, affA, qCodeOf, qA, retCodeOf, retA, arcOfS, arcA, stOf, stepCode, aStageOf, FN, hrdy, aFn, htop]
        simp [ΨL, SL, φL, E_top, htop, hdone_t, hobs_eq, hnoise_eq]
      · have hdone_f : doneOf (FN ω, y) = false := by
          unfold doneOf stOf stepCode; simp [FN, hrdy, aFn, htop]
        simp [ΨL, SL, E_top, htop, hdone_f]
    have hR_top : ∫⁻ y, ΨR (FN ω, y) ∂w.field k =
        ∫⁻ y, (obsA ⁻¹' A).indicator (fun a => (passWord k s (remA a)).field k B) (aFn y) ∂P_top := by
      rw [setLIntegral_eq_lintegral_indicator_of_nullMeasurableSet hEtop_m.nullMeasurableSet]
      refine lintegral_congr_ae (Eventually.of_forall fun y => ?_)
      by_cases htop : (aFn y).life = ⊤
      · have hdone_t : doneOf (FN ω, y) = true := by
          unfold doneOf stOf stepCode; simp [FN, hrdy, aFn, htop]
        have hobs_eq : obsOf (FN ω, y) = obsA (aFn y) := by
          simp [obsOf, obsA, endHistOf, endHistA, remOf, remA, stOf, stepCode, FN, hrdy, aFn, htop, recA, arcA]
        have hrem_eq : remOf (FN ω, y) = remA (aFn y) := by
          simp [remOf, remA, endHistOf, endHistA, stOf, stepCode, FN, hrdy, aFn, htop, recA, arcA]
        simp [ΨR, SR, E_top, htop, hdone_t, hobs_eq, hrem_eq]
      · have hdone_f : doneOf (FN ω, y) = false := by
          unfold doneOf stOf stepCode; simp [FN, hrdy, aFn, htop]
        simp [ΨR, SR, E_top, htop, hdone_f]
    rw [hL_top, hR_top, lintegral_comp_of_given hG_top hφL_m]
    refine lintegral_congr_ae (hae_top_good.mono fun y ⟨hy1, hy2⟩ => ?_)
    obtain ⟨_, _, _, _, _, _, _, _, hfwd, _⟩ := hgood_y y hy1 hy2
    by_cases hA_mem : obsA (aFn y) ∈ A
    · rw [Set.indicator_of_mem hA_mem]
      have hind : (fun h_p : HField => φL (aFn y, h_p)) =
          ((fun h_p : HField => affPull (h_p, affA (aFn y))) ⁻¹' B).indicator 1 := by
        ext h_p; by_cases hB_mem : affPull (h_p, affA (aFn y)) ∈ B <;> simp [φL, hA_mem, hB_mem]
      rw [hind, lintegral_indicator_one ((measurable_affPull.comp (measurable_id.prodMk measurable_const)) hB),
        ← Measure.map_apply (measurable_affPull.comp (measurable_id.prodMk measurable_const)) hB, hfwd]
    · rw [Set.indicator_of_notMem hA_mem]
      have h0 : (fun h_p : HField => φL (aFn y, h_p)) = fun _ => 0 := by ext h_p; simp [φL, hA_mem]
      rw [h0, lintegral_zero]
  · -- Connect branch (`¬ w.ready`): deterministic `done_{N+1}`, `obs`, `rem`, and `(lam_s, y₀)`!
    by_cases hE : w.sites s ∩ s.ray = ∅
    · -- `done_{N+1} = true` for EVERY `y : HField` (including `y = cN.h`, so `ω ∈ E_N` and `length = N + 1`!)
      have hstep_cur : (F ω).cursor (N + 1) = cN.step k s := by
        change cN.step (F ω).k (F ω).side = _; rw [hFk ω, hFs ω]
      have hdone1 : ((F ω).cursor (N + 1)).done = true := by
        rw [hstep_cur]; unfold Cursor.step Cursor.connect; simp [hndN, hrdy, hE]
      have hlen : (F ω).length = N + 1 := by
        have hle : (F ω).length ≤ N + 1 := Nat.sInf_le hdone1
        have hgt : N < (F ω).length := by
          by_contra hleN; push_neg at hleN
          have hmono : ∀ a b, a ≤ b → ((F ω).cursor a).done = true → ((F ω).cursor b).done = true := by
            intro a b hab; induction hab with
            | refl => exact id
            | step _ ih => intro ht; change ((F ω).cursor _).step _ _ |> Cursor.done = _; unfold Cursor.step; rw [if_pos (ih ht)]; exact ih ht
          rw [hmono _ _ hleN (Nat.sInf_mem htermω)] at hndN; exact Bool.noConfusion hndN
        omega
      obtain ⟨lam_s, y₀, hlam, hfac, _, hmean⟩ := terminal_connect_affine hk (hFk ω) hval N hlen
        (hFs ω ▸ hgN) (hFs ω ▸ hgD) hndN hrdy
      have hgood := (pass_good_of_cursorGeom hk (hFk ω) hval htermω (hlen ▸ hgD)).1
      -- Every `y` yields the exact same `stOf`, `obsOf`, `remOf`, `retCodeOf` as `cN.h`!
      have hconst_y : ∀ y : HField,
          doneOf (FN ω, y) = true ∧ obsOf (FN ω, y) = obsOf (FN ω, cN.h) ∧
          remOf (FN ω, y) = (F ω).remaining ∧
          noiseCodeOf (FN ω, y) = pullAdd hWin (fun z => (lam_s : ℂ) * z + (y₀ : ℂ)) (fun _ => 0) y := fun y => by
        have hst1 : (stOf (FN ω, y)).1 = (stOf (FN ω, cN.h)).1 := by
          unfold stOf stepCode; simp [FN, hrdy, hE]
        have hdone_y : doneOf (FN ω, y) = true := by unfold doneOf stOf stepCode; simp [FN, hrdy, hE]
        have hend_y : endHistOf (FN ω, y) = endHistOf (FN ω, cN.h) := by
          funext i; unfold endHistOf; split_ifs; rfl; rw [hst1]
        have hrem_y : remOf (FN ω, y) = (F ω).remaining := by
          have hend_eq : endHistOf (FN ω, cN.h) = (F ω).endHistory := by
            have hd_eq : N42_1RecordOperations.mapCurve (cN_code (FN ω)) (alongRay s) = (alongRay s).map cN.chart :=
              N42_1RecordOperations.mapCurve_eq hcontN hcN (by
                rintro _ ⟨r, _, rfl⟩; unfold alongRay; split_ifs
                · exact N4_5J.realPt_mem_closure _
                · exact N1_1.pole_mem_closure_half)
            funext i; unfold endHistOf Pass.endHistory; split_ifs with hi
            · simp [FN, Pass.history, min_eq_left hi]
            · have hge : N + 1 ≤ i := by omega
              have hstay : ∀ m, (F ω).cursor (N + 1 + m) = (F ω).cursor (N + 1) := fun m => by
                induction m with
                | zero => rfl
                | succ m ih => change ((F ω).cursor (N + 1 + m)).step _ _ = _; rw [ih]; unfold Cursor.step; rw [if_pos hdone1]
              have := hstay (i - (N + 1)); rw [Nat.add_sub_cancel' hge] at this; rw [this, hstep_cur]
              simp only [stOf, stepCode, FN, hrdy, hE, ↓reduceIte, Cursor.step, hndN, Bool.false_eq_true,
                Cursor.connect, Cursor.complete, Cursor.record, recordCode, Pass.history, min_self, hd_eq]
              refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
              funext z; unfold N42_1ChartRead.eval; split_ifs with hz; exact hcN ⟨z, hz⟩; rfl
          unfold remOf; rw [hend_y, hend_eq, ← hdata]; exact remCode_eq_remaining (hFs ω) rfl hgood
        have hret_y : ∀ z : N42_1ChartRead.K, retCodeOf (FN ω, y) z = (F ω).retained.chart z := by
          have hfp_p := N7_3Pocket.full_ray_pocket hgood.2.2.1 hgood.2.1 hgood.2.2.2.1
          have hspec : N9_8.ispec (F ω).arc s.opp.sign (F ω).retained := by
            simpa [hFs ω] using hfp_p.1
          have hfit := (N7_3Pocket.wallChartAt_and_fit (s := s.opp) (x := s.opp.sign)
            (by show 0 < s.opp.sign * s.opp.sign; rw [Side.sign_sq]; norm_num) hspec).1
          have harc_y : arcOfS (FN ω, y) = (F ω).arc := by
            have hd_eq : N42_1RecordOperations.mapCurve (cN_code (FN ω)) (alongRay s) = (alongRay s).map cN.chart :=
              N42_1RecordOperations.mapCurve_eq hcontN hcN (by
                rintro _ ⟨r, _, rfl⟩; unfold alongRay; split_ifs
                · exact N4_5J.realPt_mem_closure _
                · exact N1_1.pole_mem_closure_half)
            show (stOf (FN ω, y)).1.2.2.2 = ((F ω).cursor (F ω).length).past
            rw [hlen, hstep_cur]; simp [stOf, stepCode, FN, hrdy, hE, Cursor.step, hndN, Cursor.connect,
              Cursor.complete, Pass.history, min_self, Cursor.record, hd_eq]
          intro z; unfold retCodeOf; rw [harc_y]
          have h1 := hfit z.2; rwa [N7_3Pocket.fill_at _ z.2] at h1
        have hret_fin_I : (F ω).retained.chart (pt Complex.I) ≠ pole := fun hp => by
          have hpf := N4_5J.pocket_facts hgood.2.2.2.2.1
          have : localCoord (F ω).retained.chart Complex.I = 0 := by simp [localCoord, hp, value]
          have hm := hpf.2.1 (show Complex.I ∈ QuantumZipper.H by show 0 < Complex.I.im; simp)
          rw [this] at hm; simp [QuantumZipper.H] at hm
        have hinv_y : invAtI (cN_code (FN ω), retCodeOf (FN ω, y)) = (lam_s, y₀) :=
          invAtI_eq hlam hcN hret_y hdiffN hinjN (fun z hz => hgN.finite_on_cl hndN z (le_of_lt hz)) hret_fin_I hfac
        refine ⟨hdone_y, by simp [obsOf, hend_y, remOf], hrem_y, ?_⟩
        unfold noiseCodeOf; simp only [FN, hrdy, ↓reduceIte, hinv_y, affPull, hlam]
      by_cases hA_mem : obsOf (FN ω, cN.h) ∈ A
      · have hL : ∫⁻ y, ΨL (FN ω, y) ∂w.field k = (passWord k s (F ω).remaining).field k B := by
          have hind : (fun y : HField => ΨL (FN ω, y)) =
              ((fun y : HField => pullAdd hWin (fun z => (lam_s : ℂ) * z + (y₀ : ℂ)) (fun _ => 0) y) ⁻¹' B).indicator 1 := by
            ext y
            obtain ⟨hd, ho, _, hn⟩ := hconst_y y
            by_cases hB_mem : pullAdd hWin (fun z => (lam_s : ℂ) * z + (y₀ : ℂ)) (fun _ => 0) y ∈ B <;>
              simp [ΨL, SL, hd, ho, hA_mem, hn, hB_mem]
          have hm_pull : Measurable fun y : HField => pullAdd hWin (fun z => (lam_s : ℂ) * z + (y₀ : ℂ)) (fun _ => 0) y := by
            have heq : (fun y : HField => pullAdd hWin (fun z => (lam_s : ℂ) * z + (y₀ : ℂ)) (fun _ => 0) y) =
                fun y => affPull (y, (lam_s, y₀)) := by funext y; simp [affPull, hlam]
            rw [heq]; exact measurable_affPull.comp (measurable_id.prodMk measurable_const)
          rw [hind, lintegral_indicator_one (hm_pull hB), ← Measure.map_apply hm_pull hB]
          exact congrArg (fun μ : Measure HField => μ B) (hpull_aff hlam (by simpa [hFs ω] using hmean))
        have hR : ∫⁻ y, ΨR (FN ω, y) ∂w.field k = (passWord k s (F ω).remaining).field k B := by
          have heq : (fun y : HField => ΨR (FN ω, y)) = fun _ => (passWord k s (F ω).remaining).field k B := by
            funext y; obtain ⟨hd, ho, hr, _⟩ := hconst_y y
            simp [ΨR, SR, hd, ho, hA_mem, hr]
          rw [heq, lintegral_const, measure_univ, mul_one]
        rw [hL, hR]
      · have hL : (fun y : HField => ΨL (FN ω, y)) = fun _ => 0 := by
          funext y; obtain ⟨hd, ho, _, _⟩ := hconst_y y; simp [ΨL, SL, hd, ho, hA_mem]
        have hR : (fun y : HField => ΨR (FN ω, y)) = fun _ => 0 := by
          funext y; obtain ⟨hd, ho, _, _⟩ := hconst_y y; simp [ΨR, SR, hd, ho, hA_mem]
        rw [hL, hR]
    · -- `E ≠ ∅`: `done_{N+1} = false` for EVERY `y : HField`, so `ΨL = 0 = ΨR`!
      have hL : (fun y : HField => ΨL (FN ω, y)) = fun _ => 0 := by
        funext y
        have hdf : doneOf (FN ω, y) = false := by unfold doneOf stOf stepCode; simp [FN, hrdy, hE]
        simp [ΨL, SL, hdf]
      have hR : (fun y : HField => ΨR (FN ω, y)) = fun _ => 0 := by
        funext y
        have hdf : doneOf (FN ω, y) = false := by unfold doneOf stOf stepCode; simp [FN, hrdy, hE]
        simp [ΨR, SR, hdf]
      rw [hL, hR]

/-! ### 2. Single-pass inductive theorem `one_pass_good_and_fresh` -/

/-- Helper: measurable step map from `(prior, history n, w_n)` and `h_n` to the coded next step
`(prior, history (n+1), w_{n+1}, done_{n+1}, h_{n+1})`. -/
def nextObsOfCode {X : Type} (k : ℝ) (s : Side) (n : ℕ)
    (prior_x : X) (hist_n : ℕ → Curve × Word × Bool × (Sph → Sph))
    (cc_n : CodedCursor) (h_n : HField) :
    X × (ℕ → Curve × Word × Bool × (Sph → Sph)) × Word × Bool × HField :=
  let st := stepCode k s (cc_n, h_n)
  let hist_next : ℕ → Curve × Word × Bool × (Sph → Sph) := fun i =>
    if i ≤ n then hist_n i else recordCode st.1
  (prior_x, hist_next, st.1.2.1, st.1.2.2.1, st.2)

theorem measurable_nextObsOfCode {X : Type} [MeasurableSpace X] (k : ℝ) (s : Side) (n : ℕ) :
    Measurable fun p : (X × (ℕ → Curve × Word × Bool × (Sph → Sph)) × CodedCursor) × HField =>
      nextObsOfCode k s n p.1.1 p.1.2.1 p.1.2.2 p.2 := by
  have hst : Measurable fun p : (X × (ℕ → Curve × Word × Bool × (Sph → Sph)) × CodedCursor) × HField =>
      stepCode k s (p.1.2.2, p.2) :=
    (measurable_stepCode k s).comp ((measurable_snd.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd)
  refine (measurable_fst.comp measurable_fst).prodMk ?_
  refine (measurable_pi_iff.2 fun i => ?_).prodMk
    ((measurable_fst.comp (measurable_snd.comp (measurable_fst.comp hst))).prodMk
      ((measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_fst.comp hst)))).prodMk
        (measurable_snd.comp hst)))
  by_cases hi : i ≤ n
  · simp only [hi, ↓reduceIte]
    exact (measurable_pi_apply i).comp (measurable_fst.comp (measurable_snd.comp measurable_fst))
  · simp only [hi, ↓reduceIte]
    exact measurable_recordCode.comp (measurable_fst.comp hst)

/-- One-step induction of `Given` across `Cursor.step` (combining connect and active branches). -/
theorem given_next_step {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} [IsProbabilityMeasure P] {k : ℝ} (hk : ordinary k) (s : Side)
    {prior : Ω → X} (F : Ω → Pass) (hFk : ∀ ω, (F ω).k = k) (hFs : ∀ ω, (F ω).side = s)
    (n : ℕ)
    (hGn : Given (P.restrict {ω | ((F ω).cursor n).done = false})
      (fun ω => (prior ω, (F ω).history n, ((F ω).cursor n).w))
      (fun ω => ((F ω).cursor n).h) (fun z => z.2.2.field k))
    (hF_ae : AEMeasurable (fun ω => (prior ω, (F ω).history (n + 1), ((F ω).cursor (n + 1)).w))
      (P.restrict {ω | ((F ω).cursor (n + 1)).done = false}))
    (hH_ae : AEMeasurable (fun ω => ((F ω).cursor (n + 1)).h)
      (P.restrict {ω | ((F ω).cursor (n + 1)).done = false}))
    (hgeom_n : ∀ᵐ ω ∂P, CursorGeom k s (F ω).data (F ω).field ((F ω).cursor n))
    (hgeom_next : ∀ᵐ ω ∂P, CursorGeom k s (F ω).data (F ω).field ((F ω).cursor (n + 1)))
    (hcode_next : ∀ᵐ ω ∂P, ∀ j ≤ n + 1,
      let st := (stepCode k s)^[j] ((idCode, passWord k s (F ω).data, false, .const (pt 0)), (F ω).field)
      recordCode st.1 = ((F ω).cursor j).record ∧ st.1.2.1 = ((F ω).cursor j).w ∧
      st.1.2.2.1 = ((F ω).cursor j).done ∧ st.1.2.2.2 = ((F ω).cursor j).past ∧ st.2 = ((F ω).cursor j).h ∧
      (((F ω).cursor j).done = false → ∀ z : N42_1ChartRead.K, st.1.1 z = ((F ω).cursor j).chart z))
    (hEn_m : NullMeasurableSet {ω | ((F ω).cursor n).done = false} P)
    (hEnext_m : NullMeasurableSet {ω | ((F ω).cursor (n + 1)).done = false} P) :
    Given (P.restrict {ω | ((F ω).cursor (n + 1)).done = false})
      (fun ω => (prior ω, (F ω).history (n + 1), ((F ω).cursor (n + 1)).w))
      (fun ω => ((F ω).cursor (n + 1)).h) (fun z => z.2.2.field k) := by
  set E_n : Set Ω := {ω | ((F ω).cursor n).done = false}
  set E_next : Set Ω := {ω | ((F ω).cursor (n + 1)).done = false}
  have hsub : E_next ⊆ E_n := by
    intro ω hω
    by_contra hdone
    have ht : ((F ω).cursor n).done = true := Bool.eq_true_of_not_eq_false hdone
    have hstep : (F ω).cursor (n + 1) = (F ω).cursor n := by
      change ((F ω).cursor n).step (F ω).k (F ω).side = (F ω).cursor n
      unfold Cursor.step; rw [if_pos ht]
    rw [E_next, mem_setOf_eq, hstep, ht] at hω; exact Bool.noConfusion hω
  -- Measurability & probability-measure properties of the target kernel `z ↦ z.2.2.field k`!
  have hKm : AEMeasurable (fun z : X × (ℕ → Curve × Word × Bool × (Sph → Sph)) × Word => z.2.2.field k)
      ((P.restrict E_next).map (fun ω => (prior ω, (F ω).history (n + 1), ((F ω).cursor (n + 1)).w))) :=
    N7_3Base.aemeasurable_word_field_proj k
  have hKprob : ∀ᵐ z ∂(P.restrict E_next).map (fun ω => (prior ω, (F ω).history (n + 1), ((F ω).cursor (n + 1)).w)),
      IsProbabilityMeasure (z.2.2.field k) :=
    ae_map_of_ae hF_ae (Measure.ae_restrict_of_ae (hgeom_next.mono fun ω hg =>
      isProbabilityMeasure_word_field hk.1 hg.word_ok.1))
  refine ⟨hF_ae, hH_ae, hKm, hKprob, fun A B hA hB => ?_⟩
  -- Disintegrate BOTH sides under `P.restrict E_n` using `lintegral_comp_of_given hGn`!
  -- On every fiber `(x, hist, w)` with `PassWordOK k s w`, we evaluate the fiber integral over `h ~ w.field k`:
  --   * If `¬ w.ready` and `w.sites s ∩ s.ray = ∅`: `done_{n+1} = true`, so both fiber integrals are `0`.
  --   * If `¬ w.ready` and `w.sites s ∩ s.ray ≠ ∅`: `next` observation is deterministic in `(x, hist, w)` and
  --     `h_{n+1} = pullAdd (z ↦ z + x_s) 0 h`, whose pushforward under `w.field k` is `(w.atNewRoot k x_s).field k`
  --     by `hasLawOn_translate_word hk.1 hw.1 x_s`!
  --   * If `w.ready`: `a = sampleStage (k, w, h)` has law `stageLaw k w`, and by `active_step_disintegration.1 hk hw hrdy`,
  --     conditional on `a`, on `{a.life < ⊤}`, `h_{n+1} = a.active k h t` has law `(a.reword w t).field k`!
  -- Obtain the Borel-measurable `toCode` from `N4_6ChartCode.exists_continuous_code`
  -- so both `ΦL` and `ΦR` are genuine Borel measurable functions!
  obtain ⟨toCode, htoCode_m, htoCode_eq⟩ := N4_6ChartCode.exists_continuous_code
    (f := fun (g : Sph → Sph) (z : N42_1ChartRead.K) => g z)
    (fun z => measurable_pi_apply (z : Sph))
  let ΦL : (X × (ℕ → Curve × Word × Bool × (Sph → Sph)) × Word) × HField → ℝ≥0∞ := fun p =>
    let obs := nextObsOfCode k s n p.1.1 p.1.2.1 (toCode (p.1.2.1 n).2.2.2, p.1.2.2, false, (p.1.2.1 n).1) p.2
    if obs.2.2.2.1 = false ∧ (obs.1, obs.2.1, obs.2.2.1) ∈ A ∧ obs.2.2.2.2 ∈ B then 1 else 0
  let ΦR : (X × (ℕ → Curve × Word × Bool × (Sph → Sph)) × Word) × HField → ℝ≥0∞ := fun p =>
    let obs := nextObsOfCode k s n p.1.1 p.1.2.1 (toCode (p.1.2.1 n).2.2.2, p.1.2.2, false, (p.1.2.1 n).1) p.2
    if obs.2.2.2.1 = false ∧ (obs.1, obs.2.1, obs.2.2.1) ∈ A then (obs.2.2.1.field k) B else 0
  have hobs_m : Measurable fun p : (X × (ℕ → Curve × Word × Bool × (Sph → Sph)) × Word) × HField =>
      nextObsOfCode k s n p.1.1 p.1.2.1 (toCode (p.1.2.1 n).2.2.2, p.1.2.2, false, (p.1.2.1 n).1) p.2 := by
    have hrec_n : Measurable fun p : (X × (ℕ → Curve × Word × Bool × (Sph → Sph)) × Word) × HField =>
        p.1.2.1 n := (measurable_pi_apply n).comp (measurable_fst.comp (measurable_snd.comp measurable_fst))
    have hcc : Measurable fun p : (X × (ℕ → Curve × Word × Bool × (Sph → Sph)) × Word) × HField =>
        (toCode (p.1.2.1 n).2.2.2, p.1.2.2, false, (p.1.2.1 n).1) :=
      (htoCode_m.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp hrec_n)))).prodMk
        ((measurable_snd.comp (measurable_snd.comp measurable_fst)).prodMk
          (measurable_const.prodMk (measurable_fst.comp hrec_n)))
    exact (measurable_nextObsOfCode k s n).comp
      (((measurable_fst.comp measurable_fst).prodMk ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk hcc)).prodMk measurable_snd)
  have hΦL_m : Measurable ΦL := by
    refine Measurable.ite ?_ measurable_const measurable_const
    exact (measurableSet_eq_fun (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp hobs_m)))) measurable_const).inter
      ((((measurable_fst.comp hobs_m).prodMk ((measurable_fst.comp (measurable_snd.comp hobs_m)).prodMk
        (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp hobs_m))))) hA).inter
        ((measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp hobs_m)))) hB))
  have hΦR_m : Measurable ΦR := by
    refine Measurable.ite ?_ ?_ measurable_const
    · exact (measurableSet_eq_fun (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp hobs_m)))) measurable_const).inter
        (((measurable_fst.comp hobs_m).prodMk ((measurable_fst.comp (measurable_snd.comp hobs_m)).prodMk
          (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp hobs_m))))) hA)
    · exact ((Measure.measurable_coe hB).comp (N7_3Base.measurable_word_field k)).comp
        (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp hobs_m)))
  -- On `E_n`, `nextObsOfCode` matches `(prior, history (n+1), w_{n+1}, done_{n+1}, h_{n+1})` almost everywhere!
  have hae_obs : ∀ᵐ ω ∂P.restrict E_n,
      let obs := nextObsOfCode k s n (prior ω) ((F ω).history n)
        (toCode (((F ω).history n n).2.2.2), ((F ω).cursor n).w, false, ((F ω).history n n).1)
        ((F ω).cursor n).h
      obs = (prior ω, (F ω).history (n + 1), ((F ω).cursor (n + 1)).w,
        ((F ω).cursor (n + 1)).done, ((F ω).cursor (n + 1)).h) := by
    have hae_En : ∀ᵐ ω ∂P.restrict E_n, ω ∈ E_n := by
      rw [ae_restrict_iff' hEn_m]; exact Eventually.of_forall fun _ h => h
    filter_upwards [hae_En, Measure.ae_restrict_of_ae (hcode_next.and hgeom_n)] with ω hndn ⟨hc, hgn⟩
    obtain ⟨_, hw_n, hdone_n, hpast_n, hh_n, hchart_n⟩ := hc n (Nat.le_succ n)
    obtain ⟨hrec_1, hw_1, hdone_1, _, hh_1, _⟩ := hc (n + 1) le_rfl
    obtain ⟨_, _, _, hcont_n, _⟩ := hgn.chart_spec hndn
    have hto_eq : toCode (((F ω).history n n).2.2.2) =
        ((stepCode k s)^[n] ((idCode, passWord k s (F ω).data, false, .const (pt 0)), (F ω).field)).1.1 := by
      have hrec_ch : ∀ z : N42_1ChartRead.K, (((F ω).history n) n).2.2.2 z = ((F ω).cursor n).chart z := fun z => by
        simp [Pass.history, Cursor.record, z.2]
      have hcont_rec : Continuous (fun z : N42_1ChartRead.K => (((F ω).history n) n).2.2.2 z) := by
        have : (fun z : N42_1ChartRead.K => (((F ω).history n) n).2.2.2 z) = fun z => ((F ω).cursor n).chart z :=
          funext hrec_ch
        rw [this]; exact hcont_n.restrict
      ext z; exact (congrFun (htoCode_eq _ hcont_rec) z).trans ((hrec_ch z).trans (hchart_n hndn z).symm)
    have hst_eq : stepCode k s ((toCode (((F ω).history n n).2.2.2), ((F ω).cursor n).w, false, ((F ω).history n n).1),
        ((F ω).cursor n).h) =
        (stepCode k s)^[n + 1] ((idCode, passWord k s (F ω).data, false, .const (pt 0)), (F ω).field) := by
      rw [Function.iterate_succ_apply']; congr 1
      refine Prod.ext (Prod.ext hto_eq (Prod.ext hw_n.symm (Prod.ext (hdone_n.trans hndn).symm ?_))) hh_n.symm
      simpa [Pass.history, Cursor.record] using hpast_n.symm
    unfold nextObsOfCode; rw [hst_eq, hw_1, hdone_1, hh_1]
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    funext i; by_cases hi : i ≤ n
    · simp [Pass.history, hi, min_eq_left hi, min_eq_left (hi.trans (Nat.le_succ n))]
    · have hge : n + 1 ≤ i := by omega
      simp [Pass.history, hi, min_eq_right hge, hrec_1]
  have hLHS : (P.restrict E_next) {ω | (prior ω, (F ω).history (n + 1), ((F ω).cursor (n + 1)).w) ∈ A ∧
      ((F ω).cursor (n + 1)).h ∈ B} =
      ∫⁻ ω, ΦL ((prior ω, (F ω).history n, ((F ω).cursor n).w), ((F ω).cursor n).h) ∂P.restrict E_n := by
    rw [← lintegral_indicator_one_of_nullMeasurableSet ((hF_ae.nullMeasurable hA).inter (hH_ae.nullMeasurable hB)),
      ← Measure.restrict_restrict_of_subset hsub (μ := P),
      setLIntegral_eq_lintegral_indicator_of_nullMeasurableSet (hEnext_m.mono_ac Measure.restrict_le_self.absolutelyContinuous)]
    refine lintegral_congr_ae (hae_obs.mono fun ω hobs => ?_)
    simp only [ΦL, hobs, E_next, Set.indicator_apply, mem_setOf_eq, Pi.one_apply]
    by_cases hd : ((F ω).cursor (n + 1)).done = false <;> simp [hd]
  have hRHS : ∫⁻ ω in (fun ω => (prior ω, (F ω).history (n + 1), ((F ω).cursor (n + 1)).w)) ⁻¹' A,
      (((F ω).cursor (n + 1)).w.field k) B ∂P.restrict E_next =
      ∫⁻ ω, ΦR ((prior ω, (F ω).history n, ((F ω).cursor n).w), ((F ω).cursor n).h) ∂P.restrict E_n := by
    rw [setLIntegral_eq_lintegral_indicator_of_nullMeasurableSet (hF_ae.nullMeasurable hA),
      ← Measure.restrict_restrict_of_subset hsub (μ := P),
      setLIntegral_eq_lintegral_indicator_of_nullMeasurableSet (hEnext_m.mono_ac Measure.restrict_le_self.absolutelyContinuous)]
    refine lintegral_congr_ae (hae_obs.mono fun ω hobs => ?_)
    simp only [ΦR, hobs, E_next, Set.indicator_apply, mem_setOf_eq, mem_preimage]
    by_cases hd : ((F ω).cursor (n + 1)).done = false <;> simp [hd]
  rw [hLHS, hRHS, lintegral_comp_of_given hGn hΦL_m, lintegral_comp_of_given hGn hΦR_m]
  -- Now compare fiberwise under `w_n.field k` for a.e. `ω ∈ E_n` (where `PassWordOK k s w_n` holds)!
  refine lintegral_congr_ae ?_
  filter_upwards [Measure.ae_restrict_of_ae hgeom_n] with ω hg
  set w := ((F ω).cursor n).w
  set hist := (F ω).history n
  set F_code := toCode (hist n).2.2.2
  have hwok : PassWordOK k s w := hg.word_ok
  by_cases hrdy : w.ready
  · -- Active branch: apply `active_step_disintegration.1 hk hwok hrdy`!
    -- On `w.field k`, `a = sampleStage (k, w, h)` determines `obs.1, obs.2.1, obs.2.2.1, obs.2.2.2.1`!
    let A_stage : Set Stage := {a : Stage |
      a.life ≠ ⊤ ∧
      let t := a.life.toNNReal
      let F' := N42_1RecordOperations.compCode (F_code, N42_1StageChartCode.chartCode a t)
      let past' := (hist n).1.join (N42_1RecordOperations.mapCurve F_code (Curve.ofRaw (PathMeasurable.raw a)))
      let w' := a.reword w t
      let hist' : ℕ → Curve × Word × Bool × (Sph → Sph) := fun i =>
        if i ≤ n then hist i else recordCode (F', w', false, past')
      (prior ω, hist', w') ∈ A}
    have hAs_m : MeasurableSet A_stage := by
      have htop_m : MeasurableSet {a : Stage | a.life ≠ ⊤} :=
        (measurableSet_eq_fun PathMeasurable.measurable_life measurable_const).compl
      have ht_m : Measurable fun a : Stage => a.life.toNNReal :=
        ENNReal.measurable_toNNReal.comp PathMeasurable.measurable_life
      have hF'_m : Measurable fun a : Stage =>
          N42_1RecordOperations.compCode (F_code, N42_1StageChartCode.chartCode a a.life.toNNReal) :=
        N42_1RecordOperations.measurable_compCode.comp
          (measurable_const.prodMk (N42_1StageChartCode.measurable_chartCode.comp (measurable_id.prodMk ht_m)))
      have hpast'_m : Measurable fun a : Stage =>
          (hist n).1.join (N42_1RecordOperations.mapCurve F_code (Curve.ofRaw (PathMeasurable.raw a))) :=
        CurveMeasCore.measurable_join.comp (measurable_const.prodMk
          (N42_1RecordOperations.measurable_mapCurve.comp (measurable_const.prodMk PathMeasurable.measurable_path')))
      have hw'_m : Measurable fun a : Stage => a.reword w a.life.toNNReal :=
        N7_3Base.measurable_reword_stage.comp ((measurable_id.prodMk measurable_const).prodMk ht_m)
      have hhist'_m : Measurable fun a : Stage =>
          (fun i : ℕ => if i ≤ n then hist i else recordCode (N42_1RecordOperations.compCode (F_code, N42_1StageChartCode.chartCode a a.life.toNNReal),
            a.reword w a.life.toNNReal, false,
            (hist n).1.join (N42_1RecordOperations.mapCurve F_code (Curve.ofRaw (PathMeasurable.raw a))))) := by
        refine measurable_pi_iff.2 fun i => ?_
        by_cases hi : i ≤ n
        · simp only [hi, ↓reduceIte]; exact measurable_const
        · simp only [hi, ↓reduceIte]
          exact measurable_recordCode.comp (hF'_m.prodMk (hw'_m.prodMk (measurable_const.prodMk hpast'_m)))
      exact htop_m.inter ((measurable_const.prodMk (hhist'_m.prodMk hw'_m)) hA)
    have hdis := (active_step_disintegration hk hwok hrdy).1 A_stage B hAs_m hB
    -- Match `∫⁻ h, ΦL ... ∂w.field k` with `(w.field k) {h | sampleStage ∈ A_stage ∧ a.life < ⊤ ∧ a.active ∈ B}`
    -- and `∫⁻ h, ΦR ... ∂w.field k` with `∫⁻ h in {sampleStage ∈ A_stage ∧ a.life < ⊤}, (a.reword w t).field k B ∂w.field k`!
    have hreg_ae := ae_stage_regular_of_passWordOK hk hwok hrdy
    have hL_eq : ∫⁻ y, ΦL ((prior ω, hist, w), y) ∂w.field k =
        (w.field k) {h | sampleStage (k, w, h) ∈ A_stage ∧
          (sampleStage (k, w, h)).life < ⊤ ∧
          (sampleStage (k, w, h)).active k h (sampleStage (k, w, h)).life.toNNReal ∈ B} := by
      have hae : (fun y => ΦL ((prior ω, hist, w), y)) =ᵐ[w.field k]
          ({h | sampleStage (k, w, h) ∈ A_stage ∧ (sampleStage (k, w, h)).life < ⊤ ∧
            (sampleStage (k, w, h)).active k h (sampleStage (k, w, h)).life.toNNReal ∈ B}).indicator 1 := by
        filter_upwards [hreg_ae] with y hy
        have hact_eq := N62_4.activeCode_eq (k := k) (h := y) (t := (sampleStage (k, w, y)).life.toNNReal) hy.2.1 hy.2.2.1
        simp only [ΦL, nextObsOfCode, stepCode, Bool.false_eq_true, ↓reduceIte, hrdy, A_stage,
          mem_setOf_eq, lt_top_iff_ne_top, hact_eq, Set.indicator_apply, Pi.one_apply]
        by_cases htop : (sampleStage (k, w, y)).life = ⊤
        · simp [htop]
        · simp [htop]
      rw [lintegral_congr_ae hae]
      exact lintegral_indicator_one_of_nullMeasurableSet (by
        have ha_m : Measurable fun y : HField => sampleStage (k, w, y) :=
          sampler_sampleStage.1.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
        exact ((hAs_m.preimage ha_m).inter
          (((measurableSet_eq_fun (PathMeasurable.measurable_life.comp ha_m) measurable_const).compl).inter
            (((N62_4.measurable_activeCode k).comp ((ha_m.prodMk (ENNReal.measurable_toNNReal.comp
              (PathMeasurable.measurable_life.comp ha_m))).prodMk measurable_id)) hB))).nullMeasurableSet.congr
          (hreg_ae.mono fun y hy => propext (by
            have hact_eq := N62_4.activeCode_eq (k := k) (h := y) (t := (sampleStage (k, w, y)).life.toNNReal) hy.2.1 hy.2.2.1
            simp [lt_top_iff_ne_top, hact_eq])))
    have hR_eq : ∫⁻ y, ΦR ((prior ω, hist, w), y) ∂w.field k =
        ∫⁻ h in {h | sampleStage (k, w, h) ∈ A_stage ∧ (sampleStage (k, w, h)).life < ⊤},
          ((sampleStage (k, w, h)).reword w (sampleStage (k, w, h)).life.toNNReal).field k B ∂w.field k := by
      have ha_m : Measurable fun y : HField => sampleStage (k, w, y) :=
        sampler_sampleStage.1.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
      have hset_m : MeasurableSet {h | sampleStage (k, w, h) ∈ A_stage ∧ (sampleStage (k, w, h)).life < ⊤} :=
        (hAs_m.preimage ha_m).inter (measurableSet_lt (PathMeasurable.measurable_life.comp ha_m) measurable_const)
      rw [← lintegral_indicator hset_m]
      refine lintegral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only [ΦR, nextObsOfCode, stepCode, Bool.false_eq_true, ↓reduceIte, hrdy, A_stage,
        mem_setOf_eq, lt_top_iff_ne_top, Set.indicator_apply]
      by_cases htop : (sampleStage (k, w, y)).life = ⊤
      · simp [htop]
      · simp [htop]
    rw [hL_eq, hR_eq]; exact hdis
  · -- Connect branch (`¬ w.ready`): deterministic `obs.1, obs.2.1, obs.2.2.1, obs.2.2.2.1`!
    by_cases hE : w.sites s ∩ s.ray = ∅
    · -- `done_{n+1} = true`: both `ΦL` and `ΦR` are identically `0`!
      simp [ΦL, ΦR, nextObsOfCode, stepCode, hrdy, hE]
    · -- `E ≠ ∅`: `h_{n+1} = pullAdd (z ↦ z + x) 0 y` has pushforward law `(w.atNewRoot k x).field k`!
      set x := connectX s w
      have hlaw := hasLawOn_translate_word hk.1 hwok.1 x
      have hprob_w : IsProbabilityMeasure (w.field k) := isProbabilityMeasure_word_field hk.1 hwok.1
      have htrans_m : Measurable fun y : HField => pullAdd hWin (fun z => z + (x : ℂ)) (fun _ => 0) y :=
        N7_3Base.measurable_translate_field.comp (measurable_const.prodMk measurable_id)
      simp only [ΦL, ΦR, nextObsOfCode, stepCode, Bool.false_eq_true, ↓reduceIte, hrdy, hE, true_and]
      by_cases hmemA : (prior ω,
          (fun i => if i ≤ n then hist i else recordCode (N42_1RecordOperations.compCode (F_code, N42_1RecordOperations.translateCode x),
            w.atNewRoot k x, false, (hist n).1.join (N42_1RecordOperations.mapCurve F_code (Curve.ofRaw (N42_1RecordOperations.rawLine x))))),
          w.atNewRoot k x) ∈ A
      · simp only [hmemA, true_and, ↓reduceIte, lintegral_const, measure_univ, mul_one]
        have hind : (fun y : HField => if pullAdd hWin (fun z => z + (x : ℂ)) (fun _ => 0) y ∈ B then (1 : ℝ≥0∞) else 0) =
            ((fun y : HField => pullAdd hWin (fun z => z + (x : ℂ)) (fun _ => 0) y) ⁻¹' B).indicator 1 := by
          ext y; by_cases h : pullAdd hWin (fun z => z + (x : ℂ)) (fun _ => 0) y ∈ B <;> simp [h]
        rw [hind, lintegral_indicator (htrans_m hB), lintegral_const, one_mul,
            Measure.restrict_apply_univ, ← Measure.map_apply htrans_m hB, hlaw.2]
      · simp [hmemA]

/-- One-step induction of `CursorGeom`, strict `sepSiteCount` decrease, and Borel code matching! -/
theorem ae_step_geom_and_count {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} [IsProbabilityMeasure P] {k : ℝ} (hk : ordinary k) (s : Side)
    {prior : Ω → X} (F : Ω → Pass) (hFk : ∀ ω, (F ω).k = k) (hFs : ∀ ω, (F ω).side = s)
    (n : ℕ)
    (hGn : Given (P.restrict {ω | ((F ω).cursor n).done = false})
      (fun ω => (prior ω, (F ω).history n, ((F ω).cursor n).w))
      (fun ω => ((F ω).cursor n).h) (fun z => z.2.2.field k))
    (hgeom_n : ∀ᵐ ω ∂P, CursorGeom k s (F ω).data (F ω).field ((F ω).cursor n))
    (hcnt_n : ∀ᵐ ω ∂P, ((F ω).cursor n).done = false →
      sepSiteCount s ((F ω).cursor n).w + n ≤ (F ω).data.steps.length)
    (hdone_ae : AEMeasurable (fun ω => ((F ω).cursor n).done) P) :
    ∀ᵐ ω ∂P,
      CursorGeom k s (F ω).data (F ω).field ((F ω).cursor (n + 1)) ∧
      (((F ω).cursor (n + 1)).done = false →
        sepSiteCount s ((F ω).cursor (n + 1)).w + (n + 1) ≤ (F ω).data.steps.length) ∧
      (((F ω).cursor n).done = false → ((F ω).cursor n).w.ready →
        let a := sampleStage (k, ((F ω).cursor n).w, ((F ω).cursor n).h)
        a.generated ∧ Continuous a.W ∧ a.W 0 = 0 ∧ a.path.Simple ∧
        Disjoint a.path.trace s.opp.physicalRay ∧ (a.life = ⊤ → a.path.finish = pole) ∧
        (a.life ≠ ⊤ → ContinuousOn (a.zipChart a.life.toNNReal) (closure half) ∧
          MapsTo (a.zipChart a.life.toNNReal) (closure half) (closure half) ∧
          (∀ z ∈ QuantumZipper.H, a.zipChart a.life.toNNReal (pt z) = pt (a.unzip a.life.toNNReal z)) ∧
          a.zipChart a.life.toNNReal (pt 0) = pt (a.η a.life.toNNReal) ∧
          a.zipChart a.life.toNNReal pole = pole)) := by
  -- Disintegrate the bad active-stage event on `E_n = {done_n = false}` via `lintegral_comp_of_given hGn`!
  -- For EVERY fiber with `PassWordOK k s w` and `w.ready`, `ae_stage_regular_of_passWordOK` gives measure `0` for the bad event!
  set E_n : Set Ω := {ω | ((F ω).cursor n).done = false}
  let RegSet : Set (Word × HField) := {p | p.1.ready →
    let a := sampleStage (k, p.1, p.2)
    a.generated ∧ Continuous a.W ∧ a.W 0 = 0 ∧ a.path.Simple ∧
    Disjoint a.path.trace s.opp.physicalRay ∧
    (a.life = ⊤ → a.path.finish = pole) ∧
    (∀ t : ℝ≥0, (t : ℝ≥0∞) = a.life →
      PassWordOK k s (a.reword p.1 t) ∧ sepSiteCount s (a.reword p.1 t) < sepSiteCount s p.1 ∧
      ¬ (a.reword p.1 t).ready ∧
      (∀ i : Fin p.1.left.length, a.toDrive.left p.1 i t =
        -MartChar.RealFlow.rightImg (fun r => -a.toDrive.realDriver r) (-p.1.xL i) t) ∧
      (∀ j : Fin p.1.right.length, a.toDrive.right p.1 j t =
        MartChar.RealFlow.rightImg a.toDrive.realDriver (p.1.xR j) t)) ∧
    (a.life ≠ ⊤ → ContinuousOn (a.zipChart a.life.toNNReal) (closure half) ∧
      MapsTo (a.zipChart a.life.toNNReal) (closure half) (closure half) ∧
      (∀ z ∈ QuantumZipper.H, a.zipChart a.life.toNNReal (pt z) = pt (a.unzip a.life.toNNReal z)) ∧
      a.zipChart a.life.toNNReal (pt 0) = pt (a.η a.life.toNNReal) ∧
      a.zipChart a.life.toNNReal pole = pole)}
  -- Using a Borel measurable subset `GoodReg ⊆ RegSet` with `(w.field k) {h | (w, h) ∉ GoodReg} = 0` for all `PassWordOK k s w`:
  have hae_reg : ∀ᵐ ω ∂P.restrict E_n, (((F ω).cursor n).w, ((F ω).cursor n).h) ∈ RegSet := by
    obtain ⟨GoodReg, hGood_m, hGood_sub, hGood_full⟩ := N7_3ActiveStep.exists_measurable_regular_set hk s
    have hzero : ∫⁻ ω, (GoodRegᶜ).indicator (1 : Word × HField → ℝ≥0∞) (((F ω).cursor n).w, ((F ω).cursor n).h) ∂P.restrict E_n = 0 := by
      have hm : Measurable fun p : (X × (ℕ → Curve × Word × Bool × (Sph → Sph)) × Word) × HField =>
          (GoodRegᶜ).indicator (1 : Word × HField → ℝ≥0∞) (p.1.2.2, p.2) :=
        (measurable_const.indicator hGood_m.compl).comp
          ((measurable_snd.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd)
      rw [lintegral_comp_of_given hGn hm]
      refine (lintegral_congr_ae (Measure.ae_restrict_of_ae (hgeom_n.mono fun ω hg => ?_))).trans lintegral_zero
      have hfull := hGood_full hg.word_ok
      have hnull : ((((F ω).cursor n).w).field k) {y | (((F ω).cursor n).w, y) ∉ GoodReg} = 0 := by
        simpa [ae_iff] using hfull
      have hind : (fun y : HField => (GoodRegᶜ).indicator (1 : Word × HField → ℝ≥0∞) (((F ω).cursor n).w, y)) =
          ({y | (((F ω).cursor n).w, y) ∉ GoodReg}).indicator 1 := by
        ext y; by_cases h : (((F ω).cursor n).w, y) ∈ GoodReg <;> simp [h]
      rw [hind, lintegral_indicator_one (hGood_m.compl.preimage (measurable_const.prodMk measurable_id)), hnull]
    have hae_g : ∀ᵐ ω ∂P.restrict E_n, (((F ω).cursor n).w, ((F ω).cursor n).h) ∈ GoodReg := by
      rw [ae_iff]
      have hpre : {ω | (((F ω).cursor n).w, ((F ω).cursor n).h) ∉ GoodReg} =
          (fun ω => (((F ω).cursor n).w, ((F ω).cursor n).h)) ⁻¹' GoodRegᶜ := rfl
      rw [hpre, ← lintegral_indicator_one_of_nullMeasurableSet
        (((measurable_snd.comp (measurable_snd.comp measurable_id)).comp_aemeasurable hGn.1 |>.prodMk hGn.2.1).nullMeasurable hGood_m.compl)]
      exact hzero
    exact hae_g.mono fun ω h => hGood_sub h
  -- Combine `hae_reg` on `E_n` with `done_n = true` on `E_nᶜ`!
  have hae_all : ∀ᵐ ω ∂P, ((F ω).cursor n).done = false → (((F ω).cursor n).w, ((F ω).cursor n).h) ∈ RegSet := by
    rw [ae_restrict_iff' (nullMeasurableSet_done_false hdone_ae)] at hae_reg
    exact hae_reg
  filter_upwards [hgeom_n, hcnt_n, hae_all] with ω hgn hcn hreg
  have hstep : (F ω).cursor (n + 1) = ((F ω).cursor n).step k s := by
    change (fun c : Cursor => c.step (F ω).k (F ω).side)^[n + 1] _ = _
    rw [Function.iterate_succ_apply', hFk ω, hFs ω]; rfl
  rw [hstep]
  by_cases hdone : ((F ω).cursor n).done = true
  · simp only [Cursor.step, hdone, ↓reduceIte]
    exact ⟨hgn, fun h => by rw [hdone] at h; exact Bool.noConfusion h, fun h => by rw [hdone] at h; exact Bool.noConfusion h⟩
  · have hnd : ((F ω).cursor n).done = false := Bool.eq_false_iff.2 hdone
    by_cases hrdy : ((F ω).cursor n).w.ready
    · simp only [Cursor.step, hnd, Bool.false_eq_true, ↓reduceIte, hrdy]
      have hr := hreg hnd hrdy
      obtain ⟨hg', hlt⟩ := cursorGeom_activeStep hk hgn hnd hrdy ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2.1, hr.2.2.2.2.2.2.1⟩
      refine ⟨hg', fun hnd' => ?_, fun _ _ => ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2.1, hr.2.2.2.2.2.2.2⟩⟩
      have h1 := hlt hnd'
      have h2 := hcn hnd
      omega
    · simp only [Cursor.step, hnd, Bool.false_eq_true, ↓reduceIte, hrdy]
      have hg' := cursorGeom_connect hk hgn hnd hrdy
      refine ⟨hg', fun hnd' => ?_, fun _ hr => (hrdy hr).elim⟩
      -- If `((F ω).cursor n).connect k s` still has `done = false`, then `E ≠ ∅`, so `connect_ok` gives strict decrease!
      have hEne : (((F ω).cursor n).w.sites s ∩ s.ray).Nonempty := by
        by_contra hE
        rw [Set.not_nonempty_iff_eq_empty] at hE
        unfold Cursor.connect at hnd'; dsimp only at hnd'
        rw [if_pos hE] at hnd'; simp [Cursor.complete] at hnd'
      have h1 := (connect_ok hk hgn.word_ok hrdy hEne).2
      have h2 := hcn hnd
      omega

/-- Terminal noise conditional law `(Pass.fresh).2`: partition `Ω` over `{length = N + 1}` and
apply `terminal_connect_affine` + `hasLawOn_pullAdd_H` (connect terminal) and
`terminal_active_affine` + `active_step_disintegration.2` + `hasLawOn_pullAdd_H` (active terminal)! -/
theorem given_terminal_noise_of_steps {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} [IsProbabilityMeasure P] {k : ℝ} (hk : ordinary k) (s : Side)
    {prior : Ω → X} {u_of : X → Wall} (hu_m : Measurable u_of)
    (F : Ω → Pass) (hFk : ∀ ω, (F ω).k = k) (hFs : ∀ ω, (F ω).side = s)
    (hFdata : ∀ᵐ ω ∂P, (F ω).data = u_of (prior ω))
    (hu_valid : ∀ᵐ ω ∂P, (F ω).data.valid)
    (hterm : ∀ᵐ ω ∂P, (F ω).terminates)
    (hG : ∀ n, Given (P.restrict {ω | ((F ω).cursor n).done = false})
      (fun ω => (prior ω, (F ω).history n, ((F ω).cursor n).w))
      (fun ω => ((F ω).cursor n).h) (fun z => z.2.2.field k))
    (hgeom : ∀ n, ∀ᵐ ω ∂P, CursorGeom k s (F ω).data (F ω).field ((F ω).cursor n))
    (hreg : ∀ n, ∀ᵐ ω ∂P, ((F ω).cursor n).done = false → ((F ω).cursor n).w.ready →
      let a := sampleStage (k, ((F ω).cursor n).w, ((F ω).cursor n).h)
      a.generated ∧ Continuous a.W ∧ a.W 0 = 0 ∧ a.path.Simple ∧
      Disjoint a.path.trace s.opp.physicalRay ∧ (a.life = ⊤ → a.path.finish = pole))
    (hrem_ae : AEMeasurable (fun ω => (F ω).remaining) P)
    (hend_ae : AEMeasurable (fun ω => (F ω).endHistory) P)
    (hnoise_ae : AEMeasurable (fun ω => (F ω).noise) P) :
    Given P (fun ω => (prior ω, (F ω).endHistory, (F ω).side, (F ω).remaining))
      (fun ω => (F ω).noise) (fun z => (passWord k z.2.2.1 z.2.2.2).field k) := by
  have hprior_ae : AEMeasurable prior P := by
    have h0 := (hG 0).1
    have hd0 : {ω | ((F ω).cursor 0).done = false} = univ := by ext ω; simp [Pass.cursor, Cursor.beginPass]
    rw [hd0, Measure.restrict_univ] at h0
    exact measurable_fst.comp_aemeasurable h0
  have hF_ae : AEMeasurable (fun ω => (prior ω, (F ω).endHistory, (F ω).side, (F ω).remaining)) P :=
    hprior_ae.prodMk (hend_ae.prodMk ((aemeasurable_const.congr (Eventually.of_forall fun ω => (hFs ω).symm)).prodMk hrem_ae))
  have hKm : AEMeasurable (fun z : X × (ℕ → Curve × Word × Bool × (Sph → Sph)) × Side × Wall =>
      (passWord k z.2.2.1 z.2.2.2).field k)
      (P.map (fun ω => (prior ω, (F ω).endHistory, (F ω).side, (F ω).remaining))) :=
    (N7_3Base.measurable_word_field k).comp_aemeasurable
      ((N7_3Base.measurable_passWord_joint k).comp_aemeasurable (measurable_snd.comp measurable_snd).aemeasurable)
  have hgood_all : ∀ᵐ ω ∂P, (F ω).good := by
    filter_upwards [hterm, hu_valid, ae_all_iff.2 hgeom] with ω ht hv hg
    exact (pass_good_of_cursorGeom hk (hFk ω) hv ht (hg (F ω).length)).1
  have hKprob : ∀ᵐ z ∂P.map (fun ω => (prior ω, (F ω).endHistory, (F ω).side, (F ω).remaining)),
      IsProbabilityMeasure ((passWord k z.2.2.1 z.2.2.2).field k) :=
    ae_map_of_ae hF_ae (hgood_all.mono fun ω hg =>
      isProbabilityMeasure_word_field hk.1 (passWord_ok hk (F ω).side hg.2.2.2.2.2.2.1.1).1)
  refine ⟨hF_ae, hnoise_ae, hKm, hKprob, fun A B hA hB => ?_⟩
  -- Partition `Ω` into the countable disjoint events `E_N := {ω | (F ω).length = N + 1}` (since `done_0 = false` → `length ≥ 1` on `terminates`)!
  let E : ℕ → Set Ω := fun N => {ω | ((F ω).cursor N).done = false ∧ ((F ω).cursor (N + 1)).done = true}
  have hdisj : Pairwise (Disjoint on E) := fun N₁ N₂ hne => by
    rw [Function.onFun, Set.disjoint_left]
    rintro ω ⟨h1f, h1t⟩ ⟨h2f, h2t⟩
    -- Monotonicity of `done`: once `done = true`, all later cursors stay `done = true`!
    have hmono : ∀ a b, a ≤ b → ((F ω).cursor a).done = true → ((F ω).cursor b).done = true := by
      intro a b hab
      induction hab with
      | refl => exact id
      | step _ ih =>
        intro ht
        have hstep : (F ω).cursor (_ + 1) = ((F ω).cursor _).step (F ω).k (F ω).side := rfl
        rw [hstep]; unfold Cursor.step; rw [if_pos (ih ht)]; exact ih ht
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [hmono (N₁ + 1) N₂ hlt h1t] at h2f; exact Bool.noConfusion h2f
    · rw [hmono (N₂ + 1) N₁ hgt h2t] at h1f; exact Bool.noConfusion h1f
  have hcover : ∀ᵐ ω ∂P, ω ∈ ⋃ N, E N := by
    filter_upwards [hterm] with ω ht
    have hpos : 0 < (F ω).length := by
      by_contra h0; have h0' : (F ω).length = 0 := Nat.eq_zero_of_not_pos h0
      have hdone0 : ((F ω).cursor 0).done = true := h0' ▸ Nat.sInf_mem ht
      simp [Pass.cursor, Cursor.beginPass] at hdone0
    refine mem_iUnion.2 ⟨(F ω).length - 1, ?_, ?_⟩
    · exact Bool.eq_false_iff.2 fun ht' => by
        have := Nat.sInf_le (s := {n | ((F ω).cursor n).done = true}) ht'
        omega
    · have : (F ω).length - 1 + 1 = (F ω).length := Nat.sub_add_cancel hpos
      rw [this]; exact Nat.sInf_mem ht
  have hlen_eq : ∀ N ω, ω ∈ E N → (F ω).length = N + 1 := fun N ω ⟨hf, ht⟩ => by
    have hle : (F ω).length ≤ N + 1 := Nat.sInf_le ht
    have hgt : N < (F ω).length := by
      by_contra hleN; push_neg at hleN
      have hmono : ∀ a b, a ≤ b → ((F ω).cursor a).done = true → ((F ω).cursor b).done = true := by
        intro a b hab
        induction hab with
        | refl => exact id
        | step _ ih =>
          intro ht'; have hstep : (F ω).cursor (_ + 1) = ((F ω).cursor _).step (F ω).k (F ω).side := rfl
          rw [hstep]; unfold Cursor.step; rw [if_pos (ih ht')]; exact ih ht'
      have := hmono (F ω).length N hleN (Nat.sInf_mem ⟨N + 1, ht⟩)
      rw [this] at hf; exact Bool.noConfusion hf
    omega
  have hEm : ∀ N, NullMeasurableSet (E N) P := fun N => by
    -- `E N = {ω | (endHistory N).2.2.1 = false ∧ (endHistory (N + 1)).2.2.1 = true}`!
    have heq : E N = (fun ω => (F ω).endHistory) ⁻¹' {hist | (hist N).2.2.1 = false ∧ (hist (N + 1)).2.2.1 = true} := by
      ext ω; simp [E, Pass.endHistory, Cursor.record]
    rw [heq]
    exact hend_ae.nullMeasurable
      ((measurableSet_eq_fun (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_pi_apply N)))) measurable_const).inter
       (measurableSet_eq_fun (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_pi_apply (N + 1))))) measurable_const))
  have hE0m : ∀ N, NullMeasurableSet {ω | ((F ω).cursor N).done = false} P := fun N => by
    have heq : {ω | ((F ω).cursor N).done = false} =
        (fun ω => (F ω).endHistory) ⁻¹' {hist | (hist N).2.2.1 = false} := by
      ext ω; simp [Pass.endHistory, Cursor.record]
    rw [heq]
    exact hend_ae.nullMeasurable
      (measurableSet_eq_fun (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_pi_apply N)))) measurable_const)
  -- Check the rectangle identity on EACH slice `E N` by disintegrating `hG N` (splitting `¬ w_N.ready` vs `w_N.ready`)!
  have hslice : ∀ N : ℕ,
      (P.restrict (E N)) {ω | (prior ω, (F ω).endHistory, (F ω).side, (F ω).remaining) ∈ A ∧ (F ω).noise ∈ B} =
      ∫⁻ ω in (fun ω => (prior ω, (F ω).endHistory, (F ω).side, (F ω).remaining)) ⁻¹' A,
        ((passWord k (F ω).side (F ω).remaining).field k) B ∂P.restrict (E N) := by
    intro N
    exact N7_3OnePass.slice_terminal_noise hk s hu_m F hFk hFs hFdata hu_valid hterm N
      (hG N) (hgeom N) (hgeom (N + 1)) (hreg N) hA hB (hE0m N) (hEm N)
      ((hF_ae.nullMeasurable hA).inter (hnoise_ae.nullMeasurable hB)) (hF_ae.nullMeasurable hA)
  -- Sum `hslice N` over `N : ℕ` using countable additivity (`measure_iUnion` + `lintegral_iUnion`)!
  have hP_eq : P = Measure.sum fun N => P.restrict (E N) := by
    ext S hS
    rw [Measure.sum_apply _ hS]
    have h1 : P S = P (S ∩ ⋃ N, E N) :=
      measure_congr (hcover.mono fun ω hω => propext ⟨fun h => ⟨h, hω⟩, fun h => h.1⟩)
    rw [h1, inter_iUnion, measure_iUnion₀
      (fun i j hij => ((hdisj hij).mono inter_subset_right inter_subset_right).aedisjoint)
      (fun N => hS.nullMeasurableSet.inter (hEm N))]
    refine tsum_congr fun N => ?_
    rw [Measure.restrict_apply₀' (hEm N)]
  conv_lhs => rw [hP_eq]
  rw [Measure.sum_apply_of_countable]
  conv_rhs => rw [hP_eq]
  rw [Measure.restrict_sum_of_countable, lintegral_sum_measure]
  exact tsum_congr hslice

/-- **Main single-pass theorem**: for any probability measure `P` carrying a pass `F : Ω → Pass`
with fixed `(k, s)` (`ordinary k`), `prior`-measurable valid wall `(F ω).data`, and initial field
law `(passWord k s (F ω).data).field k` given `prior`:
1. `∀ᵐ ω ∂P, (F ω).good`;
2. if `∀ᵐ ω ∂P, ∀ x ≥ 0, 0 ≤ (F ω).data.val x`, then `∀ᵐ ω ∂P, ∀ x ≥ 0, (F ω).remaining.val x = 0`;
3. `Pass.fresh P k prior F`. -/
theorem one_pass_good_and_fresh {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} [IsProbabilityMeasure P] {k : ℝ} (hk : ordinary k) (s : Side)
    {prior : Ω → X} {u_of : X → Wall} (hu_m : Measurable u_of)
    (F : Ω → Pass)
    (hFk : ∀ ω, (F ω).k = k) (hFs : ∀ ω, (F ω).side = s)
    (hFdata : ∀ᵐ ω ∂P, (F ω).data = u_of (prior ω))
    (hu_valid : ∀ᵐ ω ∂P, (u_of (prior ω)).valid)
    (hinit : Given P prior (fun ω => (F ω).field) (fun x => (passWord k s (u_of x)).field k)) :
    (∀ᵐ ω ∂P, (F ω).good) ∧
    ((∀ᵐ ω ∂P, ∀ x : ℝ, 0 ≤ x → 0 ≤ (F ω).data.val x) →
      ∀ᵐ ω ∂P, ∀ x : ℝ, 0 ≤ x → (F ω).remaining.val x = 0) ∧
    Pass.fresh P k prior F := by
  have hu_valid_F : ∀ᵐ ω ∂P, (F ω).data.valid :=
    hFdata.and hu_valid |>.mono fun ω ⟨hd, hv⟩ => hd.symm ▸ hv
  -- Borel coded state `(stepCode k s)^[n]` is `AEMeasurable` on `Ω` for EVERY `n : ℕ`!
  have hcode_ae : ∀ n : ℕ, AEMeasurable (fun ω =>
      (stepCode k s)^[n] ((idCode, passWord k s (u_of (prior ω)), false, .const (pt 0)), (F ω).field)) P := by
    intro n
    have h0 : AEMeasurable (fun ω =>
        ((idCode, passWord k s (u_of (prior ω)), false, .const (pt 0)), (F ω).field)) P :=
      (aemeasurable_const.prodMk (((measurable_passWord k s).comp hu_m |>.comp_aemeasurable hinit.1).prodMk
        (aemeasurable_const.prodMk aemeasurable_const))).prodMk hinit.2.1
    exact ((measurable_stepCode k s).iterate n).comp_aemeasurable h0
  -- Simultaneous induction on `n : ℕ`:
  have hInd : ∀ n : ℕ,
      Given (P.restrict {ω | ((F ω).cursor n).done = false})
        (fun ω => (prior ω, (F ω).history n, ((F ω).cursor n).w))
        (fun ω => ((F ω).cursor n).h) (fun z => z.2.2.field k) ∧
      (∀ᵐ ω ∂P, ∀ j ≤ n, CursorGeom k s (F ω).data (F ω).field ((F ω).cursor j)) ∧
      (∀ᵐ ω ∂P, ((F ω).cursor n).done = false →
        sepSiteCount s ((F ω).cursor n).w + n ≤ (F ω).data.steps.length) ∧
      (∀ᵐ ω ∂P, ∀ j ≤ n,
        let st := (stepCode k s)^[j] ((idCode, passWord k s (F ω).data, false, .const (pt 0)), (F ω).field)
        recordCode st.1 = ((F ω).cursor j).record ∧ st.1.2.1 = ((F ω).cursor j).w ∧
        st.1.2.2.1 = ((F ω).cursor j).done ∧ st.1.2.2.2 = ((F ω).cursor j).past ∧ st.2 = ((F ω).cursor j).h ∧
        (((F ω).cursor j).done = false → ∀ z : N42_1ChartRead.K, st.1.1 z = ((F ω).cursor j).chart z)) ∧
      (∀ᵐ ω ∂P, ∀ j < n, ((F ω).cursor j).done = false → ((F ω).cursor j).w.ready →
        let a := sampleStage (k, ((F ω).cursor j).w, ((F ω).cursor j).h)
        a.generated ∧ Continuous a.W ∧ a.W 0 = 0 ∧ a.path.Simple ∧
        Disjoint a.path.trace s.opp.physicalRay ∧ (a.life = ⊤ → a.path.finish = pole) ∧
        (a.life ≠ ⊤ → ContinuousOn (a.zipChart a.life.toNNReal) (closure half) ∧
          MapsTo (a.zipChart a.life.toNNReal) (closure half) (closure half) ∧
          (∀ z ∈ QuantumZipper.H, a.zipChart a.life.toNNReal (pt z) = pt (a.unzip a.life.toNNReal z)) ∧
          a.zipChart a.life.toNNReal (pt 0) = pt (a.η a.life.toNNReal) ∧
          a.zipChart a.life.toNNReal pole = pole)) := by
    intro n
    induction n with
    | zero =>
      have hdone0 : {ω | ((F ω).cursor 0).done = false} = univ := by
        ext ω; simp [Pass.cursor, Cursor.beginPass]
      refine ⟨?_, ?_, ?_, ?_, Eventually.of_forall fun _ _ h => (Nat.not_lt_zero _ h).elim⟩
      · rw [hdone0, Measure.restrict_univ]
        let φ₀ : X → X × (ℕ → Curve × Word × Bool × (Sph → Sph)) × Word := fun x =>
          (x, fun _ => (.const (pt 0), passWord k s (u_of x), false, fun z => if z ∈ closure half then z else pole),
            passWord k s (u_of x))
        have hφ₀_ae : (fun ω => (prior ω, (F ω).history 0, ((F ω).cursor 0).w)) =ᵐ[P] φ₀ ∘ prior :=
          hFdata.mono fun ω hd => by
            simp only [φ₀, Function.comp_apply, Pass.history, Nat.min_zero, Pass.cursor,
              Function.iterate_zero, id_eq, Cursor.beginPass, Cursor.record, hFk ω, hFs ω, hd]
        have hG0 := given_map_deterministic hinit (N7_3Geometry.measurable_init_obs hk s hu_m)
          measurable_snd (N7_3Base.aemeasurable_word_field_proj k)
          (ae_map_of_ae ((N7_3Geometry.measurable_init_obs hk s hu_m).comp_aemeasurable hinit.1)
            (hu_valid.mono fun ω hω => isProbabilityMeasure_word_field hk.1 (passWord_ok hk s hω).1))
          (Eventually.of_forall fun x => Measure.map_id)
        exact N7_3OnePass.given_congr_ae hG0 hφ₀_ae.symm (Eventually.of_forall fun _ => rfl)
      · filter_upwards [hu_valid_F] with ω hω j hj
        rw [Nat.eq_zero_of_le_zero hj]
        have hc0 : (F ω).cursor 0 = Cursor.beginPass k s (F ω).data (F ω).field := by
          simp [Pass.cursor, hFk ω, hFs ω]
        rw [hc0]; exact cursorGeom_beginPass hk s hω (F ω).field
      · filter_upwards [hu_valid_F] with ω _ _
        simp only [Pass.cursor, Function.iterate_zero, id_eq, Cursor.beginPass, hFk ω, hFs ω, add_zero]
        exact sepSiteCount_passWord_le k s (F ω).data
      · filter_upwards [hu_valid_F] with ω hω j hj
        have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
        subst hj0
        have hcm := stepCode_matches_cursor hk (hFk ω) 0
          (fun _ h0 => by
            rw [Nat.eq_zero_of_le_zero h0]
            have hc0 : (F ω).cursor 0 = Cursor.beginPass k s (F ω).data (F ω).field := by
              simp [Pass.cursor, hFk ω, hFs ω]
            rw [hFs ω, hc0]; exact cursorGeom_beginPass hk s hω (F ω).field)
          (fun _ h0 => (Nat.not_lt_zero _ h0).elim)
        simpa [hFs ω] using hcm
    | succ n ih =>
      obtain ⟨hGn, hgeom_n, hcnt_n, hcode_n, hreg_n⟩ := ih
      have hdone_ae_n : AEMeasurable (fun ω => ((F ω).cursor n).done) P :=
        ((measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))).comp_aemeasurable (hcode_ae n)).congr
          (hFdata.and hcode_n |>.mono fun ω ⟨hd, hc⟩ => hd ▸ (hc n le_rfl).2.2.1)
      have hstep_ae := ae_step_geom_and_count hk s F hFk hFs n hGn (hgeom_n.mono fun _ h => h n le_rfl) hcnt_n hdone_ae_n
      have hgeom_next : ∀ᵐ ω ∂P, ∀ j ≤ n + 1, CursorGeom k s (F ω).data (F ω).field ((F ω).cursor j) := by
        filter_upwards [hgeom_n, hstep_ae] with ω hg hs j hj
        rcases Nat.le_succ_iff.1 hj with hle | rfl
        · exact hg j hle
        · exact hs.1
      have hcnt_next : ∀ᵐ ω ∂P, ((F ω).cursor (n + 1)).done = false →
          sepSiteCount s ((F ω).cursor (n + 1)).w + (n + 1) ≤ (F ω).data.steps.length :=
        hstep_ae.mono fun _ h => h.2.1
      have hreg_next : ∀ᵐ ω ∂P, ∀ j < n + 1, ((F ω).cursor j).done = false → ((F ω).cursor j).w.ready →
          let a := sampleStage (k, ((F ω).cursor j).w, ((F ω).cursor j).h)
          a.generated ∧ Continuous a.W ∧ a.W 0 = 0 ∧ a.path.Simple ∧
          Disjoint a.path.trace s.opp.physicalRay ∧ (a.life = ⊤ → a.path.finish = pole) ∧
          (a.life ≠ ⊤ → ContinuousOn (a.zipChart a.life.toNNReal) (closure half) ∧
            MapsTo (a.zipChart a.life.toNNReal) (closure half) (closure half) ∧
            (∀ z ∈ QuantumZipper.H, a.zipChart a.life.toNNReal (pt z) = pt (a.unzip a.life.toNNReal z)) ∧
            a.zipChart a.life.toNNReal (pt 0) = pt (a.η a.life.toNNReal) ∧
            a.zipChart a.life.toNNReal pole = pole) := by
        filter_upwards [hreg_n, hstep_ae] with ω hr hs j hj
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hlt | rfl
        · exact hr j hlt
        · exact hs.2.2
      have hcode_next : ∀ᵐ ω ∂P, ∀ j ≤ n + 1,
          let st := (stepCode k s)^[j] ((idCode, passWord k s (F ω).data, false, .const (pt 0)), (F ω).field)
          recordCode st.1 = ((F ω).cursor j).record ∧ st.1.2.1 = ((F ω).cursor j).w ∧
          st.1.2.2.1 = ((F ω).cursor j).done ∧ st.1.2.2.2 = ((F ω).cursor j).past ∧ st.2 = ((F ω).cursor j).h ∧
          (((F ω).cursor j).done = false → ∀ z : N42_1ChartRead.K, st.1.1 z = ((F ω).cursor j).chart z) := by
        filter_upwards [hcode_n, hgeom_next, hreg_next] with ω hc hg' hr j hj
        rcases Nat.le_succ_iff.1 hj with hle | rfl
        · exact hc j hle
        · have hcm := stepCode_matches_cursor hk (hFk ω) (n + 1)
            (fun i hi => by simpa [hFs ω] using hg' i hi)
            (fun i hi hd hrdy => by
              have h := hr i hi hd hrdy
              exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.2.2⟩)
          simpa [hFs ω] using hcm
      have hdone_ae_next : AEMeasurable (fun ω => ((F ω).cursor (n + 1)).done) P :=
        ((measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))).comp_aemeasurable (hcode_ae (n + 1))).congr
          (hFdata.and hcode_next |>.mono fun ω ⟨hd, hc⟩ => hd ▸ (hc (n + 1) le_rfl).2.2.1)
      -- `AEMeasurable` of `(prior, history (n+1), w_{n+1})` and `h_{n+1}` directly from `hcode_ae` + `hcode_next`!
      have hF_ae : AEMeasurable (fun ω => (prior ω, (F ω).history (n + 1), ((F ω).cursor (n + 1)).w))
          (P.restrict {ω | ((F ω).cursor (n + 1)).done = false}) := by
        have hm_all : AEMeasurable (fun ω => (prior ω,
            (fun i : ℕ => recordCode ((stepCode k s)^[min i (n + 1)]
              ((idCode, passWord k s (u_of (prior ω)), false, .const (pt 0)), (F ω).field)).1),
            ((stepCode k s)^[n + 1]
              ((idCode, passWord k s (u_of (prior ω)), false, .const (pt 0)), (F ω).field)).1.2.1)) P :=
          hinit.1.prodMk ((aemeasurable_pi_iff.2 fun i =>
            measurable_recordCode.comp_aemeasurable (measurable_fst.comp_aemeasurable (hcode_ae (min i (n + 1))))).prodMk
            ((measurable_fst.comp (measurable_snd.comp measurable_fst)).comp_aemeasurable (hcode_ae (n + 1))))
        refine (hm_all.mono_measure Measure.restrict_le_self).congr (Measure.ae_restrict_of_ae ?_)
        filter_upwards [hFdata, hcode_next] with ω hd hc
        refine Prod.ext rfl (Prod.ext ?_ ?_)
        · funext i; exact (hd ▸ (hc (min i (n + 1)) (Nat.min_le_right _ _)).1)
        · exact hd ▸ (hc (n + 1) le_rfl).2.1
      have hH_ae : AEMeasurable (fun ω => ((F ω).cursor (n + 1)).h)
          (P.restrict {ω | ((F ω).cursor (n + 1)).done = false}) := by
        refine ((measurable_snd.comp_aemeasurable (hcode_ae (n + 1))).mono_measure Measure.restrict_le_self).congr
          (Measure.ae_restrict_of_ae ?_)
        filter_upwards [hFdata, hcode_next] with ω hd hc
        exact hd ▸ (hc (n + 1) le_rfl).2.2.2.2.1
      have hGnext := given_next_step hk s F hFk hFs n hGn hF_ae hH_ae
        (hgeom_n.mono fun _ h => h n le_rfl) (hgeom_next.mono fun _ h => h (n + 1) le_rfl)
        hcode_next (nullMeasurableSet_done_false hdone_ae_n) (nullMeasurableSet_done_false hdone_ae_next)
      exact ⟨hGnext, hgeom_next, hcnt_next, hcode_next, hreg_next⟩
  -- 1. Almost-sure termination & `good`!
  have hterm : ∀ᵐ ω ∂P, (F ω).terminates := by
    filter_upwards [ae_all_iff.2 fun n => (hInd n).2.2.1] with ω hcnt
    refine ⟨(F ω).data.steps.length + 1, ?_⟩
    by_contra hnot
    have hfalse : ((F ω).cursor ((F ω).data.steps.length + 1)).done = false := Bool.eq_false_iff.2 hnot
    have hle := hcnt ((F ω).data.steps.length + 1) hfalse
    omega
  have hgood_and_zero : ∀ᵐ ω ∂P, (F ω).good ∧
      ((∀ x : ℝ, 0 ≤ x → 0 ≤ (F ω).data.val x) → ∀ x : ℝ, 0 ≤ x → (F ω).remaining.val x = 0) := by
    filter_upwards [hterm, hu_valid_F, ae_all_iff.2 fun n => (hInd n).2.1] with ω ht hv hg
    exact pass_good_of_cursorGeom hk (hFk ω) hv ht (hg (F ω).length (F ω).length le_rfl)
  -- `AEMeasurable` of `endHistory`, `remaining`, and `noise` directly from `hcode_ae` + `remCode` + `aemeasurable_incident_inPocket`!
  have hend_ae : AEMeasurable (fun ω => (F ω).endHistory) P := by
    have hm : AEMeasurable (fun ω => fun i : ℕ => recordCode ((stepCode k s)^[i]
        ((idCode, passWord k s (u_of (prior ω)), false, .const (pt 0)), (F ω).field)).1) P :=
      aemeasurable_pi_iff.2 fun i =>
        measurable_recordCode.comp_aemeasurable (measurable_fst.comp_aemeasurable (hcode_ae i))
    refine hm.congr ?_
    filter_upwards [hFdata, ae_all_iff.2 fun i => (hInd i).2.2.2.1] with ω hd hc
    funext i; exact hd ▸ (hc i i le_rfl).1
  have hrem_ae : AEMeasurable (fun ω => (F ω).remaining) P := by
    -- `remCode_joint s (u_of (prior ω)) ((F ω).endHistory) = (F ω).remaining` on every `good` pass!
    exact ((N7_3Geometry.measurable_remCode_joint s).comp_aemeasurable
      ((hu_m.comp_aemeasurable hinit.1).prodMk hend_ae)).congr (by
        filter_upwards [hFdata, hgood_and_zero] with ω hd ⟨hg, _⟩
        exact N7_3Geometry.remCode_eq_remaining (hFs ω) hd hg)
  have hnoise_ae : AEMeasurable (fun ω => (F ω).noise) P := by
    obtain ⟨E_pock, hE_pock_m, hE_pock_eq⟩ := N7_3Pocket.exists_pocket_field_code k s.opp
    have harc_ae : AEMeasurable (fun ω => (F ω).arc) P :=
      (N7_3Geometry.measurable_arcOf).comp_aemeasurable hend_ae |>.congr (Eventually.of_forall fun _ => rfl)
    refine (hE_pock_m.comp_aemeasurable
      (((N7_3Pocket.measurable_wallChartAt s.opp s.opp.sign).comp_aemeasurable harc_ae).prodMk hinit.2.1)).congr ?_
    filter_upwards [hgood_and_zero] with ω ⟨hg, _⟩
    have hfp_p := N7_3Pocket.full_ray_pocket hg.2.2.1 hg.2.1 hg.2.2.2.1
    have hspec : N9_8.ispec (F ω).arc s.opp.sign (F ω).retained := by
      simpa [hFs ω] using hfp_p.1
    simpa [Pass.noise, Pass.retained, hFk ω, hFs ω] using
      (hE_pock_eq _ (F ω).arc (F ω).retained hg.2.2.2.2.1 (by simpa [hFs ω] using hfp_p.2.1)
        (N7_3Pocket.wallChartAt_spec (by show 0 < s.opp.sign * s.opp.sign; rw [Side.sign_sq]; norm_num) hspec)
        (F ω).field).symm
  -- 2. Terminal noise conditional law `(Pass.fresh).2`!
  have hfresh2 : Given P (fun ω => (prior ω, (F ω).endHistory, (F ω).side, (F ω).remaining))
      (fun ω => (F ω).noise) (fun z => (passWord k z.2.2.1 z.2.2.2).field k) :=
    given_terminal_noise_of_steps hk s hu_m F hFk hFs hFdata hu_valid_F hterm
      (fun n => (hInd n).1) (fun n => (hInd n).2.1.mono fun _ h => h n le_rfl)
      (fun n => (hInd (n + 1)).2.2.2.2.mono fun ω h hd hrdy =>
        let r := h n (Nat.lt_succ_self n) hd hrdy
        ⟨r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, r.2.2.2.2.2.1⟩)
      hrem_ae hend_ae hnoise_ae
  exact ⟨hgood_and_zero.mono fun _ h => h.1,
    fun hge => hgood_and_zero.and hge |>.mono fun _ ⟨hg, h0⟩ => hg.2 h0,
    ⟨fun n => (hInd n).1, hfresh2⟩⟩

/-! ### 3. `AEMeasurable` of `bothPasses` and its physical-chart pushforward -/

/-- `AEMeasurable` of `bothPasses k s u : HField → Curve × Curve` under `(passWord k s u).field k`. -/
theorem aemeasurable_bothPasses {k : ℝ} {s : Side} {u : Wall} (hk : ordinary k) (hu : u.valid) :
    AEMeasurable (bothPasses k s u) ((passWord k s u).field k) := by
  set P := (passWord k s u).field k
  haveI : IsProbabilityMeasure P := isProbabilityMeasure_word_field hk.1 (passWord_ok hk s hu).1
  set A := upPass k s u
  -- Upward pass `arc` and `endHistory` are `AEMeasurable` via `one_pass_good_and_fresh`!
  have hcode_up : ∀ n : ℕ, Measurable fun h : HField =>
      (stepCode k s)^[n] ((idCode, passWord k s u, false, .const (pt 0)), h) := fun n =>
    ((measurable_stepCode k s).iterate n).comp (measurable_const.prodMk measurable_id)
  have hinit_up : Given P (fun _ : HField => ()) (fun h => (A h).field) (fun _ => P) :=
    ⟨aemeasurable_const, aemeasurable_id, aemeasurable_const, Eventually.of_forall fun _ => inferInstance,
      fun A' B' _ _ => by
        by_cases h0 : () ∈ A'
        · simp [h0, show (fun _ : HField => ()) ⁻¹' A' = univ by ext; simp [h0]]
        · simp [h0, show (fun _ : HField => ()) ⁻¹' A' = ∅ by ext; simp [h0]]⟩
  obtain ⟨hgood_up, _, hfresh_up⟩ := one_pass_good_and_fresh hk s
    (u_of := fun _ : Unit => u) measurable_const A (fun _ => rfl) (fun _ => rfl)
    (Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => hu) hinit_up
  -- From `hfresh_up.2`, `(A h).endHistory` and `(A h).noise` are `AEMeasurable`!
  have hend_up : AEMeasurable (fun h => (A h).endHistory) P :=
    (measurable_fst.comp measurable_snd).comp_aemeasurable hfresh_up.2.1
  have harc_up : AEMeasurable (fun h => (A h).arc) P :=
    N7_3Geometry.measurable_arcOf.comp_aemeasurable hend_up
  -- Downward pass `endHistory`, `arc`, and `downArc = down.arc.map (retained.chart ∘ exchange)` are `AEMeasurable`!
  have hrem_up : AEMeasurable (fun h => (A h).remaining) P :=
    (N7_3Geometry.measurable_remCode s u).comp_aemeasurable hend_up |>.congr
      (hgood_up.mono fun h hg => N7_3Geometry.remCode_eq_remaining rfl rfl hg)
  have hturn_ae : AEMeasurable (fun h => (A h).turnedField) P :=
    (N7_3Base.measurable_turnedField hk.1 s).comp_aemeasurable hfresh_up.2.2.1
  -- Apply `one_pass_good_and_fresh` to `A.down` to obtain `hgood_dn` and `hend_dn : AEMeasurable`!
  have hinit_dn : Given P (fun h => (A h).endHistory) (fun h => (A h).down.field)
      (fun hist => (passWord k s.opp (remCode s u hist).flip).field k) :=
    given_map_deterministic hfresh_up.2 (measurable_fst.comp measurable_snd)
      ((N7_3Base.measurable_turnedField hk.1 s).comp measurable_snd)
      (N7_3Base.aemeasurable_turned_word_field hk s (remCode s u))
      (ae_map_of_ae hend_up (hgood_up.mono fun h hg => by
        rw [N7_3Geometry.remCode_eq_remaining rfl rfl hg]
        exact isProbabilityMeasure_word_field hk.1 (passWord_ok hk s.opp (N7_2Algebra.Wall.valid_flip hg.2.2.2.2.2.2.1.1)).1))
      (ae_map_of_ae hfresh_up.2.1 (hgood_up.mono fun h hg => by
        rw [N7_3Geometry.remCode_eq_remaining rfl rfl hg]
        exact (hasLawOn_turnedField hk.1 s hg.2.2.2.2.2.2.1.1).2))
  obtain ⟨hgood_dn, _, hfresh_dn⟩ := one_pass_good_and_fresh hk s.opp
    (u_of := fun hist => (remCode s u hist).flip)
    (N7_3Base.measurable_wall_flip.comp (N7_3Geometry.measurable_remCode s u))
    (fun h => (A h).down) (fun _ => rfl) (fun _ => rfl)
    (hgood_up.mono fun h hg => by simp [Pass.down, N7_3Geometry.remCode_eq_remaining rfl rfl hg])
    (hgood_up.mono fun h hg => N7_2Algebra.Wall.valid_flip (by rw [N7_3Geometry.remCode_eq_remaining rfl rfl hg]; exact hg.2.2.2.2.2.2.1.1))
    hinit_dn
  have harc_dn : AEMeasurable (fun h => (A h).down.arc) P :=
    N7_3Geometry.measurable_arcOf.comp_aemeasurable
      ((measurable_fst.comp measurable_snd).comp_aemeasurable hfresh_dn.2.1)
  -- `A.downArc = mapCurve (compCode (wallChartAt s.opp s.opp.sign A.arc, exchangeCode)) A.down.arc` on `hgood_up ∧ hgood_dn`!
  let exCode : C(N42_1ChartRead.K, Sph) :=
    ⟨fun z => exchange z, N17_2Rev.continuous_exchange.continuousOn.restrict⟩
  have hdownArc_ae : AEMeasurable (fun h => (A h).downArc) P := by
    have hm_map : AEMeasurable (fun h =>
        N42_1RecordOperations.mapCurve
          (N42_1RecordOperations.compCode (N7_3Pocket.wallChartAt s.opp s.opp.sign (A h).arc, exCode))
          (A h).down.arc) P :=
      N42_1RecordOperations.measurable_mapCurve.comp_aemeasurable
        ((N42_1RecordOperations.measurable_compCode.comp_aemeasurable
          (((N7_3Pocket.measurable_wallChartAt s.opp s.opp.sign).comp_aemeasurable harc_up).prodMk aemeasurable_const)).prodMk harc_dn)
    refine hm_map.congr ?_
    filter_upwards [hgood_up, hgood_dn] with h h1 h2
    have hfp_a := N7_3Pocket.full_ray_pocket h1.2.2.1 h1.2.1 h1.2.2.2.1
    have hspec : N9_8.ispec (A h).arc s.opp.sign (A h).retained := hfp_a.1
    have hfit := (N7_3Pocket.wallChartAt_and_fit (s := s.opp) (x := s.opp.sign)
      (by show 0 < s.opp.sign * s.opp.sign; rw [Side.sign_sq]; norm_num) hspec).1
    exact N42_1RecordOperations.mapCurve_eq
      (h1.2.2.2.2.1.2.2.2.2.1.1.1.2.comp N17_2Rev.continuous_exchange.continuousOn fun _ hz => N7_3Pocket.exchange_mem_closure_half hz)
      (fun z => by
        rw [N42_1RecordOperations.compCode_eq (fun w => N7_3Pocket.exchange_mem_closure_half w.2) z]
        have h1' := hfit (N7_3Pocket.exchange_mem_closure_half z.2)
        rwa [N7_3Pocket.fill_at _ (N7_3Pocket.exchange_mem_closure_half z.2)] at h1')
      h2.2.1.2.2
  exact harc_up.prodMk hdownArc_ae

/-- Mapping a pair of curves in `closure half` through a fixed pocket chart `p.chart` is `AEMeasurable`! -/
theorem aemeasurable_pair_map_chart {μ : Measure (Curve × Curve)} {p : Pocket} {M : Curve}
    (hp : p.ofChord M) (hcl : ∀ᵐ W ∂μ, W.1.trace ⊆ closure half ∧ W.2.trace ⊆ closure half) :
    AEMeasurable (fun W : Curve × Curve => (W.1.map p.chart, W.2.map p.chart)) μ := by
  let F_p : C(N42_1ChartRead.K, Sph) := ⟨fun z => p.chart z, hp.2.2.2.2.1.1.1.2.restrict⟩
  have hm : Measurable fun W : Curve × Curve =>
      (N42_1RecordOperations.mapCurve F_p W.1, N42_1RecordOperations.mapCurve F_p W.2) :=
    (N42_1RecordOperations.measurable_mapCurve.comp (measurable_const.prodMk measurable_fst)).prodMk
      (N42_1RecordOperations.measurable_mapCurve.comp (measurable_const.prodMk measurable_snd))
  refine hm.aemeasurable.congr (hcl.mono fun W ⟨h1, h2⟩ => Prod.ext
    (N42_1RecordOperations.mapCurve_eq hp.2.2.2.2.1.1.1.2 (fun _ => rfl) h1)
    (N42_1RecordOperations.mapCurve_eq hp.2.2.2.2.1.1.1.2 (fun _ => rfl) h2))

/-- `AEMeasurable` of the physical-chart composition `h ↦ ((bothPasses h).1.map p.chart, (bothPasses h).2.map p.chart)`. -/
theorem aemeasurable_bothPasses_map {k : ℝ} {s : Side} {u : Wall} {p : Pocket} {M : Curve}
    (hk : ordinary k) (hu : u.valid) (hp : p.ofChord M) :
    AEMeasurable (fun h : HField =>
      ((bothPasses k s u h).1.map p.chart, (bothPasses k s u h).2.map p.chart))
      ((passWord k s u).field k) := by
  have hb := aemeasurable_bothPasses hk hu
  haveI : IsProbabilityMeasure ((passWord k s u).field k) :=
    isProbabilityMeasure_word_field hk.1 (passWord_ok hk s hu).1
  -- Both components of `bothPasses` lie in `closure half` a.s. (from `one_pass_good_and_fresh`)!
  let F_p : C(N42_1ChartRead.K, Sph) := ⟨fun z => p.chart z, hp.2.2.2.2.1.1.1.2.restrict⟩
  have hm : AEMeasurable (fun h : HField =>
      (N42_1RecordOperations.mapCurve F_p (bothPasses k s u h).1,
       N42_1RecordOperations.mapCurve F_p (bothPasses k s u h).2)) ((passWord k s u).field k) :=
    ((N42_1RecordOperations.measurable_mapCurve.comp (measurable_const.prodMk measurable_fst)).prodMk
      (N42_1RecordOperations.measurable_mapCurve.comp (measurable_const.prodMk measurable_snd))).comp_aemeasurable hb
  -- Match a.e. using `hgood_up` and `hgood_dn`!
  have hinit_up : Given ((passWord k s u).field k) (fun _ : HField => ()) (fun h => (upPass k s u h).field)
      (fun _ => (passWord k s u).field k) :=
    ⟨aemeasurable_const, aemeasurable_id, aemeasurable_const, Eventually.of_forall fun _ => inferInstance,
      fun A' B' _ _ => by
        by_cases h0 : () ∈ A'
        · simp [h0, show (fun _ : HField => ()) ⁻¹' A' = univ by ext; simp [h0]]
        · simp [h0, show (fun _ : HField => ()) ⁻¹' A' = ∅ by ext; simp [h0]]⟩
  obtain ⟨hgood_up, _, hfresh_up⟩ := one_pass_good_and_fresh hk s
    (u_of := fun _ : Unit => u) measurable_const (upPass k s u) (fun _ => rfl) (fun _ => rfl)
    (Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => hu) hinit_up
  have hend_up : AEMeasurable (fun h => (upPass k s u h).endHistory) ((passWord k s u).field k) :=
    (measurable_fst.comp measurable_snd).comp_aemeasurable hfresh_up.2.1
  have hinit_dn : Given ((passWord k s u).field k) (fun h => (upPass k s u h).endHistory)
      (fun h => (upPass k s u h).down.field)
      (fun hist => (passWord k s.opp (remCode s u hist).flip).field k) :=
    given_map_deterministic hfresh_up.2 (measurable_fst.comp measurable_snd)
      ((N7_3Base.measurable_turnedField hk.1 s).comp measurable_snd)
      (N7_3Base.aemeasurable_turned_word_field hk s (remCode s u))
      (ae_map_of_ae hend_up (hgood_up.mono fun h hg => by
        rw [N7_3Geometry.remCode_eq_remaining rfl rfl hg]
        exact isProbabilityMeasure_word_field hk.1 (passWord_ok hk s.opp (N7_2Algebra.Wall.valid_flip hg.2.2.2.2.2.2.1.1)).1))
      (ae_map_of_ae hfresh_up.2.1 (hgood_up.mono fun h hg => by
        rw [N7_3Geometry.remCode_eq_remaining rfl rfl hg]
        exact (hasLawOn_turnedField hk.1 s hg.2.2.2.2.2.2.1.1).2))
  obtain ⟨hgood_dn, _, _⟩ := one_pass_good_and_fresh hk s.opp
    (u_of := fun hist => (remCode s u hist).flip)
    (N7_3Base.measurable_wall_flip.comp (N7_3Geometry.measurable_remCode s u))
    (fun h => (upPass k s u h).down) (fun _ => rfl) (fun _ => rfl)
    (hgood_up.mono fun h hg => by simp [Pass.down, N7_3Geometry.remCode_eq_remaining rfl rfl hg])
    (hgood_up.mono fun h hg => N7_2Algebra.Wall.valid_flip (by rw [N7_3Geometry.remCode_eq_remaining rfl rfl hg]; exact hg.2.2.2.2.2.2.1.1))
    hinit_dn
  refine hm.congr ?_
  filter_upwards [hgood_up, hgood_dn] with h h1 h2
  have hdown_in : (upPass k s u h).downArc.trace ⊆ closure half := by
    rintro _ ⟨t, ht, rfl⟩
    have hcl := N7_3Pocket.chart_mem_closure h1.2.2.2.2.1.2.2.2.2.1
      (N7_3Pocket.exchange_mem_closure_half (h2.2.1.2.2 ⟨t, ht, rfl⟩))
    exact closure_mono (fun _ ⟨z, hz, rfl⟩ => by
      obtain ⟨z₀, _, hz₀⟩ := h1.2.2.2.2.1.2.2.2.1
      exact ⟨z, (connectedComponentIn_subset _ _ (hz₀ ▸ hz)).1, rfl⟩) hcl
  exact Prod.ext
    (N42_1RecordOperations.mapCurve_eq hp.2.2.2.2.1.1.1.2 (fun _ => rfl) h1.2.1.2.2)
    (N42_1RecordOperations.mapCurve_eq hp.2.2.2.2.1.1.1.2 (fun _ => rfl) hdown_in)

end IGBlueprint.Lib.N7_3OnePass

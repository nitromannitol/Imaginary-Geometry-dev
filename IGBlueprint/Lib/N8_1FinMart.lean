import IGBlueprint.Lib.N8_1FinVal
import IGBlueprint.Lib.N7_3FinGiven

/-!
# Node 8.1: the mean of the arc of a pass as a value of its first state

`Chain`: the data of a pass in which each new field is fresh. `Chain.value`: the mean of `Φ` at the
final arc, when the pass ends in `n` pieces, is the mean of the value of the first state.
`Chain.good`: almost surely the first state is regular.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N8_1Fin

open IGBlueprint
open IGBlueprint.Lib.N7_3Fin (CL cl_of_given exists_kernel_of_given)

/-! ### Fresh outputs -/

section Fresh

variable {Ω X Y : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace X]
  [StandardBorelSpace X] [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
  {P : Measure Ω} [IsFiniteMeasure P] {F : Ω → X} {G : Ω → Y} {K : X → Measure Y}

omit [StandardBorelSpace Ω] [IsFiniteMeasure P] in
theorem restrict_split {D : Set Ω} (h : NullMeasurableSet D P) : P.restrict D + P.restrict Dᶜ = P := by
  rw [← Measure.restrict_union₀ disjoint_compl_right.aedisjoint h.compl, union_compl_self,
    Measure.restrict_univ]

omit [StandardBorelSpace Ω] [StandardBorelSpace X] [StandardBorelSpace Y] in
theorem given_null (h : Given P F G K) {N : Set (X × Y)} (hN : MeasurableSet N)
    (h0 : P.map (fun ω => (F ω, G ω)) N = 0) : ∀ᵐ ω ∂P, ∀ᵐ y ∂K (F ω), (F ω, y) ∉ N := by
  obtain ⟨L, hL, hKL⟩ := exists_kernel_of_given h
  have hKL' := ae_of_ae_map h.1 hKL
  have hc := (cl_of_given h hKL').test (N.indicator 1) (measurable_one.indicator hN)
  have h1 : ∫⁻ ω, N.indicator 1 (F ω, G ω) ∂P = 0 := by
    rw [← h0, ← lintegral_indicator_one hN, lintegral_map' (measurable_one.indicator hN).aemeasurable
      (h.1.prodMk h.2.1)]
  rw [h1] at hc
  have hm : AEMeasurable (fun ω => ∫⁻ y, N.indicator 1 (F ω, y) ∂L (F ω)) P :=
    ((measurable_one.indicator hN).lintegral_kernel_prod_right').comp_aemeasurable h.1
  filter_upwards [(lintegral_eq_zero_iff' hm).1 hc.symm, hKL'] with ω h2 h3
  rw [h3]
  have h4 : ∀ᵐ y ∂L (F ω), N.indicator (1 : X × Y → ℝ≥0∞) (F ω, y) = 0 :=
    (lintegral_eq_zero_iff ((measurable_one.indicator hN).comp measurable_prodMk_left)).1 h2
  filter_upwards [h4] with y hy hyN
  rw [indicator_of_mem hyN] at hy
  exact one_ne_zero hy

theorem given_ae (h : Given P F G K) {p : X × Y → Prop} (hp : ∀ᵐ ω ∂P, p (F ω, G ω)) :
    ∀ᵐ ω ∂P, ∀ᵐ y ∂K (F ω), p (F ω, y) := by
  have hm := h.1.prodMk h.2.1
  have h1 : ∀ᵐ z ∂P.map (fun ω => (F ω, G ω)), p z := by
    rw [Measure.map_congr hm.ae_eq_mk]
    refine AeFactor.ae_map_of_ae hm.measurable_mk ?_
    filter_upwards [hp, hm.ae_eq_mk] with ω h2 h3
    rwa [← h3]
  have h2 := given_null h (measurableSet_toMeasurable (P.map fun ω => (F ω, G ω)) {z | ¬ p z})
    (by rw [measure_toMeasurable]; exact ae_iff.1 h1)
  filter_upwards [h2] with ω h3
  filter_upwards [h3] with y hy
  by_contra hn
  exact hy (subset_toMeasurable _ _ hn)

theorem given_lint (h : Given P F G K) {Λ : X × Y → ℝ≥0∞}
    (hΛ : AEMeasurable (fun ω => Λ (F ω, G ω)) P) :
    (∀ᵐ ω ∂P, AEMeasurable (fun y => Λ (F ω, y)) (K (F ω))) ∧
      AEMeasurable (fun ω => ∫⁻ y, Λ (F ω, y) ∂K (F ω)) P ∧
      ∫⁻ ω, ∫⁻ y, Λ (F ω, y) ∂K (F ω) ∂P = ∫⁻ ω, Λ (F ω, G ω) ∂P := by
  have hm := h.1.prodMk h.2.1
  have h1 : AEMeasurable Λ (P.map fun ω => (F ω, G ω)) := by
    rw [Measure.map_congr hm.ae_eq_mk]
    refine AeFactor.aemeasurable_of_factor hm.measurable_mk (φ := hΛ.mk _) hΛ.measurable_mk ?_
    filter_upwards [hΛ.ae_eq_mk, hm.ae_eq_mk] with ω h2 h3
    rw [← h2, h3]
  have h2 : ∀ᵐ ω ∂P, ∀ᵐ y ∂K (F ω), Λ (F ω, y) = h1.mk Λ (F ω, y) :=
    given_ae h (p := fun z => Λ z = h1.mk Λ z) (ae_of_ae_map hm h1.ae_eq_mk)
  obtain ⟨L, hL, hKL⟩ := exists_kernel_of_given h
  have hKL' := ae_of_ae_map h.1 hKL
  have h3 : ∀ᵐ ω ∂P, ∫⁻ y, Λ (F ω, y) ∂K (F ω) = ∫⁻ y, h1.mk Λ (F ω, y) ∂L (F ω) := by
    filter_upwards [h2, hKL'] with ω h4 h5
    rw [← h5]
    exact lintegral_congr_ae h4
  have h6 : AEMeasurable (fun ω => ∫⁻ y, h1.mk Λ (F ω, y) ∂L (F ω)) P :=
    (h1.measurable_mk.lintegral_kernel_prod_right').comp_aemeasurable h.1
  refine ⟨?_, h6.congr (h3.mono fun ω h => h.symm), ?_⟩
  · filter_upwards [h2] with ω h4
    exact ⟨fun y => h1.mk Λ (F ω, y), h1.measurable_mk.comp measurable_prodMk_left, h4⟩
  · rw [lintegral_congr_ae h3, ← (cl_of_given h hKL').test _ h1.measurable_mk]
    exact lintegral_congr_ae ((ae_of_ae_map hm h1.ae_eq_mk).mono fun ω h => h.symm)

end Fresh

/-! ### The chain of a pass -/

variable {Ω Z : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace Z]
  [StandardBorelSpace Z] {S : ℝ × Word × HField → Stage} {k : ℝ} {s : Side}

/-- A pass whose fields are fresh given the state `X n` and an observation `ζ` made before. `D n`:
the pass has ended after `n` pieces. `A n`: the path traversed. -/
structure Chain (S : ℝ × Word × HField → Stage) (k : ℝ) (s : Side) (P : Measure Ω) (ζ : Ω → Z)
    (X : ℕ → Ω → St) (D : ℕ → Ω → Prop) (h : ℕ → Ω → HField) (A : ℕ → Ω → Curve) : Prop where
  dm : ∀ n, NullMeasurableSet {ω | D n ω} P
  gv : ∀ n, Given (P.restrict {ω | ¬ D n ω}) (fun ω => (ζ ω, X n ω)) (h n)
    (fun z => z.2.2.1.field k)
  stay : ∀ n, ∀ᵐ ω ∂P, D n ω → D (n + 1) ω ∧ A (n + 1) ω = A n ω
  act : ∀ n, ∀ᵐ ω ∂P, ¬ D n ω → (X n ω).2.1.ready →
    ((S (k, (X n ω).2.1, h n ω)).life = ⊤ → D (n + 1) ω ∧
      A (n + 1) ω = arcOf (X n ω) (S (k, (X n ω).2.1, h n ω)).path) ∧
    ((S (k, (X n ω).2.1, h n ω)).life ≠ ⊤ → ¬ D (n + 1) ω ∧
      X (n + 1) ω = actS (X n ω) (S (k, (X n ω).2.1, h n ω)))
  con : ∀ n, ∀ᵐ ω ∂P, ¬ D n ω → ¬ (X n ω).2.1.ready →
    (sit s (X n ω).2.1 = ∅ → D (n + 1) ω ∧ A (n + 1) ω = arcOf (X n ω) (alongRay s)) ∧
    (sit s (X n ω).2.1 ≠ ∅ → ¬ D (n + 1) ω ∧ X (n + 1) ω = conS k s (X n ω))

namespace Chain

variable {P : Measure Ω} [IsFiniteMeasure P] {ζ : Ω → Z} {X : ℕ → Ω → St} {D : ℕ → Ω → Prop}
  {h : ℕ → Ω → HField} {A : ℕ → Ω → Curve}

/-- The value after `n` pieces when `m` more pieces are allowed. -/
def run (k : ℝ) (s : Side) (ζ : Ω → Z) (X : ℕ → Ω → St) (D : ℕ → Ω → Prop) (A : ℕ → Ω → Curve)
    (Φ : Z → Curve → ℝ≥0∞) (m n : ℕ) (ω : Ω) : ℝ≥0∞ :=
  if D n ω then Φ (ζ ω) (A n ω) else val k s (Φ (ζ ω)) m (X n ω)

/-- The value one piece later as a function of the state and the field. -/
def nextV (S : ℝ × Word × HField → Stage) (k : ℝ) (s : Side) (Φ : Z → Curve → ℝ≥0∞) (m : ℕ)
    (z : (Z × St) × HField) : ℝ≥0∞ :=
  if z.1.2.2.1.ready then outS (Φ z.1.1) (val k s (Φ z.1.1) m) z.1.2 (S (k, z.1.2.2.1, z.2))
  else if sit s z.1.2.2.1 = ∅ then Φ z.1.1 (arcOf z.1.2 (alongRay s))
  else val k s (Φ z.1.1) m (conS k s z.1.2)

omit [StandardBorelSpace Ω] [StandardBorelSpace Z] [IsFiniteMeasure P] in
theorem run_next (hC : Chain S k s P ζ X D h A) (Φ : Z → Curve → ℝ≥0∞) (m n : ℕ) :
    ∀ᵐ ω ∂P, ¬ D n ω → run k s ζ X D A Φ m (n + 1) ω = nextV S k s Φ m ((ζ ω, X n ω), h n ω) := by
  filter_upwards [hC.act n, hC.con n] with ω h1 h2 hD
  unfold nextV run
  by_cases hr : (X n ω).2.1.ready
  · simp only [hr, ite_true]
    unfold outS
    obtain ⟨h3, h4⟩ := h1 hD hr
    by_cases hl : (S (k, (X n ω).2.1, h n ω)).life = ⊤
    · obtain ⟨h5, h6⟩ := h3 hl
      rw [ite_eq_left h5, ite_eq_left hl, h6]
    · obtain ⟨h5, h6⟩ := h4 hl
      rw [ite_eq_right h5, ite_eq_right hl, h6]
  · simp only [hr, ite_false]
    obtain ⟨h3, h4⟩ := h2 hD hr
    by_cases hl : sit s (X n ω).2.1 = ∅
    · obtain ⟨h5, h6⟩ := h3 hl
      rw [ite_eq_left h5, ite_eq_left hl, h6]
    · obtain ⟨h5, h6⟩ := h4 hl
      rw [ite_eq_right h5, ite_eq_right hl, h6]

omit [StandardBorelSpace Ω] [StandardBorelSpace Z] [IsFiniteMeasure P] in
theorem field_prob (hC : Chain S k s P ζ X D h A) (n : ℕ) :
    ∀ᵐ ω ∂P.restrict {ω | ¬ D n ω}, IsProbabilityMeasure ((X n ω).2.1.field k) :=
  ae_of_ae_map (hC.gv n).1 (hC.gv n).2.2.2.1

theorem one_step (hS : Sampler S) (hk : ordinary k) (hC : Chain S k s P ζ X D h A)
    {Φ : Z → Curve → ℝ≥0∞} {m n : ℕ} (hm : AEMeasurable (run k s ζ X D A Φ m (n + 1)) P) :
    AEMeasurable (run k s ζ X D A Φ (m + 1) n) P ∧
      ∫⁻ ω, run k s ζ X D A Φ (m + 1) n ω ∂P = ∫⁻ ω, run k s ζ X D A Φ m (n + 1) ω ∂P := by
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hD := hC.dm n
  have hDc : NullMeasurableSet {ω | ¬ D n ω} P := hD.compl
  -- on the ended part
  have e1 : ∀ᵐ ω ∂P.restrict {ω | D n ω},
      run k s ζ X D A Φ (m + 1) n ω = run k s ζ X D A Φ m (n + 1) ω := by
    refine (ae_restrict_iff'₀ hD).2 ?_
    filter_upwards [hC.stay n] with ω h1 h2
    unfold run
    rw [ite_eq_left h2, ite_eq_left (h1 h2).1, (h1 h2).2]
  -- on the other part
  have e2 : ∀ᵐ ω ∂P.restrict {ω | ¬ D n ω},
      run k s ζ X D A Φ m (n + 1) ω = nextV S k s Φ m ((ζ ω, X n ω), h n ω) :=
    (ae_restrict_iff'₀ hDc).2 (hC.run_next Φ m n)
  obtain ⟨g1, g2, g3⟩ := given_lint (hC.gv n) (Λ := nextV S k s Φ m) (hm.restrict.congr e2)
  have e3 : ∀ᵐ ω ∂P.restrict {ω | ¬ D n ω}, run k s ζ X D A Φ (m + 1) n ω =
      ∫⁻ y, nextV S k s Φ m ((ζ ω, X n ω), y) ∂(X n ω).2.1.field k := by
    filter_upwards [g1, hC.field_prob n, ae_restrict_mem₀ hDc] with ω h1 h2 h3
    unfold run
    rw [ite_eq_right h3, val]
    unfold nextV at h1 ⊢
    by_cases hr : (X n ω).2.1.ready
    · simp only [hr, ite_true] at h1 ⊢
      exact (lintegral_rdr hS hk hr (Λ := outS (Φ (ζ ω)) (val k s (Φ (ζ ω)) m) (X n ω)) h1).2.symm
    · simp only [hr, ite_false]
      split_ifs <;> rw [lintegral_const, measure_univ, mul_one]
  have hsplit : ∀ f : Ω → ℝ≥0∞, ∫⁻ ω, f ω ∂P =
      ∫⁻ ω in {ω | D n ω}, f ω ∂P + ∫⁻ ω in {ω | ¬ D n ω}, f ω ∂P := fun f => by
    conv_lhs => rw [← restrict_split hD]
    exact lintegral_add_measure f _ _
  refine ⟨?_, ?_⟩
  · have a1 : AEMeasurable (run k s ζ X D A Φ (m + 1) n) (P.restrict {ω | D n ω}) :=
      hm.restrict.congr (e1.mono fun ω h => h.symm)
    have a2 : AEMeasurable (run k s ζ X D A Φ (m + 1) n) (P.restrict {ω | ¬ D n ω}) :=
      g2.congr (e3.mono fun ω h => h.symm)
    have := a1.add_measure a2
    rwa [show P.restrict {ω | D n ω} + P.restrict {ω | ¬ D n ω} = P from
      restrict_split hD] at this
  · rw [hsplit, hsplit (run k s ζ X D A Φ m (n + 1)), lintegral_congr_ae e1, lintegral_congr_ae e3,
      lintegral_congr_ae e2]
    exact congrArg _ g3

/-- **The mean of the final arc is the mean of the value.** -/
theorem value (hS : Sampler S) (hk : ordinary k) (hC : Chain S k s P ζ X D h A)
    {Φ : Z → Curve → ℝ≥0∞} : ∀ {m n : ℕ}, AEMeasurable (run k s ζ X D A Φ 0 (n + m)) P →
    AEMeasurable (run k s ζ X D A Φ m n) P ∧
      ∫⁻ ω, run k s ζ X D A Φ m n ω ∂P = ∫⁻ ω, run k s ζ X D A Φ 0 (n + m) ω ∂P
  | 0, n, hm => ⟨hm, rfl⟩
  | m + 1, n, hm => by
    have e : n + (m + 1) = n + 1 + m := by ring
    rw [e] at hm ⊢
    obtain ⟨h1, h2⟩ := value hS hk hC hm
    obtain ⟨h3, h4⟩ := one_step hS hk hC h1
    exact ⟨h3, h4.trans h2⟩

/-- **Almost surely the states are regular.** -/
theorem good (hS : Sampler S) (hk : ordinary k) (hC : Chain S k s P ζ X D h A)
    {Φ : Z → Curve → ℝ≥0∞} {G : Z → Curve → Prop} {I : Z → St → Prop}
    (hG : ∀ n, ∀ᵐ ω ∂P, D n ω → G (ζ ω) (A n ω)) (hI : ∀ n, ∀ᵐ ω ∂P, ¬ D n ω → I (ζ ω) (X n ω)) :
    ∀ {m n : ℕ}, AEMeasurable (run k s ζ X D A Φ 0 (n + m)) P →
      ∀ᵐ ω ∂P, ¬ D n ω → gd k s (Φ (ζ ω)) (G (ζ ω)) (I (ζ ω)) m (X n ω)
  | 0, n, _ => hI n
  | m + 1, n, hm => by
    have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
    have e : n + (m + 1) = n + 1 + m := by ring
    rw [e] at hm
    have h1 := (value hS hk hC hm).1
    have h2 := good hS hk hC hG hI hm
    have hD := hC.dm n
    have hDc : NullMeasurableSet {ω | ¬ D n ω} P := hD.compl
    have e2 : ∀ᵐ ω ∂P.restrict {ω | ¬ D n ω},
        run k s ζ X D A Φ m (n + 1) ω = nextV S k s Φ m ((ζ ω, X n ω), h n ω) :=
      (ae_restrict_iff'₀ hDc).2 (hC.run_next Φ m n)
    have g1 := (given_lint (hC.gv n) (Λ := nextV S k s Φ m) (h1.restrict.congr e2)).1
    let q : (Z × St) × HField → Prop := fun z =>
        z.1.2.2.1.ready → ((S (k, z.1.2.2.1, z.2)).life = ⊤ →
          G z.1.1 (arcOf z.1.2 (S (k, z.1.2.2.1, z.2)).path)) ∧
        ((S (k, z.1.2.2.1, z.2)).life ≠ ⊤ → gd k s (Φ z.1.1) (G z.1.1) (I z.1.1) m
          (actS z.1.2 (S (k, z.1.2.2.1, z.2))))
    have e3 : ∀ᵐ ω ∂P.restrict {ω | ¬ D n ω}, q ((ζ ω, X n ω), h n ω) := by
      refine (ae_restrict_iff'₀ hDc).2 ?_
      filter_upwards [hC.act n, h2, hG (n + 1)] with ω h3 h4 h5 h6 h7
      obtain ⟨h8, h9⟩ := h3 h6 h7
      refine ⟨fun hl => ?_, fun hl => ?_⟩
      · obtain ⟨h10, h11⟩ := h8 hl
        have := h5 h10
        rwa [h11] at this
      · obtain ⟨h10, h11⟩ := h9 hl
        have := h4 h10
        rwa [h11] at this
    have g2 := given_ae (hC.gv n) (p := q) e3
    have g3 := (ae_restrict_iff'₀ hDc).1 (g1.and g2)
    filter_upwards [g3, hI n, hC.con n, h2, hG (n + 1)] with ω h3 h4 h5 h6 h7 h8
    obtain ⟨h9, h10⟩ := h3 h8
    refine ⟨h4 h8, fun hr => ⟨?_, ?_⟩, fun hr => ⟨fun he => ?_, fun he => ?_⟩⟩
    · simp only [nextV, hr, ite_true] at h9
      exact (lintegral_rdr hS hk hr (Λ := outS (Φ (ζ ω)) (val k s (Φ (ζ ω)) m) (X n ω)) h9).1
    · refine ae_rdr hS hk hr (p := fun a => (a.life = ⊤ → G (ζ ω) (arcOf (X n ω) a.path)) ∧
        (a.life ≠ ⊤ → gd k s (Φ (ζ ω)) (G (ζ ω)) (I (ζ ω)) m (actS (X n ω) a))) ?_
      filter_upwards [h10] with y hy using hy hr
    · obtain ⟨h11, h12⟩ := (h5 h8 hr).1 he
      have := h7 h11
      rwa [h12] at this
    · obtain ⟨h11, h12⟩ := (h5 h8 hr).2 he
      have := h6 h11
      rwa [h12] at this

end Chain

end IGBlueprint.Lib.N8_1Fin

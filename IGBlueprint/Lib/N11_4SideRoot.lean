import IGBlueprint.Lib.N11_4WalkRoot

/-!
# Node 11.4, the law of one side from its two walks (IG.tex `lem:stripfactor`, the walk side)

`side_of` : `SideStmt` follows from TWO named statements, not proved here.

* `FirstSideStmt`   the first walk of one side alone.  Its record has a reference law `B` which
                    reads the middle part only, its ends given the record have a kernel `Ld` with mass
                    between `1/M` and `M`, which depends little on far ends.
* `SecondSideStmt`  the second walk given the first.  The reference law `B` of its record reads the
                    middle part and the record of the first walk, NOT the ends of the first walk;
                    the law of its ends `Ld` may read everything.  Its mass is between `1/M` and `M`
                    on a set `U` which is charged by the true first walk.

Proved here: the two factorizations glue (the record of the second walk and the ends of the first
are exchanged by Tonelli), the typical records of a side, the mass bounds and the locality.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N11_4

/-! ### Two general facts -/

/-- A factorization of the law of `q = h c` and a factorization of a second variable given `q`,
whose reference law reads only the record part of `q`, give a factorization of both. -/
theorem glue_law {C α E β G : Type} [MeasurableSpace C] [MeasurableSpace α] [MeasurableSpace E]
    [MeasurableSpace β] [MeasurableSpace G] (ν : Measure C) [IsFiniteMeasure ν]
    (h : C → α × E) (hh : Measurable h) (B₁ : Measure α) [IsFiniteMeasure B₁]
    (L₁ : Kernel α E) [IsFiniteKernel L₁] (hlaw : ν.map h = B₁ ⊗ₘ L₁)
    (B₂ : Kernel α β) [IsFiniteKernel B₂] (L₂ : Kernel ((α × E) × β) G) [IsFiniteKernel L₂] :
    (ν ⊗ₘ ((B₂.comap Prod.fst measurable_fst) ⊗ₖ L₂).comap h hh).map
        (fun z => (((h z.1).1, z.2.1), ((h z.1).2, z.2.2))) =
      (B₁ ⊗ₘ B₂) ⊗ₘ ((L₁.comap Prod.fst measurable_fst) ⊗ₖ
        L₂.comap (fun z : (α × β) × E => ((z.1.1, z.2), z.1.2)) (by fun_prop)) := by
  ext S hS
  have hΦ : Measurable fun z : C × (β × G) => (((h z.1).1, z.2.1), ((h z.1).2, z.2.2)) := by
    fun_prop
  -- the integrand, jointly measurable
  have hg : Measurable fun z : (α × E) × β =>
      L₂ z (Prod.mk z ⁻¹' {w : ((α × E) × β) × G | ((w.1.1.1, w.1.2), (w.1.1.2, w.2)) ∈ S}) :=
    Kernel.measurable_kernel_prodMk_left
      (t := {w : ((α × E) × β) × G | ((w.1.1.1, w.1.2), (w.1.1.2, w.2)) ∈ S})
      (hS.preimage (by fun_prop))
  set Q := (B₂.comap Prod.fst measurable_fst : Kernel (α × E) β) ⊗ₖ L₂ with hQ
  have hF : Measurable fun q : α × E => Q q {w | ((q.1, w.1), (q.2, w.2)) ∈ S} :=
    Kernel.measurable_kernel_prodMk_left
      (t := {w : (α × E) × (β × G) | ((w.1.1, w.2.1), (w.1.2, w.2.2)) ∈ S})
      (hS.preimage (by fun_prop))
  have left : ((ν ⊗ₘ Q.comap h hh).map
      (fun z => (((h z.1).1, z.2.1), ((h z.1).2, z.2.2)))) S =
        ∫⁻ q, Q q {w | ((q.1, w.1), (q.2, w.2)) ∈ S} ∂(ν.map h) := by
    rw [Measure.map_apply hΦ hS, Measure.compProd_apply (hΦ hS), lintegral_map hF hh]
    rfl
  have FE : ∀ q : α × E, Q q {w | ((q.1, w.1), (q.2, w.2)) ∈ S} =
      ∫⁻ r, L₂ (q, r) {e | ((q.1, r), (q.2, e)) ∈ S} ∂(B₂ q.1) := by
    intro q
    have hm : MeasurableSet {w : β × G | ((q.1, w.1), (q.2, w.2)) ∈ S} :=
      hS.preimage (f := fun w : β × G => ((q.1, w.1), (q.2, w.2))) (by fun_prop)
    rw [hQ, Kernel.compProd_apply hm, Kernel.comap_apply]
    rfl
  rw [left, hlaw, Measure.lintegral_compProd hF, Measure.compProd_apply hS,
    Measure.lintegral_compProd (Kernel.measurable_kernel_prodMk_left hS)]
  refine lintegral_congr fun a => ?_
  have inner : ∀ b : β, ((L₁.comap Prod.fst measurable_fst : Kernel (α × β) E) ⊗ₖ
      L₂.comap (fun z : (α × β) × E => ((z.1.1, z.2), z.1.2)) (by fun_prop)) (a, b)
        (Prod.mk (a, b) ⁻¹' S) = ∫⁻ e, L₂ ((a, e), b) {g | ((a, b), (e, g)) ∈ S} ∂(L₁ a) := by
    intro b
    rw [Kernel.compProd_apply (measurable_prodMk_left hS), Kernel.comap_apply]
    rfl
  simp only [inner, FE]
  refine lintegral_lintegral_swap ?_
  exact (hg.comp (f := fun p : E × β => ((a, p.1), p.2)) (by fun_prop)).aemeasurable

theorem tv_ge {α : Type} [MeasurableSpace α] (μ ν : Measure α) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {S : Set α} (hS : MeasurableSet S) : |μ.real S - ν.real S| ≤ tv μ ν := by
  refine le_csSup ⟨μ.real univ + ν.real univ, ?_⟩ ⟨S, hS, rfl⟩
  rintro r ⟨B, _, rfl⟩
  have a1 : μ.real B ≤ μ.real univ := measureReal_mono (subset_univ B)
  have a2 : ν.real B ≤ ν.real univ := measureReal_mono (subset_univ B)
  have a3 : 0 ≤ μ.real B := measureReal_nonneg
  have a4 : 0 ≤ ν.real B := measureReal_nonneg
  show |μ.real B - ν.real B| ≤ _
  rw [abs_le]
  constructor <;> linarith

/-- Variation of two composed measures whose kernels are close on sets charged by the two laws. -/
theorem tv_compProd_le {α β : Type} [MeasurableSpace α] [MeasurableSpace β] (μ μ' : Measure α)
    [IsFiniteMeasure μ] [IsFiniteMeasure μ'] (κ κ' : Kernel α β) [IsFiniteKernel κ]
    [IsFiniteKernel κ'] {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 ≤ δ) (hμ : μ.real univ ≤ M)
    (hκ : ∀ e, (κ e).real univ ≤ M) (hκ' : ∀ e, (κ' e).real univ ≤ M) {G G' : Set α}
    (hG' : MeasurableSet G') (h : ∀ᵐ e ∂μ, e ∈ G) (h' : ∀ᵐ e ∂μ', e ∈ G')
    (close : ∀ e ∈ G, e ∈ G' → tv (κ e) (κ' e) ≤ δ) :
    tv (μ ⊗ₘ κ) (μ' ⊗ₘ κ') ≤ M * δ + 2 * M * tv μ μ' := by
  refine csSup_le ⟨_, ∅, MeasurableSet.empty, rfl⟩ ?_
  rintro r ⟨S, hS, rfl⟩
  have meas : ∀ (η : Kernel α β) [IsFiniteKernel η],
      Measurable fun e => (η e).real (Prod.mk e ⁻¹' S) := fun η _ =>
    (Kernel.measurable_kernel_prodMk_left hS).ennreal_toReal
  have val : ∀ (a : Measure α) (η : Kernel α β) [IsFiniteMeasure a] [IsFiniteKernel η],
      (a ⊗ₘ η).real S = ∫ e, (η e).real (Prod.mk e ⁻¹' S) ∂a := by
    intro a η _ _
    rw [measureReal_def, Measure.compProd_apply hS]
    exact (integral_toReal (Kernel.measurable_kernel_prodMk_left hS).aemeasurable
      (Eventually.of_forall fun e => measure_lt_top _ _)).symm
  have rng : ∀ (η : Kernel α β) [IsFiniteKernel η], (∀ e, (η e).real univ ≤ M) →
      ∀ e, 0 ≤ (η e).real (Prod.mk e ⁻¹' S) ∧ (η e).real (Prod.mk e ⁻¹' S) ≤ M :=
    fun η _ hη e => ⟨measureReal_nonneg, (measureReal_mono (subset_univ _)).trans (hη e)⟩
  have int : ∀ (a : Measure α) [IsFiniteMeasure a] (η : Kernel α β) [IsFiniteKernel η],
      (∀ e, (η e).real univ ≤ M) → Integrable (fun e => (η e).real (Prod.mk e ⁻¹' S)) a := by
    intro a _ η _ hη
    refine Integrable.of_bound (meas η).aestronglyMeasurable M (Eventually.of_forall fun e => ?_)
    rw [Real.norm_of_nonneg (rng η hη e).1]
    exact (rng η hη e).2
  have bad : μ.real G'ᶜ ≤ tv μ μ' := by
    have h0 : μ'.real G'ᶜ = 0 := by
      have : μ' G'ᶜ = 0 := h'
      rw [measureReal_def, this]
      rfl
    have := tv_ge μ μ' hG'.compl
    rw [h0, sub_zero] at this
    exact (le_abs_self _).trans this
  have first : |(∫ e, (κ e).real (Prod.mk e ⁻¹' S) ∂μ) - ∫ e, (κ' e).real (Prod.mk e ⁻¹' S) ∂μ|
      ≤ M * δ + M * tv μ μ' := by
    rw [← integral_sub (int μ κ hκ) (int μ κ' hκ'), ← Real.norm_eq_abs]
    have i1 : Integrable (G'ᶜ.indicator fun _ => M) μ := (integrable_const M).indicator hG'.compl
    have i2 : Integrable (fun e => δ + G'ᶜ.indicator (fun _ => M) e) μ :=
      (integrable_const δ).add i1
    refine (norm_integral_le_of_norm_le i2 ?_).trans ?_
    · filter_upwards [h] with e he
      have a := rng κ hκ e
      have b := rng κ' hκ' e
      rw [Real.norm_eq_abs]
      by_cases hg : e ∈ G'
      · rw [indicator_of_notMem (by simpa using hg), add_zero]
        exact (tv_ge (κ e) (κ' e) (measurable_prodMk_left hS)).trans (close e he hg)
      · rw [indicator_of_mem (by simpa using hg), abs_le]
        constructor <;> linarith [a.1, a.2, b.1, b.2]
    · rw [integral_add (integrable_const δ) i1, integral_const, integral_indicator hG'.compl,
        setIntegral_const, smul_eq_mul, smul_eq_mul, mul_comm (μ.real G'ᶜ)]
      exact add_le_add (mul_le_mul_of_nonneg_right hμ hδ) (mul_le_mul_of_nonneg_left bad hM)
  have second := abs_integral_sub_le (μ := μ) (ν := μ') (meas κ') hM (fun e => (rng κ' hκ' e).1)
    fun e => (rng κ' hκ' e).2
  show |(μ ⊗ₘ κ).real S - (μ' ⊗ₘ κ').real S| ≤ _
  rw [val μ κ, val μ' κ']
  calc _ ≤ |(∫ e, (κ e).real (Prod.mk e ⁻¹' S) ∂μ) - ∫ e, (κ' e).real (Prod.mk e ⁻¹' S) ∂μ|
        + |(∫ e, (κ' e).real (Prod.mk e ⁻¹' S) ∂μ) - ∫ e, (κ' e).real (Prod.mk e ⁻¹' S) ∂μ'| :=
        abs_sub_le _ _ _
    _ ≤ (M * δ + M * tv μ μ') + M * tv μ μ' := add_le_add first second
    _ = M * δ + 2 * M * tv μ μ' := by ring

/-! ### The two walks of one side -/

variable {A : Scheme}

/-- The part of `SideTest` which reads the first walk only. -/
def FirstTest (C : Copy A) (p : Profile) (L D : ℝ) (s : Side) : Set Curve :=
  {c | c.Simple ∧ halfChord c ∧ ∀ e : End, e.wallValue (p.wall s) ≤ 0 →
    let a := e.outward c
    let Z := e.near (C.shieldHeight L D e - 40 * L)
    a.trace ∩ Z ⊆ closure s.physicalRay ∧
      ∃ d, d.Prefix a ∧ d.trace ⊆ closure s.physicalRay ∧ Disjoint (a.after d).trace Z}

theorem sideTest_first {C : Copy A} {p : Profile} {L D : ℝ} {s : Side} {y : WalkPair}
    (h : y ∈ SideTest C p L D s) : y.1 ∈ FirstTest C p L D s :=
  ⟨(h.1 true).1, (h.1 true).2, fun e he => (h.2.1 e).2.1 he⟩

/-- The record and the ends of the first walk, `y.1`. -/
def read₁ (g : PairOfCuts) (c : Curve) : Curve × Ends :=
  (N14_1.centralRecordRead g c, fun e => N14_1.cutToRead e (g e) c)

/-- The record and the ends of the second walk, which is stored from the target. -/
def read₂ (g : PairOfCuts) (c : Curve) : Curve × Ends :=
  ((N14_1.centralRecordRead g c.rev).rev, fun e => N14_1.cutToRead e (g e) c.rev)

theorem measurable_read₁ (g : PairOfCuts) (hg : ∀ e, IsClosed (g e)) : Measurable (read₁ g) :=
  (N14_1.measurable_centralRecordRead g hg).prodMk
    (measurable_pi_iff.2 fun e => N14_1.measurable_cutToRead e (hg e))

theorem measurable_read₂ (g : PairOfCuts) (hg : ∀ e, IsClosed (g e)) : Measurable (read₂ g) := by
  have h := (measurable_read₁ g hg).comp measurable_curveRev
  exact (measurable_curveRev.comp h.fst).prodMk h.snd

/-- The ends of the two walks of one side. -/
def pairEnds : Ends × Ends ≃ᵐ (Bool → Ends) where
  toFun p := fun i => bif i then p.1 else p.2
  invFun a := (a true, a false)
  left_inv p := rfl
  right_inv a := by funext i; cases i <;> rfl
  measurable_toFun := by
    refine measurable_pi_iff.2 fun i => ?_
    cases i
    · exact measurable_snd
    · exact measurable_fst
  measurable_invFun := (measurable_pi_apply _).prodMk (measurable_pi_apply _)

/-- The law of the first walk, restricted to its test. -/
def firstLaw (C : Copy A) (p : Profile) (k L D : ℝ) (s : Side) (x : Curve) : Measure Curve :=
  ((p.sideKernel k s x).map Prod.fst).restrict (FirstTest C p L D s)

instance (C : Copy A) (p : Profile) (k L D : ℝ) (s : Side) (x : Curve)
    [IsFiniteMeasure (p.sideKernel k s x)] : IsFiniteMeasure (firstLaw C p k L D s x) := by
  unfold firstLaw
  infer_instance

structure FirstData where
  B : Kernel Curve Curve
  Ld : Kernel ((Curve × Ends) × Curve) Ends
  T : Curve → Ends → Set Curve
  finB : IsFiniteKernel B
  finL : IsFiniteKernel Ld

attribute [instance] FirstData.finB FirstData.finL

structure SecondData where
  B : Kernel (Curve × Curve) Curve
  Ld : Kernel (((Curve × Ends) × (Curve × Ends)) × Curve) Ends
  U : Curve → Ends → Set ((Curve × Ends) × Curve)
  finB : IsFiniteKernel B
  finL : IsFiniteKernel Ld

attribute [instance] SecondData.finB SecondData.finL

/-- The ends of the second walk and its record, given the record and the ends of the first. -/
def SecondData.step (G : SecondData) (X : Curve) (a : Ends) : Kernel (Curve × Ends) (Curve × Ends) :=
  (G.B.comap (fun q : Curve × Ends => (X, q.1)) (by fun_prop)) ⊗ₖ
    (G.Ld.comap (fun z : (Curve × Ends) × Curve => (((X, a), z.1), z.2)) (by fun_prop))

instance (G : SecondData) (X : Curve) (a : Ends) : IsFiniteKernel (G.step X a) := by
  unfold SecondData.step
  infer_instance

/-- The law of the first walk of one side. -/
structure FirstFactor (C : Copy A) (p : Profile) (k L D M : ℝ) (s : Side) (G : FirstData) :
    Prop where
  law : ∀ x ∈ C.mTest L D false false,
    (firstLaw C p k L D s x).map (read₁ (C.wCut p L D s true)) =
      G.B (C.middle L D false x) ⊗ₘ G.Ld.comap
        (fun r => ((C.middle L D false x, C.missing L D false x), r)) (by fun_prop)
  typ_meas : ∀ x ∈ C.mTest L D false false,
    MeasurableSet (G.T (C.middle L D false x) (C.missing L D false x))
  typ : ∀ x ∈ C.mTest L D false false, ∀ᵐ r ∂G.B (C.middle L D false x),
    r ∈ G.T (C.middle L D false x) (C.missing L D false x)
  mass : ∀ x ∈ C.mTest L D false false,
    ∀ r ∈ G.T (C.middle L D false x) (C.missing L D false x),
      let μ := G.Ld ((C.middle L D false x, C.missing L D false x), r)
      μ.real univ ≤ M ∧ (x ∈ C.mTest L D false true → 1/M ≤ μ.real univ)

/-- The law of the second walk of one side given the first. -/
structure SecondFactor (C : Copy A) (p : Profile) (k L D M : ℝ) (s : Side) (G : SecondData) :
    Prop where
  -- `hm` holds for every admissible scheme (`wCut_closed`, `measurable_read₁`)
  law : ∀ x ∈ C.mTest L D false false, ∀ hm : Measurable (read₁ (C.wCut p L D s true)),
    ((p.sideKernel k s x).restrict (SideTest C p L D s)).map
        (fun y => (y.1, read₂ (C.wCut p L D s false) y.2)) =
      firstLaw C p k L D s x ⊗ₘ
        (G.step (C.middle L D false x) (C.missing L D false x)).comap (read₁ (C.wCut p L D s true)) hm
  typ_meas : ∀ x ∈ C.mTest L D false false,
    MeasurableSet (G.U (C.middle L D false x) (C.missing L D false x))
  typ : ∀ x ∈ C.mTest L D false false,
    ∀ᵐ q ∂(firstLaw C p k L D s x).map (read₁ (C.wCut p L D s true)),
      ∀ᵐ r ∂G.B (C.middle L D false x, q.1),
        (q, r) ∈ G.U (C.middle L D false x) (C.missing L D false x)
  bound : ∀ x ∈ C.mTest L D false false, ∀ q r,
    (G.Ld (((C.middle L D false x, C.missing L D false x), q), r)).real univ ≤ M
  mass : ∀ x ∈ C.mTest L D false false,
    ∀ z ∈ G.U (C.middle L D false x) (C.missing L D false x), x ∈ C.mTest L D false true →
      1/M ≤ (G.Ld (((C.middle L D false x, C.missing L D false x), z.1), z.2)).real univ

/-- The first walk of one side. -/
def FirstSideStmt : Prop :=
  N11_1W → N11_3W →
  ∀ (k : ℝ), ordinary k → ∀ (p : Profile), p.valid → p.one = none →
    ∀ᶠ L : ℝ in atTop, ∀ A : Scheme, Admissible p L A →
      ∃ (M D₀ : ℝ) (G : Copy A → ℝ → Side → FirstData), 1 ≤ M ∧ 40*L < D₀ ∧
        (∀ C : Copy A, C.compatible → ∀ D : ℝ, D₀ ≤ D → p.clearEnds (D-40*L) →
          ∀ s, FirstFactor C p k L D M s (G C D s)) ∧
        ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop, ∀ C : Copy A, C.compatible →
          ∀ D : ℝ, D₀ ≤ D → p.clearEnds (D-2*R) →
          ∀ x ∈ C.mTest L D false false, ∀ z t : Output, ∀ s,
            (WalkSide s z.1).1 ∈ (G C D s).T (C.middle L D false x) (C.missing L D false x) →
            (WalkSide s t.1).1 ∈ (G C D s).T (C.middle L D false x) (C.missing L D false x) →
            C.matchEnds p L D R z t →
            tv ((G C D s).Ld ((C.middle L D false x, C.missing L D false x), (WalkSide s z.1).1))
              ((G C D s).Ld ((C.middle L D false x, C.missing L D false x), (WalkSide s t.1).1)) < ε

/-- The second walk of one side given the first. -/
def SecondSideStmt : Prop :=
  N11_1W → N11_3W →
  ∀ (k : ℝ), ordinary k → ∀ (p : Profile), p.valid → p.one = none →
    ∀ᶠ L : ℝ in atTop, ∀ A : Scheme, Admissible p L A →
      ∃ (M D₀ : ℝ) (G : Copy A → ℝ → Side → SecondData), 1 ≤ M ∧ 40*L < D₀ ∧
        (∀ C : Copy A, C.compatible → ∀ D : ℝ, D₀ ≤ D → p.clearEnds (D-40*L) →
          ∀ s, SecondFactor C p k L D M s (G C D s)) ∧
        ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop, ∀ C : Copy A, C.compatible →
          ∀ D : ℝ, D₀ ≤ D → p.clearEnds (D-2*R) →
          ∀ x ∈ C.mTest L D false false, ∀ z t : Output, ∀ s, ∀ e : Ends,
            let X := C.middle L D false x
            let a := C.missing L D false x
            let y := WalkSide s z.1
            let w := WalkSide s t.1
            ((y.1, e), y.2) ∈ (G C D s).U X a → ((w.1, e), w.2) ∈ (G C D s).U X a →
            C.matchEnds p L D R z t →
            tv ((G C D s).Ld (((X, a), (y.1, e)), y.2)) ((G C D s).Ld (((X, a), (w.1, e)), w.2)) < ε

/-! ### The two walks together -/

/-- The data of a side built from those of its two walks. -/
def sideData (G₁ : FirstData) (G₂ : SecondData) : SideData where
  B := G₁.B ⊗ₖ G₂.B
  Ld := ((G₁.Ld.comap (fun p : (Curve × Ends) × WalkPair => (p.1, p.2.1)) (by fun_prop)) ⊗ₖ
    (G₂.Ld.comap (fun z : ((Curve × Ends) × WalkPair) × Ends =>
      ((z.1.1, (z.1.2.1, z.2)), z.1.2.2)) (by fun_prop))).map pairEnds
  T X a := {S | S.1 ∈ G₁.T X a ∧ ∀ᵐ e ∂G₁.Ld ((X, a), S.1), ((S.1, e), S.2) ∈ G₂.U X a}
  finB := inferInstance
  finL := Kernel.IsFiniteKernel.map _ _

/-- The kernel of the ends of the second walk, as a function of the ends of the first. -/
def secondAt (G : SecondData) (X : Curve) (a : Ends) (S : WalkPair) : Kernel Ends Ends :=
  G.Ld.comap (fun e : Ends => (((X, a), (S.1, e)), S.2)) (by fun_prop)

instance (G : SecondData) (X : Curve) (a : Ends) (S : WalkPair) :
    IsFiniteKernel (secondAt G X a S) := by
  unfold secondAt
  infer_instance

theorem sideData_Ld (G₁ : FirstData) (G₂ : SecondData) (X : Curve) (a : Ends) (S : WalkPair) :
    (sideData G₁ G₂).Ld ((X, a), S) =
      (G₁.Ld ((X, a), S.1) ⊗ₘ secondAt G₂ X a S).map pairEnds := by
  show (Kernel.map _ pairEnds) ((X, a), S) = _
  rw [Kernel.map_apply _ pairEnds.measurable]
  congr 1
  ext V hV
  rw [Kernel.compProd_apply hV, Measure.compProd_apply hV]
  rfl

theorem sideData_typ_meas (G₁ : FirstData) (G₂ : SecondData) (X : Curve) (a : Ends)
    (h₁ : MeasurableSet (G₁.T X a)) (h₂ : MeasurableSet (G₂.U X a)) :
    MeasurableSet ((sideData G₁ G₂).T X a) := by
  refine (h₁.preimage measurable_fst).inter ?_
  have m : MeasurableSet {w : WalkPair × Ends | ((w.1.1, w.2), w.1.2) ∈ G₂.U X a}ᶜ :=
    (h₂.preimage (f := fun w : WalkPair × Ends => ((w.1.1, w.2), w.1.2)) (by fun_prop)).compl
  have h := Kernel.measurable_kernel_prodMk_left
    (κ := G₁.Ld.comap (fun S : WalkPair => ((X, a), S.1)) (by fun_prop)) m
  exact h (measurableSet_singleton 0)

theorem side_factor {C : Copy A} {p : Profile} {k L D M₁ M₂ : ℝ} {s : Side} {G₁ : FirstData}
    {G₂ : SecondData} (hA : ∀ e, (A e).valid p e L) (_ : 1 ≤ M₁) (h2 : 1 ≤ M₂)
    (fin : ∀ x ∈ C.mTest L D false false, IsFiniteMeasure (p.sideKernel k s x))
    (f : FirstFactor C p k L D M₁ s G₁) (g : SecondFactor C p k L D M₂ s G₂) :
    SideFactor C p k L D (M₁ * M₂) s (sideData G₁ G₂) := by
  have c1 : ∀ e, IsClosed (C.wCut p L D s true e) := wCut_closed hA C s true
  have c2 : ∀ e, IsClosed (C.wCut p L D s false e) := wCut_closed hA C s false
  have m1 := measurable_read₁ _ c1
  have m2 := measurable_read₂ _ c2
  refine ⟨fun x hx => ?_, fun x hx => sideData_typ_meas _ _ _ _ (f.typ_meas x hx) (g.typ_meas x hx),
    fun x hx => ?_, fun x hx S hS => ?_⟩
  · have := fin x hx
    set X := C.middle L D false x with hX
    set a := C.missing L D false x with ha
    set L₂ : Kernel ((Curve × Ends) × Curve) Ends :=
      G₂.Ld.comap (fun z : (Curve × Ends) × Curve => (((X, a), z.1), z.2)) (by fun_prop) with hL₂
    set B₂ : Kernel Curve Curve := G₂.B.comap (fun r => (X, r)) (by fun_prop) with hB₂
    set Ψ : WalkPair → Curve × (Curve × Ends) :=
      fun y => (y.1, read₂ (C.wCut p L D s false) y.2) with hΨ
    set Φ : Curve × (Curve × Ends) → WalkPair × (Ends × Ends) := fun z =>
      (((read₁ (C.wCut p L D s true) z.1).1, z.2.1), ((read₁ (C.wCut p L D s true) z.1).2, z.2.2))
      with hΦ
    have mΨ : Measurable Ψ := measurable_fst.prodMk (m2.comp measurable_snd)
    have mΦ : Measurable Φ := ((m1.comp measurable_fst).fst.prodMk measurable_snd.fst).prodMk
      ((m1.comp measurable_fst).snd.prodMk measurable_snd.snd)
    have mp : Measurable (Prod.map (id : WalkPair → WalkPair) pairEnds) :=
      measurable_id.prodMap pairEnds.measurable
    have hS : MeasurableSet {y : WalkPair | (sideArc y true).Simple ∧ (sideArc y false).Simple} :=
      (N4_5I.measurableSet_simple.preimage (measurable_sideArc true)).inter
        (N4_5I.measurableSet_simple.preimage (measurable_sideArc false))
    have hsub : SideTest C p L D s ⊆ {y | (sideArc y true).Simple ∧ (sideArc y false).Simple} :=
      fun y hy => ⟨(hy.1 true).1, (hy.1 false).1⟩
    have ae : sideRec C p L D s =ᵐ[(p.sideKernel k s x).restrict (SideTest C p L D s)]
        Prod.map id pairEnds ∘ Φ ∘ Ψ := by
      refine ae_mono (Measure.restrict_mono hsub le_rfl) (ae_restrict_of_forall_mem hS fun y hy => ?_)
      have h1 : y.1.Simple := hy.1
      have h2 : y.2.rev.Simple := hy.2
      refine Prod.ext (Prod.ext ?_ (congrArg Curve.rev ?_)) (funext fun i => funext fun e => ?_)
      · exact (N14_1.centralRecordRead_eq _ h1).symm
      · exact (N14_1.centralRecordRead_eq _ h2).symm
      · cases i
        · exact (N14_1.cutToRead_eq e _ h2).symm
        · exact (N14_1.cutToRead_eq e _ h1).symm
    have law2 : ((p.sideKernel k s x).restrict (SideTest C p L D s)).map Ψ =
        firstLaw C p k L D s x ⊗ₘ ((B₂.comap Prod.fst measurable_fst) ⊗ₖ L₂).comap
          (read₁ (C.wCut p L D s true)) m1 := g.law x hx m1
    have law1 : (firstLaw C p k L D s x).map (read₁ (C.wCut p L D s true)) =
        G₁.B X ⊗ₘ G₁.Ld.comap (fun r => ((X, a), r)) (by fun_prop) := f.law x hx
    rw [Measure.map_congr ae, ← Measure.map_map mp (mΦ.comp mΨ), ← Measure.map_map mΦ mΨ, law2,
      glue_law _ _ m1 _ _ law1, ← Measure.compProd_map pairEnds.measurable]
    have eB : (sideData G₁ G₂).B X = G₁.B X ⊗ₘ B₂ := by
      ext V hV
      show (G₁.B ⊗ₖ G₂.B) X V = _
      rw [Kernel.compProd_apply hV, Measure.compProd_apply hV]
      rfl
    rw [eB]
    congr 1
    ext1 S
    show _ = (sideData G₁ G₂).Ld ((X, a), S)
    rw [sideData_Ld, Kernel.map_apply _ pairEnds.measurable]
    congr 1
    ext V hV
    rw [Kernel.compProd_apply hV, Measure.compProd_apply hV]
    rfl
  · set X := C.middle L D false x with hX
    set a := C.missing L D false x with ha
    have eB : (sideData G₁ G₂).B X =
        G₁.B X ⊗ₘ G₂.B.comap (fun r => (X, r)) (by fun_prop) := by
      ext V hV
      show (G₁.B ⊗ₖ G₂.B) X V = _
      rw [Kernel.compProd_apply hV, Measure.compProd_apply hV]
      rfl
    have hT := sideData_typ_meas G₁ G₂ X a (f.typ_meas x hx) (g.typ_meas x hx)
    rw [eB]
    refine (Measure.ae_compProd_iff hT).2 ?_
    have q := g.typ x hx
    rw [f.law x hx] at q
    have q' := Measure.ae_ae_of_ae_compProd q
    filter_upwards [f.typ x hx, q'] with r hr hq
    have m : MeasurableSet {w : Ends × Curve | ((r, w.1), w.2) ∈ G₂.U X a} :=
      (g.typ_meas x hx).preimage (f := fun w : Ends × Curve => ((r, w.1), w.2)) (by fun_prop)
    have sw := (Measure.ae_ae_comm (μ := G₁.Ld ((X, a), r)) (ν := G₂.B (X, r))
      (p := fun e r₂ => ((r, e), r₂) ∈ G₂.U X a) m).1 hq
    filter_upwards [sw] with r₂ h₂
    exact ⟨hr, h₂⟩
  · intro μ
    set X := C.middle L D false x with hX
    set a := C.missing L D false x with ha
    have hμ : μ = (G₁.Ld ((X, a), S.1) ⊗ₘ secondAt G₂ X a S).map pairEnds :=
      sideData_Ld G₁ G₂ X a S
    have f1 := f.mass x hx S.1 hS.1
    have val : μ.real univ = ∫ e, (secondAt G₂ X a S e).real univ ∂G₁.Ld ((X, a), S.1) := by
      rw [hμ, measureReal_def, Measure.map_apply pairEnds.measurable MeasurableSet.univ,
        preimage_univ, Measure.compProd_apply MeasurableSet.univ]
      simp only [preimage_univ]
      exact (integral_toReal (Kernel.measurable_coe _ MeasurableSet.univ).aemeasurable
        (Eventually.of_forall fun e => measure_lt_top _ _)).symm
    have int : Integrable (fun e => (secondAt G₂ X a S e).real univ) (G₁.Ld ((X, a), S.1)) := by
      refine Integrable.of_bound
        (Kernel.measurable_coe _ MeasurableSet.univ).ennreal_toReal.aestronglyMeasurable M₂
        (Eventually.of_forall fun e => ?_)
      rw [Real.norm_of_nonneg measureReal_nonneg]
      exact g.bound x hx _ _
    have n0 : 0 ≤ (G₁.Ld ((X, a), S.1)).real univ := measureReal_nonneg
    refine ⟨?_, fun hx' => ?_⟩
    · rw [val]
      refine (integral_mono int (integrable_const M₂) fun e => g.bound x hx _ _).trans ?_
      rw [integral_const, smul_eq_mul]
      exact mul_le_mul_of_nonneg_right f1.1 (by linarith)
    · rw [val]
      have low : ∫ _ : Ends, 1/M₂ ∂G₁.Ld ((X, a), S.1) ≤
          ∫ e, (secondAt G₂ X a S e).real univ ∂G₁.Ld ((X, a), S.1) := by
        refine integral_mono_ae (integrable_const _) int ?_
        filter_upwards [hS.2] with e he
        exact g.mass x hx _ he hx'
      refine le_trans ?_ low
      rw [integral_const, smul_eq_mul, ← one_div_mul_one_div]
      exact mul_le_mul_of_nonneg_right (f1.2 hx') (by positivity)

/-- The law of one side from the laws of its two walks. -/
theorem side_of (hfirst : FirstSideStmt) (hsecond : SecondSideStmt) : SideStmt := by
  intro h1 h3 k hk p hp hone
  filter_upwards [hfirst h1 h3 k hk p hp hone, hsecond h1 h3 k hk p hp hone,
    eventually_gt_atTop (0 : ℝ)] with L hF hS hL0 A hA
  obtain ⟨M₁, D₁, G₁, hM₁, hD₁, f, floc⟩ := hF A hA
  obtain ⟨M₂, D₂, G₂, hM₂, -, g, gloc⟩ := hS A hA
  set M := M₁ * M₂ with hM
  have M0 : 0 < M := mul_pos (by linarith) (by linarith)
  have hM1 : M₁ ≤ M := le_mul_of_one_le_right (by linarith) hM₂
  have hM2 : M₂ ≤ M := le_mul_of_one_le_left (by linarith) hM₁
  refine ⟨M, max D₁ D₂, fun C D s => sideData (G₁ C D s) (G₂ C D s),
    le_trans hM₁ hM1, lt_of_lt_of_le hD₁ (le_max_left _ _), ?_, ?_⟩
  · intro C hC D hD hc s
    have fin : ∀ x ∈ C.mTest L D false false, IsFiniteMeasure (p.sideKernel k s x) := by
      intro x hx
      have h73 := N7_3.n7_3_strict k s (p.wall s) hk (hp.1 s)
      dsimp only at h73
      have e : p.sideKernel k s x = bufferedWalks k s (p.wall s) x := ite_eq_left (Or.inl hone)
      have := (h73.2.2.2.2.2 x hx.1).1
      rw [e]
      infer_instance
    exact side_factor hA.1 hM₁ hM₂ fin (f C hC D ((le_max_left _ _).trans hD) hc s)
      (g C hC D ((le_max_right _ _).trans hD) hc s)
  · intro ε hε
    set δ := ε / (4 * M) with hδ
    have δ0 : 0 < δ := div_pos hε (by positivity)
    filter_upwards [floc δ δ0, gloc δ δ0, eventually_ge_atTop (20 * L)] with R hf hg hR
      C hC D hD hc x hx z t s hz ht hm
    have hc' : p.clearEnds (D - 40 * L) := by
      refine ⟨by linarith [hc.1], fun s' i => lt_of_lt_of_le (hc.2 s' i) (by linarith)⟩
    have ff := f C hC D ((le_max_left _ _).trans hD) hc' s
    have gg := g C hC D ((le_max_right _ _).trans hD) hc' s
    set X := C.middle L D false x with hX
    set a := C.missing L D false x with ha
    set y := WalkSide s z.1 with hy
    set w := WalkSide s t.1 with hw
    rw [sideData_Ld, sideData_Ld]
    refine lt_of_le_of_lt (tv_map_le pairEnds _ _) ?_
    have m : MeasurableSet {e : Ends | ((w.1, e), w.2) ∈ (G₂ C D s).U X a} :=
      (gg.typ_meas x hx).preimage (f := fun e : Ends => ((w.1, e), w.2)) (by fun_prop)
    have bound := tv_compProd_le ((G₁ C D s).Ld ((X, a), y.1)) ((G₁ C D s).Ld ((X, a), w.1))
      (secondAt (G₂ C D s) X a y) (secondAt (G₂ C D s) X a w) M0.le δ0.le
      ((ff.mass x hx _ hz.1).1.trans hM1) (fun e => (gg.bound x hx _ _).trans hM2)
      (fun e => (gg.bound x hx _ _).trans hM2) m hz.2 ht.2 fun e he he' =>
        (hg C hC D ((le_max_right _ _).trans hD) hc x hx z t s e he he' hm).le
    have small : tv ((G₁ C D s).Ld ((X, a), y.1)) ((G₁ C D s).Ld ((X, a), w.1)) < δ :=
      hf C hC D ((le_max_left _ _).trans hD) hc x hx z t s hz.1 ht.1 hm
    have key : M * δ + 2 * M * δ < ε := by
      have : M * δ = ε / 4 := by
        rw [hδ]
        field_simp
      nlinarith
    exact lt_of_le_of_lt (bound.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left small.le (by positivity)))) key

end IGBlueprint.Lib.N11_4

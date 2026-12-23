import IGBlueprint.StripFactor

/-! Node 11.4: the composition step. The forward step draws the walks from `x` and then redraws
between the shields of the walks. A factorization of each of the two draws gives the factorization
`B_X(dS) B_S(dY) L(db,dc)` of the whole step, with `L(db,dc) = L₁(db) L₂(dc)`, its mass bounds and
its locality. Nothing about the labels enters here. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N11_4

open IGBlueprint

/-- Bounded tests differ by at most the bound times the total variation distance. -/
theorem abs_integral_sub_le {α : Type} [MeasurableSpace α] {μ ν : Measure α}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {g : α → ℝ} (hg : Measurable g) {M : ℝ} (hM : 0 ≤ M)
    (h0 : ∀ x, 0 ≤ g x) (h1 : ∀ x, g x ≤ M) :
    |∫ x, g x ∂μ - ∫ x, g x ∂ν| ≤ M * tv μ ν := by
  have htv : ∀ A, MeasurableSet A → |μ.real A - ν.real A| ≤ tv μ ν := by
    intro A hA
    refine le_csSup ⟨μ.real univ + ν.real univ, ?_⟩ ⟨A, hA, rfl⟩
    rintro r ⟨B, _, rfl⟩
    have a1 : μ.real B ≤ μ.real univ := measureReal_mono (subset_univ B)
    have a2 : ν.real B ≤ ν.real univ := measureReal_mono (subset_univ B)
    have a3 : 0 ≤ μ.real B := measureReal_nonneg
    have a4 : 0 ≤ ν.real B := measureReal_nonneg
    show |μ.real B - ν.real B| ≤ _
    rw [abs_le]
    constructor <;> linarith
  have hint : ∀ (m : Measure α) [IsFiniteMeasure m], Integrable g m := fun m _ =>
    Integrable.of_bound hg.aestronglyMeasurable M
      (Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (h0 x)]; exact h1 x)
  have layer : ∀ (m : Measure α) [IsFiniteMeasure m],
      ∫ x, g x ∂m = ∫ t in Ioc 0 M, m.real {x | t ≤ g x} := fun m _ =>
    (hint m).integral_eq_integral_Ioc_meas_le (Eventually.of_forall h0) (Eventually.of_forall h1)
  have hi : ∀ (m : Measure α) [IsFiniteMeasure m],
      IntegrableOn (fun t => m.real {x | t ≤ g x}) (Ioc 0 M) := by
    intro m _
    have hanti : Antitone fun t => m.real {x | t ≤ g x} := fun s t hst =>
      measureReal_mono fun x (hx : t ≤ g x) => hst.trans hx
    exact (hanti.antitoneOn (Icc 0 M)).integrableOn_isCompact isCompact_Icc
      |>.mono_set Ioc_subset_Icc_self
  rw [layer μ, layer ν, ← integral_sub (hi μ) (hi ν)]
  have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioc 0 M) (C := tv μ ν)
    (f := fun t => μ.real {x | t ≤ g x} - ν.real {x | t ≤ g x}) measure_Ioc_lt_top
    (fun t _ => htv _ (measurableSet_le measurable_const hg))
  rw [Real.norm_eq_abs, Real.volume_real_Ioc_of_le hM, sub_zero, mul_comm] at this
  exact this

/-- The reference kernels and the densities of one compatible copy at one height. `L1` is the law
of the missing ends of the walks, `L2` that of the missing ends of the redrawn curve. -/
structure Data where
  B1 : Kernel Curve Walks
  B2 : Kernel Walks Curve
  L1 : Kernel ((Curve × Ends) × Walks) WalkEnds
  L2 : Kernel ((Walks × WalkEnds) × Curve) Ends
  T1 : Curve → Ends → Set Walks
  T2 : Set ((Walks × WalkEnds) × Curve)
  finB1 : IsFiniteKernel B1
  finB2 : IsFiniteKernel B2
  finL1 : IsFiniteKernel L1
  finL2 : IsFiniteKernel L2

attribute [instance] Data.finB1 Data.finB2 Data.finL1 Data.finL2

variable {A : Scheme}

def recEnds (C : Copy A) (p : Profile) (L D : ℝ) (w : Walks) : Walks × WalkEnds :=
  (w.record (C.wCut p L D), w.ends (C.wCut p L D))

def midEnds (C : Copy A) (L D : ℝ) (y : Curve) : Curve × Ends :=
  (C.middle L D true y, C.missing L D true y)

/-- The walk step: `K_x` on the shield label is `B_X(dS) L₁(db)`. -/
structure WalkFactor (C : Copy A) (p : Profile) (k L D M : ℝ) (G : Data) : Prop where
  finK : ∀ x ∈ C.mTest L D false false, IsFiniteMeasure (p.K k x)
  redraw_meas : ∀ x ∈ C.mTest L D false false, ∃ κ : Kernel Walks Curve, IsFiniteKernel κ ∧
    (fun w => p.redraw k (shields w)) =ᵐ[p.K k x] κ
  obs_meas : ∀ x ∈ C.mTest L D false false, AEMeasurable (C.observe p L D)
    ((p.forward k x).restrict (C.wTest p L D ×ˢ C.mTest L D true false))
  rec_meas : ∀ x ∈ C.mTest L D false false,
    AEMeasurable (recEnds C p L D) ((p.K k x).restrict (C.wTest p L D))
  law : ∀ x ∈ C.mTest L D false false,
    ((p.K k x).restrict (C.wTest p L D)).map (recEnds C p L D) =
      G.B1 (C.middle L D false x) ⊗ₘ G.L1.comap
        (fun S => ((C.middle L D false x, C.missing L D false x), S)) (by fun_prop)
  typ_meas : ∀ x ∈ C.mTest L D false false,
    MeasurableSet (G.T1 (C.middle L D false x) (C.missing L D false x))
  typ : ∀ x ∈ C.mTest L D false false, ∀ᵐ S ∂G.B1 (C.middle L D false x),
    S ∈ G.T1 (C.middle L D false x) (C.missing L D false x)
  good : ∀ x ∈ C.mTest L D false false,
    ∀ S ∈ G.T1 (C.middle L D false x) (C.missing L D false x),
      let μ := G.L1 ((C.middle L D false x, C.missing L D false x), S)
      μ.real univ ≤ M ∧ (x ∈ C.mTest L D false true → 1/M ≤ μ.real univ) ∧
      ∀ᵐ b ∂μ, recEnds C p L D (restoreWalks S b) = (S, b) ∧ restoreWalks S b ∈ C.wTest p L D

/-- The redraw step: between the shields of `w`, the redrawn curve on the middle label is
`B_S(dY) L₂(dc)`. The reference `B_S` does not see the missing ends of the walks. -/
structure RedrawFactor (C : Copy A) (p : Profile) (k L D M : ℝ) (G : Data) : Prop where
  law : ∀ w ∈ C.wTest p L D,
    AEMeasurable (midEnds C L D) ((p.redraw k (shields w)).restrict (C.mTest L D true false)) ∧
    ((p.redraw k (shields w)).restrict (C.mTest L D true false)).map (midEnds C L D) =
      G.B2 (recEnds C p L D w).1 ⊗ₘ G.L2.comap (fun Y => (recEnds C p L D w, Y))
        (by fun_prop) ∧
    ∀ᵐ Y ∂G.B2 (recEnds C p L D w).1, (recEnds C p L D w, Y) ∈ G.T2
  meas : MeasurableSet G.T2
  bound : ∀ t ∈ G.T2, (G.L2 t).real univ ≤ M ∧ 1/M ≤ (G.L2 t).real univ

/-- Locality of each of the two densities. -/
structure Local (C : Copy A) (p : Profile) (L D R ε : ℝ) (G : Data) : Prop where
  walk : ∀ x ∈ C.mTest L D false false, ∀ z t : Output,
    z.1 ∈ G.T1 (C.middle L D false x) (C.missing L D false x) →
    t.1 ∈ G.T1 (C.middle L D false x) (C.missing L D false x) → C.matchEnds p L D R z t →
    tv (G.L1 ((C.middle L D false x, C.missing L D false x), z.1))
      (G.L1 ((C.middle L D false x, C.missing L D false x), t.1)) < ε
  redraw : ∀ (z t : Output) (b : WalkEnds), ((z.1, b), z.2) ∈ G.T2 → ((t.1, b), t.2) ∈ G.T2 →
    C.matchEnds p L D R z t → tv (G.L2 ((z.1, b), z.2)) (G.L2 ((t.1, b), t.2)) < ε

/-- The geometric content of 11.4 for a scheme: the two factorizations with their locality, the
measurability of the labels and the comparison with the middle reference. -/
def Factored (A : Scheme) (p : Profile) (k L : ℝ) : Prop :=
  ∃ (M D₀ : ℝ) (G : Copy A → ℝ → Data), 0 < M ∧ 40*L < D₀ ∧
    (∀ C : Copy A, C.compatible → ∀ D : ℝ, D₀ ≤ D → p.clearEnds (D-40*L) →
      C.measurable p L D ∧ WalkFactor C p k L D M (G C D) ∧ RedrawFactor C p k L D M (G C D) ∧
      C.compare p k L D (M*M)) ∧
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 40*L < R ∧ ∀ C : Copy A, C.compatible →
      ∀ D : ℝ, D₀ ≤ D → p.clearEnds (D-2*R) → Local C p L D R ε (G C D)

def outerKernel (G : Data) : Kernel (Curve × Ends × Output) Remainders :=
  (G.L1.comap (fun t : Curve × Ends × Output => ((t.1, t.2.1), t.2.2.1)) (by fun_prop)) ⊗ₖ
    (G.L2.comap (fun u : (Curve × Ends × Output) × WalkEnds =>
      ((u.1.2.2.1, u.2), u.1.2.2.2)) (by fun_prop))

def factors (G : Data) : Factors where
  first X := G.B1 X
  second S := G.B2 S
  outer X a z := outerKernel G (X, a, z)
  typical X a := {z | z.1 ∈ G.T1 X a ∧ ∀ᵐ b ∂G.L1 ((X, a), z.1), ((z.1, b), z.2) ∈ G.T2}

theorem outer_apply (G : Data) (X : Curve) (a : Ends) (z : Output) :
    outerKernel G (X, a, z) =
      G.L1 ((X, a), z.1) ⊗ₘ G.L2.comap (fun b => ((z.1, b), z.2)) (by fun_prop) := by
  ext s hs
  unfold outerKernel
  rw [Kernel.compProd_apply hs, Measure.compProd_apply hs]
  rfl

theorem factors_finite (G : Data) : (factors G).finite := by
  refine ⟨G.B1.measurable, G.B2.measurable, (outerKernel G).measurable, ?_, ?_, ?_⟩
  · intro X
    show IsFiniteMeasure (G.B1 X)
    infer_instance
  · intro S
    show IsFiniteMeasure (G.B2 S)
    infer_instance
  · intro X a z
    have : IsFiniteKernel (outerKernel G) := by unfold outerKernel; infer_instance
    show IsFiniteMeasure (outerKernel G (X, a, z))
    infer_instance

theorem joint_eq {α β : Type} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α)
    [SFinite μ] (κ : Kernel α β) [IsSFiniteKernel κ] : joint μ (fun x => κ x) = μ ⊗ₘ κ := by
  unfold joint
  rw [Measure.compProd_eq_comp_prod]
  congr 1
  funext x
  rw [Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod]

theorem reference_eq (G : Data) (X : Curve) : (factors G).reference X = G.B1 X ⊗ₘ G.B2 :=
  joint_eq (G.B1 X) G.B2

theorem total_eq (G : Data) (X : Curve) (a : Ends) :
    (factors G).total X a =
      (G.B1 X ⊗ₘ G.B2) ⊗ₘ (outerKernel G).comap (fun z => (X, a, z)) (by fun_prop) := by
  have : IsFiniteKernel (outerKernel G) := by unfold outerKernel; infer_instance
  unfold Factors.total
  rw [reference_eq]
  exact joint_eq _ ((outerKernel G).comap (fun z => (X, a, z)) (by fun_prop))

theorem compProd_restrict_prod {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [SFinite μ] (κ : Kernel α β) [IsSFiniteKernel κ] {s : Set α} {t : Set β}
    (hs : MeasurableSet s) (ht : MeasurableSet t) :
    (μ ⊗ₘ κ).restrict (s ×ˢ t) = μ.restrict s ⊗ₘ κ.restrict ht := by
  ext u hu
  rw [Measure.restrict_apply hu, Measure.compProd_apply (hu.inter (hs.prod ht)),
    Measure.compProd_apply hu, ← lintegral_indicator hs]
  refine lintegral_congr fun a => ?_
  by_cases ha : a ∈ s
  · rw [indicator_of_mem ha, Kernel.restrict_apply' _ _ _ (hu.preimage measurable_prodMk_left)]
    congr 1
    ext b
    simp [ha]
  · rw [indicator_of_notMem ha]
    refine measure_mono_null (t := ∅) (fun b hb => ?_) measure_empty
    exact (ha hb.2.1).elim

theorem lintegral_compProd_ae {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [SFinite μ] (κ : Kernel α β) [IsSFiniteKernel κ] (f : α × β → ℝ≥0∞)
    (hf : AEMeasurable f (μ ⊗ₘ κ)) :
    ∫⁻ z, f z ∂(μ ⊗ₘ κ) = ∫⁻ a, ∫⁻ b, f (a, b) ∂κ a ∂μ := by
  rw [lintegral_congr_ae hf.ae_eq_mk, Measure.lintegral_compProd hf.measurable_mk]
  refine lintegral_congr_ae ?_
  filter_upwards [Measure.ae_ae_of_ae_compProd hf.ae_eq_mk] with a ha
  exact (lintegral_congr_ae ha).symm

/-- **The composed step is `B_X(dS) B_S(dY) L₁(db) L₂(dc)`.** -/
theorem projected_eq {C : Copy A} {p : Profile} {k L D M : ℝ} {G : Data}
    (hm : C.measurable p L D) (hw : WalkFactor C p k L D M G) (hr : RedrawFactor C p k L D M G)
    {x : Curve} (hx : x ∈ C.mTest L D false false) :
    C.projected p k L D x =
      (factors G).total (C.middle L D false x) (C.missing L D false x) := by
  set X := C.middle L D false x with hX
  set a := C.missing L D false x with ha
  have := hw.finK x hx
  obtain ⟨κ, hκ, hae⟩ := hw.redraw_meas x hx
  have hfwd : p.forward k x = p.K k x ⊗ₘ κ := by
    rw [← joint_eq]
    unfold Profile.forward joint
    refine Measure.bind_congr_right ?_
    filter_upwards [hae] with w hw'
    rw [Function.comp_apply, hw']
  set W := C.wTest p L D with hW
  set E := C.mTest L D true false with hE
  have hWm : MeasurableSet W := hm.2.1
  have hres : (p.forward k x).restrict (W ×ˢ E) =
      (p.K k x).restrict W ⊗ₘ κ.restrict (hm.1 true false) := by
    rw [hfwd, compProd_restrict_prod _ _ hWm (hm.1 true false)]
  have hobs : AEMeasurable (C.observe p L D)
      ((p.K k x).restrict W ⊗ₘ κ.restrict (hm.1 true false)) :=
    hres ▸ hw.obs_meas x hx
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hout : Measurable fun t : (Walks × WalkEnds) × (Curve × Ends) =>
      f ((t.1.1, t.2.1), (t.1.2, t.2.2)) := hf.comp (by fun_prop)
  set H : Walks × WalkEnds → ℝ≥0∞ := fun s =>
    ∫⁻ Y, ∫⁻ c, f ((s.1, Y), (s.2, c)) ∂G.L2 (s, Y) ∂G.B2 s.1 with hH
  have hHm : Measurable H := by
    have h1 : Measurable fun q : (Walks × WalkEnds) × Curve =>
        ∫⁻ c, f ((q.1.1, q.2), (q.1.2, c)) ∂G.L2 q :=
      Measurable.lintegral_kernel_prod_right' (κ := G.L2)
        (f := fun u : ((Walks × WalkEnds) × Curve) × Ends =>
          f ((u.1.1.1, u.1.2), (u.1.1.2, u.2))) (hf.comp (by fun_prop))
    exact Measurable.lintegral_kernel_prod_right' (κ := G.B2.comap Prod.fst measurable_fst)
      (f := fun q : (Walks × WalkEnds) × Curve =>
        ∫⁻ c, f ((q.1.1, q.2), (q.1.2, c)) ∂G.L2 q) h1
  have lhs : ∫⁻ o, f o ∂C.projected p k L D x = ∫⁻ s, ∫⁻ b, H (s, b) ∂G.L1 ((X, a), s)
      ∂G.B1 X := by
    have h0 : C.projected p k L D x =
        ((p.K k x).restrict W ⊗ₘ κ.restrict (hm.1 true false)).map (C.observe p L D) := by
      unfold Copy.projected
      rw [hres]
    rw [h0, lintegral_map' hf.aemeasurable hobs,
      lintegral_compProd_ae _ _ (fun q => f (C.observe p L D q))
        (hf.comp_aemeasurable hobs)]
    have h2 : ∫⁻ w, ∫⁻ y, f (C.observe p L D (w, y)) ∂(κ.restrict (hm.1 true false)) w
        ∂(p.K k x).restrict W = ∫⁻ w, H (recEnds C p L D w) ∂(p.K k x).restrict W := by
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_mem hWm, ae_restrict_of_ae hae] with w hwW hwκ
      obtain ⟨hmid, hlaw, _⟩ := hr.law w hwW
      rw [Kernel.restrict_apply, ← hwκ]
      have h3 : ∫⁻ y, f (C.observe p L D (w, y)) ∂(p.redraw k (shields w)).restrict E =
          ∫⁻ m, f (((recEnds C p L D w).1, m.1), ((recEnds C p L D w).2, m.2))
            ∂((p.redraw k (shields w)).restrict E).map (midEnds C L D) := by
        rw [lintegral_map' (f := fun m : Curve × Ends =>
          f (((recEnds C p L D w).1, m.1), ((recEnds C p L D w).2, m.2)))
          (hf.comp (by fun_prop)).aemeasurable hmid]
        rfl
      rw [h3, hlaw, Measure.lintegral_compProd (f := fun m : Curve × Ends =>
        f (((recEnds C p L D w).1, m.1), ((recEnds C p L D w).2, m.2)))
        (hf.comp (by fun_prop))]
      rfl
    rw [h2, ← lintegral_map' hHm.aemeasurable (hw.rec_meas x hx), hw.law x hx,
      Measure.lintegral_compProd hHm]
    rfl
  have rhs : ∫⁻ o, f o ∂(factors G).total X a = ∫⁻ s, ∫⁻ b, H (s, b) ∂G.L1 ((X, a), s)
      ∂G.B1 X := by
    have : IsFiniteKernel (outerKernel G) := by unfold outerKernel; infer_instance
    rw [total_eq, Measure.lintegral_compProd hf, Measure.lintegral_compProd
      (Measurable.lintegral_kernel_prod_right' (κ := (outerKernel G).comap
        (fun z => (X, a, z)) (by fun_prop))
        (f := fun u : Output × Remainders => f (u.1, u.2)) (by exact hf))]
    refine lintegral_congr fun S => ?_
    have h1 : ∀ Y, ∫⁻ r, f ((S, Y), r) ∂(outerKernel G).comap (fun z => (X, a, z))
        (by fun_prop) (S, Y) = ∫⁻ b, ∫⁻ c, f ((S, Y), (b, c)) ∂G.L2 ((S, b), Y)
          ∂G.L1 ((X, a), S) := by
      intro Y
      rw [Kernel.comap_apply, outer_apply, Measure.lintegral_compProd (f := fun r => f ((S, Y), r))
        (hf.comp (by fun_prop))]
      rfl
    simp_rw [h1]
    refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
    exact Measurable.lintegral_kernel_prod_right'
      (κ := G.L2.comap (fun q : Curve × WalkEnds => ((S, q.2), q.1)) (by fun_prop))
      (f := fun u : (Curve × WalkEnds) × Ends => f ((S, u.1.1), (u.1.2, u.2)))
      (hf.comp (by fun_prop))
  rw [lhs, rhs]

theorem outer_mass (G : Data) (X : Curve) (a : Ends) (z : Output) {M : ℝ} (hM : 0 < M)
    (h2 : MeasurableSet G.T2)
    (hb : ∀ t ∈ G.T2, (G.L2 t).real univ ≤ M ∧ 1/M ≤ (G.L2 t).real univ)
    (ht : ∀ᵐ b ∂G.L1 ((X, a), z.1), ((z.1, b), z.2) ∈ G.T2) :
    (outerKernel G (X, a, z)).real univ ≤ M * (G.L1 ((X, a), z.1)).real univ ∧
      (1/M) * (G.L1 ((X, a), z.1)).real univ ≤ (outerKernel G (X, a, z)).real univ := by
  have hg : Measurable fun b => (G.L2 ((z.1, b), z.2)).real univ :=
    ((G.L2.measurable_coe MeasurableSet.univ).comp (by fun_prop)).ennreal_toReal
  have e : (outerKernel G (X, a, z)).real univ =
      ∫ b, (G.L2 ((z.1, b), z.2)).real univ ∂G.L1 ((X, a), z.1) := by
    rw [outer_apply, measureReal_def, Measure.compProd_apply MeasurableSet.univ]
    simp only [preimage_univ, Kernel.comap_apply]
    exact (integral_toReal ((G.L2.measurable_coe MeasurableSet.univ).comp
      (by fun_prop : Measurable fun b : WalkEnds => ((z.1, b), z.2))).aemeasurable
      (Eventually.of_forall fun b => measure_lt_top _ _)).symm
  have hi : Integrable (fun b => (G.L2 ((z.1, b), z.2)).real univ) (G.L1 ((X, a), z.1)) := by
    refine Integrable.of_bound hg.aestronglyMeasurable M ?_
    filter_upwards [ht] with b hbt
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact (hb _ hbt).1
  rw [e]
  constructor
  · have := integral_mono_ae hi (integrable_const M) (ht.mono fun b h => (hb _ h).1)
    rwa [integral_const, smul_eq_mul, mul_comm] at this
  · have := integral_mono_ae (integrable_const (1/M)) hi (ht.mono fun b h => (hb _ h).2)
    rwa [integral_const, smul_eq_mul, mul_comm] at this

/-- Locality of the product from the locality of the two densities. -/
theorem outer_tv (G : Data) (X : Curve) (a : Ends) (z t : Output) {M δ : ℝ} (hM : 0 < M)
    (h2 : MeasurableSet G.T2)
    (hb : ∀ u ∈ G.T2, (G.L2 u).real univ ≤ M ∧ 1/M ≤ (G.L2 u).real univ)
    (hz : ∀ᵐ b ∂G.L1 ((X, a), z.1), ((z.1, b), z.2) ∈ G.T2)
    (ht : ∀ᵐ b ∂G.L1 ((X, a), t.1), ((t.1, b), t.2) ∈ G.T2)
    (hmz : (G.L1 ((X, a), z.1)).real univ ≤ M)
    (h1 : tv (G.L1 ((X, a), z.1)) (G.L1 ((X, a), t.1)) < δ)
    (hl : ∀ b, ((z.1, b), z.2) ∈ G.T2 → ((t.1, b), t.2) ∈ G.T2 →
      tv (G.L2 ((z.1, b), z.2)) (G.L2 ((t.1, b), t.2)) < δ) :
    tv (outerKernel G (X, a, z)) (outerKernel G (X, a, t)) ≤ 4 * M * δ := by
  set μ := G.L1 ((X, a), z.1) with hμ
  set ν := G.L1 ((X, a), t.1) with hν
  unfold tv
  refine csSup_le ⟨_, ⟨∅, MeasurableSet.empty, rfl⟩⟩ ?_
  rintro r ⟨S, hS, rfl⟩
  have h0 : 0 ≤ tv μ ν := by
    unfold tv
    refine Real.sSup_nonneg ?_
    rintro r ⟨B, _, rfl⟩
    exact abs_nonneg _
  have hδ : 0 < δ := lt_of_le_of_lt h0 h1
  set g : Output → WalkEnds → ℝ := fun o b =>
    (G.L2 ((o.1, b), o.2)).real (Prod.mk b ⁻¹' S) with hg
  have gm : ∀ o : Output, Measurable (g o) := fun o =>
    (Kernel.measurable_kernel_prodMk_left
      (κ := G.L2.comap (fun b => ((o.1, b), o.2)) (by fun_prop)) hS).ennreal_toReal
  have val : ∀ o : Output, (outerKernel G (X, a, o) S).toReal =
      ∫ b, g o b ∂G.L1 ((X, a), o.1) := by
    intro o
    rw [outer_apply, Measure.compProd_apply hS]
    exact (integral_toReal (Kernel.measurable_kernel_prodMk_left
      (κ := G.L2.comap (fun b => ((o.1, b), o.2)) (by fun_prop)) hS).aemeasurable
      (Eventually.of_forall fun b => measure_lt_top _ _)).symm
  set V : Set WalkEnds := {b | ((t.1, b), t.2) ∈ G.T2} with hV
  have hVm : MeasurableSet V :=
    h2.preimage (by fun_prop : Measurable fun b : WalkEnds => ((t.1, b), t.2))
  set g' := V.indicator (g t) with hg'
  have g'm : Measurable g' := (gm t).indicator hVm
  have g'0 : ∀ b, 0 ≤ g' b := fun b => indicator_nonneg (fun _ _ => measureReal_nonneg) b
  have g'M : ∀ b, g' b ≤ M := fun b => by
    by_cases h : b ∈ V
    · rw [hg', indicator_of_mem h]
      exact (measureReal_mono (subset_univ _)).trans (hb _ h).1
    · rw [hg', indicator_of_notMem h]; exact hM.le
  have gzM : ∀ᵐ b ∂μ, g z b ≤ M := hz.mono fun b h =>
    (measureReal_mono (subset_univ _)).trans (hb _ h).1
  have gi : Integrable (g z) μ := Integrable.of_bound (gm z).aestronglyMeasurable M
    (gzM.mono fun b h => by rw [Real.norm_of_nonneg measureReal_nonneg]; exact h)
  have g'i : Integrable g' μ := Integrable.of_bound g'm.aestronglyMeasurable M
    (Eventually.of_forall fun b => by rw [Real.norm_of_nonneg (g'0 b)]; exact g'M b)
  have e2 : ∫ b, g t b ∂ν = ∫ b, g' b ∂ν :=
    integral_congr_ae (ht.mono fun b h => (indicator_of_mem (show b ∈ V from h) (g t)).symm)
  have htvs : |∫ b, g' b ∂μ - ∫ b, g' b ∂ν| ≤ M * δ :=
    (abs_integral_sub_le g'm hM.le g'0 g'M).trans (mul_le_mul_of_nonneg_left h1.le hM.le)
  have hbad : μ.real Vᶜ ≤ δ := by
    have hν0 : ν Vᶜ = 0 := ae_iff.1 ht
    have h3 : |μ.real Vᶜ - ν.real Vᶜ| ≤ tv μ ν := by
      refine le_csSup ⟨μ.real univ + ν.real univ, ?_⟩ ⟨Vᶜ, hVm.compl, rfl⟩
      rintro r ⟨B, _, rfl⟩
      have a1 : μ.real B ≤ μ.real univ := measureReal_mono (subset_univ B)
      have a2 : ν.real B ≤ ν.real univ := measureReal_mono (subset_univ B)
      have a3 : 0 ≤ μ.real B := measureReal_nonneg
      have a4 : 0 ≤ ν.real B := measureReal_nonneg
      show |μ.real B - ν.real B| ≤ _
      rw [abs_le]
      constructor <;> linarith
    rw [show ν.real Vᶜ = 0 by rw [measureReal_def, hν0, ENNReal.toReal_zero], sub_zero,
      abs_of_nonneg measureReal_nonneg] at h3
    exact h3.trans h1.le
  have hdiff : |∫ b, g z b ∂μ - ∫ b, g' b ∂μ| ≤ M * δ + M * δ := by
    rw [← integral_sub gi g'i]
    have hle : ∀ᵐ b ∂μ, ‖g z b - g' b‖ ≤ δ + Vᶜ.indicator (fun _ => M) b := by
      filter_upwards [hz, gzM] with b hbz hbM
      rw [Real.norm_eq_abs]
      by_cases h : b ∈ V
      · rw [indicator_of_notMem (by simpa using h), add_zero, hg', indicator_of_mem h]
        have h4 : |g z b - g t b| ≤ tv (G.L2 ((z.1, b), z.2)) (G.L2 ((t.1, b), t.2)) := by
          set α := G.L2 ((z.1, b), z.2)
          set β := G.L2 ((t.1, b), t.2)
          refine le_csSup ⟨α.real univ + β.real univ, ?_⟩
            ⟨_, hS.preimage measurable_prodMk_left, rfl⟩
          rintro r ⟨B, _, rfl⟩
          have a1 : α.real B ≤ α.real univ := measureReal_mono (subset_univ B)
          have a2 : β.real B ≤ β.real univ := measureReal_mono (subset_univ B)
          have a3 : 0 ≤ α.real B := measureReal_nonneg
          have a4 : 0 ≤ β.real B := measureReal_nonneg
          show |α.real B - β.real B| ≤ _
          rw [abs_le]
          constructor <;> linarith
        exact h4.trans (hl b hbz h).le
      · rw [indicator_of_mem (show b ∈ Vᶜ from h), hg', indicator_of_notMem h, sub_zero,
          abs_of_nonneg measureReal_nonneg]
        linarith
    have hci : Integrable (Vᶜ.indicator fun _ => M) μ := (integrable_const M).indicator hVm.compl
    have h5 := norm_integral_le_of_norm_le ((integrable_const δ).add hci) hle
    rw [Real.norm_eq_abs, integral_add' (integrable_const δ) hci,
      integral_indicator_const M hVm.compl, integral_const, smul_eq_mul, smul_eq_mul] at h5
    refine h5.trans (add_le_add (mul_le_mul_of_nonneg_right hmz hδ.le) ?_)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hbad hM.le
  rw [val z, val t]
  show |∫ b, g z b ∂μ - ∫ b, g t b ∂ν| ≤ _
  rw [e2]
  calc |∫ b, g z b ∂μ - ∫ b, g' b ∂ν|
      ≤ |∫ b, g z b ∂μ - ∫ b, g' b ∂μ| + |∫ b, g' b ∂μ - ∫ b, g' b ∂ν| :=
        abs_sub_le _ _ _
    _ ≤ (M * δ + M * δ) + M * δ := add_le_add hdiff htvs
    _ ≤ 4 * M * δ := by nlinarith [mul_pos hM hδ]

/-- **The composition step of 11.4.** -/
theorem factorization_of {p : Profile} {k L : ℝ} (hL : 0 < L) (h : Factored A p k L) :
    Factorization A p k L := by
  obtain ⟨M, D₀, G, hM, hD, hmain, hloc⟩ := h
  refine ⟨M * M, D₀, fun C D => factors (G C D), mul_pos hM hM, hD, ?_, ?_⟩
  · intro C hC D hD0 hcl
    obtain ⟨hm, hw, hr, hcmp⟩ := hmain C hC D hD0 hcl
    refine ⟨⟨hm, factors_finite _, fun x hx => ?_⟩, hcmp⟩
    intro X a
    refine ⟨projected_eq hm hw hr hx, ?_, ?_, ?_⟩
    · rw [reference_eq]
      infer_instance
    · rw [reference_eq]
      have key : ∀ᵐ S ∂(G C D).B1 X, ∀ᵐ Y ∂(G C D).B2 S, S ∈ (G C D).T1 X a ∧
          ∀ᵐ b ∂(G C D).L1 ((X, a), S), ((S, b), Y) ∈ (G C D).T2 := by
        filter_upwards [hw.typ x hx] with S hS
        have hg := (hw.good x hx S hS).2.2
        have h1 : ∀ᵐ b ∂(G C D).L1 ((X, a), S), ∀ᵐ Y ∂(G C D).B2 S,
            ((S, b), Y) ∈ (G C D).T2 := by
          filter_upwards [hg] with b hb
          have := (hr.law _ hb.2).2.2
          rwa [hb.1] at this
        have hm2 : MeasurableSet {q : WalkEnds × Curve | ((S, q.1), q.2) ∈ (G C D).T2} :=
          hr.meas.preimage
            (by fun_prop : Measurable fun q : WalkEnds × Curve => ((S, q.1), q.2))
        have h2 := (Measure.ae_ae_comm hm2).1 h1
        exact h2.mono fun Y hY => ⟨hS, hY⟩
      have hV : MeasurableSet {q : Output × WalkEnds | ((q.1.1, q.2), q.1.2) ∈ (G C D).T2} :=
        hr.meas.preimage (by fun_prop : Measurable fun q : Output × WalkEnds =>
          ((q.1.1, q.2), q.1.2))
      have hZ : MeasurableSet {z : Output | z ∈ (factors (G C D)).typical X a} := by
        refine ((hw.typ_meas x hx).preimage measurable_fst).inter ?_
        have := Kernel.measurable_kernel_prodMk_left
          (κ := (G C D).L1.comap (fun z : Output => ((X, a), z.1)) (by fun_prop)) hV.compl
        exact this (measurableSet_singleton 0)
      exact Measure.ae_compProd_of_ae_ae hZ key
    · intro z hz
      obtain ⟨hz1, hz2⟩ := hz
      obtain ⟨m1, m2, _⟩ := hw.good x hx z.1 hz1
      obtain ⟨b1, b2⟩ := outer_mass (G C D) X a z hM hr.meas hr.bound hz2
      refine ⟨b1.trans (mul_le_mul_of_nonneg_left m1 hM.le), fun hx1 => ?_⟩
      refine le_trans ?_ b2
      rw [show 1 / (M * M) = (1/M) * (1/M) by rw [one_div_mul_one_div]]
      exact mul_le_mul_of_nonneg_left (m2 hx1) (by positivity)
  · intro ε hε
    obtain ⟨R, hR, hl⟩ := hloc (ε / (5 * M)) (by positivity)
    refine ⟨R, hR, fun C hC D hD0 hcl => ?_⟩
    have hcl' : p.clearEnds (D - 40 * L) := by
      have hle : D - 2 * R ≤ D - 40 * L := by linarith
      exact ⟨lt_of_lt_of_le hcl.1 hle, fun s i => lt_of_lt_of_le (hcl.2 s i) hle⟩
    obtain ⟨_, hw, hr, _⟩ := hmain C hC D hD0 hcl'
    intro x hx X a z hz t ht hzt
    have hl' := hl C hC D hD0 hcl
    have h1 := hl'.walk x hx z t hz.1 ht.1 hzt
    have h2 := outer_tv (G C D) X a z t hM hr.meas hr.bound hz.2 ht.2
      (hw.good x hx z.1 hz.1).1 h1 fun b u v => hl'.redraw z t b u v hzt
    refine lt_of_le_of_lt h2 ?_
    have : 4 * M * (ε / (5 * M)) = 4/5 * ε := by
      field_simp
    rw [this]
    linarith

end IGBlueprint.Lib.N11_4

import IGBlueprint.Lib.N27_3K8Same
import IGBlueprint.Lib.N27_1Q4
import IGBlueprint.Lib.N27_5FinLRInd

/-!
# Node 27.1, piece Q10: all stopped rays of a family at once

`code_given`: in every background the exit ray of one member, given the field, is read by one kernel from the
field in `O`. `family_ac`: if this holds for all members of two conditionally independent families, with the
same kernels, and the laws of the field in `O` with the first member are dominated, then the laws of all
readings together are dominated.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N27_1Q10

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N28_2Fin
open IGBlueprint.Lib.N27_3K8 (Ob)
open N21_2Fin (GivenL)

/-! ### Readings of two families -/

section Family

variable {Ω X Y A C : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace A]
  [MeasurableSpace C]

/-- All readings from the first one and from independent labels. -/
def join (f : ℕ → Y → unitInterval → C) (y : (Y × C) × (ℕ → unitInterval)) : ℕ → C
  | 0 => y.1.2
  | i + 1 => f i y.1.1 (y.2 i)

theorem measurable_join {f : ℕ → Y → unitInterval → C} (hf : ∀ i, Measurable (Function.uncurry (f i))) :
    Measurable (join f) := by
  refine measurable_pi_iff.2 fun i => ?_
  cases i with
  | zero => exact measurable_snd.comp measurable_fst
  | succ i => exact (hf i).comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd))

theorem join_law [Nonempty A] [StandardBorelSpace C] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → X}
    {δ : Ω → ℕ → A} (hI : IndependentOver P h δ) {r : X → Y} (hr : Measurable r) {Φ : ℕ → A → C}
    (hΦ : ∀ i, Measurable (Φ i)) {κ : ℕ → Kernel Y C} [∀ i, IsMarkovKernel (κ i)]
    (hκ : ∀ i, GivenL P h (fun x => Φ (i + 1) (δ x (i + 1))) ((κ i).comap r hr))
    {f : ℕ → Y → unitInterval → C} (hf : ∀ i, Measurable (Function.uncurry (f i)))
    (hfκ : ∀ i y, (volume : Measure unitInterval).map (f i y) = κ i y) :
    P.map (fun x i => Φ i (δ x i)) = ((P.map fun x => (r (h x), Φ 0 (δ x 0))).prod
      (Measure.infinitePi fun _ : ℕ => (volume : Measure unitInterval))).map (join f) := by
  have h1 := N27_5FinLR.family_law hI (Φ := fun i => Φ (i + 1)) (fun i => hΦ (i + 1)) (ν := volume) hκ
    (f := fun i x => f i (r x)) (fun i => (hf i).comp ((hr.comp measurable_fst).prodMk measurable_snd))
    (fun i x => by rw [hfκ, Kernel.comap_apply])
  have mδ : AEMeasurable δ P := by
    obtain ⟨Q, hQ, -⟩ := hI
    exact hQ.2.1
  have mh : AEMeasurable h P := (hκ 0).mF
  have m0 : AEMeasurable (fun x => δ x 0) P := (measurable_pi_apply 0).comp_aemeasurable mδ
  let S : (X × A) × (ℕ → C) → ℕ → C := fun y i => i.casesOn (Φ 0 y.1.2) fun j => y.2 j
  have hS : Measurable S := by
    refine measurable_pi_iff.2 fun i => ?_
    cases i with
    | zero => exact (hΦ 0).comp (measurable_snd.comp measurable_fst)
    | succ i => exact (measurable_pi_apply i).comp measurable_snd
  have h2 := congrArg (Measure.map S) h1
  have mt : AEMeasurable (fun x => ((h x, δ x 0), fun i => Φ (i + 1) (δ x (i + 1)))) P :=
    (mh.prodMk m0).prodMk (aemeasurable_pi_iff.2 fun i =>
      (hΦ (i + 1)).comp_aemeasurable ((measurable_pi_apply (i + 1)).comp_aemeasurable mδ))
  have hB : Measurable fun y : (X × A) × (ℕ → unitInterval) => (y.1, fun i => f i (r y.1.1) (y.2 i)) :=
    measurable_fst.prodMk (measurable_pi_iff.2 fun i => (hf i).comp
      ((hr.comp (measurable_fst.comp measurable_fst)).prodMk ((measurable_pi_apply i).comp measurable_snd)))
  rw [AEMeasurable.map_map_of_aemeasurable hS.aemeasurable mt, Measure.map_map hS hB] at h2
  have hR : Measurable fun y : X × A => (r y.1, Φ 0 y.2) :=
    (hr.comp measurable_fst).prodMk ((hΦ 0).comp measurable_snd)
  have e1 : (P.map fun x => (r (h x), Φ 0 (δ x 0))) = (P.map fun x => (h x, δ x 0)).map
      fun y => (r y.1, Φ 0 y.2) := by
    rw [AEMeasurable.map_map_of_aemeasurable hR.aemeasurable (mh.prodMk m0)]; rfl
  have : IsProbabilityMeasure (P.map fun x => (h x, δ x 0)) :=
    (Measure.isProbabilityMeasure_map_iff (mh.prodMk m0)).2 inferInstance
  have e2 := Measure.map_prod_map (P.map fun x => (h x, δ x 0))
    (Measure.infinitePi fun _ : ℕ => (volume : Measure unitInterval)) hR measurable_id
  rw [Measure.map_id] at e2
  rw [e1, e2, Measure.map_map (measurable_join hf) (hR.prodMap measurable_id)]
  refine Eq.trans ?_ (h2.trans ?_)
  · congr 1
    funext x i
    cases i <;> rfl
  · congr 1
    funext y i
    cases i <;> rfl

/-- **Domination of all readings.** -/
theorem family_ac {S X' : Type} [MeasurableSpace S] [MeasurableSpace X'] [Nonempty A] [StandardBorelSpace C]
    [Nonempty C] {P : Measure Ω} [IsProbabilityMeasure P] {Λ : Measure S} [IsProbabilityMeasure Λ]
    {h : Ω → X} {h' : S → X'} {δ : Ω → ℕ → A} {δ' : S → ℕ → A} (hI : IndependentOver P h δ)
    (hI' : IndependentOver Λ h' δ') {r : X → Y} (hr : Measurable r) {r' : X' → Y} (hr' : Measurable r')
    {Φ Φ' : ℕ → A → C} (hΦ : ∀ i, Measurable (Φ i)) (hΦ' : ∀ i, Measurable (Φ' i))
    {κ : ℕ → Kernel Y C} [∀ i, IsMarkovKernel (κ i)]
    (hκ : ∀ i, GivenL P h (fun x => Φ (i + 1) (δ x (i + 1))) ((κ i).comap r hr))
    (hκ' : ∀ i, GivenL Λ h' (fun x => Φ' (i + 1) (δ' x (i + 1))) ((κ i).comap r' hr'))
    (h0 : P.map (fun x => (r (h x), Φ 0 (δ x 0))) ≪ Λ.map fun y => (r' (h' y), Φ' 0 (δ' y 0))) :
    P.map (fun x i => Φ i (δ x i)) ≪ Λ.map fun y i => Φ' i (δ' y i) := by
  choose f hf hfκ using fun i => (κ i).exists_measurable_map_eq_unitInterval
  rw [join_law hI hr hΦ hκ hf hfκ, join_law hI' hr' hΦ' hκ' hf hfκ]
  exact (h0.prod Measure.AbsolutelyContinuous.rfl).map (measurable_join hf)

/-- A conditional law given an invertible function of the data. -/
theorem given_inv {P : Measure Ω} {h : Ω → X} (hh : AEMeasurable h P) {f : X → Y} (hf : Measurable f)
    {g : Y → X} (hg : Measurable g) (hgf : ∀ x, g (f x) = x) {G : Ω → C} {K : Kernel Y C}
    (h1 : GivenL P (fun x => f (h x)) G K) : GivenL P h G (K.comap f hf) := by
  refine ⟨hh, h1.mG, fun w hw => ?_⟩
  have h2 := h1.test (fun y => w (g y.1, y.2)) (hw.comp ((hg.comp measurable_fst).prodMk measurable_snd))
  simp only [hgf] at h2
  exact h2

end Family

/-! ### One kernel for the exit ray of a member -/

section Member

variable {p : Seed} {b : Background} {V O : Window} {z : ℂ} {θ : ℝ}

theorem cut_move {U : Window} (hO : O ≤ U) (c : ℝ) (h : Fld U) :
    restrictField (around O z) (moveField (around U z) z c h) =
      moveField (around O z) z c (restrictField O h) := by
  have hle : around O z ≤ around U z := fun w hw => mem_around.2 (hO (mem_around.1 hw))
  refine N25_2.fld_ext fun φ => ?_
  rw [N2_3R.restrictField_apply hle, moveField_apply around_maps, moveField_apply around_maps,
    N2_3R.restrictField_apply hO]
  have e1 : bk z around_maps (asTest (around U z) φ) = asTest U (bk z around_maps φ) :=
    DFunLike.ext _ _ fun w => by
      rw [bk_apply, N4_7.asTest_apply hle, N4_7.asTest_apply hO, bk_apply]
  have e2 : mass (asTest (around U z) φ) = mass φ := by
    unfold mass
    exact integral_congr_ae (ae_of_all _ fun w => N4_7.asTest_apply hle φ w)
  rw [e1, e2]

/-- The kernel which reads the exit ray of the member from `z` in the field on `O`. -/
def exKer (hp : p.good) (z : ℂ) (θ : ℝ) (V O : Window) : Kernel (Fld O) RayPath :=
  (N27_1Q4.rayKer hp V (around O z)).comap (moveField (around O z) z (θ * p.σ))
    (measurable_moveField around_maps)

instance (hp : p.good) (z : ℂ) (θ : ℝ) (V O : Window) : IsMarkovKernel (exKer hp z θ V O) := by
  unfold exKer; infer_instance

/-- **The exit ray of one member, given the field**, in every background. -/
theorem code_given (hp : p.good) (hb : b.fits p) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {h : Ω → Fld b.U} {γ : Ω → Ray} (hl : HasLawOn P h b.law)
    (hs : RaySample b p P z θ h γ) (hO : Ob b z V O) :
    GivenL P h (fun x => rayCode (Ray.stop (around b.U z) V (γ x)))
      ((exKer hp z θ V O).comap (restrictField O) (N25_2.measurable_restrictField hO.le)) := by
  rcases bg_cases hb with ⟨hU, U, m, rfl, h1, h2, h3⟩ | ⟨hU, rfl⟩
  · obtain ⟨hz, -, hs⟩ := hs
    have hs' := (ite_eq_right hU ▸ hs : HasLawOn P _ _)
    have hOU : insideCompactly (around O z) (around U z) := by
      refine ⟨?_, fun w hw => ?_⟩
      · refine (hO.inU.1.image (f := fun w => w - z) (by fun_prop)).of_isClosed_subset isClosed_closure ?_
        refine closure_minimal (fun w hw => ⟨w + z, subset_closure (mem_around.1 hw), by simp⟩)
          (hO.inU.1.image (f := fun w => w - z) (by fun_prop)).isClosed
      · have h4 : (fun w => w + z) w ∈ closure (points O) :=
          map_mem_closure (f := fun w : ℂ => w + z) (by fun_prop) hw fun v hv => mem_around.1 hv
        exact mem_around.2 (hO.inU.2 h4)
    have h5 := N27_1Q4.proper_given hp hO.zero hO.conn hO.inO
      (N30_2Around.properData_around _ h1 hU h3 h2 hz) hOU hs'
    have h6 : GivenL P (fun x => moveField (around U z) z (θ * p.σ) (h x))
        (fun x => rayCode (Ray.stop (around U z) V (γ x)))
        ((N27_1Q4.rayKer hp V (around O z)).comap (restrictField (around O z))
          (N25_2.measurable_restrictField (subset_closure.trans hOU.2))) :=
      N21_2Fin.givenL_of_given h5 (ae_of_all _ fun _ => rfl)
    have h7 := given_inv hl.1 (measurable_moveField around_maps) (measurable_moveField maps_around)
      (fun g => N27_1Q4.move_inv around_maps maps_around g) h6
    refine Eq.mp (congrArg (GivenL P h _) (Kernel.ext fun g => ?_)) h7
    exact congrArg (N27_1Q4.rayKer hp V (around O z)) (cut_move hO.le _ g)
  · have h5 := N27_1Q4.plane_given hp hO.zero hO.conn hO.inO hl hs
    have e : around (⊤ : Window) z = ⊤ := around_top rfl z
    refine Eq.mp (congrArg (fun W => GivenL P h (fun x => rayCode (Ray.stop W V (γ x))) _) e.symm) ?_
    refine N21_2Fin.givenL_of_given h5 (ae_of_all _ fun x => ?_)
    exact congrArg (N27_1Q4.rayKer hp V (around O z)) (N27_1Q4.move_cut around_maps (h x))

end Member

end IGBlueprint.Lib.N27_1Q10

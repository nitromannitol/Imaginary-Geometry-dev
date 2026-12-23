import IGBlueprint.Lib.N54_2FinDefs
import IGBlueprint.Lib.N29_9FinAsm
import IGBlueprint.Lib.N29_14FinMid
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.N28_2Proof
import IGBlueprint.Lib.N29_8Plane

/-!
# Node 54.2: the second ray for a fixed first ray

`exists_fib`: the sample of two rays is disintegrated over the code of the first ray, with the data `Fibre` of 29.9 in
almost every fibre. `law_one`: a property of the chord holds almost surely for the crossing of a lens and conversely.
`law_two`: the crossings of two different lenses are independent, in the form in which one crossing is replaced by a new
chord.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N54_2Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N29_8Geo IGBlueprint.Lib.N28_4Fin
  IGBlueprint.Lib.N29_8Fin IGBlueprint.Lib.N29_8Plane IGBlueprint.Lib.N29_9Fin
open IGBlueprint.Lib.N22_1Fin (rayCode rayDecode RayPath StdAe ae_map_of_ae' measurable_rayDecode measurable_rayCode Good
  rayDecode_rayCode measurable_addIndexP)

theorem std_fib : StandardBorelSpace (RayPath × PlaneField) := by
  have : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn ⊤
  infer_instance

section
variable {Ω : Type} [MeasurableSpace Ω] {p : Seed} {P : Measure Ω} {θ : Fin 2 → ℝ} {h : Ω → PlaneField}
  {γ : Ω → Fin 2 → Ray} {e : Ω → Fin 2 → PlaneRay} {j : Ω → Fin 2 → ℤ}

/-- **The sample over the first ray.** -/
theorem exists_fib (S : N29_8Fin.Smp P p θ h γ e j) (hP : StdAe P) (hd : θ 1 - θ 0 ∈ Ioo 0 (p.r / p.σ)) :
    ∃ (Z : Ω → RayPath × (RayPath × PlaneField)) (ν : Measure RayPath) (κ : Kernel RayPath (RayPath × PlaneField)),
      IsProbabilityMeasure ν ∧ IsMarkovKernel κ ∧ Measurable Z ∧ P.map Z = ν ⊗ₘ κ ∧
      (∀ᵐ x ∂P, rayDecode (Z x).1 = e x 0 ∧ rayDecode (Z x).2.1 = nu e j x) ∧
      ∀ᵐ a ∂ν, Fibre p (θ 0) (θ 1) (rayDecode a) (κ a) := by
  have hp := S.good
  have hk := S.lt
  have hPp := S.prob
  let cd : Ω → RayPath × (RayPath × PlaneField) := fun x => (rayCode (e x 0), (rayCode (nu e j x), gr p h j x))
  have hnu : AEMeasurable (nu e j) P :=
    measurable_addIndexP.comp_aemeasurable (((S.int 1).sub (S.int 0)).prodMk (S.meas_e 1))
  have hcd : AEMeasurable cd P := (measurable_rayCode.comp_aemeasurable (S.meas_e 0)).prodMk
    ((measurable_rayCode.comp_aemeasurable hnu).prodMk
      ((measurable_shift_int p.r).comp_aemeasurable ((S.int 0).prodMk S.fam.2.2.1.1)))
  obtain ⟨Z, hZ, hZe⟩ : ∃ Z : Ω → RayPath × (RayPath × PlaneField), Measurable Z ∧ ∀ᵐ x ∂P, Z x = cd x :=
    ⟨hcd.mk _, hcd.measurable_mk, hcd.ae_eq_mk.mono fun _ h => h.symm⟩
  have hread : ∀ᵐ x ∂P, rayDecode (Z x).1 = e x 0 ∧ rayDecode (Z x).2.1 = nu e j x ∧ (Z x).2.2 = gr p h j x := by
    filter_upwards [hZe, S.nice] with x h1 h2
    rw [h1]
    exact ⟨rayDecode_rayCode (h2 0).1.full.st.1, rayDecode_rayCode (N26_1Fin.good_addIndex (h2 1).1.full.st.1 _), rfl⟩
  have : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn ⊤
  have : Nonempty (RayPath × PlaneField) := ⟨(default, 0)⟩
  have hQp : IsProbabilityMeasure (P.map Z) := (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).2 hPp
  obtain ⟨ν, κ, hν, hκ, hdis⟩ := exists_disint (P.map Z)
  have htr : ∀ {q : RayPath × (RayPath × PlaneField) → Prop}, (∀ᵐ x ∂P, q (Z x)) → ∀ᵐ a ∂ν, ∀ᵐ y ∂κ a, q (a, y) :=
    fun {q} hq => by
      have h1 := ae_map_of_ae' hZ hP (N24_2Fin.stdAe_std _) hq
      rw [hdis] at h1
      exact Measure.ae_ae_of_ae_compProd h1
  have a1 := fibre_fields (N29_5Closed.n29_5_of @N27_5Closed.n27_5 @N28_2Proof.n28_2) S hd hZ hdis (g := Prod.snd) measurable_snd (by
    filter_upwards [hZe, hread] with x b1 b2
    exact ⟨by rw [b1], b2.1, b2.2.2⟩) hP
  have a2 := htr (q := fun z => Pair p (θ 0) (θ 1) (rayDecode z.1) (rayDecode z.2.1)) (by
    filter_upwards [N29_8Geo.ae_pair (N29_2Closed.n29_1_of @N27_5Closed.n27_5 @N28_2Proof.n28_2)
      (N29_2Closed.n29_2_of @N27_5Closed.n27_5 @N28_2Proof.n28_2) hp hk S.fam hd, S.frozen, S.nice, S.nu_fine, hread]
      with x b1 b2 b3 b4 b5
    show Pair p (θ 0) (θ 1) (rayDecode (Z x).1) (rayDecode (Z x).2.1)
    rw [b5.1, b5.2.1]; exact b1 _ _ (b3 0).2 b4 b2.1 b2.2.1)
  have a3 := htr (q := fun z => ∀ l : Lens, l.based p (θ 0) (rayDecode z.1).sequence → l.scaled →
      l.transit p (θ 1) (rayDecode z.2.1).sequence = path₃ p ((θ 1 - θ 0) * p.σ) (l.field p (θ 1) z.2.2)) (by
    filter_upwards [N29_8Plane.plane_graphs_all @N27_5Closed.n27_5 @N28_2Proof.n28_2 p P _ h _ hp hk S.fam hd, S.frozen,
      hread] with x b1 b2 b3
    show ∀ l : Lens, l.based p (θ 0) (rayDecode (Z x).1).sequence → l.scaled →
      l.transit p (θ 1) (rayDecode (Z x).2.1).sequence = path₃ p ((θ 1 - θ 0) * p.σ) (l.field p (θ 1) (Z x).2.2)
    rw [b3.1, b3.2.1, b3.2.2]
    intro l hl hls
    have b4 := b1 l (by rw [b2.1]; exact hl) hls
    rw [b2.2.1, b2.2.2] at b4
    exact b4)
  have a4 := htr (q := fun z => ∃ E i, Nice E ∧ Fine E ∧ rayDecode z.2.1 = E.addIndex i) (by
    filter_upwards [hread, S.nice] with x b1 b2
    exact ⟨e x 1, j x 1 - j x 0, (b2 1).1, (b2 1).2, b1.2.1⟩)
  refine ⟨Z, ν, κ, hν, hκ, hZ, hdis, hread.mono fun x hx => ⟨hx.1, hx.2.1⟩, ?_⟩
  filter_upwards [a1, a2, a3, a4] with a b1 b2 b3 b4
  exact ⟨b1.1, b2, b4, b1.2, b3⟩

/-- An almost sure property of the sample holds in almost every fibre. -/
theorem to_fib [IsFiniteMeasure P] (hP : StdAe P) {Z : Ω → RayPath × (RayPath × PlaneField)} {ν : Measure RayPath}
    {κ : Kernel RayPath (RayPath × PlaneField)} [IsProbabilityMeasure ν] [IsMarkovKernel κ] (hZ : Measurable Z)
    (hdis : P.map Z = ν ⊗ₘ κ) {q : RayPath × (RayPath × PlaneField) → Prop} (hq : ∀ᵐ x ∂P, q (Z x)) :
    ∀ᵐ a ∂ν, ∀ᵐ y ∂κ a, q (a, y) := by
  have := std_fib
  have h1 := ae_map_of_ae' hZ hP (N24_2Fin.stdAe_std _) hq
  rw [hdis] at h1
  exact Measure.ae_ae_of_ae_compProd h1

end

variable {p : Seed} {θ φ : ℝ} {a : PlaneRay} {ρ : Measure (RayPath × PlaneField)}

/-- The chord of a lens, as a function of the field. -/
def crs (p : Seed) (θ φ : ℝ) (l : Lens) (y : RayPath × PlaneField) : Curve := path₃ p ((φ - θ) * p.σ) (l.field p φ y.2)

theorem measurable_crs (hp : p.good) (F : Fibre p θ φ a ρ) {l : Lens} (hl : l.based p θ a.sequence) :
    Measurable (crs p θ φ l) :=
  (measurable_path₃ hp _).comp ((measurable_field F.clean hl.1 φ).comp measurable_snd)

theorem crs_law (hp : p.good) (F : Fibre p θ φ a ρ) {l : Lens} (hl : l.based p θ a.sequence) :
    ρ.map (crs p θ φ l) = chordal p.q (coneWord p ((φ - θ) * p.σ)) := by
  have hm := measurable_field F.clean hl.1 φ
  have h1 := N15_6.hasLawOn_graphPath hp.1 (cone_ordered p ((φ - θ) * p.σ))
  rw [cone_field hp] at h1
  rw [← h1.2, ← (F.field.1 l hl).2, Measure.map_map hm measurable_snd]
  exact (Measure.map_map (measurable_path₃ hp _) (hm.comp measurable_snd)).symm

theorem crs_eq (F : Fibre p θ φ a ρ) {l : Lens} (hl : l.based p θ a.sequence) (hs : l.scaled) :
    ∀ᵐ y ∂ρ, l.transit p φ (rayDecode y.1).sequence = crs p θ φ l y := F.graph.mono fun _ h => h l hl hs

/-- **The law of one crossing.** -/
theorem law_one [IsProbabilityMeasure ρ] (hp : p.good) (F : Fibre p θ φ a ρ) {l : Lens} (hl : l.based p θ a.sequence)
    (hs : l.scaled) {q : Curve → Prop} (h : ∀ᵐ y ∂ρ, q (l.transit p φ (rayDecode y.1).sequence)) :
    ∀ᵐ c ∂chordal p.q (coneWord p ((φ - θ) * p.σ)), q c := by
  have := std_fib
  rw [← crs_law hp F hl]
  refine ae_map_of_ae' (measurable_crs hp F hl) (N24_2Fin.stdAe_std _) (N24_2Fin.stdAe_std _) ?_
  filter_upwards [h, crs_eq F hl hs] with y h1 h2
  rwa [← h2]

/-- Functions of independent variables have a product law. -/
theorem prod_of_indep {Ω Ω' A B C D : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace D] {μ : Measure Ω} [IsProbabilityMeasure μ] {s : Ω → Ω'} {X : Ω' → A} {Y : Ω' → B}
    {G : A → C} {K : B → D} (h : IndepFun X Y (μ.map s)) (hs : Measurable s) (hX : Measurable X) (hY : Measurable Y)
    (hG : Measurable G) (hK : Measurable K) :
    μ.map (fun y => (G (X (s y)), K (Y (s y)))) = (μ.map fun y => G (X (s y))).prod (μ.map fun y => K (Y (s y))) := by
  have : IsProbabilityMeasure (μ.map s) := (Measure.isProbabilityMeasure_map_iff hs.aemeasurable).2 inferInstance
  have h2 := (indepFun_iff_map_prod_eq_prod_map_map (hG.comp hX).aemeasurable (hK.comp hY).aemeasurable).1 (h.comp hG hK)
  rw [Measure.map_map ((hG.comp hX).prodMk (hK.comp hY)) hs, Measure.map_map (hG.comp hX) hs,
    Measure.map_map (hK.comp hY) hs] at h2
  exact h2

/-- Two lenses with different domains. -/
theorem two_of_across {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y] {P : Measure Ω} {B : Lens → Prop} {obs : Lens → Ω → Y}
    (h : AcrossLenses P B obs) {l l' : Lens} (hl' : B l') (hl : B l) (hne : l'.dom ≠ l.dom) : IndepFun (obs l') (obs l) P := by
  have h1 := h 2 ![l', l] (fun i => by fin_cases i <;> assumption) (by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij hne | exact absurd hij.symm hne)
  exact h1.indepFun (show (0 : Fin 2) ≠ 1 by decide)

/-- **The crossings of two different lenses are independent.** -/
theorem law_two [IsProbabilityMeasure ρ] (hp : p.good) (F : Fibre p θ φ a ρ) {l l' : Lens} (hl : l.based p θ a.sequence)
    (hs : l.scaled) (hl' : l'.based p θ a.sequence) (hs' : l'.scaled) (hne : l'.dom ≠ l.dom) {q : Curve → Curve → Prop}
    (h : ∀ᵐ y ∂ρ, q (l'.transit p φ (rayDecode y.1).sequence) (l.transit p φ (rayDecode y.1).sequence)) :
    ∀ᵐ y ∂ρ, ∀ᵐ c ∂chordal p.q (coneWord p ((φ - θ) * p.σ)), q (l'.transit p φ (rayDecode y.1).sequence) c := by
  have := std_fib
  have hm := measurable_field F.clean hl.1 φ
  have hm' := measurable_field F.clean hl'.1 φ
  have m1 := measurable_crs hp F hl
  have m2 := measurable_crs hp F hl'
  have hsp : IsProbabilityMeasure (ρ.map Prod.snd) :=
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance
  have hind : IndepFun (l'.field p φ : PlaneField → HField) (l.field p φ) (ρ.map Prod.snd) :=
    two_of_across F.field.2 hl' hl hne
  have hprod : ρ.map (fun y => (crs p θ φ l' y, crs p θ φ l y)) = (ρ.map (crs p θ φ l')).prod (ρ.map (crs p θ φ l)) :=
    prod_of_indep hind measurable_snd hm' hm (measurable_path₃ hp _) (measurable_path₃ hp _)
  have h1 : ∀ᵐ y ∂ρ, q (crs p θ φ l' y) (crs p θ φ l y) := by
    filter_upwards [h, crs_eq F hl hs, crs_eq F hl' hs'] with y a1 a2 a3
    rwa [← a2, ← a3]
  have h2 := ae_map_of_ae' (m2.prodMk m1) (N24_2Fin.stdAe_std _) (N24_2Fin.stdAe_std _) (p := fun z => q z.1 z.2) h1
  have hpr1 : IsProbabilityMeasure (ρ.map (crs p θ φ l)) := (Measure.isProbabilityMeasure_map_iff m1.aemeasurable).2 inferInstance
  have hpr2 : IsProbabilityMeasure (ρ.map (crs p θ φ l')) := (Measure.isProbabilityMeasure_map_iff m2.aemeasurable).2 inferInstance
  rw [hprod] at h2
  have h3 := ae_of_ae_map m2.aemeasurable (Measure.ae_ae_of_ae_prod h2)
  rw [crs_law hp F hl] at h3
  filter_upwards [h3, crs_eq F hl' hs'] with y a1 a2
  rwa [a2]

end IGBlueprint.Lib.N54_2Fin

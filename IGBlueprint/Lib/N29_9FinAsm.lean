import IGBlueprint.Lib.Stm29_2
import IGBlueprint.Lib.Stm29_1
import IGBlueprint.Lib.Stm29_5
import IGBlueprint.Lib.N29_9FinLaw
import IGBlueprint.Lib.N29_9FinMid
import IGBlueprint.Lib.N29_9FinSmp

/-!
# Node 29.9: the conditional law of the second ray on the space of the sample

`exists_middle`: for a sample of three rays on a standard space, the codes of the second ray and of the grounded field are
disintegrated over the codes of the first and of the third ray, and almost every law of the second ray is a `MiddleLaw`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N29_9Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N29_8Geo IGBlueprint.Lib.N28_4Fin
  IGBlueprint.Lib.N29_8Fin IGBlueprint.Lib.N29_8Plane
open IGBlueprint.Lib.N22_1Fin (rayCode rayDecode RayPath StdAe ae_map_of_ae' measurable_rayDecode measurable_rayCode Good
  rayDecode_rayCode measurable_addIndexP)

variable {Ω : Type} [MeasurableSpace Ω] {p : Seed} {P : Measure Ω} {θ : Fin 3 → ℝ} {h : Ω → PlaneField}
  {γ : Ω → Fin 3 → Ray} {e : Ω → Fin 3 → PlaneRay} {j : Ω → Fin 3 → ℤ}

/-- A property which holds almost surely holds on a measurable set of full measure. -/
theorem exists_good {X : Type} [MeasurableSpace X] {μ : Measure X} {R : X → Prop} (h : ∀ᵐ c ∂μ, R c) :
    ∃ S : Set X, MeasurableSet S ∧ (∀ c ∈ S, R c) ∧ ∀ᵐ c ∂μ, c ∈ S := by
  refine ⟨(toMeasurable μ {c | ¬ R c})ᶜ, (measurableSet_toMeasurable _ _).compl, fun c hc => by_contra fun hcon =>
    hc (subset_toMeasurable _ _ hcon), measure_eq_zero_iff_ae_notMem.1 ?_⟩
  rw [measure_toMeasurable]; exact ae_iff.1 h

/-- The later rays, grounded by the first ray. -/
def nu3 (e : Ω → Fin 3 → PlaneRay) (j : Ω → Fin 3 → ℤ) (k : Fin 3) (x : Ω) : PlaneRay :=
  (e x k).addIndex (j x k - j x 0)

/-- The codes of the first and of the third ray, then of the second ray and the grounded field. -/
def codes (p : Seed) (h : Ω → PlaneField) (e : Ω → Fin 3 → PlaneRay) (j : Ω → Fin 3 → ℤ) (x : Ω) :
    (RayPath × RayPath) × (RayPath × PlaneField) :=
  ((rayCode (e x 0), rayCode (nu3 e j 2 x)), (rayCode (nu3 e j 1 x), shift (h x) (-(j x 0 : ℝ) * p.r)))

theorem aem_nu3 (S : Smp3 P p θ h γ e j) (k : Fin 3) : AEMeasurable (nu3 e j k) P :=
  measurable_addIndexP.comp_aemeasurable (((S.int k).sub (S.int 0)).prodMk (S.meas_e k))

theorem aem_codes (S : Smp3 P p θ h γ e j) : AEMeasurable (codes p h e j) P :=
  ((measurable_rayCode.comp_aemeasurable (S.meas_e 0)).prodMk (measurable_rayCode.comp_aemeasurable (aem_nu3 S 2))).prodMk
    ((measurable_rayCode.comp_aemeasurable (aem_nu3 S 1)).prodMk
      ((measurable_shift_int p.r).comp_aemeasurable ((S.int 0).prodMk S.fam.2.2.1.1)))

/-- **The conditional law of the second ray on the space of the sample.** -/
theorem exists_middle (h291 : IGBlueprint.Lib.Stm.n29_1) (h292 : IGBlueprint.Lib.Stm.n29_2)
    (h295 : IGBlueprint.Lib.Stm.n29_5) (hPl : PlaneGraphs) (S : Smp3 P p θ h γ e j) (hP : StdAe P)
    (hl : 0 ≤ θ 0) (h₁ : θ 0 < θ 1) (h₂ : θ 1 < θ 2) (hr : θ 2 < p.r / p.σ) :
    ∃ (Z : Ω → (RayPath × RayPath) × (RayPath × PlaneField)) (K : Kernel (RayPath × RayPath) (RayPath × PlaneField)),
      IsMarkovKernel K ∧ Measurable Z ∧ (∀ᵐ x ∂P, Z x = codes p h e j x) ∧
      Given P (fun x => (Z x).1) (fun x => (Z x).2) K ∧
      ∀ s : RayPath → Ray, Measurable s → (∀ c n, s c n ∈ Good) → (∀ᵐ x ∂P, s (Z x).2.1 = (nu3 e j 1 x).sequence) →
        ∀ᵐ x ∂P, MiddleLaw p θ ((e x 0).sequence, (nu3 e j 2 x).sequence) ((K (Z x).1).map fun y => s y.1) := by
  have hp := S.good
  have hk := S.lt
  have hPp : IsProbabilityMeasure P := S.fam.2.1
  have hσ : 0 < p.σ := N29_2.seed_sigma_pos hp hk
  have s1 : Function.Injective ![(0 : Fin 3), 1] := by decide
  have s2 : Function.Injective ![(0 : Fin 3), 2] := by decide
  have S1 := S.pair s1
  have S2 := S.pair s2
  have hd1 : (θ ∘ ![(0 : Fin 3), 1]) 1 - (θ ∘ ![(0 : Fin 3), 1]) 0 ∈ Ioo 0 (p.r / p.σ) := by
    show θ 1 - θ 0 ∈ _; exact ⟨by linarith, by linarith⟩
  have hd2 : (θ ∘ ![(0 : Fin 3), 2]) 1 - (θ ∘ ![(0 : Fin 3), 2]) 0 ∈ Ioo 0 (p.r / p.σ) := by
    show θ 2 - θ 0 ∈ _; exact ⟨by linarith, by linarith⟩
  have hd3 : (θ 2 - θ 0) * p.σ < p.r := by
    have := hd2.2
    rwa [lt_div_iff₀ hσ] at this
  obtain ⟨Q, hQM, hQ, hQR⟩ := exists_kernel (d₂ := (θ 1 - θ 0) * p.σ) (d₃ := (θ 2 - θ 0) * p.σ) hp hk
    (mul_pos (by linarith) hσ) (mul_lt_mul_of_pos_right (by linarith) hσ) hd3
  rw [show (θ 2 - θ 0) * p.σ - (θ 1 - θ 0) * p.σ = (θ 2 - θ 1) * p.σ by ring] at hQR
  -- the good crossings
  obtain ⟨S₀, hS₀m, hS₀, hS₀a⟩ : ∃ S₀ : Set Curve, MeasurableSet S₀ ∧ (∀ c ∈ S₀, RightTraversal p.q
      ((θ 2 - θ 1) * p.σ / lam p.q - 2) ((θ 1 - θ 0) * p.σ / lam p.q - 2) c
      ((Q c).map (path₂ p ((θ 1 - θ 0) * p.σ) ((θ 2 - θ 0) * p.σ)))) ∧
      ∀ᵐ c ∂(coneHeights p ((θ 2 - θ 0) * p.σ)).law.map (path₃ p ((θ 2 - θ 0) * p.σ)), c ∈ S₀ :=
    exists_good hQR
  -- the codes
  obtain ⟨Z, hZm, hZe⟩ : ∃ Z : Ω → (RayPath × RayPath) × (RayPath × PlaneField), Measurable Z ∧
      ∀ᵐ x ∂P, Z x = codes p h e j x :=
    ⟨(aem_codes S).mk _, (aem_codes S).measurable_mk, (aem_codes S).ae_eq_mk.mono fun _ h => h.symm⟩
  have hread : ∀ᵐ x ∂P, rayDecode (Z x).1.1 = e x 0 ∧ rayDecode (Z x).1.2 = nu3 e j 2 x ∧
      rayDecode (Z x).2.1 = nu3 e j 1 x := by
    filter_upwards [hZe, S.nice] with x h1 h2
    rw [h1]
    exact ⟨rayDecode_rayCode (h2 0).1.full.st.1, rayDecode_rayCode (N26_1Fin.good_addIndex (h2 2).1.full.st.1 _),
      rayDecode_rayCode (N26_1Fin.good_addIndex (h2 1).1.full.st.1 _)⟩
  have : Nonempty (RayPath × PlaneField) := ⟨(default, 0)⟩
  have hQp : IsProbabilityMeasure (P.map Z) := (Measure.isProbabilityMeasure_map_iff hZm.aemeasurable).2 hPp
  obtain ⟨μ, K, hμ, hK, hdis⟩ := exists_disint (P.map Z)
  obtain ⟨ν, κ₂, hν, hκ, hdis'⟩ := exists_disint μ
  have hμZ : P.map (fun x => (Z x).1) = μ := by
    have h2 : (P.map Z).map Prod.fst = P.map fun x => (Z x).1 := Measure.map_map measurable_fst hZm
    rw [← h2, hdis]; exact Measure.fst_compProd μ K
  refine ⟨Z, K, hK, hZm, hZe, given_of_disint hZm hdis, fun s hs hsg hsr => ?_⟩
  -- the law of the third ray and of the field over the first ray
  set Kf : Kernel (RayPath × RayPath) PlaneField := K.map Prod.snd with hKf
  have hKfM : IsMarkovKernel Kf := Kernel.IsMarkovKernel.map K measurable_snd
  let Z₂ : Ω → RayPath × (RayPath × PlaneField) := fun x => ((Z x).1.1, ((Z x).1.2, (Z x).2.2))
  have hZ₂ : Measurable Z₂ := by fun_prop
  have hdis₂ : P.map Z₂ = ν ⊗ₘ (κ₂ ⊗ₖ Kf) := by
    rw [← Measure.compProd_assoc', ← hdis', hKf, Measure.compProd_map measurable_snd, ← hdis,
      Measure.map_map (by fun_prop) hZm, Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  have htr : ∀ {q : RayPath × (RayPath × PlaneField) → Prop}, (∀ᵐ x ∂P, q (Z₂ x)) →
      ∀ᵐ a ∂ν, ∀ᵐ y ∂(κ₂ ⊗ₖ Kf) a, q (a, y) := fun {q} hq => by
    have h1 := ae_map_of_ae' hZ₂ hP (N24_2Fin.stdAe_std _) hq
    rw [hdis₂] at h1
    exact Measure.ae_ae_of_ae_compProd h1
  have hpairs : ∀ᵐ x ∂P, Pair p (θ 0) (θ 2) (e x 0) (nu3 e j 2 x) := by
    filter_upwards [N29_8Geo.ae_pair h291 h292 hp hk S2.fam hd2, S2.frozen, S.nice, S2.nu_fine] with x a1 a2 a3 a4
    exact a1 _ _ (a3 0).2 a4 a2.1 a2.2.1
  have hgraph : ∀ᵐ x ∂P, ∀ l : Lens, l.based p (θ 0) (e x 0).sequence → l.scaled →
      l.transit p (θ 2) (nu3 e j 2 x).sequence =
        path₃ p ((θ 2 - θ 0) * p.σ) (l.field p (θ 2) (shift (h x) (-(j x 0 : ℝ) * p.r))) := by
    filter_upwards [hPl p P _ h _ hp hk S2.fam hd2, S2.frozen] with x a1 a2 l hl hls
    have a3 := a1 l (by rw [a2.1]; exact hl) hls
    rw [a2.2.1, a2.2.2] at a3
    exact a3
  have hfib : ∀ᵐ a ∂ν, Fibre p (θ 0) (θ 2) (rayDecode a) ((κ₂ ⊗ₖ Kf) a) := by
    have a1 := fibre_fields h295 S2 hd2 hZ₂ hdis₂ (g := Prod.snd) measurable_snd (by
      filter_upwards [hZe, hread] with x b1 b2
      exact ⟨by show (Z x).1.1 = _; rw [b1]; rfl, b2.1, by show (Z x).2.2 = _; rw [b1]; rfl⟩) hP
    have a2 := htr (q := fun z => Pair p (θ 0) (θ 2) (rayDecode z.1) (rayDecode z.2.1)) (by
      filter_upwards [hread, hpairs] with x b1 b2
      show Pair p (θ 0) (θ 2) (rayDecode (Z x).1.1) (rayDecode (Z x).1.2)
      rw [b1.1, b1.2.1]; exact b2)
    have a3 := htr (q := fun z => ∃ E i, Nice E ∧ Fine E ∧ rayDecode z.2.1 = E.addIndex i) (by
      filter_upwards [hread, S.nice] with x b1 b2
      exact ⟨e x 2, _, (b2 2).1, (b2 2).2, b1.2.1⟩)
    have a4 := htr (q := fun z => ∀ l : Lens, l.based p (θ 0) (rayDecode z.1).sequence → l.scaled →
        l.transit p (θ 2) (rayDecode z.2.1).sequence = path₃ p ((θ 2 - θ 0) * p.σ) (l.field p (θ 2) z.2.2)) (by
      filter_upwards [hread, hgraph, hZe] with x b1 b2 b3
      show ∀ l : Lens, l.based p (θ 0) (rayDecode (Z x).1.1).sequence → l.scaled →
        l.transit p (θ 2) (rayDecode (Z x).1.2).sequence = path₃ p ((θ 2 - θ 0) * p.σ) (l.field p (θ 2) (Z x).2.2)
      rw [b1.1, b1.2.1, b3]; exact b2)
    filter_upwards [a1, a2, a3, a4] with a b1 b2 b3 b4
    exact ⟨b1.1, b2, b3, b1.2, b4⟩
  -- all choices of lenses
  have hall := all_tuples (θ := θ 0) (φ := θ 2) hasCode (ν := ν) (κ₂ := κ₂) (Kf := Kf) (Q := Q) hS₀m
    (hfib.mono fun a ha => ha.clean) (by
      rw [← hdis', ← hμZ]
      refine ae_map_of_ae' (measurable_fst.comp hZm) hP (N24_2Fin.stdAe_std _) ?_
      filter_upwards [hread, hpairs] with x b1 b2
      show Pair p (θ 0) (θ 2) (rayDecode (Z x).1.1) (rayDecode (Z x).1.2)
      rw [b1.1, b1.2.1]; exact b2)
    (hfib.mono fun a ha N l hl hinj => fibre_tuples ha hp hQ hS₀a l hl hinj)
  rw [← hdis', ← hμZ] at hall
  -- the graphs of the second ray
  have hmid : ∀ᵐ z ∂μ, ∀ᵐ y ∂K z, ∀ l : Lens, l.based p (θ 0) (rayDecode z.1).sequence → l.scaled →
      l.transit p (θ 1) (s y.1) = graphPath p.q (coneWord p ((θ 1 - θ 0) * p.σ)) (l.field p (θ 1) y.2) := by
    have h1 : ∀ᵐ z ∂P.map Z, ∀ l : Lens, l.based p (θ 0) (rayDecode z.1.1).sequence → l.scaled →
        l.transit p (θ 1) (s z.2.1) = graphPath p.q (coneWord p ((θ 1 - θ 0) * p.σ)) (l.field p (θ 1) z.2.2) := by
      refine ae_map_of_ae' hZm hP (N24_2Fin.stdAe_std _) ?_
      filter_upwards [hPl p P _ h _ hp hk S1.fam hd1, S1.frozen, hread, hsr, hZe] with x a1 a2 a3 a4 a5 l hl hls
      rw [a3.1] at hl
      have a6 := a1 l (by rw [a2.1]; exact hl) hls
      rw [a2.2.1, a2.2.2] at a6
      rw [a4, a5]; exact a6
    rw [hdis] at h1
    exact Measure.ae_ae_of_ae_compProd h1
  rw [← hμZ] at hmid
  have hf1 : Measurable fun x => (Z x).1 := measurable_fst.comp hZm
  filter_upwards [ae_of_ae_map hf1.aemeasurable hall, ae_of_ae_map hf1.aemeasurable hmid, hread,
    ae_of_ae_map hf1.aemeasurable (hμZ ▸ hdis' ▸ ae_fst (hfib.mono fun a ha => ha.clean))] with x a1 a2 a3 a4
  have a5 := middle_of hp θ (Kf := Kf) (Q := Q) (S := S₀) (z := (Z x).1) a4 hS₀ a1 (J₀ := K (Z x).1)
    (Kernel.map_apply _ measurable_snd _).symm hs hsg a2
  rw [a3.1, a3.2.1] at a5
  exact a5

end IGBlueprint.Lib.N29_9Fin

import IGBlueprint.Lib.Stm29_1
import IGBlueprint.Lib.Stm29_2
import IGBlueprint.Lib.Stm29_5
import IGBlueprint.Lib.N29_9FinAsm
import IGBlueprint.Lib.N4_5ConditionalAll

/-!
# Node 40.4: the conditional law of the grounded field given two rays

`pocket_kernel`: a kernel of the field in one lens given the path in it, with independent fields in the pockets of the path.
`two_tuples`: given the codes of two rays, the fields of the lenses are independent, each with this kernel at its crossing.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N29_8Geo IGBlueprint.Lib.N28_4Fin
  IGBlueprint.Lib.N29_8Fin IGBlueprint.Lib.N29_8Plane IGBlueprint.Lib.N29_9Fin
open IGBlueprint.Lib.N22_1Fin (rayCode rayDecode RayPath StdAe ae_map_of_ae' measurable_rayDecode measurable_rayCode Good rayDecode_rayCode measurable_addIndexP)

/-- **The kernel of one lens, with independent pockets.** -/
theorem pocket_kernel {p : Seed} {d : ℝ} (hp : p.good) (hk : p.q < 4) (h0 : 0 < d) (h1 : d < p.r) :
    ∃ Q : Kernel Curve HField, IsMarkovKernel Q ∧
      (coneHeights p d).law.map (fun g => (path₃ p d g, g)) = (coneHeights p d).law.map (path₃ p d) ⊗ₘ Q ∧
      ∀ᵐ c ∂(coneHeights p d).law.map (path₃ p d), PocketFields p.q (coneWord p d) c (Q c) := by
  have hP := cone_prob hp d
  set H := (coneHeights p d).law with hH
  have hm3 := measurable_path₃ hp d
  have hZ : Measurable fun g : HField => (path₃ p d g, g) := hm3.prodMk measurable_id
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hZp : IsProbabilityMeasure (H.map fun g : HField => (path₃ p d g, g)) :=
    (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).2 inferInstance
  have : Nonempty HField := ⟨0⟩
  obtain ⟨ν, Q, hν, hQ, hdis⟩ := N29_8Plane.exists_disint (H.map fun g : HField => (path₃ p d g, g))
  have hν' : H.map (path₃ p d) = ν := by
    have h3 : (H.map fun g : HField => (path₃ p d g, g)).map Prod.fst = H.map (path₃ p d) := Measure.map_map measurable_fst hZ
    rw [← h3, hdis]; exact Measure.fst_compProd ν Q
  refine ⟨Q, hQ, by rw [hν']; exact hdis, ?_⟩
  have he : paired p.q (coneWord p d) = H.map fun g : HField => (path₃ p d g, g) := by
    rw [paired_eq hp.1 (cone_ordered p _), cone_field hp]; rfl
  obtain ⟨K, hK, hKr⟩ := N4_5ConditionalAll.C2 (k := p.q) (w := coneWord p d) ⟨hp.1, hk.le⟩ (N5_2.ready_of_legal (cone_legal hp h0 h1))
  rw [he] at hK hKr
  have g2 := N73_1Fin.given_pull hZ.aemeasurable hK
  have g3 := N27_1Fin.given_unique g2 (N29_8Plane.given_of_disint hZ hdis) (N24_2Fin.stdAe_std _)
  have h3 : (H.map fun g : HField => (path₃ p d g, g)).map Prod.fst = H.map (path₃ p d) := Measure.map_map measurable_fst hZ
  rw [h3] at hKr
  have g4 := N22_1Fin.ae_map_of_ae' (p := fun c => K c = Q c) hm3 (N24_2Fin.stdAe_std H) (N24_2Fin.stdAe_std _) g3
  filter_upwards [g4, hKr] with c h5 h6
  rw [← h5]; exact h6

variable {Ω : Type} [MeasurableSpace Ω] {p : Seed} {P : Measure Ω} {θ : Fin 2 → ℝ} {h : Ω → PlaneField}
  {γ : Ω → Fin 2 → Ray} {e : Ω → Fin 2 → PlaneRay} {j : Ω → Fin 2 → ℤ}

/-- The codes of the two rays and the grounded field. -/
def codes₂ (p : Seed) (h : Ω → PlaneField) (e : Ω → Fin 2 → PlaneRay) (j : Ω → Fin 2 → ℤ) (x : Ω) :
    (RayPath × RayPath) × PlaneField := ((rayCode (e x 0), rayCode (nu e j x)), gr p h j x)

theorem aem_nu (S : Smp P p θ h γ e j) : AEMeasurable (nu e j) P :=
  measurable_addIndexP.comp_aemeasurable (((S.int 1).sub (S.int 0)).prodMk (S.meas_e 1))

theorem aem_gr (S : Smp P p θ h γ e j) : AEMeasurable (gr p h j) P :=
  (measurable_shift_int p.r).comp_aemeasurable ((S.int 0).prodMk S.meas_h)

theorem aem_codes₂ (S : Smp P p θ h γ e j) : AEMeasurable (codes₂ p h e j) P :=
  ((measurable_rayCode.comp_aemeasurable (S.meas_e 0)).prodMk (measurable_rayCode.comp_aemeasurable (aem_nu S))).prodMk (aem_gr S)

/-- **The fields of the lenses given the two rays.** -/
theorem two_tuples (h291 : IGBlueprint.Lib.Stm.n29_1) (h292 : IGBlueprint.Lib.Stm.n29_2)
    (h295 : IGBlueprint.Lib.Stm.n29_5) (hPl : PlaneGraphs) (S : Smp P p θ h γ e j) (hP : StdAe P)
    (hd : θ 1 - θ 0 ∈ Ioo 0 (p.r / p.σ)) {Q : Kernel Curve HField} [IsMarkovKernel Q]
    (hQ : (coneHeights p ((θ 1 - θ 0) * p.σ)).law.map (fun g => (path₃ p ((θ 1 - θ 0) * p.σ) g, g)) =
        (coneHeights p ((θ 1 - θ 0) * p.σ)).law.map (path₃ p ((θ 1 - θ 0) * p.σ)) ⊗ₘ Q)
    {S₀ : Set Curve} (hS₀m : MeasurableSet S₀)
    (hS₀a : ∀ᵐ c ∂(coneHeights p ((θ 1 - θ 0) * p.σ)).law.map (path₃ p ((θ 1 - θ 0) * p.σ)), c ∈ S₀) :
    ∃ (Z : Ω → (RayPath × RayPath) × PlaneField) (K : Kernel (RayPath × RayPath) PlaneField),
      IsMarkovKernel K ∧ Measurable Z ∧ (∀ᵐ x ∂P, Z x = codes₂ p h e j x) ∧
      Given P (fun x => (Z x).1) (fun x => (Z x).2) K ∧
      ∀ᵐ x ∂P, rayDecode (Z x).1.1 = e x 0 ∧ rayDecode (Z x).1.2 = nu e j x ∧ Clean (e x 0) ∧
        Pair p (θ 0) (θ 1) (e x 0) (nu e j x) ∧
        ∀ (N : ℕ) (l : Fin N → Lens), (∀ i, (l i).based p (θ 0) (e x 0).sequence ∧ (l i).scaled) →
          Function.Injective (Lens.dom ∘ l) → Tuples p (θ 1) K Q S₀ (Z x).1 l := by
  have hp := S.good
  have hk := S.lt
  have hPp : IsProbabilityMeasure P := S.prob
  obtain ⟨Z, hZm, hZe⟩ : ∃ Z : Ω → (RayPath × RayPath) × PlaneField, Measurable Z ∧ ∀ᵐ x ∂P, Z x = codes₂ p h e j x :=
    ⟨(aem_codes₂ S).mk _, (aem_codes₂ S).measurable_mk, (aem_codes₂ S).ae_eq_mk.mono fun _ h => h.symm⟩
  have hread : ∀ᵐ x ∂P, rayDecode (Z x).1.1 = e x 0 ∧ rayDecode (Z x).1.2 = nu e j x := by
    filter_upwards [hZe, S.nice] with x h1 h2
    rw [h1]
    exact ⟨rayDecode_rayCode (h2 0).1.full.st.1, rayDecode_rayCode (N26_1Fin.good_addIndex (h2 1).1.full.st.1 _)⟩
  have : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn ⊤
  have : Nonempty PlaneField := ⟨0⟩
  have hQp : IsProbabilityMeasure (P.map Z) := (Measure.isProbabilityMeasure_map_iff hZm.aemeasurable).2 hPp
  obtain ⟨μ, K, hμ, hK, hdis⟩ := exists_disint (P.map Z)
  obtain ⟨ν, κ₂, hν, hκ, hdis'⟩ := exists_disint μ
  have hμZ : P.map (fun x => (Z x).1) = μ := by
    have h2 : (P.map Z).map Prod.fst = P.map fun x => (Z x).1 := Measure.map_map measurable_fst hZm
    rw [← h2, hdis]; exact Measure.fst_compProd μ K
  refine ⟨Z, K, hK, hZm, hZe, given_of_disint hZm hdis, ?_⟩
  let Z₂ : Ω → RayPath × (RayPath × PlaneField) := fun x => ((Z x).1.1, ((Z x).1.2, (Z x).2))
  have hZ₂ : Measurable Z₂ := by fun_prop
  have hdis₂ : P.map Z₂ = ν ⊗ₘ (κ₂ ⊗ₖ K) := by
    rw [← Measure.compProd_assoc', ← hdis', ← hdis, Measure.map_map (by fun_prop) hZm]
    rfl
  have htr : ∀ {q : RayPath × (RayPath × PlaneField) → Prop}, (∀ᵐ x ∂P, q (Z₂ x)) →
      ∀ᵐ a ∂ν, ∀ᵐ y ∂(κ₂ ⊗ₖ K) a, q (a, y) := fun {q} hq => by
    have h1 := ae_map_of_ae' hZ₂ hP (N24_2Fin.stdAe_std _) hq
    rw [hdis₂] at h1
    exact Measure.ae_ae_of_ae_compProd h1
  have hpairs : ∀ᵐ x ∂P, Pair p (θ 0) (θ 1) (e x 0) (nu e j x) := by
    filter_upwards [N29_8Geo.ae_pair h291 h292 hp hk S.fam hd, S.frozen, S.nice, S.nu_fine] with x a1 a2 a3 a4
    exact a1 _ _ (a3 0).2 a4 a2.1 a2.2.1
  have hgraph : ∀ᵐ x ∂P, ∀ l : Lens, l.based p (θ 0) (e x 0).sequence → l.scaled →
      l.transit p (θ 1) (nu e j x).sequence = path₃ p ((θ 1 - θ 0) * p.σ) (l.field p (θ 1) (gr p h j x)) := by
    filter_upwards [hPl p P θ h γ hp hk S.fam hd, S.frozen] with x a1 a2 l hl hls
    have a3 := a1 l (by rw [a2.1]; exact hl) hls
    rw [a2.2.1, a2.2.2] at a3
    exact a3
  have hfib : ∀ᵐ a ∂ν, Fibre p (θ 0) (θ 1) (rayDecode a) ((κ₂ ⊗ₖ K) a) := by
    have a1 := fibre_fields h295 S hd hZ₂ hdis₂ (g := Prod.snd) measurable_snd (by
      filter_upwards [hZe, hread] with x b1 b2
      exact ⟨by show (Z x).1.1 = _; rw [b1]; rfl, b2.1, by show (Z x).2 = _; rw [b1]; rfl⟩) hP
    have a2 := htr (q := fun z => Pair p (θ 0) (θ 1) (rayDecode z.1) (rayDecode z.2.1)) (by
      filter_upwards [hread, hpairs] with x b1 b2
      show Pair p (θ 0) (θ 1) (rayDecode (Z x).1.1) (rayDecode (Z x).1.2)
      rw [b1.1, b1.2]; exact b2)
    have a3 := htr (q := fun z => ∃ E i, Nice E ∧ Fine E ∧ rayDecode z.2.1 = E.addIndex i) (by
      filter_upwards [hread, S.nice] with x b1 b2
      exact ⟨e x 1, _, (b2 1).1, (b2 1).2, b1.2⟩)
    have a4 := htr (q := fun z => ∀ l : Lens, l.based p (θ 0) (rayDecode z.1).sequence → l.scaled →
        l.transit p (θ 1) (rayDecode z.2.1).sequence = path₃ p ((θ 1 - θ 0) * p.σ) (l.field p (θ 1) z.2.2)) (by
      filter_upwards [hread, hgraph, hZe] with x b1 b2 b3
      show ∀ l : Lens, l.based p (θ 0) (rayDecode (Z x).1.1).sequence → l.scaled →
        l.transit p (θ 1) (rayDecode (Z x).1.2).sequence = path₃ p ((θ 1 - θ 0) * p.σ) (l.field p (θ 1) (Z x).2)
      rw [b1.1, b1.2, b3]; exact b2)
    filter_upwards [a1, a2, a3, a4] with a b1 b2 b3 b4
    exact ⟨b1.1, b2, b3, b1.2, b4⟩
  have hall := all_tuples (θ := θ 0) (φ := θ 1) hasCode (ν := ν) (κ₂ := κ₂) (Kf := K) (Q := Q) hS₀m
    (hfib.mono fun a ha => ha.clean) (by
      rw [← hdis', ← hμZ]
      refine ae_map_of_ae' (measurable_fst.comp hZm) hP (N24_2Fin.stdAe_std _) ?_
      filter_upwards [hread, hpairs] with x b1 b2
      show Pair p (θ 0) (θ 1) (rayDecode (Z x).1.1) (rayDecode (Z x).1.2)
      rw [b1.1, b1.2]; exact b2)
    (hfib.mono fun a ha N l hl hinj => fibre_tuples ha hp hQ hS₀a l hl hinj)
  rw [← hdis', ← hμZ] at hall
  have hf1 : Measurable fun x => (Z x).1 := measurable_fst.comp hZm
  filter_upwards [ae_of_ae_map hf1.aemeasurable hall, hread, hpairs,
    ae_of_ae_map hf1.aemeasurable (hμZ ▸ hdis' ▸ ae_fst (hfib.mono fun a ha => ha.clean))] with x a1 a3 a5 a4
  refine ⟨a3.1, a3.2, a3.1 ▸ a4, a5, fun N l hl hi => a1 N l (by rw [a3.1]; exact hl) hi⟩

end IGBlueprint.Lib.N40_4Fin

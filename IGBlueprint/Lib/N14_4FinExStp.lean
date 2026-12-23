import IGBlueprint.Lib.N14_4FinExGen
import IGBlueprint.Lib.N14_4FinExFib
import IGBlueprint.Lib.N14_4FinExKer

/-!
# Node 14.4: one more path on the right

`Two`: the data of the joint law of an ordered stack for `up w` and of a new last path, seen from the paths before the last one.
`two_of_law`: these data exist. `exists_step`: from an ordered law for `up w` an ordered law for `w` with one path more.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N14_4FinEx
open IGBlueprint IGBlueprint.Lib.N14_4 IGBlueprint.Lib.N14_1FinTst IGBlueprint.Lib.N14_4FinPr

section abs
variable {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

/-- A law on pairs from its first marginal and its conditional law. -/
theorem eq_compProd [StandardBorelSpace Y] [StandardBorelSpace Z] [Nonempty Z] {P : Measure (Y × Z)} [IsProbabilityMeasure P]
    {K : Y → Measure Z} (h : Given P Prod.fst Prod.snd K) (κ : Kernel Y Z) [IsMarkovKernel κ] (e : ∀ᵐ y ∂P.map Prod.fst, κ y = K y) :
    P = P.map Prod.fst ⊗ₘ κ := by
  have : IsProbabilityMeasure (P.map Prod.fst) := (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
  have h1 := N14_1.given_kernel_congr h (e.mono fun _ h => h.symm)
  have h2 := map_pair_eq_of_given h1 (given_compProd (P.map Prod.fst) κ) (Measure.fst_compProd _ _).symm
  have e1 : (fun ω : Y × Z => (ω.1, ω.2)) = id := rfl
  rwa [e1, Measure.map_id, Measure.map_id] at h2

theorem kernel_pair (κ : Kernel X Y) [IsMarkovKernel κ] (η : Kernel Y Z) [IsMarkovKernel η] (x : X) :
    (κ ⊗ₖ (η.comap Prod.snd measurable_snd)) x = κ x ⊗ₘ η := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [Kernel.lintegral_compProd _ _ _ hf, Measure.lintegral_compProd hf]
  rfl

/-- The change of the order of two extensions. -/
theorem swap_ext {W : Type} [MeasurableSpace W] {ν : Measure W} [IsProbabilityMeasure ν] {F : W → X} {G : W → Y}
    (hF : Measurable F) (hG : Measurable G) (κ : Kernel X Y) [IsMarkovKernel κ] (η : Kernel Y Z) [IsMarkovKernel η]
    (h : ν.map (fun a => (F a, G a)) = ν.map F ⊗ₘ κ) :
    (ν ⊗ₘ (η.comap G hG)).map (fun p => (F p.1, (G p.1, p.2))) = ν.map F ⊗ₘ (κ ⊗ₖ (η.comap Prod.snd measurable_snd)) := by
  have : IsProbabilityMeasure (ν.map F) := (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).2 inferInstance
  have hm : Measurable fun p : W × Z => (F p.1, (G p.1, p.2)) :=
    (hF.comp measurable_fst).prodMk ((hG.comp measurable_fst).prodMk measurable_snd)
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hg : Measurable fun q : X × Y => ∫⁻ z, f (q.1, (q.2, z)) ∂η q.2 := by
    have : Measurable (Function.uncurry fun (q : X × Y) (z : Z) => f (q.1, (q.2, z))) :=
      hf.comp ((measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    exact this.lintegral_kernel_prod_right' (κ := η.comap Prod.snd measurable_snd)
  have hf' : Measurable fun p : W × Z => f (F p.1, (G p.1, p.2)) := hf.comp hm
  rw [lintegral_map hf hm, Measure.lintegral_compProd hf', Measure.lintegral_compProd hf]
  have e := lintegral_map (μ := ν) hg (hF.prodMk hG)
  rw [h, Measure.lintegral_compProd hg] at e
  refine e.symm.trans (lintegral_congr fun x => ?_)
  have hfx : Measurable fun b : Y × Z => f (x, b) := hf.comp measurable_prodMk_left
  rw [Kernel.lintegral_compProd _ _ _ hfx]
  rfl

/-- A conditional law on a finer space. -/
theorem given_unmap {W W' : Type} [MeasurableSpace W] [MeasurableSpace W'] {P : Measure W} {Φ : W → W'} (hΦ : Measurable Φ)
    {A : W' → X} {B : W' → Y} (hA : Measurable A) (hB : Measurable B) {K : X → Measure Y} (h : Given (P.map Φ) A B K) :
    Given P (A ∘ Φ) (B ∘ Φ) K := by
  obtain ⟨-, -, h3, h4, h5⟩ := h
  have hm : (P.map Φ).map A = P.map (A ∘ Φ) := Measure.map_map hA hΦ
  refine ⟨(hA.comp hΦ).aemeasurable, (hB.comp hΦ).aemeasurable, hm ▸ h3, hm ▸ h4, fun S T hS hT => ?_⟩
  have hST : MeasurableSet {z | A z ∈ S ∧ B z ∈ T} := (hA hS).inter (hB hT)
  have h6 := h5 S T hS hT
  rw [Measure.map_apply hΦ hST, Measure.restrict_map hΦ (hA hS)] at h6
  have hK : AEMeasurable (fun z => K (A z) T) ((P.restrict (Φ ⁻¹' (A ⁻¹' S))).map Φ) := by
    rw [← Measure.restrict_map hΦ (hA hS)]
    exact ((Measure.measurable_coe hT).comp_aemeasurable (h3.comp_measurable hA)).mono_measure Measure.restrict_le_self
  rw [lintegral_map' hK hΦ.aemeasurable] at h6
  exact h6

end abs

variable {n : ℕ} {k : ℝ} {w : Word}

/-- The joint law of the paths before the last two, and of the last two. -/
structure Two (k : ℝ) (w : Word) (n : ℕ) (L : Measure ((Fin (n+1) → Curve) × (Curve × Curve))) : Prop where
  order : ∀ᵐ ω ∂L, OrderedPair (ω.1 (Fin.last n)) ω.2.1 ∧ OrderedPair ω.2.1 ω.2.2
  pen : Given L (fun ω => (ω.1, ω.2.2)) (fun ω => ω.2.1) (fun q => shoreLaw k w (q.1 (Fin.last n)) q.2 false false)

/-- The pair right of `c` from the two right kernels. -/
theorem fib_two (H : H141 k) (hk : ordinary k) (hw : w.legal) {κ' κ : Kernel Curve Curve} [IsMarkovKernel κ'] [IsMarkovKernel κ]
    (hκ' : ∀ c, Lft c → κ' c = shoreLaw k (up w) c (alongRay .right) false true)
    (hκ : ∀ c, Lft c → κ c = shoreLaw k w c (alongRay .right) false true) {c : Curve} (hc : Lft c) :
    (∀ᵐ z ∂(κ' c ⊗ₘ κ), OrderedPair c z.1 ∧ OrderedPair z.1 z.2) ∧
      Given (κ' c ⊗ₘ κ) Prod.snd Prod.fst (fun y => shoreLaw k w c y false false) := by
  obtain ⟨P, hP, h1, h2, h3, h4⟩ := fib_of H hk hw hc
  have h5 := eq_compProd h4 κ (AeFactor.ae_map_of_ae measurable_fst (h2.mono fun z hz => hκ _ (lft_of hz.2.2)))
  rw [h1, ← hκ' c hc] at h5
  rw [← h5]
  exact ⟨h2.mono fun z hz => ⟨hz.1, hz.2.2⟩, h3⟩

theorem measurable_lst (n : ℕ) : Measurable fun x : Fin (n+1) → Curve => x (Fin.last n) := measurable_pi_apply _

theorem measurableSet_two {X : Type} [MeasurableSpace X] {l : X → Curve} (hl : Measurable l) :
    MeasurableSet {ω : X × (Curve × Curve) | OrderedPair (l ω.1) ω.2.1 ∧ OrderedPair ω.2.1 ω.2.2} :=
  (measurableSet_ordered.preimage ((hl.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))).inter
    (measurableSet_ordered.preimage measurable_snd)

theorem glue_order {X : Type} [MeasurableSpace X] {l : X → Curve} (hl : Measurable l) {m : Measure X} [IsProbabilityMeasure m]
    (β : Kernel X (Curve × Curve)) [IsMarkovKernel β]
    (h1 : ∀ᵐ x ∂m, ∀ᵐ z ∂β x, OrderedPair (l x) z.1 ∧ OrderedPair z.1 z.2) :
    ∀ᵐ ω ∂(m ⊗ₘ β), OrderedPair (l ω.1) ω.2.1 ∧ OrderedPair ω.2.1 ω.2.2 :=
  Measure.ae_compProd_of_ae_ae (measurableSet_two hl) h1

theorem glue_pen {X : Type} [MeasurableSpace X] [StandardBorelSpace X] (hk : ordinary k) {l : X → Curve} (hl : Measurable l)
    {m : Measure X} [IsProbabilityMeasure m] (β : Kernel X (Curve × Curve)) [IsMarkovKernel β]
    (h1 : ∀ᵐ x ∂m, ∀ᵐ z ∂β x, OrderedPair (l x) z.1 ∧ OrderedPair z.1 z.2)
    (h2 : ∀ᵐ x ∂m, Given (β x) Prod.snd Prod.fst (fun y => shoreLaw k w (l x) y false false)) :
    Given (m ⊗ₘ β) (fun ω => (ω.1, ω.2.2)) (fun ω => ω.2.1) (fun q => shoreLaw k w (l q.1) q.2 false false) := by
  have hA : AEMeasurable (fun ω : X × (Curve × Curve) => shoreLaw k w (l ω.1) ω.2.2 false false) (m ⊗ₘ β) := by
    have a1 : Measurable fun ω : X × (Curve × Curve) => ω.2.1 := measurable_fst.comp measurable_snd
    have a2 : Measurable fun ω : X × (Curve × Curve) => l ω.1 := hl.comp measurable_fst
    have a3 : Measurable fun ω : X × (Curve × Curve) => ω.2.2 := measurable_snd.comp measurable_snd
    have a4 := glue_order hl β h1
    have a5 := inner_aem (w := w) hk a1 a2 a3 a4
    exact a5
  exact given_of_fib (K := fun q : X × Curve => shoreLaw k w (l q.1) q.2 false false) β hA h2

theorem init_lft {v : Word} {ν : Measure (Fin (n+2) → Curve)} (hν : OrderedLaw k v ν) :
    ∀ᵐ x ∂ν.map (Fin.init : (Fin (n+2) → Curve) → Fin (n+1) → Curve), Lft (x (Fin.last n)) := by
  have := hν.1
  exact AeFactor.ae_map_of_ae (measurable_init (n+1)) (hν.2.1.mono fun _ ha =>
    lft_of (ha (Fin.last n).castSucc (Fin.last (n+1)) (Fin.castSucc_lt_last _)))

theorem init_pair {v : Word} {ν : Measure (Fin (n+2) → Curve)} (hν : OrderedLaw k v ν) (κ' : Kernel Curve Curve) [IsMarkovKernel κ']
    (hκ' : ∀ c, Lft c → κ' c = shoreLaw k v c (alongRay .right) false true) :
    ν.map (fun a : Fin (n+2) → Curve => ((Fin.init a : Fin (n+1) → Curve), a (Fin.last (n+1)))) =
      ν.map Fin.init ⊗ₘ (κ'.comap _ (measurable_lst n)) := by
  have := hν.1
  have : IsProbabilityMeasure (ν.map (Fin.init : (Fin (n+2) → Curve) → Fin (n+1) → Curve)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_init (n+1)).aemeasurable).2 inferInstance
  have h1 := N14_1.given_kernel_congr (given_last_of_ordered hν) ((init_lft hν).mono fun x hx => (hκ' _ hx).symm)
  have h2 := map_pair_eq_of_given h1 (given_compProd (ν.map Fin.init) (κ'.comap _ (measurable_lst n))) (Measure.fst_compProd _ _).symm
  exact h2.trans Measure.map_id

theorem two_of_law (H : H141 k) (hk : ordinary k) (hw : w.legal) {ν : Measure (Fin (n+2) → Curve)} (hν : OrderedLaw k (up w) ν)
    (κ : Kernel Curve Curve) [IsMarkovKernel κ] (hκ : ∀ c, Lft c → κ c = shoreLaw k w c (alongRay .right) false true) :
    Two k w n ((ν ⊗ₘ (κ.comap _ (measurable_lst (n+1)))).map
      (fun p => ((Fin.init p.1 : Fin (n+1) → Curve), (p.1 (Fin.last (n+1)), p.2)))) := by
  have := hν.1
  have : IsProbabilityMeasure (ν.map (Fin.init : (Fin (n+2) → Curve) → Fin (n+1) → Curve)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_init (n+1)).aemeasurable).2 inferInstance
  obtain ⟨κ', hκp, hκ'⟩ := exists_right_kernel hk (legal_add_right_two hw)
  rw [swap_ext (measurable_init (n+1)) (measurable_lst (n+1)) (κ'.comap _ (measurable_lst n)) κ (init_pair hν κ' hκ')]
  have key : ∀ x : Fin (n+1) → Curve, ((κ'.comap _ (measurable_lst n)) ⊗ₖ (κ.comap Prod.snd measurable_snd)) x =
      κ' (x (Fin.last n)) ⊗ₘ κ := fun x => kernel_pair _ κ x
  have h1 := (init_lft hν).mono fun x hx => (key x).symm ▸ fib_two H hk hw hκ' hκ hx
  exact ⟨glue_order (measurable_lst n) _ (h1.mono fun x hx => hx.1), glue_pen hk (measurable_lst n) _ (h1.mono fun x hx => hx.1)
    (h1.mono fun x hx => hx.2)⟩

end IGBlueprint.Lib.N14_4FinEx

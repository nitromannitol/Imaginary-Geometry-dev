import MoT.S09B2BK
import MoT.S04L5
import MoT.S09B1

/-!
# Piece 9b2b, part L: the coupling (`12-inward.tex` lines 44 to 70)

On `Big` = modes at the cut, radial sample, lateral field, one uniform variable: for every level the glued field has the law of `k = ofStrip H`; the wedge field
is one field for all levels. `coupling`: along a subsequence of any sequence of levels the samples satisfy `Close`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical unitInterval

namespace MoT.S09B2B

open Anc Anc6 Sk09 S03F3 S03F5 S09D2 S03S2

variable {γ d : ℝ}

/-! ## Three products along one subsequence -/

/-- `C` are finite variables of one law, `z` tends to zero. -/
structure TightSmall {X : Type} [MeasurableSpace X] (μ : Measure X) (C z : ℕ → X → ℝ≥0∞) : Prop where
  measC : ∀ j, Measurable (C j)
  law : ∀ i j, μ.map (C i) = μ.map (C j)
  fin : ∀ j, ∀ᵐ x ∂μ, C j x < ⊤
  measZ : ∀ j, Measurable (z j)
  zero : ∀ᵐ x ∂μ, Tendsto (fun j => z j x) atTop (𝓝 0)

theorem TightSmall.sub {X : Type} [MeasurableSpace X] {μ : Measure X} {C z : ℕ → X → ℝ≥0∞} (h : TightSmall μ C z) {ns : ℕ → ℕ} (hn : StrictMono ns) :
    TightSmall μ (fun i => C (ns i)) fun i => z (ns i) :=
  ⟨fun _ => h.measC _, fun _ _ => h.law _ _, fun _ => h.fin _, fun _ => h.measZ _, h.zero.mono fun _ hx => hx.comp hn.tendsto_atTop⟩

theorem three_sub {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {C₁ z₁ C₂ z₂ C₃ z₃ : ℕ → X → ℝ≥0∞} (h₁ : TightSmall μ C₁ z₁)
    (h₂ : TightSmall μ C₂ z₂) (h₃ : TightSmall μ C₃ z₃) : ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ x ∂μ, Tendsto (fun i => C₁ (ns i) x * z₁ (ns i) x) atTop (𝓝 0) ∧
      Tendsto (fun i => C₂ (ns i) x * z₂ (ns i) x) atTop (𝓝 0) ∧ Tendsto (fun i => C₃ (ns i) x * z₃ (ns i) x) atTop (𝓝 0) := by
  have go : ∀ {C z : ℕ → X → ℝ≥0∞}, TightSmall μ C z → ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ x ∂μ, Tendsto (fun i => C (ns i) x * z (ns i) x) atTop (𝓝 0) :=
    fun h => sub_prod h.measC (fun j => h.law j 0) (h.fin 0) h.measZ h.zero
  obtain ⟨m₁, n₁, a₁⟩ := go h₁
  obtain ⟨m₂, n₂, a₂⟩ := go (h₂.sub n₁)
  obtain ⟨m₃, n₃, a₃⟩ := go ((h₃.sub n₁).sub n₂)
  refine ⟨fun i => m₁ (m₂ (m₃ i)), n₁.comp (n₂.comp n₃), ?_⟩
  filter_upwards [a₁, a₂, a₃] with x x₁ x₂ x₃
  exact ⟨x₁.comp (n₂.comp n₃).tendsto_atTop, x₂.comp n₃.tendsto_atTop, x₃⟩

/-! ## The sample space -/

abbrev Bas : Type := ((ℕ → ℝ) × TwoSided) × HField
abbrev Big : Type := Bas × I

/-- The law of the modes at the cut, the radial sample and the lateral field. -/
def basLaw (α : Measure (ℕ → ℝ)) : Measure Bas := (α.prod twoSided).prod (gaussField hWin latH)
def bigLaw (α : Measure (ℕ → ℝ)) : Measure Big := (basLaw α).prod (volume : Measure I)

instance (α : Measure (ℕ → ℝ)) [IsProbabilityMeasure α] : IsProbabilityMeasure (basLaw α) := by unfold basLaw; infer_instance
instance (α : Measure (ℕ → ℝ)) [IsProbabilityMeasure α] : IsProbabilityMeasure (bigLaw α) := by unfold bigLaw; infer_instance

theorem big_fst (α : Measure (ℕ → ℝ)) [IsProbabilityMeasure α] : MeasurePreserving (Prod.fst : Big → Bas) (bigLaw α) (basLaw α) := measurePreserving_fst

/-- The part of the sample which gives the wedge. -/
theorem bas_wedge (α : Measure (ℕ → ℝ)) [IsProbabilityMeasure α] :
    MeasurePreserving (fun x : Bas => (x.1.2, x.2)) (basLaw α) (fieldSample hWin latH) :=
  (measurePreserving_snd (μ := α) (ν := twoSided)).prod (MeasurePreserving.id _)

/-- The sample with the lateral modes. -/
def smp (Ψ : HField → Mds) (x : Bas) : Smp := (x.1, Ψ x.2)

theorem bas_smp (α : Measure (ℕ → ℝ)) [IsProbabilityMeasure α] {Ψ : HField → Mds} (mΨ : Measurable Ψ) (hΨ : (gaussField hWin latH).map Ψ = mdsLaw) :
    MeasurePreserving (smp Ψ) (basLaw α) ((α.prod twoSided).prod mdsLaw) :=
  (MeasurePreserving.id (α.prod twoSided)).prod ⟨mΨ, hΨ⟩

/-- **Almost every sample is good.** -/
theorem ae_nice (hγ : γ ∈ Ioo 0 2) {W : ℝ} (hW : γ ^ 2 / 2 ≤ W) {α : Measure (ℕ → ℝ)} [IsProbabilityMeasure α] (hα : ∀ᵐ a ∂α, Gr fun m => a (m + 1))
    {Ψ : HField → Mds} (hs : ∀ᵐ Y ∂gaussField hWin latH, CosSeries (Ψ Y) Y) : ∀ᵐ x ∂basLaw α, Nice γ (wedgeDrift γ W) (smp Ψ x) x.2 := by
  have hd : 0 ≤ wedgeDrift γ W := div_nonneg (sub_nonneg.2 hW) hγ.1.le
  have w := (bas_wedge α).quasiMeasurePreserving
  have h1 := w.ae (S04L4.ae_sample (U := hWin) (G := latH) (S09B1.radial_path two_pos hd))
  have h2 := w.ae (S04L4.chart γ Lat.strip hd)
  have h3 : ∀ᵐ x ∂basLaw α, CosSeries (Ψ x.2) x.2 := Measure.quasiMeasurePreserving_snd.ae hs
  have h4 : ∀ᵐ x ∂basLaw α, Gr fun m => x.1.1 (m + 1) := Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_fst.ae hα)
  have hm := (S04L4.firstHit_law γ Lat.strip (wedgeDrift γ W)).1
  have h5 := w.ae (ae_of_ae_map hm (S05M4.ae_area hγ ((S03S2.fields hγ).2.2.2.2.2.1 W hW).1))
  have h6 := w.ae (ae_of_ae_map hm ((S04L5.two_ends hγ).1 W hW))
  filter_upwards [h1, h2, h3, h4, h5, h6] with x x1 x2 x3 x4 x5 x6
  exact ⟨x1.1, fun m b hb => (x1.2.1 m b hb).2.2.2.2, x1.2.2, x2.2, x3, x4, x5, x6.1⟩

/-! ## Measurability and laws of the bounds -/

/-- The bound of the correction as a function of the modes at the cut and those of the wedge. -/
def bdd (p : (ℕ → ℝ) × Mds) : ℝ := (size ((fun m => p.1 (m + 1)) - fun n => p.2 n 0)).toReal

theorem measurable_bdd : Measurable bdd := by
  refine (measurable_size.comp (measurable_pi_iff.2 fun n => ?_)).ennreal_toReal
  exact ((measurable_pi_apply (n + 1)).comp measurable_fst).sub ((ContinuousMap.measurable_eval (0 : ℝ)).comp ((measurable_pi_apply n).comp measurable_snd))

/-- The modes at the cut and those of the wedge at `-D`. -/
def pr (d b : ℝ) (q : Smp) : (ℕ → ℝ) × Mds := (q.1.1, movY (-tim d b q.1) q.2)

theorem measurable_pr (d b : ℝ) : Measurable (pr d b) := measurable_fst.fst.prodMk (measurable_mov d b)

/-- A function of `pr` has a law which does not depend on the level. -/
theorem law_pr {α : Measure (ℕ → ℝ)} [IsProbabilityMeasure α] {Ψ : HField → Mds} (mΨ : Measurable Ψ) (hΨ : (gaussField hWin latH).map Ψ = mdsLaw)
    {F : (ℕ → ℝ) × Mds → ℝ≥0∞} (hF : Measurable F) (b b' : ℝ) :
    (bigLaw α).map (fun p => F (pr d b (smp Ψ p.1))) = (bigLaw α).map fun p => F (pr d b' (smp Ψ p.1)) := by
  have m1 := (bas_smp α mΨ hΨ).comp (big_fst α)
  have key : ∀ c : ℝ, (bigLaw α).map (fun p => F (pr d c (smp Ψ p.1))) = ((((α.prod twoSided).prod mdsLaw).map fun q => (q.1.1, q.2)).map F) := fun c => by
    have h1 := Measure.map_map (μ := (α.prod twoSided).prod mdsLaw) hF (measurable_pr d c)
    have h2 : ((α.prod twoSided).prod mdsLaw).map (pr d c) = _ := law_start d c α
    rw [h2] at h1
    rw [h1, ← m1.map_eq, Measure.map_map (hF.comp (measurable_pr d c)) m1.measurable]
    rfl
  rw [key, key]

/-- A Borel version of the wedge field. -/
theorem exists_wf (γ d : ℝ) (α : Measure (ℕ → ℝ)) [IsProbabilityMeasure α] : ∃ f : Bas → HField, Measurable f ∧ ∀ᵐ x ∂basLaw α, wf γ d x.1.2 x.2 = f x := by
  refine ⟨fun x => S04L4.fieldOf γ (S04L4.two (S04L4.hp 2 d x.1.2), x.2), ?_, ?_⟩
  · exact (S04L4.measurable_fieldOf γ).comp ((S04L4.mp_sample hWin latH 2 d).measurable.comp (bas_wedge α).measurable)
  · exact (bas_wedge α).quasiMeasurePreserving.ae (S04L4.ae_firstHit_field γ Lat.strip d)

/-! ## The glued fields -/

/-- **The fields beyond the cut.** For one level the field built from the paths has the law of `glue` of the modes at the cut and a mixed field. -/
theorem law_out (hd : 0 ≤ d) {α : Measure (ℕ → ℝ)} [IsProbabilityMeasure α] {Ψ : HField → Mds} (mΨ : Measurable Ψ)
    (hΨ : (gaussField hWin latH).map Ψ = mdsLaw) {S : HalfPath × (ℕ → HalfPath) → Fld rightStrip} (mS : Measurable S) (hS : mixPaths.map S = mixField) (b : ℝ) :
    Measurable (fun x : Bas => glue γ d x.1.1 (S (paths d b (smp Ψ x)).2)) ∧
      (basLaw α).map (fun x => glue γ d x.1.1 (S (paths d b (smp Ψ x)).2)) = (α.prod mixField).map fun p => glue γ d p.1 p.2 := by
  have m1 := bas_smp α mΨ hΨ
  have m2 : MeasurePreserving (paths d b) ((α.prod twoSided).prod mdsLaw) (α.prod mixPaths) := ⟨measurable_paths d b, law_paths hd b α⟩
  have : IsProbabilityMeasure mixPaths := by unfold mixPaths; infer_instance
  have m3 : MeasurePreserving (Prod.map id S) (α.prod mixPaths) (α.prod mixField) := (MeasurePreserving.id α).prod ⟨mS, hS⟩
  have m4 := m3.comp (m2.comp m1)
  refine ⟨(measurable_glue γ d).comp m4.measurable, ?_⟩
  rw [← m4.map_eq, Measure.map_map (measurable_glue γ d) m4.measurable]
  rfl

end MoT.S09B2B

import IGBlueprint.Lib.N11_4ShkKer
import IGBlueprint.Lib.N11_4Rdm2Msr

/-! # Node 11.4, the middle of a walk, `MarkStep`: images of measures and the law of a stroke

`map_set`: a law which is an image from a standard Borel space gives to ANY set with a measurable preimage the measure of the preimage (the set need not be
measurable). `law_stroke`: the law of the stroke of a state, as the law of the chord on a set which is Borel in the state and the chord. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Shl
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde
open IGBlueprint.Lib.N11_4Sdm (Pt Ready Stroke pick strokeLaw)
open IGBlueprint.Lib.N11_4Shk (Cvs Cnd exists_cut ae_path stroke_iff)

local notation "I" => unitInterval

section
variable {Ω Y : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace Y] [StandardBorelSpace Y] {μ : Measure Ω} [IsFiniteMeasure μ]

theorem map_inner {f : Ω → Y} (hf : Measurable f) {B : Set Y} (h : NullMeasurableSet (f ⁻¹' B) μ) :
    ∃ S ⊆ B, NullMeasurableSet S (μ.map f) ∧ μ (f ⁻¹' B) ≤ μ.map f S := by
  obtain ⟨K, hK, mK, e⟩ := h.exists_measurable_subset_ae_eq
  have hS : NullMeasurableSet (f '' K) (μ.map f) := by
    let _ := upgradeStandardBorel Y
    exact N36_3.nullMeasurableSet_of_analytic _ (mK.analyticSet_image hf)
  refine ⟨f '' K, image_subset_iff.2 hK, hS, ?_⟩
  rw [Measure.map_apply₀ hf.aemeasurable hS, ← measure_congr e]
  exact measure_mono (subset_preimage_image f K)

/-- **The image of a measure on any set with a measurable preimage.** -/
theorem map_set {f : Ω → Y} (hf : AEMeasurable f μ) {A : Set Y} (h : NullMeasurableSet (f ⁻¹' A) μ) : μ.map f A = μ (f ⁻¹' A) := by
  obtain ⟨g, mg, e⟩ := hf
  have ep : (f ⁻¹' A : Set Ω) =ᵐ[μ] g ⁻¹' A := e.mono fun x hx => by
    show (f x ∈ A) = (g x ∈ A); rw [hx]
  have h' : NullMeasurableSet (g ⁻¹' A) μ := h.congr ep
  rw [Measure.map_congr e, measure_congr ep]
  obtain ⟨S, hS, -, h1⟩ := map_inner mg h'
  obtain ⟨S', hS', n', h2⟩ := map_inner (B := Aᶜ) mg h'.compl
  refine le_antisymm ?_ (h1.trans (measure_mono hS))
  have h3 : A ⊆ S'ᶜ := fun a ha h => hS' h ha
  refine (measure_mono h3).trans ?_
  rw [measure_compl₀ n' (measure_ne_top _ _), Measure.map_apply mg .univ, preimage_univ]
  have h4 : μ univ = μ (g ⁻¹' A) + μ (g ⁻¹' Aᶜ) := (measure_add_measure_compl₀ h').symm
  rw [h4]
  exact tsub_le_iff_right.2 (add_le_add_right h2 _)

/-- What holds for almost every point holds for almost every image. -/
theorem ae_map_all {f : Ω → Y} (hf : AEMeasurable f μ) {p : Y → Prop} (h : ∀ᵐ x ∂μ, p (f x)) : ∀ᵐ y ∂μ.map f, p y := by
  have h0 : μ (f ⁻¹' {y | ¬p y}) = 0 := h
  exact (map_set hf (NullMeasurableSet.of_null h0)).trans h0

omit [StandardBorelSpace Ω] [IsFiniteMeasure μ] in
/-- Countably many almost disjoint events. -/
theorem sum_set {N : ℕ → Set Ω} (hN : ∀ n, NullMeasurableSet (N n) μ) (hd : ∀ᵐ x ∂μ, ∀ n m, x ∈ N n → x ∈ N m → n = m) :
    μ (⋃ n, N n) = ∑' n, μ (N n) := by
  refine measure_iUnion₀ (fun n m hnm => ?_) hN
  show μ (N n ∩ N m) = 0
  refine measure_mono_null (fun x hx => ?_) hd
  exact fun h => hnm (h n m hx.1 hx.2)
end

/-- **The law of the stroke**, for a pair `D`, `g` as in `exists_cut`. -/
theorem law_stroke {A : Scheme} {Φ : Strand A} {Dm : ℝ} (T : N11_4Sch.Site Φ Dm) {z : Pt} {N₀ : ℕ} {B₀ : ℝ} (h : Ready Φ N₀ B₀ z) (hi : z.μ ≠ .idle)
    {D : Set (Cvs × Curve)} {g : Cvs × Curve → Curve} (mD : MeasurableSet D) (mg : Measurable g)
    (hD : ∀ q, q ∈ D ↔ ∃ t ∈ I, Cnd Φ q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2 (q.2.part 0 t))
    (hg : ∀ q, ∀ t ∈ I, Cnd Φ q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2 (q.2.part 0 t) → g q = q.2.part 0 t) {E : Set Curve} (hE : MeasurableSet E) :
    strokeLaw Φ z E = z.d.law Φ.k {x | (((z.x, z.y), (z.u, z.m)), x) ∈ D ∧ g (((z.x, z.y), (z.u, z.m)), x) ∈ E} := by
  set v : Cvs := ((z.x, z.y), (z.u, z.m)) with hv
  have ms : Measurable fun x : Curve => (v, x) := measurable_prodMk_left
  have key : ∀ᵐ x ∂z.d.law Φ.k, ∀ t ∈ I, Stroke Φ z (x.part 0 t) ↔ Cnd Φ z.x z.y z.u z.m (x.part 0 t) := by
    filter_upwards [ae_path T.hk h.good] with x hx t ht using stroke_iff T h hi hx ht
  have e1 : (Prod.mk v ⁻¹' D : Set Curve) =ᵐ[z.d.law Φ.k] {x | ∃ σ, Stroke Φ z σ ∧ σ.Prefix x} := by
    filter_upwards [key] with x hx
    refine propext ((hD (v, x)).trans ⟨?_, ?_⟩)
    · rintro ⟨t, ht, h1⟩; exact ⟨_, (hx t ht).2 h1, t, ht, rfl⟩
    · rintro ⟨_, h1, t, ht, rfl⟩; exact ⟨t, ht, (hx t ht).1 h1⟩
  have e2 : strokeLaw Φ z = ((z.d.law Φ.k).restrict (Prod.mk v ⁻¹' D)).map fun x => g (v, x) := by
    unfold strokeLaw
    rw [Measure.restrict_congr_set e1.symm]
    refine Measure.map_congr ?_
    have h2 : ∀ᵐ x ∂(z.d.law Φ.k).restrict (Prod.mk v ⁻¹' D), x ∈ Prod.mk v ⁻¹' D := ae_restrict_mem (ms mD)
    filter_upwards [ae_restrict_of_ae key, h2] with x hx h3
    obtain ⟨t, ht, h4⟩ := (hD (v, x)).1 h3
    have hex : ∃ σ, Stroke Φ z σ ∧ σ.Prefix x := ⟨_, (hx t ht).2 h4, t, ht, rfl⟩
    have ep : pick Φ z x = hex.choose := dite_eq_left hex
    obtain ⟨h5, t', ht', h6⟩ := hex.choose_spec
    rw [ep, ← h6]
    exact (hg (v, x) t' ht' ((hx t' ht').1 (h6.symm ▸ h5))).symm
  have m2 : Measurable fun x => g (v, x) := mg.comp ms
  rw [e2, Measure.map_apply m2 hE, Measure.restrict_apply (m2 hE)]
  exact congrArg _ (inter_comm _ _)

end IGBlueprint.Lib.N11_4Shl

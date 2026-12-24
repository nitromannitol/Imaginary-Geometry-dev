import IGBlueprint.Lib.N11_4ShkStg
import IGBlueprint.Lib.N11_4RgdLaw
import IGBlueprint.Lib.N11_4SchPar

/-! # Node 11.4: `KerStep`, the laws of the strokes of a Borel family of states are a kernel

The set of the triples (state, chord, time) with `Cnd` is Borel and its projection to (state, chord) is injective (`cnd_unique`); so (Lusin and Souslin) the
pairs with a stroke are Borel, and the stroke is a Borel function of the pair. The laws of the chords are a kernel (`N11_4Rgd.lawStep`). -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Shk
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde
open IGBlueprint.Lib.N11_4Sdm (Pt Ready Stroke BorelPt pick strokeLaw)

local notation "I" => unitInterval

/-- **The beginning is a Borel function where there is one.** -/
theorem exists_cut {A : Scheme} {Φ : Strand A} {Dm : ℝ} (T : N11_4Sch.Site Φ Dm) {Z : Type} [MeasurableSpace Z] [StandardBorelSpace Z] {c : Z → Cvs}
    (mc : Measurable c) : ∃ (D : Set (Z × Curve)) (g : Z × Curve → Curve), MeasurableSet D ∧ Measurable g ∧
      (∀ q, q ∈ D ↔ ∃ t ∈ I, Cnd Φ (c q.1).1.1 (c q.1).1.2 (c q.1).2.1 (c q.1).2.2 (q.2.part 0 t)) ∧
      ∀ q, ∀ t ∈ I, Cnd Φ (c q.1).1.1 (c q.1).1.2 (c q.1).2.1 (c q.1).2.2 (q.2.part 0 t) → g q = q.2.part 0 t := by
  let R : Set ((Z × Curve) × ℝ) := {x | x.2 ∈ I ∧ Cnd Φ (c x.1.1).1.1 (c x.1.1).1.2 (c x.1.1).2.1 (c x.1.1).2.2 (x.1.2.part 0 x.2)}
  have mp : Measurable fun x : (Z × Curve) × ℝ => x.1.2.part 0 x.2 := N11_4Sdy.meas_part₀ measurable_fst.snd measurable_snd
  have mR : MeasurableSet R := (measurable_snd measurableSet_Icc).inter (((mc.comp measurable_fst.fst).prodMk mp) (meas_cnd T))
  have hi : InjOn Prod.fst R := by
    rintro ⟨q, t⟩ h ⟨q', t'⟩ h' (rfl : q = q')
    exact Prod.ext rfl (cnd_unique h.1 h'.1 h.2 h'.2)
  have : StandardBorelSpace R := mR.standardBorel
  have em : MeasurableEmbedding fun x : R => x.1.1 :=
    (measurable_fst.comp measurable_subtype_coe).measurableEmbedding fun x y h => Subtype.ext (hi x.2 y.2 h)
  obtain ⟨g, mg, hg⟩ := em.exists_measurable_extend (mp.comp measurable_subtype_coe) fun _ => ⟨Curve.const pole⟩
  refine ⟨Prod.fst '' R, g, mR.image_of_measurable_injOn measurable_fst hi, mg, fun q => ?_, fun q t ht h => ?_⟩
  · constructor
    · rintro ⟨⟨q, t⟩, h, rfl⟩; exact ⟨t, h.1, h.2⟩
    · rintro ⟨t, ht, h⟩; exact ⟨(q, t), ⟨ht, h⟩, rfl⟩
  · exact congrFun hg ⟨(q, t), ht, h⟩

/-- **The laws of the strokes of a Borel family of states are a kernel.** -/
theorem kerStep : N11_4Sch.KerStep := by
  intro A Φ Dm T N₀ B₀ Z _ _ V S hV hS hr
  obtain ⟨K, _, hK⟩ := N11_4Rgd.lawStep Φ.k T.hk Z V (fun z => (S z).d) ⟨hV, fun z hz => (hr z hz).1.good, hS.word, hS.chart⟩
  obtain ⟨c, mc, hc⟩ := hS.curves
  obtain ⟨D, g, mD, mg, hD, hg⟩ := exists_cut T mc
  refine ⟨((Kernel.id ×ₖ K).restrict mD).map g, inferInstance, fun z hz => ?_⟩
  have ms : Measurable fun x : Curve => (z, x) := measurable_prodMk_left
  rw [Kernel.map_apply _ mg, Kernel.restrict_apply, Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod, Measure.restrict_map ms mD,
    Measure.map_map mg ms, ← hK z hz]
  obtain ⟨h, hi⟩ := hr z hz
  have ec := hc z hz
  have key : ∀ᵐ x ∂(S z).d.law Φ.k, ∀ t ∈ I, Stroke Φ (S z) (x.part 0 t) ↔ Cnd Φ (c z).1.1 (c z).1.2 (c z).2.1 (c z).2.2 (x.part 0 t) := by
    filter_upwards [ae_path T.hk h.good] with x hx t ht
    rw [← ec]; exact stroke_iff T h hi hx ht
  have e1 : (Prod.mk z ⁻¹' D : Set Curve) =ᵐ[(S z).d.law Φ.k] {x | ∃ σ, Stroke Φ (S z) σ ∧ σ.Prefix x} := by
    filter_upwards [key] with x hx
    refine propext ((hD (z, x)).trans ⟨?_, ?_⟩)
    · rintro ⟨t, ht, h1⟩; exact ⟨_, (hx t ht).2 h1, t, ht, rfl⟩
    · rintro ⟨_, h1, t, ht, rfl⟩; exact ⟨t, ht, (hx t ht).1 h1⟩
  unfold strokeLaw
  rw [Measure.restrict_congr_set e1]
  refine Measure.map_congr ?_
  have h2 : ∀ᵐ x ∂((S z).d.law Φ.k).restrict {x | ∃ σ, Stroke Φ (S z) σ ∧ σ.Prefix x}, x ∈ Prod.mk z ⁻¹' D := by
    rw [← Measure.restrict_congr_set e1]; exact ae_restrict_mem (ms mD)
  filter_upwards [ae_restrict_of_ae key, h2] with x hx h3
  obtain ⟨t, ht, h4⟩ := (hD (z, x)).1 h3
  have hex : ∃ σ, Stroke Φ (S z) σ ∧ σ.Prefix x := ⟨_, (hx t ht).2 h4, t, ht, rfl⟩
  have ep : pick Φ (S z) x = hex.choose := dite_eq_left hex
  obtain ⟨h5, t', ht', h6⟩ := hex.choose_spec
  show g (z, x) = _
  rw [ep, ← h6]
  exact hg (z, x) t' ht' ((hx t' ht').1 (h6.symm ▸ h5))

end IGBlueprint.Lib.N11_4Shk

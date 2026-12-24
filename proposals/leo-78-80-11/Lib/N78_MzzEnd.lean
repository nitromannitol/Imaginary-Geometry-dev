import IGBlueprint.Lib.N78_MzzEvt
import IGBlueprint.Lib.N78_KerFin
import IGBlueprint.Lib.N78_MywTop

/-!
# Node 78.1: `EventStep`

**`eventStep : N78_Mzr.EventStep`**, without hypotheses (neither `CoverStepT` nor `TrialBackStep` is used). What is read of a trial (`Dat`) is, up to a null set, a measurable
function of the pair and the rays, with values in a standard space. For one source the image of the given set holds a Borel set `V₁` of full mass (`image_full`). `G` is the part of the
given set which is mapped to `V₁`. The law of (pair, rays) is the same for all sources, so `G` is conull for all of them.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mzz
open IGBlueprint IGBlueprint.Lib IGBlueprint.E3
open IGBlueprint.Lib.N78_Mxf (Conull SameLens)
open IGBlueprint.Lib.N78_Mxv

attribute [-instance] IGBlueprint.curveTopology

/-- **`EventStep`** of node 78.1. -/
theorem eventStep : N78_Mzr.EventStep := by
  intro p P hp hP u hu δ hδ hf ht e D j G₀ hG₀
  have := hP.1
  have i0 := rd_std
  obtain ⟨Gh, cGh, hh⟩ := N78_Myw.headStep p P hp hP u hu δ hδ hf ht e D j
  obtain ⟨S⟩ := E3.source_exists p P P hp hP u hu rfl e
  obtain ⟨κ, hκm, hκ⟩ := E3.kernel_of_source N78_TrlFin.halfRayConv hp S
  have hD := dat_aem (p := p) (P := P) (e := e) (κ := κ) ⟨hp, hP, hκm, hκ⟩ hu hδ hf D j
  -- the Borel versions of the record and of the traversal
  have mR := fun s : ℂ => rec_aem hP j s
  have mT := fun s : ℂ => trv_sj_aem hP j s (S := {x | Same (pr x j) s s}) fun x hx => hx
  have c1 := countable_logs (e.seed (!j))
  have hgood : ∀ᵐ x ∂P, SeedM.Good (sj j x) := ae_of_ae_map (measurable_sj j).aemeasurable (good_sj hP j)
  let W : DirectedPair → Prop := fun x => SeedM.Good (sj j x) ∧ ∀ s : {s : ℂ // Complex.exp s = e.seed (!j)},
    rec j s.1 x = (mR s.1).mk _ x ∧ (Same (pr x j) s.1 s.1 → trv s.1 (sj j x) = (mT s.1).mk _ x)
  have hW : ∀ᵐ x ∂P, W x := hgood.and (ae_all_iff.2 fun s =>
    (mR s.1).ae_eq_mk.and ((ae_restrict_iff'₀ (null_same hP j s.1 s.1)).1 (mT s.1).ae_eq_mk))
  have cW : Conull p P e {z | W z.1} := fun S' => ae_of_ae_map S'.hX (by rw [S'.law]; exact hW)
  have cG₁ : Conull p P e (G₀ ∩ (Gh ∩ {z | W z.1})) := N78_Mxy.conull_inter hG₀ (N78_Mxy.conull_inter cGh cW)
  -- the Borel set of values
  obtain ⟨V₁, hV, hsub, hfull⟩ := image_full (S.hX.prodMk S.hΓ) (F := Dat e δ u D j) (by rw [E3.source_law S hκ]; exact hD) (cG₁ S)
  rw [E3.source_law S hκ] at hfull
  have cV : Conull p P e {z | Dat e δ u D j z ∈ V₁} := fun S' => ae_of_ae_map (S'.hX.prodMk S'.hΓ) (by rw [E3.source_law S' hκ]; exact hfull)
  refine ⟨(G₀ ∩ (Gh ∩ {z | W z.1})) ∩ {z | Dat e δ u D j z ∈ V₁}, fun z hz => hz.1.1, N78_Mxy.conull_inter cG₁ cV, ?_⟩
  filter_upwards [hh, hgood, SeedM.ae_good p P hP] with x a1 a2 a3 hs S' hS' k₀
  refine event_null hp a2 hs (N78_Mxy.lens_cont a3 hs.1) hV (fun z hz => hz.2) (fun v hv => ?_) (fun z hz => hz.1.2.2.1) (R := fun s => (mR s).mk _)
    (T := fun s => (mT s).mk _) (fun s => (mR s).measurable_mk) (fun s => (mT s).measurable_mk) (fun z hz s es => hz.1.2.2.2 ⟨s, es⟩) ?_ hS' k₀
  · obtain ⟨z, h1, h2⟩ := hsub hv
    exact ⟨z, ⟨h1, show Dat e δ u D j z ∈ V₁ from h2 ▸ hv⟩, h2⟩
  · intro k
    obtain ⟨Sk, b1, b2⟩ := a1 hs k
    exact ⟨Sk, b1, b2.mono fun h c x' γ hw => c x' γ (N78_Mxy.witness_mono (fun z hz => hz.1.2.1) hw)⟩

end IGBlueprint.Lib.N78_Mzz

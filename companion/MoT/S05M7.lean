import MoT.S05M7B
import MoT.S31TC

/-!
# 5.M7: a conformal map onto a component of the complement of a locally connected compactum extends to the boundary

Text: `paper/parts/22-zip.tex`, proof of Theorem 16.2 (lines 831-845, "Each disk map has a continuous extension by Milnor, Lemma 16.5 and
Theorem 16.6"). Users: 15.B5, 16.C5, 16.C7, and the numbered statement `Anc.anc_16_text_extension` (special case `extension`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology IGBlueprint
open IGBlueprint.Lib.SphereRiemann IGBlueprint.Lib.SphereTopology

namespace MoT.S05M7

/-- **5.M7.** Let `S` be a compact locally connected subset of the sphere (it need not be connected), `U` a component of its complement
(it may contain `∞` or be dense), and `f` any conformal map of the half-plane or of the disk onto `U`. Then `f` has an extension `g` which
is continuous on the closure in the sphere (for the half-plane: the closed half-plane and `∞`). It maps the closure onto the closure of `U`,
and the boundary into the boundary of `U`, so into `S`. -/
theorem exists_extension {S U V : Region} (hS : IsCompact S) (hl : LocallyConnectedSpace S) (hU : IsComp Sᶜ U)
    (hV : V = half ∨ V = disc) {f : SphereMap} (hf : IsUniformization f V U) :
    ∃ g : SphereMap, EqOn g f V ∧ Extended g V U ∧ g '' closure V = closure U ∧
      MapsTo g (frontier V) (frontier U) ∧ frontier U ⊆ S := by
  have hfr : frontier U ⊆ S := frontier_subset_of_isComp_compl hS.isClosed hU
  have hL : LocConn S := @locConn_of_locallyConnectedSpace _ _ S hl
  rcases hV with rfl | rfl
  · obtain ⟨g, hg, hc⟩ := extend_half hS hL hU hf
    have he := extended_of_eqOn hf hg hc
    refine ⟨g, hg, he, image_closure_eq he, fun z hz => ?_, hfr⟩
    rw [hf.1.1.frontier_eq] at hz
    exact Lib.N77_3Fin.Sup.ext_front he hz.1 hz.2
  · let T := Lib.HydroBdry.T
    have hf' := disc_half hf
    obtain ⟨G, hG, hGc⟩ := extend_half hS hL hU hf'
    have he' := extended_of_eqOn hf' hG hGc
    have hTh : T.symm '' disc = half := by
      rw [← Lib.HydroBdry.T_image_half, T.image_symm, T.preimage_image]
    have hTc : MapsTo T.symm (closure disc) (closure half) := fun z hz => by
      rw [← hTh, ← T.symm.image_closure]; exact mem_image_of_mem _ hz
    have hTf : MapsTo T.symm (frontier disc) (frontier half) := fun z hz => by
      rw [← hTh, ← T.symm.image_frontier]; exact mem_image_of_mem _ hz
    have hg : EqOn (G ∘ T.symm) f disc := fun z hz => by
      show G (T.symm z) = f z
      rw [hG (hTh ▸ mem_image_of_mem T.symm hz)]
      exact congrArg f (T.apply_symm_apply z)
    have he := extended_of_eqOn hf hg (hGc.comp T.symm.continuous.continuousOn hTc)
    refine ⟨_, hg, he, image_closure_eq he, fun z hz => ?_, hfr⟩
    have h1 := hTf hz
    rw [hf'.1.1.frontier_eq] at h1
    exact Lib.N77_3Fin.Sup.ext_front he' h1.1 h1.2

/-- The form of the numbered statement `Anc.anc_16_text_extension`, word for word. -/
theorem extension {S U V : Region} (hS : IsCompact S) (hl : LocallyConnectedSpace S) (hU : IsComp Sᶜ U)
    (hV : V = half ∨ V = disc) {f : SphereMap} (hf : IsUniformization f V U) :
    ∃ g : SphereMap, EqOn g f V ∧ ContinuousOn g (closure V) := by
  obtain ⟨g, h1, h2, -⟩ := exists_extension hS hl hU hV hf
  exact ⟨g, h1, h2.2⟩

/-- **The form for a competitor** (15.B5, 16.C5, 16.C7; text 22-zip 834): `S` is the image of a continuous path on a compact interval. -/
theorem exists_extension_path {a b : ℝ} (hab : a ≤ b) {η : ℝ → Sph} (h : ContinuousOn η (Icc a b)) {U V : Region}
    (hU : IsComp (η '' Icc a b)ᶜ U) (hV : V = half ∨ V = disc) {f : SphereMap} (hf : IsUniformization f V U) :
    ∃ g : SphereMap, EqOn g f V ∧ Extended g V U ∧ g '' closure V = closure U ∧
      MapsTo g (frontier V) (frontier U) ∧ frontier U ⊆ η '' Icc a b := by
  have : LocallyConnectedSpace (Icc a b) := (isQuotientMap_projIcc (h := hab)).isCoinducing.locallyConnectedSpace
  have h1 := S31T.locallyConnectedSpace_range_sph (continuousOn_iff_continuous_domRestrict.1 h)
  rw [range_domRestrict] at h1
  exact exists_extension (isCompact_Icc.image_of_continuousOn h) h1 hU hV hf

end MoT.S05M7

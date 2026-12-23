import IGBlueprint.Lib.N79_1CloDet
import IGBlueprint.Lib.N79_1CloSep
import IGBlueprint.Lib.GaMarkov79

/-!
# Node 79.1, `CutLocal`

`cutLocal_of`: that the grown cut is in `B` and leaves the discs `l` in its window is read off the field outside the discs, from three
statements about the lines of one field: `NestedStep`, `DrivenStep` and `NearStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N79_1Clo

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.QMarkov (CutLocal Grown outside)
open IGBlueprint.Lib.N79_1Field (block)

/-- Two first lines of one field are nested (`lines_nested` of `GaLines79`). -/
def NestedStep : Prop := ∀ p : PairParameters, p.good → Root79Transport.Nested p

/-- The first line continues the ray of the stub (`lines_driven` of `GaLines79`). -/
def DrivenStep : Prop := ∀ p : PairParameters, p.good → Root79Transport.DrivenLines p

/-- **Local rays.** A first line follows the rays and the lines of the edge in windows as small as one likes. -/
def NearStep : Prop := ∀ p : PairParameters, p.good → ∀ I : AnnularCut, I.marked → I.separated → ∀ᵐ h ∂I.gaussian p,
  ∀ A, I.lineBefore p h false A → FollowsNear p I h false A

variable {p : PairParameters} {I : AnnularCut}

theorem measurable_stub : Measurable (fun J : AnnularCut => J.stub) := by
  have h : Measurable (fun J : AnnularCut => (J.outer,J.stub,J.time,J.modulus,J.driver,J.force)) := comap_measurable _
  exact h.snd.fst

/-- The field off the discs is measurable when the tests off the discs are. -/
theorem measurable_tests {Ω : Type*} [MeasurableSpace Ω] {φ : Ω → Fld I.window} {l : List Lib.N79_1Cross.Disc}
    (hφ : ∀ ψ : Test I.window, Disjoint (tsupport (ψ : ℂ → ℝ)) (block l : Set ℂ) → Measurable fun ω => φ ω ψ) :
    Measurable fun ω => restrictField (off I (block l : Set ℂ)) (φ ω) := by
  have hK := (block l).isCompact.isClosed
  refine (N79_1Field.embedding_code _).measurable_comp_iff.1 (measurable_pi_iff.2 fun j => ?_)
  by_cases hj : (block j.1 : Set ℂ) ⊆ off I (block l : Set ℂ)
  · have hj' : (block j.1 : Set ℂ) ⊆ points I.window \ block l := by rw [← points_off hK]; exact hj
    have hs := QMarkov.tsupport_gen j
    have e1 : ⇑(asTest I.window (QMarkov.gen j)) = QMarkov.gen j :=
      QMarkov.asTest_coe' _ (hs.trans (hj'.trans sdiff_subset))
    have e : ∀ h : Fld I.window, N79_1Field.code (off I (block l : Set ℂ)) (restrictField (off I (block l : Set ℂ)) h) j =
        h (asTest I.window (QMarkov.gen j)) := fun h => by
      rw [QMarkov.code_eq hj, N2_3R.restrictField_apply off_le, QMarkov.asTest_coe' (QMarkov.gen j) (hs.trans hj)]
    have hd : Disjoint (tsupport (asTest I.window (QMarkov.gen j) : ℂ → ℝ)) (block l : Set ℂ) := by
      rw [e1]; exact Set.disjoint_left.2 fun z hz hz' => (hj' (hs hz)).2 hz'
    simp only [Function.comp_apply, e]
    exact hφ _ hd
  · simp only [Function.comp_apply, N79_1Field.code, dif_neg hj]
    exact measurable_const

theorem measurable_off (I : AnnularCut) (l : List Lib.N79_1Cross.Disc) :
    @Measurable _ _ (outside I l) _ (restrictField (off I (block l : Set ℂ)) : Fld I.window → _) := by
  refine @measurable_tests I (Fld I.window) (outside I l) id l fun ψ hψ => ?_
  have h1 : @Measurable _ _ (outside I l) _ fun (h : Fld I.window)
    (ψ : {ψ : Test I.window // Disjoint (tsupport (ψ : ℂ → ℝ)) (block l : Set ℂ)}) => h ψ.1 := comap_measurable _
  exact (measurable_pi_apply (⟨ψ, hψ⟩ : {ψ : Test I.window // Disjoint (tsupport (ψ : ℂ → ℝ)) (block l : Set ℂ)})).comp h1

/-- For a cut with the outer lines of `I`, a part of the window of `I` is in the window when the fill does not meet it. -/
theorem window_iff {J : AnnularCut} (ho : J.outer = I.outer) {K : Set ℂ} (hK : K ⊆ points I.window) :
    K ⊆ points J.window ↔ pt '' K ⊆ connectedComponentIn J.stub.traceᶜ pole := by
  constructor
  · rintro h _ ⟨z, hz, rfl⟩
    have h1 : pt z ∈ J.region := interior_subset (s := pt ⁻¹' J.region) (h hz)
    rw [← N79_1PosSta.compl_fill]; exact h1.2
  · intro h
    refine Subset.trans (fun z hz => ?_) (interior_maximal (s := pt ⁻¹' J.region) (t := pt ⁻¹' (J.outer.region ∩ J.fillᶜ)) (fun z hz => hz)
      (((N79_1PosSta.isOpen_outer J).inter (N79_1PosSta.isOpen_compl_fill J)).preimage OnePoint.continuous_coe))
    have h1 : pt z ∈ I.region := interior_subset (s := pt ⁻¹' I.region) (hK hz)
    refine ⟨by rw [ho]; exact h1.1, ?_⟩
    rw [N79_1PosSta.compl_fill]; exact h (mem_image_of_mem _ hz)

/-- **`CutLocal` from the lines.** -/
theorem cutLocal_of (hN : NestedStep) (hD : DrivenStep) (hF : NearStep) : ∀ p : PairParameters, p.good → CutLocal p := by
  intro p hp I s F hG B hB l hl
  obtain ⟨hI, hsep, hs, hFm, hgr⟩ := hG
  have hK := (block l).isCompact
  have : StandardBorelSpace (Fld I.window) := LQGMetric.standardBorelSpace_distOn _
  have : StandardBorelSpace (Fld (off I (block l : Set ℂ))) := LQGMetric.standardBorelSpace_distOn _
  have hGm : NullMeasurableSet {h | F h ∈ B ∧ (block l : Set ℂ) ⊆ points (F h).window} (I.gaussian p) := by
    have h1 : NullMeasurableSet (F ⁻¹' (B ∩ (fun J : AnnularCut => J.stub) ⁻¹'
        {c | pt '' (block l : Set ℂ) ⊆ connectedComponentIn c.traceᶜ pole})) (I.gaussian p) :=
      hFm.nullMeasurable (hB.inter (measurable_stub (meas_free (hK.image OnePoint.continuous_coe))))
    refine h1.congr (eventuallyEqSet_iff.2 (hgr.mono fun h hh => ?_))
    obtain ⟨A, -, ho, -⟩ := hh
    exact and_congr Iff.rfl (window_iff ho hl).symm
  obtain ⟨S, hS, hae⟩ := read_off
    ((measurable_off I l).mono (QMarkov.outside_le I l) le_rfl) hGm
    (hgr.and ((hN p hp I hI hsep).and ((hD p hp I hI hsep).and (hF p hp I hI hsep)))) fun x y hx hy e hxG => by
      have := cut_same hI hsep hK e hx.1 hy.1 hxG.2 (fun A hA => ⟨hx.2.2.1 A hA, hx.2.2.2 A hA⟩) hy.2.2.1 hy.2.1
      show F y ∈ B ∧ _
      rw [this]; exact hxG
  exact ⟨_, measurable_off I l hS, hae⟩

end IGBlueprint.Lib.N79_1Clo

#print axioms IGBlueprint.Lib.N79_1Clo.cutLocal_of

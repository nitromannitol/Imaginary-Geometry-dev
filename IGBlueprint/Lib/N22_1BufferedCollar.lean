import IGBlueprint.Lib.N22_1CollarGeometry

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric TopologicalSpace
open LQGMetric LQGMetric.Blueprint
namespace IGBlueprint.Lib.N22_1
open IGBlueprint

/-- The smaller closed central band of a collar can support both the
whole-plane germ anchor and the transition of a pair of separated
smooth energy multipliers. -/
theorem buffered_collar_data {K : Set ℂ} (hK : IsCompact K) (hKne : K.Nonempty)
    {a d : ℝ} (ha : 0<a) (had : a<d) :
    ∃ (V B C : Window) (Z : Set ℂ) (ε : ℝ) (α : PlaneTest) (ψ θ : ℂ→ℝ),
      (points V).Nonempty ∧ ZBAdmissible V ∧ Disjoint (points B) (points C) ∧
      0<ε ∧ (nbhdO ε (points V)ᶜ:Set ℂ)⊆points (collarWindow K a d) ∧
      Disjoint (points V) Z ∧ Z⊆points (collarWindow K a d) ∧
      mass α=1 ∧ tsupport α⊆Z ∧ tsupport α⊆(nbhdO ε (points V)ᶜ:Set ℂ) ∧
      smooth ψ ∧ smooth θ ∧ HasCompactSupport ψ ∧
      HasCompactSupport (fderiv ℝ ψ) ∧ HasCompactSupport (fderiv ℝ θ) ∧
      (∀ z,0≤ψ z ∧ ψ z≤1) ∧ (∀ z,0≤θ z ∧ θ z≤1) ∧
      tsupport ψ⊆points B ∧ tsupport θ⊆points C ∧
      tsupport (fun z=>1-ψ z-θ z)⊆Z ∧
      thickening a K⊆points B ∧ (cthickening d K)ᶜ⊆points C ∧
      points B⊆thickening d K ∧ Disjoint (thickening a K) (points C) ∧
      EqOn ψ 1 (cthickening a K) ∧ EqOn θ 1 (thickening d K)ᶜ := by
  let b := a+(d-a)/3
  let c := a+2*(d-a)/3
  let ε := (d-a)/6
  have hab : a<b := by dsimp [b];linarith
  have hbc : b<c := by dsimp [b,c];linarith
  have hcd : c<d := by dsimp [c];linarith
  have hε : 0<ε := by dsimp [ε];linarith
  let V : Window := ⟨thickening b K ∪ (cthickening c K)ᶜ,
    isOpen_thickening.union isClosed_cthickening.isOpen_compl⟩
  obtain ⟨hVne,hV,hZV,hY,α,hα,hαZ,hαO⟩ := collar_germ_geometry hK hKne ha hab hbc hcd hε
    (by dsimp [b,ε];linarith) (by dsimp [c,ε];linarith)
  let b' := b+(c-b)/3
  let c' := b+2*(c-b)/3
  have hbb' : b<b' := by dsimp [b'];linarith
  have hb'c' : b'<c' := by dsimp [b',c'];linarith
  have hc'c : c'<c := by dsimp [c'];linarith
  obtain ⟨ψ,θ,hψ,hθ,hψcs,hψK,hθK,hψb,hθb,hψB,hθC,hcut,hψone,hθone⟩ :=
    exists_collar_cutoffs hK (ha.trans hab) hbb' hb'c'.le hc'c
  let B : Window := ⟨thickening b' K,isOpen_thickening⟩
  let C : Window := ⟨(cthickening c' K)ᶜ,isClosed_cthickening.isOpen_compl⟩
  let Z := points (collarWindow K b c)
  have hBC : Disjoint (points B) (points C) := by
    apply Set.disjoint_left.2
    intro z hz hz'
    exact hz' (thickening_subset_cthickening_of_le hb'c'.le K hz)
  have hZY : Z⊆points (collarWindow K a d) := by
    intro z hz
    exact ⟨thickening_mono hcd.le K hz.1,fun h=>hz.2 (cthickening_mono hab.le K h)⟩
  refine ⟨V,B,C,Z,ε,α,ψ,θ,hVne,hV,hBC,hε,hY,hZV,hZY,hα,hαZ,hαO,
    hψ,hθ,hψcs,hψK,hθK,hψb,hθb,hψB,hθC,hcut,?_,?_,?_,?_,?_,?_⟩
  · exact thickening_mono (hab.trans hbb').le K
  · exact compl_subset_compl.2 (cthickening_mono (hc'c.trans hcd).le K)
  · exact thickening_mono ((hb'c'.trans hc'c).trans hcd).le K
  · apply Set.disjoint_left.2
    intro z hz hz'
    exact hz' (thickening_subset_cthickening_of_le ((hab.trans hbb').trans hb'c').le K hz)
  · exact fun z hz=>hψone (cthickening_mono hab.le K hz)
  · exact fun z hz=>hθone (fun hh=>hz (thickening_mono hcd.le K hh))

end IGBlueprint.Lib.N22_1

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
      EqOn ψ 1 (cthickening a K) ∧ EqOn θ 1 (thickening d K)ᶜ ∧
      Disjoint (cthickening a K) (closure (points C)) ∧
      Disjoint (tsupport α) (points B) ∧ Disjoint (tsupport α) (points C) ∧
      closure (points B)⊆thickening d K ∧
      tsupport (fun z=>1-ψ z)⊆(cthickening a K)ᶜ := by
  let b := a+(d-a)/3
  let c := a+2*(d-a)/3
  let ε := (d-a)/6
  have hab : a<b := by dsimp [b];linarith
  have hbc : b<c := by dsimp [b,c];linarith
  have hcd : c<d := by dsimp [c];linarith
  have hε : 0<ε := by dsimp [ε];linarith
  let V : Window := ⟨thickening b K ∪ (cthickening c K)ᶜ,
    isOpen_thickening.union isClosed_cthickening.isOpen_compl⟩
  obtain ⟨hVne,hV,hZV,hY,_,_,_,_⟩ := collar_germ_geometry hK hKne ha hab hbc hcd hε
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
  let J := collarWindow K b' c'
  have hJne : (points J).Nonempty := collarWindow_nonempty hK hKne (by linarith) hb'c'
  obtain ⟨αJ,hαJ⟩ := N30_2BoundaryHilbertSchmidt.exists_unit_anchor hJne
  let α := InteractingSLE.GFF.testIncl J (⊤:Window) αJ
  have hαe : (α:ℂ→ℝ)=αJ := InteractingSLE.GFF.coe_testIncl le_top αJ
  have hα : mass α=1 := by unfold mass;rw [hαe];exact hαJ
  have hαJ' : tsupport α⊆points J := by rw [hαe];exact αJ.tsupport_subset
  have hJZ : points J⊆Z := fun z hz=>⟨thickening_mono hc'c.le K hz.1,
    fun h=>hz.2 (cthickening_mono hbb'.le K h)⟩
  have hαZ := hαJ'.trans hJZ
  have hαO : tsupport α⊆(nbhdO ε (points V)ᶜ:Set ℂ) :=
    hαZ.trans ((show Z⊆(points V)ᶜ from fun z hz hv=>Set.disjoint_left.1 hZV hv hz).trans
      (self_subset_thickening hε _))
  have hαB : Disjoint (tsupport α) (points B) := Set.disjoint_left.2 fun z hz hzB=>
    (hαJ' hz).2 (thickening_subset_cthickening _ _ hzB)
  have hαC : Disjoint (tsupport α) (points C) := Set.disjoint_left.2 fun z hz hzC=>
    hzC (thickening_subset_cthickening _ _ (hαJ' hz).1)
  have hCcl : Disjoint (cthickening a K) (closure (points C)) := by
    have hcl : closure (points C)⊆(thickening b K)ᶜ := by
      apply closure_minimal _ isOpen_thickening.isClosed_compl
      intro z hz hz'
      exact hz (thickening_subset_cthickening_of_le (hbb'.trans hb'c').le K hz')
    exact Set.disjoint_left.2 fun z hz hzC=>hcl hzC
      (cthickening_subset_thickening' (by linarith : 0<b) hab K hz)
  have hBcl : closure (points B)⊆thickening d K :=
    (closure_minimal (thickening_subset_cthickening _ _) isClosed_cthickening).trans
      (cthickening_subset_thickening' (by linarith : 0<d) ((hb'c'.trans hc'c).trans hcd) K)
  have hcomp : tsupport (fun z=>1-ψ z)⊆(cthickening a K)ᶜ := by
    intro z hz hzA
    have hzB : z∈thickening b K := cthickening_subset_thickening' (by linarith : 0<b) hab K hzA
    have he : (fun z=>1-ψ z)=ᶠ[𝓝 z] 0 := by
      filter_upwards [isOpen_thickening.mem_nhds hzB] with w hw
      simp [hψone (thickening_subset_cthickening _ _ hw)]
    exact (notMem_tsupport_iff_eventuallyEq.2 he) hz
  have hZY : Z⊆points (collarWindow K a d) := by
    intro z hz
    exact ⟨thickening_mono hcd.le K hz.1,fun h=>hz.2 (cthickening_mono hab.le K h)⟩
  refine ⟨V,B,C,Z,ε,α,ψ,θ,hVne,hV,hBC,hε,hY,hZV,hZY,hα,hαZ,hαO,
    hψ,hθ,hψcs,hψK,hθK,hψb,hθb,hψB,hθC,hcut,?_,?_,?_,?_,?_,?_,hCcl,hαB,hαC,hBcl,hcomp⟩
  · exact thickening_mono (hab.trans hbb').le K
  · exact compl_subset_compl.2 (cthickening_mono (hc'c.trans hcd).le K)
  · exact thickening_mono ((hb'c'.trans hc'c).trans hcd).le K
  · apply Set.disjoint_left.2
    intro z hz hz'
    exact hz' (thickening_subset_cthickening_of_le ((hab.trans hbb').trans hb'c').le K hz)
  · exact fun z hz=>hψone (cthickening_mono hab.le K hz)
  · exact fun z hz=>hθone (fun hh=>hz (thickening_mono hcd.le K hh))

end IGBlueprint.Lib.N22_1

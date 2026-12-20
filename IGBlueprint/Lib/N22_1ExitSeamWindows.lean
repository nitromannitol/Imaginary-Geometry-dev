import IGBlueprint.Lib.N22_1BufferedCollar
import IGBlueprint.Lib.N22_1CollarWindows

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric TopologicalSpace
namespace IGBlueprint.Lib.N22_1
open IGBlueprint

/-- A compact exit admits two separated collars, their bounded
Dirichlet reference buffers, and a larger retained open window,
all strictly inside any specified observation window. -/
theorem exists_exit_seam_windows {K : Set ℂ} (hK : IsCompact K)
    (hKne : K.Nonempty) {O : Window} (hKO : K⊆points O) :
    ∃ (r : ℝ),0<r ∧
      let X := collarWindow K r (3*r)
      let Y := collarWindow K (5*r) (7*r)
      let B := collarWindow K (r/2) (4*r)
      let C := collarWindow K (9*r/2) (8*r)
      let A : Window := ⟨thickening (7*r) K,isOpen_thickening⟩
      let W : Window := ⟨thickening (9*r) K,isOpen_thickening⟩
      (points X).Nonempty ∧ (points Y).Nonempty ∧
      insideCompactly X B ∧ insideCompactly Y C ∧ Disjoint (points B) (points C) ∧
      Bornology.IsBounded (points (B⊔C)) ∧ (points (B⊔C)).Nonempty ∧
      insideCompactly A W ∧ insideCompactly W O ∧ K⊆points A ∧ Y≤A ∧ X≤A ∧
      B≤W ∧ C≤W ∧ Disjoint K (points B) ∧ Disjoint K (points C) := by
  obtain ⟨δ,hδ,hδO⟩ := hK.exists_cthickening_subset_open O.isOpen hKO
  let r := δ/10
  have hr : 0<r := by dsimp [r];positivity
  have h9δ : 9*r<δ := by dsimp [r];linarith
  have h7δ : 7*r<δ := by dsimp [r];linarith
  let X := collarWindow K r (3*r)
  let Y := collarWindow K (5*r) (7*r)
  let B := collarWindow K (r/2) (4*r)
  let C := collarWindow K (9*r/2) (8*r)
  let A : Window := ⟨thickening (7*r) K,isOpen_thickening⟩
  let W : Window := ⟨thickening (9*r) K,isOpen_thickening⟩
  have hX : (points X).Nonempty := collarWindow_nonempty hK hKne hr (by linarith)
  have hY : (points Y).Nonempty := collarWindow_nonempty hK hKne (by positivity) (by linarith)
  have hXB : insideCompactly X B :=
    collarWindow_inside hK hr (by linarith) (by linarith) (by positivity)
  have hYC : insideCompactly Y C :=
    collarWindow_inside hK (by positivity) (by linarith) (by linarith) (by positivity)
  have hBC : Disjoint (points B) (points C) := collarWindow_disjoint K (by linarith)
  have hWcl : closure (points W)⊆cthickening (9*r) K :=
    closure_minimal (thickening_subset_cthickening _ _) isClosed_cthickening
  have hAcl : closure (points A)⊆cthickening (7*r) K :=
    closure_minimal (thickening_subset_cthickening _ _) isClosed_cthickening
  have hAW : insideCompactly A W := ⟨hK.cthickening.of_isClosed_subset isClosed_closure hAcl,
    hAcl.trans (cthickening_subset_thickening' (by positivity) (by linarith) K)⟩
  have hWO : insideCompactly W O := ⟨hK.cthickening.of_isClosed_subset isClosed_closure hWcl,
    hWcl.trans ((cthickening_mono h9δ.le K).trans hδO)⟩
  have hKA : K⊆points A := self_subset_thickening (by positivity) K
  have hXA : X≤A := fun z hz=>thickening_mono (by linarith) K hz.1
  have hYA : Y≤A := fun z hz=>hz.1
  have hBW : B≤W := fun z hz=>thickening_mono (by linarith) K hz.1
  have hCW : C≤W := fun z hz=>thickening_mono (by linarith) K hz.1
  have hb : Bornology.IsBounded (points (B⊔C)) :=
    (hK.cthickening (r:=9*r)).isBounded.subset
      ((show points (B⊔C)⊆points W from sup_le hBW hCW).trans (thickening_subset_cthickening _ _))
  have hBne : (points B).Nonempty := hX.mono (fun _ hz=>hXB.2 (subset_closure hz))
  have hBCne : (points (B⊔C)).Nonempty := hBne.mono le_sup_left
  refine ⟨r,hr,hX,hY,hXB,hYC,hBC,hb,hBCne,hAW,hWO,hKA,hYA,hXA,hBW,hCW,?_,?_⟩
  · exact Set.disjoint_left.2 fun z hz hzB=>hzB.2 ((self_subset_cthickening K) hz)
  · exact Set.disjoint_left.2 fun z hz hzC=>hzC.2 ((self_subset_cthickening K) hz)

end IGBlueprint.Lib.N22_1

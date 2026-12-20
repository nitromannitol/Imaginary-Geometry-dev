import IGBlueprint.Lib.N22_1ExitSeamWindows
import IGBlueprint.Lib.N22_1SeamCollarData
import IGBlueprint.Lib.N22_1SeamCutoffs

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric TopologicalSpace
open LQGMetric
namespace IGBlueprint.Lib.N22_1
open IGBlueprint

/-- Fixed buffers, reference domains and grounded plateaus for all
traces contained in a compact exit region. -/
structure ExitSeamSetup (U O : Window) (K : Set ℂ) where
  r : ℝ
  pos : 0<r
  I : SeamCollarData K r (3*r)
  J : SeamCollarData K (5*r) (7*r)
  B : Window
  C : Window
  W : Window
  Xne : (points (collarWindow K r (3*r))).Nonempty
  Yne : (points (collarWindow K (5*r) (7*r))).Nonempty
  XB : insideCompactly (collarWindow K r (3*r)) B
  YC : insideCompactly (collarWindow K (5*r) (7*r)) C
  BC : Disjoint (points B) (points C)
  BCbounded : Bornology.IsBounded (points (B⊔C))
  BCne : (points (B⊔C)).Nonempty
  AW : insideCompactly (⟨thickening (7*r) K,isOpen_thickening⟩ : Window) W
  WO : insideCompactly W O
  WU : insideCompactly W U
  KA : K⊆thickening (7*r) K
  BW : B≤W
  CW : C≤W
  KB : Disjoint K (points B)
  KC : Disjoint K (points C)
  ψ : ℂ→ℝ
  θ : ℂ→ℝ
  ψplateau : plateau K U ψ 1
  ψone : EqOn ψ 1 (thickening (7*r) K)
  θplateau : plateau K U θ 1
  θsupport : tsupport θ⊆cthickening r K

namespace ExitSeamSetup
variable {U O : Window} {K : Set ℂ} (G : ExitSeamSetup U O K)

def A : Window := ⟨thickening (7*G.r) K,isOpen_thickening⟩
def X : Window := collarWindow K G.r (3*G.r)
def Y : Window := collarWindow K (5*G.r) (7*G.r)
def E : Window := ⟨(cthickening (5*G.r) K)ᶜ,isClosed_cthickening.isOpen_compl⟩
def EU : Window := U⊓G.E

theorem AO : insideCompactly G.A O :=
  ⟨G.AW.1,G.AW.2.trans (subset_closure.trans G.WO.2)⟩

theorem A_U : G.A≤U := fun _ hz=>G.WU.2 (subset_closure (G.AW.2 (subset_closure hz)))

theorem A_W : G.A≤G.W := fun _ hz=>G.AW.2 (subset_closure hz)

theorem Y_A : G.Y≤G.A := fun _ hz=>hz.1

theorem X_A : G.X≤G.A := fun _ hz=>thickening_mono (by linarith [G.pos]) K hz.1

theorem B_U : G.B≤U := fun _ hz=>G.WU.2 (subset_closure (G.BW hz))

theorem C_U : G.C≤U := fun _ hz=>G.WU.2 (subset_closure (G.CW hz))

theorem Wbounded : Bornology.IsBounded (points G.W) := G.WU.1.isBounded.subset subset_closure

theorem A_nonempty (hK : K.Nonempty) : (points G.A).Nonempty := hK.mono G.KA

theorem B_nonempty : (points G.B).Nonempty := G.Xne.mono (fun _ hz=>G.XB.2 (subset_closure hz))

theorem B_bounded : Bornology.IsBounded (points G.B) := G.BCbounded.subset le_sup_left

theorem C_bounded : Bornology.IsBounded (points G.C) := G.BCbounded.subset le_sup_right

theorem ψ_for_trace {T : Set ℂ} (hT : T⊆K) : plateau T U G.ψ 1 := by
  obtain ⟨hs,hc,hu,N,hN,hKN,hOne⟩ := G.ψplateau
  exact ⟨hs,hc,hu,N,hN,hT.trans hKN,hOne⟩

theorem θ_for_trace {T : Set ℂ} (hT : T⊆K) : plateau T U G.θ 1 := by
  obtain ⟨hs,hc,hu,N,hN,hKN,hOne⟩ := G.θplateau
  exact ⟨hs,hc,hu,N,hN,hT.trans hKN,hOne⟩

end ExitSeamSetup

theorem exists_exit_seam_setup {U O : Window} {K : Set ℂ} (hK : IsCompact K)
    (hKne : K.Nonempty) (hKO : K⊆points O) (hOU : O≤U) :
    Nonempty (ExitSeamSetup U O K) := by
  obtain ⟨r,hr,hXne,hYne,hXB,hYC,hBC,hbounded,hBCne,hAW,hWO,hKA,hYA,hXA,hBW,hCW,hKB,hKC⟩ :=
    exists_exit_seam_windows hK hKne hKO
  let B := collarWindow K (r/2) (4*r)
  let C := collarWindow K (9*r/2) (8*r)
  let W : Window := ⟨thickening (9*r) K,isOpen_thickening⟩
  obtain ⟨I⟩ := exists_seam_collar_data (d:=3*r) hK hKne hr (by linarith)
  obtain ⟨J⟩ := exists_seam_collar_data (d:=7*r) hK hKne (by positivity : 0<5*r) (by linarith)
  have hWU : insideCompactly W U := ⟨hWO.1,hWO.2.trans hOU⟩
  have hW : thickening (9*r) K⊆points U := subset_closure.trans hWU.2
  obtain ⟨ψ,hψ,hψone,hψsup⟩ := exists_supported_seam_plateau hK subset_rfl
    (by positivity : 0<7*r) (by linarith : 7*r<9*r) hW
  have hSmall : thickening r K⊆points U := (thickening_mono (by linarith : r≤9*r) K).trans hW
  obtain ⟨θ,hθ,_,hθsup⟩ := exists_supported_seam_plateau hK subset_rfl
    (by positivity : 0<r/2) (by linarith : r/2<r) hSmall
  exact ⟨⟨r,hr,I,J,B,C,W,hXne,hYne,hXB,hYC,hBC,hbounded,hBCne,hAW,hWO,hWU,hKA,hBW,hCW,hKB,hKC,
    ψ,θ,hψ,hψone,hθ,hθsup.trans (thickening_subset_cthickening _ _)⟩⟩

end IGBlueprint.Lib.N22_1

import IGBlueprint.Lib.N22_1BufferedCollar

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric TopologicalSpace
open LQGMetric LQGMetric.Blueprint
namespace IGBlueprint.Lib.N22_1
open IGBlueprint

/-- Buffered collar geometric and analytic data, usable with either
orientation of the two complementary sides. -/
structure SeamCollarData (K : Set ℂ) (a d : ℝ) where
  V : Window
  B : Window
  C : Window
  Z : Set ℂ
  ε : ℝ
  α : PlaneTest
  ψ : ℂ→ℝ
  θ : ℂ→ℝ
  Vne : (points V).Nonempty
  adm : ZBAdmissible V
  disj : Disjoint (points B) (points C)
  εpos : 0<ε
  nbhd : (nbhdO ε (points V)ᶜ:Set ℂ)⊆points (collarWindow K a d)
  VZ : Disjoint (points V) Z
  Zcollar : Z⊆points (collarWindow K a d)
  mass : IGBlueprint.mass α=1
  αZ : tsupport α⊆Z
  αnbhd : tsupport α⊆(nbhdO ε (points V)ᶜ:Set ℂ)
  ψsmooth : smooth ψ
  θsmooth : smooth θ
  ψcompact : HasCompactSupport ψ
  ψgrad : HasCompactSupport (fderiv ℝ ψ)
  θgrad : HasCompactSupport (fderiv ℝ θ)
  ψbounded : ∀ z,0≤ψ z ∧ ψ z≤1
  θbounded : ∀ z,0≤θ z ∧ θ z≤1
  ψside : tsupport ψ⊆points B
  θside : tsupport θ⊆points C
  transition : tsupport (fun z=>1-ψ z-θ z)⊆Z
  inner : thickening a K⊆points B
  outer : (cthickening d K)ᶜ⊆points C
  Binner : points B⊆thickening d K
  Couter : Disjoint (thickening a K) (points C)
  ψone : EqOn ψ 1 (cthickening a K)
  θone : EqOn θ 1 (thickening d K)ᶜ
  Cclosed : Disjoint (cthickening a K) (closure (points C))
  αB : Disjoint (tsupport α) (points B)
  αC : Disjoint (tsupport α) (points C)
  Bclosed : closure (points B)⊆thickening d K
  ψcomplement : tsupport (fun z=>1-ψ z)⊆(cthickening a K)ᶜ

theorem exists_seam_collar_data {K : Set ℂ} (hK : IsCompact K) (hKne : K.Nonempty)
    {a d : ℝ} (ha : 0<a) (had : a<d) : Nonempty (SeamCollarData K a d) := by
  obtain ⟨V,B,C,Z,ε,α,ψ,θ,hVne,hV,hBC,hε,hY,hZV,hZY,hα,hαZ,hαO,
    hψ,hθ,hψcs,hψK,hθK,hψb,hθb,hψB,hθC,hcut,hB,hC,hBi,hCo,hψone,hθone,hCcl,hαB,hαC,hBcl,hcomp⟩ :=
    buffered_collar_data hK hKne ha had
  exact ⟨⟨V,B,C,Z,ε,α,ψ,θ,hVne,hV,hBC,hε,hY,hZV,hZY,hα,hαZ,hαO,
    hψ,hθ,hψcs,hψK,hθK,hψb,hθb,hψB,hθC,hcut,hB,hC,hBi,hCo,hψone,hθone,hCcl,hαB,hαC,hBcl,hcomp⟩⟩

namespace SeamCollarData

variable {K : Set ℂ} {a d : ℝ} (J : SeamCollarData K a d)

theorem anchor_in_collar : tsupport J.α⊆points (collarWindow K a d) := J.αZ.trans J.Zcollar

theorem anchor_disjoint_germ : Disjoint (tsupport J.α) (points J.V) :=
    J.VZ.symm.mono_left J.αZ

theorem inner_retained_split : thickening d K∩closure (points J.C)⊆points (collarWindow K a d) := by
  intro z hz
  exact ⟨hz.1,fun h=>Set.disjoint_left.1 J.Cclosed h hz.2⟩

theorem exterior_retained_split : (cthickening a K)ᶜ∩closure (points J.B)⊆points (collarWindow K a d) :=
  fun z hz=>⟨J.Bclosed hz.2,hz.1⟩

theorem retained_exterior_orth : thickening d K⊆points (collarWindow K a d)∪(closure (points J.C))ᶜ := by
  intro z hz
  by_cases hc : z∈closure (points J.C)
  · exact Or.inl (J.inner_retained_split ⟨hz,hc⟩)
  · exact Or.inr hc

theorem abs_ψ (z : ℂ) : |J.ψ z|≤1 := by rw [abs_of_nonneg (J.ψbounded z).1];exact (J.ψbounded z).2

theorem abs_θ (z : ℂ) : |J.θ z|≤1 := by rw [abs_of_nonneg (J.θbounded z).1];exact (J.θbounded z).2

theorem transition_swap : tsupport (fun z=>1-J.θ z-J.ψ z)⊆J.Z := by
  have h : (fun z=>1-J.θ z-J.ψ z)=(fun z=>1-J.ψ z-J.θ z) := by funext z;ring
  rw [h]
  exact J.transition

end SeamCollarData
end IGBlueprint.Lib.N22_1

import IGBlueprint.Lib.N30_2ExteriorCutoff
import IGBlueprint.CompactExits

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric TopologicalSpace
namespace IGBlueprint.Lib.N22_1
open IGBlueprint LQGMetric

/-- The open region between two metric neighborhoods of a fixed
compact set is an actual collar window. -/
def collarWindow (K : Set ℂ) (a b : ℝ) : Window :=
  ⟨thickening b K\cthickening a K,isOpen_thickening.sdiff isClosed_cthickening⟩

theorem collarWindow_inside {K : Set ℂ} (hK : IsCompact K) {a b a' b' : ℝ}
    (ha : 0<a) (ha' : a'<a) (hb : b<b') (hb' : 0<b') :
    insideCompactly (collarWindow K a b) (collarWindow K a' b') := by
  have hcl : closure (points (collarWindow K a b))⊆cthickening b K∩(thickening a K)ᶜ := by
    apply closure_minimal _ (isClosed_cthickening.inter isOpen_thickening.isClosed_compl)
    intro z hz
    exact ⟨thickening_subset_cthickening _ _ hz.1,fun h=>hz.2 (thickening_subset_cthickening _ _ h)⟩
  refine ⟨hK.cthickening.of_isClosed_subset isClosed_closure (hcl.trans inter_subset_left),?_⟩
  intro z hz
  have hh := hcl hz
  exact ⟨cthickening_subset_thickening' hb' hb K hh.1,fun h=>hh.2 (cthickening_subset_thickening' ha ha' K h)⟩

theorem collarWindow_disjoint (K : Set ℂ) {a b c d : ℝ} (hbc : b≤c) :
    Disjoint (points (collarWindow K a b)) (points (collarWindow K c d)) := by
  apply Set.disjoint_left.2
  intro z hz hz'
  exact hz'.2 (thickening_subset_cthickening_of_le hbc K hz.1)

/-- The transition of two separated inner and outer smooth cutoffs
is supported entirely in an open collar. Their completed energy
multipliers split the subspace invisible on that collar. -/
theorem exists_collar_cutoffs {K : Set ℂ} (hK : IsCompact K)
    {a b c d : ℝ} (ha : 0<a) (hab : a<b) (hbc : b≤c) (hcd : c<d) :
    ∃ ψ θ : ℂ→ℝ,
      smooth ψ ∧ smooth θ ∧ HasCompactSupport ψ ∧
      HasCompactSupport (fderiv ℝ ψ) ∧ HasCompactSupport (fderiv ℝ θ) ∧
      (∀ z,0≤ψ z ∧ ψ z≤1) ∧ (∀ z,0≤θ z ∧ θ z≤1) ∧
      tsupport ψ⊆thickening b K ∧ tsupport θ⊆(cthickening c K)ᶜ ∧
      tsupport (fun z=>1-ψ z-θ z)⊆points (collarWindow K a d) ∧
      EqOn ψ 1 (cthickening a K) ∧ EqOn θ 1 (thickening d K)ᶜ := by
  let a' := (a+b)/2
  let c' := (c+d)/2
  have ha' : a<a' := by dsimp [a'];linarith
  have ha'b : a'<b := by dsimp [a'];linarith
  have hc' : c<c' := by dsimp [c'];linarith
  have hc'd : c'<d := by dsimp [c'];linarith
  let B : Window := ⟨thickening b K,isOpen_thickening⟩
  let D : Window := ⟨thickening d K,isOpen_thickening⟩
  obtain ⟨ψ,hψb,hψone⟩ := InteractingSLE.Sobolev.exists_cutoff_testOn (D:=B)
    (hK.cthickening (r:=a')) (cthickening_subset_thickening' (by linarith) ha'b K)
  obtain ⟨χ,hχb,hχone⟩ := InteractingSLE.Sobolev.exists_cutoff_testOn (D:=D)
    (hK.cthickening (r:=c')) (cthickening_subset_thickening' (by linarith) hc'd K)
  let θ (z : ℂ) := 1-χ z
  have hθs : smooth θ := contDiff_const.sub χ.contDiff
  have hθgrad : HasCompactSupport (fderiv ℝ θ) := by
    have he : fderiv ℝ θ=fun z=>-(fderiv ℝ (χ:ℂ→ℝ) z) := by
      funext z
      change fderiv ℝ (fun w=>1-χ w) z=_
      rw [fderiv_const_sub (1:ℝ)]
    rw [he]
    exact (χ.hasCompactSupport.fderiv (𝕜:=ℝ)).comp_left (g:=fun L : ℂ→L[ℝ]ℝ=>-L) (by simp)
  have hzθ : tsupport θ⊆(cthickening c K)ᶜ := by
    intro z hz hzC
    have hz' := cthickening_subset_thickening' (by linarith : 0<c') hc' K hzC
    have hnear : ∀ᶠ w in 𝓝 z,w∈thickening c' K := isOpen_thickening.mem_nhds hz'
    have hz0 : θ=ᶠ[𝓝 z] 0 := hnear.mono fun w hw=>by
      change 1-χ w=0
      rw [hχone (thickening_subset_cthickening _ _ hw)]
      simp
    exact (notMem_tsupport_iff_eventuallyEq.2 hz0) hz
  have he : (fun z=>1-ψ z-θ z)=(fun z=>χ z-ψ z) := by funext z;dsimp [θ];ring
  have hcut : tsupport (fun z=>1-ψ z-θ z)⊆points (collarWindow K a d) := by
    rw [he]
    intro z hz
    refine ⟨?_,?_⟩
    · have hs : tsupport (fun z=>χ z-ψ z)⊆tsupport χ∪tsupport ψ := by
        apply closure_minimal _ ((isClosed_tsupport χ).union (isClosed_tsupport ψ))
        intro w hw
        by_contra hn
        have h1 : w∉tsupport χ := fun h=>hn (Or.inl h)
        have h2 : w∉tsupport ψ := fun h=>hn (Or.inr h)
        exact hw (by simp [image_eq_zero_of_notMem_tsupport h1,image_eq_zero_of_notMem_tsupport h2])
      exact (union_subset χ.tsupport_subset (ψ.tsupport_subset.trans (thickening_mono (by linarith : b≤d) K))) (hs hz)
    · intro hza
      have hz' := cthickening_subset_thickening' (by linarith : 0<a') ha' K hza
      have hnear : ∀ᶠ w in 𝓝 z,w∈thickening a' K := isOpen_thickening.mem_nhds hz'
      have hzero : (fun z=>χ z-ψ z)=ᶠ[𝓝 z] 0 := by
        filter_upwards [hnear] with w hw
        have hw1 := thickening_subset_cthickening _ _ hw
        rw [hψone hw1,hχone ((cthickening_mono (by linarith : a'≤c') K) hw1)]
        simp
      exact (notMem_tsupport_iff_eventuallyEq.2 hzero) hz
  refine ⟨ψ,θ,ψ.contDiff,hθs,ψ.hasCompactSupport,ψ.hasCompactSupport.fderiv (𝕜:=ℝ), hθgrad,
    hψb,fun z=>⟨sub_nonneg.2 (hχb z).2,sub_le_self _ (hχb z).1⟩,
    ψ.tsupport_subset,hzθ,hcut,fun z hz=>hψone ((cthickening_mono ha'.le K) hz),?_⟩
  intro z hz
  change 1-χ z=1
  rw [show χ z=0 from image_eq_zero_of_notMem_tsupport fun hs=>hz (χ.tsupport_subset hs),sub_zero]

end IGBlueprint.Lib.N22_1

import IGBlueprint.Lib.N22_1CollarWindows
import IGBlueprint.Lib.N22_1AdmissibleBall
import Mathlib.Topology.Order.IntermediateValue

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric TopologicalSpace
open LQGMetric LQGMetric.Blueprint
namespace IGBlueprint.Lib.N22_1
open IGBlueprint

/-- Every positive-width collar of a nonempty compact set has an
actual nonempty open observation window. -/
theorem collarWindow_nonempty {K : Set ℂ} (hK : IsCompact K) (hKne : K.Nonempty)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) : (points (collarWindow K a b)).Nonempty := by
  obtain ⟨x,hx⟩ := hKne
  have hKne : K.Nonempty := ⟨x,hx⟩
  obtain ⟨R,hR⟩ := hK.isBounded.subset_closedBall (0:ℂ)
  let r := max R 0
  let y : ℂ := ((r+b+1:ℝ):ℂ)
  have hy : b+1 ≤ infDist y K := by
    apply (le_infDist hKne).2
    intro z hz
    have hz' := mem_closedBall_zero_iff.1 (hR hz)
    have hyn : ‖y‖=r+b+1 := by
      rw [show y=((r+b+1:ℝ):ℂ) from rfl,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg]
      have := le_max_right R 0
      linarith
    have ht : ‖y‖≤dist y z+‖z‖ := by
      rw [dist_eq_norm]
      calc ‖y‖=‖y-z+z‖ := by rw [sub_add_cancel]
           _≤‖y-z‖+‖z‖ := norm_add_le _ _
    rw [hyn] at ht
    have := le_max_left R 0
    linarith
  have hxm : infDist x K=0 := infDist_zero_of_mem hx
  let m := (a+b)/2
  have ham : a < m := by dsimp [m];linarith
  have hmb : m < b := by dsimp [m];linarith
  have hm : m ∈ Icc (infDist x K) (infDist y K) := by rw [hxm];exact ⟨by linarith,by linarith⟩
  obtain ⟨z,hz⟩ := intermediate_value_univ x y (continuous_infDist_pt (s:=K)) hm
  change infDist z K=m at hz
  refine ⟨z,?_,?_⟩
  · apply (mem_thickening_iff_infDist_lt hKne).2
    rw [hz]
    exact hmb
  · intro h
    have h' := cthickening_subset_thickening' (by linarith : 0 < m) ham K h
    have hh := (mem_thickening_iff_infDist_lt hKne).1 h'
    rw [hz] at hh
    exact (lt_irrefl m) hh

/-- The open complement of a thinner collar is admissible by any
omitted ball, and its thin germ neighborhood fits in the larger collar. -/
theorem collar_germ_geometry {K : Set ℂ} (hK : IsCompact K) (hKne : K.Nonempty)
    {a b c d ε : ℝ} (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hcd : c < d) (hε : 0 < ε) (hε₁ : a+ε < b) (hε₂ : c+ε < d) :
    let V : Window := ⟨thickening b K ∪ (cthickening c K)ᶜ,
      isOpen_thickening.union isClosed_cthickening.isOpen_compl⟩
    (points V).Nonempty ∧ ZBAdmissible V ∧
      Disjoint (points V) (points (collarWindow K b c)) ∧
      (nbhdO ε (points V)ᶜ:Set ℂ)⊆points (collarWindow K a d) ∧
      ∃ α : PlaneTest,mass α=1 ∧ tsupport α⊆points (collarWindow K b c) ∧
        tsupport α⊆(nbhdO ε (points V)ᶜ:Set ℂ) := by
  intro V
  have hVne : (points V).Nonempty := hKne.mono ((self_subset_thickening (by linarith : 0 < b) K).trans subset_union_left)
  let Z := collarWindow K b c
  have hZne : (points Z).Nonempty := collarWindow_nonempty hK hKne (by linarith) hbc
  have hZV : Disjoint (points V) (points Z) := by
    apply Set.disjoint_left.2
    intro z hz hzZ
    rcases hz with hb'|hc'
    · exact hzZ.2 (thickening_subset_cthickening _ _ hb')
    · exact hc' (thickening_subset_cthickening _ _ hzZ.1)
  obtain ⟨z,hz⟩ := hZne
  have hZne : (points Z).Nonempty := ⟨z,hz⟩
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.1 Z.isOpen z hz
  have hAdm := zbAdmissible_of_disjoint_ball hδ (hZV.mono_right hball)
  have hZsub : points Z⊆(points V)ᶜ := fun z hz hv=>Set.disjoint_left.1 hZV hv hz
  have hSub : (nbhdO ε (points V)ᶜ:Set ℂ)⊆points (collarWindow K a d) := by
    intro z hz
    obtain ⟨y,hy,hyz⟩ := mem_thickening_iff.1 hz
    have hyB : y∉thickening b K := fun h=>hy (Or.inl h)
    have hyC : y∈cthickening c K := by by_contra h;exact hy (Or.inr h)
    constructor
    · let c' := (c+(d-ε))/2
      have hc' : c < c' := by dsimp [c'];linarith
      have hc'd : c'+ε < d := by dsimp [c'];linarith
      obtain ⟨w,hw,hyw⟩ := mem_thickening_iff.1 (cthickening_subset_thickening' (by linarith : 0 < c') hc' K hyC)
      exact mem_thickening_iff.2 ⟨w,hw,(dist_triangle z y w).trans_lt (by linarith)⟩
    · intro hzA
      let a' := (a+(b-ε))/2
      have ha' : a < a' := by dsimp [a'];linarith
      have ha'b : a'+ε < b := by dsimp [a'];linarith
      obtain ⟨w,hw,hzw⟩ := mem_thickening_iff.1 (cthickening_subset_thickening' (by linarith : 0 < a') ha' K hzA)
      apply hyB
      refine mem_thickening_iff.2 ⟨w,hw,(dist_triangle y z w).trans_lt ?_⟩
      rw [dist_comm y z]
      linarith
  obtain ⟨α,hα⟩ := N30_2BoundaryHilbertSchmidt.exists_unit_anchor hZne
  let A := InteractingSLE.GFF.testIncl Z (⊤:Window) α
  have hAe : (A:ℂ→ℝ)=α := InteractingSLE.GFF.coe_testIncl le_top α
  have hA : mass A=1 := by unfold mass;rw [hAe];exact hα
  have hAs : tsupport A⊆points Z := by rw [hAe];exact α.tsupport_subset
  refine ⟨hVne,hAdm,hZV,hSub,A,hA,hAs,?_⟩
  exact hAs.trans (hZsub.trans (self_subset_thickening hε _))

end IGBlueprint.Lib.N22_1

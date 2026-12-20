import IGBlueprint.Lib.N37_3Obs
import IGBlueprint.Lib.N37_3Exh
import InteractingSLE.Spec.Supplement.SB2MjCorr

/-!
# Node 37.3: the collar of a cut-off avoids the cap

For the cut-offs `w j` of an exhaustion (`w j = v − u₀` on the closed middle caps):

* `laplacian_cutoff_eq_zero`: `Δ (w j) = 0` on the middle inside of cap `j` (both `v` and the
  word mean are harmonic in `H`);
* `disjoint_tsupport_collarT`: the collar tests of `w j` are supported off that middle inside;
* `mem_middle_of_closure_inner`: the closed inner cap lies, off `ℝ`, in the middle inside;
* `tsupport_collarT_subset_dom`: if the hull at time `s` lies in the closed inner cap, the collar
  tests are supported in the chart domain, so `eval_eq_active_pull` applies to them.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Laplacian

namespace IGBlueprint.Lib.N37_3Co

open IGBlueprint LQGMetric
open InteractingSLE (Chart)

theorem laplacian_cutoff_eq_zero {d : RootData} {v : ℂ → ℝ} (hd : d.valid v) {I : Set ℝ}
    (E : N37_3Ed.Exhaust I) {w : ℕ → ℂ → ℝ}
    (hwK : ∀ j, ∀ z ∈ E.K j, 0 < z.im → w j z = v z - d.word.mean d.k z) (j : ℕ) {z : ℂ}
    (hz : z ∈ points (E.N j).middle.inside) : Δ (w j) z = 0 := by
  have hU : IsOpen (points (E.N j).middle.inside) := (E.N j).middle.inside.isOpen
  have hH : points (E.N j).middle.inside ⊆ QuantumZipper.H :=
    N37_3Ed.points_subset_H (E.valid j).2.1
  have heq : w j =ᶠ[𝓝 z] v - d.word.mean d.k := by
    filter_upwards [hU.mem_nhds hz] with y hy
    exact hwK j y (E.mem_K le_rfl hy) (hH hy)
  have hzH : z ∈ QuantumZipper.H := hH hz
  have hv : InnerProductSpace.HarmonicAt v z := hd.2.2.2.2.2.2.1 z hzH
  have hm : InnerProductSpace.HarmonicAt (d.word.mean d.k) z := N37_3A.harmonic_mean d.word d.k z hzH
  have h1 := (InnerProductSpace.laplacian_congr_nhds heq).self_of_nhds
  rw [h1]
  exact (hv.sub hm).2.self_of_nhds

theorem disjoint_tsupport_laplacian {d : RootData} {v : ℂ → ℝ} (hd : d.valid v) {I : Set ℝ}
    (E : N37_3Ed.Exhaust I) {w : ℕ → ℂ → ℝ}
    (hwK : ∀ j, ∀ z ∈ E.K j, 0 < z.im → w j z = v z - d.word.mean d.k z) (j : ℕ) :
    Disjoint (tsupport (Δ (w j))) (points (E.N j).middle.inside) := by
  refine Disjoint.closure_left ?_ (E.N j).middle.inside.isOpen
  rw [Set.disjoint_left]
  intro z hz hzU
  exact hz (laplacian_cutoff_eq_zero hd E hwK j hzU)

theorem tsupport_collarT_subset {G : ℂ → ℝ} (hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G)
    (hGc : HasCompactSupport G) (n : ℕ) :
    tsupport (N37_3Ob.collarT hG hGc n) ⊆ tsupport (Δ G) := by
  refine (tsupport_mul_subset_right (f := fun _ => -(2 * Real.pi)⁻¹)
    (g := fun z => N37_3.lift n z * Δ G z)).trans ?_
  exact tsupport_mul_subset_right

theorem disjoint_tsupport_collarT {d : RootData} {v : ℂ → ℝ} (hd : d.valid v) {I : Set ℝ}
    (E : N37_3Ed.Exhaust I) {w : ℕ → ℂ → ℝ}
    (hwK : ∀ j, ∀ z ∈ E.K j, 0 < z.im → w j z = v z - d.word.mean d.k z) (j : ℕ)
    (hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (w j)) (hGc : HasCompactSupport (w j)) (n : ℕ) :
    Disjoint (tsupport (N37_3Ob.collarT hG hGc n)) (points (E.N j).middle.inside) :=
  (disjoint_tsupport_laplacian hd E hwK j).mono_left (tsupport_collarT_subset hG hGc n)

/-- **The closed inner cap lies, off `ℝ`, in the middle inside.** -/
theorem mem_middle_of_closure_inner {N : Nest} (hN : N.valid) {z : ℂ} (hz : z ∈ QuantumZipper.H)
    (hcl : pt z ∈ closure (onSphere N.inner.inside)) : z ∈ points N.middle.inside := by
  obtain ⟨-, hmv, -, hw, -⟩ := hN
  obtain ⟨-, -, hsub, hdisj⟩ := hw
  have h1 : pt z ∈ closure (onSphere N.middle.inside) := closure_mono hsub hcl
  have h2 : pt z ∉ N.middle.edge.trace := fun h => Set.disjoint_left.1 hdisj hcl h
  by_cases hin : pt z ∈ onSphere N.middle.inside
  · obtain ⟨y, hy, hyz⟩ := hin
    have : y = z := OnePoint.coe_injective hyz
    rwa [← this]
  · have hfr : pt z ∈ frontier (onSphere N.middle.inside) := ⟨h1, by
      rwa [(N37_3.isOpen_onSphere _).interior_eq]⟩
    rw [hmv.2.2.2.2.2.2.1] at hfr
    rcases hfr with h | ⟨x, -, hx⟩
    · exact absurd h h2
    · exfalso
      have hxz : ((x : ℝ) : ℂ) = z := OnePoint.coe_injective hx
      have : (0 : ℝ) < z.im := hz
      rw [← hxz, Complex.ofReal_im] at this
      exact lt_irrefl 0 this

/-- A point of `H` off the hull is in the chart domain. -/
theorem mem_dom_of_notMem_hull {W : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0) {t : ℝ}
    (ht : 0 ≤ t) {z : ℂ} (hz : z ∈ QuantumZipper.H) (hK : z ∉ QuantumZipper.fwdHull W t) :
    z ∈ (N37_3.lchart W t).dom :=
  (InteractingSLE.Theorem14.SB.Mj.mem_dom_loewner_iff Chart.isConformal_id hW hW0 ht
    (N37_3.isConformal_lchart hW hW0 ht) hz).2 hK

/-- **The collar tests are supported in the chart domain** when the hull at time `s` lies in the
closed inner cap `j`. -/
theorem tsupport_collarT_subset_dom {d : RootData} {v : ℂ → ℝ} (hd : d.valid v) {I : Set ℝ}
    (E : N37_3Ed.Exhaust I) {w : ℕ → ℂ → ℝ}
    (hwK : ∀ j, ∀ z ∈ E.K j, 0 < z.im → w j z = v z - d.word.mean d.k z) (j : ℕ)
    (hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (w j)) (hGc : HasCompactSupport (w j)) (n : ℕ)
    {W : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0) {t : ℝ} (ht : 0 ≤ t)
    (hK : ∀ z ∈ QuantumZipper.fwdHull W t, pt z ∈ closure (onSphere (E.N j).inner.inside)) :
    tsupport (N37_3Ob.collarT hG hGc n) ⊆ (N37_3.lchart W t).dom := by
  intro z hz
  have hzH : z ∈ QuantumZipper.H := (N37_3Ob.collarT hG hGc n).tsupport_subset hz
  refine mem_dom_of_notMem_hull hW hW0 ht hzH fun hzK => ?_
  have hmid := mem_middle_of_closure_inner (E.valid j) hzH (hK z hzK)
  exact Set.disjoint_left.1 (disjoint_tsupport_collarT hd E hwK j hG hGc n) hz hmid

end IGBlueprint.Lib.N37_3Co

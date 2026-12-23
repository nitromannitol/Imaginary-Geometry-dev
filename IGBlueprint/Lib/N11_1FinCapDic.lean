import IGBlueprint.Lib.N11_1FinCapBdr
import IGBlueprint.Lib.N11_1FinCapGau

/-! # Node 11.1, `CapDensity`: tests of the gates and tests in the plane

`Dic C c ψ`: the test `ψ` in the plane is the sum of the tests `c i` of the gates. Every test in the observed
parts is such a sum (`exists_dic'`), and its pairings are the observations (`Dic.obs`). -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Filter Topology Set Function Metric
open IGBlueprint.Lib.N11_1FinCov
open IGBlueprint.Lib.N11_1FinRail
open IGBlueprint.Lib.N11_1FinGeo
open IGBlueprint.Lib.N11_1FinDefs

namespace IGBlueprint.Lib.N11_1FinCap

open IGBlueprint

section Moved

variable {f g : ℂ → ℂ} {S : Set ℂ} {φ φ' ψ ψ' : HTest}

theorem Mv.congr (hS : IsOpen S) (h : Mv f S φ ψ) (e : EqOn g f S) : Mv g S φ ψ where
  from_ := h.from_
  to_ := by rw [e.image_eq]; exact h.to_
  eq := fun z hz => by
    rw [e hz, (e.eventuallyEq_of_mem (hS.mem_nhds hz)).deriv_eq, h.eq z hz]

theorem Mv.zero (f : ℂ → ℂ) (S : Set ℂ) : Mv f S 0 0 where
  from_ := by
    have : (⇑(0 : HTest) : ℂ → ℝ) = 0 := rfl
    rw [this, tsupport_zero]; exact empty_subset _
  to_ := by
    have : (⇑(0 : HTest) : ℂ → ℝ) = 0 := rfl
    rw [this, tsupport_zero]; exact empty_subset _
  eq := fun z _ => zero_mul _

theorem Mv.add (h : Mv f S φ ψ) (h' : Mv f S φ' ψ') : Mv f S (φ + φ') (ψ + ψ') := by
  have := h.comb h' 1
  rwa [one_smul, one_smul] at this

theorem Mv.sum {ι : Type*} (J : Finset ι) {φ ψ : ι → HTest} (h : ∀ i ∈ J, Mv f S (φ i) (ψ i)) :
    Mv f S (∑ i ∈ J, φ i) (∑ i ∈ J, ψ i) := by
  classical
  induction J using Finset.induction_on with
  | empty => exact Mv.zero f S
  | insert a J ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem sum_test {ι : Type*} (J : Finset ι) (ψ : ι → HTest) (z : ℂ) : (∑ i ∈ J, ψ i) z = ∑ i ∈ J, ψ i z := by
  classical
  induction J using Finset.induction_on with
  | empty => rfl
  | insert a J ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    rfl

/-- The inverse map moves the test back. -/
theorem Mv.symm (hS : IsOpen S) (hd : DifferentiableOn ℂ f S) (hi : InjOn f S)
    (h : Mv (invFunOn f S) (f '' S) ψ φ) : Mv f S φ ψ where
  from_ := h.to_.trans (by rintro _ ⟨y, hy, rfl⟩; exact invFunOn_mem hy)
  to_ := h.from_
  eq := fun z hz => by
    have hop : IsOpen (f '' S) := QuantumZipper.CA.isOpen_image_of_injOn hS hd hi hS Subset.rfl
    have hz' : f z ∈ f '' S := mem_image_of_mem _ hz
    have hinv : ∀ v ∈ S, invFunOn f S (f v) = v := fun v hv =>
      hi (invFunOn_mem (mem_image_of_mem f hv)) hv (invFunOn_eq (mem_image_of_mem f hv))
    have h1 := h.eq _ hz'
    rw [hinv z hz] at h1
    have h2 : deriv (invFunOn f S) (f z) * deriv f z = 1 := by
      rw [← deriv_comp z ((inv_diff hS hd hi).differentiableAt (hop.mem_nhds hz'))
        (hd.differentiableAt (hS.mem_nhds hz))]
      have h3 : invFunOn f S ∘ f =ᶠ[𝓝 z] id := by
        filter_upwards [hS.mem_nhds hz] with v hv using hinv v hv
      rw [h3.deriv_eq, deriv_id]
    have h3 : ‖deriv (invFunOn f S) (f z)‖ * ‖deriv f z‖ = 1 := by rw [← norm_mul, h2, norm_one]
    rw [← h1, mul_assoc, ← mul_pow, h3, one_pow, mul_one]

end Moved

theorem slab_H : points slab ⊆ IGBlueprint.H := fun _ hz => hz.2.1

/-- A test of the gate as a test of the half-plane. -/
def toH (φ : Test slab) : HTest := ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans slab_H⟩

theorem toH_apply (φ : Test slab) (z : ℂ) : toH φ z = φ z := rfl

variable {n : ℕ} {C : Comparison n} {s : Twin} {m : SphereMap} {N : ℕ} {B δ k : ℝ}

/-- `ψ` is the sum of the tests `c i` of the gates. -/
def Dic (C : Comparison n) (c : Fin n → Test slab) (ψ : HTest) : Prop :=
  ∃ ψi : Fin n → HTest, (∀ i, Mv (gf (C.A false) i) (points slab) (toH (c i)) (ψi i)) ∧ ψ = ∑ i, ψi i

section Row

variable (hC : C.valid N B δ)
include hC

theorem gs_up (i : Fin n) : MapsTo (gf (C.A false) i) (points slab) IGBlueprint.H := fun _ hv =>
  dm_H (hC.2.2.2.1 false).1 (gf_mem (hC.2.2.2.1 false) i (slab_box hv))

omit hC in
theorem tsupport_sum {ι : Type*} (J : Finset ι) {ψ : ι → HTest} {S : Set ℂ} (h : ∀ i ∈ J, tsupport (ψ i) ⊆ S) :
    tsupport ⇑(∑ i ∈ J, ψ i) ⊆ S := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    have : (⇑(0 : HTest) : ℂ → ℝ) = 0 := rfl
    rw [Finset.sum_empty, this, tsupport_zero]; exact empty_subset _
  | insert a J ha ih =>
    rw [Finset.sum_insert ha]
    exact (tsupport_add (ψ a : ℂ → ℝ) _).trans (union_subset (h a (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

end Row

end IGBlueprint.Lib.N11_1FinCap

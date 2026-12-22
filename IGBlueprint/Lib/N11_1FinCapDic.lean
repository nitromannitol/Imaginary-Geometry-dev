import IGBlueprint.Lib.N11_1FinCapDel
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

theorem gs_diff (i : Fin n) : DifferentiableOn ℂ (gf (C.A false) i) (points slab) :=
  (gf_diff (hC.2.2.2.1 false) i).mono slab_box

theorem gs_inj (i : Fin n) : InjOn (gf (C.A false) i) (points slab) := fun v hv v' hv' e => by
  have hv0 := hC.2.2.2.1 false
  have h2 := congrArg (nc (C.A false).d) e
  rw [nc_gf hv0 _ (slab_box hv), nc_gf hv0 _ (slab_box hv')] at h2
  exact (gp_rail hv0 i).inj (box_tall (slab_box hv)) (box_tall (slab_box hv')) h2

theorem gs_up (i : Fin n) : MapsTo (gf (C.A false) i) (points slab) IGBlueprint.H := fun _ hv =>
  dm_H (hC.2.2.2.1 false).1 (gf_mem (hC.2.2.2.1 false) i (slab_box hv))

omit hC in
theorem Vs_iff {z : ℂ} : z ∈ Vs n (rw' (C.A false)) ↔ ∃ i, z ∈ gf (C.A false) i '' points slab := by
  constructor
  · rintro ⟨ξ, hξ, rfl⟩
    obtain ⟨i, hi⟩ := mem_sl.1 hξ.1
    have h1 : |ξ.re - 10 * i| < 4 := abs_lt.2 ⟨by linarith [hi.1], by linarith [hi.2]⟩
    refine ⟨i, ξ - ((10 * (i : ℝ) : ℝ) : ℂ), ⟨?_, ?_⟩, (rw'_eq _ h1).symm⟩
    · rw [Complex.sub_re, Complex.ofReal_re]
      exact ⟨by linarith [hi.1], by linarith [hi.2]⟩
    · rw [Complex.sub_im, Complex.ofReal_im, sub_zero]; exact hξ.2
  · rintro ⟨i, w, hw, rfl⟩
    have h4 : (w + ((10 * (i : ℝ) : ℝ) : ℂ)) - ((10 * (i : ℝ) : ℝ) : ℂ) ∈ box J 0 1 := by
      rw [add_sub_cancel_right]; exact slab_box hw
    refine ⟨w + ((10 * (i : ℝ) : ℝ) : ℂ), ⟨mem_sl.2 ⟨i, ?_⟩, (sh_box.1 h4).2⟩, ?_⟩
    · rw [Complex.add_re, Complex.ofReal_re]
      have h1 : 1 < w.re ∧ w.re < 3 := hw.1
      exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
    · rw [rw'_eq _ (sh_box.1 h4).1, add_sub_cancel_right]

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

theorem Dic.supp {c : Fin n → Test slab} {ψ : HTest} (h : Dic C c ψ) : tsupport ψ ⊆ Vs n (rw' (C.A false)) := by
  obtain ⟨ψi, h1, rfl⟩ := h
  exact tsupport_sum _ fun i _ => (h1 i).to_.trans fun z hz => Vs_iff.2 ⟨i, hz⟩

theorem exists_dic (c : Fin n → Test slab) : ∃ ψ, Dic C c ψ := by
  choose ψi h using fun i => mv_exists slab.isOpen (gs_diff hC i) (gs_inj hC i) (gs_up hC i)
    (φ := toH (c i)) (c i).tsupport_subset
  exact ⟨_, ψi, h, rfl⟩

/-- **Every test in the observed parts is a sum of tests of the gates.** -/
theorem exists_dic' {ψ : HTest} (hψ : tsupport ψ ⊆ Vs n (rw' (C.A false))) : ∃ c, Dic C c ψ := by
  classical
  set T : Fin n → Set ℂ := fun i => gf (C.A false) i '' points slab with hT
  have hTo : ∀ i, IsOpen (T i) := fun i =>
    QuantumZipper.CA.isOpen_image_of_injOn slab.isOpen (gs_diff hC i) (gs_inj hC i) slab.isOpen Subset.rfl
  have hTd : ∀ i j, ∀ z, z ∈ T i → z ∈ T j → i = j := fun i j z => by
    rintro ⟨w, hw, rfl⟩ ⟨w', hw', e⟩
    by_contra hne
    exact gp_disj (hC.2.2.2.1 false) hne (slab_box hw) (slab_box hw') e.symm
  set χ : Fin n → ℂ → ℝ := fun i => (T i).indicator 1 with hχ
  have hχ1 : ∀ i j z, z ∈ T j → χ i =ᶠ[𝓝 z] fun _ => if i = j then 1 else 0 := fun i j z hz => by
    filter_upwards [(hTo j).mem_nhds hz] with v hv
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl]; exact indicator_of_mem hv _
    · rw [ite_eq_right hij]
      exact indicator_of_notMem (fun h' => hij (hTd i j v h' hv)) _
  have hsm : ∀ i, ∀ z ∈ tsupport ψ, ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (χ i) z := fun i z hz => by
    obtain ⟨j, hj⟩ := Vs_iff.1 (hψ hz)
    exact contDiffAt_const.congr_of_eventuallyEq (hχ1 i j z hj)
  set ψi : Fin n → HTest := fun i => mt (χ i) ψ (hsm i) with hψi
  have hsup : ∀ i, tsupport (ψi i) ⊆ T i := fun i z hz => by
    obtain ⟨j, hj⟩ := Vs_iff.1 (hψ (mt_supp hz))
    by_cases hij : i = j
    · subst hij; exact hj
    · refine absurd hz (notMem_tsupport_iff_eventuallyEq.2 ?_)
      filter_upwards [hχ1 i j z hj] with v hv
      show χ i v * ψ v = 0
      rw [hv, ite_eq_right hij, zero_mul]
  have hex : ∀ i, ∃ c : Test slab, Mv (gf (C.A false) i) (points slab) (toH c) (ψi i) := fun i => by
    have hinv : ∀ y ∈ T i, invFunOn (gf (C.A false) i) (points slab) y ∈ points slab := fun y hy => invFunOn_mem hy
    obtain ⟨c, hc⟩ := mv_exists (hTo i) (inv_diff slab.isOpen (gs_diff hC i) (gs_inj hC i))
      (fun y hy y' hy' e => by rw [← invFunOn_eq hy, ← invFunOn_eq hy']; exact congrArg _ e)
      (fun y hy => slab_H (hinv y hy)) (hsup i)
    have hcs : tsupport c ⊆ points slab := hc.to_.trans (by rintro _ ⟨y, hy, rfl⟩; exact hinv y hy)
    exact ⟨⟨c, c.contDiff, c.hasCompactSupport, hcs⟩, Mv.symm slab.isOpen (gs_diff hC i) (gs_inj hC i) hc⟩
  choose c hc using hex
  refine ⟨c, ψi, hc, ?_⟩
  ext z
  rw [sum_test]
  by_cases hz : z ∈ tsupport ψ
  · obtain ⟨j, hj⟩ := Vs_iff.1 (hψ hz)
    have h1 : ∀ i, ψi i z = if i = j then ψ z else 0 := fun i => by
      show χ i z * ψ z = _
      rw [(hχ1 i j z hj).eq_of_nhds]
      split_ifs <;> simp
    simp [h1]
  · have h0 := image_eq_zero_of_notMem_tsupport hz
    have h1 : ∀ i, ψi i z = 0 := fun i => by
      show χ i z * ψ z = _
      rw [h0, mul_zero]
    simp [h1, h0]

end Row

end IGBlueprint.Lib.N11_1FinCap

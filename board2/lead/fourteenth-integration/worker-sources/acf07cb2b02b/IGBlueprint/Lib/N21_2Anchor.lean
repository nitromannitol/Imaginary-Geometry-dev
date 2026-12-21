import IGBlueprint.Lib.N21_2
import IGBlueprint.Lib.N25_2FieldBasics

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Real NNReal ENNReal
namespace IGBlueprint.Lib.N21_2
open IGBlueprint LQGMetric

variable {W : Window}

theorem shift_apply_window (g : Fld W) (c : ℝ) (φ : Test W) :
    shift g c φ=g φ+c*mass φ := by
  show g φ+regular W (fun _=>c) φ=_
  rw [N25_2.regular_apply (locallyIntegrableOn_const c),integral_const_mul]
  rfl

theorem shift_zero_window (g : Fld W) : shift g 0=g :=
  DFunLike.ext _ _ fun φ=>by rw [shift_apply_window,zero_mul,add_zero]

theorem shift_shift_window (g : Fld W) (a b : ℝ) :
    shift (shift g a) b=shift g (a+b) :=
  DFunLike.ext _ _ fun φ=>by rw [shift_apply_window,shift_apply_window,shift_apply_window];ring

theorem fieldCongr_equivalence_window (r : ℝ) : Equivalence (fieldCongr (U:=W) r) where
  refl g := ⟨0,by rw [Int.cast_zero,zero_mul,shift_zero_window]⟩
  symm := by
    rintro g k ⟨j,rfl⟩
    refine ⟨-j,?_⟩
    rw [shift_shift_window]
    push_cast
    rw [show (j:ℝ)*r+-(j:ℝ)*r=0 by ring,shift_zero_window]
  trans := by
    rintro g k l ⟨j,rfl⟩ ⟨i,rfl⟩
    refine ⟨j+i,?_⟩
    rw [shift_shift_window]
    push_cast
    ring_nf

theorem reduce_eq_iff_window {r : ℝ} {g k : Fld W} :
    reduceField r g=reduceField r k ↔ fieldCongr r g k :=
  ⟨fun h=>(fieldCongr_equivalence_window r).eqvGen_iff.mp (Quot.eqvGen_exact h),Quot.sound⟩

/-- Fix the unique lift of a height class with its value on a prescribed
unit-mass test in one period. The same test can be used in all nested windows. -/
def anchorField (r : ℝ) (φ : Test W) (g : Fld W) : Fld W :=
  shift g ((-⌊g φ/r⌋:ℤ)*r)

theorem anchorField_mem {r : ℝ} (hr : 0<r) {φ : Test W} (hφ : mass φ=1) (g : Fld W) :
    anchorField r φ g φ∈Ico 0 r := by
  unfold anchorField
  set c := g φ
  rw [shift_apply_window,hφ]
  have h1 : (⌊c/r⌋:ℝ)≤c/r := Int.floor_le _
  have h2 : c/r<(⌊c/r⌋:ℝ)+1 := Int.lt_floor_add_one _
  have h1' : (⌊c/r⌋:ℝ)*r≤c := by
    have := mul_le_mul_of_nonneg_right h1 hr.le
    rwa [div_mul_cancel₀ _ hr.ne'] at this
  have h2' : c<((⌊c/r⌋:ℝ)+1)*r := by
    have := mul_lt_mul_of_pos_right h2 hr
    rwa [div_mul_cancel₀ _ hr.ne'] at this
  push_cast
  constructor <;> nlinarith

theorem anchorField_unique {r : ℝ} (hr : 0<r) {φ : Test W} (hφ : mass φ=1)
    {g k : Fld W} (hgk : fieldCongr r g k) (hg : g φ∈Ico 0 r) (hk : k φ∈Ico 0 r) :
    g=k := by
  obtain ⟨j,rfl⟩ := hgk
  rw [shift_apply_window,hφ,mul_one] at hk
  have hj1 : (j:ℝ)<1 := by by_contra! h; nlinarith [hg.1,hk.2]
  have hj2 : (-1:ℝ)<j := by by_contra! h; nlinarith [hg.2,hk.1]
  have hj : j=0 := by
    have a : j<1 := by exact_mod_cast hj1
    have b : -1<j := by exact_mod_cast hj2
    omega
  rw [hj,Int.cast_zero,zero_mul,shift_zero_window]

theorem anchorField_congr {r : ℝ} (hr : 0<r) {φ : Test W} (hφ : mass φ=1)
    {g k : Fld W} (hgk : fieldCongr r g k) :
    anchorField r φ g=anchorField r φ k := by
  apply anchorField_unique hr hφ _ (anchorField_mem hr hφ g) (anchorField_mem hr hφ k)
  apply reduce_eq_iff_window.mp
  exact (Quot.sound (show fieldCongr r g (anchorField r φ g) from ⟨_,rfl⟩)).symm.trans
    ((Quot.sound hgk).trans (Quot.sound ⟨_,rfl⟩))

def anchorLift {r : ℝ} (hr : 0<r) {φ : Test W} (hφ : mass φ=1) (h : ModField W r) : Fld W :=
  Quot.lift (anchorField r φ) (fun _ _ h=>anchorField_congr hr hφ h) h

theorem anchorLift_reduce {r : ℝ} (hr : 0<r) {φ : Test W} (hφ : mass φ=1) (g : Fld W) :
    anchorLift hr hφ (reduceField r g)=anchorField r φ g := rfl

theorem reduce_anchorLift {r : ℝ} (hr : 0<r) {φ : Test W} (hφ : mass φ=1) (h : ModField W r) :
    reduceField r (anchorLift hr hφ h)=h := by
  obtain ⟨g,rfl⟩ := Quot.exists_rep h
  change reduceField r (anchorField r φ g)=reduceField r g
  exact (Quot.sound ⟨_,rfl⟩).symm

theorem measurable_anchorField (r : ℝ) (φ : Test W) : Measurable (anchorField r φ) := by
  refine measurable_distOn_iff.2 fun ψ=>?_
  have e : (fun g : Fld W=>anchorField r φ g ψ)=fun g=>
      g ψ+((-⌊g φ/r⌋:ℤ):ℝ)*r*mass ψ := by
    funext g
    unfold anchorField
    rw [shift_apply_window]
  rw [e]
  have hf : Measurable fun g : Fld W=>⌊g φ/r⌋ :=
    ((measurable_distOn_apply φ).div_const r).floor
  exact (measurable_distOn_apply ψ).add (((measurable_from_top.comp hf.neg).mul_const r).mul_const _)

theorem measurable_anchorLift {r : ℝ} (hr : 0<r) {φ : Test W} (hφ : mass φ=1) :
    Measurable (anchorLift hr hφ) := by
  intro B hB
  show MeasurableSet (reduceField r ⁻¹' (anchorLift hr hφ ⁻¹' B))
  exact measurable_anchorField r φ hB

end IGBlueprint.Lib.N21_2

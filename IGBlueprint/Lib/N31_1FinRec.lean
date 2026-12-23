import IGBlueprint.Lib.N31_1FinDefs
import IGBlueprint.Lib.N31_1FinMWin
import IGBlueprint.Lib.N27_1Q14
import IGBlueprint.Lib.N27_1Q14Own
import IGBlueprint.Lib.N29_7FinCell
import IGBlueprint.Lib.N29_7FinPhase

/-!
# Node 31.1: the charts of the windows depend on the record only

The record of a plane ray `e` is `e.absolute 0`. If `a` and `b` have the same record, then the ray `b.addIndex i` has the
charts of `a`, moved by `2 π i` (`ph_tr`, `ar_tr`, `bk_tr`, `iso_tr`).

`Win0 d e y₀ a`: a window of radius `4 a` at a bank, with its chart `wf e y₀ a` and the argument `wa e y₀ a`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.Lib.N31_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N27_1Fin (Bk Rb Lb ph Ar hdk)
open IGBlueprint.Lib.N27_1Q5 (expTurn_self)
open IGBlueprint.Lib.N29_7Fin (Psi Lam Vis Tp IsLam)

/-! ### Two rays with one record -/

section Transfer

variable {a b : PlaneRay}

theorem psi_tr (h : a.absolute 0 = b.absolute 0) (i : ℤ) : Psi (b.addIndex i) 0 = Psi a 0 := by
  funext y
  have h1 : a.inv 0 = b.inv 0 := (N27_1Q14.same_of_absolute h le_rfl).inv le_rfl
  show ((0 : ℝ) : ℂ) + N29_1.bdLog 0 (b.inv 0) _ - _ = ((0 : ℝ) : ℂ) + N29_1.bdLog 0 (a.inv 0) _ - _
  rw [h1]

theorem vis_tr (h : a.absolute 0 = b.absolute 0) (i : ℤ) : Vis (b.addIndex i) 0 = Vis a 0 := by
  funext y
  have h1 : a.inv 0 = b.inv 0 := (N27_1Q14.same_of_absolute h le_rfl).inv le_rfl
  show (0 ≤ y.im ∧ b.inv 0 _ ≠ _) = (0 ≤ y.im ∧ a.inv 0 _ ≠ _)
  rw [h1]

theorem lam_tr (h : a.absolute 0 = b.absolute 0) (i : ℤ) : Lam (b.addIndex i) 0 = Lam a 0 := by
  have h1 := psi_tr h i
  have h2 := vis_tr h i
  have h3 : Tp (b.addIndex i) 0 = Tp a 0 := by unfold N29_7Fin.Tp; rw [h1, h2]
  have h4 : IsLam (b.addIndex i) 0 = IsLam a 0 := by
    funext Λ
    refine propext ⟨fun h => ⟨h3 ▸ h.cont, fun p hp => ?_, fun p hp => ?_⟩,
      fun h => ⟨h3.symm ▸ h.cont, fun p hp => ?_, fun p hp => ?_⟩⟩
    · have := h.arg p (h3 ▸ hp); rwa [h1] at this
    · have := h.norm p (h2 ▸ hp); simpa only [h1] using this
    · have := h.arg p (h3 ▸ hp); rwa [h1]
    · have := h.norm p (h2 ▸ hp); simpa only [h1] using this
  unfold N29_7Fin.Lam
  rw [h4]

theorem ph_tr (h : a.absolute 0 = b.absolute 0) (i : ℤ) (y₀ : ℝ) (w : ℂ) :
    ph (b.addIndex i) 0 (y₀ - i * (2 * π)) w = ph a 0 y₀ w := by
  unfold N27_1Fin.ph
  rw [psi_tr h i]
  have h1 := N29_7Fin.Psi_period a 0 ((y₀ : ℂ) + w) (-i)
  have h2 : (((y₀ - i * (2 * π) : ℝ) : ℂ) + w) = (y₀ : ℂ) + w + 2 * π * ((-i : ℤ) : ℂ) := by push_cast; ring
  rw [h2, h1, show Psi a 0 (y₀ + w) - 2 * π * ((-i : ℤ) : ℂ) * I = Psi a 0 (y₀ + w) + i * (2 * π * I) by
    push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem ar_tr (hg : a.generated) (h : a.absolute 0 = b.absolute 0) (i : ℤ) (y₀ : ℝ) {w : ℂ} (hw : 0 < w.im) :
    Ar (b.addIndex i) 0 (y₀ - i * (2 * π)) w w = Ar a 0 y₀ w w + i * (2 * π) := by
  unfold N27_1Fin.Ar
  rw [psi_tr h i, lam_tr h i, expTurn_self, expTurn_self]
  have hy : 0 < ((y₀ : ℂ) + w).im := by rw [Complex.add_im, Complex.ofReal_im, zero_add]; exact hw
  have h1 := N29_7Fin.Psi_period a 0 ((y₀ : ℂ) + w) (-i)
  have h2 : (((y₀ - i * (2 * π) : ℝ) : ℂ) + w) = (y₀ : ℂ) + w + 2 * π * ((-i : ℤ) : ℂ) := by push_cast; ring
  have h3 := N29_7Fin.lam_shift (s := 0) hg (-i) (p := ((y₀ : ℂ) + w, (y₀ : ℂ) + w)) (Or.inl ⟨hy, hy⟩)
  rw [h2, h3, h1, show 2 * (π : ℂ) * ((-i : ℤ) : ℂ) * I = (((-(i * (2 * π)) : ℝ)) : ℂ) * I by push_cast; ring,
    Complex.sub_im, Complex.im_ofReal_mul, Complex.I_im]
  ring

theorem bk_tr (h : a.absolute 0 = b.absolute 0) (i : ℤ) (d : Side) (y : ℝ) :
    y ∈ Bk d (b.addIndex i) 0 ↔ y + i * (2 * π) ∈ Bk d a 0 := by
  have hs := N27_1Q14.same_of_absolute h (s := 0) le_rfl
  have h1 : a.U 0 = b.U 0 := hs.U (mem_Iic.2 le_rfl)
  have h2 : a.X 0 = b.X 0 := hs.X (mem_Iic.2 le_rfl)
  have h3 : y + (b.addIndex i).U 0 = y + i * (2 * π) + a.U 0 := by
    rw [h1]
    show y + (b.U 0 + i * (2 * π)) = _
    ring
  cases d with
  | left =>
    show y + (b.addIndex i).U 0 ∈ Ioo (-b.X 0) 0 ↔ y + i * (2 * π) + a.U 0 ∈ Ioo (-a.X 0) 0
    rw [h3, h2]
  | right =>
    show y + (b.addIndex i).U 0 ∈ Ioo 0 (2 * π - b.X 0) ↔ y + i * (2 * π) + a.U 0 ∈ Ioo 0 (2 * π - a.X 0)
    rw [h3, h2]

theorem iso_tr (h : a.absolute 0 = b.absolute 0) (i : ℤ) (y : ℝ) :
    Iso (b.addIndex i) 0 y ↔ Iso a 0 (y + i * (2 * π)) := by
  have hs := N27_1Q14.same_of_absolute h (s := 0) le_rfl
  have he : ∀ s ≤ 0, a.η s = b.η s := fun s hs' => hs.η (mem_Iic.2 hs')
  have h1 : cexp (Psi (b.addIndex i) 0 (y : ℂ)) = cexp (Psi a 0 ((y + i * (2 * π) : ℝ) : ℂ)) := by
    have := ph_tr h i (y + i * (2 * π)) 0
    unfold N27_1Fin.ph at this
    simpa using this
  have hI : ∀ M : Set ℝ, (b.addIndex i).η '' (Iic 0 \ M) = a.η '' (Iic 0 \ M) := fun M =>
    (image_congr fun s hs' => he s hs'.1).symm
  unfold Iso
  refine exists_congr fun s => and_congr_right fun hs0 => ?_
  rw [h1]
  simp only [hI, show (b.addIndex i).η s = a.η s from (he s hs0.le).symm]

end Transfer

/-! ### The window -/

/-- The chart of the window with the base point `y₀` and the size `a`. -/
def wf (e : PlaneRay) (y₀ a : ℝ) (v : ℂ) : ℂ := ph e 0 y₀ (a * v)

/-- Its argument. -/
def wa (e : PlaneRay) (y₀ a : ℝ) (v : ℂ) : ℝ := Ar e 0 y₀ (a * v) (a * v)

/-- The base of the window of radius `Λ a` is in a bank. -/
structure Win0 (Λ : ℝ) (d : Side) (e : PlaneRay) (y₀ a : ℝ) : Prop where
  fine : N29_7Fin.Fine e
  pos : 0 < a
  big : 4 ≤ Λ
  small : Λ * a ≤ 1
  bank : ∀ x : ℝ, |x| ≤ Λ * a → y₀ + x ∈ Bk d e 0

variable {Λ : ℝ} {d : Side} {e : PlaneRay} {y₀ a : ℝ}

theorem mul_half {r : ℝ} (ha : 0 < a) {v : ℂ} (hv : v ∈ halfDisk r) : (a : ℂ) * v ∈ halfDisk (a * r) := by
  refine ⟨?_, ?_⟩
  · show 0 < ((a : ℂ) * v).im
    rw [Complex.im_ofReal_mul]; exact mul_pos ha hv.1
  · rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
    exact mul_lt_mul_of_pos_left (mem_ball_zero_iff.1 hv.2) ha

namespace Win0

variable (h : Win0 Λ d e y₀ a)
include h

theorem four : 4 * a ≤ 1 := (mul_le_mul_of_nonneg_right h.big h.pos.le).trans h.small

theorem up {v : ℂ} (hv : 0 < v.im) : 0 < ((y₀ : ℂ) + a * v).im := by
  rw [Complex.add_im, Complex.ofReal_im, zero_add, Complex.im_ofReal_mul]; exact mul_pos h.pos hv

theorem diff : DifferentiableOn ℂ (wf e y₀ a) (halfDisk 4) := by
  intro v hv
  have h1 : DifferentiableAt ℂ (Psi e 0) ((y₀ : ℂ) + a * v) :=
    (N29_7Fin.Psi_diff h.fine.gen 0).differentiableAt (QuantumZipper.isOpen_H.mem_nhds (h.up hv.1))
  have h2 : DifferentiableAt ℂ (fun v : ℂ => (y₀ : ℂ) + a * v) v := by fun_prop
  exact ((h1.comp v h2).cexp).differentiableWithinAt

theorem inj : InjOn (wf e y₀ a) (halfDisk 4) := by
  intro u hu v hv huv
  have h1 := ph_inj_half (y₀ := y₀) h.fine (q := 0) (a := 2 * a) (by linarith [h.four, h.pos])
  have h2 : ∀ w ∈ halfDisk 4, (a : ℂ) * w ∈ halfDisk (2 * (2 * a)) := fun w hw => by
    have := mul_half h.pos hw
    rwa [show 2 * (2 * a) = a * 4 by ring]
  have h3 := h1 (h2 u hu) (h2 v hv) huv
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 h.pos.ne') h3

theorem ext {v : ℂ} (hv : v ∈ halfDisk 4) :
    wf e y₀ a v ∈ e.exterior 0 ∧ e.jCoord 0 (wf e y₀ a v) = cexp (I * ((y₀ : ℂ) + a * v)) :=
  N29_8Fin.ext_Psi h.fine.gen 0 (h.up hv.1)

/-- The argument is a lift. -/
theorem lift : Lift (halfDisk 4) (wf e y₀ a) (wa e y₀ a) := by
  constructor
  · have h1 := diag_cont (y₀ := y₀) h.fine (q := 0)
    refine h1.comp (f := fun v : ℂ => (a : ℂ) * v) (by fun_prop) fun v hv => ?_
    exact (mul_half h.pos hv).1
  · intro v hv
    have hy := h.up hv.1
    have h1 : DifferentiableAt ℂ (Psi e 0) ((y₀ : ℂ) + a * v) :=
      (N29_7Fin.Psi_diff h.fine.gen 0).differentiableAt (QuantumZipper.isOpen_H.mem_nhds hy)
    have h2 : HasDerivAt (fun v : ℂ => (y₀ : ℂ) + a * v) (a : ℂ) v := by
      simpa using ((hasDerivAt_id v).const_mul (a : ℂ)).const_add (y₀ : ℂ)
    have h3 : HasDerivAt (wf e y₀ a) (cexp (Psi e 0 (y₀ + a * v)) * (deriv (Psi e 0) (y₀ + a * v) * a)) v :=
      (HasDerivAt.comp (h₂ := Psi e 0) v h1.hasDerivAt h2).cexp
    rw [h3.deriv]
    have h4 := (N29_7Fin.Lam_spec h.fine.gen 0).arg ((y₀ : ℂ) + a * v, (y₀ : ℂ) + a * v) (Or.inl ⟨hy, hy⟩)
    rw [dslope_same] at h4
    have h5 := N25_6Fin.argOf_mul (N25_6Fin.argOf_exp (Psi e 0 (y₀ + a * v)))
      (N27_1Q13.argOf_pos_mul h.pos h4)
    unfold wa N27_1Fin.Ar
    rw [expTurn_self, add_comm, mul_comm (deriv _ _)]
    exact h5

/-- **The chart of a window is a bank chart** of every window outside the past which contains its image. -/
theorem chart {A : Set ℂ} (hA : A ⊆ e.exterior 0) (hm : MapsTo (wf e y₀ a) (halfDisk 4) A) :
    bankChart A 4 (wf e y₀ a) := by
  refine ⟨by norm_num, h.diff, h.inj, hm, fun x _ L hL hLc => ?_⟩
  have hK := N24_3Fin.hull_trace (h.fine.gen 0) (le_refl (0 : ℝ))
  have h1 := N27_1Q14.chE_tendsto hK (y₀ + a * x)
  have h2 := N27_1Q14.chE_real hK (y₀ + a * x)
  have h3 : N27_1Q14.chE (e.trace 0) ((y₀ + a * x : ℝ) : ℂ) ∉ L := fun hh =>
    N21_3.unboundedComp_subset _ (hA (hL hh)) ⟨_, h2, rfl⟩
  have h4 := h1 (hLc.isClosed.isOpen_compl.mem_nhds h3)
  have h5 : Tendsto (fun v : ℂ => (y₀ : ℂ) + a * v) (𝓝[halfDisk 4] (x : ℂ)) (𝓝[H] ((y₀ + a * x : ℝ) : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Continuous fun v : ℂ => (y₀ : ℂ) + a * v := by fun_prop
      have h6 := (this.tendsto (x : ℂ)).mono_left (nhdsWithin_le_nhds (s := halfDisk 4))
      simpa using h6
    · filter_upwards [self_mem_nhdsWithin] with v hv using h.up hv.1
  filter_upwards [h5.eventually h4, self_mem_nhdsWithin] with v hv hv'
  have h6 := N27_1Q14.chE_psi h.fine.gen 0 (h.up hv'.1)
  intro hh
  refine hv ?_
  rw [h6]; exact hh

end Win0

end IGBlueprint.Lib.N31_1Fin

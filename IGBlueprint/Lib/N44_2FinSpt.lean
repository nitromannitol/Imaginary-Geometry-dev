import IGBlueprint.Lib.N44_2FinFrm
import IGBlueprint.Lib.N43_5FinMovC
import IGBlueprint.Lib.N11_1RepConvHid

/-!
# Node 44.2, step `EdgeStep`: the boundary values of the force mean

`Sp`: the part of the force mean which is read in the hydrodynamic chart. `sp_inner`: its values between the edges. `sp_outer`: beyond the edges
its values are the heights of the word.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N44_2Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_4Fin IGBlueprint.Lib.N29_8Fin

variable {X : HalfPath} {t : ℝ≥0} {q W b : ℝ} {w : Word}

/-- The step part of the force mean, in the chart. -/
def Sp (X : HalfPath) (q : ℝ) (w : Word) (b : ℝ) (t : ℝ≥0) (W : ℝ) (y : ℂ) : ℝ :=
  b - cc q * (2 * (y - W).arg + ∑ i, rr w i * (y - VV X w t i).arg)

/-- Its boundary value. -/
def Sv (X : HalfPath) (q : ℝ) (w : Word) (b : ℝ) (t : ℝ≥0) (W : ℝ) (y : ℝ) : ℝ :=
  b - cc q * (2 * (if y < W then π else 0) + ∑ i, rr w i * (if y < VV X w t i then π else 0))

theorem sp_lim {y : ℝ} (h1 : y ≠ W) (h2 : ∀ i, y ≠ VV X w t i) : Tendsto (Sp X q w b t W) (𝓝[H] (y : ℂ)) (𝓝 (Sv X q w b t W y)) :=
  (((arg_lim h1).const_mul 2).add (tendsto_finsetSum _ fun i _ => (arg_lim (h2 i)).const_mul (rr w i))).const_mul (cc q) |>.const_sub b

theorem sp_harm : Harmonic H (Sp X q w b t W) := by
  have h1 : ∀ x : ℝ, Harmonic H fun y : ℂ => (y - x).arg := fun x => N11_1Rep.harm_arg x
  have h2 : ∀ s : Finset (Ix w), Harmonic H fun y : ℂ => ∑ i ∈ s, rr w i * (y - VV X w t i).arg := fun s => by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact N43_5Fin.harm_zero
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (InteractingSLE.Impl.harmonicOnNhd_const_mul (rr w a) (h1 _)).add ih
  have h3 := (InteractingSLE.Impl.harmonicOnNhd_const_mul 2 (h1 W)).add (h2 Finset.univ)
  exact (show Harmonic H fun _ => b from fun _ _ => InnerProductSpace.harmonicAt_const _).sub
    (InteractingSLE.Impl.harmonicOnNhd_const_mul (cc q) h3)

theorem sp_bdd : ∃ C : ℝ, ∀ y, |Sp X q w b t W y| ≤ C := by
  refine ⟨|b| + |cc q| * (2 * π + ∑ i, |rr w i| * π), fun y => ?_⟩
  unfold Sp
  refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ?_ ?_)) (abs_nonneg _)
  · rw [abs_mul, abs_two]; exact mul_le_mul_of_nonneg_left (Complex.abs_arg_le_pi _) (by norm_num)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (Complex.abs_arg_le_pi _) (abs_nonneg _)

section
variable (ha : X.valid)
include ha

theorem bv_edge {d : Side} {x : ℝ} (hx : X.extent d t < d.sign * x) : d.sign * X.edge d t ≤ d.sign * Bv X t x := by
  obtain ⟨hb, he⟩ := edge_sInf ha (s := d) (t := t)
  rw [he]
  refine csInf_le hb ⟨d.sign * x, hx, ?_⟩
  show d.sign * Bv X t (d.sign * (d.sign * x)) = _
  rw [sgn_mul]

/-- The mark is the edge or the image of the free point. -/
theorem vv_cases (hw : w.legal) (i : Ix w) : ((sd w i).sign * xx w i ≤ X.extent (sd w i) t ∧ VV X w t i = X.edge (sd w i) t) ∨
    (X.extent (sd w i) t < (sd w i).sign * xx w i ∧ VV X w t i = Bv X t (xx w i)) := by
  have h1 := sign_xx hw i
  have h2 : |xx w i| = (sd w i).sign * xx w i := by
    rw [← abs_of_nonneg h1, abs_mul, abs_sign, one_mul]
  unfold VV HalfPath.mark
  rw [h2]
  split_ifs with h
  · exact .inl ⟨h, rfl⟩
  · exact .inr ⟨not_le.1 h, surv_eq ha (not_le.1 h)⟩

theorem vv_edge (hw : w.legal) (i : Ix w) : (sd w i).sign * X.edge (sd w i) t ≤ (sd w i).sign * VV X w t i := by
  rcases vv_cases ha hw i with ⟨-, h⟩ | ⟨h1, h⟩
  · rw [h]
  · rw [h]; exact bv_edge ha h1

theorem vv_left (hw : w.legal) (i : Fin w.left.length) : VV X w t (.inl i) ≤ X.edge .left t := by
  have h : (-1 : ℝ) * X.edge .left t ≤ -1 * VV X w t (.inl i) := vv_edge ha hw (.inl i)
  linarith

theorem vv_right (hw : w.legal) (i : Fin w.right.length) : X.edge .right t ≤ VV X w t (.inr i) := by
  have h : (1 : ℝ) * X.edge .right t ≤ 1 * VV X w t (.inr i) := vv_edge ha hw (.inr i)
  linarith

/-- **The values between the edges.** -/
theorem sp_inner (hw : w.legal) {y : ℝ} (hy : y ∈ Ioo (X.edge .left t) (X.edge .right t)) :
    Sv X q w (bR q w) t W y = if y < W then -lam q else lam q := by
  have h1 : ∑ i, rr w i * (if y < VV X w t i then π else 0) = (∑ i, w.ρR i) * π := by
    rw [Fintype.sum_sum_type, Finset.sum_mul]
    have e1 : ∑ i : Fin w.left.length, rr w (.inl i) * (if y < VV X w t (.inl i) then π else 0) = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [ite_eq_right (not_lt.2 ((vv_left ha hw i).trans hy.1.le)), mul_zero]
    rw [e1, zero_add]
    exact Finset.sum_congr rfl fun i _ => by rw [ite_eq_left (hy.2.trans_le (vv_right ha hw i))]; rfl
  unfold Sv
  rw [h1]
  have h2 : cc q * (2 * (if y < W then π else 0) + (∑ i, w.ρR i) * π) = π / Real.sqrt q * ((if y < W then 2 else 0) + ∑ i, w.ρR i) := by
    unfold cc; split_ifs <;> ring
  rw [h2]
  have hl : lam q = π / Real.sqrt q := rfl
  rw [hl]; unfold bR
  split_ifs <;> ring

theorem free_mono {d : Side} {x x' : ℝ} (hx : X.extent d t < d.sign * x) (hx' : X.extent d t < d.sign * x') :
    Bv X t x < Bv X t x' ↔ x < x' := by
  have h1 : StrictMonoOn (fun y => (N29_3R.bv (Gf X t) y).re) {y : ℝ | X.extent d t < d.sign * y} := by
    refine N29_3R.strictMonoOn_bv (hull ha t) (mapOut ha t) ?_ fun y hy => N29_4Fin.free ha hy
    cases d
    · have e : {y : ℝ | X.extent .left t < Side.left.sign * y} = Iio (-X.extent .left t) := by
        ext y; show _ < (-1 : ℝ) * y ↔ y < _; constructor <;> intro h <;> linarith
      rw [e]; exact convex_Iio _
    · have e : {y : ℝ | X.extent .right t < Side.right.sign * y} = Ioi (X.extent .right t) := by
        ext y; show _ < (1 : ℝ) * y ↔ _ < y; constructor <;> intro h <;> linarith
      rw [e]; exact convex_Ioi _
  exact h1.lt_iff_lt hx hx'

/-- **The values beyond the edges** are the heights of the word. -/
theorem sp_outer (hw : w.legal) (hW : W ∈ Icc (X.edge .left t) (X.edge .right t)) {d : Side} {x : ℝ} (hx : X.extent d t < d.sign * x)
    (hy : Bv X t x ≠ X.edge d t) : Sv X q w (bR q w) t W (Bv X t x) = w.heights q x := by
  have he := bv_edge ha hx
  have h0 := extent_nonneg ha d t
  have hLR : X.edge .left t ≤ X.edge .right t := hW.1.trans hW.2
  -- on the own side the order of the marks is the order of the points
  have own : ∀ i, sd w i = d → (Bv X t x < VV X w t i ↔ x < xx w i) := fun i hi => by
    rcases vv_cases ha hw (t := t) i with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h2]; rw [hi] at h1 ⊢
      cases d
      · have a1 : X.extent .left t < (-1 : ℝ) * x := hx
        have a2 : (-1 : ℝ) * xx w i ≤ X.extent .left t := h1
        have a3 : (-1 : ℝ) * X.edge .left t ≤ -1 * Bv X t x := he
        exact ⟨fun _ => by linarith, fun _ => lt_of_le_of_ne (by linarith) hy⟩
      · have a1 : X.extent .right t < (1 : ℝ) * x := hx
        have a2 : (1 : ℝ) * xx w i ≤ X.extent .right t := h1
        have a3 : (1 : ℝ) * X.edge .right t ≤ 1 * Bv X t x := he
        constructor <;> intro h <;> linarith
    · rw [h2]; rw [hi] at h1
      exact free_mono ha hx h1
  unfold Sv Word.heights InteractingSLE.forceBoundaryData
  rw [Fintype.sum_sum_type]
  have hs : ∀ {n : ℕ} (f : Fin n → ℝ) (p : Fin n → Prop) [DecidablePred p], ∑ i, f i * (if p i then π else 0) = (∑ i with p i, f i) * π := fun f p _ => by
    rw [Finset.sum_mul, Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
  cases d
  · have a1 : X.extent .left t < (-1 : ℝ) * x := hx
    have a3 : (-1 : ℝ) * X.edge .left t ≤ -1 * Bv X t x := he
    have a4 : Bv X t x < X.edge .left t := lt_of_le_of_ne (by linarith) hy
    have e1 : ∑ i : Fin w.right.length, rr w (.inr i) * (if Bv X t x < VV X w t (.inr i) then π else 0) = (∑ i, w.ρR i) * π := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by rw [ite_eq_left ((a4.trans_le hLR).trans_le (vv_right ha hw i))]; rfl
    have e2 : ∑ i : Fin w.left.length, rr w (.inl i) * (if Bv X t x < VV X w t (.inl i) then π else 0) = (∑ i with x < w.xL i, w.ρL i) * π := by
      rw [← hs]
      exact Finset.sum_congr rfl fun i _ => by simp only [own (.inl i) rfl]; rfl
    rw [e1, e2, ite_eq_left (a4.trans_le hW.1), ite_eq_left (by linarith)]
    unfold bR cc; ring
  · have a1 : X.extent .right t < (1 : ℝ) * x := hx
    have a3 : (1 : ℝ) * X.edge .right t ≤ 1 * Bv X t x := he
    have a4 : X.edge .right t < Bv X t x := lt_of_le_of_ne (by linarith) (Ne.symm hy)
    have e1 : ∑ i : Fin w.left.length, rr w (.inl i) * (if Bv X t x < VV X w t (.inl i) then π else 0) = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [ite_eq_right (not_lt.2 ((vv_left ha hw i).trans (hLR.trans a4.le))), mul_zero]
    have e2 : ∑ i : Fin w.right.length, rr w (.inr i) * (if Bv X t x < VV X w t (.inr i) then π else 0) = (∑ i with x < w.xR i, w.ρR i) * π := by
      rw [← hs]
      exact Finset.sum_congr rfl fun i _ => by simp only [own (.inr i) rfl]; rfl
    have e3 : ∑ i, w.ρR i = (∑ i with x < w.xR i, w.ρR i) + ∑ i with w.xR i ≤ x, w.ρR i := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => x < w.xR i)]
      simp only [not_lt]
    rw [e1, e2, ite_eq_right (not_lt.2 (hW.2.trans a4.le)), ite_eq_right (by linarith)]
    unfold bR cc; rw [e3]; ring

end

end IGBlueprint.Lib.N44_2Fin

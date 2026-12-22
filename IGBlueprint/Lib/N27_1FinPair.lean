import IGBlueprint.Lib.N27_1FinBdv
import IGBlueprint.Lib.N25_6FinFix
import IGBlueprint.Lib.N4_6
import IGBlueprint.Lib.N2_4

/-!
# Node 27.1: the corridor comparison

`w0 e k` is the chordal word with one force point halfway to the target `e.sign`. For a grounded
mean whose argument at the target is the natural one, the physical corridor from the tip to the wall
is a corridor in the sense of the frozen 25.6 and its field is comparable with the chordal field.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N27_1Fin

open IGBlueprint LQGMetric IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N24_3Fin IGBlueprint.Lib.N2_2Integrand

/-- The chordal word aimed at the target `e.sign`. -/
def w0 (e : Side) (k : ℝ) : Word := Word.one e (e.sign / 2) (k - 4)

theorem sign_cases (e : Side) : e.sign = 1 ∨ e.sign = -1 := by cases e <;> simp [Side.sign]

theorem w0_ready (e : Side) (k : ℝ) : (w0 e k).ready := by
  refine (N4_6.ready_of_away ?_ fun s p hp => ?_).1
  · cases e
    · refine ⟨fun i j _ => ?_, fun i => ?_, fun i => i.elim0, fun i => i.elim0⟩
      · have hi : i = ⟨0, by simp [w0, Word.one, Side.select]⟩ := Fin.ext (by have := i.2; simp [w0, Word.one, Side.select] at this; omega)
        have hj : j = ⟨0, by simp [w0, Word.one, Side.select]⟩ := Fin.ext (by have := j.2; simp [w0, Word.one, Side.select] at this; omega)
        rw [hi, hj]
      · have hi : i = ⟨0, by simp [w0, Word.one, Side.select]⟩ := Fin.ext (by have := i.2; simp [w0, Word.one, Side.select] at this; omega)
        rw [hi]
        show ((w0 .left k).left.get _).1 ≤ 0
        simp [w0, Word.one, Side.select, Side.sign]
        norm_num
    · refine N2_4.ordered_one ?_
      simp [Side.sign]
  · cases s <;> cases e <;> simp [w0, Word.atSide, Word.one, Side.select, Side.sign] at hp ⊢ <;>
      rw [hp] <;> norm_num

theorem w0_clear (e : Side) (k : ℝ) : Clear (w0 e k) (1 / 2) := by
  cases e
  · refine ⟨fun i => ?_, fun i => i.elim0⟩
    have hi : i = ⟨0, by simp [w0, Word.one, Side.select]⟩ := Fin.ext (by have := i.2; simp [w0, Word.one, Side.select] at this; omega)
    rw [hi]
    show ((w0 .left k).left.get _).1 ≤ _
    simp [w0, Word.one, Side.select, Side.sign]
    norm_num
  · refine ⟨fun i => i.elim0, fun i => ?_⟩
    have hi : i = ⟨0, by simp [w0, Word.one, Side.select]⟩ := Fin.ext (by have := i.2; simp [w0, Word.one, Side.select] at this; omega)
    rw [hi]
    show _ ≤ ((w0 .right k).right.get _).1
    simp [w0, Word.one, Side.select, Side.sign]

/-- The height of the word at the target. -/
theorem w0_target (e : Side) (k : ℝ) {x : ℝ} (hx : |x - e.sign| < 1 / 2) :
    (w0 e k).heights k x = e.sign * (lam k * (k - 3)) ∧ x ∉ (w0 e k).marks := by
  have h1 := abs_lt.1 hx
  cases e
  · have hx0 : x < 0 := by simp only [Side.sign] at h1; linarith [h1.2]
    have hget : ∀ i : Fin (w0 .left k).left.length, (w0 .left k).left.get i = (-1 / 2, k - 4) := fun i => by
      have hi : i = ⟨0, by simp [w0, Word.one, Side.select]⟩ := Fin.ext (by have := i.2; simp [w0, Word.one, Side.select] at this; omega)
      rw [hi]; simp [w0, Word.one, Side.select, Side.sign]
    have hL : ∀ i, (w0 .left k).xL i = -1 / 2 := fun i => congrArg Prod.fst (hget i)
    have hρ : ∀ i, (w0 .left k).ρL i = k - 4 := fun i => congrArg Prod.snd (hget i)
    constructor
    · unfold Word.heights InteractingSLE.forceBoundaryData
      rw [ite_eq_left hx0]
      have e1 : (Finset.univ.filter fun i => x < (w0 .left k).xL i) = Finset.univ :=
        Finset.filter_eq_self.2 fun i _ => by rw [hL]; simp only [Side.sign] at h1; linarith [h1.2]
      rw [e1, Finset.sum_congr rfl fun i _ => hρ i, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      have : (w0 .left k).left.length = 1 := by simp [w0, Word.one, Side.select]
      rw [this]; simp only [Side.sign, lam, InteractingSLE.sleLambda, one_smul]; ring
    · rintro (h | ⟨i, h⟩ | ⟨i, h⟩)
      · linarith
      · rw [hL] at h; simp only [Side.sign] at h1; linarith [h1.2]
      · exact i.elim0
  · have hx0 : ¬ x < 0 := by simp only [Side.sign] at h1; linarith [h1.1]
    have hget : ∀ i : Fin (w0 .right k).right.length, (w0 .right k).right.get i = (1 / 2, k - 4) := fun i => by
      have hi : i = ⟨0, by simp [w0, Word.one, Side.select]⟩ := Fin.ext (by have := i.2; simp [w0, Word.one, Side.select] at this; omega)
      rw [hi]; simp [w0, Word.one, Side.select, Side.sign]
    have hL : ∀ i, (w0 .right k).xR i = 1 / 2 := fun i => congrArg Prod.fst (hget i)
    have hρ : ∀ i, (w0 .right k).ρR i = k - 4 := fun i => congrArg Prod.snd (hget i)
    constructor
    · unfold Word.heights InteractingSLE.forceBoundaryData
      rw [ite_eq_right hx0]
      have e1 : (Finset.univ.filter fun i => (w0 .right k).xR i ≤ x) = Finset.univ :=
        Finset.filter_eq_self.2 fun i _ => by rw [hL]; simp only [Side.sign] at h1; linarith [h1.1]
      rw [e1, Finset.sum_congr rfl fun i _ => hρ i, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      have : (w0 .right k).right.length = 1 := by simp [w0, Word.one, Side.select]
      rw [this]; simp only [Side.sign, lam, InteractingSLE.sleLambda, one_smul]; ring
    · rintro (h | ⟨i, h⟩ | ⟨i, h⟩)
      · exact hx0 (by simp only [Side.sign] at h1; linarith [h1.1])
      · exact i.elim0
      · rw [hL] at h; simp only [Side.sign] at h1; linarith [h1.1]

/-- The mean of a clear word at the start. -/
theorem Clear.mean_tip {w : Word} {c : ℝ} (h : Clear w c) (q : ℝ) : ∀ x ∈ Ioo (-c) c,
    Tendsto (fun u : ℂ => (lam q - 2 * lam q / π * u.arg) - w.mean q u) (𝓝[H] (x : ℂ)) (𝓝 0) := by
  have hπ := Real.pi_pos
  have harg : ∀ u ∈ H, 0 ≤ u.arg ∧ u.arg ≤ π := fun u hu =>
    ⟨Complex.arg_nonneg_iff.2 (le_of_lt (show 0 < u.im from hu)), Complex.arg_le_pi u⟩
  obtain ⟨B, hB⟩ := (mean_ext w q).2.1
  have hharm : InnerProductSpace.HarmonicOnNhd
      (fun u : ℂ => (lam q - 2 * lam q / π * u.arg) - w.mean q u) H := fun u hu => by
    have hu0 : 0 < u.im := hu
    have h1 : InnerProductSpace.HarmonicAt (fun z : ℂ => (Complex.log z).im) u :=
      (analyticAt_clog (Complex.mem_slitPlane_iff.2 (Or.inr hu0.ne'))).harmonicAt_im
    have h2 : InnerProductSpace.HarmonicAt (fun _ : ℂ => lam q) u := analyticAt_const.harmonicAt_re (f := fun _ => (lam q : ℂ))
    have h3 := (h2.sub (h1.const_smul (c := 2 * lam q / π))).sub ((mean_ext w q).1 u hu)
    convert h3 using 1
    funext z
    show _ = lam q - 2 * lam q / π * (Complex.log z).im - w.mean q z
    rw [Complex.log_im]
  have key := HarmRemovable.tendsto_zero_of_finite (x := 0) (ρ := c) (finite_singleton (0 : ℝ))
    (hharm.mono inter_subset_right) (fun t _ _ => ⟨1, one_pos, |lam q| + 2 * |lam q| + B, fun z hz => ?_⟩)
    fun x hx hx0 => ?_
  · intro x hx
    exact key x (by simpa using hx)
  · obtain ⟨a1, a2⟩ := harg z hz.2
    have b1 := hB z hz.2
    have b2 : |2 * lam q / π * z.arg| ≤ 2 * |lam q| := by
      rw [abs_mul, abs_div, abs_mul, abs_two, abs_of_pos hπ, abs_of_nonneg a1]
      calc 2 * |lam q| / π * z.arg ≤ 2 * |lam q| / π * π := by gcongr
        _ = _ := by field_simp
    calc |lam q - 2 * lam q / π * z.arg - w.mean q z|
        ≤ |lam q - 2 * lam q / π * z.arg| + |w.mean q z| := abs_sub _ _
      _ ≤ |lam q| + |2 * lam q / π * z.arg| + |w.mean q z| := by linarith [abs_sub (lam q) (2 * lam q / π * z.arg)]
      _ ≤ _ := by linarith
  · have hx' : |x| < c := by rw [abs_lt]; simpa using hx
    have hx1 : x ≠ 0 := hx0
    have h1 := (mean_ext w q).2.2 x (fun h2 => hx1 ((h.marks hx').1 h2))
    have h2 : w.heights q x = if x < 0 then -lam q else lam q := h.heights q hx'
    have h3 : Tendsto (fun u : ℂ => u.arg) (𝓝[H] (x : ℂ)) (𝓝 (if x < 0 then π else 0)) := by
      split_ifs with h4
      · have h5 := Complex.tendsto_arg_nhdsWithin_im_nonneg_of_re_neg_of_im_zero (z := (x : ℂ)) (by simpa using h4) (by simp)
        exact h5.mono_left (nhdsWithin_mono _ fun u hu => le_of_lt (show 0 < u.im from hu))
      · have h5 : 0 < x := lt_of_le_of_ne (not_lt.1 h4) hx1.symm
        have h6 := (Complex.continuousAt_arg (Complex.ofReal_mem_slitPlane.2 h5)).tendsto
        rw [Complex.arg_ofReal_of_nonneg h5.le] at h6
        exact h6.mono_left nhdsWithin_le_nhds
    have h4 := ((tendsto_const_nhds (x := lam q)).sub (h3.const_mul (2 * lam q / π))).sub h1
    have e : lam q - 2 * lam q / π * (if x < 0 then π else 0) - w.heights q x = 0 := by
      rw [h2]; split_ifs
      · field_simp; ring
      · ring
    rw [show InteractingSLE.forceBoundaryData q w.ρL w.ρR w.xL w.xR x = w.heights q x from rfl, e] at h4
    exact h4

end IGBlueprint.Lib.N27_1Fin

import IGBlueprint.Lib.N72_7FinAboLin

/-!
# Node 72.7, `AbkSid`: the pocket of one excursion

`Ew B c`: a simple arc from the real point `c > 0` to `0` which is in the open half-plane between its ends. `Pk B c`: the points of the open half-plane below its line, that is the
inside of the arc and the segment `[0, c]`. It is connected (`Ew.conn`), its real limit points are in `[0, c]` (`Ew.real_cl`), each point of the arc and each point of `(0, c)` is a
limit point (`Ew.arc_cl`, `Ew.seg_cl`), and it is in each disc around a real point which contains the arc (`Ew.out`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N72_7Fin.Asi

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1
open IGBlueprint.Lib.N72_7Fin.Ccb (Lw lwl)
open IGBlueprint.Lib.N72_7Fin.Abo (conn real_up up_reg)

/-- An excursion from `c` to `0`. -/
structure Ew (B : ℝ → ℂ) (c : ℝ) : Prop extends Lw B c where
  up : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < (B t).im

/-- The pocket of an excursion. -/
def Pk (B : ℝ → ℂ) (c : ℝ) : Set ℂ := downSet (lwl B c) ∩ QuantumZipper.H

/-- A real point of an open set is a limit of points of the half-plane in it. -/
theorem half_cl {O : Set ℂ} (hO : IsOpen O) {x : ℝ} (hx : (x : ℂ) ∈ O) : (x : ℂ) ∈ closure (O ∩ QuantumZipper.H) := by
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨δ, hδ, h1⟩ := Metric.isOpen_iff.1 hO _ hx
  have hm : 0 < min (δ / 2) (ε / 2) := lt_min (by linarith) (by linarith)
  have hd : dist ((x : ℂ) + ((min (δ / 2) (ε / 2) : ℝ) : ℂ) * Complex.I) x = min (δ / 2) (ε / 2) := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm]
  refine ⟨_, ⟨h1 (by rw [mem_ball, hd]; linarith [min_le_left (δ / 2) (ε / 2)]), ?_⟩, by rw [dist_comm, hd]; linarith [min_le_right (δ / 2) (ε / 2)]⟩
  show 0 < ((x : ℂ) + ((min (δ / 2) (ε / 2) : ℝ) : ℂ) * Complex.I).im
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add]; exact hm

/-- Far points of the closed half-plane are above. -/
theorem far_up {B : ℝ → ℂ} {c : ℝ} (W : Lw B c) : ∃ R : ℝ, ∀ z : ℂ, 0 ≤ z.im → R < ‖z‖ → z ∈ upSet (lwl B c) := by
  obtain ⟨M, -, -, -, h1, h2, h3⟩ := up_reg W
  refine ⟨M + M, fun z hz hR => ?_⟩
  by_cases a1 : z.re < -M
  · exact h1 z a1 (by linarith)
  by_cases a2 : M < z.re
  · exact h2 z a2 (by linarith)
  by_cases a3 : M < z.im
  · exact h3 z a3
  have h4 := Complex.norm_le_abs_re_add_abs_im z
  have h5 : |z.re| ≤ M := abs_le.2 ⟨not_lt.1 a1, not_lt.1 a2⟩
  rw [abs_of_nonneg hz] at h4
  linarith [not_lt.1 a3]

namespace Ew

variable {B : ℝ → ℂ} {c : ℝ} (W : Ew B c)
include W

theorem off_dn {z : ℂ} (h : z ∈ downSet (lwl B c)) : z ∉ range (lwl B c) := fun h1 => by
  obtain ⟨-, -, -, e, -⟩ := W.line.sides
  have : z ∈ (range (lwl B c))ᶜ := by rw [← e]; exact Or.inr h
  exact this h1

/-- The real points below are those between the ends. -/
theorem real_dn {x : ℝ} : (x : ℂ) ∈ downSet (lwl B c) ↔ x ∈ Ioo 0 c := by
  obtain ⟨-, -, d, -⟩ := W.line.sides
  constructor
  · intro h
    have h0 := W.off_dn h
    refine ⟨?_, ?_⟩
    · by_contra! h1
      rcases h1.eq_or_lt with h2 | h2
      · exact h0 (by have := W.wall_mem (t := 1) ⟨zero_le_one, le_rfl⟩; rw [W.one] at this; rw [h2]; simpa using this)
      · exact disjoint_left.1 d (real_up W.toLw (Or.inl h2) h0) h
    · by_contra! h1
      rcases h1.eq_or_lt with h2 | h2
      · exact h0 (by have := W.wall_mem (t := 0) ⟨le_rfl, zero_le_one⟩; rw [W.zero] at this; rw [← h2]; exact this)
      · exact disjoint_left.1 d (real_up W.toLw (Or.inr h2) h0) h
  · intro h
    refine W.real_down h fun h1 => ?_
    obtain ⟨t, ht, e⟩ := W.mem_wall (by simp) h1
    rcases ht.1.eq_or_lt with h2 | h2
    · rw [← h2, W.zero] at e; exact h.2.ne (by exact_mod_cast e)
    rcases ht.2.eq_or_lt with h3 | h3
    · rw [h3, W.one] at e; exact h.1.ne' (by exact_mod_cast e)
    · have := W.up t ⟨h2, h3⟩; rw [← e] at this; simp at this

/-- **The pocket is connected.** -/
theorem conn : IsPreconnected (Pk B c) := by
  obtain ⟨-, oD, -, -, -, pD, -, ⟨Y, hY⟩⟩ := W.line.sides
  have hT : IsClosed (B '' Icc 0 1) := (isCompact_Icc.image_of_continuousOn W.cont).isClosed
  have hTr : B '' Icc 0 1 ⊆ range (lwl B c) := by rintro _ ⟨t, ht, rfl⟩; exact W.wall_mem ht
  have hsub : ∀ z ∈ downSet (lwl B c), z ∉ B '' Icc 0 1 := fun z hz h => W.off_dn hz (hTr h)
  have hz₀ : ((min Y (-1) : ℝ) : ℂ) * Complex.I ∈ downSet (lwl B c) := hY _ (min_le_left _ _)
  have h1 := (Abo.conn (Dn := downSet (lwl B c)) (E := QuantumZipper.H ∩ (B '' Icc 0 1)ᶜ) (Tr := B '' Icc 0 1) (b := c) oD pD hz₀ (by simp)
    (disjoint_left.2 hsub) ((isOpen_lt continuous_const Complex.continuous_im).inter hT.isOpen_compl) inter_subset_left (fun z _ h2 h3 => ⟨h2, h3⟩)
    (fun y hy => (W.real_dn.1 hy).2) fun y hy _ y' hy' => ?_).1
  · have e : Pk B c = downSet (lwl B c) ∩ (QuantumZipper.H ∩ (B '' Icc 0 1)ᶜ) := by
      ext z; exact ⟨fun h => ⟨h.1, h.2, hsub z h.1⟩, fun h => ⟨h.1, h.2.1⟩⟩
    rw [e]; exact h1
  · have h2 : (y' : ℂ) ∈ downSet (lwl B c) := W.real_dn.2 ⟨(W.real_dn.1 hy).1.trans_le hy'.1, hy'.2⟩
    have h3 : downSet (lwl B c) ∩ QuantumZipper.H ⊆ QuantumZipper.H ∩ (B '' Icc 0 1)ᶜ := fun z hz => ⟨hz.2, hsub z hz.1⟩
    exact ⟨h2, closure_mono h3 (half_cl oD h2)⟩

theorem real_cl {x : ℝ} (h : (x : ℂ) ∈ closure (Pk B c)) : x ∈ Icc 0 c := by
  have h1 := W.not_up (closure_mono inter_subset_left h)
  by_contra hn
  have h2 : x < 0 ∨ c < x := by
    by_contra! h3; exact hn ⟨h3.1, h3.2⟩
  refine h1 (real_up W.toLw h2 fun h3 => ?_)
  obtain ⟨t, ht, e⟩ := W.mem_wall (by simp) h3
  rcases ht.1.eq_or_lt with h4 | h4
  · rw [← h4, W.zero] at e; have : x = c := by exact_mod_cast e
    exact hn ⟨this ▸ W.pos.le, this.le⟩
  rcases ht.2.eq_or_lt with h5 | h5
  · rw [h5, W.one] at e; have : x = 0 := by exact_mod_cast e
    exact hn ⟨this.ge, this ▸ W.pos.le⟩
  · have := W.up t ⟨h4, h5⟩; rw [← e] at this; simp at this

theorem arc_cl {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : B t ∈ closure (Pk B c) := by
  have h1 := (W.line.subset_closure_sides (W.wall_mem ⟨ht.1.le, ht.2.le⟩)).2
  refine mem_closure_iff.2 fun O hO hz => ?_
  obtain ⟨w, ⟨h2, h3⟩, h4⟩ := mem_closure_iff.1 h1 _ (hO.inter (isOpen_lt continuous_const Complex.continuous_im)) ⟨hz, W.up t ht⟩
  exact ⟨w, h2, h4, h3⟩

theorem seg_cl {x : ℝ} (hx : x ∈ Ioo 0 c) : (x : ℂ) ∈ closure (Pk B c) := half_cl W.line.sides.2.1 (W.real_dn.2 hx)

/-- A connected set of the closed half-plane which avoids the arc is on one side. -/
theorem side {S : Set ℂ} (hS : IsPreconnected S) (h : ∀ z ∈ S, 0 ≤ z.im ∧ ∀ t ∈ Icc (0 : ℝ) 1, B t ≠ z) : S ⊆ upSet (lwl B c) ∨ S ⊆ downSet (lwl B c) := by
  obtain ⟨o1, o2, d, e, -⟩ := W.line.sides
  refine hS.subset_or_subset o1 o2 d ?_
  rw [e]
  intro z hz h1
  obtain ⟨t, ht, e1⟩ := W.mem_wall (h z hz).1 h1
  exact (h z hz).2 t ht e1.symm

/-- **The pocket is in each disc around a real point which contains the arc.** -/
theorem out {p ρ : ℝ} (hρ : ∀ t ∈ Icc (0 : ℝ) 1, ‖B t - p‖ < ρ) {z : ℂ} (hz : z ∈ Pk B c) : ‖z - p‖ < ρ := by
  by_contra! hn
  obtain ⟨-, -, d, -⟩ := W.line.sides
  obtain ⟨R, hR⟩ := far_up W.toLw
  have hi : 0 < z.im := hz.2
  have h0 : 0 < ‖z - p‖ := norm_pos_iff.2 fun h => by rw [sub_eq_zero.1 h] at hi; simp at hi
  let g : ℝ → ℂ := fun s => p + ((1 + s : ℝ) : ℂ) * (z - p)
  have gn : ∀ s ≥ 0, ‖g s - p‖ = (1 + s) * ‖z - p‖ := fun s hs => by
    show ‖(p : ℂ) + ((1 + s : ℝ) : ℂ) * (z - p) - p‖ = _
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [show (0 : ℝ) ≤ s from hs])]
  have gi : ∀ s ≥ 0, 0 ≤ (g s).im := fun s hs => by
    show 0 ≤ ((p : ℂ) + ((1 + s : ℝ) : ℂ) * (z - p)).im
    rw [Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im, Complex.sub_im, Complex.ofReal_im, sub_zero, zero_add]
    have : (0 : ℝ) ≤ s := hs
    positivity
  have gc : Continuous g := by fun_prop
  have h1 := W.side (isPreconnected_Ici.image g gc.continuousOn) (S := g '' Ici 0) (by
    rintro _ ⟨s, hs, rfl⟩
    refine ⟨gi s hs, fun t ht e => ?_⟩
    have h2 := hρ t ht
    rw [e, gn s hs] at h2
    have : (0 : ℝ) ≤ s := hs
    nlinarith)
  have g0 : g 0 = z := by show (p : ℂ) + ((1 + 0 : ℝ) : ℂ) * (z - p) = z; push_cast; ring
  rcases h1 with h1 | h1
  · exact disjoint_left.1 d (h1 ⟨0, by simp, g0⟩) hz.1
  · obtain ⟨s, hs0, hs⟩ : ∃ s : ℝ, 0 ≤ s ∧ R + |p| < (1 + s) * ‖z - p‖ := by
      refine ⟨max 0 ((R + |p|) / ‖z - p‖), le_max_left _ _, ?_⟩
      have h3 : (R + |p|) / ‖z - p‖ ≤ max 0 ((R + |p|) / ‖z - p‖) := le_max_right _ _
      rw [div_le_iff₀ h0] at h3
      linarith
    refine disjoint_left.1 d (hR (g s) (gi s hs0) ?_) (h1 ⟨s, hs0, rfl⟩)
    have h4 := norm_sub_le (g s) (p : ℂ)
    rw [gn s hs0, Complex.norm_real, Real.norm_eq_abs] at h4
    linarith

end Ew

end IGBlueprint.Lib.N72_7Fin.Asi

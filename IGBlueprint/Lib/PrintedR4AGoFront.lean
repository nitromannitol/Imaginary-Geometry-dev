import IGBlueprint.Lib.PrintedR4AGoCover
import IGBlueprint.Lib.N29_12FinArc
import IGBlueprint.Lib.N60_4FinSuf
import IGBlueprint.Lib.N42_1JoinGeometry

/-!
# A prefix of a line gives a germ at the same logarithm

A curve which ends with a piece of a path `Y`, and is a prefix of a front of a locally simple line
`P`, shows that `P` runs along `Y`. A continuous logarithm on the curve identifies the branches.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real unitInterval

namespace IGBlueprint.PrintedIV.R4A

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin
  IGBlueprint.Lib.N29_12Fin

/-- A part of an arc which starts at its beginning or ends at its end is an arc of the same path. -/
theorem part_arc_scaled {P : ℝ → ℂ} {τ : ℝ} (hτ : 0 < τ) (hP : ContinuousOn P (Icc 0 τ))
    (hl : ∀ q ∈ Ioo 0 τ, LocArc P q) :
    ∃ E : I ≃o I, ∀ a b : I, a ≤ b →
      (arc P 0 τ).part (E a) (E b) = arc P (τ * a) (τ * b) := by
  have hm : MapsTo (fun x : ℝ => τ * x) (Icc 0 1) (Icc 0 τ) := fun x hx =>
    ⟨mul_nonneg hτ.le hx.1, mul_le_of_le_one_right hτ.le hx.2⟩
  have hc : ContinuousOn (fun x => P (τ * x)) (Icc 0 1) :=
    hP.comp (continuous_const.mul continuous_id).continuousOn hm
  have hloc : ∀ q ∈ Ioo (0 : ℝ) 1, LocArc (fun x => P (τ * x)) q := by
    intro q hq
    obtain ⟨d, hd, c, i⟩ := hl (τ * q) ⟨mul_pos hτ hq.1, mul_lt_of_lt_one_right hτ hq.2⟩
    have hmm : MapsTo (fun x : ℝ => τ * x) (Icc (q - d / τ) (q + d / τ))
        (Icc (τ * q - d) (τ * q + d)) := fun x hx => by
      have e : τ * (d / τ) = d := by field_simp
      constructor
      · have := mul_le_mul_of_nonneg_left hx.1 hτ.le
        rwa [mul_sub, e] at this
      · have := mul_le_mul_of_nonneg_left hx.2 hτ.le
        rwa [mul_add, e] at this
    refine ⟨d / τ, div_pos hd hτ, c.comp (continuous_const.mul continuous_id).continuousOn hmm,
      fun x hx y hy e => ?_⟩
    exact mul_left_cancel₀ hτ.ne' (i (hmm hx) (hmm hy) e)
  obtain ⟨E, hE⟩ := part_arc hc hloc
  have e0 : arc (fun x => P (τ * x)) 0 1 = arc P 0 τ := by
    unfold arc
    congr 1
    funext x
    simp
  refine ⟨E, fun a b hab => ?_⟩
  rw [← e0, hE a b hab]
  unfold arc
  congr 1
  funext x
  congr 2
  ring

/-- **A prefix of a front shows that the line runs along the path.** -/
theorem fol_of_prefix {P Y : ℝ → ℂ} {τ s v : ℝ} (hτ : 0 < τ) (hsv : s < v)
    (hP : ContinuousOn P (Icc 0 τ)) (hPl : ∀ q ∈ Ioo 0 τ, LocArc P q)
    (hY : ContinuousOn Y (Icc s v)) (hYl : ∀ q ∈ Ioo s v, LocArc Y q)
    (hne : (arc Y s v).Nontrivial) {d : Curve} (hd : d.finish = (arc Y s v).start)
    (hpre : (d.join (arc Y s v)).Prefix (arc P 0 τ)) :
    ∃ q₂ ς, q₂ ≤ τ ∧ 0 ≤ ς s ∧ ς v = q₂ ∧ Fol Y P s v ς ∧
      ∀ q ∈ Icc 0 q₂, pt (P q) ∈ (d.join (arc Y s v)).trace := by
  set X := arc Y s v with hX
  set c := d.join X with hc
  -- the whole curve is an arc of `P`
  obtain ⟨E, hE⟩ := part_arc_scaled hτ hP hPl
  obtain ⟨t₁, ht₁, e1⟩ := hpre
  set b₁ : I := E.symm ⟨t₁, ht₁⟩ with hb₁
  have hE0 : E 0 = 0 := E.map_bot
  have ec : c = arc P 0 (τ * b₁) := by
    have h := hE 0 b₁ b₁.2.1
    rw [hE0, hb₁, E.apply_symm_apply] at h
    simp only [Icc.coe_zero, mul_zero] at h
    exact e1.symm.trans h
  set q₂ : ℝ := τ * b₁ with hq₂
  have hq₂τ : q₂ ≤ τ := mul_le_of_le_one_right hτ.le b₁.2.2
  have hq₂0 : 0 ≤ q₂ := mul_nonneg hτ.le b₁.2.1
  have hPq : ContinuousOn P (Icc 0 q₂) := hP.mono (Icc_subset_Icc_right hq₂τ)
  -- the last part of the curve
  obtain ⟨θ, hθ, -, e2⟩ := N60_4Fin.join_split (X := d) (Y := X) hd
  rw [← hc] at e2
  have hconst : ∀ u : ℝ, ¬(arc P u u).Nontrivial := fun u h => by
    have e : (arc P u u).trace = {pt (P u)} := by
      have h1 : arc P u u = Curve.ofFun fun _ => pt (P u) := by
        unfold arc; congr 1; funext x; simp
      rw [h1, N5_2.trace_ofFun continuousOn_const]
      exact (nonempty_Icc.2 zero_le_one).image_const _
    rw [Curve.Nontrivial, e] at h
    exact not_nontrivial_singleton h
  have hq₂p : 0 < q₂ := by
    refine hq₂0.lt_of_ne fun h0 => ?_
    have h1 : c = arc P 0 0 := by rw [ec, ← h0]
    have h2 : X.trace ⊆ c.trace := by
      rw [hc, N42_1JoinGeometry.trace_join hd]
      exact subset_union_right
    refine hconst 0 ?_
    rw [← h1]
    exact hne.mono h2
  obtain ⟨E', hE'⟩ := part_arc_scaled hq₂p hPq fun q hq => hPl q ⟨hq.1, hq.2.trans_le hq₂τ⟩
  set a₁ : I := E'.symm ⟨θ, hθ⟩ with ha₁
  have hE1 : E' 1 = 1 := E'.map_top
  have eX : arc P (q₂ * a₁) q₂ = X := by
    have h := hE' a₁ 1 a₁.2.2
    rw [hE1, ha₁, E'.apply_symm_apply] at h
    simp only [Icc.coe_one, mul_one] at h
    rw [← ec] at h
    exact h.symm.trans e2
  set q₁ : ℝ := q₂ * a₁ with hq₁
  have hq₁0 : 0 ≤ q₁ := mul_nonneg hq₂0 a₁.2.1
  have hq₁₂ : q₁ < q₂ := by
    refine (mul_le_of_le_one_right hq₂0 a₁.2.2).lt_of_ne fun h => ?_
    have h' : q₁ = q₂ := h
    rw [show arc P (q₂ * a₁) q₂ = arc P q₂ q₂ by rw [show q₂ * (a₁ : ℝ) = q₂ from h']] at eX
    exact hconst q₂ (eX ▸ hne)
  obtain ⟨ς, h1, h2, h3⟩ := fol_of_arcs (α := Y) (β := P) hsv hq₁₂ hY hYl
    (hP.mono (Icc_subset_Icc hq₁0 hq₂τ))
    (fun q hq => hPl q ⟨hq₁0.trans_lt hq.1, hq.2.trans_le hq₂τ⟩) (by rw [← hX]; exact eX.symm)
  refine ⟨q₂, ς, hq₂τ, h1 ▸ hq₁0, h2, h3, fun q hq => ?_⟩
  have ht : c.trace = (fun x => pt (P (0 + (q₂ - 0) * x))) '' Icc 0 1 := by
    rw [ec]
    refine N5_2.trace_ofFun (OnePoint.continuous_coe.comp_continuousOn
      (hPq.comp (Continuous.continuousOn (by fun_prop)) fun x hx => ?_))
    simp only [sub_zero, zero_add]
    exact ⟨mul_nonneg hq₂0 hx.1, mul_le_of_le_one_right hq₂0 hx.2⟩
  rw [ht]
  refine ⟨q / q₂, ⟨div_nonneg hq.1 hq₂0, (div_le_one hq₂p).2 hq.2⟩, ?_⟩
  have e : q₂ * (q / q₂) = q := by field_simp
  simp [e]

/-- Two continuous logarithms of one path which agree at the start agree. -/
theorem eqOn_of_exp_eq {f g : ℝ → ℂ} {a b : ℝ} (hf : ContinuousOn f (Icc a b))
    (hg : ContinuousOn g (Icc a b)) (he : ∀ q ∈ Icc a b, Complex.exp (f q) = Complex.exp (g q))
    (h0 : f a = g a) : ∀ q ∈ Icc a b, f q = g q := by
  intro q hq
  by_contra hne
  have hgap : ∀ m ∈ Icc a b, f m - g m ≠ 0 → 2 * π ≤ ‖f m - g m‖ := by
    intro m hm h
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (he m hm)
    have hn0 : n ≠ 0 := fun h' => h (by rw [hn, h']; simp)
    have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
    have h4 : f m - g m = n * (2 * π * Complex.I) := by rw [hn]; ring
    have h5 : ‖(2 * π * Complex.I : ℂ)‖ = 2 * π := by simp [abs_of_pos Real.pi_pos]
    rw [h4, norm_mul, Complex.norm_intCast, h5]
    nlinarith [Real.pi_pos]
  have hq2 := hgap q hq (sub_ne_zero.2 hne)
  have hc : ContinuousOn (fun m => ‖f m - g m‖) (Icc a q) :=
    ((hf.sub hg).norm).mono (Icc_subset_Icc_right hq.2)
  obtain ⟨m, hm, e⟩ := intermediate_value_Icc hq.1 hc
    (show π ∈ Icc ‖f a - g a‖ ‖f q - g q‖ by
      rw [h0, sub_self, norm_zero]
      exact ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩)
  have e' : ‖f m - g m‖ = π := e
  have := hgap m ⟨hm.1, hm.2.trans hq.2⟩ (by
    intro h; rw [h, norm_zero] at e'; exact Real.pi_ne_zero e'.symm)
  linarith [Real.pi_pos]

end IGBlueprint.PrintedIV.R4A

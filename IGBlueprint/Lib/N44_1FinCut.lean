import IGBlueprint.Lib.N30_1Disk

/-!
# Node 44.1: a crosscut splits a disc

`Split R X B C p q`: the disc of radius `R` without the crosscut `X` consists of the two open connected sides `B`, `C`; the point
`p` of the circle is next to `B` only and `q` is next to `C` only. `split_of`: an arc whose ends are on different sides of the
line through `p`, `q` gives such a splitting.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology

namespace IGBlueprint.Lib.N44_1Fin

open IGBlueprint.Lib.N30_1Disk
open InteractingSLE.Foundations.ThetaCurve
open LQGMetric.JordanMap (IsJordanCurve)
open InteractingSLE.WangWu (jordanIn jordanOut)

structure Split (R : ℝ) (X B C : Set ℂ) (p q : ℂ) : Prop where
  openB : IsOpen B
  openC : IsOpen C
  disj : Disjoint B C
  cover : B ∪ C = ball 0 R \ X
  preB : IsPreconnected B
  preC : IsPreconnected C
  clB : X ⊆ closure B
  clC : X ⊆ closure C
  pB : p ∈ closure B
  qC : q ∈ closure C
  pC : p ∉ closure C
  qB : q ∉ closure B

/-- The side of the line through `p` and `q`. -/
def ell (p q z : ℂ) : ℝ := (z.im - p.im) * (q.re - p.re) - (z.re - p.re) * (q.im - p.im)

theorem ell_left (p q : ℂ) : ell p q p = 0 := by unfold ell; ring

theorem ell_right (p q : ℂ) : ell p q q = 0 := by unfold ell; ring

theorem continuous_ell (p q : ℂ) : Continuous (ell p q) := by
  unfold ell
  exact ((Complex.continuous_im.sub continuous_const).mul continuous_const).sub
    ((Complex.continuous_re.sub continuous_const).mul continuous_const)

theorem norm_sq (z : ℂ) : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

theorem eq_of_ell {p q z : ℂ} {R : ℝ} (hp : ‖p‖ = R) (hq : ‖q‖ = R) (hz : ‖z‖ = R) (hpq : p ≠ q) (h : ell p q z = 0) :
    z = p ∨ z = q := by
  have a := norm_sq p
  have b := norm_sq q
  have c := norm_sq z
  rw [hp] at a; rw [hq] at b; rw [hz] at c
  unfold ell at h
  set x := q.re - p.re with hx
  set y := q.im - p.im with hy
  have hd : 0 < x ^ 2 + y ^ 2 := by
    by_contra hn
    have h1 : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    have h2 : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    exact hpq (Complex.ext (by linarith) (by linarith))
  -- `z - p = s (q - p)`
  set s := ((z.re - p.re) * x + (z.im - p.im) * y) / (x ^ 2 + y ^ 2) with hs
  have e : s * (x ^ 2 + y ^ 2) = (z.re - p.re) * x + (z.im - p.im) * y := div_mul_cancel₀ _ hd.ne'
  have e1 : z.re - p.re = s * x := by
    have : (z.re - p.re - s * x) * (x ^ 2 + y ^ 2) = 0 := by linear_combination -x * e + (-y) * h
    rcases mul_eq_zero.1 this with h1 | h1
    · linarith
    · exact absurd h1 hd.ne'
  have e2 : z.im - p.im = s * y := by
    have : (z.im - p.im - s * y) * (x ^ 2 + y ^ 2) = 0 := by linear_combination -y * e + x * h
    rcases mul_eq_zero.1 this with h1 | h1
    · linarith
    · exact absurd h1 hd.ne'
  have e3 : 2 * (p.re * x + p.im * y) + (x ^ 2 + y ^ 2) = 0 := by rw [hx, hy]; linear_combination b - a
  have e4 : s * (s - 1) * (x ^ 2 + y ^ 2) = 0 := by
    have h5 : z.re = p.re + s * x := by linarith
    have h6 : z.im = p.im + s * y := by linarith
    rw [h5, h6] at c
    linear_combination c - a - s * e3
  rcases mul_eq_zero.1 e4 with h1 | h1
  · rcases mul_eq_zero.1 h1 with h2 | h2
    · left; exact Complex.ext (by rw [h2] at e1; linarith) (by rw [h2] at e2; linarith)
    · right
      have h3 : s = 1 := by linarith
      rw [h3, one_mul] at e1 e2
      exact Complex.ext (by linarith) (by linarith)
  · exact absurd h1 hd.ne'

/-- An arc of the circle between the two sides of the line passes through `p` or `q`. -/
theorem arc_hits {u : ℝ → ℂ} {a b p q : ℂ} (hu : IsArcFrom u a b) (hs : arc u ⊆ sphere 0 1) (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (hpq : p ≠ q) (ha : 0 < ell p q a) (hb : ell p q b < 0) : p ∈ arc u ∨ q ∈ arc u := by
  have hc : ContinuousOn (fun t => ell p q (u t)) (Icc 0 1) := (continuous_ell p q).comp_continuousOn hu.1
  have h0 : (0 : ℝ) ∈ (fun t => ell p q (u t)) '' Icc 0 1 := by
    refine intermediate_value_Icc' zero_le_one hc ⟨?_, ?_⟩
    · show ell p q (u 1) ≤ 0; rw [hu.2.2.2]; exact hb.le
    · show 0 ≤ ell p q (u 0); rw [hu.2.2.1]; exact ha.le
  obtain ⟨t, ht, h⟩ := h0
  have h1 : ‖u t‖ = 1 := mem_sphere_zero_iff_norm.1 (hs ⟨t, ht, rfl⟩)
  rcases eq_of_ell hp hq h1 hpq h with h2 | h2
  · exact Or.inl ⟨t, ht, h2⟩
  · exact Or.inr ⟨t, ht, h2⟩

theorem split_aux {u v w : ℝ → ℂ} {a b p q : ℂ} (hu : IsArcFrom u a b) (hv : IsArcFrom v a b) (hw : IsArcFrom w a b)
    (hsu : arc u ⊆ sphere 0 1) (hsv : arc v ⊆ sphere 0 1) (hin : arcInt w ⊆ ball 0 1)
    (hcov : ball 0 1 \ arc w = jordanIn (arc u ∪ arc w) ∪ jordanIn (arc v ∪ arc w))
    (hdis : Disjoint (jordanIn (arc u ∪ arc w)) (jordanIn (arc v ∪ arc w)))
    (hpu : p ∈ arc u) (hqv : q ∈ arc v) (hpv : p ∉ arc v) (hqu : q ∉ arc u) :
    Split 1 (arc w) (jordanIn (arc u ∪ arc w)) (jordanIn (arc v ∪ arc w)) p q := by
  have hcut : ∀ c : ℝ → ℂ, arc c ⊆ sphere 0 1 → arc c ∩ arc w ⊆ {a, b} := by
    rintro c hc z ⟨h1, h2⟩
    rcases hw.mem_arc h2 with h | h | h
    · have := mem_ball_zero_iff.1 (hin h)
      rw [mem_sphere_zero_iff_norm.1 (hc h1)] at this
      exact absurd this (lt_irrefl _)
    · exact Or.inl h
    · exact Or.inr h
  have hJu : IsJordanCurve (arc u ∪ arc w) := isJordanCurve_arc_union hu hw (hcut u hsu)
  have hJv : IsJordanCurve (arc v ∪ arc w) := isJordanCurve_arc_union hv hw (hcut v hsv)
  have cu := InteractingSLE.WangWu.closure_jordanIn hJu
  have cv := InteractingSLE.WangWu.closure_jordanIn hJv
  have off : ∀ {x : ℂ} {c : ℝ → ℂ}, ‖x‖ = 1 → jordanIn (arc c ∪ arc w) ⊆ ball 0 1 → x ∉ arc c → x ≠ a → x ≠ b →
      x ∉ jordanIn (arc c ∪ arc w) ∪ (arc c ∪ arc w) := by
    rintro x c h1 h2 h3 h4 h5 (h | h | h)
    · have := mem_ball_zero_iff.1 (h2 h); rw [h1] at this; exact lt_irrefl _ this
    · exact h3 h
    · rcases hw.mem_arc h with h | h | h
      · have := mem_ball_zero_iff.1 (hin h); rw [h1] at this; exact lt_irrefl _ this
      · exact h4 h
      · exact h5 h
  refine ⟨(InteractingSLE.WangWu.JordanSides hJu).1, (InteractingSLE.WangWu.JordanSides hJv).1, hdis, hcov.symm,
    InteractingSLE.WangWu.isPreconnected_jordanIn hJu, InteractingSLE.WangWu.isPreconnected_jordanIn hJv, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [cu]; exact subset_union_right.trans subset_union_right
  · rw [cv]; exact subset_union_right.trans subset_union_right
  · rw [cu]; exact Or.inr (Or.inl hpu)
  · rw [cv]; exact Or.inr (Or.inl hqv)
  · rw [cv]
    exact off (mem_sphere_zero_iff_norm.1 (hsu hpu)) (fun z hz => (hcov.symm ▸ Or.inr hz : z ∈ ball (0 : ℂ) 1 \ arc w).1) hpv
      (fun h => hpv (h ▸ hv.left_mem)) fun h => hpv (h ▸ hv.right_mem)
  · rw [cu]
    exact off (mem_sphere_zero_iff_norm.1 (hsv hqv)) (fun z hz => (hcov.symm ▸ Or.inl hz : z ∈ ball (0 : ℂ) 1 \ arc w).1) hqu
      (fun h => hqu (h ▸ hu.left_mem)) fun h => hqu (h ▸ hu.right_mem)

theorem Split.symm {R : ℝ} {X B C : Set ℂ} {p q : ℂ} (h : Split R X B C p q) : Split R X C B q p :=
  ⟨h.openC, h.openB, h.disj.symm, by rw [union_comm]; exact h.cover, h.preC, h.preB, h.clC, h.clB, h.qC, h.pB, h.qB, h.pC⟩

theorem split_one {w : ℝ → ℂ} {a b p q : ℂ} (hw : IsArcFrom w a b) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hin : arcInt w ⊆ ball 0 1)
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hla : 0 < ell p q a) (hlb : ell p q b < 0) : ∃ B C, Split 1 (arc w) B C p q := by
  have hpq : p ≠ q := fun h => by subst h; unfold ell at hla; simp at hla
  have hab : a ≠ b := fun h => by subst h; exact lt_asymm hla hlb
  obtain ⟨u, v, hu, hv, huv, hcirc, hc⟩ := disk_crosscut (mem_sphere_zero_iff_norm.2 ha) (mem_sphere_zero_iff_norm.2 hb) hab
  obtain ⟨h1, h2, -⟩ := hc w hw hin
  have hsu : arc u ⊆ sphere 0 1 := hcirc ▸ subset_union_left
  have hsv : arc v ⊆ sphere 0 1 := hcirc ▸ subset_union_right
  have ends : ∀ x, ell p q x = 0 → x ∈ arc u → x ∈ arc v → False := fun x hx h3 h4 => by
    rcases huv ⟨h3, h4⟩ with rfl | h
    · exact hla.ne' hx
    · rw [mem_singleton_iff.1 h] at hx; exact hlb.ne hx
  have ep := ends p (ell_left p q)
  have eq := ends q (ell_right p q)
  rcases arc_hits hu hsu hp hq hpq hla hlb with h3 | h3 <;> rcases arc_hits hv hsv hp hq hpq hla hlb with h4 | h4
  · exact (ep h3 h4).elim
  · exact ⟨_, _, split_aux hu hv hw hsu hsv hin h1 h2 h3 h4 (ep h3) fun h => eq h h4⟩
  · exact ⟨_, _, (split_aux hu hv hw hsu hsv hin h1 h2 h3 h4 (eq h3) fun h => ep h h4).symm⟩
  · exact (eq h3 h4).elim

/-- **An arc across the disc of radius two.** -/
theorem split_of {w : ℝ → ℂ} {a b p q : ℂ} (hw : IsArcFrom w a b) (ha : ‖a‖ = 2) (hb : ‖b‖ = 2) (hin : arcInt w ⊆ ball 0 2)
    (hp : ‖p‖ = 2) (hq : ‖q‖ = 2) (hla : 0 < ell p q a) (hlb : ell p q b < 0) : ∃ B C, Split 2 (arc w) B C p q := by
  let σ : ℂ ≃ₜ ℂ := Homeomorph.mulLeft₀ (2⁻¹ : ℂ) (by norm_num)
  have hσ : ∀ z, σ z = 2⁻¹ * z := fun z => rfl
  have hn : ∀ z, ‖σ z‖ = ‖z‖ / 2 := fun z => by rw [hσ, norm_mul]; norm_num; ring
  have hre : ∀ z, (σ z).re = z.re / 2 := fun z => by
    rw [hσ, show (2⁻¹ : ℂ) = ((2⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]; ring
  have him : ∀ z, (σ z).im = z.im / 2 := fun z => by
    rw [hσ, show (2⁻¹ : ℂ) = ((2⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.im_ofReal_mul]; ring
  have he : ∀ z, ell (σ p) (σ q) (σ z) = ell p q z / 4 := fun z => by
    unfold ell; rw [hre, hre, hre, him, him, him]; ring
  have hball : σ ⁻¹' ball 0 1 = ball 0 2 := by
    ext z
    rw [mem_preimage, mem_ball_zero_iff, mem_ball_zero_iff, hn]
    constructor <;> intro h <;> linarith
  have harc : arc (σ ∘ w) = σ '' arc w := image_comp _ _ _
  obtain ⟨B, C, h⟩ := split_one (w := σ ∘ w) (a := σ a) (b := σ b) (p := σ p) (q := σ q)
    ⟨σ.continuous.comp_continuousOn hw.1, σ.injective.comp_injOn hw.2.1, congrArg σ hw.2.2.1, congrArg σ hw.2.2.2⟩
    (by rw [hn, ha]; norm_num) (by rw [hn, hb]; norm_num) (by
      rintro _ ⟨t, ht, rfl⟩
      have : w t ∈ σ ⁻¹' ball 0 1 := by rw [hball]; exact hin ⟨t, ht, rfl⟩
      exact this)
    (by rw [hn, hp]; norm_num) (by rw [hn, hq]; norm_num) (by rw [he]; linarith) (by rw [he]; linarith)
  rw [harc] at h
  have hcl : ∀ S : Set ℂ, σ ⁻¹' closure S = closure (σ ⁻¹' S) := fun S => σ.preimage_closure S
  have hpre : ∀ S : Set ℂ, IsPreconnected S → IsPreconnected (σ ⁻¹' S) := fun S hS => by
    rw [← σ.image_symm]; exact hS.image _ σ.symm.continuous.continuousOn
  refine ⟨σ ⁻¹' B, σ ⁻¹' C, h.openB.preimage σ.continuous, h.openC.preimage σ.continuous, h.disj.preimage _, ?_,
    hpre _ h.preB, hpre _ h.preC, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← preimage_union, h.cover, preimage_sdiff, hball, preimage_image_eq _ σ.injective]
  · rw [← hcl]; exact image_subset_iff.1 h.clB
  · rw [← hcl]; exact image_subset_iff.1 h.clC
  · rw [← hcl]; exact h.pB
  · rw [← hcl]; exact h.qC
  · rw [← hcl]; exact h.pC
  · rw [← hcl]; exact h.qB

/-- The side of a connected set which misses the crosscut. -/
theorem Split.side {R : ℝ} {X B C : Set ℂ} {p q : ℂ} (h : Split R X B C p q) {A : Set ℂ} (hA : IsPreconnected A)
    (h1 : A ⊆ ball 0 R) (h2 : Disjoint A X) : A ⊆ B ∨ A ⊆ C := by
  have h3 : A ⊆ B ∪ C := by rw [h.cover]; exact fun z hz => ⟨h1 hz, disjoint_left.1 h2 hz⟩
  exact hA.subset_or_subset h.openB h.openC h.disj h3

theorem Split.sideB {R : ℝ} {X B C : Set ℂ} {p q : ℂ} (h : Split R X B C p q) {A : Set ℂ} (hA : IsPreconnected A)
    (h1 : A ⊆ ball 0 R) (h2 : Disjoint A X) {x : ℂ} (hx : x ∈ A) (hB : x ∈ B) : A ⊆ B :=
  (h.side hA h1 h2).resolve_right fun h3 => disjoint_left.1 h.disj hB (h3 hx)

end IGBlueprint.Lib.N44_1Fin

import IGBlueprint.Lib.N79_1RulBnkFld
import IGBlueprint.Lib.N79_1RulLevHgt
import IGBlueprint.Lib.N79_1RulLevCor
import IGBlueprint.Lib.N79_1RulLevWrd
import IGBlueprint.Lib.N7_1Field

/-!
# Step 1b of 79.1, `BankStep` and `EnterFirst`: the word of a disk along the inner edge

In a half disc at the inner edge (`Site`) the word of the disk has the heights of the inner edge (`site_heights`), and the argument of the chart tends to
`-π/2` at some place (`site_limit`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N79_1RulBnk

open IGBlueprint IGBlueprint.Lib IGBlueprint.AnnularCut N79_1Rul
open IGBlueprint.Lib.N79_1PosSta
open IGBlueprint.Lib.N79_1PosSho (seen)

variable {I : AnnularCut} {p : PairParameters} {A : Curve} {second : Bool} {D : Chamber} {s y x₀ x : ℝ} {G : ℂ → ℂ} {w : Word}

/-- The held line meets the inner edge at no rational height, up to turns, and stays at finite places. -/
def Dry (A : Curve) : Prop := pole ∉ A.trace ∧ ∀ t ∈ Ioo (0:ℝ) 1, ∀ (r : ℚ) (j : ℤ), A.run t ≠ pt (((r + fullTurn * j : ℝ) : ℂ) * Complex.I)

theorem ball_real (hx : x ∈ Ioo (-4 : ℝ) 4) : (x : ℂ) ∈ ball (0 : ℂ) 4 := by
  rw [mem_ball_zero_iff, Complex.norm_real]; exact abs_lt.2 hx

theorem site_place (hG : Flat (seen D.chart x₀) s y G) (hx : x ∈ Ioo (-4 : ℝ) 4) :
    D.chart (realPt ((G x).re + x₀)) = pt (((y - s * x : ℝ) : ℂ) * Complex.I) := by
  have e2 := hG.back x (ball_real hx) (by simp)
  have e3 : seen D.chart x₀ (pt (G x)) = D.chart (realPt ((G x).re + x₀)) := by
    show D.chart (pt (G x + x₀)) = D.chart (pt (((G x).re + x₀ : ℝ) : ℂ))
    congr 2
    exact Complex.ext (by simp) (by simpa using hG.real x hx)
  rw [← e3, e2]
  exact congrArg pt (Complex.ext (by rw [spin_re]; simp) (by rw [spin_im]; simp))

theorem root_cont (hG : Flat (seen D.chart x₀) s y G) (hx : x ∈ Ioo (-4 : ℝ) 4) : ContinuousAt (fun t : ℝ => (G t).re + x₀) x := by
  have h1 : ContinuousAt G (x : ℂ) := hG.diff.continuousOn.continuousAt (isOpen_ball.mem_nhds (ball_real hx))
  exact (Complex.continuous_re.continuousAt.comp (h1.comp Complex.continuous_ofReal.continuousAt)).add continuousAt_const

theorem root_inj (hG : Flat (seen D.chart x₀) s y G) : InjOn (fun t : ℝ => (G t).re + x₀) (Ioo (-4) 4) := fun _ ha _ hb h =>
  hG.mono.injOn ha hb (add_right_cancel h)

/-- The places near `G x` come from places near `x`. -/
theorem root_near (hG : Flat (seen D.chart x₀) s y G) (hx : x ∈ Ioo (-4 : ℝ) 4) {P : ℝ → Prop} (h : ∀ᶠ t : ℝ in 𝓝 x, P ((G t).re + x₀)) :
    ∀ᶠ u in 𝓝 ((G x).re + x₀), P u := by
  obtain ⟨d, hd, hd'⟩ := Metric.eventually_nhds_iff.1 (h.and (isOpen_Ioo.mem_nhds hx))
  set g : ℝ → ℝ := fun t => (G t).re + x₀ with hg
  have hsub : ∀ t ∈ Icc (x - d / 2) (x + d / 2), P (g t) ∧ t ∈ Ioo (-4 : ℝ) 4 := fun t ht =>
    hd' (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2])
  have hgm : StrictMonoOn g (Icc (x - d / 2) (x + d / 2)) := fun a ha b hb hab =>
    add_lt_add_left (hG.mono (hsub a ha).2 (hsub b hb).2 hab) x₀
  have hgc : ContinuousOn g (Icc (x - d / 2) (x + d / 2)) := fun t ht => (root_cont hG (hsub t ht).2).continuousWithinAt
  have hab : x - d / 2 ≤ x + d / 2 := by linarith
  have himg := hgc.image_Icc_of_monotoneOn hab hgm.monotoneOn
  have m1 : g (x - d / 2) < g x := hgm ⟨le_rfl, hab⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have m2 : g x < g (x + d / 2) := hgm ⟨by linarith, by linarith⟩ ⟨hab, le_rfl⟩ (by linarith)
  filter_upwards [Icc_mem_nhds m1 m2] with u hu
  rw [← himg] at hu
  obtain ⟨t, ht, rfl⟩ := hu
  exact (hsub t ht).1

/-- **The held line does not run along the edge.** -/
theorem not_rail (hA : Dry A) (hs : 0 < s) (hG : Flat (seen D.chart x₀) s y G) (hx : x ∈ Ioo (-4 : ℝ) 4) (e : Side) :
    ¬ RailAt I A second D e ((G x).re + x₀) := fun h => by
  obtain ⟨d, hd, hd'⟩ := Metric.eventually_nhds_iff.1 (((root_cont hG hx).eventually h).and (isOpen_Ioo.mem_nhds hx))
  obtain ⟨q, q1, q2⟩ := exists_rat_btwn (show y - s * (x + d) < y - s * (x - d) by nlinarith)
  set t := (y - q) / s with ht
  have ht' : s * t = y - q := mul_div_cancel₀ _ hs.ne'
  have t1 : dist t x < d := by
    rw [Real.dist_eq, abs_lt]
    constructor <;> nlinarith
  obtain ⟨⟨-, r, hr, e1⟩, h2⟩ := hd' t1
  have h3 := (site_place hG h2).symm.trans e1
  rw [ht', sub_sub_cancel] at h3
  have h4 : ((q : ℝ) : ℂ) * Complex.I = rail I A second e r := OnePoint.coe_injective h3
  have hv : pt (value (A.run r)) = A.run r := by
    obtain ⟨v, hv⟩ := OnePoint.ne_infty_iff_exists.1 fun h : A.run r = pole => hA.1 ⟨r, ⟨hr.1.le, hr.2.le⟩, h⟩
    rw [← hv]; rfl
  have h0 : (I.extendedLine A).pos r = value (A.run r) := by
    show (if r < 0 then _ else if r ≤ 1 then _ else _) = _
    rw [ite_eq_right (not_lt.2 hr.1.le), ite_eq_left hr.2.le]
  have hk : ∀ j : ℤ, ((I.extendedLine A).translate j).pos r = value (A.run r) + fullTurn * j * Complex.I := fun j => by
    show deck j ((I.extendedLine A).pos r) = _
    rw [h0]; rfl
  have key : ∀ j : ℤ, ((q : ℝ) : ℂ) * Complex.I ≠ value (A.run r) + fullTurn * j * Complex.I := fun j h => by
    refine hA.2 r hr q (-j) ?_
    rw [← hv]; congr 1
    rw [eq_sub_of_add_eq h.symm]; push_cast; ring
  unfold rail at h4
  have k0 := key 0
  rw [Int.cast_zero, mul_zero, zero_mul, add_zero, ← h0] at k0
  have k1 := key 1
  have k2 := key (-1)
  rw [← hk] at k1 k2
  cases second <;> cases e <;> simp only [Side.select, Bool.false_eq_true, reduceCtorEq, ite_true, ite_false] at h4
  exacts [k0 h4, k2 h4, k1 h4, k0 h4]

/-- The heights of a word off its breaks. -/
theorem cum_heights (hw : w.ordered) (q : ℝ) {e : Side} {u : ℝ} (hu : u ∈ e.ray) (hb : u ∉ w.breaks) :
    w.heights q u = e.sign * lam q * (1 + w.cum e |u|) := by
  have h0 : e.sign * |u| = u := by rw [abs_ray hu]; exact sign_mul_sign e u
  have h1 : Tendsto (fun t : ℝ => e.sign * t) (𝓝[>] |u|) (𝓝 u) := by
    have h2 : Continuous fun t : ℝ => e.sign * t := by fun_prop
    have h := (h2.tendsto |u|).mono_left (nhdsWithin_le_nhds (s := Ioi |u|))
    rwa [h0] at h
  obtain ⟨t, h2, h3⟩ := ((h1.eventually (heights_near w q hb)).and (near_cum hw q e (abs_nonneg u))).exists
  rw [← h2, h3]

/-- Off the outer edge the word of the disk has the heights of the rule. -/
theorem rule_heights (hv : (AnnularCut.word p second I A D).ready) (hD : D ∈ complete I A second ∨ IsLast I A second D)
    (hw : rightWord p I A second D w) {e : Side} {u : ℝ} (hu : u ∈ e.ray) (h1 : u ∉ w.breaks) (h2 : u ∉ (AnnularCut.word p second I A D).breaks)
    (h3 : D.chart (realPt u) ∉ I.oneEdge) : w.heights p.q u = (AnnularCut.word p second I A D).heights p.q u := by
  rcases hD with h | h
  · rw [hw.2.1 h]
  · rw [cum_heights hw.1.1 p.q hu h1, cum_heights hv.1 p.q hu h2, (hw.2.2 h).2.1 e |u| (abs_nonneg u)]
    rwa [show e.sign * |u| = u by rw [abs_ray hu]; exact sign_mul_sign e u]

/-- The wall of the disk at a place of the edge. -/
theorem site_wall {a' : ℂ → ℝ} (hI : 0 < I.modulus) (hA : Dry A) (hs : 0 < s) (hG : Flat (seen D.chart x₀) s y G) (hW : N79_1Rul.Walls I A second D a') :
    ∃ E : Finset ℝ, ∀ x ∈ Ioo (-4 : ℝ) 4, ∀ e : Side, (G x).re + x₀ ∈ e.ray → (G x).re + x₀ ∉ E → y - s * x ∈ baseRange I second e ∧
      BaseAt I D ((G x).re + x₀) (y - s * x) ∧ (second = false → IsFirst I second D ∧ |(G x).re + x₀| < nearest I A D e) := by
  obtain ⟨-, -, -, -, -, E, hE⟩ := hW
  refine ⟨E, fun x hx e he hxE => ?_⟩
  have hp := site_place hG hx
  rcases hE e _ he hxE with ⟨h, -⟩ | ⟨y₁, h1, h2, -, h3⟩ | ⟨y₁, h1, -⟩
  · exact absurd h (not_rail hA hs hG hx e)
  · have h4 : ((y₁ : ℝ) : ℂ) * Complex.I = ((y - s * x : ℝ) : ℂ) * Complex.I := OnePoint.coe_injective (h2.1.symm.trans hp)
    have h5 : y₁ = y - s * x := Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero h4)
    subst h5
    exact ⟨h1, h2, h3⟩
  · have h4 := congrArg Complex.re (OnePoint.coe_injective (h1.1.symm.trans hp))
    simp at h4
    exact absurd h4 hI.ne'

theorem place_off (hI : 0 < I.modulus) (v : ℝ) : pt ((v : ℂ) * Complex.I) ∉ I.oneEdge := by
  rintro ⟨z, hz, e⟩
  have h1 : z.re = I.modulus := hz
  rw [OnePoint.coe_injective e] at h1
  simp at h1
  exact hI.ne h1

/-- **The heights of the word at the inner edge.** -/
theorem site_heights {a' : ℂ → ℝ} (hp : p.good) (hI : I.marked) (hse : I.separated) (hA : Dry A) (hs : 0 < s)
    (hD : D ∈ complete I A second ∨ IsLast I A second D) (hw : rightWord p I A second D w) (hG : Flat (seen D.chart x₀) s y G)
    (hW : N79_1Rul.Walls I A second D a') : ∃ C : Finset ℝ, ∀ x ∈ Ioo (-4 : ℝ) 4, (G x).re + x₀ ∉ C → (G x).re + x₀ ≠ 0 ∧
      (G x).re + x₀ ∉ w.breaks ∧ BaseAt I D ((G x).re + x₀) (y - s * x) ∧
        w.heights p.q ((G x).re + x₀) = I.leftHeight p (y - s * x) + lift p second + chi p.q * (π / 2) := by
  obtain ⟨E, hE⟩ := site_wall hI.2.2.2.1 hA hs hG hW
  have hv := word_ready hp hW.2.2.2.1
  refine ⟨insert 0 (E ∪ w.breaks ∪ (AnnularCut.word p second I A D).breaks), fun x hx hC => ?_⟩
  simp only [Finset.mem_insert, Finset.mem_union, not_or] at hC
  obtain ⟨c0, ⟨c1, c2⟩, c3⟩ := hC
  obtain ⟨e, he⟩ := ray_or c0
  obtain ⟨h1, h2, h3⟩ := hE x hx e he c1
  have h4 : D.chart (realPt ((G x).re + x₀)) ∉ I.oneEdge := by rw [site_place hG hx]; exact place_off hI.2.2.2.1 _
  exact ⟨c0, c2, h2, (rule_heights hv hD hw he c2 c3 h4).trans (word_base hp hse he h1 h3)⟩

/-- Near a place of the edge, all places off a finite set. -/
theorem root_avoid (hG : Flat (seen D.chart x₀) s y G) (hx : x ∈ Ioo (-4 : ℝ) 4) (C : Finset ℝ) : ∀ᶠ t : ℝ in 𝓝[≠] x, (G t).re + x₀ ∉ C := by
  have h1 : {t ∈ Ioo (-4 : ℝ) 4 | (G t).re + x₀ ∈ C}.Finite :=
    Finite.of_finite_image (f := fun t : ℝ => (G t).re + x₀) (C.finite_toSet.subset (by rintro _ ⟨t, ht, rfl⟩; exact ht.2))
      ((root_inj hG).mono fun _ ht => ht.1)
  have h2 := (h1.subset (sdiff_subset (t := {x}))).isClosed.isOpen_compl.mem_nhds fun h : x ∈ _ \ _ => h.2 rfl
  filter_upwards [nhdsWithin_le_nhds h2, self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hx)] with t h3 h4 h5 h6
  exact h3 ⟨⟨h5, h6⟩, h4⟩

end IGBlueprint.Lib.N79_1RulBnk

import IGBlueprint.Lib.N7_2FinWall
import IGBlueprint.Lib.N7_2FinDens

/-!
# Node 7.2: the words and the density of a profile

`shpP p hp` is the shape of a valid profile, `valP p hp k f` the partial sums of `p.wordFor k f`.
`Profile.factor` is the exponential of a difference of two values of `lamE`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N7_2Fin

open IGBlueprint IGBlueprint.Lib

variable {p : Profile} {k : ℝ}

/-- The wall used on a shore; no steps on a shore that is not required. -/
def WP (p : Profile) (s : Side) : Wall := if p.required s then p.wall s else Wall.constant 0

theorem WP_req {s : Side} (h : p.required s) : WP p s = p.wall s := ite_eq_left h
theorem WP_not {s : Side} (h : ¬ p.required s) : WP p s = Wall.constant 0 := ite_eq_right h

instance : IsEmpty (Wall.constant 0).Idx := Fin.isEmpty

theorem WP_valid (hp : p.valid) (s : Side) : (WP p s).valid := by
  by_cases h : p.required s
  · rw [WP_req h]; exact hp.1 s
  · rw [WP_not h]; exact ⟨fun i => isEmptyElim i, fun i => isEmptyElim i⟩

/-- The shape of a profile. -/
def shpP (p : Profile) (hp : p.valid) : Shp where
  n s := (WP p s).steps.length
  x s := xW (WP p s) s
  mem s := xW_mem (WP_valid hp s) s
  mono s := xW_mono (WP_valid hp s) s

/-- The weights as a function of the wall value. -/
def gP (p : Profile) (k : ℝ) (f : ℝ → ℝ) (s : Side) (x : ℝ) : ℝ :=
  if p.required s then avoid k + f x else p.r

/-- The partial sums of a word of a profile. -/
def valP (p : Profile) (hp : p.valid) (k : ℝ) (f : ℝ → ℝ) : Vals (shpP p hp) :=
  fun s j => gP p k f s (vW (WP p s) j)

theorem side_sideW (hp : p.valid) (f : ℝ → ℝ) (s : Side) :
    (shpP p hp).side (valP p hp k f) s = sideW (WP p s) s (gP p k f s) := by
  have h : valP p hp k f s 0 = gP p k f s (WP p s).bottom :=
    congrArg (gP p k f s) (vW_zero (WP p s))
  unfold Shp.side sideW
  rw [h]
  rfl

theorem wallWeights_eq (hp : p.valid) (f : ℝ → ℝ) (s : Side) :
    p.wallWeights k f s = sideW (WP p s) s (gP p k f s) := by
  unfold Profile.wallWeights
  by_cases h : p.required s
  · rw [ite_eq_left h, change_marks (hp.1 s), WP_req h]
    congr 1
    funext x; simp [gP, h]
  · rw [ite_eq_right h, WP_not h]
    simp [sideW, gP, h, Wall.constant]

theorem wordFor_eq (hp : p.valid) (f : ℝ → ℝ) :
    p.wordFor k f = (shpP p hp).word (valP p hp k f) := by
  unfold Profile.wordFor Shp.word
  rw [wallWeights_eq hp, wallWeights_eq hp, side_sideW, side_sideW]

theorem not_req {s : Side} (h : ¬ p.required s) : p.one ≠ none := fun h' => h (.inl h')

theorem empty_of (hp : p.valid) {s : Side} (h : ¬ p.required s) :
    IsEmpty (Fin ((shpP p hp).n s)) := by
  show IsEmpty (Fin (WP p s).steps.length)
  rw [WP_not h]; exact Fin.isEmpty

theorem protected_gt (hk : 0 < k) (hp : p.valid) (s : Side) (j) : -2 < valP p hp k abs s j := by
  unfold valP gP
  split_ifs with h
  · have := avoid_gt hk; have := abs_nonneg (vW (WP p s) j); linarith
  · exact hp.2 (not_req h)

theorem protected_ge (hp : p.valid) {s : Side} (h : p.required s) (j) :
    avoid k ≤ valP p hp k abs s j := by
  unfold valP gP
  rw [ite_eq_left h]
  linarith [abs_nonneg (vW (WP p s) j)]

/-! ### The factor -/

theorem lamE_congr {n : ℕ} {c : Curve} {x : Fin n → ℝ} {σ τ : Fin (n + 1) → ℝ}
    (h : ∀ i, jmp σ i = jmp τ i) : lamE k c x σ = lamE k c x τ := by
  unfold lamE; simp only [h]

theorem lamE_empty {n : ℕ} [IsEmpty (Fin n)] (c : Curve) (x : Fin n → ℝ) (σ : Fin (n + 1) → ℝ) :
    lamE k c x σ = 0 := by simp [lamE]

/-- The logarithm of the factor of a wall. -/
def facE (k : ℝ) (c : Curve) (u : Wall) (s : Side) : ℝ :=
  lamE k c (xW u s) (vW u) - lamE k c (xW u s) (fun j => |vW u j|)

/-- **The factor of a profile as an exponential.** -/
theorem factor_eq (hp : p.valid) {c : Curve} {s : Side} (hN : p.required s → Nrm c s) :
    p.factor k s c = Real.exp (facE k c (WP p s) s) := by
  unfold Profile.factor
  by_cases h : p.required s
  · rw [WP_req h]
    simp only [h, ite_true]
    have hu := hp.1 s
    set u := p.wall s
    have hn := hN h
    have hx := xW_mem hu s
    have hA : ∀ i, 0 < sideD c (xW u s i) := fun i => hn.sideD_pos (hx i)
    have hB : ∀ i j, i < j → 0 < 1 - sideRatio c (xW u s i) (xW u s j) := fun i j hij =>
      hn.ratio (hx i) (hx j) (xW_mono hu s hij)
    have hP : ∀ i, jmp (fun j => |vW u j|) i = u.protectedDiff i := fun i => by
      unfold jmp Wall.protectedDiff; rw [val_pos hu, prior_pos hu]
    have e1 : ∏ i, sideD c (s.sign * u.pos i) ^
        (hExponent k (u.diff i) - hExponent k (u.protectedDiff i)) =
        Real.exp (∑ i, (hExponent k (u.diff i) - hExponent k (u.protectedDiff i)) *
          Real.log (sideD c (xW u s i))) := by
      rw [Real.exp_sum]
      refine Finset.prod_congr rfl fun i _ => ?_
      show sideD c (xW u s i) ^ _ = _
      rw [Real.rpow_def_of_pos (hA i), mul_comm]
    have e2 : ∏ i, ∏ j, (if i < j then
        (1 - sideRatio c (s.sign * u.pos i) (s.sign * u.pos j)) ^
          ((u.diff i * u.diff j - u.protectedDiff i * u.protectedDiff j) / (2 * k)) else 1) =
        Real.exp (∑ i, ∑ j, if i < j then
          (u.diff i * u.diff j - u.protectedDiff i * u.protectedDiff j) / (2 * k) *
            Real.log (1 - sideRatio c (xW u s i) (xW u s j)) else 0) := by
      rw [Real.exp_sum]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Real.exp_sum]
      refine Finset.prod_congr rfl fun j _ => ?_
      split_ifs with hij
      · show (1 - sideRatio c (xW u s i) (xW u s j)) ^ _ = _
        rw [Real.rpow_def_of_pos (hB i j hij), mul_comm]
      · exact Real.exp_zero.symm
    rw [e1, e2, ← Real.exp_add]
    congr 1
    unfold facE lamE
    simp only [jmp_vW, hP]
    rw [add_sub_add_comm, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by ring
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
  · rw [WP_not h]
    simp only [h, ite_false]
    have : IsEmpty (Fin (Wall.constant 0).steps.length) := Fin.isEmpty
    unfold facE
    rw [lamE_empty, lamE_empty, sub_zero, Real.exp_zero]

/-- The logarithm of the density. -/
def denE (k : ℝ) (p : Profile) (c : Curve) : ℝ :=
  facE k c (WP p .left) .left + facE k c (WP p .right) .right

theorem density_eq (hp : p.valid) {c : Curve} (hN : ∀ s, p.required s → Nrm c s) :
    p.density k c = Real.exp (denE k p c) := by
  unfold Profile.density denE
  rw [factor_eq hp (hN .left), factor_eq hp (hN .right), Real.exp_add]

/-! ### Measurability -/

theorem aem_lamE {S : Shp} {σ : Vals S} (hko : ordinary k) (hu : (S.word σ).legal) {s : Side}
    (h : (∀ᵐ c ∂chordal k (S.word σ), Disjoint c.trace s.physicalRay) ∨ IsEmpty (Fin (S.n s)))
    (υ : Fin (S.n s + 1) → ℝ) :
    AEMeasurable (fun c => lamE k c (S.x s) υ) (chordal k (S.word σ)) := by
  rcases h with h | h
  · unfold lamE
    refine AEMeasurable.add ?_ ?_
    · exact Finset.aemeasurable_fun_sum _ fun i _ => (aem_d S hko hu h i).log.const_mul _
    · refine Finset.aemeasurable_fun_sum _ fun i _ => Finset.aemeasurable_fun_sum _ fun j _ => ?_
      by_cases hij : i < j
      · simp only [hij, ite_true]
        exact ((aem_ratio S hko hu h i j).const_sub 1).log.const_mul _
      · simp only [hij, ite_false]; exact aemeasurable_const
  · simp only [lamE_empty]; exact aemeasurable_const

end IGBlueprint.Lib.N7_2Fin

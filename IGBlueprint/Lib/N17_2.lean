import IGBlueprint.Curves
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality

set_option autoImplicit false
noncomputable section

open Set

namespace IGBlueprint.Lib

open IGBlueprint

/-- The spherical distance is nonnegative. -/
theorem sdist_nonneg (x y : Sph) : 0 ≤ sdist x y := by
  induction x using OnePoint.rec <;> induction y using OnePoint.rec <;>
    simp only [sdist, OnePoint.elim_infty, OnePoint.elim_some] <;>
    exact mul_nonneg (by norm_num) (Real.arcsin_nonneg.mpr (by positivity))

/-- A single increasing matching with uniform spherical error at most `ε`
bounds the matching cost by `ε`. -/
theorem matchCost_le (f g : RawCurve) (e : unitInterval ≃o unitInterval) (ε : ℝ)
    (h : ∀ u, sdist (f u) (g (e u)) ≤ ε) : matchCost f g ≤ ε := by
  have hle : sSup (range fun u => sdist (f u) (g (e u))) ≤ ε :=
    csSup_le ⟨_, 0, rfl⟩ (by rintro _ ⟨u, rfl⟩; exact h u)
  unfold matchCost
  refine le_trans (csInf_le ⟨0, ?_⟩ ⟨e, rfl⟩) hle
  rintro r ⟨e', rfl⟩
  exact Real.sSup_nonneg (by rintro _ ⟨u, rfl⟩; exact sdist_nonneg _ _)

/-- Points of `[0,1]` at mutual distance at least `δ > 0` form a finite set. -/
theorem finite_of_separated (S : Set ℝ) (δ : ℝ) (hδ : 0 < δ) (hS : S ⊆ Icc 0 1)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ |x - y|) : S.Finite := by
  refine Set.Finite.of_finite_image (f := fun x => ⌊x / δ⌋₊)
    ((Set.finite_Iic ⌊1 / δ⌋₊).subset ?_) ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact Nat.floor_mono (div_le_div_of_nonneg_right (hS hx).2 hδ.le)
  · intro x hx y hy hxy
    have hxy' : ⌊x / δ⌋₊ = ⌊y / δ⌋₊ := hxy
    by_contra hne
    have h1 := hsep x hx y hy hne
    have hx0 : 0 ≤ x / δ := div_nonneg (hS hx).1 hδ.le
    have hy0 : 0 ≤ y / δ := div_nonneg (hS hy).1 hδ.le
    have a1 := Nat.floor_le hx0
    have a2 := Nat.lt_floor_add_one (x / δ)
    have b1 := Nat.floor_le hy0
    have b2 := Nat.lt_floor_add_one (y / δ)
    rw [hxy'] at a1 a2
    have h2 : |x / δ - y / δ| < 1 := abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
    rw [← sub_div, abs_div, abs_of_pos hδ, div_lt_one hδ] at h2
    linarith

/-! ### The matching cost is a pseudometric; `fd` is a metric on curves. -/

/-- Stereographic image on the unit sphere of `ℝ³`. -/
noncomputable def sphereVec (x : Sph) : EuclideanSpace ℝ (Fin 3) :=
  x.elim (WithLp.toLp 2 ![0, 0, 1]) fun z =>
    WithLp.toLp 2 ![2 * z.re / (1 + ‖z‖ ^ 2), 2 * z.im / (1 + ‖z‖ ^ 2), (‖z‖ ^ 2 - 1) / (1 + ‖z‖ ^ 2)]

/-- The argument of `arcsin` in `sdist`. -/
noncomputable def chordHalf (x y : Sph) : ℝ :=
  let g := fun z : ℂ => Real.sqrt (1 + ‖z‖ ^ 2)
  x.elim (y.elim 0 (fun w => 1 / g w)) (fun z => y.elim (1 / g z) (fun w => ‖z - w‖ / (g z * g w)))

theorem sdist_eq (x y : Sph) : sdist x y = 2 * Real.arcsin (chordHalf x y) := rfl

theorem inner_sphereVec (x y : Sph) :
    inner ℝ (sphereVec x) (sphereVec y) = 1 - 2 * chordHalf x y ^ 2 := by
  induction x using OnePoint.rec <;> induction y using OnePoint.rec
  · simp only [sphereVec, chordHalf, OnePoint.elim_infty]
    rw [PiLp.inner_apply]
    simp [Fin.sum_univ_three]
  · rename_i w
    have hb : 0 < 1 + ‖w‖ ^ 2 := by positivity
    simp [sphereVec, chordHalf, PiLp.inner_apply, Fin.sum_univ_three, div_pow,
      Real.sq_sqrt hb.le]
    field_simp
    ring
  · rename_i z
    have ha : 0 < 1 + ‖z‖ ^ 2 := by positivity
    simp [sphereVec, chordHalf, PiLp.inner_apply, Fin.sum_univ_three, div_pow,
      Real.sq_sqrt ha.le]
    field_simp
    ring
  · rename_i z w
    have ha : 0 < 1 + ‖z‖ ^ 2 := by positivity
    have hb : 0 < 1 + ‖w‖ ^ 2 := by positivity
    simp [sphereVec, chordHalf, PiLp.inner_apply, Fin.sum_univ_three, div_pow, mul_pow,
      Real.sq_sqrt ha.le, Real.sq_sqrt hb.le]
    rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply,
      Complex.normSq_apply, Complex.normSq_apply]
    simp
    field_simp
    ring
theorem chordHalf_nonneg (x y : Sph) : 0 ≤ chordHalf x y := by
  induction x using OnePoint.rec <;> induction y using OnePoint.rec <;>
    simp only [chordHalf, OnePoint.elim_infty, OnePoint.elim_some] <;> positivity

theorem chordHalf_self (x : Sph) : chordHalf x x = 0 := by
  induction x using OnePoint.rec <;> simp [chordHalf]

theorem norm_sphereVec (x : Sph) : ‖sphereVec x‖ = 1 := by
  have h := inner_sphereVec x x
  rw [chordHalf_self, real_inner_self_eq_norm_sq] at h
  have h2 : ‖sphereVec x‖ ^ 2 = 1 ^ 2 := by rw [h]; ring
  exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).mp h2

theorem chordHalf_le_one (x y : Sph) : chordHalf x y ≤ 1 := by
  have h := inner_sphereVec x y
  have h1 := abs_real_inner_le_norm (sphereVec x) (sphereVec y)
  rw [norm_sphereVec, norm_sphereVec, h, mul_one] at h1
  have h3 := (abs_le.mp h1).1
  have h0 := chordHalf_nonneg x y
  nlinarith

theorem arccos_one_sub_two_sq {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    Real.arccos (1 - 2 * s ^ 2) = 2 * Real.arcsin s := by
  have hs : Real.sin (Real.arcsin s) = s := Real.sin_arcsin (by linarith) h1
  have hc : Real.cos (2 * Real.arcsin s) = 1 - 2 * s ^ 2 := by
    rw [Real.cos_two_mul, Real.cos_sq', hs]; ring
  rw [← hc, Real.arccos_cos]
  · have := Real.arcsin_nonneg.mpr h0; linarith
  · have := Real.arcsin_le_pi_div_two s; linarith

/-- The spherical distance is the angle between stereographic images. -/
theorem sdist_eq_angle (x y : Sph) :
    sdist x y = InnerProductGeometry.angle (sphereVec x) (sphereVec y) := by
  rw [InnerProductGeometry.angle, norm_sphereVec, norm_sphereVec, mul_one, div_one,
    inner_sphereVec, arccos_one_sub_two_sq (chordHalf_nonneg x y) (chordHalf_le_one x y)]
  rfl

theorem sdist_comm (x y : Sph) : sdist x y = sdist y x := by
  rw [sdist_eq_angle, sdist_eq_angle, InnerProductGeometry.angle_comm]

theorem sdist_self (x : Sph) : sdist x x = 0 := by
  rw [sdist_eq, chordHalf_self, Real.arcsin_zero, mul_zero]

theorem sdist_triangle (x y z : Sph) : sdist x z ≤ sdist x y + sdist y z := by
  simp only [sdist_eq_angle]
  exact InnerProductGeometry.angle_le_angle_add_angle _ _ _

theorem sdist_le_pi (x y : Sph) : sdist x y ≤ Real.pi := by
  rw [sdist_eq_angle]; exact InnerProductGeometry.angle_le_pi _ _

/-- The cost of one increasing matching. -/
noncomputable def costOf (f g : RawCurve) (e : unitInterval ≃o unitInterval) : ℝ :=
  sSup (range fun u => sdist (f u) (g (e u)))

theorem bddAbove_cost (f g : RawCurve) (e : unitInterval ≃o unitInterval) :
    BddAbove (range fun u => sdist (f u) (g (e u))) :=
  ⟨Real.pi, by rintro _ ⟨u, rfl⟩; exact sdist_le_pi _ _⟩

theorem le_costOf (f g : RawCurve) (e : unitInterval ≃o unitInterval) (u : unitInterval) :
    sdist (f u) (g (e u)) ≤ costOf f g e :=
  le_csSup (bddAbove_cost f g e) ⟨u, rfl⟩

theorem costOf_nonneg (f g : RawCurve) (e : unitInterval ≃o unitInterval) : 0 ≤ costOf f g e :=
  le_trans (sdist_nonneg _ _) (le_costOf f g e 0)

theorem matchCost_eq (f g : RawCurve) : matchCost f g = sInf (range (costOf f g)) := by
  unfold matchCost
  congr 1
  ext r
  exact ⟨fun ⟨e, he⟩ => ⟨e, he.symm⟩, fun ⟨e, he⟩ => ⟨e, he.symm⟩⟩

theorem matchCost_le_costOf (f g : RawCurve) (e : unitInterval ≃o unitInterval) :
    matchCost f g ≤ costOf f g e := by
  rw [matchCost_eq]
  exact csInf_le ⟨0, by rintro _ ⟨e', rfl⟩; exact costOf_nonneg f g e'⟩ ⟨e, rfl⟩

theorem matchCost_nonneg' (f g : RawCurve) : 0 ≤ matchCost f g := by
  rw [matchCost_eq]
  exact le_csInf ⟨_, OrderIso.refl _, rfl⟩ (by rintro _ ⟨e', rfl⟩; exact costOf_nonneg f g e')

theorem exists_costOf_lt (f g : RawCurve) {ε : ℝ} (hε : 0 < ε) :
    ∃ e, costOf f g e < matchCost f g + ε := by
  have h : sInf (range (costOf f g)) < matchCost f g + ε := by
    rw [← matchCost_eq]; linarith
  obtain ⟨_, ⟨e, rfl⟩, he⟩ := exists_lt_of_csInf_lt (range_nonempty _) h
  exact ⟨e, he⟩

theorem matchCost_self (f : RawCurve) : matchCost f f = 0 := by
  refine le_antisymm ?_ (matchCost_nonneg' f f)
  refine le_trans (matchCost_le_costOf f f (OrderIso.refl _)) (csSup_le (range_nonempty _) ?_)
  rintro _ ⟨u, rfl⟩
  simp [sdist_self]

theorem costOf_symm (f g : RawCurve) (e : unitInterval ≃o unitInterval) :
    costOf g f e.symm = costOf f g e := by
  unfold costOf
  congr 1
  have : (fun u => sdist (g u) (f (e.symm u))) = (fun v => sdist (f v) (g (e v))) ∘ e.symm := by
    funext u; simp [sdist_comm]
  rw [this, e.symm.surjective.range_comp]

theorem matchCost_comm (f g : RawCurve) : matchCost f g = matchCost g f := by
  have key : ∀ f g : RawCurve, matchCost g f ≤ matchCost f g := by
    intro f g
    rw [matchCost_eq f g]
    refine le_csInf (range_nonempty _) ?_
    rintro _ ⟨e, rfl⟩
    rw [← costOf_symm]
    exact matchCost_le_costOf g f e.symm
  exact le_antisymm (key g f) (key f g)

theorem costOf_trans (f g h : RawCurve) (e₁ e₂ : unitInterval ≃o unitInterval) :
    costOf f h (e₁.trans e₂) ≤ costOf f g e₁ + costOf g h e₂ := by
  refine csSup_le (range_nonempty _) ?_
  rintro _ ⟨u, rfl⟩
  have h1 := le_costOf f g e₁ u
  have h2 := le_costOf g h e₂ (e₁ u)
  have h3 := sdist_triangle (f u) (g (e₁ u)) (h (e₂ (e₁ u)))
  simp only [OrderIso.trans_apply]
  linarith

theorem matchCost_triangle (f g h : RawCurve) :
    matchCost f h ≤ matchCost f g + matchCost g h := by
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨e₁, h1⟩ := exists_costOf_lt f g (half_pos hε)
  obtain ⟨e₂, h2⟩ := exists_costOf_lt g h (half_pos hε)
  have := costOf_trans f g h e₁ e₂
  have := matchCost_le_costOf f h (e₁.trans e₂)
  linarith

/-- Equal curves have representatives at matching cost zero. -/
theorem matchCost_eq_zero_of_ofRaw_eq {f g : RawCurve} (h : Curve.ofRaw f = Curve.ofRaw g) :
    matchCost f g = 0 := by
  have := Quot.eqvGen_exact h
  clear h
  induction this with
  | rel _ _ h => exact h
  | refl => exact matchCost_self _
  | symm _ _ _ ih => rw [matchCost_comm]; exact ih
  | trans a b c _ _ ih₁ ih₂ =>
    exact le_antisymm (by linarith [matchCost_triangle a b c]) (matchCost_nonneg' a c)

theorem ofRaw_out (a : Curve) : Curve.ofRaw (Quot.out a) = a := Quot.out_eq a

/-- `fd` is computed by any representatives. -/
theorem fd_ofRaw (f g : RawCurve) : Curve.fd (Curve.ofRaw f) (Curve.ofRaw g) = matchCost f g := by
  unfold Curve.fd
  set F := Quot.out (Curve.ofRaw f)
  set G := Quot.out (Curve.ofRaw g)
  have hf : matchCost F f = 0 := matchCost_eq_zero_of_ofRaw_eq (ofRaw_out (Curve.ofRaw f))
  have hg : matchCost G g = 0 := matchCost_eq_zero_of_ofRaw_eq (ofRaw_out (Curve.ofRaw g))
  have hf' : matchCost f F = 0 := by rw [matchCost_comm]; exact hf
  have hg' : matchCost g G = 0 := by rw [matchCost_comm]; exact hg
  have a1 := matchCost_triangle F f G
  have a2 := matchCost_triangle f g G
  have a3 := matchCost_triangle f F g
  have a4 := matchCost_triangle F G g
  linarith

theorem fd_nonneg (a b : Curve) : 0 ≤ a.fd b := matchCost_nonneg' _ _

theorem fd_self (a : Curve) : a.fd a = 0 := matchCost_self _

theorem fd_comm (a b : Curve) : a.fd b = b.fd a := matchCost_comm _ _

theorem fd_triangle (a b c : Curve) : a.fd c ≤ a.fd b + b.fd c :=
  matchCost_triangle _ _ _

theorem eq_of_fd_eq_zero {a b : Curve} (h : a.fd b = 0) : a = b := by
  rw [← ofRaw_out a, ← ofRaw_out b]
  exact Quot.sound h

end IGBlueprint.Lib

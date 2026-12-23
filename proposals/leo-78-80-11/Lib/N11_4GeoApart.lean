import IGBlueprint.Lib.S2_N11_4Models
import IGBlueprint.Lib.N17_2Rev
import IGBlueprint.Lib.N9_3_RemoveZero
import IGBlueprint.S10TestData

/-!
# Node 11.4: sets which hug two far curves are apart

`Far μ h R c d`: in the zoom at the level `h` the two curves are `μ`-separated in the band `R`, as in
the band tests.  `Hugs ρ Λ f h c S`: each point of `S`, moved into the frame `f`, has its level within
`Λ` of `h` and is within the relative distance `ρ` of a point of `c`.  Sets which hug two far curves of
the closed half-plane are disjoint, and curves which hug them are separated by `ρ / 2`.

The file replaces a module of the other group which was not handed over (`N11_4ApartGeom`); the names
of the notions are those which its drafts use.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N11_4GeoA
open IGBlueprint IGBlueprint.Lib.N11_4

/-! ### Dilations -/

theorem dil_cont (t : ℝ) : Continuous (dilation (Real.exp t)) :=
  N17_2Rev.continuous_dilation (Real.exp_pos _)

theorem dil_pt (a : ℝ) (z : ℂ) : dilation a (pt z) = pt ((a : ℂ) * z) := rfl

theorem dil_pole (a : ℝ) : dilation a pole = pole := rfl

theorem dil_exp (s t : ℝ) (p : Sph) :
    dilation (Real.exp s) (dilation (Real.exp t) p) = dilation (Real.exp (s + t)) p := by
  induction p using OnePoint.rec with
  | infty => rfl
  | coe z =>
    change pt ((Real.exp s : ℂ) * ((Real.exp t : ℂ) * z)) = pt ((Real.exp (s + t) : ℂ) * z)
    rw [Real.exp_add, Complex.ofReal_mul, mul_assoc]

theorem dil_zero_exp (p : Sph) : dilation (Real.exp 0) p = p := by
  rw [Real.exp_zero]
  induction p using OnePoint.rec with
  | infty => rfl
  | coe z =>
    change pt (((1 : ℝ) : ℂ) * z) = pt z
    rw [Complex.ofReal_one, one_mul]

theorem dil_cancel (t : ℝ) (p : Sph) :
    dilation (Real.exp (-t)) (dilation (Real.exp t) p) = p := by
  rw [dil_exp, neg_add_cancel, dil_zero_exp]

theorem dil_cancel' (t : ℝ) (p : Sph) :
    dilation (Real.exp t) (dilation (Real.exp (-t)) p) = p := by
  rw [dil_exp, add_neg_cancel, dil_zero_exp]

theorem dil_inj (t : ℝ) : Function.Injective (dilation (Real.exp t)) := fun p q h => by
  rw [← dil_cancel t p, h, dil_cancel]

theorem dil_exp_image (s t : ℝ) (S : Set Sph) :
    dilation (Real.exp s) '' (dilation (Real.exp t) '' S) = dilation (Real.exp (s + t)) '' S := by
  rw [image_image]
  exact image_congr fun p _ => dil_exp s t p

theorem dil_closure (t : ℝ) (S : Set Sph) :
    closure (dilation (Real.exp t) '' S) = dilation (Real.exp t) '' closure S :=
  (image_closure_of_isCompact isClosed_closure.isCompact (dil_cont t).continuousOn).symm

theorem pt_ne_pole (z : ℂ) : pt z ≠ pole := OnePoint.coe_ne_infty z

theorem exists_pt {p : Sph} (h : p ≠ pole) : ∃ z : ℂ, p = pt z := by
  induction p using OnePoint.rec with
  | infty => exact absurd rfl h
  | coe z => exact ⟨z, rfl⟩

theorem log_dil {t : ℝ} {z : ℂ} (hz : z ≠ 0) :
    Real.log ‖(Real.exp t : ℂ) * z‖ = t + Real.log ‖z‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos t).le,
    Real.log_mul (Real.exp_pos t).ne' (norm_ne_zero_iff.2 hz), Real.log_exp]

theorem dil_ne {t : ℝ} {z : ℂ} (hz : z ≠ 0) : (Real.exp t : ℂ) * z ≠ 0 :=
  mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_pos t).ne') hz

theorem trace_dil (t : ℝ) (c : Curve) :
    (c.map (dilation (Real.exp t))).trace = dilation (Real.exp t) '' c.trace :=
  Lib.N30_2Trace.trace_map c (dil_cont t)

theorem trace_moved (h : ℝ) (c : Curve) :
    (moveHeight h c).trace = dilation (Real.exp (-h)) '' c.trace := trace_dil (-h) c

theorem dil_half {t : ℝ} {p : Sph} (hp : p ∈ closure half) :
    dilation (Real.exp t) p ∈ closure half := by
  have h : MapsTo (dilation (Real.exp t)) half half := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨(Real.exp t : ℂ) * z, ?_, rfl⟩
    change 0 < z.im at hz
    change 0 < ((Real.exp t : ℂ) * z).im
    rw [Complex.im_ofReal_mul]
    exact mul_pos (Real.exp_pos t) hz
  exact h.closure (dil_cont t) hp

/-! ### The two notions -/

/-- In the zoom at the level `h` the curves are `μ`-separated in the band `R`. -/
def Far (μ h R : ℝ) (c d : Curve) : Prop :=
  separation (inBand R (moveHeight h c)) (inBand R (moveHeight h d)) μ

theorem Far.symm {μ h R : ℝ} {c d : Curve} (H : Far μ h R c d) : Far μ h R d c :=
  fun x hx y hy => by rw [norm_sub_rev]; exact H y hy x hx

/-- Each point of `S`, moved into the frame `f`, is close to a point of `c` at a level near `h`. -/
def Hugs (ρ Λ f h : ℝ) (c : Curve) (S : Set Sph) : Prop :=
  ∀ z ∈ S, ∃ w w' : ℂ, dilation (Real.exp f) z = pt w ∧ w ≠ 0 ∧ |Real.log ‖w‖ - h| ≤ Λ ∧
    pt w' ∈ c.trace ∧ ‖w' - w‖ ≤ ρ * ‖w‖

theorem Hugs.mono {ρ Λ f h : ℝ} {c : Curve} {S S' : Set Sph} (H : Hugs ρ Λ f h c S)
    (hS : S' ⊆ S) : Hugs ρ Λ f h c S' := fun z hz => H z (hS hz)

theorem Hugs.frame {ρ Λ f h : ℝ} {c : Curve} {S : Set Sph} (H : Hugs ρ Λ f h c S) (f' t : ℝ)
    (e : f' + t = f) : Hugs ρ Λ f' h c (dilation (Real.exp t) '' S) := by
  rintro _ ⟨z, hz, rfl⟩
  rw [dil_exp, e]
  exact H z hz

theorem Hugs.closure {ρ Λ f h : ℝ} {c : Curve} {S : Set Sph} (H : Hugs ρ Λ f h c S) :
    Hugs ρ Λ f h c (closure S) := by
  -- the pairs `(w, w')` form a compact set
  let r := Real.exp (h - Λ)
  let s := Real.exp (h + Λ)
  let Q : Set (ℂ × ℂ) := {q | r ≤ ‖q.1‖ ∧ ‖q.1‖ ≤ s ∧ pt q.2 ∈ c.trace ∧ ‖q.2 - q.1‖ ≤ ρ * ‖q.1‖}
  have hr : 0 < r := Real.exp_pos _
  have hpt : Continuous pt := OnePoint.continuous_coe
  have hcl : IsClosed c.trace := by
    exact (isCompact_Icc.image_of_continuousOn (N11_3Fin.run_cont c)).isClosed
  have hQ : IsClosed Q := by
    refine (isClosed_le continuous_const continuous_fst.norm).inter
      ((isClosed_le continuous_fst.norm continuous_const).inter
        ((hcl.preimage (hpt.comp continuous_snd)).inter
          (isClosed_le (continuous_snd.sub continuous_fst).norm
            (continuous_const.mul continuous_fst.norm))))
  have hQb : Q ⊆ Metric.closedBall (0 : ℂ) s ×ˢ Metric.closedBall (0 : ℂ) (|ρ| * s + s) := by
    rintro ⟨w, w'⟩ ⟨-, h2, -, h4⟩
    refine ⟨mem_closedBall_zero_iff.2 h2, mem_closedBall_zero_iff.2 ?_⟩
    change ‖w'‖ ≤ _
    change ‖w‖ ≤ s at h2
    change ‖w' - w‖ ≤ ρ * ‖w‖ at h4
    have h5 : ‖w'‖ ≤ ‖w' - w‖ + ‖w‖ := by simpa using norm_add_le (w' - w) w
    have h6 : ρ * ‖w‖ ≤ |ρ| * s := (mul_le_mul_of_nonneg_right (le_abs_self ρ) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left h2 (abs_nonneg ρ))
    linarith
  have hQc : IsCompact Q := ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).of_isClosed_subset
    hQ hQb
  have hI : IsClosed ((fun q : ℂ × ℂ => pt q.1) '' Q) :=
    (hQc.image (hpt.comp continuous_fst)).isClosed
  have hsub : S ⊆ dilation (Real.exp f) ⁻¹' ((fun q : ℂ × ℂ => pt q.1) '' Q) := by
    intro z hz
    obtain ⟨w, w', h1, h2, h3, h4, h5⟩ := H z hz
    have hw : 0 < ‖w‖ := norm_pos_iff.2 h2
    obtain ⟨h6, h7⟩ := abs_le.1 h3
    refine ⟨(w, w'), ⟨?_, ?_, h4, h5⟩, h1.symm⟩
    · exact (Real.le_log_iff_exp_le hw).1 (by linarith)
    · exact (Real.log_le_iff_le_exp hw).1 (by linarith)
  intro z hz
  obtain ⟨⟨w, w'⟩, ⟨h1, h2, h3, h4⟩, h5⟩ := closure_minimal hsub (hI.preimage (dil_cont f)) hz
  have hw : 0 < ‖w‖ := hr.trans_le h1
  refine ⟨w, w', h5.symm, norm_pos_iff.1 hw, abs_le.2 ⟨?_, ?_⟩, h3, h4⟩
  · linarith [(Real.le_log_iff_exp_le hw).2 h1]
  · linarith [(Real.log_le_iff_le_exp hw).2 h2]

/-- Two far curves of the closed half-plane, and the constants for the sets which hug them. -/
structure Setting (ρ Λ h R μ : ℝ) (c d : Curve) : Prop where
  nonneg : 0 ≤ ρ
  small : ρ ≤ 1 / 16
  margin : ρ ≤ μ / 16
  pos : 0 < μ
  far : Far μ h R c d
  left : c.trace ⊆ closure half
  right : d.trace ⊆ closure half

/-! ### The logarithms of two close points -/

theorem log_close {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) (hxi : 0 ≤ x.im) (hyi : 0 ≤ y.im) {s : ℝ}
    (hs : s ≤ 1 / 4) (h : ‖y - x‖ ≤ s * ‖x‖) : ‖Complex.log y - Complex.log x‖ ≤ 2 * s := by
  have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hs0 : 0 ≤ s := by
    by_contra hc
    have := mul_neg_of_neg_of_pos (not_le.1 hc) hx0
    linarith [norm_nonneg (y - x)]
  set ε : ℂ := (y - x) / x with hε
  have hε1 : ‖ε‖ ≤ s := by
    rw [hε, norm_div]
    exact (div_le_iff₀ hx0).2 h
  have hε2 : ‖ε‖ < 1 := by linarith
  have hyx : y = x * (1 + ε) := by rw [hε]; field_simp; ring
  have h1 : 1 + ε ≠ 0 := fun h0 => hy (by rw [hyx, h0, mul_zero])
  have hb : ‖Complex.log (1 + ε)‖ ≤ 2 * s := by
    have h2 := Complex.norm_log_one_add_le hε2
    have h3 : (1 - ‖ε‖)⁻¹ ≤ 4 / 3 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]
      norm_num
      linarith
    have h4 : ‖ε‖ ^ 2 * (1 - ‖ε‖)⁻¹ / 2 ≤ ‖ε‖ * 1 := by
      have h5 : ‖ε‖ ^ 2 * (1 - ‖ε‖)⁻¹ ≤ ‖ε‖ ^ 2 * (4 / 3) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
      nlinarith [norm_nonneg ε]
    linarith
  have hexp : Complex.exp (Complex.log y) = Complex.exp (Complex.log x + Complex.log (1 + ε)) := by
    rw [Complex.exp_add, Complex.exp_log hx, Complex.exp_log h1, Complex.exp_log hy, hyx]
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 hexp
  have him := congrArg Complex.im hn
  have hn0 : n = 0 := by
    have e1 : (Complex.log y).im = (Complex.log x).im + (Complex.log (1 + ε)).im + n * (2 * π) := by
      rw [him]; simp
    have b1 : |(Complex.log (1 + ε)).im| ≤ 1 / 2 := (Complex.abs_im_le_norm _).trans (by linarith)
    have b2 := abs_le.1 b1
    have c1 : 0 ≤ (Complex.log y).im := by rw [Complex.log_im]; exact Complex.arg_nonneg_iff.2 hyi
    have c2 : 0 ≤ (Complex.log x).im := by rw [Complex.log_im]; exact Complex.arg_nonneg_iff.2 hxi
    have c3 : (Complex.log y).im ≤ π := by rw [Complex.log_im]; exact Complex.arg_le_pi _
    have c4 : (Complex.log x).im ≤ π := by rw [Complex.log_im]; exact Complex.arg_le_pi _
    have hpi := Real.pi_gt_three
    by_contra hne
    rcases lt_or_gt_of_ne hne with hl | hl
    · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hl
      nlinarith
    · have : (1 : ℝ) ≤ n := by exact_mod_cast hl
      nlinarith
  rw [hn, hn0]
  simpa using hb

/-- A point of a curve of the closed half-plane read in the strip of the zoom. -/
theorem mem_band {R h : ℝ} {c : Curve} {w : ℂ} (hc : c.trace ⊆ closure half) (hw : pt w ∈ c.trace)
    (h0 : w ≠ 0) (hR : |Real.log ‖w‖ - h| ≤ R) :
    Complex.log w - (h : ℂ) ∈ inBand R (moveHeight h c) := by
  have him : 0 ≤ w.im := _root_.IGBlueprint.Lib.N9_3.im_nonneg_of_mem_closure_half (hc hw)
  have e1 : (Complex.log w - (h : ℂ)).im = w.arg := by simp [Complex.log_im]
  have e2 : (Complex.log w - (h : ℂ)).re = Real.log ‖w‖ - h := by simp [Complex.log_re]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rw [e1]; exact Complex.arg_nonneg_iff.2 him
  · rw [e1]; exact Complex.arg_le_pi _
  · change pt (Complex.exp (Complex.log w - (h : ℂ))) ∈ (moveHeight h c).trace
    rw [trace_moved]
    refine ⟨pt w, hw, ?_⟩
    rw [dil_pt, sub_eq_neg_add, Complex.exp_add, Complex.exp_log h0]
    norm_num
  · change |(Complex.log w - (h : ℂ)).re| ≤ R
    rw [e2]; exact hR

section
variable {ρ Λ h R μ : ℝ} {c d : Curve}

/-- Two points which are close and close to two far curves do not exist. -/
theorem Setting.key (K : Setting ρ Λ h R μ c d) {h1 h2 : ℝ} (r1 : |h1 - h| + Λ + 1 ≤ R)
    (r2 : |h2 - h| + Λ + 1 ≤ R) {w w' v v' : ℂ} (hw : w ≠ 0) (hv : v ≠ 0)
    (lw : |Real.log ‖w‖ - h1| ≤ Λ) (lv : |Real.log ‖v‖ - h2| ≤ Λ) (tw : pt w' ∈ c.trace)
    (tv : pt v' ∈ d.trace) (nw : ‖w' - w‖ ≤ ρ * ‖w‖) (nv : ‖v' - v‖ ≤ ρ * ‖v‖)
    (hvw : ‖v - w‖ ≤ ρ * ‖w‖) : False := by
  have hρ := K.nonneg
  have hρ1 := K.small
  have w0 : 0 < ‖w‖ := norm_pos_iff.2 hw
  have v0 : 0 < ‖v‖ := norm_pos_iff.2 hv
  -- the two points of the curves are not zero and their logarithms are close to those of `w`, `v`
  have aux : ∀ {x x' : ℂ}, 0 < ‖x‖ → ‖x' - x‖ ≤ ρ * ‖x‖ →
      15 / 16 * ‖x‖ ≤ ‖x'‖ ∧ |Real.log ‖x'‖ - Real.log ‖x‖| ≤ 1 := by
    intro x x' hx hxx
    have h3 : ρ * ‖x‖ ≤ 1 / 16 * ‖x‖ := mul_le_mul_of_nonneg_right hρ1 hx.le
    have h4 : ‖x‖ ≤ ‖x'‖ + ‖x' - x‖ := by
      have := norm_sub_le x' (x' - x); rwa [sub_sub_cancel] at this
    have h5 : ‖x'‖ ≤ ‖x' - x‖ + ‖x‖ := by simpa using norm_add_le (x' - x) x
    have lo : 15 / 16 * ‖x‖ ≤ ‖x'‖ := by linarith
    have x'0 : 0 < ‖x'‖ := by linarith
    refine ⟨lo, abs_le.2 ⟨?_, ?_⟩⟩
    · have a := Real.log_le_sub_one_of_pos (div_pos hx x'0)
      rw [Real.log_div hx.ne' x'0.ne'] at a
      have : ‖x‖ / ‖x'‖ ≤ 2 := (div_le_iff₀ x'0).2 (by linarith)
      linarith
    · have a := Real.log_le_sub_one_of_pos (div_pos x'0 hx)
      rw [Real.log_div x'0.ne' hx.ne'] at a
      have : ‖x'‖ / ‖x‖ ≤ 2 := (div_le_iff₀ hx).2 (by linarith)
      linarith
  obtain ⟨w1, w2⟩ := aux w0 nw
  obtain ⟨v1, v2⟩ := aux v0 nv
  have w'0 : w' ≠ 0 := norm_pos_iff.1 (by linarith)
  have v'0 : v' ≠ 0 := norm_pos_iff.1 (by linarith)
  have b1 : |Real.log ‖w'‖ - h| ≤ R := by
    rw [abs_le] at *
    have := abs_le.1 (le_refl |h1 - h|)
    constructor <;> linarith [this.1, this.2, lw.1, lw.2, w2.1, w2.2]
  have b2 : |Real.log ‖v'‖ - h| ≤ R := by
    rw [abs_le] at *
    have := abs_le.1 (le_refl |h2 - h|)
    constructor <;> linarith [this.1, this.2, lv.1, lv.2, v2.1, v2.2]
  have m1 := mem_band K.left tw w'0 b1
  have m2 := mem_band K.right tv v'0 b2
  have hf := K.far _ m1 _ m2
  have i1 : 0 ≤ w'.im := _root_.IGBlueprint.Lib.N9_3.im_nonneg_of_mem_closure_half (K.left tw)
  have i2 : 0 ≤ v'.im := _root_.IGBlueprint.Lib.N9_3.im_nonneg_of_mem_closure_half (K.right tv)
  have hd : ‖v' - w'‖ ≤ 7 / 2 * ρ * ‖w'‖ := by
    have e1 : ‖v' - w'‖ ≤ ‖v' - v‖ + ‖v - w‖ + ‖w' - w‖ := by
      have a := norm_sub_le_norm_sub_add_norm_sub v' v w'
      have b := norm_sub_le_norm_sub_add_norm_sub v w w'
      rw [norm_sub_rev w w'] at b
      linarith
    have e2 : ‖v‖ ≤ ‖v - w‖ + ‖w‖ := by simpa using norm_add_le (v - w) w
    have e3 : ρ * ‖w‖ ≤ 1 / 16 * ‖w‖ := mul_le_mul_of_nonneg_right hρ1 w0.le
    have e4 : ρ * ‖v‖ ≤ ρ * (17 / 16 * ‖w‖) := mul_le_mul_of_nonneg_left (by linarith) hρ
    have e5 : ρ * (15 / 16 * ‖w‖) ≤ ρ * ‖w'‖ := mul_le_mul_of_nonneg_left w1 hρ
    nlinarith [mul_nonneg hρ w0.le]
  have hl := log_close w'0 v'0 i1 i2 (by linarith) hd
  have e : Complex.log w' - (h : ℂ) - (Complex.log v' - (h : ℂ)) = -(Complex.log v' - Complex.log w') := by
    ring
  rw [e, norm_neg] at hf
  have := K.margin
  have := K.pos
  linarith

/-- Sets which hug two far curves are disjoint. -/
theorem Setting.disjoint (K : Setting ρ Λ h R μ c d) {f h1 h2 : ℝ} {A B : Set Sph}
    (hA : Hugs ρ Λ f h1 c A) (hB : Hugs ρ Λ f h2 d B) (r1 : |h1 - h| + Λ + 1 ≤ R)
    (r2 : |h2 - h| + Λ + 1 ≤ R) : Disjoint A B := by
  rw [Set.disjoint_left]
  intro z hzA hzB
  obtain ⟨w, w', e1, w0, lw, tw, nw⟩ := hA z hzA
  obtain ⟨v, v', e2, v0, lv, tv, nv⟩ := hB z hzB
  obtain rfl : w = v := OnePoint.coe_injective (e1.symm.trans e2)
  refine K.key r1 r2 w0 v0 lw lv tw tv nw nv ?_
  rw [sub_self, norm_zero]
  exact mul_nonneg K.nonneg (norm_nonneg _)

/-- Curves which hug two far curves are separated in the strip. -/
theorem Setting.separation (K : Setting ρ Λ h R μ c d) {f h1 h2 r : ℝ} {x y : Curve}
    (hA : Hugs ρ Λ f h1 c x.trace) (hB : Hugs ρ Λ f h2 d y.trace) (r1 : |h1 - h| + Λ + 1 ≤ R)
    (r2 : |h2 - h| + Λ + 1 ≤ R) :
    IGBlueprint.separation (inBand r x) (inBand r y) (ρ / 2) := by
  rintro p ⟨⟨-, hp⟩, -⟩ q ⟨⟨-, hq⟩, -⟩
  by_contra hc
  have hlt := not_le.1 hc
  obtain ⟨w, w', e1, w0, lw, tw, nw⟩ := hA _ hp
  obtain ⟨v, v', e2, v0, lv, tv, nv⟩ := hB _ hq
  have e1' : (Real.exp f : ℂ) * Complex.exp p = w := OnePoint.coe_injective e1
  have e2' : (Real.exp f : ℂ) * Complex.exp q = v := OnePoint.coe_injective e2
  refine K.key r1 r2 w0 v0 lw lv tw tv nw nv ?_
  have hq : v - w = w * (Complex.exp (q - p) - 1) := by
    have hexp : Complex.exp q = Complex.exp p * Complex.exp (q - p) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [← e1', ← e2', hexp]; ring
  have hsm : ‖q - p‖ ≤ 1 := by
    rw [norm_sub_rev]; have := K.small; linarith
  have hb := Complex.norm_exp_sub_one_le hsm
  rw [hq, norm_mul, mul_comm ρ]
  refine mul_le_mul_of_nonneg_left (hb.trans ?_) (norm_nonneg _)
  rw [norm_sub_rev]
  linarith

theorem Setting.swap (K : Setting ρ Λ h R μ c d) : Setting ρ Λ h R μ d c :=
  ⟨K.nonneg, K.small, K.margin, K.pos, K.far.symm, K.right, K.left⟩
end

/-! ### What the band tests give -/

theorem moved_zero (c : Curve) : moveHeight 0 c = c := by
  have e : dilation (Real.exp (-0)) = id := funext fun q => by rw [neg_zero, dil_zero_exp]; rfl
  unfold moveHeight
  rw [e]
  exact IGBlueprint.Lib.N42_1Fin.ofFun_run c

theorem view_zoom (h b : ℝ) (V : Visible) :
    (Visible.map (moveHeight h) V).localView 0 b = V.localView h b := by
  simp only [Visible.localView, Visible.map, moved_zero]

theorem halfChord_moved {h : ℝ} {c : Curve} (hc : halfChord c) : halfChord (moveHeight h c) :=
  Lib.N6_5.halfChord_map_dilation hc (Real.exp_pos _)

theorem far_of_good {T : BandTests} {p : Profile} {e : End} {b L x : ℝ} {n : ℕ} {a : Fin n → ℝ}
    (hT : T.valid p e b L a) {u v l r : Curve} (hu : halfChord u) (hv : halfChord v)
    (hl : halfChord l) (hr : halfChord r) (hg : Labels.good T e x (u, (l, r), v)) :
    Far T.margin (e.sign * x) (b * L) u l ∧ Far T.margin (e.sign * x) (b * L) u r ∧
      Far T.margin (e.sign * x) (b * L) v l ∧ Far T.margin (e.sign * x) (b * L) v r ∧
      Far T.margin (e.sign * x) (b * L) l r := by
  obtain ⟨-, -, -, -, -, -, -, -, hreg⟩ := hT
  have hchords : ∀ c ∈ ({moveHeight (e.sign * x) u, moveHeight (e.sign * x) l,
      moveHeight (e.sign * x) r, moveHeight (e.sign * x) v} : Set Curve), halfChord c := by
    rintro c (rfl | rfl | rfl | rfl)
    exacts [halfChord_moved hu, halfChord_moved hl, halfChord_moved hr, halfChord_moved hv]
  have hg' := hreg (Visible.map (moveHeight (e.sign * x)) (u, (l, r), v)) hchords
    (by rw [view_zoom]; exact hg)
  obtain ⟨⟨h1, h2⟩, -⟩ := hg'
  have a1 := (h2 _ (Or.inl rfl)).1
  have a2 := (h2 _ (Or.inr rfl)).1
  exact ⟨fun y hy z hz => a1 y hy z (Or.inl hz), fun y hy z hz => a1 y hy z (Or.inr hz),
    fun y hy z hz => a2 y hy z (Or.inl hz), fun y hy z hz => a2 y hy z (Or.inr hz), h1⟩

/-- `S` stays in the levels `|·| < Λ`, each of its points within the relative distance `ρ` of `c`. -/
def NearTo (ρ Λ : ℝ) (S : Set Sph) (c : Curve) : Prop :=
  ∀ z ∈ S, z ≠ pt 0 ∧ z ≠ pole ∧ |level z| < Λ ∧
    ∃ z' ∈ c.trace, z' ≠ pt 0 ∧ z' ≠ pole ∧ ‖value z' - value z‖ < ρ * ‖value z‖

theorem hugs_of_near {ρ Λ g : ℝ} {S : Set Sph} {c : Curve} (H : NearTo ρ Λ S (moveHeight g c)) :
    Hugs ρ Λ g g c S := by
  intro z hz
  obtain ⟨h0, h1, h2, z', hz', h3, h4, h5⟩ := H z hz
  obtain ⟨w, rfl⟩ := exists_pt h1
  obtain ⟨w', rfl⟩ := exists_pt h4
  have w0 : w ≠ 0 := fun h => h0 (by rw [h])
  rw [trace_moved] at hz'
  obtain ⟨q, hq, hqz⟩ := hz'
  have hq' : q = pt ((Real.exp g : ℂ) * w') := by
    rw [← dil_pt, ← hqz, dil_cancel']
  refine ⟨(Real.exp g : ℂ) * w, (Real.exp g : ℂ) * w', rfl, dil_ne w0, ?_, hq' ▸ hq, ?_⟩
  · rw [log_dil w0, add_sub_cancel_left]
    exact h2.le
  · change ‖w' - w‖ < ρ * ‖w‖ at h5
    rw [← mul_sub, norm_mul, norm_mul]
    nlinarith [norm_nonneg ((Real.exp g : ℝ) : ℂ)]

end IGBlueprint.Lib.N11_4GeoA

import IGBlueprint.Lib.N7_3FinTurn
import IGBlueprint.Lib.N25_6FinCollar

/-!
# Node 7.3: the law of the turned field
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open InteractingSLE (IsGFFWithBoundaryData IsBoundedHarmonicExtension)
open scoped Classical Real

namespace IGBlueprint.Lib.N7_3Fin

open IGBlueprint
open IGBlueprint.Lib.N7_1F (J J_mem tendsto_J)

/-! ### The flipped wall -/

theorem flip_val' {v : Wall} (hv : v.valid) {r : ℝ} (hr : 0 < r) (hn : ∀ m ∈ v.steps, m.1 ≠ r⁻¹) :
    v.flip.val r = -v.val r⁻¹ := by
  have h0 : ∀ m ∈ v.steps, 0 < m.1 := ((valid_iff v).1 hv).2
  have htop : v.top = v.bottom + (v.steps.map fun m => m.2).sum := by
    show v.bottom + ∑ i, v.diff i = _
    congr 1
    rw [← List.sum_ofFn]
    congr 1
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    simp [Wall.diff]
  rw [N8_1Fin.flip_eq hv, val_eq, val_eq, htop]
  simp only [List.map_map]
  have h1 : (List.map ((fun m : ℝ × ℝ => if m.1 ≤ r then m.2 else 0) ∘ fun x => (x.1⁻¹, x.2))
      v.steps.reverse).sum = (v.steps.map fun m => m.2 - if m.1 ≤ r⁻¹ then m.2 else 0).sum := by
    rw [List.map_reverse, List.sum_reverse]
    congr 1
    refine List.map_congr_left fun m hm => ?_
    have hm0 := h0 m hm
    show (if m.1⁻¹ ≤ r then m.2 else 0) = _
    by_cases h2 : m.1 ≤ r⁻¹
    · have h3 : ¬ m.1⁻¹ ≤ r := by
        rw [not_le]
        have h4 : m.1 < r⁻¹ := lt_of_le_of_ne h2 (hn m hm)
        rwa [lt_inv_comm₀ hm0 hr] at h4
      rw [ite_eq_right h3, ite_eq_left h2, sub_self]
    · have h3 : m.1⁻¹ ≤ r := by
        rw [inv_le_comm₀ hm0 hr]
        exact (not_le.1 h2).le
      rw [ite_eq_left h3, ite_eq_right h2, sub_zero]
  rw [h1]
  have h2 : ∀ l : List (ℝ × ℝ), (l.map fun m => m.2 - if m.1 ≤ r⁻¹ then m.2 else 0).sum =
      (l.map fun m => m.2).sum - (l.map fun m => if m.1 ≤ r⁻¹ then m.2 else 0).sum := fun l => by
    induction l with
    | nil => simp
    | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  rw [h2]
  ring

/-! ### Constants -/

theorem lp_lam {k : ℝ} (hk : 0 < k) : chi k * π + 2 * lp k = 2 * lam k := by
  have hs : 0 < √k := Real.sqrt_pos.2 hk
  rw [N15_6.lp_eq hk, lam_eq]
  simp only [chi, QuantumZipper.chiC]
  field_simp
  nlinarith [Real.sq_sqrt hk.le]

theorem lp_avoid {k : ℝ} (hk : 0 < k) : 2 * lp k - chi k * π = 2 * (lam k * (1 + avoid k)) := by
  have hs : 0 < √k := Real.sqrt_pos.2 hk
  rw [N15_6.lp_eq hk, lam_eq]
  simp only [chi, QuantumZipper.chiC, avoid]
  field_simp
  nlinarith [Real.sq_sqrt hk.le]

/-! ### The boundary data of the turned field -/

/-- The angular addition of the turn. -/
def ang (k : ℝ) (s : Side) (z : ℂ) : ℝ := chi k * (2 * z.arg - π) + s.sign * 2 * lp k

theorem cont_ang (k : ℝ) (s : Side) : ContinuousOn (ang k s) QuantumZipper.H := by
  have h1 : ContinuousOn Complex.arg QuantumZipper.H := fun z hz =>
    (Complex.continuousAt_arg (Or.inr (ne_of_gt hz))).continuousWithinAt
  unfold ang
  fun_prop

theorem ang_lim (k : ℝ) (s : Side) {x : ℝ} (hx : x ≠ 0) :
    Tendsto (ang k s) (𝓝[QuantumZipper.H] (x : ℂ))
      (𝓝 (chi k * (2 * (if x < 0 then π else 0) - π) + s.sign * 2 * lp k)) := by
  have h1 : Tendsto Complex.arg (𝓝[QuantumZipper.H] (x : ℂ)) (𝓝 (if x < 0 then π else 0)) := by
    by_cases h : x < 0
    · rw [ite_eq_left h]
      refine (Complex.tendsto_arg_nhdsWithin_im_nonneg_of_re_neg_of_im_zero (z := (x : ℂ)) h
        (Complex.ofReal_im x)).mono_left (nhdsWithin_mono _ fun z hz => ?_)
      exact le_of_lt (show 0 < z.im from hz)
    · rw [ite_eq_right h]
      have h2 : 0 < x := lt_of_le_of_ne (not_lt.1 h) hx.symm
      have h3 := (Complex.continuousAt_arg (Complex.ofReal_mem_slitPlane.2 h2)).tendsto
      rw [Complex.arg_ofReal_of_nonneg h2.le] at h3
      exact h3.mono_left nhdsWithin_le_nhds
  unfold ang
  exact (((h1.const_mul 2).sub_const π).const_mul (chi k)).add_const _

/-- The data of the turned field. -/
def tdat (k : ℝ) (s : Side) (w : Word) (x : ℝ) : ℝ :=
  w.heights k (-x⁻¹) + (chi k * (2 * (if x < 0 then π else 0) - π) + s.sign * 2 * lp k)

theorem trn_ext (k : ℝ) (s : Side) (w : Word) :
    IsBoundedHarmonicExtension (tdat k s w) (insert 0 ((fun x : ℝ => -x⁻¹) ⁻¹' w.marks))
      fun z => w.mean k (J z) + ang k s z := by
  obtain ⟨hh, ⟨C, hC⟩, hlim⟩ := N7_1F.mean_spec k w
  have harg : InnerProductSpace.HarmonicOnNhd (ang k s) QuantumZipper.H := by
    intro z hz
    have h1 : InnerProductSpace.HarmonicAt Complex.arg z :=
      N25_6Fin.harmonicAt_arg (Or.inr (ne_of_gt hz))
    have h2 : InnerProductSpace.HarmonicAt (fun y : ℂ => (2 * chi k) • y.arg) z := h1.const_smul
    have h3 : InnerProductSpace.HarmonicAt (fun _ : ℂ => -(chi k * π) + s.sign * 2 * lp k) z :=
      InnerProductSpace.harmonicAt_const _
    have h4 := h2.add h3
    convert h4 using 1
    funext y
    show chi k * (2 * y.arg - π) + s.sign * 2 * lp k = (2 * chi k) * y.arg + _
    ring
  refine ⟨?_, ⟨C + (|chi k| * (3 * π) + |s.sign * 2 * lp k|), fun z hz => ?_⟩, fun x hx => ?_⟩
  · exact (LQGMetric.harmonicOnNhd_comp_holo QuantumZipper.isOpen_H QuantumZipper.isOpen_H hh
      N7_1F.differentiableOn_J N7_1F.mapsTo_J).add harg
  · refine (abs_add_le _ _).trans (add_le_add (hC _ (J_mem hz)) ?_)
    refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have h1 := abs_le.1 (Complex.abs_arg_le_pi z)
    rw [abs_le]
    constructor <;> linarith [Real.pi_pos]
  · rw [mem_insert_iff, not_or] at hx
    exact ((hlim _ hx.2).comp (tendsto_J hx.1)).add (ang_lim k s hx.1)

/-- **The data of the turned field are those of the flipped wall.** -/
theorem tdat_eq {k : ℝ} (hk : 0 < k) {s : Side} {v : Wall} (hv : v.valid) :
    ∃ S : Set ℝ, S.Finite ∧ ∀ x ∉ S,
      (passWord k s.opp v.flip).heights k x = tdat k s (passWord k s v) x := by
  refine ⟨insert 0 ({y | ∃ m ∈ v.flip.steps, m.1 = |y|} ∪
      (fun x : ℝ => x⁻¹) ⁻¹' {y | ∃ m ∈ v.steps, m.1 = |y|}),
    ((finite_steps _).union ((finite_steps v).preimage inv_injective.injOn)).insert 0,
    fun x hx => ?_⟩
  simp only [mem_insert_iff, mem_union, not_or] at hx
  obtain ⟨hx0, hx1, hx2⟩ := hx
  have hi0 : -x⁻¹ ≠ 0 := neg_ne_zero.2 (inv_ne_zero hx0)
  have habs : |-x⁻¹| = |x|⁻¹ := by rw [abs_neg, abs_inv]
  obtain ⟨h1, h2⟩ := passWord_heights (k := k) (s := s.opp) (N8_1Fin.flip_valid hv) hx0
    fun m hm e => hx1 ⟨m, hm, e⟩
  obtain ⟨h3, h4⟩ := passWord_heights (k := k) (s := s) hv hi0
    fun m hm e => hx2 ⟨m, hm, by rw [e, abs_neg]⟩
  have hfl : v.flip.val |x| = -v.val |x|⁻¹ :=
    flip_val' hv (abs_pos.2 hx0) fun m hm e => hx2 ⟨m, hm, by rw [e, ← abs_inv]⟩
  have hc1 := lp_lam hk
  have hc2 := lp_avoid hk
  unfold tdat
  rw [sign_opp] at h1 h2
  rcases lt_or_gt_of_ne (mul_ne_zero (sign_ne s) hx0) with hs | hs
  · have hs' : 0 < s.sign * -x⁻¹ := by
      have h5 : s.sign * -x⁻¹ = -(s.sign * x) * (x⁻¹) ^ 2 := by field_simp
      rw [h5]
      exact mul_pos (by linarith) (by positivity)
    rw [h1 (by linarith), h3 hs', hfl, habs]
    cases s
    · have hx3 : ¬ x < 0 := by simp only [Side.sign] at hs; linarith
      rw [ite_eq_right hx3]
      simp only [Side.sign]
      linarith
    · have hx3 : x < 0 := by simp only [Side.sign] at hs; linarith
      rw [ite_eq_left hx3]
      simp only [Side.sign]
      linarith
  · have hs' : s.sign * -x⁻¹ < 0 := by
      have h5 : s.sign * -x⁻¹ = -(s.sign * x * (x⁻¹) ^ 2) := by field_simp
      rw [h5]
      exact neg_lt_zero.2 (mul_pos hs (by positivity))
    rw [h2 (by linarith), h4 hs']
    cases s
    · have hx3 : x < 0 := by simp only [Side.sign] at hs; linarith
      rw [ite_eq_left hx3]
      simp only [Side.sign]
      linarith
    · have hx3 : ¬ x < 0 := by simp only [Side.sign] at hs; linarith
      rw [ite_eq_right hx3]
      simp only [Side.sign]
      linarith

/-- **The law of the turned field.** -/
theorem turn_law {k : ℝ} (hk : ordinary k) {s : Side} {v : Wall} (hv : v.valid) :
    (WK k (passWord k s v)).map (trn (ang k s)) = WK k (passWord k s.opp v.flip) := by
  rw [WK_eq hk (passWord_ordered hv), WK_eq hk (passWord_ordered (N8_1Fin.flip_valid hv))]
  have hp : IsProbabilityMeasure ((passWord k s v).field k) := N7_1F.isProb_word k _
  obtain ⟨T, hT, h1⟩ := tdat_eq (k := k) hk.1 (s := s) hv
  have hS : (insert 0 ((fun x : ℝ => -x⁻¹) ⁻¹' (passWord k s v).marks)).Finite :=
    ((N4_5J.marks_fin _).preimage fun x _ y _ e => inv_injective (neg_injective e)).insert 0
  have h2 := trn_ext k s (passWord k s v)
  exact N5_3Fin.gffLaw_of_ext hS hT (trn_gff (cont_ang k s) hS h2) h2 h1

end IGBlueprint.Lib.N7_3Fin

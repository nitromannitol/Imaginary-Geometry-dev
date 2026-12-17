import IGBlueprint.Lib.N30_1Arc
import InteractingSLE.Foundations.Loewner.YuanCharacterisationArc

/-!
# Node 30.1: the disk argument

A crosscut `w` of a Jordan disk bounded by two arcs `u, v` from `a` to `b` splits the open disk
into exactly two faces, the insides of `arc u ∪ arc w` and of `arc v ∪ arc w`
(`crosscut_faces`). Each face is the component of every one of its points, and every component
is one of the two faces. For the unit disk, any two distinct points of the circle cut it into two
circle arcs (`circle_split`), which gives `disk_crosscut`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology

namespace IGBlueprint.Lib.N30_1Disk

open IGBlueprint
open InteractingSLE.Foundations.ThetaCurve
open LQGMetric.JordanMap (IsJordanCurve)
open InteractingSLE.WangWu (jordanIn jordanOut)

/-! ## A crosscut of a Jordan disk -/

section Crosscut

variable {u v w : ℝ → ℂ} {a b : ℂ}

/-- A crosscut meets the boundary curve only at its ends. -/
lemma crosscut_inter (hw : IsArcFrom w a b) {C : Set ℂ} (hC : C ⊆ arc u ∪ arc v)
    (hin : arcInt w ⊆ jordanIn (arc u ∪ arc v)) : C ∩ arc w ⊆ {a, b} := by
  rintro z ⟨hzC, hzw⟩
  rcases hw.mem_arc hzw with h | rfl | rfl
  · exact absurd (hC hzC) (hin h).1
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- **The crosscut decomposition of a Jordan disk.** -/
theorem crosscut_faces (hu : IsArcFrom u a b) (hv : IsArcFrom v a b) (hw : IsArcFrom w a b)
    (huv : arc u ∩ arc v ⊆ {a, b}) (hin : arcInt w ⊆ jordanIn (arc u ∪ arc v)) :
    jordanIn (arc u ∪ arc v) \ arc w =
        jordanIn (arc u ∪ arc w) ∪ jordanIn (arc v ∪ arc w) ∧
      Disjoint (jordanIn (arc u ∪ arc w)) (jordanIn (arc v ∪ arc w)) ∧
      (∀ z ∈ jordanIn (arc u ∪ arc w), connectedComponentIn (jordanIn (arc u ∪ arc v) \ arc w) z =
        jordanIn (arc u ∪ arc w)) ∧
      (∀ z ∈ jordanIn (arc v ∪ arc w), connectedComponentIn (jordanIn (arc u ∪ arc v) \ arc w) z =
        jordanIn (arc v ∪ arc w)) ∧
      ∀ A, IsComp (jordanIn (arc u ∪ arc v) \ arc w) A →
        A = jordanIn (arc u ∪ arc w) ∨ A = jordanIn (arc v ∪ arc w) := by
  have huw : arc u ∩ arc w ⊆ {a, b} := crosscut_inter hw subset_union_left hin
  have hvw : arc v ∩ arc w ⊆ {a, b} := crosscut_inter hw subset_union_right hin
  obtain ⟨-, -, -, hdis, -, hcu, hcv, -, -, -⟩ := theta_curve hu hv hw huv huw hvw hin
  have hdiff := jordanIn_diff_arc hu hv hw huv huw hvw hin
  set E := jordanIn (arc u ∪ arc v) \ arc w
  have hEΘ : E ⊆ (arc u ∪ arc v ∪ arc w)ᶜ := by
    rintro z ⟨hz, hzw⟩ ((h | h) | h)
    · exact hz.1 (Or.inl h)
    · exact hz.1 (Or.inr h)
    · exact hzw h
  have hcomp : ∀ F : Set ℂ, F ⊆ E → (∀ z ∈ F,
      connectedComponentIn (arc u ∪ arc v ∪ arc w)ᶜ z = F) →
      ∀ z ∈ F, connectedComponentIn E z = F := by
    intro F hFE hF z hz
    refine Subset.antisymm ?_ ?_
    · rw [← hF z hz]; exact connectedComponentIn_mono _ hEΘ
    · have hpre : IsPreconnected F := by
        rw [← hF z hz]; exact isPreconnected_connectedComponentIn
      exact hpre.subset_connectedComponentIn hz hFE
  have hU : jordanIn (arc u ∪ arc w) ⊆ E := by rw [hdiff]; exact subset_union_left
  have hV : jordanIn (arc v ∪ arc w) ⊆ E := by rw [hdiff]; exact subset_union_right
  have h1 := hcomp _ hU hcu
  have h2 := hcomp _ hV hcv
  refine ⟨hdiff, hdis, h1, h2, ?_⟩
  rintro A ⟨z, hz, rfl⟩
  rw [hdiff] at hz
  rcases hz with hz | hz
  · exact Or.inl (h1 z hz)
  · exact Or.inr (h2 z hz)

end Crosscut

/-! ## The unit disk -/

/-- The inside of the unit circle is the open unit disk. -/
theorem jordanIn_sphere : jordanIn (sphere (0 : ℂ) 1) = ball 0 1 := by
  ext z
  constructor
  · rintro ⟨hz, hb⟩
    rw [mem_sphere_zero_iff_norm] at hz
    rw [mem_ball_zero_iff]
    by_contra hgt
    have hgt : 1 < ‖z‖ := lt_of_le_of_ne (not_lt.1 hgt) (Ne.symm hz)
    -- the ray beyond `z` is unbounded and off the circle
    set R : Set ℂ := (fun t : ℝ => (t : ℂ) * z) '' Ici 1
    have hRpre : IsPreconnected R :=
      (isPreconnected_Ici).image _ (by fun_prop)
    have hRsub : R ⊆ (sphere (0 : ℂ) 1)ᶜ := by
      rintro _ ⟨t, ht, rfl⟩ h
      rw [mem_sphere_zero_iff_norm, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by linarith [mem_Ici.1 ht])] at h
      have : 1 < t * ‖z‖ := by nlinarith [mem_Ici.1 ht]
      linarith
    have hzR : z ∈ R := ⟨1, mem_Ici.2 le_rfl, by simp⟩
    obtain ⟨r, hr⟩ := hb.subset_closedBall 0
    have hsub := hRpre.subset_connectedComponentIn hzR hRsub
    obtain ⟨t, ht⟩ := exists_gt (r / ‖z‖)
    have hz0 : 0 < ‖z‖ := by linarith
    have hmem : ((max t 1 : ℝ) : ℂ) * z ∈ R := ⟨max t 1, mem_Ici.2 (le_max_right _ _), rfl⟩
    have := hr (hsub hmem)
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)] at this
    have h1 : r < max t 1 * ‖z‖ := by
      rw [div_lt_iff₀ hz0] at ht
      nlinarith [le_max_left t 1]
    linarith
  · intro hz
    rw [mem_ball_zero_iff] at hz
    refine ⟨fun h => by rw [mem_sphere_zero_iff_norm] at h; linarith, ?_⟩
    refine (isBounded_ball (x := (0 : ℂ)) (r := 1)).subset ?_
    intro w hw
    rw [mem_ball_zero_iff]
    by_contra hge
    push Not at hge
    have hpre : IsPreconnected (norm '' connectedComponentIn (sphere (0 : ℂ) 1)ᶜ z) :=
      isPreconnected_connectedComponentIn.image _ continuous_norm.continuousOn
    have h1 : (1 : ℝ) ∈ norm '' connectedComponentIn (sphere (0 : ℂ) 1)ᶜ z :=
      hpre.ordConnected.out ⟨z, mem_connectedComponentIn (by
          rw [mem_compl_iff, mem_sphere_zero_iff_norm]; exact hz.ne), rfl⟩
        ⟨w, hw, rfl⟩ ⟨hz.le, hge⟩
    obtain ⟨y, hy, hy1⟩ := h1
    exact connectedComponentIn_subset _ _ hy (by rw [mem_sphere_zero_iff_norm]; exact hy1)

/-! ## Circle arcs -/

/-- The point of angle `x` on the unit circle. -/
def e (x : ℝ) : ℂ := Complex.exp (x * Complex.I)

/-- The circle arc of angles `α + t L`, `t ∈ [0, 1]`. -/
def circArc (α L : ℝ) (t : ℝ) : ℂ := e (α + t * L)

lemma norm_e (x : ℝ) : ‖e x‖ = 1 := Complex.norm_exp_ofReal_mul_I x

lemma e_add_int (x : ℝ) (k : ℤ) : e (x + k * (2 * Real.pi)) = e x := by
  unfold e
  have : ((x + k * (2 * Real.pi) : ℝ) : ℂ) * Complex.I =
      x * Complex.I + k * (2 * Real.pi * Complex.I) := by push_cast; ring
  rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma e_sub_two_pi (x : ℝ) : e (x - 2 * Real.pi) = e x := by
  have := e_add_int x (-1)
  rw [← this]; congr 1; push_cast; ring

lemma eq_of_e_eq {x y : ℝ} (h : e x = e y) : ∃ n : ℤ, x = y + n * (2 * Real.pi) := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  refine ⟨n, ?_⟩
  have := congrArg Complex.im hn
  simpa [Complex.mul_im, mul_comm] using this

lemma continuous_circArc (α L : ℝ) : Continuous (circArc α L) := by
  unfold circArc e; fun_prop

lemma isArcFrom_circArc {α L : ℝ} (hL0 : L ≠ 0) (hL : |L| < 2 * Real.pi) :
    IsArcFrom (circArc α L) (e α) (e (α + L)) := by
  refine ⟨(continuous_circArc α L).continuousOn, ?_, by simp [circArc], by simp [circArc]⟩
  intro s hs t ht hst
  obtain ⟨n, hn⟩ := eq_of_e_eq hst
  have hpi : 0 < 2 * Real.pi := by positivity
  have h1 : |(s - t) * L| < 2 * Real.pi := by
    rw [abs_mul]
    have : |s - t| ≤ 1 := abs_sub_le_iff.2 ⟨by linarith [hs.2, ht.1], by linarith [hs.1, ht.2]⟩
    calc |s - t| * |L| ≤ 1 * |L| := by gcongr
      _ < 2 * Real.pi := by rw [one_mul]; exact hL
  have h2 : (s - t) * L = n * (2 * Real.pi) := by linarith
  have hn0 : n = 0 := by
    rw [h2, abs_mul, abs_of_pos hpi] at h1
    have : |(n : ℝ)| < 1 := by
      by_contra hc; push Not at hc; nlinarith
    have : |n| < 1 := by exact_mod_cast this
    rw [abs_lt] at this
    omega
  rw [hn0] at h2
  simp only [Int.cast_zero, zero_mul, mul_eq_zero, hL0, or_false] at h2
  linarith

/-- **The unit circle splits at two distinct points into two arcs.** -/
theorem circle_split {α L : ℝ} (hL : 0 < L) (hL2 : L < 2 * Real.pi) :
    IsArcFrom (circArc α L) (e α) (e (α + L)) ∧
      IsArcFrom (circArc α (L - 2 * Real.pi)) (e α) (e (α + L)) ∧
      arc (circArc α L) ∩ arc (circArc α (L - 2 * Real.pi)) ⊆ {e α, e (α + L)} ∧
      arc (circArc α L) ∪ arc (circArc α (L - 2 * Real.pi)) = sphere 0 1 := by
  have hpi : 0 < 2 * Real.pi := by positivity
  have hu := isArcFrom_circArc (α := α) hL.ne' (by rw [abs_of_pos hL]; exact hL2)
  have hv' := isArcFrom_circArc (α := α) (L := L - 2 * Real.pi) (by linarith)
    (by rw [abs_of_neg (by linarith)]; linarith)
  have hend : e (α + (L - 2 * Real.pi)) = e (α + L) := by
    rw [← e_sub_two_pi (α + L)]; congr 1; ring
  rw [hend] at hv'
  refine ⟨hu, hv', ?_, ?_⟩
  · rintro z ⟨⟨s, hs, rfl⟩, ⟨t, ht, hts⟩⟩
    obtain ⟨n, hn⟩ := eq_of_e_eq hts
    -- `t (L - 2π) - s L = 2π n`, with the left side in `[-2π, 0]`
    have hsum : s * L + t * (2 * Real.pi - L) = -(n * (2 * Real.pi)) := by linarith
    have hlo : 0 ≤ s * L + t * (2 * Real.pi - L) := by
      have := mul_nonneg hs.1 hL.le; have := mul_nonneg ht.1 (by linarith : (0 : ℝ) ≤ 2 * Real.pi - L)
      linarith
    have hhi : s * L + t * (2 * Real.pi - L) ≤ 2 * Real.pi := by
      have := mul_le_of_le_one_left hL.le hs.2
      have := mul_le_of_le_one_left (by linarith : (0 : ℝ) ≤ 2 * Real.pi - L) ht.2
      linarith
    have hn1 : (-n : ℝ) ≤ 1 := by
      by_contra hc; push Not at hc; nlinarith
    have hn0 : (0 : ℝ) ≤ -n := by
      by_contra hc; push Not at hc; nlinarith
    have hcases : n = 0 ∨ n = -1 := by
      have a1 : -n ≤ 1 := by exact_mod_cast hn1
      have a0 : 0 ≤ -n := by exact_mod_cast hn0
      omega
    rcases hcases with rfl | rfl
    · left
      have : s * L = 0 := by
        have := mul_nonneg ht.1 (by linarith : (0 : ℝ) ≤ 2 * Real.pi - L)
        have := mul_nonneg hs.1 hL.le
        simp at hsum; linarith
      have hs0 : s = 0 := by
        rcases mul_eq_zero.1 this with h | h
        · exact h
        · exact absurd h hL.ne'
      simp [circArc, hs0]
    · right
      have : s * L = L := by
        have := mul_le_of_le_one_left hL.le hs.2
        have := mul_le_of_le_one_left (by linarith : (0 : ℝ) ≤ 2 * Real.pi - L) ht.2
        push_cast at hsum; linarith
      have hs1 : s = 1 := by
        have := mul_right_cancel₀ hL.ne' (this.trans (one_mul L).symm)
        exact this
      simp [circArc, hs1]
  · apply Subset.antisymm
    · rintro z (⟨t, -, rfl⟩ | ⟨t, -, rfl⟩) <;> simp [circArc, norm_e]
    · intro z hz
      rw [mem_sphere_zero_iff_norm] at hz
      have hz' : e (Complex.arg z) = z := by
        have := Complex.norm_mul_exp_arg_mul_I z
        rw [hz, Complex.ofReal_one, one_mul] at this
        exact this
      set θ := toIcoMod Real.two_pi_pos α (Complex.arg z) with hθ
      have hθmem := toIcoMod_mem_Ico Real.two_pi_pos α (Complex.arg z)
      rw [← hθ] at hθmem
      have heθ : e θ = z := by
        have := e_add_int (Complex.arg z) (-toIcoDiv Real.two_pi_pos α (Complex.arg z))
        rw [← hz', ← this, hθ, toIcoMod, zsmul_eq_mul]
        congr 1
        push_cast
        ring
      by_cases hle : θ ≤ α + L
      · left
        refine ⟨(θ - α) / L, ⟨div_nonneg (by linarith [hθmem.1]) hL.le,
          (div_le_one hL).2 (by linarith)⟩, ?_⟩
        rw [← heθ]; unfold circArc; congr 1; field_simp; ring
      · right
        push Not at hle
        have hpos : 0 < 2 * Real.pi - L := by linarith
        refine ⟨(α + 2 * Real.pi - θ) / (2 * Real.pi - L),
          ⟨div_nonneg (by linarith [hθmem.2]) hpos.le, (div_le_one hpos).2 (by linarith)⟩, ?_⟩
        rw [← heθ, ← e_sub_two_pi θ]; unfold circArc; congr 1
        field_simp
        ring

/-- Two distinct points of the unit circle are `e α` and `e (α + L)` with `0 < L < 2π`. -/
lemma exists_angles {a b : ℂ} (ha : a ∈ sphere (0 : ℂ) 1) (hb : b ∈ sphere (0 : ℂ) 1)
    (hab : a ≠ b) : ∃ α L : ℝ, 0 < L ∧ L < 2 * Real.pi ∧ a = e α ∧ b = e (α + L) := by
  have harg : ∀ z ∈ sphere (0 : ℂ) 1, e (Complex.arg z) = z := fun z hz => by
    rw [mem_sphere_zero_iff_norm] at hz
    have := Complex.norm_mul_exp_arg_mul_I z
    rw [hz, Complex.ofReal_one, one_mul] at this
    exact this
  set L := toIcoMod Real.two_pi_pos 0 (Complex.arg b - Complex.arg a) with hL
  have hmem := toIcoMod_mem_Ico Real.two_pi_pos 0 (Complex.arg b - Complex.arg a)
  rw [← hL, zero_add] at hmem
  have hb' : e (Complex.arg a + L) = b := by
    have := e_add_int (Complex.arg b) (-toIcoDiv Real.two_pi_pos 0 (Complex.arg b - Complex.arg a))
    rw [← harg b hb, ← this, hL, toIcoMod, zsmul_eq_mul]
    congr 1
    push_cast
    ring
  refine ⟨Complex.arg a, L, lt_of_le_of_ne hmem.1 fun h0 => hab ?_, hmem.2, (harg a ha).symm,
    hb'.symm⟩
  rw [← hb', ← h0, add_zero, harg a ha]

/-- **The disk argument for a crosscut of the unit disk.** For distinct points `a, b` of the
circle there are circle arcs `u, v` from `a` to `b` covering the circle, and every crosscut `w`
from `a` to `b` through the open disk splits it into the two faces `jordanIn (arc u ∪ arc w)`
and `jordanIn (arc v ∪ arc w)`, which are its components. -/
theorem disk_crosscut {a b : ℂ} (ha : a ∈ sphere (0 : ℂ) 1) (hb : b ∈ sphere (0 : ℂ) 1)
    (hab : a ≠ b) :
    ∃ u v : ℝ → ℂ, IsArcFrom u a b ∧ IsArcFrom v a b ∧ arc u ∩ arc v ⊆ {a, b} ∧
      arc u ∪ arc v = sphere 0 1 ∧
      ∀ w : ℝ → ℂ, IsArcFrom w a b → arcInt w ⊆ ball 0 1 →
        ball 0 1 \ arc w = jordanIn (arc u ∪ arc w) ∪ jordanIn (arc v ∪ arc w) ∧
        Disjoint (jordanIn (arc u ∪ arc w)) (jordanIn (arc v ∪ arc w)) ∧
        (∀ z ∈ jordanIn (arc u ∪ arc w),
          connectedComponentIn (ball 0 1 \ arc w) z = jordanIn (arc u ∪ arc w)) ∧
        (∀ z ∈ jordanIn (arc v ∪ arc w),
          connectedComponentIn (ball 0 1 \ arc w) z = jordanIn (arc v ∪ arc w)) ∧
        ∀ A, IsComp (ball 0 1 \ arc w) A →
          A = jordanIn (arc u ∪ arc w) ∨ A = jordanIn (arc v ∪ arc w) := by
  obtain ⟨α, L, hL, hL2, rfl, rfl⟩ := exists_angles ha hb hab
  obtain ⟨hu, hv, huv, hcov⟩ := circle_split (α := α) hL hL2
  refine ⟨_, _, hu, hv, huv, hcov, fun w hw hwD => ?_⟩
  have hin : jordanIn (arc (circArc α L) ∪ arc (circArc α (L - 2 * Real.pi))) = ball 0 1 := by
    rw [hcov, jordanIn_sphere]
  have h := crosscut_faces hu hv hw huv (by rw [hin]; exact hwD)
  rw [hin] at h
  exact h

/-! ## Untouched boundary intervals (arcs with further boundary contacts) -/

/-- The subarc of `w` over `[s, t]`, read on `[0, 1]`. -/
def sub (w : ℝ → ℂ) (s t : ℝ) : ℝ → ℂ := fun τ => w (s + τ * (t - s))

lemma arc_sub {w : ℝ → ℂ} {s t : ℝ} (hst : s ≤ t) : arc (sub w s t) = w '' Icc s t := by
  ext z
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    exact ⟨s + τ * (t - s), ⟨by nlinarith [hτ.1], by nlinarith [hτ.2]⟩, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    by_cases hst' : s = t
    · subst hst'
      have : r = s := le_antisymm hr.2 hr.1
      exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [sub, this]⟩
    · have hpos : 0 < t - s := sub_pos.2 (lt_of_le_of_ne hst hst')
      refine ⟨(r - s) / (t - s), ⟨div_nonneg (by linarith [hr.1]) hpos.le,
        (div_le_one hpos).2 (by linarith [hr.2])⟩, ?_⟩
      simp only [sub]
      congr 1
      field_simp
      ring

lemma isArcFrom_sub {w : ℝ → ℂ} (hwc : ContinuousOn w (Icc 0 1)) (hwi : InjOn w (Icc 0 1))
    {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 1) : IsArcFrom (sub w s t) (w s) (w t) := by
  have hmaps : MapsTo (fun τ : ℝ => s + τ * (t - s)) (Icc 0 1) (Icc 0 1) := fun τ hτ =>
    ⟨by nlinarith [hτ.1], by nlinarith [hτ.2]⟩
  refine ⟨hwc.comp (by fun_prop) hmaps, ?_, by simp [sub], by simp [sub]⟩
  intro a ha b hb hab
  have := hwi (hmaps ha) (hmaps hb) hab
  have hpos : (t - s) ≠ 0 := (sub_pos.2 hst).ne'
  have : (a - b) * (t - s) = 0 := by simp only at this; linarith
  rcases mul_eq_zero.1 this with h | h
  · linarith
  · exact absurd h hpos

/-- The inside of a Jordan curve in the closed unit disk lies in the open disk. -/
lemma jordanIn_subset_ball {J : Set ℂ} (hJ : IsJordanCurve J) (hJD : J ⊆ closedBall 0 1) :
    jordanIn J ⊆ ball 0 1 := by
  have hout : ∀ z, 1 < ‖z‖ → z ∉ jordanIn J := by
    rintro z hz ⟨hzJ, hb⟩
    set R : Set ℂ := (fun t : ℝ => (t : ℂ) * z) '' Ici 1
    have hRpre : IsPreconnected R := (isPreconnected_Ici).image _ (by fun_prop)
    have hRsub : R ⊆ Jᶜ := by
      rintro _ ⟨t, ht, rfl⟩ h
      have := hJD h
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by linarith [mem_Ici.1 ht])] at this
      nlinarith [mem_Ici.1 ht]
    have hzR : z ∈ R := ⟨1, mem_Ici.2 le_rfl, by simp⟩
    obtain ⟨r, hr⟩ := hb.subset_closedBall 0
    have hsub := hRpre.subset_connectedComponentIn hzR hRsub
    obtain ⟨t, ht⟩ := exists_gt (r / ‖z‖)
    have hz0 : 0 < ‖z‖ := by linarith
    have hmem : ((max t 1 : ℝ) : ℂ) * z ∈ R := ⟨max t 1, mem_Ici.2 (le_max_right _ _), rfl⟩
    have := hr (hsub hmem)
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)] at this
    rw [div_lt_iff₀ hz0] at ht
    nlinarith [le_max_left t 1]
  intro z hz
  rw [mem_ball_zero_iff]
  by_contra hge
  push Not at hge
  have hopen := (InteractingSLE.WangWu.JordanSides hJ).1
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen z hz
  -- the point `(1 + ε/2/‖z‖) z` is in the inside and outside the closed disk
  have hz0 : 0 < ‖z‖ := by linarith
  set y : ℂ := ((1 + ε / 2 / ‖z‖ : ℝ) : ℂ) * z
  have hy : y ∈ ball z ε := by
    rw [mem_ball, dist_eq_norm]
    have : y - z = ((ε / 2 / ‖z‖ : ℝ) : ℂ) * z := by simp only [y]; push_cast; ring
    rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
      div_mul_cancel₀ _ hz0.ne']
    linarith
  refine hout y ?_ (hball hy)
  simp only [y]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have : (1 + ε / 2 / ‖z‖) * ‖z‖ = ‖z‖ + ε / 2 := by field_simp
  rw [this]; linarith

/-- **An untouched boundary interval bounds a whole face.** Let `w` be a simple arc in the closed
unit disk with both ends on the circle, and `I` an arc of the circle from `w s` to `w t`
(`s < t`) whose open part misses `w`. Then the inside of `arc I ∪ (subarc of w over [s, t])` is a
component of `ball 0 1 \ arc w`. -/
theorem face_of_untouched {w : ℝ → ℂ} (hwc : ContinuousOn w (Icc 0 1))
    (hwi : InjOn w (Icc 0 1)) (hwD : arc w ⊆ closedBall 0 1)
    (h0 : w 0 ∈ sphere (0 : ℂ) 1) (h1 : w 1 ∈ sphere (0 : ℂ) 1)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 1)
    {I : ℝ → ℂ} (hI : IsArcFrom I (w s) (w t)) (hIc : arc I ⊆ sphere 0 1)
    (hIw : Disjoint (arcInt I) (arc w)) :
    IsComp (ball 0 1 \ arc w) (jordanIn (arc I ∪ arc (sub w s t))) ∧
      frontier (jordanIn (arc I ∪ arc (sub w s t))) = arc I ∪ arc (sub w s t) := by
  have hw' := isArcFrom_sub hwc hwi hs hst ht
  have harc' : arc (sub w s t) = w '' Icc s t := arc_sub hst.le
  have harc'w : arc (sub w s t) ⊆ arc w := by
    rw [harc']; exact image_mono (Icc_subset_Icc hs ht)
  have hIw' : arc I ∩ arc (sub w s t) ⊆ {w s, w t} := by
    rintro z ⟨hzI, hzw⟩
    rcases hI.mem_arc hzI with h | rfl | rfl
    · exact absurd (harc'w hzw) (disjoint_left.1 hIw h)
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hJ := isJordanCurve_arc_union hI hw' hIw'
  set J := arc I ∪ arc (sub w s t)
  have hJD : J ⊆ closedBall 0 1 := union_subset
    (hIc.trans sphere_subset_closedBall) (harc'w.trans hwD)
  have hinD := jordanIn_subset_ball hJ hJD
  -- a piece of `w` off `[s, t]` lies outside `J`
  have hpiece : ∀ (a b : ℝ), 0 ≤ a → a ≤ b → b ≤ 1 → (b < s ∨ t < a) →
      (w a ∈ sphere (0 : ℂ) 1 ∨ w b ∈ sphere (0 : ℂ) 1) →
      Disjoint (w '' Icc a b) (jordanIn J) := by
    intro a b ha hab hb hoff hend
    have hQJ : w '' Icc a b ⊆ Jᶜ := by
      rintro _ ⟨r, hr, rfl⟩ (h | h)
      · rcases hI.mem_arc h with h' | h' | h'
        · exact disjoint_left.1 hIw h' ⟨r, ⟨ha.trans hr.1, hr.2.trans hb⟩, rfl⟩
        · have := hwi ⟨ha.trans hr.1, hr.2.trans hb⟩ ⟨hs, hst.le.trans ht⟩ h'
          rcases hoff with h'' | h'' <;> linarith [hr.1, hr.2]
        · have := hwi ⟨ha.trans hr.1, hr.2.trans hb⟩ ⟨hs.trans hst.le, ht⟩ h'
          rcases hoff with h'' | h'' <;> linarith [hr.1, hr.2]
      · rw [harc'] at h
        obtain ⟨q, hq, hqe⟩ := h
        have := hwi ⟨hs.trans hq.1, hq.2.trans ht⟩ ⟨ha.trans hr.1, hr.2.trans hb⟩ hqe
        rcases hoff with h'' | h'' <;> linarith [hr.1, hr.2, hq.1, hq.2]
    have hpre : IsPreconnected (w '' Icc a b) :=
      isPreconnected_Icc.image _ (hwc.mono (Icc_subset_Icc ha hb))
    rcases subset_jordanIn_or_subset_jordanOut hJ hpre hQJ with hin | hout
    · exfalso
      rcases hend with he | he
      · have := hinD (hin ⟨a, ⟨le_rfl, hab⟩, rfl⟩)
        rw [mem_ball_zero_iff] at this; rw [mem_sphere_zero_iff_norm] at he; linarith
      · have := hinD (hin ⟨b, ⟨hab, le_rfl⟩, rfl⟩)
        rw [mem_ball_zero_iff] at this; rw [mem_sphere_zero_iff_norm] at he; linarith
    · exact disjoint_of_subset_left hout (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut J).symm
  have hmiss : Disjoint (jordanIn J) (arc w) := by
    rw [disjoint_left]
    rintro z hz ⟨r, hr, rfl⟩
    by_cases hrs : r < s
    · exact disjoint_left.1 (hpiece 0 r le_rfl hr.1 hr.2 (Or.inl hrs) (Or.inl h0))
        ⟨r, ⟨hr.1, le_rfl⟩, rfl⟩ hz
    by_cases hrt : t < r
    · exact disjoint_left.1 (hpiece r 1 hr.1 hr.2 le_rfl (Or.inr hrt) (Or.inr h1))
        ⟨r, ⟨le_rfl, hr.2⟩, rfl⟩ hz
    push Not at hrs hrt
    exact hz.1 (Or.inr (by rw [harc']; exact ⟨r, ⟨hrs, hrt⟩, rfl⟩))
  have hsub : jordanIn J ⊆ ball 0 1 \ arc w := fun z hz => ⟨hinD hz, disjoint_left.1 hmiss hz⟩
  obtain ⟨z, hz⟩ := (InteractingSLE.WangWu.JordanSides hJ).2.2.2.1
  refine ⟨?_, (InteractingSLE.WangWu.JordanSides hJ).2.2.2.2.2.2.2.1⟩
  refine ⟨z, hsub hz, Subset.antisymm ?_ ?_⟩
  · exact (InteractingSLE.WangWu.isPreconnected_jordanIn hJ).subset_connectedComponentIn hz hsub
  · have hCJ : connectedComponentIn (ball 0 1 \ arc w) z ⊆ Jᶜ := by
      intro y hy hyJ
      have hy' := connectedComponentIn_subset _ _ hy
      rcases hyJ with h | h
      · have := hIc h
        rw [mem_sphere_zero_iff_norm] at this
        have := hy'.1; rw [mem_ball_zero_iff] at this; linarith
      · exact hy'.2 (harc'w h)
    rcases subset_jordanIn_or_subset_jordanOut hJ isPreconnected_connectedComponentIn hCJ
      with h | h
    · exact h
    · exact absurd (h (mem_connectedComponentIn (hsub hz)))
        (disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut J) hz)

/-! ## Every face reaches an untouched boundary point -/

/-- **(A)** Every component of `ball 0 1 \ arc w` has a point of the circle off the arc in its
closure: otherwise it would be a bounded clopen piece of the connected complement of the arc. -/
theorem exists_free_boundary_point {w : ℝ → ℂ} (hwc : ContinuousOn w (Icc 0 1))
    (hwi : InjOn w (Icc 0 1)) (hwD : arc w ⊆ closedBall 0 1) {C : Set ℂ}
    (hC : IsComp (ball 0 1 \ arc w) C) :
    ∃ p ∈ sphere (0 : ℂ) 1, p ∉ arc w ∧ p ∈ closure C := by
  obtain ⟨z, hz, rfl⟩ := hC
  set E := ball (0 : ℂ) 1 \ arc w
  have hwcl : IsClosed (arc w) := (isCompact_Icc.image_of_continuousOn hwc).isClosed
  have hEo : IsOpen E := isOpen_ball.sdiff hwcl
  set C := connectedComponentIn E z
  have hCo : IsOpen C := hEo.connectedComponentIn
  by_contra H
  push Not at H
  have hcl : closure C ∩ (arc w)ᶜ ⊆ C := by
    rintro y ⟨hy, hyw⟩
    have hyD : y ∈ closedBall (0 : ℂ) 1 :=
      closure_minimal ((connectedComponentIn_subset _ _).trans
        (sdiff_subset.trans ball_subset_closedBall)) isClosed_closedBall hy
    rcases eq_or_lt_of_le (mem_closedBall_zero_iff.1 hyD) with h | h
    · exact absurd hy (H y (mem_sphere_zero_iff_norm.2 h) hyw)
    · have hyE : y ∈ E := ⟨mem_ball_zero_iff.2 h, hyw⟩
      obtain ⟨r, hr, hrE⟩ := Metric.isOpen_iff.1 hEo y hyE
      obtain ⟨c, hcC', hcb⟩ := Metric.mem_closure_iff.1 hy r hr
      have hball : ball y r ⊆ connectedComponentIn E c :=
        (convex_ball y r).isPreconnected.subset_connectedComponentIn
          (by rw [mem_ball, dist_comm]; exact hcb) hrE
      rw [← connectedComponentIn_eq hcC'] at hball
      exact hball (mem_ball_self hr)
  have hS : IsConnected (arc w)ᶜ := InteractingSLE.YuanCharacterisation.isConnected_compl_image_Icc zero_lt_one hwc hwi
  have hSC : (arc w)ᶜ ⊆ C := by
    refine hS.isPreconnected.subset_left_of_subset_union hCo isClosed_closure.isOpen_compl
      (disjoint_compl_right.mono_right (compl_subset_compl.2 subset_closure)) ?_
      ⟨z, hz.2, mem_connectedComponentIn hz⟩
    intro y hy
    by_cases h : y ∈ closure C
    · exact Or.inl (hcl ⟨h, hy⟩)
    · exact Or.inr h
  have h2 : (2 : ℂ) ∈ (arc w)ᶜ := fun h => by
    have := hwD h; rw [mem_closedBall_zero_iff] at this; norm_num at this
  have := (connectedComponentIn_subset _ _ (hSC h2)).1
  rw [mem_ball_zero_iff] at this
  norm_num at this

lemma continuous_e : Continuous e := by unfold e; fun_prop

/-- **(B)** A point of the circle off a compact set `W` that meets the circle in two distinct
points lies in a maximal open circle interval `e '' Ioo α β` missing `W`, with `0 < β - α < 2π`
and both ends in `W`. -/
theorem exists_untouched_interval {W : Set ℂ} (hW : IsClosed W) {a b : ℂ}
    (ha : a ∈ W ∩ sphere 0 1) (hb : b ∈ W ∩ sphere 0 1) (hab : a ≠ b)
    {p : ℂ} (hp : p ∈ sphere (0 : ℂ) 1) (hpW : p ∉ W) :
    ∃ α β θ : ℝ, α < θ ∧ θ < β ∧ β - α < 2 * Real.pi ∧ p = e θ ∧ e α ∈ W ∧ e β ∈ W ∧
      ∀ x ∈ Ioo α β, e x ∉ W := by
  have harg : ∀ z ∈ sphere (0 : ℂ) 1, e (Complex.arg z) = z := fun z hz => by
    rw [mem_sphere_zero_iff_norm] at hz
    have := Complex.norm_mul_exp_arg_mul_I z
    rw [hz, Complex.ofReal_one, one_mul] at this
    exact this
  have hpi : 0 < 2 * Real.pi := Real.two_pi_pos
  set θ := Complex.arg p
  have hθ : e θ = p := harg p hp
  -- a representative of `a` in any window of length `2π`
  have hrep : ∀ (c : ℝ) (z : ℂ), z ∈ sphere (0 : ℂ) 1 → ∃ x ∈ Ico c (c + 2 * Real.pi), e x = z := by
    intro c z hz
    refine ⟨toIcoMod hpi c (Complex.arg z), toIcoMod_mem_Ico hpi c _, ?_⟩
    have := e_add_int (Complex.arg z) (-toIcoDiv hpi c (Complex.arg z))
    have h2 : e (toIcoMod hpi c (Complex.arg z)) = e (Complex.arg z +
        ((-toIcoDiv hpi c (Complex.arg z) : ℤ) : ℝ) * (2 * Real.pi)) := by
      rw [toIcoMod, zsmul_eq_mul]; congr 1; push_cast; ring
    rw [h2, this, harg z hz]
  set T := {x | x ∈ Icc θ (θ + 2 * Real.pi) ∧ e x ∈ W}
  set T' := {x | x ∈ Icc (θ - 2 * Real.pi) θ ∧ e x ∈ W}
  have hTc : IsClosed T := isClosed_Icc.inter (hW.preimage continuous_e)
  have hT'c : IsClosed T' := isClosed_Icc.inter (hW.preimage continuous_e)
  obtain ⟨xa, hxa, hexa⟩ := hrep θ a ha.2
  obtain ⟨ya, hya, heya⟩ := hrep (θ - 2 * Real.pi) a ha.2
  have hTne : T.Nonempty := ⟨xa, ⟨hxa.1, hxa.2.le⟩, hexa ▸ ha.1⟩
  have hT'ne : T'.Nonempty := ⟨ya, ⟨hya.1, by linarith [hya.2]⟩, heya ▸ ha.1⟩
  have hTb : BddBelow T := ⟨θ, fun x hx => hx.1.1⟩
  have hT'b : BddAbove T' := ⟨θ, fun x hx => hx.1.2⟩
  set β := sInf T
  set α := sSup T'
  have hβT : β ∈ T := hTc.csInf_mem hTne hTb
  have hαT : α ∈ T' := hT'c.csSup_mem hT'ne hT'b
  have hθβ : θ < β := lt_of_le_of_ne hβT.1.1 fun h => hpW (by rw [← hθ, h]; exact hβT.2)
  have hαθ : α < θ := lt_of_le_of_ne hαT.1.2 fun h => hpW (by rw [← hθ, ← h]; exact hαT.2)
  have hmiss : ∀ x ∈ Ioo α β, e x ∉ W := by
    intro x hx hxW
    by_cases hxθ : θ ≤ x
    · have : β ≤ x := csInf_le hTb ⟨⟨hxθ, by linarith [hβT.1.2, hx.2]⟩, hxW⟩
      linarith [hx.2]
    · push Not at hxθ
      have : x ≤ α := le_csSup hT'b ⟨⟨by linarith [hαT.1.1, hx.1], hxθ.le⟩, hxW⟩
      linarith [hx.1]
  have hβle : β ≤ α + 2 * Real.pi := by
    refine csInf_le hTb ⟨⟨by linarith [hαT.1.1], by linarith [hαT.1.2]⟩, ?_⟩
    have := e_add_int α 1
    simp only [Int.cast_one, one_mul] at this
    rw [this]; exact hαT.2
  have hlt : β - α < 2 * Real.pi := by
    rcases eq_or_lt_of_le hβle with h | h
    · exfalso
      -- then `W` meets the circle only at `e α`
      have hone : ∀ z ∈ W ∩ sphere 0 1, z = e α := by
        rintro z ⟨hzW, hz⟩
        obtain ⟨x, hx, rfl⟩ := hrep α z hz
        rcases eq_or_lt_of_le hx.1 with h' | h'
        · rw [h']
        · exact absurd hzW (hmiss x ⟨h', by linarith [hx.2]⟩)
      exact hab ((hone a ha).trans (hone b hb).symm)
    · linarith
  exact ⟨α, β, θ, hαθ, hθβ, hlt, hθ.symm, hαT.2, hβT.2, hmiss⟩

/-- Two components of `ball 0 1 \ arc w` whose closures share a point off the arc coincide. -/
lemma comp_eq_of_closure {w : ℝ → ℂ} (hwc : ContinuousOn w (Icc 0 1)) {C F : Set ℂ}
    (hC : IsComp (ball 0 1 \ arc w) C) (hF : IsComp (ball 0 1 \ arc w) F) {p : ℂ}
    (hpw : p ∉ arc w) (hpC : p ∈ closure C) (hpF : p ∈ closure F) : C = F := by
  have hwcl : IsClosed (arc w) := (isCompact_Icc.image_of_continuousOn hwc).isClosed
  obtain ⟨r, hr, hrw⟩ := Metric.isOpen_iff.1 hwcl.isOpen_compl p hpw
  obtain ⟨z₁, -, rfl⟩ := hC
  obtain ⟨z₂, -, rfl⟩ := hF
  obtain ⟨c, hcC, hcp⟩ := Metric.mem_closure_iff.1 hpC r hr
  obtain ⟨f, hfF, hfp⟩ := Metric.mem_closure_iff.1 hpF r hr
  set N := ball p r ∩ ball (0 : ℂ) 1
  have hNE : N ⊆ ball 0 1 \ arc w := fun y hy => ⟨hy.2, hrw hy.1⟩
  have hcN : c ∈ N := ⟨by rw [mem_ball, dist_comm]; exact hcp,
    (connectedComponentIn_subset _ _ hcC).1⟩
  have hfN : f ∈ N := ⟨by rw [mem_ball, dist_comm]; exact hfp,
    (connectedComponentIn_subset _ _ hfF).1⟩
  have hNc := ((convex_ball p r).inter (convex_ball 0 1)).isPreconnected.subset_connectedComponentIn
    hcN hNE
  rw [← connectedComponentIn_eq hcC] at hNc
  rw [connectedComponentIn_eq (hNc hfN), ← connectedComponentIn_eq hfF]

/-- **The disk argument.** Let `w` be a simple arc in the closed unit disk with both ends on the
circle (further contacts with the circle allowed). Every component of `ball 0 1 \ arc w` is the
face bounded by an untouched open circle interval `I` and the subarc of `w` between its ends. -/
theorem faces_of_disk_arc {w : ℝ → ℂ} (hwc : ContinuousOn w (Icc 0 1))
    (hwi : InjOn w (Icc 0 1)) (hwD : arc w ⊆ closedBall 0 1)
    (h0 : w 0 ∈ sphere (0 : ℂ) 1) (h1 : w 1 ∈ sphere (0 : ℂ) 1) {C : Set ℂ}
    (hC : IsComp (ball 0 1 \ arc w) C) :
    ∃ (s t : ℝ) (I : ℝ → ℂ), 0 ≤ s ∧ s < t ∧ t ≤ 1 ∧ IsArcFrom I (w s) (w t) ∧
      arc I ⊆ sphere 0 1 ∧ Disjoint (arcInt I) (arc w) ∧
      C = jordanIn (arc I ∪ arc (sub w s t)) := by
  obtain ⟨p, hp, hpw, hpC⟩ := exists_free_boundary_point hwc hwi hwD hC
  have hwcl : IsClosed (arc w) := (isCompact_Icc.image_of_continuousOn hwc).isClosed
  have h01 : w 0 ≠ w 1 := fun h => by
    have := hwi ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ h; norm_num at this
  obtain ⟨α, β, θ, hαθ, hθβ, hlt, rfl, hαW, hβW, hmiss⟩ := exists_untouched_interval hwcl
    ⟨⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩, h0⟩ ⟨⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩, h1⟩ h01 hp hpw
  obtain ⟨s', hs', hes'⟩ := hαW
  obtain ⟨t', ht', het'⟩ := hβW
  have hpi : 0 < 2 * Real.pi := Real.two_pi_pos
  have hne : s' ≠ t' := by
    rintro rfl
    obtain ⟨n, hn⟩ := eq_of_e_eq (hes'.symm.trans het')
    have h1' : (0 : ℝ) < -n * (2 * Real.pi) := by linarith
    have h2' : (-n : ℝ) * (2 * Real.pi) < 2 * Real.pi := by linarith
    have a1 : (0 : ℝ) < -n := by nlinarith
    have a2 : (-n : ℝ) < 1 := by nlinarith
    have : (0 : ℤ) < -n := by exact_mod_cast a1
    have : -n < 1 := by exact_mod_cast a2
    omega
  have hsph : ∀ x L : ℝ, arc (circArc x L) ⊆ sphere 0 1 := by
    rintro x L _ ⟨τ, -, rfl⟩; simp [circArc, norm_e]
  have hθin : ∀ (x L : ℝ) (I : ℝ → ℂ), I = circArc x L → L ≠ 0 →
      (θ - x) / L ∈ Ioo (0 : ℝ) 1 → e θ ∈ arc I := by
    rintro x L I rfl hL hτ
    refine ⟨(θ - x) / L, Ioo_subset_Icc_self hτ, ?_⟩
    simp only [circArc]; congr 1; field_simp; ring
  rcases lt_or_gt_of_ne hne with hst | hts
  · -- the interval runs from `e α = w s'` to `e β = w t'`
    have hI := isArcFrom_circArc (α := α) (L := β - α) (by linarith)
      (by rw [abs_of_pos (by linarith)]; exact hlt)
    rw [show α + (β - α) = β by ring, ← hes', ← het'] at hI
    have hIw : Disjoint (arcInt (circArc α (β - α))) (arc w) := by
      rw [disjoint_left]
      rintro _ ⟨τ, hτ, rfl⟩
      exact hmiss _ ⟨by nlinarith [hτ.1], by nlinarith [hτ.2]⟩
    obtain ⟨hF, hfr⟩ := face_of_untouched hwc hwi hwD h0 h1 hs'.1 hst ht'.2 hI (hsph _ _) hIw
    refine ⟨s', t', _, hs'.1, hst, ht'.2, hI, hsph _ _, hIw, ?_⟩
    refine comp_eq_of_closure hwc hC hF hpw hpC ?_
    refine frontier_subset_closure (by rw [hfr]; exact Or.inl (hθin α (β - α) _ rfl
      (by linarith) ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).2
        (by linarith)⟩))
  · -- the interval runs from `e β = w t'` to `e α = w s'`
    have hI := isArcFrom_circArc (α := β) (L := α - β) (by linarith)
      (by rw [abs_of_neg (by linarith)]; linarith)
    rw [show β + (α - β) = α by ring, ← hes', ← het'] at hI
    have hIw : Disjoint (arcInt (circArc β (α - β))) (arc w) := by
      rw [disjoint_left]
      rintro _ ⟨τ, hτ, rfl⟩
      exact hmiss _ ⟨by nlinarith [hτ.2], by nlinarith [hτ.1]⟩
    obtain ⟨hF, hfr⟩ := face_of_untouched hwc hwi hwD h0 h1 ht'.1 hts hs'.2 hI (hsph _ _) hIw
    refine ⟨t', s', _, ht'.1, hts, hs'.2, hI, hsph _ _, hIw, ?_⟩
    refine comp_eq_of_closure hwc hC hF hpw hpC ?_
    refine frontier_subset_closure (by rw [hfr]; exact Or.inl (hθin β (α - β) _ rfl
      (by linarith) ⟨div_pos_of_neg_of_neg (by linarith) (by linarith),
        (div_lt_one_of_neg (by linarith)).2 (by linarith)⟩))

end IGBlueprint.Lib.N30_1Disk

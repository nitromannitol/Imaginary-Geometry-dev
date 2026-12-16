import IGBlueprint.Lib.N4_5B

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology

/-! # Pockets of excursions: the left side, and every component is a pocket

* `exists_pocket_left`: the pocket of a bounded excursion to the left of `0`.
* `near_gap`: points of `ℍ` just above the open gap lie inside the Jordan curve of the excursion.
-/

namespace IGBlueprint.Lib.N4_5C

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N4_5 IGBlueprint.Lib.N4_5B
open InteractingSLE.Foundations.ThetaCurve
open LQGMetric.JordanMap (IsJordanCurve)
open InteractingSLE.WangWu (jordanIn jordanOut)

local notation "QH" => QuantumZipper.H

variable {c : Curve} {u v a b : ℝ} {f : SphereMap}

section Orient

variable (h : Exc c u v a b)
  (hf : StripChart f (pt '' jordanIn (J c u v a b)) (pt a) (pt b))
  (himg : f '' closure half = pt '' (jordanIn (J c u v a b) ∪ J c u v a b))
  (hfr : f '' (closure half \ half) = pt '' J c u v a b)
include h hf himg hfr

/-- The local coordinate of the chart is holomorphic on `ℍ` and continuous up to any set of
real points. -/
theorem diff_cont (S : Set ℝ) : DifferentiableOn ℂ (localCoord f) QH ∧
    ContinuousOn (localCoord f) (QH ∪ (fun r : ℝ => (r : ℂ)) '' S) := by
  obtain ⟨⟨⟨⟨-, -, -, -, hdiff⟩, hcont⟩, -, -⟩, -⟩ := id hf
  have hne : ∀ z : ℂ, pt z ∈ closure half → f (pt z) ≠ pole := fun z hz =>
    f_ne_pole h hf himg hfr hz
  have hcl : ∀ z ∈ QH ∪ (fun r : ℝ => (r : ℂ)) '' S, pt z ∈ closure half := by
    rintro z (hz | ⟨t, -, rfl⟩)
    · exact subset_closure (pt_mem_half hz)
    · exact N9_8.realPt_mem_closure_half t
  refine ⟨fun z hz => (hdiff z (pt_mem_half hz)
    (hne z (subset_closure (pt_mem_half hz)))).differentiableWithinAt, fun z hz => ?_⟩
  have h1 : ContinuousWithinAt (f ∘ pt) (QH ∪ (fun r : ℝ => (r : ℂ)) '' S) z :=
    (hcont (pt z) (hcl z hz)).comp OnePoint.continuous_coe.continuousWithinAt hcl
  exact ContinuousAt.comp_continuousWithinAt (g := value) (f := f ∘ pt)
    (continuousAt_value (hne z (hcl z hz))) h1

theorem Fv_zero : Fv f 0 = a := by
  unfold Fv
  have : realPt 0 = pt 0 := by simp [realPt]
  rw [this, hf.1.2.1]; rfl

/-- **Orientation** for `b < a`: the left ray goes onto the real gap. -/
theorem left_to_gap (hab : b < a) : Fv f '' Side.left.ray ⊆ arcInt (σ a b) := by
  rcases dich h hf himg hfr Side.left with hγ | hσ
  swap
  · exact hσ
  exfalso
  have hw : σ a b (1 / 2) ∈ arcInt (σ a b) := ⟨1 / 2, by norm_num, rfl⟩
  obtain ⟨x, hx0, hxw⟩ := cover h hf hfr (Or.inr hw)
  have hxpos : 0 < x := by
    rcases lt_or_gt_of_ne hx0 with hn | hp
    · exact (disj_arcInt h (hγ ⟨x, mem_left_ray.2 hn, rfl⟩) (hxw ▸ hw)).elim
    · exact hp
  have hright : Fv f '' Side.right.ray ⊆ arcInt (σ a b) := by
    rcases dich h hf himg hfr Side.right with hγ' | hσ'
    · exact (disj_arcInt h (hγ' ⟨x, mem_right_ray.2 hxpos, rfl⟩) (hxw ▸ hw)).elim
    · exact hσ'
  have hreal : ∀ t ∈ Side.right.ray, ∃ r : ℝ, f (realPt t) = realPt r := by
    intro t ht
    obtain ⟨s, -, hs⟩ := hright ⟨t, ht, rfl⟩
    refine ⟨a + (b - a) * s, ?_⟩
    rw [← pt_Fv h hf himg hfr, ← hs]; rfl
  have hU : pt '' jordanIn (J c u v a b) ⊆ half := by
    rintro _ ⟨z, hz, rfl⟩; exact pt_mem_half (jordanIn_sub h hz)
  obtain ⟨α, hα, hlim⟩ := exists_calibrated hf hU hreal
  obtain ⟨hd, hc⟩ := diff_cont h hf himg hfr (Ioi 0)
  have hpos : ∀ t ∈ Ioi (0 : ℝ), ∀ᶠ z in 𝓝[QH] (t : ℂ), 0 ≤ (deriv (localCoord f) z).re :=
    fun t ht => eventually_re_nonneg hα (hlim t (mem_right_ray.2 ht))
  have hmono : ∀ y ∈ Ioo 0 x, (Fv f y).re ≤ (Fv f x).re := fun y hy =>
    re_le_of_deriv hd hc hy.2.le (fun r hr => lt_of_lt_of_le hy.1 hr.1) hpos
  have hlim0 : Tendsto (fun y => (Fv f y).re) (𝓝[>] 0) (𝓝 a) := by
    have := ((Complex.continuous_re.comp (continuous_Fv h hf himg hfr)).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
    simpa [Function.comp_def, Fv_zero h hf himg hfr] using this
  have hle : a ≤ (Fv f x).re :=
    le_of_tendsto hlim0 (by
      filter_upwards [Ioo_mem_nhdsGT hxpos] with y hy using hmono y hy)
  rw [hxw] at hle
  simp only [σ, Complex.ofReal_re] at hle
  linarith

/-- For `b < a` the right ray goes onto the open excursion arc. -/
theorem right_to_arc (hab : b < a) : Fv f '' Side.right.ray ⊆ arcInt (γ c u v) := by
  rcases dich h hf himg hfr Side.right with hγ | hσ
  · exact hγ
  exfalso
  have hw : γ c u v (1 / 2) ∈ arcInt (γ c u v) := ⟨1 / 2, by norm_num, rfl⟩
  obtain ⟨x, hx0, hxw⟩ := cover h hf hfr (Or.inl hw)
  rcases lt_or_gt_of_ne hx0 with hn | hp
  · exact disj_arcInt h (hxw ▸ hw) (left_to_gap h hf himg hfr hab ⟨x, mem_left_ray.2 hn, rfl⟩)
  · exact disj_arcInt h (hxw ▸ hw) (hσ ⟨x, mem_right_ray.2 hp, rfl⟩)

end Orient

/-- **The pocket of a bounded excursion to the left**: from `a ≤ 0` at time `u` to `b < a` at
time `v`. -/
theorem exists_pocket_left (h : Exc c u v a b) (ha : a ≤ 0) (hab : b < a) :
    ∃ p : Pocket, p.side = Side.left ∧ p.first = u ∧ p.last = v ∧
      points p.dom = jordanIn (J c u v a b) ∧ p.ofChord c := by
  have hJ := isJordan h
  obtain ⟨z₀, hz₀⟩ := (InteractingSLE.WangWu.JordanSides hJ).2.2.2.1
  have hcc : connectedComponentIn (J c u v a b)ᶜ z₀ = jordanIn (J c u v a b) :=
    connectedComponentIn_eq_jordanIn hJ hz₀
  have haJ : (a : ℂ) ∈ J c u v a b := Or.inr ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [σ]⟩
  have hbJ : (b : ℂ) ∈ J c u v a b := Or.inr ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [σ]⟩
  have hab' : (a : ℂ) ≠ b := fun he => hab.ne' (Complex.ofReal_injective he)
  obtain ⟨f, hf, himg, hfr⟩ := exists_stripChart hJ hz₀.1
    (hcc ▸ InteractingSLE.WangWu.isBounded_jordanIn hJ) haJ hbJ hab'
  rw [hcc] at hf himg
  have hR := left_to_gap h hf himg hfr hab
  have hL := right_to_arc h hf himg hfr hab
  have hreal : ∀ t ∈ Side.left.ray, ∃ r : ℝ, f (realPt t) = realPt r := by
    intro t ht
    obtain ⟨s, -, hs⟩ := hR ⟨t, ht, rfl⟩
    refine ⟨a + (b - a) * s, ?_⟩
    rw [← pt_Fv h hf himg hfr, ← hs]; rfl
  have hU : pt '' jordanIn (J c u v a b) ⊆ half := by
    rintro _ ⟨z, hz, rfl⟩; exact pt_mem_half (jordanIn_sub h hz)
  obtain ⟨α, hα, hlim⟩ := exists_calibrated hf hU hreal
  let D : Window := ⟨jordanIn (J c u v a b), InteractingSLE.WangWu.isOpen_jordanIn hJ⟩
  refine ⟨⟨Side.left, u, v, D, f, α⟩, rfl, rfl, rfl, rfl, h.u0, h.uv, h.v1.le, isComp h, ?_,
    ?_, ?_, ?_, simple_part h.simple h.u0 h.uv h.v1.le, hα, hlim⟩
  · show StripChart f (pt '' jordanIn (J c u v a b)) (c.run u) (c.run v)
    rw [h.ru, h.rv]; exact hf
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    obtain ⟨s, hs, he⟩ := hR ⟨x, hx, rfl⟩
    refine ⟨a + (b - a) * s, mem_left_ray.2 (by nlinarith [hs.1, hs.2]), ?_⟩
    show pt ((a + (b - a) * s : ℝ) : ℂ) = f (realPt x)
    rw [← pt_Fv h hf himg hfr, ← he]; rfl
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩ htr
    change f (realPt x) ∈ c.trace at htr
    obtain ⟨s, hs, he⟩ := hR ⟨x, hx, rfl⟩
    refine h.gap s hs ?_
    have : f (realPt x) = realPt (a + (b - a) * s) := by
      rw [← pt_Fv h hf himg hfr, ← he]; rfl
    rwa [this] at htr
  · show f '' Side.right.physicalRay = (c.part u v).openTrace
    rw [openTrace_part h.simple h.u0 h.uv h.v1.le]
    ext y
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      obtain ⟨s, hs, he⟩ := hL ⟨x, hx, rfl⟩
      refine ⟨s, hs, ?_⟩
      rw [← pt_Fv h hf himg hfr, ← he]
      exact (pt_g h (aff_mem' h (Ioo_subset_Icc_self hs))).symm
    · rintro ⟨s, hs, rfl⟩
      have hw : γ c u v s ∈ arcInt (γ c u v) := ⟨s, hs, rfl⟩
      obtain ⟨x, hx0, hxw⟩ := cover h hf hfr (Or.inl hw)
      rcases lt_or_gt_of_ne hx0 with hn | hp
      · exact (disj_arcInt h (hxw ▸ hw) (hR ⟨x, mem_left_ray.2 hn, rfl⟩)).elim
      · refine ⟨realPt x, ⟨x, mem_right_ray.2 hp, rfl⟩, ?_⟩
        rw [← pt_Fv h hf himg hfr, hxw]
        exact pt_g h (aff_mem' h (Ioo_subset_Icc_self hs))

/-- **Points of `ℍ` just above the open gap lie inside.** -/
theorem near_gap (h : Exc c u v a b) {x : ℂ} (hx : x ∈ arcInt (σ a b)) :
    ∃ r > 0, ∀ w ∈ ball x r, 0 < w.im → w ∈ jordanIn (J c u v a b) := by
  have hJ := isJordan h
  have hxγ : x ∉ arc (γ c u v) := notMem_arc_γ_of_arcInt h hx
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (isArc_γ h).isCompact.isClosed.isOpen_compl x hxγ
  refine ⟨r, hr, ?_⟩
  have hdis := InteractingSLE.WangWu.disjoint_jordanIn_jordanOut (J c u v a b)
  set B : Set ℂ := ball x r ∩ {w | 0 < w.im} with hB
  have hBJ : B ⊆ (J c u v a b)ᶜ := by
    rintro w ⟨hw, hwi⟩ (hγ | ⟨s, -, rfl⟩)
    · exact hball hw hγ
    · simp [σ] at hwi
  have hBpre : IsPreconnected B :=
    ((convex_ball x r).inter (convex_halfSpace_im_gt 0)).isPreconnected
  rcases subset_jordanIn_or_subset_jordanOut hJ hBpre hBJ with hi | ho
  · exact fun w hw hwi => hi ⟨hw, hwi⟩
  exfalso
  have hfr : frontier (jordanIn (J c u v a b)) = J c u v a b :=
    (InteractingSLE.WangWu.JordanSides hJ).2.2.2.2.2.2.2.1
  have hxJ : x ∈ J c u v a b := Or.inr (arcInt_subset_arc hx)
  rw [← hfr] at hxJ
  obtain ⟨w, hwi, hwd⟩ := Metric.mem_closure_iff.1 hxJ.1 r hr
  have hwb : w ∈ ball x r := by rw [mem_ball, dist_comm]; exact hwd
  have hwJ : w ∉ J c u v a b := hwi.1
  rcases lt_trichotomy w.im 0 with hn | h0 | hp
  · exact Set.disjoint_left.1 hdis hwi (lower_sub h hn)
  · have hwr : w = (w.re : ℂ) := Complex.ext (by simp) (by simp [h0])
    rw [hwr] at hwJ hwi
    exact Set.disjoint_left.1 hdis hwi (real_mem_out h hwJ)
  · exact Set.disjoint_left.1 hdis hwi (ho ⟨hwb, hp⟩)

end IGBlueprint.Lib.N4_5C

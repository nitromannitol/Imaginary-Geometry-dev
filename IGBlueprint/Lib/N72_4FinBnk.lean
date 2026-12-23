import IGBlueprint.Lib.N72_3FinCfg
import IGBlueprint.Lib.N64_8FinJor
import IGBlueprint.Lib.N46_3FinRdXTwo

/-!
# Node 72.4: the boundary of the collision disk below the foot is the old wall

`bank_a`: at a collision the logarithmic chart `E` sends the real points between `-1` and the foot to old points of the lower wall, and in decreasing order.
`in_loop`: when a univalent map has the same value at two real points, the image of an arc is a loop which has a boundary value inside.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology
open scoped Real

namespace IGBlueprint.Lib.N72_4Fin

open IGBlueprint IGBlueprint.Lib
open InteractingSLE.WangWu
open InteractingSLE.Foundations.ThetaCurve (subset_jordanIn_or_subset_jordanOut subset_jordanOut_of_not_isBounded)
open LQGMetric.JordanMap (IsJordanCurve)
open IGBlueprint.Lib.N64_8Fin (ac ht under above ac_cont ac_zero ac_one ac_H ac_im ac_inj ac_of under_conn above_conn)
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N55_1Fin (Bd)
open IGBlueprint.Lib.N72_3Fin.Cfg

theorem in_loop {F : ℂ → ℂ} (fc : ContinuousOn F {z | 0 ≤ z.im}) (fd : DifferentiableOn ℂ F H) (fi : InjOn F H) (fo : IsOpen (F '' H))
    (fr : ∀ x : ℝ, F x ∉ F '' H) {x y : ℝ} (hxy : x < y) (e : F x = F y) (hb : ¬ IsBounded (F '' above x y)) :
    IsJordanCurve ((fun s => F (ac x y s)) '' Icc 0 1) ∧ ∃ t ∈ Ioo x y, F t ∈ jordanIn ((fun s => F (ac x y s)) '' Icc 0 1) := by
  set J := (fun s => F (ac x y s)) '' Icc 0 1 with hJd
  have on : ∀ {s : ℝ}, s ∈ Icc (0:ℝ) 1 → s ∈ Ioo (0:ℝ) 1 ∨ F (ac x y s) = F x := fun {s} hs => by
    rcases hs.1.eq_or_lt with h1 | h1
    · right; rw [← h1, ac_zero]
    rcases hs.2.eq_or_lt with h2 | h2
    · right; rw [h2, ac_one, e]
    · exact Or.inl ⟨h1, h2⟩
  have hJ : IsJordanCurve J := by
    refine N74_1Jordan.jordan_of_loop (fc.comp ac_cont.continuousOn fun s hs => ac_im hxy hs) (fun s hs s' hs' es => ?_) (by simpa only [ac_zero, ac_one] using e)
    rcases hs.1.eq_or_lt with h1 | h1 <;> rcases hs'.1.eq_or_lt with h2 | h2
    · rw [← h1, ← h2]
    · rw [← h1] at es; simp only [ac_zero] at es
      exact absurd ⟨_, ac_H hxy ⟨h2, hs'.2⟩, es.symm⟩ (fr x)
    · rw [← h2] at es; simp only [ac_zero] at es
      exact absurd ⟨_, ac_H hxy ⟨h1, hs.2⟩, es⟩ (fr x)
    · exact ac_inj hxy (fi (ac_H hxy ⟨h1, hs.2⟩) (ac_H hxy ⟨h2, hs'.2⟩) es)
  have hcl : closure (jordanIn J) = jordanIn J ∪ J := by rw [closure_eq_self_union_frontier, frontier_jordanIn hJ]
  have hd := disjoint_jordanIn_jordanOut J
  have hoff : ∀ z ∈ H, z.im ≠ ht x y z.re → F z ∉ J := fun z hz hne => by
    rintro ⟨s, hs, e'⟩
    rcases on hs with h1 | h1
    · have h2 := fi (ac_H hxy h1) hz e'
      rw [← h2] at hne; exact hne rfl
    · exact fr x ⟨z, hz, e'.symm.trans h1⟩
  have hup : F '' above x y ⊆ jordanOut J := by
    refine subset_jordanOut_of_not_isBounded (above_conn.image _ (fc.mono fun z hz => hz.1.le)) ?_ hb
    rintro _ ⟨z, hz, rfl⟩; exact hoff z hz.1 hz.2.ne'
  have hdn : F '' under x y ⊆ jordanIn J := by
    have h1 : F (ac x y (1/2)) ∈ J := ⟨1/2, by constructor <;> norm_num, rfl⟩
    obtain ⟨w, ⟨z, hz, rfl⟩, hwi⟩ := mem_closure_iff_nhds.1 (mem_closure_jordanIn hJ h1) _
      (fo.mem_nhds (mem_image_of_mem F (ac_H hxy (s := 1/2) (by constructor <;> norm_num))))
    have h2 : z ∈ under x y := by
      rcases lt_trichotomy z.im (ht x y z.re) with h3 | h3 | h3
      · exact ⟨hz, h3⟩
      · obtain ⟨s, hs, rfl⟩ := ac_of hxy hz h3
        exact absurd ⟨s, Ioo_subset_Icc_self hs, rfl⟩ hwi.1
      · exact (disjoint_left.1 hd hwi (hup ⟨z, ⟨hz, h3⟩, rfl⟩)).elim
    rcases subset_jordanIn_or_subset_jordanOut hJ (under_conn.image _ (fc.mono fun z hz => hz.1.le)) (by
      rintro _ ⟨z, hz, rfl⟩; exact hoff z hz.1 hz.2.ne) with h3 | h3
    · exact h3
    · exact (disjoint_left.1 hd hwi (h3 ⟨z, h2, rfl⟩)).elim
  have hn := QuantumZipper.CA.Car.not_forall_eq_const_Ioo fd fi (fun _ _ => rfl) fc hxy (F x)
  push Not at hn
  obtain ⟨t, ht', hne⟩ := hn
  refine ⟨hJ, t, ht', ?_⟩
  have h1 : (t : ℂ) ∈ closure (under x y) := by
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    have hp : 0 < ht x y t := mul_pos (sub_pos.2 ht'.1) (sub_pos.2 ht'.2)
    refine ⟨⟨t, min (ε / 2) (ht x y t / 2)⟩, ⟨lt_min (by linarith) (by linarith), (min_le_right _ _).trans_lt (by show _ < ht x y t; linarith)⟩, ?_⟩
    rw [dist_comm, dist_eq_norm]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_self, abs_zero, sub_zero, zero_add]
    rw [abs_of_pos (lt_min (by linarith) (by linarith))]
    exact (min_le_left _ _).trans_lt (by linarith)
  have h2 : F t ∈ closure (F '' under x y) := ((fc t (by simp)).mono fun z hz => hz.1.le).mem_closure_image h1
  have h3 := closure_mono hdn h2
  rw [hcl] at h3
  refine h3.resolve_right ?_
  rintro ⟨s, hs, e'⟩
  rcases on hs with h4 | h4
  · exact fr t ⟨_, ac_H hxy h4, e'⟩
  · exact hne (e'.symm.trans h4)

/-- A line which meets a loop at one point only is not inside. -/
theorem line_out {f : ℝ → ℂ} (hf : ProperLine f) {J : Set ℂ} (hJ : IsJordanCurve J) {v : ℝ} (h : ∀ x, f x ∈ J → x = v) (x : ℝ) : f x ∉ jordanIn J := by
  have hd := disjoint_jordanIn_jordanOut J
  have key : ∀ x, x ≠ v → f x ∈ jordanOut J := fun x hx => by
    have hT : ∀ S : Set ℝ, IsPreconnected S → v ∉ S → ¬ IsBounded (f '' S) → f '' S ⊆ jordanOut J := fun S hS hv hb => by
      refine subset_jordanOut_of_not_isBounded (hS.image _ hf.cont.continuousOn) ?_ hb
      rintro _ ⟨y, hy, rfl⟩ hyJ
      exact hv (h y hyJ ▸ hy)
    rcases lt_or_gt_of_ne hx with h1 | h1
    · refine hT (Iio v) isPreconnected_Iio (lt_irrefl v) (fun hb => ?_) ⟨x, h1, rfl⟩
      obtain ⟨M, hM⟩ := hb.subset_closedBall 0
      obtain ⟨y, hy, hy'⟩ := ((hf.tendsto_norm_atBot.eventually_gt_atTop M).and (eventually_lt_atBot v)).exists
      exact absurd (mem_closedBall_zero_iff.1 (hM ⟨y, hy', rfl⟩)) (not_le.2 hy)
    · refine hT (Ioi v) isPreconnected_Ioi (lt_irrefl v) (fun hb => ?_) ⟨x, h1, rfl⟩
      obtain ⟨M, hM⟩ := hb.subset_closedBall 0
      obtain ⟨y, hy, hy'⟩ := ((hf.tendsto_norm_atTop.eventually_gt_atTop M).and (eventually_gt_atTop v)).exists
      exact absurd (mem_closedBall_zero_iff.1 (hM ⟨y, hy', rfl⟩)) (not_le.2 hy)
  intro hx
  obtain ⟨o1, -⟩ := JordanSides hJ
  have h1 : ∀ᶠ y in 𝓝 x, f y ∈ jordanIn J := hf.cont.continuousAt.eventually (o1.mem_nhds hx)
  obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff.1 h1
  obtain ⟨y, hy, hyv⟩ : ∃ y, dist y x < ε ∧ y ≠ v := by
    by_cases hv : x = v
    · refine ⟨x + ε / 2, by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by linarith)]; linarith, by rw [hv]; linarith⟩
    · exact ⟨x, by simpa using hε, hv⟩
  exact disjoint_left.1 hd (h2 hy) (key y hyv)

/-! ### The bank -/

section Bank
variable {e : Prop} {a b : Passage} {T : Set Lens} {d : InwardLift} {s : ℝ} {E : ℂ → ℂ} {Y : ℝ → ℂ} {x₀ y₀ y₁ t₁ q : ℝ}

/-- The point in turns. -/
theorem ax_mul (x : ℝ) : ax x = (x : ℂ) * (fullTurn * Complex.I) := by
  unfold ax deck; push_cast; ring

variable (h : Cy e a b T d s E Y x₀ y₀ y₁ t₁ q)
include h

theorem fr_ax (x : ℝ) : E (ax x) ∉ E '' Hl := by
  rintro ⟨z, hz, e1⟩
  obtain ⟨t, ht, e2⟩ := h.rim' x
  exact h.out z hz _ t ht (e1.trans e2)

theorem ax_low {x : ℝ} (hx : x < q) (h0 : x < 0) : ax x ∈ downSet (Fl a b E y₁ q) :=
  h.low_f (by rw [ax_re]) (by rw [ax_im]; exact mul_neg_of_pos_of_neg ft_pos h0) fun _ => by rw [ax_im]; exact mul_lt_mul_of_pos_left hx ft_pos

/-- The boundary point is an old point of the lower wall. -/
theorem bank_mem {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) q) : ∃ v ≥ y₁, E (ax x) = a.pos v := by
  have hq := h.hq.2
  have h0 : x < 0 := hx.2.trans hq
  obtain ⟨t, ht, e1⟩ := h.rim x 0 ⟨by push_cast; linarith [hx.1], by push_cast; exact h0.le⟩
  have e2 : E (ax x) = d.L t := by rw [e1]; simp [deck]
  have hlow := ax_low h hx.2 h0
  obtain ⟨-, o2, -⟩ := h.line_f.sides
  obtain ⟨-, a2, a3, a4, -⟩ := h.la.sides
  have hBd := h.sf.band t
  have hnup : d.L t ∉ upSet a.pos := fun hup => by
    obtain ⟨a1, -⟩ := h.la.sides
    have hc : Tendsto E (𝓝[Hl] (ax x)) (𝓝 (E (ax x))) := (h.cE (ax x) (by show (ax x).re ≤ 0; rw [ax_re])).mono_left (nhdsWithin_mono _ fun z (hz : z.re < 0) => (hz.le : z.re ≤ 0))
    have hne : (𝓝[Hl] (ax x)).NeBot := by
      refine mem_closure_iff_nhdsWithin_neBot.1 ?_
      have : closure Hl = {z : ℂ | z.re ≤ 0} := Complex.closure_setOfPred_re_lt 0
      rw [this]; show (ax x).re ≤ 0; rw [ax_re]
    rw [e2] at hc
    have w1 : ∀ᶠ z in 𝓝[Hl] (ax x), z ∈ downSet (Fl a b E y₁ q) := mem_nhdsWithin_of_mem_nhds (o2.mem_nhds hlow)
    have w2 : ∀ᶠ z in 𝓝[Hl] (ax x), z ∈ Hl := self_mem_nhdsWithin
    obtain ⟨z, h1, h2, h3⟩ := ((hc.eventually (a1.mem_nhds hup)).and (w1.and w2)).exists
    exact disjoint_left.1 a3 h1 ((h.side_f h3).1 h2)
  obtain ⟨v, hv⟩ := N29_5Fin.mem_range_of_notMem h.la hnup hBd.1
  exact ⟨v, (h.old_a v).1 ⟨t, ht, hv.symm⟩, e2.trans hv.symm⟩

theorem bank_loc {m : ℝ} (hm : m ∈ Ioo (-1 : ℝ) q) : ∃ δ > 0, InjOn (fun x : ℝ => E (ax x)) (Icc (m - δ) (m + δ)) := by
  have hq := h.hq.2
  have hft := ft_pos
  obtain ⟨-, o2, -⟩ := h.line_f.sides
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.1 o2 _ (ax_low h hm.2 (hm.2.trans hq))
  set δ := min (min 1 (R / (4 * fullTurn))) (min ((m + 1) / 2) ((q - m) / 2)) with hδ
  have d1 : δ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have d2 : δ ≤ R / (4 * fullTurn) := (min_le_left _ _).trans (min_le_right _ _)
  have d3 : δ ≤ (m + 1) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have d4 : δ ≤ (q - m) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hδ0 : 0 < δ := lt_min (lt_min one_pos (by positivity)) (lt_min (by linarith [hm.1]) (by linarith [hm.2]))
  have hd2 : 4 * fullTurn * δ ≤ R := by rw [le_div_iff₀ (by positivity)] at d2; linarith
  refine ⟨δ, hδ0, ?_⟩
  set F : ℂ → ℂ := fun z => E (z * (fullTurn * Complex.I)) with hF
  have hFx : ∀ x : ℝ, F x = E (ax x) := fun x => by rw [ax_mul]
  have hH : ∀ {z : ℂ}, z ∈ H ↔ z * (fullTurn * Complex.I) ∈ Hl := fun {z} => by rw [← sc_H, sc_back]
  have hFH : F '' H = E '' Hl := by
    ext w; constructor
    · rintro ⟨z, hz, rfl⟩; exact ⟨_, hH.1 hz, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      refine ⟨sc z, sc_H.2 hz, ?_⟩
      show E (sc z * _) = _
      congr 1; exact div_mul_cancel₀ _ ci_ne
  have fc : ContinuousOn F {z | 0 ≤ z.im} := h.cE.comp (by fun_prop) fun z hz => by
    show (z * _).re ≤ 0; rw [bk_re]; have : 0 ≤ z.im := hz; nlinarith
  have fd : DifferentiableOn ℂ F H := h.hol.comp (by fun_prop) fun z hz => hH.1 hz
  have fi : InjOn F H := fun z hz w hw e1 => mul_right_cancel₀ ci_ne (h.inj _ (hH.1 hz) _ (le_of_lt (hH.1 hw)) e1)
  have fr : ∀ x : ℝ, F x ∉ F '' H := fun x => by rw [hFx, hFH]; exact fr_ax h x
  have hreal : ∀ x ∈ Icc (m - δ) (m + δ), x ∈ Ioo (-1 : ℝ) q := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have key : ∀ x ∈ Icc (m - δ) (m + δ), ∀ y ∈ Icc (m - δ) (m + δ), x < y → E (ax x) ≠ E (ax y) := fun x hx y hy hxy e1 => by
    have hun : ¬ IsBounded (F '' above x y) := fun hb => by
      obtain ⟨M, hM⟩ := hb.subset_closedBall 0
      obtain ⟨R₁, hR₁⟩ := h.far (s := s)
      obtain ⟨R₂, hR₂⟩ := h.high (-(fullTurn * ((y - x) ^ 2 / 4)))
      set u : ℂ := ((min (min R₁ R₂) 0 - |M| - 1 : ℝ) : ℂ)
      have hu : u.re = min (min R₁ R₂) 0 - |M| - 1 := Complex.ofReal_re _
      have m1 := min_le_left (min R₁ R₂) 0
      have m2 := min_le_right (min R₁ R₂) 0
      obtain ⟨z, hz, hzu⟩ := hR₁ u (by rw [hu]; linarith [min_le_left R₁ R₂, abs_nonneg M])
      have h1 := hR₂ z (le_of_lt hz) (by rw [hzu, hu]; linarith [min_le_right R₁ R₂, abs_nonneg M])
      have h2 : ht x y (sc z).re < (sc z).im := by
        refine (N64_8Fin.ht_le _).trans_lt ?_
        rw [sc_im, lt_div_iff₀ hft]; linarith
      have h3 := hM ⟨sc z, ⟨sc_H.2 hz, h2⟩, rfl⟩
      rw [show F (sc z) = E z from congrArg E (div_mul_cancel₀ _ ci_ne), hzu, mem_closedBall_zero_iff] at h3
      have h4 := (Complex.abs_re_le_norm u).trans h3
      rw [hu, abs_le] at h4
      linarith [h4.1, le_abs_self M]
    obtain ⟨hloop, t, ht, hin⟩ := in_loop fc fd fi (by rw [hFH]; exact h.open_U) fr hxy (by rw [hFx, hFx, e1]) hun
    obtain ⟨v, -, hv⟩ := bank_mem h (hreal t ⟨hx.1.trans ht.1.le, ht.2.le.trans hy.2⟩)
    obtain ⟨v', -, hv'⟩ := bank_mem h (hreal x hx)
    rw [hFx, hv] at hin
    refine line_out h.la hloop (v := v') ?_ v hin
    rintro u ⟨r, hr, e2⟩
    rcases hr.1.eq_or_lt with h1 | h1
    · simp only [← h1, ac_zero, hFx, hv'] at e2; exact h.la.inj e2.symm
    rcases hr.2.eq_or_lt with h2 | h2
    · simp only [h2, ac_one, hFx, ← e1, hv'] at e2; exact h.la.inj e2.symm
    exfalso
    have h3 := hH.1 (ac_H hxy ⟨h1, h2⟩)
    have h4 : ac x y r * (fullTurn * Complex.I) ∈ downSet (Fl a b E y₁ q) := by
      refine hball ?_
      rw [mem_ball, dist_eq_norm, ax_mul, ← sub_mul, norm_mul]
      have n1 : ‖(fullTurn * Complex.I : ℂ)‖ = fullTurn := by simp [abs_of_pos hft]
      have n2 : ‖ac x y r - m‖ ≤ 2 * δ := by
        refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
        have hyx : 0 < y - x := sub_pos.2 hxy
        have e3 : (ac x y r - m).re = x + r * (y - x) - m := by simp [ac]
        have e4 : (ac x y r - m).im = N64_8Fin.ht x y (x + r * (y - x)) := by simp [ac]
        have k1 : 0 < N64_8Fin.ht x y (x + r * (y - x)) := ac_H hxy ⟨h1, h2⟩
        have k2 := N64_8Fin.ht_le (x := x) (y := y) (x + r * (y - x))
        have k3 : y - x ≤ 2 * δ := by linarith [hx.1, hy.2]
        have k4 : r * (y - x) ≤ y - x := mul_le_of_le_one_left hyx.le h2.le
        have k5 : 0 < r * (y - x) := mul_pos h1 hyx
        have k6 : |x + r * (y - x) - m| ≤ δ := abs_le.2 ⟨by linarith [hx.1], by linarith [hy.2]⟩
        rw [e3, e4, abs_of_pos k1]
        nlinarith
      rw [n1]
      nlinarith [mul_le_mul_of_nonneg_right n2 hft.le]
    have h5 := (h.side_f h3).1 h4
    rw [show E (ac x y r * (fullTurn * Complex.I)) = a.pos u from e2] at h5
    exact (N29_5Fin.range_notMem_sides h.la u).2 h5
  intro x hx y hy e1
  rcases lt_trichotomy x y with h1 | h1 | h1
  · exact absurd e1 (key x hx y hy h1)
  · exact h1
  · exact absurd e1.symm (key y hy x hx h1)

omit h in
theorem ax_cts : Continuous ax := by unfold ax deck; fun_prop

/-- **The bank below the foot.** -/
theorem bank_a : ∃ v : ℝ → ℝ, ContinuousOn v (Ioo (-1) q) ∧ StrictAntiOn v (Ioo (-1) q) ∧ ∀ x ∈ Ioo (-1 : ℝ) q, y₁ ≤ v x ∧ E (ax x) = a.pos (v x) := by
  have hq := h.hq
  choose! v hv1 hv2 using fun x (hx : x ∈ Ioo (-1 : ℝ) q) => bank_mem h hx
  have hemb := N29_9Fin.line_embedding h.la
  have hEc : Continuous fun x : ℝ => E (ax x) := continuousOn_univ.1 (h.cE.comp ax_cts.continuousOn fun x _ => by show (ax x).re ≤ 0; rw [ax_re])
  have hvc : ContinuousOn v (Ioo (-1) q) := by
    rw [hemb.isInducing.continuousOn_iff]
    exact hEc.continuousOn.congr fun x hx => (hv2 x hx).symm
  have hvi : InjOn v (Ioo (-1) q) := by
    have hloc : ∀ m ∈ Ioo (-1 : ℝ) q, N46_3Fin.RdX.Lnj v m := fun m hm => by
      obtain ⟨δ, hδ, hi⟩ := bank_loc h hm
      refine ⟨min δ (min ((m + 1) / 2) ((q - m) / 2)), lt_min hδ (lt_min (by linarith [hm.1]) (by linarith [hm.2])), fun x hx y hy e1 => ?_⟩
      set δ' := min δ (min ((m + 1) / 2) ((q - m) / 2)) with hδ'
      have d1 : δ' ≤ δ := min_le_left _ _
      have d2 : δ' ≤ (m + 1) / 2 := (min_le_right _ _).trans (min_le_left _ _)
      have d3 : δ' ≤ (q - m) / 2 := (min_le_right _ _).trans (min_le_right _ _)
      have k : ∀ x ∈ Icc (m - δ') (m + δ'), x ∈ Ioo (-1 : ℝ) q := fun x hx => ⟨by linarith [hx.1, hm.1], by linarith [hx.2, hm.2]⟩
      refine hi ⟨by linarith [hx.1], by linarith [hx.2]⟩ ⟨by linarith [hy.1], by linarith [hy.2]⟩ ?_
      show E (ax x) = E (ax y)
      rw [hv2 x (k x hx), hv2 y (k y hy), e1]
    have key : ∀ x ∈ Ioo (-1 : ℝ) q, ∀ y ∈ Ioo (-1 : ℝ) q, x < y → v x ≠ v y := fun x hx y hy hxy e1 => by
      have hsub : Icc x y ⊆ Ioo (-1) q := fun t ht => ⟨hx.1.trans_le ht.1, ht.2.trans_lt hy.2⟩
      obtain ⟨c, hcI, hext⟩ := exists_isLocalExtr_Ioo hxy (hvc.mono hsub) e1
      have hc := hsub (Ioo_subset_Icc_self hcI)
      have hg : ∀ᶠ t in 𝓝 c, ContinuousAt v t := by
        filter_upwards [Ioo_mem_nhds hc.1 hc.2] with t ht using hvc.continuousAt (Ioo_mem_nhds ht.1 ht.2)
      rcases hext with h1 | h1
      · refine N46_3Fin.RdX.no_extr (g := fun t => -v t) (c := c) (hg.mono fun t ht => ht.neg) ?_ h1.neg
        obtain ⟨δ, hδ, hi⟩ := hloc c hc
        exact ⟨δ, hδ, fun x hx y hy e2 => hi hx hy (neg_injective e2)⟩
      · exact N46_3Fin.RdX.no_extr hg (hloc c hc) h1
    intro x hx y hy e1
    rcases lt_trichotomy x y with h1 | h1 | h1
    · exact absurd e1 (key x hx y hy h1)
    · exact h1
    · exact absurd e1.symm (key y hy x hx h1)
  refine ⟨v, hvc, ?_, fun x hx => ⟨hv1 x hx, hv2 x hx⟩⟩
  rcases hvc.strictMonoOn_of_injOn_Ioo hq.1 hvi with hm | hm
  · exfalso
    -- the values near the foot tend to the least one
    have hqE : E (ax q) = a.pos y₁ := by rw [← h.Yt, h.tim _ h.t1.le, h.Lt]
    have hlim : Tendsto (fun x => a.pos (v x)) (𝓝[<] q) (𝓝 (a.pos y₁)) := by
      have h1 : Tendsto (fun x : ℝ => E (ax x)) (𝓝[<] q) (𝓝 (a.pos y₁)) := hqE ▸ (hEc.tendsto q).mono_left nhdsWithin_le_nhds
      refine h1.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT hq.1] with x hx using hv2 x hx
    have hlim' : Tendsto v (𝓝[<] q) (𝓝 y₁) := hemb.isInducing.tendsto_nhds_iff.2 hlim
    obtain ⟨m, hm1⟩ := exists_between hq.1
    obtain ⟨m', hm2⟩ := exists_between hm1.2
    have hmI : m ∈ Ioo (-1) q := hm1
    have hmI' : m' ∈ Ioo (-1) q := ⟨hm1.1.trans hm2.1, hm2.2⟩
    have h2 : v m' ≤ y₁ := ge_of_tendsto hlim' (by
      filter_upwards [Ioo_mem_nhdsLT hm2.2] with x hx using (hm hmI' ⟨hmI'.1.trans hx.1, hx.2⟩ hx.1).le)
    exact absurd (hm hmI hmI' hm2.1) (not_lt.2 (h2.trans (hv1 m hmI)))
  · exact hm

/-- The bank in the sheet `j`. -/
theorem bank_deck {v : ℝ → ℝ} (hv : ∀ x ∈ Ioo (-1 : ℝ) q, y₁ ≤ v x ∧ E (ax x) = a.pos (v x)) (j : ℤ) {x : ℝ} (hx : x ∈ Ioo ((j : ℝ) - 1) (j + q)) :
    E (ax x) = deck j (a.pos (v (x - j))) := by
  have h1 := hv (x - j) ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rw [← h1.2, ← h.per, ax_deck, sub_add_cancel]

end Bank

end IGBlueprint.Lib.N72_4Fin

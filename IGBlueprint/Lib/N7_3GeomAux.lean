import IGBlueprint.Lib.N7_3GeomBase
import IGBlueprint.Lib.N1_1Prefix
import IGBlueprint.Lib.N17_2Window

/-! # Node 7.3, Module 3: facts shared by the cursor steps

* `cum_eq_zero_of_lt_site`: the partial sum on a side is constant before the first nonzero site.
* `heights_eventually_eq`: the boundary heights are locally constant off the marks.
* `origin_mem_physicalRay`: if `f` maps the ray of `s` into the physical ray and is continuous at
  the origin, then `f 0` lies on the physical ray unless it is `0` or the pole.
* `exists_run_eq`: an injective path is visited by the run of its curve at an interior time.
  `Curve.run` uses the clock of the curve, so the time is not the parameter of the path.
* `heights_side`: the boundary height at an unmarked point of the ray of `s`.
* `mem_alongRay_map_trace`: points of the image of the terminal ray. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N7_3Geometry

open IGBlueprint InteractingSLE LQGMetric
open IGBlueprint.Lib IGBlueprint.Lib.N7_3Base IGBlueprint.Lib.N7_2Algebra

theorem cum_eq_zero_of_lt_site {w : Word} (hw : w.ordered) (s : Side) {t : ℝ} (ht : 0 ≤ t)
    (hlt : ∀ m ∈ w.sites s ∩ s.ray, t < |m|) : w.cum s t = w.cum s 0 := by
  unfold Word.cum
  refine Finset.sum_congr rfl fun i _ => ?_
  have hiff : |((w.atSide s).get i).1| ≤ t ↔ |((w.atSide s).get i).1| ≤ 0 := by
    refine ⟨fun hle => ?_, fun hle => hle.trans ht⟩
    by_contra hpos
    have hne : ((w.atSide s).get i).1 ≠ 0 := fun h0 => hpos (by rw [h0, abs_zero])
    have hray : ((w.atSide s).get i).1 ∈ s.ray := by
      cases s
      · have h1 : ((w.atSide .left).get i).1 ≤ 0 := hw.2.1 i
        have h2 : ((w.atSide .left).get i).1 < 0 := lt_of_le_of_ne h1 hne
        show 0 < (-1 : ℝ) * ((w.atSide .left).get i).1
        linarith
      · have h1 : 0 ≤ ((w.atSide .right).get i).1 := hw.2.2.2 i
        have h2 : 0 < ((w.atSide .right).get i).1 := lt_of_le_of_ne h1 hne.symm
        show 0 < (1 : ℝ) * ((w.atSide .right).get i).1
        linarith
    exact absurd hle (not_le.2 (hlt _ ⟨⟨((w.atSide s).get i).2, List.get_mem _ _⟩, hray⟩))
  simp only [hiff]

theorem heights_eventually_eq (w : Word) (k : ℝ) {r : ℝ} (hr : r ∉ w.marks) :
    ∀ᶠ y in 𝓝 r, w.heights k y = w.heights k r := by
  have key : ∀ m : ℝ, r ≠ m → ∀ᶠ y in 𝓝 r, (y < m ↔ r < m) ∧ (m ≤ y ↔ m ≤ r) := by
    intro m hm
    rcases lt_or_gt_of_ne hm with h | h
    · filter_upwards [gt_mem_nhds h] with y hy
      exact ⟨iff_of_true hy h, iff_of_false (not_le.2 hy) (not_le.2 h)⟩
    · filter_upwards [lt_mem_nhds h] with y hy
      exact ⟨iff_of_false (not_lt.2 hy.le) (not_lt.2 h.le), iff_of_true hy.le h.le⟩
  have h0 := key 0 fun h => hr (Or.inl h)
  have hL := eventually_all.2 fun i => key (w.xL i) fun h => hr (Or.inr (Or.inl ⟨i, h.symm⟩))
  have hR := eventually_all.2 fun j => key (w.xR j) fun h => hr (Or.inr (Or.inr ⟨j, h.symm⟩))
  filter_upwards [h0, hL, hR] with y h0 hL hR
  have hL' := fun i => (hL i).1
  have hR' := fun j => (hR j).2
  simp only [Word.heights, InteractingSLE.forceBoundaryData, h0.1, hL', hR']

theorem origin_mem_physicalRay {f : SphereMap} {s : Side} (hcont : ContinuousOn f (closure half))
    (hs_ray : ∀ x : ℝ, 0 < s.sign * x → f (realPt x) ∈ s.physicalRay)
    (hne_p : f (pt 0) ≠ pole) (hne_0 : f (pt 0) ≠ pt 0) : f (pt 0) ∈ s.physicalRay := by
  let a : ℕ → ℝ := fun n => s.sign * (1 / ((n : ℝ) + 1))
  have ha_pos : ∀ n, 0 < s.sign * a n := fun n => by
    show 0 < s.sign * (s.sign * (1 / ((n : ℝ) + 1)))
    rw [← mul_assoc, N4_5G.sign_sq, one_mul]; positivity
  have ha : Tendsto a atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul s.sign
    rwa [mul_zero] at h
  have hpt : Tendsto (fun n => realPt (a n)) atTop (𝓝[closure half] (pt 0)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => N4_5J.realPt_mem_closure _⟩
    have h := (N4_5ZE.continuous_realPt.tendsto 0).comp ha
    have h00 : realPt 0 = pt 0 := by simp [realPt]
    rw [h00] at h
    exact h
  have h0cl : pt 0 ∈ closure half := by
    have h := N4_5J.realPt_mem_closure 0
    have h00 : realPt 0 = pt 0 := by simp [realPt]
    rwa [h00] at h
  have hv : Tendsto (fun n => value (f (realPt (a n)))) atTop (𝓝 (value (f (pt 0)))) :=
    (N4_5.continuousAt_value hne_p).tendsto.comp ((hcont _ h0cl).tendsto.comp hpt)
  have hon : ∀ n, (value (f (realPt (a n)))).im = 0 ∧
      0 ≤ s.sign * (value (f (realPt (a n)))).re := fun n => by
    obtain ⟨b, hb, hbe⟩ := hs_ray (a n) (ha_pos n)
    have hval : value (f (realPt (a n))) = (b : ℂ) := by rw [← hbe]; rfl
    rw [hval]
    have hb' : 0 < s.sign * b := hb
    exact ⟨Complex.ofReal_im b, by rw [Complex.ofReal_re]; exact hb'.le⟩
  have him : (value (f (pt 0))).im = 0 :=
    tendsto_nhds_unique ((Complex.continuous_im.tendsto _).comp hv)
      (tendsto_const_nhds.congr fun n => ((hon n).1).symm)
  have hre : 0 ≤ s.sign * (value (f (pt 0))).re :=
    ge_of_tendsto' (((Complex.continuous_re.tendsto _).comp hv).const_mul s.sign) fun n => (hon n).2
  have heq : f (pt 0) = realPt (value (f (pt 0))).re := by
    have h1 : (((value (f (pt 0))).re : ℝ) : ℂ) = value (f (pt 0)) :=
      Complex.ext (Complex.ofReal_re _) (by rw [Complex.ofReal_im, him])
    show f (pt 0) = pt (((value (f (pt 0))).re : ℝ) : ℂ)
    rw [h1, N17_2Chart.pt_value hne_p]
  have hre0 : (value (f (pt 0))).re ≠ 0 := fun h0 => hne_0 (by rw [heq, h0]; simp [realPt])
  refine ⟨(value (f (pt 0))).re, ?_, heq.symm⟩
  exact lt_of_le_of_ne hre (mul_ne_zero (N4_5G.sign_ne s) hre0).symm

theorem exists_run_eq {p : RawCurve} (hp : Function.Injective p) {u : unitInterval}
    (hu : (u : ℝ) ∈ Ioo (0 : ℝ) 1) : ∃ t ∈ Ioo (0 : ℝ) 1, (Curve.ofRaw p).run t = p u := by
  have h : p u ∈ (Curve.ofRaw p).openTrace := by
    rw [N4_5B.openTrace_ofRaw hp]
    exact ⟨u, hu, rfl⟩
  exact h

theorem abs_eq_sign_mul {s : Side} {x : ℝ} (h : 0 < s.sign * x) : |x| = s.sign * x := by
  cases s
  · have h1 : 0 < (-1 : ℝ) * x := h
    show |x| = (-1 : ℝ) * x
    rw [abs_of_neg (by linarith)]; ring
  · have h1 : 0 < (1 : ℝ) * x := h
    show |x| = (1 : ℝ) * x
    rw [abs_of_pos (by linarith)]; ring

theorem heights_side {w : Word} (hw : w.ordered) (k : ℝ) {s : Side} {r : ℝ}
    (h : 0 < s.sign * r) (hr : r ∉ w.marks) :
    w.heights k r = s.sign * lam k * (1 + w.cum s |r|) := by
  rw [N7_3Pocket.heights_of_unmarked_cum hw k hr]
  cases s
  · have h1 : 0 < (-1 : ℝ) * r := h
    rw [if_pos (by linarith)]
    show _ = (-1 : ℝ) * lam k * _
    ring
  · have h1 : 0 < (1 : ℝ) * r := h
    rw [if_neg (by linarith)]
    show _ = (1 : ℝ) * lam k * _
    ring

theorem im_vert (x ε : ℝ) : ((x : ℂ) + (ε : ℂ) * Complex.I).im = ε := by simp

theorem mem_H_vert (x : ℝ) {ε : ℝ} (h : 0 < ε) :
    (x : ℂ) + (ε : ℂ) * Complex.I ∈ QuantumZipper.H := by
  show 0 < ((x : ℂ) + (ε : ℂ) * Complex.I).im
  rwa [im_vert]

theorem alongRay_map_start {s : Side} {f : SphereMap} (hf : ContinuousOn f (closure half)) :
    ((alongRay s).map f).start = f (pt 0) := by
  rw [N17_2Chart.map_eq isClosed_closure.isCompact (N7_3Base.alongRay_trace_subset s) hf,
    N4_3Rep.start_ofRaw]
  have h : (alongRay s).rep 0 = pt 0 :=
    (N1_2.run_eq_rep (alongRay s) 0).symm.trans (N7_3Base.alongRay_start s)
  exact congrArg f h

theorem mem_alongRay_map_trace {s : Side} {f : SphereMap} (hf : ContinuousOn f (closure half))
    {q : Sph} (hq : q ∈ ((alongRay s).map f).trace) :
    q = f (pt 0) ∨ q = f pole ∨ ∃ r ∈ s.ray, q = f (realPt r) := by
  rw [N7_3Base.curve_trace_map isClosed_closure.isCompact hf (N7_3Base.alongRay_trace_subset s),
    N7_3Base.alongRay_eq_ofRaw, N4_1.trace_ofRaw] at hq
  obtain ⟨_, ⟨u, rfl⟩, rfl⟩ := hq
  by_cases hlt : (u : ℝ) < 1
  · have hru : N7_3Base.rawAlongRay s u = realPt (s.sign * (u : ℝ) / (1 - (u : ℝ))) := if_pos hlt
    rw [hru]
    rcases eq_or_lt_of_le u.2.1 with h0 | h0
    · left; rw [← h0]; simp [realPt]
    · refine Or.inr (Or.inr ⟨_, ?_, rfl⟩)
      show 0 < s.sign * (s.sign * (u : ℝ) / (1 - (u : ℝ)))
      rw [mul_div_assoc', ← mul_assoc, N4_5G.sign_sq, one_mul]
      exact div_pos h0 (sub_pos.2 hlt)
  · have hru : N7_3Base.rawAlongRay s u = pole := if_neg hlt
    rw [hru]; exact Or.inr (Or.inl rfl)

theorem comp_translate_realPt (f : SphereMap) (x r : ℝ) :
    (f ∘ translate (x : ℂ)) (realPt r) = f (realPt (r + x)) := by
  show f (pt ((r : ℂ) + (x : ℂ))) = f (pt ((r + x : ℝ) : ℂ))
  rw [Complex.ofReal_add]

theorem localCoord_translate (f : SphereMap) (x : ℝ) (z : ℂ) :
    localCoord (f ∘ translate (x : ℂ)) z = localCoord f (z + (x : ℂ)) := rfl

theorem add_real_mem_H (x : ℝ) {z : ℂ} (hz : z ∈ QuantumZipper.H) :
    z + (x : ℂ) ∈ QuantumZipper.H := by
  have h : 0 < z.im := hz
  show 0 < (z + (x : ℂ)).im
  rwa [Complex.add_im, Complex.ofReal_im, add_zero]

theorem eventually_shift {P : ℝ → Prop} {r x : ℝ} (h : ∀ᶠ y in 𝓝 r, P y) :
    ∀ᶠ z in 𝓝 (r + x), P (z - x) :=
  ((continuous_sub_right x).tendsto' (r + x) r (add_sub_cancel_right r x)).eventually h

theorem eventually_mul_between {a b r : ℝ} (h1 : 0 < a * r) (h2 : a * r < b) :
    ∀ᶠ z in 𝓝 r, 0 < a * z ∧ a * z < b :=
  (continuous_const_mul a).continuousAt.preimage_mem_nhds (Ioo_mem_nhds h1 h2)

theorem wall_val_eventually_eq (u : Wall) {r : ℝ} (hr : r ∉ u.steps.map Prod.fst) :
    ∀ᶠ v in 𝓝 r, v ∉ u.steps.map Prod.fst ∧ u.val v = u.val r := by
  have hfin : {v : ℝ | v ∈ u.steps.map Prod.fst}.Finite := List.finite_toSet _
  have hiff : ∀ᶠ v in 𝓝 r, ∀ i, (u.pos i ≤ v ↔ u.pos i ≤ r) := by
    refine eventually_all.2 fun i => ?_
    have hne : r ≠ u.pos i := fun h =>
      hr (h ▸ List.mem_map.2 ⟨u.steps.get i, List.get_mem _ _, rfl⟩)
    rcases lt_or_gt_of_ne hne with h | h
    · filter_upwards [gt_mem_nhds h] with v hv
      exact iff_of_false (not_le.2 hv) (not_le.2 h)
    · filter_upwards [lt_mem_nhds h] with v hv
      exact iff_of_true hv.le h.le
  filter_upwards [hfin.isClosed.isOpen_compl.mem_nhds hr, hiff] with v hv hv'
  refine ⟨hv, ?_⟩
  unfold Wall.val
  simp only [hv']

theorem continuousAt_abs_re_chart {f : SphereMap} (hf : ContinuousOn f (closure half)) {r : ℝ}
    (hne : f (realPt r) ≠ pole) :
    ContinuousAt (fun z : ℝ => |(value (f (realPt z))).re|) r := by
  have h1 : Continuous fun z : ℝ => f (realPt z) :=
    hf.comp_continuous N4_5ZE.continuous_realPt N4_5J.realPt_mem_closure
  have h2 : ContinuousAt (fun z : ℝ => value (f (realPt z))) r :=
    ContinuousAt.comp (f := fun z : ℝ => f (realPt z)) (N4_5.continuousAt_value hne) h1.continuousAt
  have h3 : ContinuousAt (fun z : ℝ => (value (f (realPt z))).re) r :=
    ContinuousAt.comp (f := fun z : ℝ => value (f (realPt z))) Complex.continuous_re.continuousAt h2
  exact h3.abs

theorem retained_bank {c : Curve} {s : Side} (hs : c.Simple) (hc : halfChord c)
    (hdisj : Disjoint c.trace s.opp.physicalRay) :
    bank (incident c s.opp.sign).chart s = c.openTrace := by
  have hfp := N7_3ActiveStep.full_ray_pocket_ext hs hc hdisj
  have h1 := hfp.2.1.2.2.2.2.2.2.2.1
  simpa [hfp.2.2.1, Side.opp_opp, Pocket.arc, hfp.2.2.2.2.1, hfp.2.2.2.2.2.1,
    N1_1.part_zero_one] using h1

theorem exists_pos_lt_lt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : ∃ e : ℝ, 0 < e ∧ e < a ∧ e < b := by
  have h := lt_min ha hb
  exact ⟨min a b / 2, half_pos h, (half_lt_self h).trans_le (min_le_left _ _),
    (half_lt_self h).trans_le (min_le_right _ _)⟩

theorem cum_eq_zero_of_lt_sites {w : Word} {s : Side} {t : ℝ} (h : ∀ m ∈ w.sites s, t < |m|) :
    w.cum s t = 0 := by
  unfold Word.cum
  exact Finset.sum_eq_zero fun i _ =>
    if_neg (not_le.2 (h _ ⟨((w.atSide s).get i).2, List.get_mem _ _⟩))

theorem site_facts {w : Word} (hw : w.ordered) {s : Side} {m : ℝ} (hm : m ∈ w.sites s) :
    m ∈ w.marks ∧ |m| = s.sign * m := by
  obtain ⟨b, hb⟩ := hm
  cases s
  · have hb' : (m, b) ∈ w.left := hb
    obtain ⟨i, hi⟩ := List.mem_iff_get.1 hb'
    have hx : w.xL i = m := congrArg Prod.fst hi
    refine ⟨Or.inr (Or.inl ⟨i, hx⟩), ?_⟩
    have h0 : m ≤ 0 := hx ▸ hw.2.1 i
    show |m| = (-1 : ℝ) * m
    rw [abs_of_nonpos h0]; ring
  · have hb' : (m, b) ∈ w.right := hb
    obtain ⟨i, hi⟩ := List.mem_iff_get.1 hb'
    have hx : w.xR i = m := congrArg Prod.fst hi
    refine ⟨Or.inr (Or.inr ⟨i, hx⟩), ?_⟩
    have h0 : 0 ≤ m := hx ▸ hw.2.2.2 i
    show |m| = (1 : ℝ) * m
    rw [abs_of_nonneg h0]; ring

/-- The forward flow on a real ray reflects the order of the endpoints. -/
theorem forward_side_order {W : ℝ → ℝ} (hW : Continuous W) (h0 : W 0 = 0) {T : ℝ} (hT : 0 ≤ T)
    {s : Side} {y₁ y₂ x₁ x₂ : ℝ} (h1 : y₁ ∈ s.ray) (h2 : y₂ ∈ s.ray) {u v : ℝ → ℂ}
    (hu : QuantumZipper.IsForwardSol W (y₁ : ℂ) T u) (hv : QuantumZipper.IsForwardSol W (y₂ : ℂ) T v)
    (e1 : (u T).re = x₁) (e2 : (v T).re = x₂) (hx : s.sign * x₁ < s.sign * x₂) :
    s.sign * y₁ < s.sign * y₂ := by
  by_contra hle
  rcases eq_or_lt_of_le (not_lt.1 hle) with heq | hlt
  · have hy : y₂ = y₁ := mul_left_cancel₀ (N4_5G.sign_ne s) heq
    subst hy
    have hfu := QuantumZipper.F1.fwdMap_eq_of_isForwardSol hu ⟨hT, le_rfl⟩
    have hfv := QuantumZipper.F1.fwdMap_eq_of_isForwardSol hv ⟨hT, le_rfl⟩
    rw [← e1, ← e2, ← hfu, ← hfv] at hx
    exact lt_irrefl _ hx
  · have habs : |y₂| < |y₁| := by rwa [abs_eq_sign_mul h1, abs_eq_sign_mul h2]
    have h := N7_3Pocket.forward_real_order hW h0 hT h2 h1 hv hu habs
    rw [e1, e2] at h
    exact lt_asymm h hx

/-- A preconnected part of the trace of a simple curve with two points is visited during a whole
interval of times. -/
theorem exists_run_interval {d : Curve} (hd : d.Simple) {K : Set Sph} (hK : IsPreconnected K)
    (hsub : K ⊆ d.trace) {p q : Sph} (hp : p ∈ K) (hq : q ∈ K) (hpq : p ≠ q) :
    ∃ t ∈ Ioo (0 : ℝ) 1, ∀ᶠ r in 𝓝 t, d.run r ∈ K := by
  let g : Icc (0 : ℝ) 1 → Sph := fun r => d.run r.1
  have hgc : Continuous g := (N17_2Window.continuous_run d).comp continuous_subtype_val
  have hgi : Function.Injective g := fun a b h => Subtype.ext (hd a.2 b.2 h)
  have hsub' : K ⊆ range g := fun z hz => by
    obtain ⟨t, ht, htz⟩ := hsub hz
    exact ⟨⟨t, ht⟩, htz⟩
  have hpre : IsPreconnected (g ⁻¹' K) := hK.preimage_of_isClosedMap hgi hgc.isClosedMap hsub'
  have hJ : IsPreconnected (Subtype.val '' (g ⁻¹' K)) :=
    hpre.image _ continuous_subtype_val.continuousOn
  obtain ⟨tp, htp⟩ := hsub' hp
  obtain ⟨tq, htq⟩ := hsub' hq
  have hmp : (tp : ℝ) ∈ Subtype.val '' (g ⁻¹' K) := ⟨tp, by rw [mem_preimage, htp]; exact hp, rfl⟩
  have hmq : (tq : ℝ) ∈ Subtype.val '' (g ⁻¹' K) := ⟨tq, by rw [mem_preimage, htq]; exact hq, rfl⟩
  have hne : (tp : ℝ) ≠ tq := fun h => hpq (by rw [← htp, ← htq, Subtype.ext h])
  have key : ∀ a b : Icc (0 : ℝ) 1, (a : ℝ) < b → (a : ℝ) ∈ Subtype.val '' (g ⁻¹' K) →
      (b : ℝ) ∈ Subtype.val '' (g ⁻¹' K) → ∃ t ∈ Ioo (0 : ℝ) 1, ∀ᶠ r in 𝓝 t, d.run r ∈ K := by
    intro a b hab ha hb
    obtain ⟨t, h1, h2⟩ := exists_between hab
    refine ⟨t, ⟨a.2.1.trans_lt h1, h2.trans_le b.2.2⟩, ?_⟩
    filter_upwards [isOpen_Ioo.mem_nhds (show t ∈ Ioo (a : ℝ) b from ⟨h1, h2⟩)] with r hr
    obtain ⟨r', hr', rfl⟩ := hJ.Icc_subset ha hb ⟨hr.1.le, hr.2.le⟩
    exact hr'
  rcases lt_or_gt_of_ne hne with h | h
  · exact key tp tq h hmp hmq
  · exact key tq tp h hmq hmp

end IGBlueprint.Lib.N7_3Geometry

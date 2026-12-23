import IGBlueprint.Lib.N53_1FinGenCap
import IGBlueprint.Lib.N53_1FinLat

/-!
# Node 53.1: a good stage arrives at a contact along the path

`Vis.arrive`: a good stage in a cap, which comes along the path to a contact, goes on along the ray `C`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N36_2Fin (ang)
open IGBlueprint.Lib.N28_2Fin (IsPath)
open IGBlueprint.Lib.N62_8Fin
open IGBlueprint.Lib.N63_3Fin (Rcn seat_rcn)

/-- A conformal half disk with its flat side `s` on the line increases there. -/
theorem real_mono {f : ℂ → ℂ} {s : Side} (hc : ContinuousOn f (closure (halfDisk 2))) (hi : InjOn f (closure (halfDisk 2))) (hd : DifferentiableOn ℂ f (halfDisk 2))
    (hu : MapsTo f (halfDisk 2) H) (hr : ∀ x ∈ s.ray, |x| ≤ 2 → (f x).im = 0) {p q : ℝ} (hp : p ∈ s.ray) (hq : |q| ≤ 2) (hpq : s.sign * p < s.sign * q) :
    s.sign * (f p).re < s.sign * (f q).re := by
  set m := |q - p| / 2 with hm
  have hp' : 0 < s.sign * p := hp
  have hne : q - p ≠ 0 := fun h => by rw [sub_eq_zero.1 h] at hpq; exact lt_irrefl _ hpq
  have hm0 : 0 < m := half_pos (abs_pos.2 hne)
  have hqe : q = p + m * (2 * s.sign) := by
    cases s <;> simp only [Side.sign] at hpq ⊢
    · rw [hm, abs_of_neg (by linarith)]; ring
    · rw [hm, abs_of_pos (by linarith)]; ring
  have hsum : |p| + 2 * m ≤ 2 := by
    refine le_trans (le_of_eq ?_) hq
    cases s <;> simp only [Side.sign] at hpq hp' ⊢
    · rw [hm, abs_of_neg (show q - p < 0 by linarith), abs_of_neg (show p < 0 by linarith), abs_of_neg (show q < 0 by linarith)]; ring
    · rw [hm, abs_of_pos (show 0 < q - p by linarith), abs_of_pos (show 0 < p by linarith), abs_of_pos (show 0 < q by linarith)]; ring
  have hcl : ∀ z ∈ closure (halfDisk 2), 0 ≤ z.im ∧ ‖z‖ ≤ 2 := fun z hz => by
    have h1 : closure (halfDisk 2) ⊆ lid 2 := closure_minimal (half_lid 2) (lid_compact 2).isClosed
    exact h1 hz
  have hle : ∀ z : ℂ, ‖(p : ℂ) + m * z‖ ≤ |p| + m * ‖z‖ := fun z => by
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm0]
  have him : ∀ z : ℂ, ((p : ℂ) + m * z).im = m * z.im := fun z => by simp
  have m1 : MapsTo (fun z : ℂ => (p : ℂ) + m * z) (closure (halfDisk 2)) (closure (halfDisk 2)) := fun z hz => by
    obtain ⟨h1, h2⟩ := hcl z hz
    refine N6_3Nest.cdisk_sub_closure two_pos ⟨?_, ?_⟩
    · rw [him]; exact mul_nonneg hm0.le h1
    · exact (hle z).trans (by nlinarith)
  have m2 : MapsTo (fun z : ℂ => (p : ℂ) + m * z) (halfDisk 2) (halfDisk 2) := fun z hz => by
    refine ⟨by show 0 < ((p : ℂ) + m * z).im; rw [him]; exact mul_pos hm0 hz.1, ?_⟩
    rw [mem_ball_zero_iff]
    exact (hle z).trans_lt (by have := mem_ball_zero_iff.1 hz.2; nlinarith)
  have hinj : Function.Injective fun z : ℂ => (p : ℂ) + m * z := fun z w h => by
    have : (m : ℂ) ≠ 0 := by exact_mod_cast hm0.ne'
    exact mul_left_cancel₀ this (add_left_cancel h)
  have h1 := grows (P := fun z => f ((p : ℂ) + m * z)) (s := s) (hc.comp (by fun_prop) m1) (hd.comp (by fun_prop) m2) (fun z hz => hu (m2 hz))
    (fun z hz w hw h => hinj (hi (m1 (subset_closure hz)) (m1 (subset_closure hw)) h)) (fun x hx hx2 => by
      have h2 : (p : ℂ) + m * (x : ℂ) = ((p + m * x : ℝ) : ℂ) := by push_cast; ring
      rw [h2]
      refine hr _ ?_ ?_
      · show 0 < s.sign * (p + m * x)
        have hx' : 0 < s.sign * x := hx
        nlinarith [mul_pos hm0 hx']
      · refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_pos hm0]; nlinarith) (2 * s.sign) (by show 0 < s.sign * (2 * s.sign); cases s <;> norm_num [Side.sign]) (by cases s <;> norm_num [Side.sign])
  rw [hqe]
  convert h1 using 4
  · simp
  · push_cast; ring

theorem one_gt {s : Side} {ρ : ℝ} (h : (Word.one s 0 ρ).ready) : -2 < ρ := by
  have h1 := h.2
  rw [N15_1.threshold_iff_cum, not_or, not_le, not_le] at h1
  have h2 := (one_cum s ρ).1
  cases s
  · rw [← h2]; exact h1.1
  · rw [← h2]; exact h1.2

theorem one_marks {s : Side} {ρ x : ℝ} (h : x ∈ (Word.one s 0 ρ).marks) : x = 0 := by
  have h1 : x ∈ insert 0 (range (Word.one s 0 ρ).xL ∪ range (Word.one s 0 ρ).xR) := h
  have h2 : ∀ p : ℝ × ℝ, p ∈ (Word.one s 0 ρ).left ∨ p ∈ (Word.one s 0 ρ).right → p.1 = 0 := fun p hp => by
    cases s <;> simp [Word.one, Side.select] at hp <;> rw [hp]
  rcases h1 with h1 | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact h1
  · exact h2 _ (Or.inl (List.get_mem _ i))
  · exact h2 _ (Or.inr (List.get_mem _ i))

theorem mem_hull {z : ℂ} (h : z ∈ base 2) (h' : z ∉ halfDisk 2) : z = (z.re : ℂ) := by
  have h1 : z.im = 0 := by
    refine le_antisymm (not_lt.1 fun h2 => h' ⟨h2, by rw [mem_ball_zero_iff]; exact h.2⟩) h.1
  exact Complex.ext rfl (by simpa using h1)

variable {K : ℝ} {e : Side} {S : Set Sample} {h : HField} {β : ℝ → ℂ} {t s₀ s₁ x₀ s' t' : ℝ} {U O : Window} {T₀ : Fld U} {d : Receiver} {A C : Passage} {σ : ℝ → ℝ}
  {r₀ : ℝ} {N : Set ℂ} {s : Side} {ρ : ℝ} {X : Stage} {g : HField} {f : ℂ → ℂ} {α : ℂ → ℝ}

/-- The visit of the stage is a point of the free side. -/
theorem Cap.visit (hk : flowing (dual K)) (C₀ : Cap K S h e β r₀ N s ρ X g f α) {t₁ : ℝ} (ht₁ : t₁ ∈ Ioo (0 : ℝ) 1) {z : ℂ} (hz : z ∈ base 2) (hX : X.path.run t₁ = pt z)
    (hf : (f z).im = 0) : z = (z.re : ℂ) ∧ z.re ∈ s.ray ∧ |z.re| < 2 := by
  have h1 : z ∉ halfDisk 2 := fun h => by have h2 : 0 < (f z).im := C₀.up h; rw [hf] at h2; exact lt_irrefl _ h2
  have h2 := mem_hull hz h1
  have h3 : |z.re| < 2 := (Complex.abs_re_le_norm z).trans_lt hz.2
  refine ⟨h2, ?_, h3⟩
  have h4 : z.re ≠ 0 := fun h => by
    rw [h2, h, Complex.ofReal_zero] at hX
    exact ht₁.1.ne' (C₀.good.inj ⟨ht₁.1.le, ht₁.2⟩ ⟨le_rfl, one_pos⟩ (hX.trans C₀.good.start.symm))
  by_contra h5
  have h6 : z.re ∈ s.opp.ray := by
    have h7 : ¬ 0 < s.sign * z.re := h5
    show 0 < s.opp.sign * z.re
    cases s <;> simp only [Side.sign, Side.opp] at h7 ⊢
    · exact lt_of_le_of_ne (by linarith) (by simpa using h4.symm)
    · have := lt_of_le_of_ne (by linarith : z.re ≤ 0) h4; linarith
  refine C₀.good.misses s.opp s.opp.ray 0 ⟨isOpen_lt continuous_const (by fun_prop), ⟨⟨_, h6⟩, ?_⟩, Subset.rfl, fun y _ => N27_4Fin.one_cum_opp⟩
    (by unfold avoid; linarith [hk.2]) t₁ ht₁ ⟨z.re, h6, ?_⟩
  · exact ((convex_Ioi (0 : ℝ)).is_linear_preimage (IsLinearMap.isLinearMap_smul s.opp.sign)).isPreconnected
  · rw [hX, h2]; rfl

/-- **The stage goes on along the ray.** -/
theorem Vis.arrive (hk : flowing (dual K)) (hRg : Rigid (dual K) S) (hRd : ∀ p ∈ S, Reads (dual K) p.1 p.2.2)
    (V : Vis (dual K) (ang e) S h β t s₀ s₁ x₀ T₀ d A C s' t' O σ) (C₀ : Cap K S h e β r₀ N s ρ X g f α) {t₁ : ℝ} (ht₁ : t₁ ∈ Ioo (0 : ℝ) 1) {τ₀ : ℝ → ℝ}
    (hτ : τ₀ t₁ = t) (hr : Rid X f β 0 t₁ τ₀) :
    ∃ t₂ ∈ Ioo t₁ 1, ∃ τ, τ t₁ = t' ∧ ContinuousOn τ (Icc t₁ t₂) ∧ StrictMonoOn τ (Icc t₁ t₂) ∧
      ∀ u ∈ Icc t₁ t₂, ∃ z ∈ base 2, X.path.run u = pt z ∧ pt (f z) ∈ d.rim ∧ τ u ∈ C.I ∧ d.F (pt (f z)) = pt (C.pos (τ u)) := by
  have hR := V.rcn
  have h1I : t₁ ∈ Icc 0 t₁ := ⟨ht₁.1.le, le_rfl⟩
  obtain ⟨z₀, hz₀, hX₀, hf₀⟩ := hr.along t₁ h1I
  rw [hτ, V.at_] at hf₀
  obtain ⟨a1, a2, a3⟩ := C₀.visit hk ht₁ hz₀ hX₀ (by rw [hf₀]; simp)
  set y₀ := z₀.re with hy₀
  have hs : d.s = s := by
    have h1 := (C₀.free y₀ a2 a3.le).2
    rw [← a1, hf₀, Complex.ofReal_re] at h1
    have h2 := V.side
    revert h1 h2
    cases d.s <;> cases s <;> simp only [Side.sign] <;> intro h1 h2 <;> first | rfl | trivial | (exfalso; linarith)
  obtain ⟨r₁, hr₁, L, ρ₁, hS⟩ := seat_rcn hR one_pos
  have hclo : ∀ z ∈ closure (halfDisk 2), 0 ≤ (f z).im := fun z hz => by
    have h1 := (C₀.up.closure_of_continuousOn C₀.cont) hz
    rwa [N27_4Fin.Kit.closure_H] at h1
  -- the radius
  obtain ⟨r, hr0, hrb, hrs, hrf⟩ : ∃ r > 0, (∀ w : ℂ, 0 ≤ w.im → ‖w - y₀‖ ≤ r → w ∈ base 2) ∧ (∀ x : ℝ, |x - y₀| ≤ r → x ∈ s.ray) ∧
      ∀ w : ℂ, 0 ≤ w.im → ‖w - y₀‖ ≤ r → f w - x₀ ∈ base r₁ := by
    obtain ⟨δ, hδ, h1⟩ := Metric.continuousWithinAt_iff.1 (C₀.cont y₀ (base_sub_closure (a1 ▸ hz₀))) r₁ hS.chart.pos
    set r := min ((2 - |y₀|) / 2) (min (|y₀| / 2) (δ / 2)) with hr
    have hy : 0 < |y₀| := abs_pos.2 fun h => by have h2 : 0 < s.sign * y₀ := a2; rw [h, mul_zero] at h2; exact lt_irrefl _ h2
    have b1 : r ≤ (2 - |y₀|) / 2 := min_le_left _ _
    have b2 : r ≤ |y₀| / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have b3 : r ≤ δ / 2 := (min_le_right _ _).trans (min_le_right _ _)
    have hw2 : ∀ w : ℂ, 0 ≤ w.im → ‖w - y₀‖ ≤ r → w ∈ base 2 := fun w hw hwr => ⟨hw, by
      have h2 := norm_add_le (w - y₀) (y₀ : ℂ)
      rw [sub_add_cancel, Complex.norm_real, Real.norm_eq_abs] at h2
      linarith⟩
    refine ⟨r, lt_min (by linarith) (lt_min (half_pos hy) (half_pos hδ)), hw2, fun x hx => ?_, fun w hw hwr => ?_⟩
    · have h2 := abs_le.1 (hx.trans b2)
      have h3 : 0 < s.sign * y₀ := a2
      show 0 < s.sign * x
      cases s <;> simp only [Side.sign] at h3 ⊢
      · rw [abs_of_neg (by linarith)] at h2; linarith [h2.1, h2.2]
      · rw [abs_of_pos (by linarith)] at h2; linarith [h2.1, h2.2]
    · have h2 := h1 (base_sub_closure (hw2 w hw hwr)) (by rw [dist_eq_norm]; linarith)
      rw [← a1, hf₀, dist_eq_norm] at h2
      exact ⟨by simpa using hclo w (base_sub_closure (hw2 w hw hwr)), h2⟩
  have hrim : ∀ w : ℂ, 0 ≤ w.im → ‖w - y₀‖ ≤ r → pt (f w) ∈ d.rim := fun w hw hwr => by
    have := hS.rim _ (hrf w hw hwr); rwa [add_sub_cancel] at this
  let d' : Receiver := ⟨y₀, r, s, fun p => d.F (pt (f (value p))), fun z => α z + d.arg (f z)⟩
  have hcap : ∀ w ∈ points d'.cap, w ∈ halfDisk 2 ∧ f w ∈ points d.cap := fun w hw => by
    rw [cap_points] at hw
    have h1 : ‖w - y₀‖ ≤ r := by have := hw.2; rw [mem_ball, dist_eq_norm] at this; exact this.le
    have h2 := hrb w (le_of_lt hw.1) h1
    have h3 : w ∈ halfDisk 2 := ⟨hw.1, by rw [mem_ball_zero_iff]; exact h2.2⟩
    refine ⟨h3, ?_⟩
    have h4 := hS.cap (x := f w - x₀) ⟨by have : 0 < (f w).im := C₀.up h3; show 0 < (f w - x₀).im; simpa using this, by
      rw [mem_ball_zero_iff]; exact (hrf w (le_of_lt hw.1) h1).2⟩
    simpa using h4
  have hrm : ∀ p ∈ d'.rim, ∃ w : ℂ, p = pt w ∧ 0 ≤ w.im ∧ ‖w - y₀‖ ≤ r := fun p hp => N63_1Fin.rim_eq hp
  have hbase : ∀ x ∈ d'.base, |x - y₀| < r := fun x hx => by
    have h1 : y₀ - r < x := hx.1
    have h2 : x < y₀ + r := hx.2
    rw [abs_lt]; constructor <;> linarith
  have hreal : ∀ x : ℝ, |x - y₀| ≤ r → (f x).im = 0 := fun x hx => by
    refine (C₀.free x (hrs x hx) ?_).1
    have h1 := (hrb (x : ℂ) (by simp) (by rw [← Complex.ofReal_sub, Complex.norm_real]; exact hx)).2
    rw [Complex.norm_real, Real.norm_eq_abs] at h1; exact h1.le
  have hro : ∀ x : ℝ, |x - y₀| ≤ r → |x| ≤ 2 := fun x hx => by
    have h1 := (hrb (x : ℂ) (by simp) (by rw [← Complex.ofReal_sub, Complex.norm_real]; exact hx)).2
    rw [Complex.norm_real, Real.norm_eq_abs] at h1; exact h1.le
  have hopp : s.opp.opp = s := by cases s <;> rfl
  have hread : OpenReading (Word.one s 0 ρ) s d'.base ρ := by
    refine ⟨isOpen_Ioo, isConnected_Ioo (by show y₀ - r < y₀ + r; linarith), fun x hx => hrs x (hbase x hx).le, fun x _ => cum_one s ρ (abs_nonneg _)⟩
  have hcF : InjOn (localCoord d.F) (points d.cap) := fun z hz w hw he => by
    have h1 : ∀ v ∈ points d.cap, pt v ∈ d.rim := fun v hv => by
      rw [cap_points] at hv
      exact mem_rim hR.pos (le_of_lt hv.1) (by have := hv.2; rw [mem_ball, dist_eq_norm] at this; exact this.le)
    refine pt_inj (hR.inj (h1 z hz) (h1 w hw) ?_)
    rw [F_eq hR.maps (h1 z hz), F_eq hR.maps (h1 w hw)]; exact congrArg pt he
  have hcM : MapsTo (localCoord d.F) (points d.cap) (points U) := fun v hv => by
    rw [cap_points] at hv
    exact value_mem hR.maps (mem_rim hR.pos (le_of_lt hv.1) (by have := hv.2; rw [mem_ball, dist_eq_norm] at this; exact this.le))
  have hoc : IsOpen (points d'.cap) := d'.cap.isOpen
  have hfd' : DifferentiableOn ℂ f (points d'.cap) := C₀.diff.mono fun w hw => (hcap w hw).1
  have hfm' : MapsTo f (points d'.cap) (points d.cap) := fun w hw => (hcap w hw).2
  have hfi' : InjOn f (points d'.cap) := C₀.inj.mono fun w hw => subset_closure (hcap w hw).1
  have hcc : d'.cap ≤ hCap 2 := fun w hw => by show w ∈ points (hCap 2); rw [cap_pts]; exact (hcap w hw).1
  have hlift : Lift (points d'.cap) (localCoord d'.F) d'.arg := by
    refine ⟨(C₀.lift.1.mono fun w hw => (hcap w hw).1).add (hR.lift.1.comp hfd'.continuousOn hfm'), fun w hw => ?_⟩
    have h1 : deriv (localCoord d'.F) w = deriv (localCoord d.F) (f w) * deriv f w := by
      show deriv (localCoord d.F ∘ f) w = _
      exact deriv_comp w (hR.diff.differentiableAt (d.cap.isOpen.mem_nhds (hfm' hw))) (hfd'.differentiableAt (hoc.mem_nhds hw))
    rw [h1]
    show ArgOf (α w + d.arg (f w)) _
    rw [add_comm]; exact N27_3Fin.argOf_mul (hR.lift.2 _ (hfm' hw)) (C₀.lift.2 w (hcap w hw).1)
  have hfield : restrictField d'.cap g = coordField d'.cap (localCoord d'.F) d'.arg (chi (dual K)) (shift T₀ (ang e * chi (dual K))) := by
    have ha' : ContinuousOn α (points d'.cap) := C₀.lift.1.mono fun w hw => (hcap w hw).1
    rw [← N21_2.restrictField_trans hcc (N63_3Fin.cap_win 2), C₀.field]
    have h1 : restrictField d'.cap (coordField (hCap 2) f α (chi (dual K)) (shift h (ang e * chi (dual K)))) =
        coordField d'.cap f α (chi (dual K)) (shift h (ang e * chi (dual K))) :=
      N21_2.restrictField_pullAdd hcc (by rw [cap_pts]; exact C₀.diff) (by rw [cap_pts]; exact C₀.inj.mono subset_closure) (by rw [cap_pts]; exact C₀.up)
        (by rw [cap_pts]; exact continuousOn_const.mul C₀.lift.1) _
    rw [h1, ← pull_restrict cap_le' (chi (dual K)) hfd' hfi' hfm' ha', N21_2.restrict_shift cap_le', V.field, ← coord_sh hR.diff hcF hcM hR.lift.1]
    unfold coordField
    rw [N4_6FieldCompose.pullAdd_comp hR.diff hcF hcM (hR.lift.1.const_mul _) hfd' hfi' hfm' (ha'.const_mul _)]
    refine N14_1.pullAdd_congrOn (fun w _ => rfl) (fun w _ => ?_) _
    show _ = -chi (dual K) * (α w + d.arg (f w)); ring
  have hd'c : ContinuousOn d'.F d'.rim := by
    refine hR.cont.comp (OnePoint.continuous_coe.comp_continuousOn (C₀.cont.comp (t := closure (halfDisk 2)) ?_ fun p hp => ?_)) fun p hp => ?_
    · intro p hp
      obtain ⟨w, rfl, -⟩ := hrm p hp
      exact (OnePoint.continuousAt_coe.2 continuousAt_id : ContinuousAt value (pt w)).continuousWithinAt
    · obtain ⟨w, rfl, h1, h2⟩ := hrm p hp; exact base_sub_closure (hrb w h1 h2)
    · obtain ⟨w, rfl, h1, h2⟩ := hrm p hp; exact hrim w h1 h2
  have hd'i : InjOn d'.F d'.rim := fun p hp q hq he => by
    obtain ⟨w, rfl, h1, h2⟩ := hrm p hp
    obtain ⟨w', rfl, h1', h2'⟩ := hrm q hq
    have h3 := pt_inj (hR.inj (hrim w h1 h2) (hrim w' h1' h2') he)
    exact congrArg pt (C₀.inj (base_sub_closure (hrb w h1 h2)) (base_sub_closure (hrb w' h1' h2')) h3)
  have hd'm : MapsTo d'.F d'.rim (onSphere U) := fun p hp => by
    obtain ⟨w, rfl, h1, h2⟩ := hrm p hp; exact hR.maps (hrim w h1 h2)
  have h0b : y₀ ∈ d'.base := ⟨by show y₀ - r < y₀; linarith, by show y₀ < y₀ + r; linarith⟩
  -- the wall
  have hwall : ∃ ε > 0, ∃ ρ' : ℝ → ℝ, ρ' y₀ = s' ∧ Icc (y₀ - ε) (y₀ + ε) ⊆ d'.base ∧ ContinuousOn ρ' (Icc (y₀ - ε) (y₀ + ε)) ∧
      StrictMonoOn (fun x => d'.s.sign * ρ' x) (Icc (y₀ - ε) (y₀ + ε)) ∧ ∀ x ∈ Icc (y₀ - ε) (y₀ + ε), ρ' x ∈ A.I ∧ d'.F (realPt x) = pt (A.pos (ρ' x)) := by
    obtain ⟨ε₀, hε₀, w, w1, w2, w3, w4, w5⟩ := hR.wall
    have hcr : ContinuousOn (fun x : ℝ => (f x).re) (Icc (y₀ - r) (y₀ + r)) := by
      refine Complex.continuous_re.comp_continuousOn (C₀.cont.comp Complex.continuous_ofReal.continuousOn fun x hx => ?_)
      exact N36_1Fin.real_mem_cap (abs_le.1 (hro x (abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩)))
    have hfy : (f y₀).re = x₀ := by rw [← a1, hf₀, Complex.ofReal_re]
    obtain ⟨δ, hδ, h1⟩ := Metric.continuousWithinAt_iff.1 (hcr y₀ ⟨by linarith, by linarith⟩) ε₀ hε₀
    set ε := min (r / 2) (δ / 2) with hε
    have e1 : ε ≤ r / 2 := min_le_left _ _
    have e2 : ε ≤ δ / 2 := min_le_right _ _
    have hin : ∀ x ∈ Icc (y₀ - ε) (y₀ + ε), |x - y₀| < r ∧ x ∈ Icc (y₀ - r) (y₀ + r) ∧ (f x).re ∈ Icc (x₀ - ε₀) (x₀ + ε₀) := fun x hx => by
      have hx1 : |x - y₀| ≤ ε := abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hx2 : x ∈ Icc (y₀ - r) (y₀ + r) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      refine ⟨by linarith, hx2, ?_⟩
      have h2 := h1 hx2 (by rw [Real.dist_eq]; linarith)
      rw [hfy, Real.dist_eq, abs_lt] at h2
      constructor <;> linarith [h2.1, h2.2]
    refine ⟨ε, lt_min (half_pos hr0) (half_pos hδ), fun x => w (f x).re, by dsimp only; rw [hfy, w1], fun x hx => ?_, w3.comp (hcr.mono fun x hx => (hin x hx).2.1) fun x hx => (hin x hx).2.2,
      fun x hx y hy hxy => ?_, fun x hx => ?_⟩
    · exact ⟨by show y₀ - r < x; linarith [hx.1], by show x < y₀ + r; linarith [hx.2]⟩
    · have h3 : (f x).re < (f y).re := by
        have h4 : ∀ p q : ℝ, p ∈ Icc (y₀ - ε) (y₀ + ε) → q ∈ Icc (y₀ - ε) (y₀ + ε) → s.sign * p < s.sign * q → s.sign * (f p).re < s.sign * (f q).re := fun p q hp hq hpq =>
          real_mono C₀.cont C₀.inj C₀.diff C₀.up (fun x hx hx2 => (C₀.free x hx hx2).1) (hrs p (hin p hp).1.le) (hro q (hin q hq).1.le) hpq
        have h5 := h4 x y hx hy; have h6 := h4 y x hy hx
        revert h5 h6
        cases s <;> simp only [Side.sign] <;> intro h5 h6
        · have := h6 (by linarith); linarith
        · have := h5 (by linarith); linarith
      have := w4 (hin x hx).2.2 (hin y hy).2.2 h3
      dsimp only at this ⊢
      rw [hs] at this; exact this
    · have h3 := w5 _ (hin x hx).2.2
      refine ⟨h3.1, ?_⟩
      rw [← h3.2]
      show d.F (pt (f (x : ℂ))) = _
      congr 1
      exact congrArg pt (Complex.ext (by simp) (by simpa using hreal x (hin x hx).1.le))
  -- the stage before the visit
  have hXv : ∀ u ∈ Ico (0 : ℝ) 1, X.path.run u = pt (value (X.path.run u)) := fun u hu => by
    cases hh : X.path.run u using OnePoint.rec with
    | infty => exact absurd hh (C₀.good.finite u hu)
    | coe z => rfl
  have hinc : ∃ s₂ ∈ Ico 0 t₁, ∃ σ' : ℝ → ℝ, σ' t₁ = t' ∧ Carried d' X.path C s₂ t₁ σ' := by
    have hXc : ContinuousOn (fun u => value (X.path.run u)) (Icc 0 t₁) :=
      N63_3Fin.vl_cont (N60_4Fin.run_cont _).continuousOn fun u hu => hXv u ⟨hu.1, hu.2.trans_lt ht₁.2⟩
    have hX0 : value (X.path.run t₁) = y₀ := by rw [hX₀, a1]; rfl
    obtain ⟨δ, hδ, h1⟩ := Metric.continuousWithinAt_iff.1 (hXc t₁ h1I) r hr0
    obtain ⟨δ', hδ', h2⟩ := Metric.continuousWithinAt_iff.1 (hr.cont t₁ h1I) (t - s₀) (sub_pos.2 V.lt)
    set s₂ := max 0 (max (t₁ - δ / 2) (t₁ - δ' / 2)) with hs₂
    have hs2 : s₂ < t₁ := max_lt ht₁.1 (max_lt (by linarith) (by linarith))
    have g1 : t₁ - δ / 2 ≤ s₂ := (le_max_left _ _).trans (le_max_right _ _)
    have g2 : t₁ - δ' / 2 ≤ s₂ := (le_max_right _ _).trans (le_max_right _ _)
    have hsub : Icc s₂ t₁ ⊆ Icc 0 t₁ := Icc_subset_Icc_left (le_max_left _ _)
    have hτI : MapsTo τ₀ (Icc s₂ t₁) (Icc s₀ s₁) := fun u hu => by
      have h3 := h2 (hsub hu) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1, hu.2])
      have h4 := hr.mono.monotoneOn (hsub hu) h1I hu.2
      rw [hτ] at h4
      rw [hτ, Real.dist_eq, abs_lt] at h3
      exact ⟨by linarith [h3.1], h4.trans V.le⟩
    refine ⟨s₂, ⟨le_max_left _ _, hs2⟩, σ ∘ τ₀, by rw [Function.comp_apply, hτ, V.time], V.cont.comp (hr.cont.mono hsub) hτI, V.mono.comp (hr.mono.mono hsub) hτI, fun u hu => ?_⟩
    obtain ⟨z, h3, h4, h5⟩ := hr.along u (hsub hu)
    have h6 := h1 (hsub hu) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1, hu.2])
    rw [hX0, h4, dist_eq_norm] at h6
    have h7 := V.mem _ (hτI hu)
    refine ⟨by rw [h4]; exact mem_rim hr0 h3.1 h6.le, h7.2.1, ?_⟩
    rw [h4]
    show d.F (pt (f z)) = _
    rw [h5]; exact h7.2.2
  have hpic : Picture (dual K) (ang e) T₀ (Word.one s 0 ρ) X g d' ρ A C t₁ y₀ s' t' :=
    { pos := hr0, read := hread, cont := hd'c, inj := hd'i, diff := hR.diff.comp hfd' hfm', lift := hlift, maps := hd'm, field := hfield,
      time := ht₁, base := h0b, at_ := by rw [hX₀, a1]; rfl, wall := hwall, incoming := hinc, pathA := V.pathA, pathC := V.pathC, fresh := V.fresh, offset := V.offset }
  have hG := C₀.good.toStageGoodC.toStageGood
  have hq := one_gt hG.ready
  obtain ⟨D, hD, hDv⟩ := heightStep hk S (ang e) ρ t₁ y₀ s' t' T₀ _ X g d' A C hG hpic V.rule V.bankA V.bankC
  have hlam : 0 < lam (dual K) := N18_1Fin.lam_pos hk.1
  have hDs : D = D := rfl
  have hpos : 0 < s.opp.sign * D := by rw [show s.opp.sign * D = d'.s.opp.sign * D from rfl, hDv]; exact mul_pos hlam (by linarith)
  have hwt : s.opp.sign * D / lam (dual K) - 2 = ρ := by rw [show s.opp.sign * D = d'.s.opp.sign * D from rfl, hDv]; field_simp; ring
  obtain ⟨t₂, ht₂, τ, hτ', hCr⟩ := mergeStepE hk S (ang e) ρ t₁ y₀ s' t' T₀ _ X g d' A C hRg hRd hG C₀.good.moves hpic (fun h => by
      have h2 : 0 < s.sign * y₀ := a2
      rw [one_marks h, mul_zero] at h2; exact lt_irrefl _ h2) hq V.Ole V.Omem ⟨D, hD⟩ fun W hW hc M hM => by
      obtain ⟨R, i1, i2, i3, i4⟩ := V.land _ D hD hpos W hW hc M hM
      refine ⟨R, i1, i2, i3, ?_⟩
      have i5 := tst_sub _ i4
      rwa [show d'.s.opp.opp = s from hopp, hwt] at i5
  refine ⟨t₂, ht₂, τ, hτ', hCr.cont, hCr.mono, fun u hu => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hCr.mem u hu
  obtain ⟨z, h4, h5, h6⟩ := hrm _ h1
  rw [h4] at h3
  exact ⟨z, hrb z h5 h6, h4, hrim z h5 h6, h2, h3⟩

end IGBlueprint.Lib.N53_1Fin

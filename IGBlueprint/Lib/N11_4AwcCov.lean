import IGBlueprint.Lib.N11_4AwcOri

/-!
# Node 11.4, `ChartStepC`: a side of the chart covers its shore

`cover_arm`, `cover_ray`: if from the time `z₀` on a side lies on its own shore, it covers the part of the shore between the end and its value
at `z₀`. `along_arm`, `along_ray`: such a part is a path in the sense of `early_apart`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex

namespace IGBlueprint
namespace Lib.N11_4Awc

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Fre IGBlueprint.Lib.N11_4Arv
  IGBlueprint.Lib.N11_4Arw IGBlueprint.Lib.N11_4Awt IGBlueprint.Lib.N11_4Arb
open IGBlueprint.Lib.N11_4Rdg (bar flk shoreOf)
open IGBlueprint.Lib.N11_4Wlk (Fit)
open IGBlueprint.Lib.N11_4FrC (line_cl line_off pole_off turn_ne line_turn turn_cl turn_win)
open IGBlueprint.Lib.N11_4Wlk.Rch (shore_wall shore_bar ray_off end_win line_pt both_rays)

variable {J : Junction} {Z P S : Set Sph} {r : Side → ℝ} {N₀ : ℕ} {B₀ : ℝ} {x : ArrChord} {k : Key} {U : Set Sph} {f : SphereMap}

/-- The values on the side `s`. -/
def Vl (f : SphereMap) (s : Side) (y : ℝ) : Sph := f (realPt (s.sign * y))

theorem Ctx.vl_cont (X : Ctx J S k U f) (s : Side) : Continuous (Vl f s) :=
  X.cont.comp_continuous (N11_4Arv.side_line s) fun _ => line_cl _

theorem Ctx.vl_lim (X : Ctx J S k U f) (s : Side) : Tendsto (Vl f s) atTop (𝓝 (J.e.turn (pt 0))) := by
  have h := Tendsto.comp (X.cont pole N4_5.pole_mem_closure_half) (N77_3Fin.real_far s)
  rwa [X.end_val] at h

theorem Ctx.vl_zero (X : Ctx J S k U f) (s : Side) : Vl f s 0 = k.2.start := by
  rw [← X.tip_val, Vl, mul_zero]; simp [realPt]

theorem Arm.sub {t : Side} {g : ℝ → Sph} {s τ : ℝ} (A : Arm J Z k t g s τ) {u : ℝ} (hu : u ∈ Icc 0 τ) : g u ∈ shoreOf J k t :=
  A.im ▸ mem_image_of_mem g hu

theorem Arm.closed {t : Side} {g : ℝ → Sph} {s τ : ℝ} (A : Arm J Z k t g s τ) {a b : ℝ} (h : Icc a b ⊆ Icc 0 τ) : IsClosed (g '' Icc a b) :=
  (isCompact_Icc.image_of_continuousOn (A.cont.mono h)).isClosed

theorem Arm.end_off {t : Side} {g : ℝ → Sph} {s τ : ℝ} (A : Arm J Z k t g s τ) {a : ℝ} (ha : 0 < a) :
    J.e.turn (pt 0) ∉ g '' Icc a τ := by
  rintro ⟨u, hu, e⟩
  have h0 : (0 : ℝ) ∈ Icc 0 τ := ⟨le_rfl, A.s0.trans A.st⟩
  have := A.inj ⟨ha.le.trans hu.1, hu.2⟩ h0 (e.trans A.zero.symm)
  linarith [hu.1]

/-- **A side covers its flank.** -/
theorem cover_arm (X : Ctx J S k U f) {t : Side} {g : ℝ → Sph} {s τ : ℝ} (A : Arm J Z k t g s τ) (σ : Side) {z₀ : ℝ}
    (hall : ∀ z ≥ z₀, Vl f σ z ∈ shoreOf J k t) {v : ℝ} (hv : v ∈ Icc 0 τ) (e : Vl f σ z₀ = g v) {u : ℝ} (hu : 0 < u) (huv : u < v) :
    ∃ z > z₀, Vl f σ z = g u := by
  have hl : Icc 0 u ⊆ Icc 0 τ := Icc_subset_Icc le_rfl (huv.le.trans hv.2)
  have hr : Icc u τ ⊆ Icc 0 τ := Icc_subset_Icc hu.le le_rfl
  obtain ⟨Z₁, h1, h2⟩ := (((X.vl_lim σ).eventually ((A.closed hr).isOpen_compl.mem_nhds (A.end_off hu))).and (eventually_gt_atTop z₀)).exists
  obtain ⟨w, hw, hwe⟩ := (A.im.symm ▸ hall Z₁ h2.le : Vl f σ Z₁ ∈ g '' Icc 0 τ)
  have hwu : w ≤ u := by
    by_contra h
    exact h1 ⟨w, ⟨(not_le.1 h).le, hw.2⟩, hwe⟩
  obtain ⟨q, ⟨z, hz, rfl⟩, ⟨a, ha, ea⟩, ⟨b, hb, eb⟩⟩ := isPreconnected_closed_iff.1
    (isPreconnected_Icc.image (Vl f σ) (X.vl_cont σ).continuousOn) _ _ (A.closed hl) (A.closed hr) (by
      rintro _ ⟨z, hz, rfl⟩
      rw [← image_union, Icc_union_Icc_eq_Icc hu.le (huv.le.trans hv.2), A.im]
      exact hall z hz.1) ⟨Vl f σ Z₁, mem_image_of_mem _ ⟨h2.le, le_rfl⟩, w, ⟨hw.1, hwu⟩, hwe⟩
      ⟨Vl f σ z₀, mem_image_of_mem _ ⟨le_rfl, h2.le⟩, v, ⟨huv.le, hv.2⟩, e.symm⟩
  have hab := A.inj (hl ha) (hr hb) (ea.trans eb.symm)
  have hau : a = u := le_antisymm ha.2 (hab ▸ hb.1)
  refine ⟨z, hz.1.lt_of_ne fun h => ?_, by rw [← hau, ea]⟩
  have := A.inj (hl ha) hv (by rw [ea, ← h, e])
  linarith

/-- **A side covers the line.** -/
theorem cover_ray (X : Ctx J S k U f) (σ : Side) {z₀ : ℝ} (hall : ∀ z ≥ z₀, Vl f σ z ∉ half ∧ Vl f σ z ∈ Win J) {a : ℝ} (ha : a ≠ 0)
    (e : Vl f σ z₀ = J.e.turn (realPt a)) {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) : ∃ z > z₀, Vl f σ z = J.e.turn (realPt (θ * a)) := by
  set H : ℝ → ℝ := fun z => (value (J.e.turn (Vl f σ z))).re with hH
  have hval : ∀ z c, Vl f σ z = J.e.turn (realPt c) → H z = c := fun z c h => by
    show (value (J.e.turn (Vl f σ z))).re = c
    rw [h, N11_4Avc.turn_turn]; exact ofReal_re c
  have hform : ∀ z ≥ z₀, Vl f σ z = J.e.turn (realPt (H z)) := fun z hz => by
    obtain ⟨c, -, h⟩ := line_pt (X.im_cl (line_cl _)) (hall z hz).1 (hall z hz).2
    have h' : Vl f σ z = J.e.turn (realPt c) := h
    rw [hval z c h', h']
  have hct : ∀ z, J.e.turn (Vl f σ z) ≠ pole → ContinuousAt H z := fun z hz =>
    Complex.continuous_re.continuousAt.comp (ContinuousAt.comp (f := fun z => J.e.turn (Vl f σ z)) (g := value)
      (N4_5.continuousAt_value hz) ((turnHomeo J.e).continuous.comp (X.vl_cont σ)).continuousAt)
  have hc : ContinuousOn H (Ici z₀) := fun z hz => (hct z (by
    rw [hform z hz, N11_4Avc.turn_turn]; exact OnePoint.coe_ne_infty _)).continuousWithinAt
  have hlim : Tendsto H atTop (𝓝 0) := by
    have h2 : Tendsto (fun z => J.e.turn (Vl f σ z)) atTop (𝓝 (pt 0)) := by
      have := ((turnHomeo J.e).continuous.tendsto _).comp (X.vl_lim σ)
      rwa [show turnHomeo J.e (J.e.turn (pt 0)) = pt 0 from N11_4Avc.turn_turn _ _] at this
    have h3 := (Complex.continuous_re.tendsto _).comp ((N4_5.continuousAt_value (OnePoint.coe_ne_infty (0 : ℂ))).tendsto.comp h2)
    exact h3
  have hθ : 0 < |θ * a| := abs_pos.2 (mul_ne_zero h0.ne' ha)
  obtain ⟨Z₁, h2, h3⟩ := ((hlim.abs.eventually (gt_mem_nhds (by rwa [abs_zero]))).and (eventually_gt_atTop z₀)).exists
  have hz₀ : H z₀ = a := hval _ _ e
  obtain ⟨z, hz, hze⟩ := intermediate_value_uIcc (hc.mono (by rw [uIcc_of_le h3.le]; exact fun z hz => hz.1))
    (show θ * a ∈ uIcc (H z₀) (H Z₁) by
      rw [hz₀]
      rcases ha.lt_or_gt with h | h
      · have h4 : θ * a < 0 := mul_neg_of_pos_of_neg h0 h
        rw [abs_of_neg h4] at h2
        exact mem_uIcc.2 (Or.inl ⟨by nlinarith, by linarith [(abs_lt.1 h2).1]⟩)
      · have h4 : 0 < θ * a := mul_pos h0 h
        rw [abs_of_pos h4] at h2
        exact mem_uIcc.2 (Or.inr ⟨by linarith [(abs_lt.1 h2).2], by nlinarith⟩))
  rw [uIcc_of_le h3.le] at hz
  refine ⟨z, hz.1.lt_of_ne fun h => ?_, by rw [hform z hz.1, hze]⟩
  rw [← h, hz₀] at hze
  have : (1 - θ) * a = 0 := by linarith
  rcases mul_eq_zero.1 this with h' | h'
  · linarith
  · exact ha h'

/-- The points of a closed ray in the window. -/
theorem ray_form (s : Side) {q : Sph} (hq : q ∈ closure (arriveSide J.e s).physicalRay) (hw : q ∈ Win J) :
    ∃ b : ℝ, s.sign * b ≤ 0 ∧ q = J.e.turn (realPt b) := by
  have hgo := goal_out J.e (12 * J.L)
  obtain ⟨c, -, hc⟩ := line_pt (J := J) (closure_minimal (by
    rintro _ ⟨y, -, rfl⟩
    exact line_cl y) isClosed_closure hq) (ray_off _ hq) hw
  refine ⟨c, ?_, hc⟩
  by_contra h
  have h1 : s.opp.sign * c < 0 := by
    have : s.opp.sign = -s.sign := by cases s <;> simp [Side.opp, Side.sign]
    rw [this]; linarith [not_le.1 h]
  have h2 := N11_4Avc.phys J.e s.opp h1
  rw [arrive_opp, ← hc] at h2
  have h3 := both_rays hq (subset_closure h2) hw
  have h4 : c = 0 := by
    have h5 : J.e.turn (realPt c) = J.e.turn (pt 0) := hc.symm.trans h3
    have h6 : realPt c = pt 0 := (turnHomeo J.e).injective h5
    exact_mod_cast OnePoint.coe_injective h6
  rw [h4] at h1
  simp at h1

theorem near_win (hJ : Fit J) : J.e.near (-(5 * J.L)) ⊆ Win J := near_sub _ (by linarith [hJ.pos])

theorem near_win6 (hJ : Fit J) : J.e.near (-(6 * J.L)) ⊆ Win J := near_sub _ (by linarith [hJ.pos])

theorem Arm.slit_off {t : Side} {g : ℝ → Sph} {s τ : ℝ} (A : Arm J Z k t g s τ) (ha : ApartA J k) (ht : J.e.wallValue (J.p.wall t) ≠ 0)
    {u : ℝ} (hu : u ∈ Icc 0 τ) (hw : g u ∈ Win J) : g u ∉ k.2.trace := by
  have h := A.sub hu
  rw [shore_bar ht] at h
  exact disjoint_left.1 (ha t ht) ⟨h, hw⟩

theorem along_arm (hJ : Fit J) (F : FlanksA J P Z x) {t : Side} (ht : J.e.wallValue (J.p.wall t) ≠ 0) {g : ℝ → Sph} {s τ : ℝ}
    (A : Arm J Z (x.key J .redraw) t g s τ) {v : ℝ} (hv : 0 < v) (hvs : v ≤ s) : Along J x t (g v) := by
  have hvτ := hvs.trans A.st
  have m : ∀ u ∈ Icc (0 : ℝ) 1, v * u ∈ Icc 0 v := fun u hu => ⟨mul_nonneg hv.le hu.1, mul_le_of_le_one_right hv.le hu.2⟩
  have m' : ∀ u ∈ Icc (0 : ℝ) 1, v * u ∈ Icc 0 τ := fun u hu => ⟨(m u hu).1, (m u hu).2.trans hvτ⟩
  refine ⟨fun u => g (v * u), A.cont.comp (by fun_prop) m', fun a ha b hb e => mul_left_cancel₀ hv.ne' (A.inj (m' a ha) (m' b hb) e),
    by simp [A.zero], by simp, fun u hu => ?_, ?_⟩
  · have h1 := A.near _ ⟨(m u hu).1, (m u hu).2.trans hvs⟩
    exact ⟨shore_cl F t (A.sub (m' u hu)), shore_arrCut F t (A.sub (m' u hu)), near_sub _ (by linarith [hJ.pos]) h1,
      A.slit_off F.apart ht (m' u hu) (near_win hJ h1)⟩
  · have hr : Icc v τ ⊆ Icc 0 τ := Icc_subset_Icc hv.le le_rfl
    filter_upwards [(A.closed hr).isOpen_compl.mem_nhds (A.end_off hv), (isOpen_near J.e _).mem_nhds (point_near J (-(5 * J.L)))] with q h1 h2 h3
    obtain ⟨w, hw, rfl⟩ := (A.im.symm ▸ flk_shore hJ F h3 h2 : q ∈ g '' Icc 0 τ)
    have hwv : w ≤ v := by
      by_contra h
      exact h1 ⟨w, ⟨(not_le.1 h).le, hw.2⟩, rfl⟩
    exact ⟨w / v, ⟨div_nonneg hw.1 hv.le, (div_le_one hv).2 hwv⟩, by
      show g (v * (w / v)) = _; rw [mul_div_cancel₀ _ hv.ne']⟩

theorem along_ray (hJ : Fit J) (F : FlanksA J P Z x) (hk : SlitA J (x.key J .redraw)) (s : Side)
    (ht : J.e.wallValue (J.p.wall (arriveSide J.e s)) = 0) {a : ℝ} (ha : s.sign * a < 0)
    (hn : J.e.turn (realPt a) ∈ J.e.near (-(6 * J.L))) (hoff : ∀ θ ∈ Ioc (0 : ℝ) 1, J.e.turn (realPt (θ * a)) ∉ (x.key J .redraw).2.trace) :
    Along J x (arriveSide J.e s) (J.e.turn (realPt a)) := by
  have ha0 : a ≠ 0 := by rintro rfl; simp at ha
  have e0 : J.e.turn (realPt 0) = J.e.turn (pt 0) := by simp [realPt]
  refine ⟨fun u => J.e.turn (realPt (u * a)), ?_, fun b _ c _ e => ?_, by simp [realPt], by simp, fun u hu => ?_, ?_⟩
  · exact ((turnHomeo J.e).continuous.comp (OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp
      (continuous_id.mul continuous_const)))).continuousOn
  · have h1 := OnePoint.coe_injective ((turnHomeo J.e).injective e)
    exact mul_right_cancel₀ ha0 (by exact_mod_cast h1)
  · refine ⟨turn_cl _ (line_cl _), half_arrCut x (line_turn _ _), (N11_4Avc.turn_near _).2 ?_, ?_⟩
    · refine lt_of_le_of_lt ?_ ((N11_4Avc.turn_near _).1 hn)
      rw [abs_mul, abs_of_nonneg hu.1]
      exact mul_le_of_le_one_left (abs_nonneg _) hu.2
    · rcases hu.1.eq_or_lt with h | h
      · show J.e.turn (realPt (u * a)) ∉ _
        rw [← h, zero_mul, e0]; exact end_slit hk
      · exact hoff u ⟨h, hu.2⟩
  · filter_upwards [(isOpen_near J.e _).mem_nhds (point_near J (-(Real.log |a|))), (isOpen_near J.e _).mem_nhds (point_near J (-(5 * J.L)))]
      with q h1 h2 h3
    have h4 := flk_shore hJ F h3 h2
    rw [shore_wall ht] at h4
    obtain ⟨b, hb, rfl⟩ := ray_form s h4 (near_win hJ h2)
    rw [N11_4Avc.turn_near, Real.exp_log (abs_pos.2 ha0)] at h1
    refine ⟨b / a, ?_, by show J.e.turn (realPt (b / a * a)) = _; rw [div_mul_cancel₀ _ ha0]⟩
    cases s
    · simp only [Side.sign, neg_one_mul] at ha hb
      have ha' : 0 < a := by linarith
      rw [abs_of_pos ha'] at h1
      exact ⟨div_nonneg (by linarith) ha'.le, (div_le_one ha').2 (abs_lt.1 h1).2.le⟩
    · simp only [Side.sign, one_mul] at ha hb
      rw [abs_of_neg ha] at h1
      exact ⟨div_nonneg_of_nonpos hb ha.le, (div_le_one_of_neg ha).2 (by linarith [(abs_lt.1 h1).1])⟩

end Lib.N11_4Awc
end IGBlueprint

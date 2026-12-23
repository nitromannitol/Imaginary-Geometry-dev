import IGBlueprint.Lib.N79_1RulLauPts
import IGBlueprint.Lib.N79_1RulRayOne
import IGBlueprint.Lib.N79_1RulLocMea

/-!
# `LaunchStep`: one line and one line of the edge, the window

`off_near`: near a point of the held line, a point of the strip which is not on the common piece is off the line of the edge.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N79_1Rul.Lau

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1Rul IGBlueprint.Lib.N79_1Rul.Law IGBlueprint.Lib.N79_1Rul.Rai IGBlueprint.Lib.N79_1Rul.Ray
open IGBlueprint.Lib.N79_1PosSta (E map_facts maps_window)

variable {I : AnnularCut} {A L : Curve} {u v a b c ε : ℝ} {τ : ℝ → ℝ}

theorem Hug.val (h : Hug I L c ε) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : L.run t = pt (value (L.run t)) ∧ 0 ≤ (value (L.run t)).re ∧
    (value (L.run t)).re < I.modulus ∧ |(value (L.run t)).im - c| ≤ ε := by
  obtain ⟨w, h1, h2⟩ := h.near t ht
  rw [h1]; exact ⟨rfl, h2⟩

theorem Hug.inj (h : Hug I L c ε) : InjOn (fun t => value (L.run t)) (Icc 0 1) := fun s hs t ht e =>
  h.simple hs ht (by rw [(h.val hs).1, (h.val ht).1]; exact congrArg pt e)

theorem Hug.cont (h : Hug I L c ε) : ContinuousOn (fun t => value (L.run t)) (Icc 0 1) := fun t ht => by
  have h1 : ContinuousAt value (L.run t) := by rw [(h.val ht).1]; exact SphereRiemann.continuousAt_value _
  exact ContinuousAt.comp_continuousWithinAt (g := value) (f := L.run) h1 (N1_2.continuousOn_run L t ht)

theorem Hug.im (h : Hug I L c ε) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    |(value (L.run s)).im - (value (L.run t)).im| < π := by
  have h1 := abs_le.1 (h.val hs).2.2.2
  have h2 := abs_le.1 (h.val ht).2.2.2
  have h3 := h.small
  rw [abs_lt]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- **The window off a line of the edge, near the common piece.** -/
theorem off_near (hI : I.marked) (h : Hug I L c ε) (hr : Run A L u v a b τ) {s₀ : ℝ} (hs : s₀ ∈ Ioo u v) :
    ∃ δ > 0, ∀ w ∈ Metric.ball (value (A.run s₀)) δ, w ∈ I.openStrip → (∀ s ∈ Ioo u v, w ≠ value (A.run s)) → look I w ∈ points (off I L) := by
  have hr0 : τ s₀ ∈ Icc (0 : ℝ) 1 := ⟨hr.a0.trans (hr.maps _ hs).1.le, (hr.maps _ hs).2.le.trans hr.b1⟩
  set K := (fun t => value (L.run t)) '' Icc (0 : ℝ) 1 with hK
  have hKc : IsClosed K := (isCompact_Icc.image_of_continuousOn h.cont).isClosed
  set K' := (fun t => value (L.run t)) '' (Icc (0 : ℝ) 1 \ Ioo a b) with hK'
  have hKc' : IsClosed K' := ((isCompact_Icc.diff isOpen_Ioo).image_of_continuousOn (h.cont.mono sdiff_subset)).isClosed
  have h0 : value (A.run s₀) ∉ K' := by
    rintro ⟨t, ht, e⟩
    rw [hr.run _ hs] at e
    exact ht.2 (h.inj ht.1 hr0 e ▸ hr.maps _ hs)
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 hKc'.isOpen_compl _ h0
  refine ⟨min δ 1, lt_min hδ one_pos, fun w hw hws hoff => ?_⟩
  set O := Metric.ball (value (A.run s₀)) (min δ 1) ∩ I.openStrip ∩ Kᶜ with hO
  have hOo : IsOpen O := (Metric.isOpen_ball.inter (isOpen_strip I)).inter hKc.isOpen_compl
  have him : ∀ x ∈ O, |x.im - (value (A.run s₀)).im| < 1 := fun x hx => by
    have h1 := hx.1.1
    rw [Metric.mem_ball, dist_eq_norm] at h1
    exact (Complex.abs_im_le_norm (x - value (A.run s₀))).trans_lt (h1.trans_le (min_le_right _ _))
  have hOi : InjOn (E I) O := N79_1Pos.inj_near hI (fun x hx => hx.1.2) fun x hx y hy => by
    have h1 := abs_lt.1 (him x hx); have h2 := abs_lt.1 (him y hy)
    have h3 := Real.pi_gt_three
    first
      | (rw [abs_lt]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2])
  have hd : DifferentiableOn ℂ (E I) O := (map_facts hI).1.mono fun x hx => hx.1.2
  have hG : IsOpen (E I '' O) := (N79_1Cut.isOpen_image_and_inverse hOo hd hOi).1
  have hGU : E I '' O ⊆ points I.window := by rintro _ ⟨x, hx, rfl⟩; exact maps_window hI hx.1.2
  have hwO : w ∈ O := ⟨⟨hw, hws⟩, by
    rintro ⟨t, ht, e⟩
    by_cases h1 : t ∈ Ioo a b
    · obtain ⟨s, hs1, rfl⟩ := hr.surj t h1
      exact hoff s hs1 (by rw [hr.run s hs1]; exact e.symm)
    · exact hb (Metric.ball_subset_ball (min_le_left _ _) hw) ⟨t, ⟨ht, h1⟩, e⟩⟩
  refine (Loc.sub_off hG hGU L).2 ?_ ⟨w, hwO, rfl⟩
  rintro _ ⟨t, ht, rfl⟩ ⟨_, ⟨x, hx, rfl⟩, e⟩
  have h1 : I.logPoint (value (L.run t)) ∈ I.region := by
    rw [← e]; exact interior_subset (s := pt ⁻¹' I.region) (maps_window hI hx.1.2)
  have h2 := Loc.strip_of_region hI h1
  have h3 : E I x = E I (value (L.run t)) := by
    have h4 : pt (E I x) = pt (E I (value (L.run t))) := e.trans (pt_look hI h2).symm
    exact OnePoint.coe_injective h4
  obtain ⟨j, hj⟩ := (map_facts hI).2.1 _ hx.1.2 _ h2 h3
  have h5 := abs_lt.1 (him x hx)
  have h6 := abs_lt.1 (h.im ht hr0)
  rw [← hr.run _ hs] at h6
  have h7 := congrArg Complex.im hj
  simp at h7
  have h8 := Real.pi_gt_three
  have h9 : j = 0 := Int.abs_lt_one_iff.1 (by
    have h10 : |(j : ℝ)| < 1 := by
      rw [abs_lt]; constructor <;> nlinarith [h5.1, h5.2, h6.1, h6.2]
    exact_mod_cast h10)
  refine hx.2 ⟨t, ht, ?_⟩
  show value (L.run t) = x
  rw [hj, h9]; simp

end IGBlueprint.Lib.N79_1Rul.Lau

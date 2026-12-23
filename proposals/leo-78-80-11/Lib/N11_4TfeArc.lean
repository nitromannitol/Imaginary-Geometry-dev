import IGBlueprint.Lib.N11_4TfaRoot
import IGBlueprint.Lib.N11_4TfrSid
import IGBlueprint.Lib.N11_4TfrLft

/-! # Node 11.4, the third gate, `ReadStep`: a crosscut of the half plane

`u` runs from `y₀` to `y₁ > y₀` in the upper half plane. `Bel`: the points inside the arc, with the open interval between its ends. It is open and closed in the
closed half plane off the arc (`Cut.sep`). -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Tfe
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4
open InteractingSLE.WangWu InteractingSLE.Foundations.ThetaCurve LQGMetric.JordanMap

/-- An arc in the upper half plane between two points of the line. -/
structure Cut (u : ℝ → ℂ) (y₀ y₁ : ℝ) : Prop where
  isArc : IsArcFrom u y₀ y₁
  pos : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < (u s).im
  lt : y₀ < y₁

/-- The segment of the line under the arc. -/
def seg (y₀ y₁ : ℝ) (s : ℝ) : ℂ := ((y₀ + s * (y₁ - y₀) : ℝ) : ℂ)

/-- The closed curve. -/
def loop (u : ℝ → ℂ) (y₀ y₁ : ℝ) : Set ℂ := arc u ∪ arc (seg y₀ y₁)

/-- What lies under the arc, with the open interval. -/
def Bel (u : ℝ → ℂ) (y₀ y₁ : ℝ) : Set ℂ := jordanIn (loop u y₀ y₁) ∪ {z | z.im = 0 ∧ z.re ∈ Ioo y₀ y₁}

variable {u : ℝ → ℂ} {y₀ y₁ : ℝ}

theorem mem_seg (h : y₀ < y₁) {z : ℂ} : z ∈ arc (seg y₀ y₁) ↔ z.im = 0 ∧ z.re ∈ Icc y₀ y₁ := by
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨Complex.ofReal_im _, by rw [seg, Complex.ofReal_re]; constructor <;> nlinarith [hs.1, hs.2]⟩
  · rintro ⟨h1, h2⟩
    have h3 : 0 < y₁ - y₀ := sub_pos.2 h
    refine ⟨(z.re - y₀) / (y₁ - y₀), ⟨div_nonneg (sub_nonneg.2 h2.1) h3.le, (div_le_one h3).2 (by linarith [h2.2])⟩, ?_⟩
    rw [seg, div_mul_cancel₀ _ h3.ne', add_sub_cancel]
    exact Complex.ext rfl (by rw [Complex.ofReal_im, h1])

theorem low_out {J : Set ℂ} (hn : ∀ z ∈ J, 0 ≤ z.im) : {z : ℂ | z.im < 0} ⊆ jordanOut J := by
  refine subset_jordanOut_of_not_isBounded (convex_halfSpace_im_lt 0).isPreconnected (fun z hz h => absurd (hn z h) (not_le.2 hz)) fun hb => ?_
  obtain ⟨R, hR⟩ := hb.subset_closedBall 0
  have := hR (show (⟨0, -(|R| + 1)⟩ : ℂ) ∈ {z : ℂ | z.im < 0} by show -(|R| + 1) < 0; linarith [abs_nonneg R])
  rw [mem_closedBall_zero_iff] at this
  have h2 := (Complex.abs_im_le_norm _).trans this
  simp only [abs_neg] at h2
  rw [abs_of_pos (by linarith [abs_nonneg R] : (0 : ℝ) < |R| + 1)] at h2
  linarith [le_abs_self R]

/-- The inside lies in the open half plane. -/
theorem inn_pos {J : Set ℂ} (hJ : IsJordanCurve J) (hn : ∀ z ∈ J, 0 ≤ z.im) {z : ℂ} (hz : z ∈ jordanIn J) : 0 < z.im := by
  by_contra k
  have hc : z ∈ closure {z : ℂ | z.im < 0} := by rw [Complex.closure_setOfPred_im_lt]; exact not_lt.1 k
  obtain ⟨w, hw, hw'⟩ := mem_closure_iff.1 hc _ (isOpen_jordanIn hJ) hz
  exact disjoint_left.1 (disjoint_jordanIn_jordanOut _) hw (low_out hn hw')

namespace Cut
variable (C : Cut u y₀ y₁)
include C

theorem real {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (h : (u s).im = 0) : u s = y₀ ∨ u s = y₁ := by
  rcases hs.1.eq_or_lt with rfl | h0
  · exact Or.inl C.isArc.2.2.1
  rcases hs.2.eq_or_lt with rfl | h1
  · exact Or.inr C.isArc.2.2.2
  · exact absurd h (C.pos s ⟨h0, h1⟩).ne'

theorem nonneg {z : ℂ} (hz : z ∈ arc u) : 0 ≤ z.im := by
  obtain ⟨s, hs, rfl⟩ := hz
  by_contra k
  rcases hs.1.eq_or_lt with rfl | h0
  · rw [C.isArc.2.2.1] at k; exact k (Complex.ofReal_im _).ge
  rcases hs.2.eq_or_lt with rfl | h1
  · rw [C.isArc.2.2.2] at k; exact k (Complex.ofReal_im _).ge
  · exact k (C.pos s ⟨h0, h1⟩).le

theorem jordan : IsJordanCurve (loop u y₀ y₁) := by
  have hv : IsArcFrom (seg y₀ y₁) y₀ y₁ := by
    refine ⟨(Complex.continuous_ofReal.comp (continuous_const.add (continuous_id.mul continuous_const))).continuousOn, fun s _ t _ e => ?_, by simp [seg], by simp [seg]⟩
    have := Complex.ofReal_injective e
    exact mul_right_cancel₀ (sub_ne_zero.2 C.lt.ne') (add_left_cancel this)
  refine isJordanCurve_arc_union C.isArc hv ?_
  rintro _ ⟨⟨s, hs, rfl⟩, h⟩
  exact C.real hs ((mem_seg C.lt).1 h).1

theorem im_nonneg {z : ℂ} (hz : z ∈ loop u y₀ y₁) : 0 ≤ z.im := hz.elim C.nonneg fun h => ((mem_seg C.lt).1 h).1.ge

theorem inn_pos {z : ℂ} (hz : z ∈ jordanIn (loop u y₀ y₁)) : 0 < z.im := N11_4Tfe.inn_pos C.jordan (fun _ h => C.im_nonneg h) hz

/-- Over the interval one is inside. -/
theorem near {y : ℝ} (hy : y ∈ Ioo y₀ y₁) : ∃ ε > 0, ∀ z ∈ Metric.ball (y : ℂ) ε, 0 < z.im → z ∈ jordanIn (loop u y₀ y₁) := by
  have yu : (y : ℂ) ∉ arc u := by
    rintro ⟨s, hs, e⟩
    rcases C.real hs (by rw [e]; exact Complex.ofReal_im _) with k | k
    · exact hy.1.ne' (Complex.ofReal_injective (e.symm.trans k))
    · exact hy.2.ne (Complex.ofReal_injective (e.symm.trans k))
  have uc : IsClosed (arc u) := (isCompact_Icc.image_of_continuousOn C.isArc.1).isClosed
  obtain ⟨ε, hε, hεu⟩ := Metric.isOpen_iff.1 uc.isOpen_compl _ yu
  have hub : IsPreconnected ({z : ℂ | 0 < z.im} ∩ Metric.ball (y : ℂ) ε) := ((convex_halfSpace_im_gt 0).inter (convex_ball _ _)).isPreconnected
  have hsub : {z : ℂ | 0 < z.im} ∩ Metric.ball (y : ℂ) ε ⊆ (loop u y₀ y₁)ᶜ := by
    rintro z ⟨h1, h2⟩ (h | h)
    · exact hεu h2 h
    · exact absurd ((mem_seg C.lt).1 h).1 (ne_of_gt h1)
  refine ⟨ε, hε, fun z hz h0 => (subset_jordanIn_or_subset_jordanOut C.jordan hub hsub).resolve_right (fun hO => ?_) ⟨h0, hz⟩⟩
  have hyJ : (y : ℂ) ∈ loop u y₀ y₁ := Or.inr ((mem_seg C.lt).2 ⟨Complex.ofReal_im _, by rw [Complex.ofReal_re]; exact Ioo_subset_Icc_self hy⟩)
  obtain ⟨w, hw, wi⟩ := mem_closure_iff.1 (mem_closure_jordanIn C.jordan hyJ) _ Metric.isOpen_ball (Metric.mem_ball_self hε)
  exact disjoint_left.1 (disjoint_jordanIn_jordanOut _) wi (hO ⟨C.inn_pos wi, hw⟩)

theorem bel_nonneg {z : ℂ} (hz : z ∈ Bel u y₀ y₁) : 0 ≤ z.im := hz.elim (fun h => (C.inn_pos h).le) fun h => h.1.ge

theorem bel_open {z : ℂ} (hz : z ∈ Bel u y₀ y₁) : z ∈ interior (Bel u y₀ y₁ ∪ {z | z.im < 0}) := by
  rw [mem_interior_iff_mem_nhds]
  rcases hz with h | ⟨h1, h2⟩
  · exact mem_of_superset ((isOpen_jordanIn C.jordan).mem_nhds h) fun w hw => Or.inl (Or.inl hw)
  · have e : ((z.re : ℝ) : ℂ) = z := Complex.ext rfl (by rw [Complex.ofReal_im, h1])
    obtain ⟨ε, hε, h⟩ := C.near h2
    rw [e] at h
    filter_upwards [Metric.ball_mem_nhds z hε, (isOpen_Ioo.preimage Complex.continuous_re).mem_nhds h2] with w w1 w2
    rcases lt_trichotomy w.im 0 with k | k | k
    · exact Or.inr k
    · exact Or.inl (Or.inr ⟨k, w2⟩)
    · exact Or.inl (Or.inl (h w w1 k))

theorem bel_bdd : Bornology.IsBounded (Bel u y₀ y₁) := by
  have h1 := isBounded_jordanIn C.jordan
  have h2 : Bornology.IsBounded (arc (seg y₀ y₁)) := ((isCompact_of_isJordanCurve' C.jordan).isBounded).subset subset_union_right
  exact (h1.union h2).subset (union_subset_union_right _ fun z hz => (mem_seg C.lt).2 ⟨hz.1, Ioo_subset_Icc_self hz.2⟩)

theorem bel_closure : closure (Bel u y₀ y₁) ⊆ Bel u y₀ y₁ ∪ arc u := by
  have hs : closure (Bel u y₀ y₁) ⊆ jordanIn (loop u y₀ y₁) ∪ loop u y₀ y₁ := by
    refine closure_minimal (union_subset subset_union_left fun z hz => Or.inr (Or.inr ((mem_seg C.lt).2 ⟨hz.1, Ioo_subset_Icc_self hz.2⟩))) ?_
    rw [← closure_jordanIn C.jordan]; exact isClosed_closure
  intro z hz
  rcases hs hz with h | h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inr h
  · obtain ⟨h1, h2⟩ := (mem_seg C.lt).1 h
    rcases h2.1.eq_or_lt with k | k
    · exact Or.inr ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [C.isArc.2.2.1]; exact Complex.ext k h1.symm⟩
    rcases h2.2.eq_or_lt with k' | k'
    · exact Or.inr ⟨1, ⟨zero_le_one, le_rfl⟩, by rw [C.isArc.2.2.2]; exact Complex.ext k'.symm h1.symm⟩
    · exact Or.inl (Or.inr ⟨h1, k, k'⟩)

theorem not_bel {z : ℂ} (hz : z ∈ arc u) : z ∉ Bel u y₀ y₁ := by
  rintro (h | ⟨h1, h2⟩)
  · exact h.1 (Or.inl hz)
  · obtain ⟨s, hs, rfl⟩ := hz
    rcases C.real hs h1 with e | e <;> rw [e, Complex.ofReal_re] at h2
    · exact lt_irrefl _ h2.1
    · exact lt_irrefl _ h2.2

/-- **The part under the arc is open and closed in the closed half plane off the arc.** -/
theorem sep {Y : Set Sph} (hY : IsPreconnected Y) (hh : Y ⊆ closure half) (ho : Disjoint Y (pt '' arc u)) (hm : (Y ∩ pt '' Bel u y₀ y₁).Nonempty) :
    Y ⊆ pt '' Bel u y₀ y₁ := by
  have hK : IsClosed (pt '' closure (Bel u y₀ y₁)) := (C.bel_bdd.isCompact_closure.image OnePoint.continuous_coe).isClosed
  have hO : IsOpen (pt '' interior (Bel u y₀ y₁ ∪ {z | z.im < 0})) := OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_interior
  have key : ∀ p ∈ Y, p ∈ pt '' closure (Bel u y₀ y₁) → p ∈ pt '' Bel u y₀ y₁ := by
    rintro _ hp ⟨z, hz, rfl⟩
    exact ⟨z, (C.bel_closure hz).resolve_right fun k => disjoint_left.1 ho hp ⟨z, k, rfl⟩, rfl⟩
  have mono : ∀ p ∈ pt '' Bel u y₀ y₁, p ∈ pt '' interior (Bel u y₀ y₁ ∪ {z | z.im < 0}) := by
    rintro _ ⟨z, hz, rfl⟩; exact ⟨z, C.bel_open hz, rfl⟩
  by_contra hn
  obtain ⟨p, hp, hpn⟩ := not_subset.1 hn
  obtain ⟨q, hq, hqb⟩ := hm
  obtain ⟨w, hw, ⟨z, hz, rfl⟩, w2⟩ := hY _ _ hO hK.isOpen_compl (fun x hx => by
    by_cases k : x ∈ pt '' closure (Bel u y₀ y₁)
    · exact Or.inl (mono x (key x hx k))
    · exact Or.inr k) ⟨q, hq, mono q hqb⟩ ⟨p, hp, fun k => hpn (key p hp k)⟩
  rcases interior_subset hz with k | k
  · exact w2 ⟨z, subset_closure k, rfl⟩
  · exact absurd (show (0 : ℝ) ≤ z.im from N1_1.mem_closure_half (hh hw)) (not_le.2 k)

/-- The complement in the closed half plane is closed. -/
theorem rest_closed : IsClosed (closure half \ pt '' Bel u y₀ y₁) := by
  have hO : IsOpen (pt '' interior (Bel u y₀ y₁ ∪ {z | z.im < 0})) := OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_interior
  have : closure half \ pt '' Bel u y₀ y₁ = closure half ∩ (pt '' interior (Bel u y₀ y₁ ∪ {z | z.im < 0}))ᶜ := by
    ext p
    refine and_congr_right fun hp => not_congr ⟨?_, ?_⟩
    · rintro ⟨z, hz, rfl⟩; exact ⟨z, C.bel_open hz, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, (interior_subset hz).resolve_right fun k => absurd (show (0 : ℝ) ≤ z.im from N1_1.mem_closure_half hp) (not_le.2 k), rfl⟩
  rw [this]
  exact isClosed_closure.inter hO.isClosed_compl

theorem real_bel {y : ℝ} : realPt y ∈ pt '' Bel u y₀ y₁ ↔ y ∈ Ioo y₀ y₁ := by
  constructor
  · rintro ⟨z, hz, e⟩
    have e' : z = y := OnePoint.coe_injective e
    subst e'
    rcases hz with k | k
    · exact absurd (C.inn_pos k) (by rw [Complex.ofReal_im]; exact lt_irrefl _)
    · simpa using k.2
  · intro h
    exact ⟨y, Or.inr ⟨Complex.ofReal_im _, by rwa [Complex.ofReal_re]⟩, rfl⟩

end Cut

end IGBlueprint.Lib.N11_4Tfe

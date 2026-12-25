import MoT.S13ODef
import MoT.S10Sg

/-!
# 13.O, part A: the length on both rays from the lengths on the single rays
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open QuantumZipper (IsVagueLimitOnR)
open scoped ENNReal

namespace MoT.S13O

open MoT.Anc

variable {γ : ℝ} {g : HField} {s : Side}

theorem sign_mul_self (s : Side) (x : ℝ) : s.sign * (s.sign * x) = x := by cases s <;> simp [Side.sign]

theorem isOpen_ray (s : Side) : IsOpen s.ray := isOpen_lt continuous_const (continuous_const.mul continuous_id)

theorem ray_union (s : Side) : ({0}ᶜ : Set ℝ) = s.ray ∪ s.opp.ray := by
  ext x
  cases s <;> simp only [mem_compl_iff, mem_singleton_iff, mem_union, Side.ray, Side.opp, Side.sign, mem_ofPred_eq, neg_mul, one_mul, neg_pos]
  exacts [lt_or_lt_iff_ne.symm, (ne_comm.trans lt_or_lt_iff_ne.symm)]

theorem ray_disjoint (s : Side) : Disjoint s.ray s.opp.ray := by
  rw [Set.disjoint_left]
  intro x hx hx'
  cases s <;> simp only [Side.ray, Side.opp, Side.sign, mem_ofPred_eq, neg_mul, one_mul, neg_pos] at hx hx' <;> linarith

theorem ray_subset (s : Side) : s.ray ⊆ ({0}ᶜ : Set ℝ) := by rw [ray_union s]; exact subset_union_left

/-- The reflection of a set of distances is a set of points on the ray. -/
theorem image_sign (s : Side) (B : Set ℝ) : (fun x => s.sign * x) '' B = (fun x => s.sign * x) ⁻¹' B :=
  congrFun (Set.image_eq_preimage_of_inverse (sign_mul_self s) (sign_mul_self s)) B

theorem image_subset (s : Side) {B : Set ℝ} (hB : B ⊆ Ioi 0) : (fun x => s.sign * x) '' B ⊆ s.ray := by
  rw [image_sign]; exact fun x hx => hB hx

/-- Limits on two disjoint open sets give a limit on the union, for approximations which are locally finite. -/
theorem limit_union {I J : Set ℝ} (hI : IsOpen I) (hJ : IsOpen J) (hd : Disjoint I J) {νs : ℕ → Measure ℝ}
    (hf : ∀ k, IsLocallyFiniteMeasure (νs k)) {μ ν : Measure ℝ} (h : IsVagueLimitOnR I νs μ) (h' : IsVagueLimitOnR J νs ν) :
    IsVagueLimitOnR (I ∪ J) νs (μ + ν) := by
  -- a part of a test function
  have part : ∀ {A B : Set ℝ}, IsOpen A → IsOpen B → Disjoint A B → ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f →
      tsupport f ⊆ A ∪ B → Continuous (A.indicator f) ∧ HasCompactSupport (A.indicator f) ∧ tsupport (A.indicator f) ⊆ A := by
    intro A B hA hB hAB f h1 h2 h3
    have hc : IsClosed (tsupport f ∩ A) := by
      have : tsupport f ∩ A = tsupport f ∩ Bᶜ := by
        ext x; constructor
        · exact fun hx => ⟨hx.1, Set.disjoint_left.1 hAB hx.2⟩
        · exact fun hx => ⟨hx.1, (h3 hx.1).resolve_right hx.2⟩
      rw [this]; exact (isClosed_tsupport f).inter hB.isClosed_compl
    have hs : tsupport (A.indicator f) ⊆ tsupport f ∩ A := by
      refine closure_minimal (fun x hx => ?_) hc
      rw [Function.mem_support, Set.indicator_apply_ne_zero] at hx
      exact ⟨subset_tsupport f hx.2, hx.1⟩
    refine ⟨continuous_iff_continuousAt.2 fun x => ?_, h2.of_isClosed_subset (isClosed_tsupport _) (hs.trans inter_subset_left),
      hs.trans inter_subset_right⟩
    by_cases hx : x ∈ A
    · exact h1.continuousAt.congr (Filter.eventuallyEq_of_mem (hA.mem_nhds hx) fun y hy => (Set.indicator_of_mem hy f).symm)
    · have hx' : x ∉ tsupport (A.indicator f) := fun h => hx (hs h).2
      exact (continuousAt_const (y := (0 : ℝ))).congr (notMem_tsupport_iff_eventuallyEq.1 hx').symm
  refine ⟨?_, fun K hK hKU => ?_, fun f h1 h2 h3 => ?_⟩
  · rw [Measure.add_apply, measure_mono_null (compl_subset_compl.2 subset_union_left) h.1,
      measure_mono_null (compl_subset_compl.2 subset_union_right) h'.1, add_zero]
  · have k1 : IsCompact (K \ J) := hK.diff hJ
    have k2 : IsCompact (K \ I) := hK.diff hI
    have m1 : μ K ≤ μ (K \ J) := by
      refine (measure_mono (t := (K \ J) ∪ Iᶜ) fun x hx => ?_).trans ((measure_union_le _ _).trans (by rw [h.1, add_zero]))
      by_cases hI : x ∈ I
      · exact Or.inl ⟨hx, Set.disjoint_left.1 hd hI⟩
      · exact Or.inr hI
    have m2 : ν K ≤ ν (K \ I) := by
      refine (measure_mono (t := (K \ I) ∪ Jᶜ) fun x hx => ?_).trans ((measure_union_le _ _).trans (by rw [h'.1, add_zero]))
      by_cases hJ : x ∈ J
      · exact Or.inl ⟨hx, Set.disjoint_right.1 hd hJ⟩
      · exact Or.inr hJ
    rw [Measure.add_apply]
    exact ENNReal.add_lt_top.2 ⟨m1.trans_lt (h.2.1 _ k1 fun x hx => (hKU hx.1).resolve_right hx.2),
      m2.trans_lt (h'.2.1 _ k2 fun x hx => (hKU hx.1).resolve_left hx.2)⟩
  · obtain ⟨a1, a2, a3⟩ := part hI hJ hd f h1 h2 h3
    obtain ⟨b1, b2, b3⟩ := part hJ hI hd.symm f h1 h2 (by rwa [union_comm])
    have hs : f = fun x => I.indicator f x + J.indicator f x := by
      funext x
      by_cases hx : x ∈ I
      · simp [hx, Set.disjoint_left.1 hd hx]
      · by_cases hx' : x ∈ J
        · simp [hx, hx']
        · simp [hx, hx', image_eq_zero_of_notMem_tsupport fun h => (h3 h).elim hx hx']
    -- integrals against the limits
    have i1 : ∀ {A : Set ℝ} {ρ : Measure ℝ}, ρ Aᶜ = 0 → ∫ x, f x ∂ρ = ∫ x, A.indicator f x ∂ρ := fun {A ρ} h0 =>
      integral_congr_ae (by
        filter_upwards [show ∀ᵐ x ∂ρ, x ∈ A from h0] with x hx
        rw [Set.indicator_of_mem hx])
    have i2 : ∀ {A : Set ℝ} {ρ : Measure ℝ} {φ : ℝ → ℝ}, (∀ K, IsCompact K → K ⊆ A → ρ K < ⊤) → Continuous φ → HasCompactSupport φ →
        tsupport φ ⊆ A → Integrable φ ρ := fun {A ρ φ} hK c1 c2 c3 => by
      have : IntegrableOn φ (tsupport φ) ρ := c1.continuousOn.integrableOn_of_subset_isCompact c2 (isClosed_tsupport φ).measurableSet
        subset_rfl (hK _ c2 c3).ne
      exact (integrableOn_iff_integrable_of_support_subset (subset_tsupport φ)).1 this
    have j1 : Integrable f μ := (i2 h.2.1 a1 a2 a3).congr (by
      filter_upwards [show ∀ᵐ x ∂μ, x ∈ I from h.1] with x hx
      rw [Set.indicator_of_mem hx])
    have j2 : Integrable f ν := (i2 h'.2.1 b1 b2 b3).congr (by
      filter_upwards [show ∀ᵐ x ∂ν, x ∈ J from h'.1] with x hx
      rw [Set.indicator_of_mem hx])
    rw [integral_add_measure j1 j2, i1 h.1, i1 h'.1]
    refine ((h.2.2 _ a1 a2 a3).add (h'.2.2 _ b1 b2 b3)).congr fun k => ?_
    have := hf k
    rw [← integral_add (a1.integrable_of_hasCompactSupport a2) (b1.integrable_of_hasCompactSupport b2)]
    exact integral_congr_ae (ae_of_all _ fun x => (congrFun hs x).symm)

/-- If both rays have a length, `qLen` is the sum of the two. -/
theorem qLen_of_rays (h : IsVagueLimitOnR s.ray (lenSeq γ g) (qLenOn γ s.ray g)) (h' : InnerLimit γ g s) :
    ∃ ν, IsVagueLimitOnR s.opp.ray (lenSeq γ g) ν ∧ IsVagueLimitOnR {0}ᶜ (lenSeq γ g) (qLen γ g) ∧ qLen γ g = qLenOn γ s.ray g + ν := by
  obtain ⟨ν, hν⟩ := h'
  have hu := limit_union (isOpen_ray s) (isOpen_ray s.opp) (ray_disjoint s) (S10.lenSeq_locfin γ g) h hν
  rw [← ray_union s] at hu
  have e := S10.qLen_eq hu
  exact ⟨ν, hν, e ▸ hu, e⟩

theorem bankLen_apply (γ : ℝ) (g : HField) (s : Side) {B : Set ℝ} (hB : B ⊆ Ioi 0) (hm : MeasurableSet B) :
    bankLen γ g s B = qLen γ g ((fun x => s.sign * x) '' B) := by
  unfold bankLen
  rw [Measure.restrict_apply hm, inter_eq_left.2 hB, Measure.map_apply (measurable_const_mul _) hm, image_sign]

/-- If both rays have a length, the bank `s` is read on its own ray. -/
theorem bankLen_eq (h : IsVagueLimitOnR s.ray (lenSeq γ g) (qLenOn γ s.ray g)) (h' : InnerLimit γ g s) {B : Set ℝ} (hB : B ⊆ Ioi 0)
    (hm : MeasurableSet B) : bankLen γ g s B = qLenOn γ s.ray g ((fun x => s.sign * x) '' B) := by
  obtain ⟨ν, hν, -, e⟩ := qLen_of_rays h h'
  rw [bankLen_apply γ g s hB hm, e, Measure.add_apply,
    measure_mono_null (fun x hx => Set.disjoint_left.1 (ray_disjoint s) (image_subset s hB hx)) hν.1, add_zero]

/-- A field with a length on both rays together has one on each. -/
theorem innerLimit_of_limit {ν : Measure ℝ} (h : IsVagueLimitOnR {0}ᶜ (lenSeq γ g) ν) (s : Side) : InnerLimit γ g s :=
  ⟨_, QuantumZipper.E1.isVagueLimitOnR_restrict_open h (isOpen_ray s.opp) (ray_subset s.opp)⟩

/-- A bank which is not null has been read from a limit, so the other bank has a length too. -/
theorem innerLimit_of_diffuse {t : Side} (h : diffuseSupport (Ioi 0) (bankLen γ g t)) (s : Side) : InnerLimit γ g s := by
  by_cases he : ∃ ν, IsVagueLimitOnR {0}ᶜ (lenSeq γ g) ν
  · obtain ⟨ν, hν⟩ := he; exact innerLimit_of_limit hν s
  · have h0 : qLen γ g = 0 := dite_eq_right he
    have := h.2 (Ioi 0) subset_rfl isOpen_Ioi nonempty_Ioi
    simp [bankLen, h0] at this

end MoT.S13O

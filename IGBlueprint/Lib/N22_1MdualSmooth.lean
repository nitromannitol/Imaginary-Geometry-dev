import IGBlueprint.Lib.N22_1MdualHol
import IGBlueprint.Lib.N24_3FinHull

/-!
# Node 22.1: the mean of a ray agrees almost everywhere with a smooth function

On the exterior domain the mean is the exterior mean. On a component `D` of the complement of the
trace which is closed off by the ray, the mean is the pointwise limit of the exterior means at the
closing time. By `limit_dich` it is either smooth on `D` or equal almost everywhere on `D` to the
constant `junk`. So it agrees almost everywhere on the complement of the trace with a smooth
function (`exists_smooth`). No convergence of the exterior means at the closing time is needed.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal Real Classical ContDiff

namespace IGBlueprint.Lib.N22_1Mdual

open IGBlueprint IGBlueprint.Lib.N21_2Fin
open IGBlueprint.Lib.N22_1Fin (starts_exterior loss_le ne_zero_of_outside)

variable {e : PlaneRay} {s : ℝ}

theorem rd_of (hg : e.geometricTo s) {u : ℝ} (hu : u ≤ s) : reciprocalDisk (e.trace u) u (e.inv u) :=
  (hg.2.2.2 u hu).2.1.1

theorem isOpen_out (hg : e.geometricTo s) : IsOpen (e.outside s) :=
  (N21_3.isClosed_trace e s hg.1 hg.2.2.1).isOpen_compl

theorem ext_subset_out (e : PlaneRay) (s : ℝ) : e.exterior s ⊆ e.outside s := fun _ hz hzt =>
  connectedComponentIn_subset _ _ hz (mem_image_of_mem pt hzt)

/-- the component of a point of the complement of the trace -/
def cmp (e : PlaneRay) (s : ℝ) (z : ℂ) : Set ℂ := connectedComponentIn (e.outside s) z

theorem cmp_subset {t : ℝ} (hts : t ≤ s) {z w : ℂ} (hw : w ∈ cmp e s z) (hwt : w ∈ e.exterior t) :
    cmp e s z ⊆ e.exterior t := fun x hx => by
  have h1 : IsPreconnected (pt '' cmp e s z) :=
    isPreconnected_connectedComponentIn.image _ OnePoint.continuous_coe.continuousOn
  have h2 : pt '' cmp e s z ⊆ (pt '' e.trace t)ᶜ := by
    rintro _ ⟨y, hy, rfl⟩ ⟨y', hy', he⟩
    obtain rfl : y' = y := OnePoint.coe_injective he
    exact connectedComponentIn_subset _ _ hy (N21_3.trace_mono e hts hy')
  have h3 := h1.subset_connectedComponentIn (mem_image_of_mem pt hw) h2 (mem_image_of_mem pt hx)
  have h4 : pt w ∈ connectedComponentIn (pt '' e.trace t)ᶜ pole := hwt
  rw [← connectedComponentIn_eq h4] at h3
  exact h3

/-- **The mean on a closed off component.** -/
theorem loss_dich (hg : e.geometricTo s) (p : Seed) {z : ℂ} (hz : z ∈ e.outside s)
    (hze : z ∉ e.exterior s) :
    ContDiffOn ℝ ∞ (e.mean p s) (cmp e s z) ∨ ∀ᵐ w, w ∈ cmp e s z → e.mean p s w = junk := by
  have hDo : IsOpen (cmp e s z) := (isOpen_out hg).connectedComponentIn
  have hzD : z ∈ cmp e s z := mem_connectedComponentIn hz
  have hiff : ∀ t ≤ s, ∀ w ∈ cmp e s z, w ∈ e.exterior t ↔ z ∈ e.exterior t := fun t ht w hw =>
    ⟨fun h => cmp_subset ht hw h hzD, fun h => cmp_subset ht hzD h hw⟩
  have hne : ∀ w ∈ cmp e s z, w ∉ e.exterior s := fun w hw h => hze ((hiff s le_rfl w hw).1 h)
  have hloss : ∀ w ∈ cmp e s z, e.loss w = e.loss z := fun w hw => by
    unfold PlaneRay.loss
    congr 1
    ext u
    constructor <;> intro hu
    · have hus : u ≤ s := le_of_not_gt fun hh => hne w hw (exterior_anti e hh.le hu)
      exact (hiff u hus w hw).1 hu
    · have hus : u ≤ s := le_of_not_gt fun hh => hze (exterior_anti e hh.le hu)
      exact (hiff u hus w hw).2 hu
  have hls : e.loss z ≤ s := loss_le hg.1 (ne_zero_of_outside hz) hze
  have hbef : ∀ t < e.loss z, cmp e s z ⊆ e.exterior t := fun t ht => by
    obtain ⟨t₀, ht₀⟩ := starts_exterior hg.1 (ne_zero_of_outside hz)
    obtain ⟨u, hu, htu⟩ := exists_lt_of_lt_csSup ⟨t₀, ht₀ t₀ le_rfl⟩ ht
    exact cmp_subset (ht.le.trans hls) hzD (exterior_anti e htu.le hu)
  have hmean : ∀ w ∈ cmp e s z,
      e.mean p s w = limUnder (𝓝[<] (e.loss z)) fun t => e.extMean p t w := fun w hw => by
    unfold PlaneRay.mean
    rw [ite_eq_right (hne w hw), hloss w hw]
  have hrd : ∀ t : ℝ, ∃ Φ : (ℂ → ℂ) × (ℂ → ℂ), t < e.loss z →
      (∀ w ∈ e.exterior t, HasDerivAt Φ.1 (Φ.2 w) w) ∧
      (∀ w ∈ e.exterior t, e.extMean p t w = (Φ.1 w).re) ∧
      ∀ w (d : ℝ), 0 < d → ball w (d / 2) ⊆ e.exterior t → ‖Φ.2 w‖ ≤ lipA p / d := fun t => by
    by_cases ht : t < e.loss z
    · obtain ⟨Φ, Φ', h⟩ := extMean_hol (rd_of hg (ht.le.trans hls)) p
      exact ⟨(Φ, Φ'), fun _ => h⟩
    · exact ⟨(0, 0), fun h => (ht h).elim⟩
  choose Φ hΦ using hrd
  have h := limit_dich hDo isPreconnected_connectedComponentIn (l := 𝓝[<] (e.loss z))
    (u := fun t => e.extMean p t) (Φ := fun t => (Φ t).1) (Φ' := fun t => (Φ t).2) (lipA_nonneg p)
    (S := Iio (e.loss z)) self_mem_nhdsWithin (fun t ht w hw => (hΦ t ht).1 w (hbef t ht hw))
    (fun t ht w hw => (hΦ t ht).2.1 w (hbef t ht hw))
    (fun t ht w _ d hd hB => (hΦ t ht).2.2 w d hd (hB.trans (hbef t ht)))
  refine h.imp (fun h => h.congr hmean) fun h => ?_
  filter_upwards [h] with w hw hwD
  rw [hmean w hwD]; exact hw hwD

/-- **The mean agrees almost everywhere with a smooth function.** -/
theorem exists_smooth (hg : e.geometricTo s) (p : Seed) : ∃ G : ℂ → ℝ,
    ContDiffOn ℝ ∞ G (e.outside s) ∧ (∀ᵐ z, z ∈ e.outside s → e.mean p s z = G z) ∧
      ∀ z ∈ e.exterior s, G z = e.extMean p s z := by
  have hf := rd_of hg le_rfl
  have hOe := isOpen_ext hf
  let G : ℂ → ℝ := fun z => if z ∈ e.exterior s then e.extMean p s z else
    if ∀ᵐ w, w ∈ cmp e s z → e.mean p s w = junk then junk else e.mean p s z
  have hG1 : ∀ z ∈ e.exterior s, G z = e.extMean p s z := fun z hz => ite_eq_left hz
  -- on a closed off component
  have hloc : ∀ z ∈ e.outside s, z ∉ e.exterior s →
      ((∀ w ∈ cmp e s z, G w = e.mean p s w) ∧ ContDiffOn ℝ ∞ (e.mean p s) (cmp e s z)) ∨
      ((∀ w ∈ cmp e s z, G w = junk) ∧ ∀ᵐ w, w ∈ cmp e s z → e.mean p s w = junk) := fun z hz hze => by
    have hn : ∀ w ∈ cmp e s z, w ∉ e.exterior s := fun w hw h =>
      hze (cmp_subset le_rfl hw h (mem_connectedComponentIn hz))
    have hc : ∀ w ∈ cmp e s z, cmp e s w = cmp e s z := fun w hw => (connectedComponentIn_eq hw).symm
    by_cases h : ∀ᵐ w, w ∈ cmp e s z → e.mean p s w = junk
    · refine Or.inr ⟨fun w hw => ?_, h⟩
      show (if _ then _ else _) = _
      rw [ite_eq_right (hn w hw), hc w hw, ite_eq_left h]
    · refine Or.inl ⟨fun w hw => ?_, (loss_dich hg p hz hze).resolve_right h⟩
      show (if _ then _ else _) = _
      rw [ite_eq_right (hn w hw), hc w hw, ite_eq_right h]
  have hDo : ∀ z, IsOpen (cmp e s z) := fun z => (isOpen_out hg).connectedComponentIn
  refine ⟨G, fun z hz => ?_, ?_, hG1⟩
  · refine ContDiffAt.contDiffWithinAt ?_
    by_cases hze : z ∈ e.exterior s
    · exact ((extMean_smooth hf p).contDiffAt (hOe.mem_nhds hze)).congr_of_eventuallyEq
        (eventually_of_mem (hOe.mem_nhds hze) hG1)
    · have hn := (hDo z).mem_nhds (mem_connectedComponentIn hz)
      rcases hloc z hz hze with ⟨h1, h2⟩ | ⟨h1, -⟩
      · exact (h2.contDiffAt hn).congr_of_eventuallyEq (eventually_of_mem hn h1)
      · exact contDiffAt_const.congr_of_eventuallyEq (eventually_of_mem hn h1)
  · rw [ae_iff]
    refine measure_null_of_locally_null _ fun z hz => ?_
    replace hz : ¬(z ∈ e.outside s → e.mean p s z = G z) := hz
    rw [Classical.not_imp] at hz
    by_cases hze : z ∈ e.exterior s
    · exact absurd (by rw [hG1 z hze]; unfold PlaneRay.mean; exact ite_eq_left hze) hz.2
    · have hn := (hDo z).mem_nhds (mem_connectedComponentIn hz.1)
      rcases hloc z hz.1 hze with ⟨h1, -⟩ | ⟨h1, h2⟩
      · exact absurd (h1 z (mem_connectedComponentIn hz.1)).symm hz.2
      · refine ⟨{w | ¬(w ∈ cmp e s z → e.mean p s w = junk)}, ?_, ae_iff.1 h2⟩
        filter_upwards [mem_nhdsWithin_of_mem_nhds hn, self_mem_nhdsWithin] with w hw hw2 hw3
        exact hw2 fun _ => by rw [hw3 hw, h1 w hw]

end IGBlueprint.Lib.N22_1Mdual

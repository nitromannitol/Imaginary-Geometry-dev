import IGBlueprint.Lib.N27_4FinFacts
import InteractingSLE.Spec.Supplement.SBTail2Induction

/-!
# Node 27.4: closed tests at contacts of two flow lines

A line with an angle strictly between passes through every contact of the two lines
(`contact_on_left`, `contact_on_right`), and by 5.3 it misses every point at which one of them
enters a prescribed closed set before it returns to the real line (`enters_miss`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N27_4Fin

open IGBlueprint IGBlueprint.Lib.N5_2 IGBlueprint.Lib.N5_2Fin
open InteractingSLE
open InteractingSLE.Supp9B

/-- The path enters `K` at the time `s`. -/
def Enters (Γ : ℝ≥0 → ℂ) (K : Set ℂ) (s : ℝ≥0) : Prop := Γ s ∈ K ∧ ∀ᶠ r in 𝓝[<] s, Γ r ∉ K

theorem Rides.tendsto_left {a : Passage} {Γ : ℝ≥0 → ℂ} {ζ : ℝ≥0∞} {τ : ℝ → ℝ≥0} (h : Rides a Γ ζ τ)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : Tendsto τ (𝓝[<] t) (𝓝[<] (τ t)) := by
  have hm : ∀ᶠ u in 𝓝[<] t, u ∈ Ico (0 : ℝ) 1 ∧ u < t := by
    filter_upwards [Ioo_mem_nhdsLT ht.1] with u hu using ⟨⟨hu.1.le, hu.2.trans ht.2⟩, hu.2⟩
  refine tendsto_nhdsWithin_iff.2 ⟨?_, hm.mono fun u hu => h.mono hu.1 ⟨ht.1.le, ht.2⟩ hu.2⟩
  refine (h.cont t ⟨ht.1.le, ht.2⟩).tendsto.comp (tendsto_nhdsWithin_iff.2
    ⟨tendsto_id.mono_left nhdsWithin_le_nhds, hm.mono fun u hu => hu.1⟩)

theorem Rides.enters {a : Passage} {Γ : ℝ≥0 → ℂ} {ζ : ℝ≥0∞} {τ : ℝ → ℝ≥0} (h : Rides a Γ ζ τ)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (K : Set ℂ) : a.returning t K ↔ Enters Γ K (τ t) := by
  have ht' : t ∈ Ico (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
  have hm : ∀ᶠ u in 𝓝[<] t, u ∈ Ico (0 : ℝ) 1 := by
    filter_upwards [Ioo_mem_nhdsLT ht.1] with u hu using ⟨hu.1.le, hu.2.trans ht.2⟩
  show (a.pos t ∈ K ∧ _) ↔ (Γ (τ t) ∈ K ∧ _)
  rw [h.pos t ht']
  refine and_congr_right fun _ => ⟨fun h1 => ?_, fun h1 => ?_⟩
  · obtain ⟨c, hc, hsub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset).1 (h1.and hm)
    obtain ⟨c', hc1, hc2⟩ := exists_between (max_lt hc ht.1)
    have hc' : c' ∈ Ico (0 : ℝ) 1 := ⟨((le_max_right _ _).trans_lt hc1).le, hc2.trans ht.2⟩
    filter_upwards [Ioo_mem_nhdsLT (h.mono hc' ht' hc2)] with r hr
    obtain ⟨u, hu, rfl⟩ := h.surj r ((ENNReal.coe_lt_coe.2 hr.2).trans (h.lt t ht'))
    have h2 : c' < u := (h.mono.lt_iff_lt hc' hu).1 hr.1
    have h3 : u < t := (h.mono.lt_iff_lt hu ht').1 hr.2
    rw [← h.pos u hu]
    exact (hsub ⟨(le_max_left _ _).trans_lt (hc1.trans h2), h3⟩).1
  · filter_upwards [(h.tendsto_left ht).eventually h1, hm] with u h2 h3
    rwa [h.pos u h3]

/-- The clock of the completed trace of a nice path moved to its root. -/
theorem nice_rides {x : ℝ} {Γ : ℝ≥0 → ℂ} {ζ : ℝ≥0∞} (h : Nice x Γ ζ) (k θ : ℝ) :
    ∃ τ, Rides (boundaryPassage k θ (completedTrace (fun t => Γ t - x) ζ)) (fun t => Γ t - x) ζ τ ∧
      Regular (fun t => Γ t - x) ζ := by
  have hreg : Regular (fun t => Γ t - x) ζ := by
    refine ⟨h.reg.1.sub continuousOn_const, fun hz => ?_⟩
    have h1 := h.reg.2 hz
    have h2 : Continuous (translate (-(x : ℂ))) := continuous_translate _
    have h3 := (h2.tendsto pole).comp h1
    have h4 : translate (-(x : ℂ)) pole = pole := rfl
    rw [h4] at h3
    exact h3
  refine (rides_ct hreg (fun s hs t ht hst => h.inj hs ht (by simpa using hst)) h.pos ?_ ?_ k θ).imp
    fun τ hτ => ⟨hτ, hreg⟩
  · simp [h.zero]
  · intro t ht
    simpa using h.im t ht.le

theorem mem_trace_ct {Γ : ℝ≥0 → ℂ} {ζ : ℝ≥0∞} (hr : Regular Γ ζ) {r : ℝ≥0} (h : (r : ℝ≥0∞) ≤ ζ) :
    pt (Γ r) ∈ (completedTrace Γ ζ).trace := by
  have : Γ r ∈ (completedTrace Γ ζ).finiteTrace := by
    rw [finiteTrace_completed hr]
    exact ⟨r, h, rfl⟩
  exact this

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {k : ℝ}

/-- **The resampled line misses entry points of the first arc.** -/
theorem enters_miss (hk : flowing k) {x : ℝ} {ρ : Side} {w : Word} (hw : w.legal) {b : ℝ} (hb : -2 < b)
    {Γ Δ : Ω → ℝ≥0 → ℂ} {ζ ξ : Ω → ℝ≥0∞} (hΓ : ∀ᵐ ω ∂P, Nice x (Γ ω) (ζ ω) ∧
      N5_3Fin.Good (completedTrace (fun t => Γ ω t - x) (ζ ω)))
    (hΔ : ∀ᵐ ω ∂P, Nice x (Δ ω) (ξ ω)) {G : Ω → HField}
    (hC : Conditional P (fun ω => completedTrace (fun t => Γ ω t - x) (ζ ω))
      (fun ω => (completedTrace (fun t => Δ ω t - x) (ξ ω), G ω)) (ReadsSecond k ρ w b))
    {K : Set ℂ} (hK : IsClosed K) :
    ∀ᵐ ω ∂P, ∀ s : ℝ≥0, (s : ℝ≥0∞) < ζ ω → 0 < s → (∀ u ∈ Ioc 0 s, 0 < (Γ ω u).im) →
      Enters (Γ ω) K s → ∀ r : ℝ≥0, (r : ℝ≥0∞) ≤ ξ ω → Γ ω s ≠ Δ ω r := by
  let K' : Set Sph := (pt '' {z : ℂ | z + x ∈ Kᶜ})ᶜ
  have hK' : IsClosed K' := by
    refine (OnePoint.isOpenEmbedding_coe.isOpenMap _ ?_).isClosed_compl
    exact hK.isOpen_compl.preimage (by fun_prop)
  have hmem : ∀ z : ℂ, pt z ∈ K' ↔ z + x ∈ K := by
    intro z
    show ¬ (pt z ∈ pt '' _) ↔ _
    rw [not_iff_comm]
    constructor
    · intro h; exact ⟨z, h, rfl⟩
    · rintro ⟨z', hz', he⟩
      rw [← (OnePoint.coe_injective he : z' = z)]
      exact hz'
  have h1 := avoid_tests (P := P) (k := k) ⟨hk.1, hk.2.le⟩ (σ := ρ) hw hb (hΓ.mono fun _ h => h.2)
    (fun c μ h => h.1) hC hK'
  filter_upwards [h1, hΓ, hΔ] with ω h2 h3 h4 s hs h0 him hent r hr he
  obtain ⟨τ, hτ, hreg⟩ := nice_rides h3.1 k 0
  obtain ⟨-, -, hregΔ⟩ := nice_rides h4 k 0
  set A := completedTrace (fun t => Γ ω t - x) (ζ ω) with hA
  obtain ⟨t, ht, hts⟩ := hτ.surj s hs
  have ht0 : 0 < t := by
    rcases ht.1.eq_or_lt with h | h
    · rw [← h, hτ.zero] at hts
      exact absurd hts h0.ne
    · exact h
  have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨ht0, ht.2⟩
  have hrun : ∀ u ∈ Ico (0 : ℝ) 1, A.run u = pt (Γ ω (τ u) - x) := by
    intro u hu
    have h5 : value (A.run u) = Γ ω (τ u) - x := hτ.pos u hu
    have h6 : A.run u ≠ pole := by
      intro h
      have h7 : A.run 1 = pole := h3.2.2.2.1
      exact hu.2.ne (h3.2.1 ⟨hu.1, hu.2.le⟩ ⟨zero_le_one, le_rfl⟩ (h.trans h7.symm))
    rw [← h5]
    revert h6
    generalize A.run u = z
    intro h6
    induction z using OnePoint.rec with
    | infty => exact absurd rfl h6
    | coe z => rfl
  have hent' : (boundaryPassage k 0 A).returning t ((fun z => z + (x : ℂ)) ⁻¹' K) := by
    rw [hτ.enters ht', hts]
    refine ⟨?_, ?_⟩
    · show Γ ω s - x + x ∈ K
      rw [sub_add_cancel]; exact hent.1
    · filter_upwards [hent.2] with r hr
      show ¬ (Γ ω r - x + x ∈ K)
      rw [sub_add_cancel]; exact hr
  refine h2 t ht' ?_ ?_ ?_ ?_
  · intro u hu
    have hu' : u ∈ Ico (0 : ℝ) 1 := ⟨hu.1.le, hu.2.trans_lt ht.2⟩
    rw [hrun u hu']
    have h5 : τ u ∈ Ioc 0 s := by
      refine ⟨?_, ?_⟩
      · rw [← hτ.zero]; exact hτ.mono ⟨le_rfl, one_pos⟩ hu' hu.1
      · rw [← hts]; exact hτ.mono.monotoneOn hu' ht hu.2
    refine ⟨_, ?_, rfl⟩
    show 0 < (Γ ω (τ u) - x).im
    simpa using him _ h5
  · rw [hrun t ht, hmem]
    have := hent'.1
    rwa [show (boundaryPassage k 0 A).pos t = _ from hτ.pos t ht] at this
  · have hm : ∀ᶠ u in 𝓝[<] t, u ∈ Ico (0 : ℝ) 1 := by
      filter_upwards [Ioo_mem_nhdsLT ht0] with u hu using ⟨hu.1.le, hu.2.trans ht.2⟩
    filter_upwards [hent'.2, hm] with u h5 h6
    rw [hrun u h6, hmem]
    rwa [show (boundaryPassage k 0 A).pos u = _ from hτ.pos u h6] at h5
  · rw [hrun t ht, hts, he]
    exact mem_trace_ct hregΔ hr

variable {b : Steps} {h : Ω → HField}

/-- **A between line from the left root passes through the contacts.** -/
theorem contact_on_left (hk : flowing k) (hb : b.valid) (hh : IsGFFWithBoundaryData P h b.value b.changes)
    {x₁ x₂ θ₁ θ₂ θ : ℝ} (hx : x₂ ≤ x₁) (h1 : θ₁ < θ) (h2 : θ < θ₂) {Γ₁ Γ₂ Δ : Ω → ℝ≥0 → ℂ}
    {ζ₁ ζ₂ ξ : Ω → ℝ≥0∞} (hF₁ : IsFlowLine k b.value b.changes x₁ θ₁ P h Γ₁ ζ₁)
    (hF₂ : IsFlowLine k b.value b.changes x₂ θ₂ P h Γ₂ ζ₂)
    (hG : IsFlowLine k b.value b.changes x₂ θ P h Δ ξ)
    (n₁ : ∀ᵐ ω ∂P, Nice x₁ (Γ₁ ω) (ζ₁ ω)) (n₂ : ∀ᵐ ω ∂P, Nice x₂ (Γ₂ ω) (ζ₂ ω))
    (n : ∀ᵐ ω ∂P, ξ ω = ⊤ ∧ IsProperCurve (Δ ω) ∧ Δ ω 0 = x₂) :
    ∀ᵐ ω ∂P, ∀ s t : ℝ≥0, (s : ℝ≥0∞) < ζ₂ ω → (t : ℝ≥0∞) < ζ₁ ω → Γ₂ ω s = Γ₁ ω t →
      ∃ r, Γ₂ ω s = Δ ω r := by
  have o1 := (Seal.Final.IsFlowLine_stays_right_of_lt hk.1 hk.2 hb hx h1 hh hF₁ hG).1
  have o2 := (Seal.Final.IsFlowLine_stays_right_of_lt hk.1 hk.2 hb le_rfl h2 hh hG hF₂).1
  filter_upwards [o1, o2, n₁, n₂, n] with ω o1 o2 n₁ n₂ n s t hs ht he
  have d0 : (Δ ω 0).im = 0 := by rw [n.2.2]; simp
  have a1 : Γ₂ ω s ∈ closedLeftSide (Δ ω) := by
    refine full_left n.2.1 d0 (t₀ := s) (β := Γ₂ ω) (n₂.reg.1.mono fun u hu => ?_) (fun u hu => ?_) ?_ (fun C => ?_) s le_rfl
    · exact (ENNReal.coe_le_coe.2 hu.2).trans hs.le
    · exact n₂.im u ((ENNReal.coe_le_coe.2 hu).trans hs.le)
    · rw [n₂.zero, ← n.2.2]; exact Or.inr (Or.inl ⟨0, rfl⟩)
    · obtain ⟨α', β', q1, q2, q3⟩ := o2 C s (by rw [n.1]; exact ENNReal.coe_lt_top) hs
      exact ⟨α', isProperCurve_of_isProperCompletion q1, q1.2.2.2.2, fun u hu => by
        rw [← q2.2.2.2.2 u hu]; exact q3 ⟨u, rfl⟩⟩
  have a2 : Γ₁ ω t ∈ closedRightSide (Δ ω) := by
    refine full_right n.2.1 d0 (t₀ := t) (β := Γ₁ ω) (n₁.reg.1.mono fun u hu => ?_) (fun u hu => ?_) ?_ (fun C => ?_) t le_rfl
    · exact (ENNReal.coe_le_coe.2 hu.2).trans ht.le
    · exact n₁.im u ((ENNReal.coe_le_coe.2 hu).trans ht.le)
    · rw [n₁.zero]
      exact Theorem14.SB.ofReal_mem_closedRightSide_of_seed_le n.2.1 d0 (by rw [n.2.2]; simpa using hx)
    · obtain ⟨α', β', q1, q2, q3⟩ := o1 t C ht (by rw [n.1]; exact ENNReal.coe_lt_top)
      have p1 := isProperCurve_of_isProperCompletion q1
      have p2 := isProperCurve_of_isProperCompletion q2
      have e1 : α' 0 = x₁ := by rw [q1.2.2.2.2 0 zero_le, n₁.zero]
      have e2 : β' 0 = x₂ := by rw [q2.2.2.2.2 0 zero_le, n.2.2]
      have q4 := range_subset_closedRightSide p1 p2 (by rw [e1]; simp) (by rw [e2]; simp)
        (by rw [e1, e2]; simpa using hx) q3
      exact ⟨β', p2, q2.2.2.2.2, fun u hu => by
        rw [← q1.2.2.2.2 u hu]; exact q4 ⟨u, rfl⟩⟩
  obtain ⟨r, hr⟩ := mem_range_of_sides n.2.1 d0 a1 (he ▸ a2) (n₂.im s hs.le)
  exact ⟨r, hr.symm⟩

/-- **A between line from the right root passes through the contacts.** -/
theorem contact_on_right (hk : flowing k) (hb : b.valid) (hh : IsGFFWithBoundaryData P h b.value b.changes)
    {x₁ x₂ θ₁ θ₂ θ : ℝ} (hx : x₂ ≤ x₁) (h1 : θ₁ < θ) (h2 : θ < θ₂) {Γ₁ Γ₂ Δ : Ω → ℝ≥0 → ℂ}
    {ζ₁ ζ₂ ξ : Ω → ℝ≥0∞} (hF₁ : IsFlowLine k b.value b.changes x₁ θ₁ P h Γ₁ ζ₁)
    (hF₂ : IsFlowLine k b.value b.changes x₂ θ₂ P h Γ₂ ζ₂)
    (hG : IsFlowLine k b.value b.changes x₁ θ P h Δ ξ)
    (n₁ : ∀ᵐ ω ∂P, Nice x₁ (Γ₁ ω) (ζ₁ ω)) (n₂ : ∀ᵐ ω ∂P, Nice x₂ (Γ₂ ω) (ζ₂ ω))
    (n : ∀ᵐ ω ∂P, ξ ω = ⊤ ∧ IsProperCurve (Δ ω) ∧ Δ ω 0 = x₁) :
    ∀ᵐ ω ∂P, ∀ s t : ℝ≥0, (s : ℝ≥0∞) < ζ₂ ω → (t : ℝ≥0∞) < ζ₁ ω → Γ₂ ω s = Γ₁ ω t →
      ∃ r, Γ₁ ω t = Δ ω r := by
  have o1 := (Seal.Final.IsFlowLine_stays_right_of_lt hk.1 hk.2 hb le_rfl h1 hh hF₁ hG).1
  have o2 := (Seal.Final.IsFlowLine_stays_right_of_lt hk.1 hk.2 hb hx h2 hh hG hF₂).1
  filter_upwards [o1, o2, n₁, n₂, n] with ω o1 o2 n₁ n₂ n s t hs ht he
  have d0 : (Δ ω 0).im = 0 := by rw [n.2.2]; simp
  have a1 : Γ₂ ω s ∈ closedLeftSide (Δ ω) := by
    refine full_left n.2.1 d0 (t₀ := s) (β := Γ₂ ω) (n₂.reg.1.mono fun u hu => ?_) (fun u hu => ?_) ?_ (fun C => ?_) s le_rfl
    · exact (ENNReal.coe_le_coe.2 hu.2).trans hs.le
    · exact n₂.im u ((ENNReal.coe_le_coe.2 hu).trans hs.le)
    · rw [n₂.zero]
      by_cases hz : (x₂ : ℂ) ∈ seedRayClosure (Δ ω)
      · exact Or.inr hz
      · refine Or.inl (ofReal_mem_leftSide n.2.1.2.2.1 d0 ?_ hz)
        rw [n.2.2]
        refine lt_of_le_of_ne (by simpa using hx) fun e => hz (Or.inl ⟨0, ?_⟩)
        have e' : x₂ = x₁ := by simpa using e
        rw [n.2.2, e']
    · obtain ⟨α', β', q1, q2, q3⟩ := o2 C s (by rw [n.1]; exact ENNReal.coe_lt_top) hs
      exact ⟨α', isProperCurve_of_isProperCompletion q1, q1.2.2.2.2, fun u hu => by
        rw [← q2.2.2.2.2 u hu]; exact q3 ⟨u, rfl⟩⟩
  have a2 : Γ₁ ω t ∈ closedRightSide (Δ ω) := by
    refine full_right n.2.1 d0 (t₀ := t) (β := Γ₁ ω) (n₁.reg.1.mono fun u hu => ?_) (fun u hu => ?_) ?_ (fun C => ?_) t le_rfl
    · exact (ENNReal.coe_le_coe.2 hu.2).trans ht.le
    · exact n₁.im u ((ENNReal.coe_le_coe.2 hu).trans ht.le)
    · rw [n₁.zero, ← n.2.2]; exact Or.inr (Or.inl ⟨0, rfl⟩)
    · obtain ⟨α', β', q1, q2, q3⟩ := o1 t C ht (by rw [n.1]; exact ENNReal.coe_lt_top)
      have p1 := isProperCurve_of_isProperCompletion q1
      have p2 := isProperCurve_of_isProperCompletion q2
      have e1 : α' 0 = x₁ := by rw [q1.2.2.2.2 0 zero_le, n₁.zero]
      have e2 : β' 0 = x₁ := by rw [q2.2.2.2.2 0 zero_le, n.2.2]
      have q4 := range_subset_closedRightSide p1 p2 (by rw [e1]; simp) (by rw [e2]; simp)
        (by rw [e1, e2]) q3
      exact ⟨β', p2, q2.2.2.2.2, fun u hu => by
        rw [← q1.2.2.2.2 u hu]; exact q4 ⟨u, rfl⟩⟩
  obtain ⟨r, hr⟩ := mem_range_of_sides n.2.1 d0 (he ▸ a1) a2 (n₁.im t ht.le)
  exact ⟨r, hr.symm⟩

end IGBlueprint.Lib.N27_4Fin

import IGBlueprint.Lib.N27_3FinSpot
import IGBlueprint.Lib.N27_3FinKode
import IGBlueprint.Lib.N27_3K11

/-!
# Node 27.3: the code of a gate line is the reading of the field

`line_transfer`: almost sure properties of a line of a word hold for the lines of step data. `line_shift`: codes
and exits of a translated curve. `Spot.fibre`: at a stopped ray, for almost every sample of the gate, the code of
the gate line seen in the chart is the reading of every field which looks like the sample in the chart.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_3Fin

open IGBlueprint IGBlueprint.Lib.N24_3Fin
open IGBlueprint.Lib.N27_1Fin hiding argOf_diff argOf_arg argOf_im
open IGBlueprint.Lib.N25_6Fin (fx tm)

/-- **Almost sure properties of the lines of a word hold for the lines of step data.** -/
theorem line_transfer {k : ℝ} (hk : flowing k) {b : Steps} (hb : b.valid) {x θ : ℝ} {p : Curve × HField → Prop}
    (h : ∀ᵐ w ∂paired k (b.word k x θ), p w) : ∀ᵐ h₀ ∂b.law, ∃ c : Curve,
      b.line k x θ h₀ = c.map (translate x) ∧ p (c, pullAdd hWin (fun y => y + (x : ℂ)) (fun _ => θ * chi k) h₀) := by
  have hP := N42_1Fin.prob_law hk hb
  obtain ⟨Γ, ζ, hF⟩ := N7_1L.exists_isFlowLine_pos hk.1 hb (x := x) (θ := θ) (N27_4Fin.gff_law hb)
  obtain ⟨h', hT, -, hA⟩ := N5_2Fin.flow_path hk.1 hF (A := fun h => completedTrace (Γ h) (ζ h))
    (Eventually.of_forall fun _ => rfl)
  have h1 := N6_3Fin.ae_graph hk.1 (N5_2.word_ordered b k x θ) hA
  have h2 := hA.2
  rw [← h2] at h
  filter_upwards [h1, ae_of_ae_map hA.1 h] with h₀ h3 h4
  have h5 : pullAdd hWin (fun z => z + (x : ℂ)) (fun _ => θ * chi k) h₀ = h' h₀ := N27_4Fin.translate_eq (hT h₀)
  refine ⟨_, ?_, by rw [h5]; exact h4⟩
  show (graphPath k (b.word k x θ) (pullAdd hWin (fun z => z + (x : ℂ)) (fun _ => θ * chi k) h₀)).map
    (translate x) = _
  rw [h5, h3]

theorem translate_inj (a : ℂ) : Function.Injective (translate a) := by
  intro p q h
  induction p using OnePoint.rec with
  | infty =>
    induction q using OnePoint.rec with
    | infty => rfl
    | coe w => exact absurd h (OnePoint.infty_ne_coe _)
  | coe z =>
    induction q using OnePoint.rec with
    | infty => exact absurd h (OnePoint.coe_ne_infty _)
    | coe w =>
      have h1 : ((z + a : ℂ) : Sph) = ((w + a : ℂ) : Sph) := h
      rw [add_right_cancel (OnePoint.coe_injective h1)]

/-- The clock of a translated curve. -/
theorem exists_shift_clock (c : Curve) (x : ℝ) : ∃ φ : unitInterval → unitInterval, Monotone φ ∧
    Function.Surjective φ ∧ φ 0 = 0 ∧ φ 1 = 1 ∧ ∀ u : unitInterval, (c.map (translate x)).run (φ u) =
      translate x (c.run u) := by
  obtain ⟨φ, h1, h2, h3⟩ := N5_2Fin.exists_clock (F := translate (x : ℂ) ∘ c.run)
    ((N5_2.continuous_translate _).comp_continuousOn (N5_2Fin.continuousOn_run c))
  refine ⟨φ, h1, h2, ?_, ?_, h3⟩
  · obtain ⟨u, hu⟩ := h2 0
    have h4 := h1 (show (0 : unitInterval) ≤ u from u.2.1)
    rw [hu] at h4; exact le_antisymm h4 (φ 0).2.1
  · obtain ⟨u, hu⟩ := h2 1
    have h4 := h1 (show u ≤ 1 from u.2.2)
    rw [hu] at h4; exact le_antisymm (φ 1).2.2 h4

theorem line_inj {c : Curve} {x : ℝ} (hc : InjOn c.run (Ico 0 1)) : InjOn (c.map (translate x)).run (Ico 0 1) := by
  obtain ⟨φ, -, hs, -, h1, hr⟩ := exists_shift_clock c x
  have key : ∀ s ∈ Ico (0 : ℝ) 1, ∃ u : unitInterval, (u : ℝ) ∈ Ico (0 : ℝ) 1 ∧ (φ u : ℝ) = s := fun s hs' => by
    obtain ⟨u, hu⟩ := hs ⟨s, hs'.1, hs'.2.le⟩
    refine ⟨u, ⟨u.2.1, lt_of_le_of_ne u.2.2 fun h => ?_⟩, by rw [hu]⟩
    have : u = 1 := Subtype.ext h
    rw [this, h1] at hu
    exact hs'.2.ne (congrArg Subtype.val hu).symm
  intro s hs s' hs' he
  obtain ⟨u, hu, rfl⟩ := key s hs
  obtain ⟨u', hu', rfl⟩ := key s' hs'
  rw [hr, hr] at he
  rw [Subtype.ext (hc hu hu' (translate_inj _ he))]

theorem value_translate {p : Sph} {x : ℝ} (h : value p ∈ H) : value (translate x p) = value p + x := by
  induction p using OnePoint.rec with
  | infty => exact absurd (show (0 : ℝ) < (0 : ℂ).im from h) (lt_irrefl _)
  | coe z => rfl

/-- **Exits and codes of a translated curve.** -/
theorem line_shift {c : Curve} {x S : ℝ} (h0 : c.run 0 = pt 0) (hS : S ∈ Ioo (0 : ℝ) 1)
    (hup : ∀ t ∈ Ioc 0 S, value (c.run t) ∈ H) {P Q : ℂ → ℂ} (hQ : ContinuousOn Q H)
    (hPQ : ∀ u ∈ H, P u = Q (u + x)) {D : Set ℂ} (hout : P (value (c.run S)) ∉ closure D) (p₀ : ℂ) :
    ∃ S' ∈ Ioo (0 : ℝ) 1, (c.map (translate x)).run 0 = pt x ∧
      (∀ t ∈ Ioc 0 S', value ((c.map (translate x)).run t) ∈ H) ∧
      Q (value ((c.map (translate x)).run S')) ∉ closure D ∧
      cod (fun u => if u ≤ 0 then p₀ else P (value (c.run u))) 0 D =
        cod (fun u => if u ≤ 0 then p₀ else Q (value ((c.map (translate x)).run u))) 0 D := by
  obtain ⟨φ, hm, hs, hz, h1, hr⟩ := exists_shift_clock c x
  set l := c.map (translate x) with hl
  have hS1 : S ∈ unitInterval := ⟨hS.1.le, hS.2.le⟩
  set s₀ : unitInterval := ⟨S, hS1⟩
  have hl0 : l.run 0 = pt x := by
    have h2 := hr 0
    rw [hz] at h2
    refine h2.trans ?_
    show translate x (c.run 0) = _
    rw [h0]; show pt ((0 : ℂ) + (x : ℂ)) = pt x; rw [zero_add]
  -- values along the clock
  have hv : ∀ u : unitInterval, 0 < (u : ℝ) → u ≤ s₀ → value (l.run (φ u)) = value (c.run u) + x ∧
      value (l.run (φ u)) ∈ H := fun u hu hus => by
    have h3 := hup u ⟨hu, hus⟩
    have h4 := value_translate (x := x) h3
    rw [← hr u] at h4
    exact ⟨h4, by rw [h4]; exact (N27_3K4.add_mem x).2 h3⟩
  have hpos : ∀ u : unitInterval, 0 < (u : ℝ) → u ≤ s₀ → 0 < (φ u : ℝ) := fun u hu hus => by
    refine lt_of_le_of_ne (φ u).2.1 fun h => ?_
    have h3 := (hv u hu hus).2
    rw [← h, hl0] at h3
    have h4 : (0 : ℝ) < ((x : ℝ) : ℂ).im := h3
    simp at h4
  have hPQ' : ∀ u : unitInterval, 0 < (u : ℝ) → u ≤ s₀ → P (value (c.run u)) = Q (value (l.run (φ u))) :=
    fun u hu hus => by rw [(hv u hu hus).1]; exact hPQ _ (hup u ⟨hu, hus⟩)
  have hzero : ∀ u : unitInterval, (φ u : ℝ) ≤ 0 → u ≤ s₀ → (u : ℝ) ≤ 0 := fun u hu hus =>
    not_lt.1 fun h => absurd (hpos u h hus) hu.not_gt
  -- the common path
  have hpath : ∀ u : unitInterval, u ≤ s₀ → (if (u : ℝ) ≤ 0 then p₀ else P (value (c.run u))) =
      if (φ u : ℝ) ≤ 0 then p₀ else Q (value (l.run (φ u))) := fun u hus => by
    by_cases h3 : (u : ℝ) ≤ 0
    · have h4 : u = 0 := le_antisymm h3 u.2.1
      rw [ite_eq_left h3, h4, hz]; exact (ite_eq_left (le_refl (0 : ℝ))).symm
    · rw [ite_eq_right h3, ite_eq_right fun h => h3 (hzero u h hus)]
      exact hPQ' u (not_le.1 h3) hus
  have hSD : (if (s₀ : ℝ) ≤ 0 then p₀ else P (value (c.run s₀))) ∉ D := by
    rw [ite_eq_right hS.1.not_ge]; exact fun h => hout (subset_closure h)
  -- a time before the clock of the exit
  have hcont : ContinuousWithinAt (fun t => Q (value (l.run t))) (Icc 0 1) (φ s₀) := by
    have h3 := (hv s₀ hS.1 le_rfl).2
    have h4 : l.run (φ s₀) ≠ pole := fun h => by
      rw [h] at h3; exact lt_irrefl _ (show (0 : ℝ) < (0 : ℂ).im from h3)
    exact ((hQ.continuousAt (isOpen_H.mem_nhds h3)).comp (N4_5.continuousAt_value h4)).comp_continuousWithinAt
      (N5_2Fin.continuousOn_run l _ (φ s₀).2)
  have hout' : Q (value (l.run (φ s₀))) ∈ (closure D)ᶜ := by rw [← hPQ' s₀ hS.1 le_rfl]; exact hout
  have h5 := hcont.eventually (isClosed_closure.isOpen_compl.mem_nhds hout')
  have hp := hpos s₀ hS.1 le_rfl
  have h6 : ∀ᶠ t in 𝓝[<] (φ s₀ : ℝ), Q (value (l.run t)) ∈ (closure D)ᶜ ∧ t ∈ Ioo (0 : ℝ) (φ s₀) := by
    refine (h5.filter_mono ?_).and (Ioo_mem_nhdsLT hp)
    refine nhdsWithin_le_iff.2 (mem_of_superset (Ioo_mem_nhdsLT hp) fun t ht => ⟨ht.1.le, ht.2.le.trans (φ s₀).2.2⟩)
  obtain ⟨S', h7, h8⟩ := h6.exists
  refine ⟨S', ⟨h8.1, h8.2.trans_le (φ s₀).2.2⟩, hl0, fun t ht => ?_, h7, ?_⟩
  · obtain ⟨u, hu⟩ := hs ⟨t, ht.1.le, (ht.2.trans h8.2.le).trans (φ s₀).2.2⟩
    have hu' : (φ u : ℝ) = t := congrArg Subtype.val hu
    have h9 : u < s₀ := hm.reflect_lt (show (φ u : ℝ) < φ s₀ by rw [hu']; exact ht.2.trans_lt h8.2)
    have h10 : 0 < (u : ℝ) := lt_of_le_of_ne u.2.1 fun h => by
      have h11 : u = 0 := Subtype.ext h.symm
      rw [h11, hz] at hu'
      exact ht.1.ne hu'
    rw [← hu']; exact (hv u h10 h9.le).2
  · funext b
    refine propext ⟨?_, ?_⟩
    · rintro ⟨t, ht0, htb, ht⟩
      have h9 : t < S := by
        by_contra h; exact hSD (ht S ⟨hS.1.le, not_lt.1 h⟩)
      set u : unitInterval := ⟨t, ht0, h9.le.trans hS.2.le⟩
      refine ⟨φ u, (φ u).2.1, by beta_reduce; rw [← hpath u h9.le]; exact htb, fun r hr' => ?_⟩
      obtain ⟨w, hw⟩ := hs ⟨r, hr'.1, hr'.2.trans (φ u).2.2⟩
      have hw' : (φ w : ℝ) = r := congrArg Subtype.val hw
      rcases le_total w u with h10 | h10
      · have h11 := ht w ⟨w.2.1, h10⟩
        beta_reduce at h11 ⊢
        rw [hpath w (h10.trans h9.le), hw'] at h11
        exact h11
      · have h11 := ht t ⟨ht0, le_rfl⟩
        beta_reduce at h11 ⊢
        have h12 : r = φ u := le_antisymm hr'.2 (by rw [← hw']; exact hm h10)
        have h13 := hpath u h9.le
        rw [h12, ← h13]; exact h11
    · rintro ⟨t, ht0, htb, ht⟩
      have h9 : t < φ s₀ := by
        by_contra h
        have := ht (φ s₀) ⟨(φ s₀).2.1, not_lt.1 h⟩
        beta_reduce at this
        rw [← hpath s₀ le_rfl] at this
        exact hSD this
      obtain ⟨u, hu⟩ := hs ⟨t, ht0, h9.le.trans (φ s₀).2.2⟩
      have hu' : (φ u : ℝ) = t := congrArg Subtype.val hu
      have h10 : u < s₀ := hm.reflect_lt (show (φ u : ℝ) < φ s₀ by rw [hu']; exact h9)
      refine ⟨u, u.2.1, ?_, fun r hr' => ?_⟩
      · beta_reduce at htb ⊢
        rw [hpath u h10.le, hu']; exact htb
      · have h11 : r ∈ unitInterval := ⟨hr'.1, hr'.2.trans u.2.2⟩
        have h12 := hpath ⟨r, h11⟩ ((show (⟨r, h11⟩ : unitInterval) ≤ u from hr'.2).trans h10.le)
        beta_reduce
        refine (congrArg (· ∈ D) h12).mpr (ht _ ⟨(φ _).2.1, ?_⟩)
        rw [← hu']; exact hm (show (⟨r, h11⟩ : unitInterval) ≤ u from hr'.2)

end IGBlueprint.Lib.N27_3Fin

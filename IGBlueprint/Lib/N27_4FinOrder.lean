import IGBlueprint.Lib.N27_4FinClock
import IGBlueprint.Lib.N42_1FinInit
import IGBlueprint.Lib.N7_1Flow
import IGBlueprint.Lib.N6_3FinLines
import IGBlueprint.Lib.N4_6FieldCompose
import IGBlueprint.Lib.ExtWangWuLevelTriple
import InteractingSLE.Spec.AuditFix.StrongCross
import InteractingSLE.Frozen.Spec.IsFlowLine_stays_right_of_lt

/-!
# Node 27.4: the two lines of the experiment and the order of their contacts

* `gff_law`: the field of the boundary data is a GFF with these data;
* `line_eq`: the passage of the experiment is the completed trace of a flow line;
* `OrderedLines`, `exists_orderedLines`: one choice of flow lines, with their clocks;
* `open_clauses`: the first four clauses of `gateOrder`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real unitInterval

namespace IGBlueprint.Lib.N27_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_2 IGBlueprint.Lib.N5_2Fin InteractingSLE

variable {k : ℝ}

theorem gff_law {b : Steps} (hb : b.valid) : IsGFFWithBoundaryData b.law id b.value b.changes := by
  have hs := N25_6Fin.mean_spec hb
  have h2 : LocallyIntegrableOn b.mean (points hWin) :=
    ContinuousOn.locallyIntegrableOn (fun z hz => (hs.1 z hz).1.continuousAt.continuousWithinAt)
      QuantumZipper.isOpen_H.measurableSet
  refine ⟨measurable_id, fun u₀ hu₀ => ?_⟩
  have he : EqOn u₀ b.mean QuantumZipper.H :=
    InteractingSLE.Impl.eqOn_of_isBoundedHarmonicExtension b.changes.finite_toSet hs hu₀
  have h := (N25_2.gff_gffLaw N37_3.hWin_adm h2).2.2
  have e : (fun φ (f : HField) => f φ - ∫ z, u₀ z * φ z) = fun φ (f : HField) => f φ - ∫ z, b.mean z * φ z := by
    funext φ f
    rw [N7_1F.integral_congr_H he φ]
  show LQGMetric.IsZBGFFProcess _ (fun φ (f : HField) => f φ - ∫ z, u₀ z * φ z) b.law
  rw [e]
  exact h

/-- Near a free root both first weights vanish. -/
theorem ready_of_free (hk : 0 < k) {b : Steps} (hb : b.valid) {x θ : ℝ}
    (hf : ∃ r : ℝ, 0 < r ∧ ∀ u ∈ Ioo (-r) r, u ≠ 0 →
      b.value (x + u) = (if u < 0 then -lam k else lam k) - θ * chi k) :
    (b.word k x θ).ready := by
  obtain ⟨r, hr, hv⟩ := hf
  have hlam := N4_3.lam_pos hk
  refine ready_of_cum (word_ordered b k x θ) fun s => ?_
  have h := cum_out hk hb x θ s le_rfl
  rw [mul_zero, zero_add] at h
  have hz : (b.word k x θ).cum s 0 = 0 := by
    cases s
    · have h1 : limL b.value x = -lam k - θ * chi k := by
        refine limL_eq ?_
        filter_upwards [Ioo_mem_nhdsLT (show x - r < x by linarith)] with y hy
        have := hv (y - x) ⟨by linarith [hy.1], by linarith [hy.2]⟩ (by linarith [hy.2])
        rw [ite_eq_left (by linarith [hy.2]), add_sub_cancel] at this
        exact this
      have h2 : outL b.value .left x = -lam k - θ * chi k := h1
      rw [h2, show Side.left.sign = -1 from rfl] at h
      have h3 : lam k * (b.word k x θ).cum .left 0 = 0 := by linarith
      exact (mul_eq_zero.1 h3).resolve_left hlam.ne'
    · have h1 : limR b.value x = lam k - θ * chi k := by
        refine limR_eq ?_
        filter_upwards [Ioo_mem_nhdsGT (show x < x + r by linarith)] with y hy
        have := hv (y - x) ⟨by linarith [hy.1], by linarith [hy.2]⟩ (by linarith [hy.1])
        rw [ite_eq_right (by linarith [hy.1]), add_sub_cancel] at this
        exact this
      have h2 : outL b.value .right x = lam k - θ * chi k := h1
      rw [h2, show Side.right.sign = 1 from rfl] at h
      have h3 : lam k * (b.word k x θ).cum .right 0 = 0 := by linarith
      exact (mul_eq_zero.1 h3).resolve_left hlam.ne'
  rw [hz]; norm_num

/-- The translated field is unique. -/
theorem translate_eq {x c : ℝ} {h h' : HField} (H : IsTranslateAddConst x c h h') :
    pullAdd hWin (fun z => z + (x : ℂ)) (fun _ => c) h = h' := by
  obtain ⟨P, -, h1, -, h2⟩ := N4_6FieldCompose.pullAdd_rule (U := hWin) (V := hWin)
    (f := fun z => z + (x : ℂ)) (b := fun _ => c) (by fun_prop)
    (fun a _ b _ hab => add_right_cancel hab) (fun z hz => by
      have h0 : 0 < z.im := hz
      show 0 < (z + (x : ℂ)).im
      simpa using h0) continuousOn_const
  refine N25_2Pin.fld_ext fun φ => ?_
  rw [h1, H (P φ) φ fun z => ?_, integral_const_mul]
  by_cases hz : z ∈ points hWin
  · have h3 := h2 φ z hz
    have hd : deriv (fun z : ℂ => z + (x : ℂ)) z = 1 := by simp
    rw [hd] at h3
    rw [← h3]; simp
  · have h6 : φ z = 0 := φ.zero_on_compl hz
    rw [h6]
    refine ((P φ).zero_on_compl (x := z + (x : ℂ)) fun h => hz ?_).symm
    have h4 : 0 < (z + (x : ℂ)).im := h
    have h5 : 0 < z.im := by simpa using h4
    exact h5

/-- **The line of the experiment is the completed trace of a flow line.** -/
theorem line_eq (hk : 0 < k) {b : Steps} {x θ : ℝ} [IsProbabilityMeasure b.law]
    {Γ : HField → ℝ≥0 → ℂ} {ζ : HField → ℝ≥0∞}
    (hF : IsFlowLine k b.value b.changes x θ b.law id Γ ζ) :
    ∀ᵐ h ∂b.law, b.line k x θ h = completedTrace (Γ h) (ζ h) := by
  obtain ⟨h', hT, -, hP⟩ := flow_path hk hF (A := fun h => completedTrace (Γ h) (ζ h))
    (Eventually.of_forall fun _ => rfl)
  filter_upwards [N6_3Fin.ae_graph hk (word_ordered b k x θ) hP] with h h1
  show (graphPath k (b.word k x θ) (pullAdd hWin (fun z => z + (x : ℂ)) (fun _ => θ * chi k) h)).map
    (translate x) = _
  have h2 := translate_eq (hT h)
  have h3 : pullAdd hWin (fun z => z + (x : ℂ)) (fun _ => θ * chi k) h = h' h := h2
  rw [h3, h1, N6_3Fin.map_translate_back]

/-- One choice of the two lines of the experiment, with their clocks and their order. -/
structure OrderedLines (k : ℝ) (e : Side) (g : GatePair) (Γ Δ : HField → ℝ≥0 → ℂ)
    (ζ ξ : HField → ℝ≥0∞) : Prop where
  first : IsFlowLine k g.steps.value g.steps.changes g.x g.α g.steps.law id Γ ζ
  second : IsFlowLine k g.steps.value g.steps.changes g.y g.β g.steps.law id Δ ξ
  rides : ∀ᵐ h ∂g.steps.law, (∃ τ, Rides (g.first k h) (Γ h) (ζ h) τ) ∧
    ∃ ρ, Rides (g.second k h) (Δ h) (ξ h) ρ
  start : ∀ᵐ h ∂g.steps.law, Γ h 0 = g.x ∧ Δ h 0 = g.y ∧
    (∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ ζ h → 0 ≤ (Γ h t).im) ∧ ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ ξ h → 0 ≤ (Δ h t).im
  lined : ∀ᵐ h ∂g.steps.law, ∀ A C : ℝ≥0, (A : ℝ≥0∞) < ζ h → (C : ℝ≥0∞) < ξ h →
    ∃ γ δ : ℝ≥0 → ℂ, Lined e γ δ ∧ (e = .right → range γ ⊆ closedLeftSide δ) ∧
      (∀ t ≤ A, γ t = Γ h t) ∧ ∀ t ≤ C, δ t = Δ h t
  noArc : ∀ᵐ h ∂g.steps.law, ∀ A C : ℝ≥0, (A : ℝ≥0∞) < ζ h → (C : ℝ≥0∞) < ξ h →
    ¬ Supp9.HasCommonOpenSubarc (Δ h) C (Γ h) A

theorem prob_steps (hk : flowing k) {g : GatePair} (hg : g.steps.valid) :
    IsProbabilityMeasure g.steps.law := N42_1Fin.prob_law hk hg

/-- One line: stage facts. -/
theorem line_facts (hk : flowing k) {b : Steps} (hb : b.valid) {x θ : ℝ} [IsProbabilityMeasure b.law]
    (hw : (b.word k x θ).ready) {Γ : HField → ℝ≥0 → ℂ} {ζ : HField → ℝ≥0∞}
    (hF : IsFlowLine k b.value b.changes x θ b.law id Γ ζ) :
    ∀ᵐ h ∂b.law, (∃ τ, Rides (boundaryPassage k θ (b.line k x θ h)) (Γ h) (ζ h) τ) ∧ Γ h 0 = x ∧
      (∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ ζ h → 0 ≤ (Γ h t).im) := by
  filter_upwards [line_eq hk.1 hF, N5_2.ae_continuousOn hF, N5_2.ae_transient hk.1 hw.1 hF,
    ae_line hk hb (gff_law hb) hF (A := fun h => completedTrace (Γ h) (ζ h))
      (Eventually.of_forall fun _ => rfl) hw] with h h1 h2 h3 h4
  obtain ⟨X, hg, hs, -, hl, hlζ, hη, -⟩ := h4
  have hX : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ ζ h → Γ h t = X.η t + x := fun t ht => by rw [hη t ht]; ring
  have hx0 : Γ h 0 = x := by
    rw [hX 0 (by simp)]
    obtain ⟨⟨h0, -, -⟩, -⟩ := hg
    have : X.η 0 = 0 := by simpa using h0
    rw [this, zero_add]
  have him : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ ζ h → 0 ≤ (Γ h t).im := fun t ht => by
    rw [hX t ht]
    have := hg.2.1 t (ht.trans_eq hlζ.symm)
    simpa using this
  refine ⟨?_, hx0, him⟩
  rw [h1]
  refine rides_ct ⟨h2, h3⟩ ?_ (hlζ ▸ hl) (by rw [hx0]; simp) (fun t ht => him t ht.le) k θ
  intro s hs' t ht hst
  have hs'' : (s : ℝ≥0∞) < ζ h := hs'
  have ht'' : (t : ℝ≥0∞) < ζ h := ht
  rw [hX s hs''.le, hX t ht''.le] at hst
  exact hs.1 (show (s : ℝ≥0∞) < X.life by rw [hlζ]; exact hs'')
    (show (t : ℝ≥0∞) < X.life by rw [hlζ]; exact ht'') (add_right_cancel hst)

/-- The proper curves of an ordered pair, from the right line `α` to the left line `β`. -/
theorem lined_of {α β : ℝ≥0 → ℂ} {A C : ℝ≥0} (h : HasOrderedProperCompletions α A β C)
    (hα : (α 0).im = 0) (hβ : (β 0).im = 0) (hs : (β 0).re < (α 0).re) :
    ∃ α' β' : ℝ≥0 → ℂ, Lined .left α' β' ∧ Lined .right β' α' ∧ range β' ⊆ closedLeftSide α' ∧
      (∀ t ≤ A, α' t = α t) ∧ ∀ t ≤ C, β' t = β t := by
  obtain ⟨α', β', h1, h2, h3⟩ := h
  have a0 : α' 0 = α 0 := h1.2.2.2.2 0 zero_le
  have b0 : β' 0 = β 0 := h2.2.2.2.2 0 zero_le
  have p1 := Supp9B.isProperCurve_of_isProperCompletion h1
  have p2 := Supp9B.isProperCurve_of_isProperCompletion h2
  have i1 : (α' 0).im = 0 := by rw [a0, hα]
  have i2 : (β' 0).im = 0 := by rw [b0, hβ]
  have hs' : (β' 0).re < (α' 0).re := by rw [a0, b0]; exact hs
  refine ⟨α', β', ⟨p1, p2, i1, i2, ?_, h3⟩, ⟨p2, p1, i2, i1, ?_, ?_⟩, h3, h1.2.2.2.2, h2.2.2.2.2⟩
  · rw [sign_left']; linarith
  · rw [sign_right']; linarith
  · exact Supp9B.range_subset_closedRightSide p1 p2 i1 i2 hs'.le h3

theorem side_cases {e : Side} {g : GatePair} (hk : flowing k) (hg : g.ordered k e) :
    (e = .left → g.y < g.x ∧ g.α < g.β) ∧ (e = .right → g.x < g.y ∧ g.β < g.α) := by
  have hχ : 0 < chi k := Sec4.chiC_pos hk.1 hk.2
  obtain ⟨-, h1, h2⟩ := hg
  unfold GatePair.height at h2
  constructor
  · rintro rfl
    rw [sign_left'] at h1 h2
    have h3 : 0 < (g.β - g.α) * chi k := by linarith
    exact ⟨by linarith, by linarith [(mul_pos_iff_of_pos_right hχ).1 h3]⟩
  · rintro rfl
    rw [sign_right'] at h1 h2
    have h3 : 0 < (g.α - g.β) * chi k := by linarith
    exact ⟨by linarith, by linarith [(mul_pos_iff_of_pos_right hχ).1 h3]⟩

/-- **The two lines exist, ride on their paths and are ordered.** -/
theorem exists_orderedLines (hk : flowing k) {e : Side} {g : GatePair} (hg : g.ordered k e) :
    ∃ Γ Δ ζ ξ, OrderedLines k e g Γ Δ ζ ξ := by
  obtain ⟨hv, hxy, hfa, hfb⟩ := hg.1
  have hP := prob_steps hk hv
  have hgff := gff_law hv
  obtain ⟨Γ, ζ, hF⟩ := N7_1L.exists_isFlowLine_pos hk.1 hv (x := g.x) (θ := g.α) hgff
  obtain ⟨Δ, ξ, hG⟩ := N7_1L.exists_isFlowLine_pos hk.1 hv (x := g.y) (θ := g.β) hgff
  have fF := line_facts hk hv (ready_of_free hk.1 hv hfa) hF
  have fG := line_facts hk hv (ready_of_free hk.1 hv hfb) hG
  refine ⟨Γ, Δ, ζ, ξ, hF, hG, ?_, ?_, ?_, ?_⟩
  · filter_upwards [fF, fG] with h h1 h2 using ⟨h1.1, h2.1⟩
  · filter_upwards [fF, fG] with h h1 h2 using ⟨h1.2.1, h2.2.1, h1.2.2, h2.2.2⟩
  · have hc := side_cases hk hg
    cases e
    · obtain ⟨hx, hθ⟩ := hc.1 rfl
      filter_upwards [fF, fG, (Seal.Final.IsFlowLine_stays_right_of_lt hk.1 hk.2 hv hx.le hθ hgff hF hG).1]
        with h h1 h2 h3 A C hA hC
      obtain ⟨α', β', h4, -, -, h6, h7⟩ := lined_of (h3 A C hA hC) (by rw [h1.2.1]; simp)
        (by rw [h2.2.1]; simp) (by rw [h1.2.1, h2.2.1]; simpa using hx)
      exact ⟨α', β', h4, fun h => absurd h (by decide), h6, h7⟩
    · obtain ⟨hx, hθ⟩ := hc.2 rfl
      filter_upwards [fF, fG, (Seal.Final.IsFlowLine_stays_right_of_lt hk.1 hk.2 hv hx.le hθ hgff hG hF).1]
        with h h1 h2 h3 A C hA hC
      obtain ⟨α', β', -, h4, h5, h6, h7⟩ := lined_of (h3 C A hC hA) (by rw [h2.2.1]; simp)
        (by rw [h1.2.1]; simp) (by rw [h1.2.1, h2.2.1]; simpa using hx)
      exact ⟨β', α', h4, fun _ => h5, h7, h6⟩
  · have hc := side_cases hk hg
    cases e
    · obtain ⟨hx, hθ⟩ := hc.1 rfl
      filter_upwards [(Seal.Final.IsFlowLine_stays_right_of_lt hk.1 hk.2 hv hx.le hθ hgff hF hG).1,
        AuditFix.Cross.w0bStatement_zero_closed k hk.1 hk.2 _ _ hv _ _ _ _ hx.le hθ _ _ hgff _ _ _ _ hF hG]
        with h h1 h2 A C hA hC
      exact (AuditFix.Cross.noArcStrict_of_ordered (γ₁ := Δ h) (γ₂ := Γ h) h1 h2 A C hA hC).2
    · obtain ⟨hx, hθ⟩ := hc.2 rfl
      filter_upwards [(Seal.Final.IsFlowLine_stays_right_of_lt hk.1 hk.2 hv hx.le hθ hgff hG hF).1,
        AuditFix.Cross.w0bStatement_zero_closed k hk.1 hk.2 _ _ hv _ _ _ _ hx.le hθ _ _ hgff _ _ _ _ hG hF]
        with h h1 h2 A C hA hC
      exact (AuditFix.Cross.noArcStrict_of_ordered (γ₁ := Γ h) (γ₂ := Δ h) h1 h2 C A hC hA).1

theorem Rides.gate_lt {a : Passage} {Γ : ℝ≥0 → ℂ} {ζ : ℝ≥0∞} {τ : ℝ → ℝ≥0} (h : Rides a Γ ζ τ) {s : ℝ}
    (hs : a.gateArc s) : s ∈ Ioo (0 : ℝ) 1 ∧ (τ s : ℝ≥0∞) < ζ :=
  ⟨⟨hs.1, hs.2.1⟩, h.lt s ⟨hs.1.le, hs.2.1⟩⟩

/-- **The clauses of `gateOrder` before the closed tests.** -/
theorem open_clauses {e : Side} {g : GatePair} {Γ Δ : HField → ℝ≥0 → ℂ} {ζ ξ : HField → ℝ≥0∞}
    (H : OrderedLines k e g Γ Δ ζ ξ) :
    ∀ᵐ h ∂g.steps.law, ∀ p ∈ (g.first k h).gateContacts (g.second k h),
      (g.first k h).onSide (g.second k h) p.1 p.2 e ∧
      (g.first k h).signed (g.second k h) k p.1 p.2 e (g.height k) ∧
      (g.first k h).noCommonNear (g.second k h) p.1 p.2 ∧
      ∀ q ∈ (g.first k h).gateContacts (g.second k h), p.1 ≤ q.1 ↔ p.2 ≤ q.2 := by
  filter_upwards [H.rides, H.lined, H.noArc] with h h1 h2 h3 p hp
  obtain ⟨⟨τ, ha⟩, ρ, hb⟩ := h1
  obtain ⟨hp1, hp1'⟩ := ha.gate_lt hp.1
  obtain ⟨hp2, hp2'⟩ := hb.gate_lt hp.2.1
  have hoff : g.height k = (g.second k h).offset - (g.first k h).offset := by
    show (g.α - g.β) * chi k = -g.β * chi k - -g.α * chi k
    ring
  have hno : ∀ A C : ℝ≥0, (A : ℝ≥0∞) < ζ h → (C : ℝ≥0∞) < ξ h →
      ∀ v₁ v₂ : ℝ≥0, v₁ < v₂ → v₂ ≤ C → ¬ Δ h '' Ioo v₁ v₂ ⊆ Γ h '' Icc 0 A :=
    fun A C hA hC v₁ v₂ h4 h5 h6 => h3 A C hA hC ⟨v₁, v₂, h4, h5, h6⟩
  have hbig : ∀ {T : ℝ≥0} {z : ℝ≥0∞}, (T : ℝ≥0∞) < z → ∃ A : ℝ≥0, T < A ∧ (A : ℝ≥0∞) < z := fun hT => by
    obtain ⟨A, h4, h5⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hT
    exact ⟨A, ENNReal.coe_lt_coe.1 h4, h5⟩
  obtain ⟨A, hA1, hA2⟩ := hbig hp1'
  obtain ⟨C, hC1, hC2⟩ := hbig hp2'
  obtain ⟨γ, δ, hl, -, hγ, hδ⟩ := h2 A C hA2 hC2
  have hs := signed_of_lined hl ha hb hγ hδ hp1 hp2 hA1 hC1 hp.2.2
    (hp.1.2.2.2 ⟨hp.1.1, le_rfl⟩) (hno A C hA2 hC2) k
  refine ⟨hs.1, by rw [hoff]; exact hs.2, noCommon_of_rides ha hb hno hp1 hp2, fun q hq => ?_⟩
  obtain ⟨hq1, hq1'⟩ := ha.gate_lt hq.1
  obtain ⟨hq2, hq2'⟩ := hb.gate_lt hq.2.1
  have hA3 : ((max (τ p.1) (τ q.1) : ℝ≥0) : ℝ≥0∞) < ζ h := by
    rcases max_choice (τ p.1) (τ q.1) with h4 | h4 <;> rw [h4] <;> assumption
  have hC3 : ((max (ρ p.2) (ρ q.2) : ℝ≥0) : ℝ≥0∞) < ξ h := by
    rcases max_choice (ρ p.2) (ρ q.2) with h4 | h4 <;> rw [h4] <;> assumption
  obtain ⟨γ, δ, hl, hback, hγ, hδ⟩ := h2 _ _ hA3 hC3
  have i1 : p.1 ∈ Ico (0 : ℝ) 1 := ⟨hp1.1.le, hp1.2⟩
  have i2 : q.1 ∈ Ico (0 : ℝ) 1 := ⟨hq1.1.le, hq1.2⟩
  have i3 : p.2 ∈ Ico (0 : ℝ) 1 := ⟨hp2.1.le, hp2.2⟩
  have i4 : q.2 ∈ Ico (0 : ℝ) 1 := ⟨hq2.1.le, hq2.2⟩
  rw [← ha.mono.le_iff_le i1 i2, ← hb.mono.le_iff_le i3 i4]
  refine order_of_lined hl hback ?_ ?_
  · rw [hγ _ (le_max_left _ _), hδ _ (le_max_left _ _), ← ha.pos _ i1, ← hb.pos _ i3]
    exact hp.2.2
  · rw [hγ _ (le_max_right _ _), hδ _ (le_max_right _ _), ← ha.pos _ i2, ← hb.pos _ i4]
    exact hq.2.2

end IGBlueprint.Lib.N27_4Fin

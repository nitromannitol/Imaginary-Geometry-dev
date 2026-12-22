import IGBlueprint.S27OrderData
import IGBlueprint.Lib.N27_4ClearFamily
import IGBlueprint.Lib.N27_4ClearMeas
import IGBlueprint.Lib.N27_4CorridorCaps
import IGBlueprint.Lib.N27_4FiberDisint
import IGBlueprint.Lib.N27_4GateReady
import IGBlueprint.Lib.N27_4RefData
import IGBlueprint.Lib.N27_4_NoSubarc
import IGBlueprint.Lib.N27_4_PairClock
import IGBlueprint.Lib.N27_4_RefOrder
import IGBlueprint.Lib.N27_4_RefSupply

/-!
# Node 27.4: from the reference fields to the gate lines

`visible_family_of_clearInputs` gives the countable family of visible caps on the reference side.
`corridor_data_of_supply` moves caps, coverage and order to the law of the steps: the visible gate
field is dominated by the reference mixture, and the visible parts are initial parts of the gate
lines.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib

/-- The clear events are measurable up to null sets, so the clear-cap facts give the countable
family of visible caps. -/
theorem visible_family_of_clearInputs {k δ_col : ℝ} {e : Side} {g : GatePair}
    (hk : flowing k) (hg : g.ordered k e)
    {p : CorridorNestSpec g δ_col} {Ψ : Fld p.obsWin → Curve × Curve} {t_L t_R : ℚ}
    {E : Set HField} {f₀ : HField → ℂ → ℂ} {a₀ : HField → ℂ → ℝ} {uL_of uR_of : HField → ℝ}
    (I : ClearInputs k e g p Ψ t_L t_R E f₀ a₀ uL_of uR_of)
    (hc : ClearNull k e g p Ψ E f₀ a₀ ∧ ClearValid k e g p Ψ E f₀ a₀ ∧
      ClearCover k e g p Ψ E f₀ a₀) :
    let P := (refWordL k (e.sign * g.height k)).field k
    let T := refVisible k e g p f₀ a₀
    ∃ (B_obs : LocalRecSpec p → Set (Fld p.obsWin))
      (R_obs : LocalRecSpec p → Fld p.obsWin → RecordCap)
      (seg_obs : LocalRecSpec p → Fld p.obsWin → Curve × Fld (hCap 2)),
      (∀ j, MeasurableSet (B_obs j)) ∧
      (∀ j, Measurable (seg_obs j)) ∧
      (∀ j w, w ∈ B_obs j →
        (R_obs j w).valid e (boundaryPassage k g.α (Ψ w).1) (boundaryPassage k g.β (Ψ w).2) →
        MapsTo (R_obs j w).chart.f (points (hCap 2)) (points p.obsWin) ∧
        (R_obs j w).incoming ∈ unitInterval ∧ (R_obs j w).finish ∈ unitInterval ∧
        seg_obs j w = ((R_obs j w).segment (boundaryPassage k g.β (Ψ w).2),
          coordField (hCap 2) (R_obs j w).chart.f (R_obs j w).arg (chi k)
            (shift w (g.β * chi k)))) ∧
      (∀ j, (P.restrict (E ∩ T ⁻¹' B_obs j)).map (seg_obs j ∘ T) ≪
        localReference k (Word.one e.opp 0 (e.sign * g.height k / lam k - 2))) ∧
      (∀ j, ∀ᵐ h ∂P.restrict E, T h ∈ B_obs j →
        (R_obs j (T h)).valid e
          (boundaryPassage k g.α (Ψ (T h)).1) (boundaryPassage k g.β (Ψ (T h)).2)) ∧
      (∀ᵐ h ∂P.restrict E,
        let a := boundaryPassage k g.α (Ψ (T h)).1
        let b := boundaryPassage k g.β (Ψ (T h)).2
        ∀ q ∈ a.gateContacts b, p.captures a b q →
          ∃ j, T h ∈ B_obs j ∧ (R_obs j (T h)).covers a b q.1 q.2) := by
  intro P T
  obtain ⟨hnull, hval, hcov⟩ := hc
  haveI : IsProbabilityMeasure P := (refPair_couplings hk hg.2.2).1
  have hf₀_c : ∀ᵐ h ∂refLaw k e g E, ContinuousOn (f₀ h) H := I.geom.mono fun h hh => by
    obtain ⟨-, -, -, -, hd, -⟩ := hh
    exact hd.continuousOn
  have hη : ∀ᵐ h ∂refLaw k e g E, Continuous (refReceiver k e g h).η := I.geom.mono fun h hh => by
    obtain ⟨-, -, -, -, -, -, -, -, hL, -, -, -, -, -, -, hR, -⟩ := hh
    cases e
    · exact N2_5.continuous_eta_of_generated hR
    · exact N2_5.continuous_eta_of_generated hL
  obtain ⟨G, hGm, hG⟩ := exists_measurable_clearEvent fun j =>
    nullMeasurableSet_clearEvent (j := j) I.hΨ I.hE I.hf₀ hf₀_c hη I.hT
  refine localRecCap_family_of_clear p (P := P) (E := E) (T := T) I.hT I.hΨ (G := G) hGm
    (fun j => hG.mono fun h hh hj => ((hh j).1 hj).1)
    (fun j S hS h0 => ?_) (fun j => ?_) ?_
  · filter_upwards [hG, hnull j S hS h0] with h hh hn hj using hn ((hh j).1 hj)
  · filter_upwards [hG, hval j] with h hh hv hj using hv ((hh j).1 hj)
  · filter_upwards [hG, hcov] with h hh hv
    intro a b q hq hcap
    obtain ⟨j, hj, hR⟩ := hv q hq hcap
    exact ⟨j, (hh j).2 hj, hR⟩

/-- Almost surely the visible parts read by `Ψ` run on clocks of the gate lines. -/
theorem ae_exists_pairClock {k δ_col : ℝ} {e : Side} {g : GatePair}
    (hk : flowing k) (hg : g.ordered k e) (p : CorridorNestSpec g δ_col)
    {Ψ : Fld p.obsWin → Curve × Curve} (hΨ : GateGraph k g p Ψ)
    (hno : ∀ᵐ h ∂g.steps.law, ∀ q₁ q₂ : ℚ, 0 < (q₁ : ℝ) → (q₁ : ℝ) < (q₂ : ℝ) → (q₂ : ℝ) < 1 →
      ∃ q : ℚ, (q₁ : ℝ) < (q : ℝ) ∧ (q : ℝ) < (q₂ : ℝ) ∧
        (Ψ (restrictField p.obsWin h)).1.run q ∉ (Ψ (restrictField p.obsWin h)).2.trace) :
    ∃ φ₁ φ₂ : HField → ℝ → ℝ, ∀ᵐ h ∂g.steps.law,
      PairClock p (boundaryPassage k g.α (Ψ (restrictField p.obsWin h)).1)
        (boundaryPassage k g.β (Ψ (restrictField p.obsWin h)).2)
        (g.first k h) (g.second k h) (φ₁ h) (φ₂ h) := by
  have hsel : ∀ h : HField, ∃ f : (ℝ → ℝ) × (ℝ → ℝ),
      (∃ φ₁ φ₂ : ℝ → ℝ, PairClock p (boundaryPassage k g.α (Ψ (restrictField p.obsWin h)).1)
        (boundaryPassage k g.β (Ψ (restrictField p.obsWin h)).2)
        (g.first k h) (g.second k h) φ₁ φ₂) →
      PairClock p (boundaryPassage k g.α (Ψ (restrictField p.obsWin h)).1)
        (boundaryPassage k g.β (Ψ (restrictField p.obsWin h)).2)
        (g.first k h) (g.second k h) f.1 f.2 := fun h => by
    by_cases hex : ∃ φ₁ φ₂ : ℝ → ℝ,
        PairClock p (boundaryPassage k g.α (Ψ (restrictField p.obsWin h)).1)
          (boundaryPassage k g.β (Ψ (restrictField p.obsWin h)).2)
          (g.first k h) (g.second k h) φ₁ φ₂
    · obtain ⟨φ₁, φ₂, hC⟩ := hex
      exact ⟨(φ₁, φ₂), fun _ => hC⟩
    · exact ⟨(id, id), fun h' => absurd h' hex⟩
  choose f hf using hsel
  refine ⟨fun h => (f h).1, fun h => (f h).2, ?_⟩
  filter_upwards [hΨ, ae_steps_line_simple hk hg.1.1 hg.1.2.2.1,
    ae_steps_line_simple hk hg.1.1 hg.1.2.2.2, hno] with h h1 h2 h3 h4
  exact hf h (exists_pairClock p h2 h3 h1.1 h1.2 h4)

/-- All corridor data on the law of the steps, from the reference data and the clear-cap facts. -/
theorem corridor_data_of_supply {k : ℝ} {e : Side} {g : GatePair}
    (hk : flowing k) (hg : g.ordered k e) (href : RefSupply k e g)
    (hclear : ClearSupply k e g) :
    ∃ δ_eff : ℝ, 0 < δ_eff ∧
      ∀ p : CorridorNestSpec g δ_eff,
        ∃ (κ : Type) (_ : Countable κ) (B : κ → Set HField) (R : κ → HField → RecordCap),
          (∀ j, MeasurableSet (B j)) ∧
          (∀ j,
            let μ := g.steps.law.restrict (B j)
            let obs := fun h => ((R j h).segment (g.second k h), (R j h).field k g.β h)
            AEMeasurable obs μ ∧
            μ.map obs ≪ localReference k (Word.one e.opp 0 (e.sign * g.height k / lam k - 2)) ∧
            ∀ᵐ h ∂μ, (R j h).valid e (g.first k h) (g.second k h)) ∧
          (∀ᵐ h ∂g.steps.law,
            ∀ q ∈ (g.first k h).gateContacts (g.second k h), p.captures (g.first k h) (g.second k h) q →
              ∃ j, h ∈ B j ∧ (R j h).covers (g.first k h) (g.second k h) q.1 q.2) ∧
          (∀ (K : ℕ → Set ℂ), (∀ n, IsClosed (K n)) →
            ∀ᵐ h ∂g.steps.law,
              (∀ q ∈ (g.first k h).gateContacts (g.second k h), p.captures (g.first k h) (g.second k h) q →
                (g.first k h).onSide (g.second k h) q.1 q.2 e ∧
                (g.first k h).signed (g.second k h) k q.1 q.2 e (g.height k) ∧
                (g.first k h).noCommonNear (g.second k h) q.1 q.2 ∧
                (∀ n, ¬ (g.first k h).returning q.1 (K n) ∧ ¬ (g.second k h).returning q.2 (K n))) ∧
              (∀ q₁ ∈ (g.first k h).gateContacts (g.second k h),
                ∀ q₂ ∈ (g.first k h).gateContacts (g.second k h),
                  p.captures (g.first k h) (g.second k h) q₁ →
                  p.captures (g.first k h) (g.second k h) q₂ → (q₁.1 ≤ q₂.1 ↔ q₁.2 ≤ q₂.2))) := by
  obtain ⟨δ, hδ, hall⟩ := href
  refine ⟨δ, hδ, fun p => ?_⟩
  obtain ⟨Ψ, t_L, t_R, E, f₀, a₀, uL_of, uR_of, I, hac, hgate, hret⟩ := hall p
  haveI : IsProbabilityMeasure ((refWordL k (e.sign * g.height k)).field k) :=
    (refPair_couplings hk hg.2.2).1
  have hres_m : Measurable (restrictField p.obsWin : HField → Fld p.obsWin) :=
    N25_2.measurable_restrictField p.obsWin_sub_H
  have hmove : ∀ {Q : Fld p.obsWin → Prop},
      (∀ᵐ h ∂refLaw k e g E, Q (refVisible k e g p f₀ a₀ h)) →
      ∀ᵐ h ∂g.steps.law, Q (restrictField p.obsWin h) := fun hQ =>
    ae_transfer_of_mixture (P_ref := (refWordL k (e.sign * g.height k)).field k) (E := E)
      I.hT hres_m.aemeasurable hac hQ
  have hno := hmove (Q := fun w => ∀ q₁ q₂ : ℚ, 0 < (q₁ : ℝ) → (q₁ : ℝ) < (q₂ : ℝ) →
      (q₂ : ℝ) < 1 → ∃ q : ℚ, (q₁ : ℝ) < (q : ℝ) ∧ (q : ℝ) < (q₂ : ℝ) ∧
        (Ψ w).1.run q ∉ (Ψ w).2.trace)
    (ae_ref_corridor_noSub hk hg t_L t_R I.htL I.htR p I.geom I.graph)
  obtain ⟨φ₁, φ₂, hC⟩ := ae_exists_pairClock hk hg p hgate hno
  obtain ⟨B_obs, R_obs, seg_obs, hB_m, hseg_m, hseg_eq, href_ac, href_valid, href_cov⟩ :=
    visible_family_of_clearInputs hk hg I (hclear p Ψ t_L t_R E f₀ a₀ uL_of uR_of I)
  have hval : ∀ᵐ h ∂g.steps.law, ∀ j, restrictField p.obsWin h ∈ B_obs j →
      (R_obs j (restrictField p.obsWin h)).valid e
        (boundaryPassage k g.α (Ψ (restrictField p.obsWin h)).1)
        (boundaryPassage k g.β (Ψ (restrictField p.obsWin h)).2) :=
    ae_all_iff.2 fun j => hmove (Q := fun w => w ∈ B_obs j →
      (R_obs j w).valid e (boundaryPassage k g.α (Ψ w).1) (boundaryPassage k g.β (Ψ w).2))
      (href_valid j)
  have hseg_g : ∀ j, ∀ᵐ h ∂g.steps.law.restrict (restrictField p.obsWin ⁻¹' B_obs j),
      seg_obs j (restrictField p.obsWin h) =
        (((R_obs j (restrictField p.obsWin h)).reparamTimes (φ₁ h) (φ₂ h)).segment (g.second k h),
          ((R_obs j (restrictField p.obsWin h)).reparamTimes (φ₁ h) (φ₂ h)).field k g.β h) :=
    fun j => by
      filter_upwards [ae_restrict_mem (hres_m (hB_m j)), ae_restrict_of_ae hC,
        ae_restrict_of_ae hval] with h hB hc hv
      obtain ⟨hmaps, -, -, hs⟩ := hseg_eq j _ hB (hv j hB)
      exact hs.trans (Prod.ext (hc.segment_eq (hv j hB)).symm
        (recordCap_field_restrict p.obsWin_sub_H (hv j hB) hmaps k g.β h))
  obtain ⟨hobs, hcov, hord⟩ :=
    corridor_data_of_mixture hk hg p (P_ref := (refWordL k (e.sign * g.height k)).field k)
      (E_m := E) (T_p := refVisible k e g p f₀ a₀) I.hT hac B_obs hB_m R_obs
      (fun j h => (R_obs j (restrictField p.obsWin h)).reparamTimes (φ₁ h) (φ₂ h)) seg_obs hseg_m
      hseg_g href_ac href_valid href_cov
      (fun K hK => ref_corridor_order_of_noReturn hk hg t_L t_R I.htL I.htR p I.geom I.graph K
        (hret K hK))
      (fun j => by
        filter_upwards [ae_restrict_of_ae hC] with h hc hv
        exact hc.valid hv)
      (by
        filter_upwards [hC, hval] with h hc hv
        intro c a b hsrc
        exact hc.covers (B := fun j => restrictField p.obsWin h ∈ B_obs j)
          (R := fun j => R_obs j (restrictField p.obsWin h)) hv hsrc)
      (fun K _ => by
        filter_upwards [hC] with h hc
        intro c a b hsrc
        exact hc.order hsrc)
  exact ⟨LocalRecSpec p, inferInstance, fun j => restrictField p.obsWin ⁻¹' B_obs j, _,
    fun j => hres_m (hB_m j), hobs, hcov, hord⟩

end IGBlueprint.Lib.N27_4

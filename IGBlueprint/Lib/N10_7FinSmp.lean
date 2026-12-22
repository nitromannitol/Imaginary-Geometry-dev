import IGBlueprint.Lib.N10_7FinPln
import IGBlueprint.Lib.N10_7FinZc

/-!
# Node 10.7: the conditional laws of the samples

`given_fact`: a kernel that gives the conditional law for one observation gives it for its functions.
`given_away`: the samples of the pieces that start at the tested end.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N10_7Fin

open IGBlueprint IGBlueprint.Lib.N10_6Fin
open IGBlueprint.Lib.StrongMarkov (rpathAt cutM)
open IGBlueprint.Lib.N7_3Fin
open IGBlueprint.Lib.N8_1Fin (bk fill_bk measurable_bk bk_congr arcH measurable_arcH)
open IGBlueprint.Lib.N9_3Fin (Cht pieceOf Rim rim_cases rim_real rim_sub cht_exchange cht_congr dnMap
  measurable_dnMap Two)
open IGBlueprint.Lib.N3_2 (BankDomain BankMap fillChart fill_at fill_cont)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

/-- **Functions of the observation.** -/
theorem given_fact {Ω O Z C : Type} [MeasurableSpace Ω] [MeasurableSpace O] [MeasurableSpace Z]
    [MeasurableSpace C] {J : Type} {μ : Measure Ω} [IsProbabilityMeasure μ] {P : Measure (Ω × (J → C))}
    (hP : P.map Prod.fst = μ) {i : J} {θ : Kernel Ω C}
    (hθ : ∀ S : Set (Ω × C), MeasurableSet S → P {p | (p.1, p.2 i) ∈ S} = ∫⁻ ω, θ ω (Prod.mk ω ⁻¹' S) ∂μ)
    {E E' : Set Ω} (hEE : E =ᵐ[μ] E') (hE' : NullMeasurableSet E' μ) {o : Ω → O}
    (ho : AEMeasurable o (μ.restrict E')) {g : O → Z} (hg : Measurable g) {F : Ω → Z}
    (hF : ∀ᵐ ω ∂μ.restrict E', F ω = g (o ω)) {κ κ' : Z → Measure C} (hκ : Measurable κ') {N : Set Z}
    (hN : MeasurableSet N) (hFN : ∀ᵐ ω ∂μ.restrict E', g (o ω) ∈ N) (hκe : ∀ z ∈ N, κ z = κ' z)
    (hκ1 : ∀ z ∈ N, IsProbabilityMeasure (κ z))
    (h : ∀ (A : Set O) (D : Set C), MeasurableSet A → MeasurableSet D →
      ∫⁻ ω in o ⁻¹' A, θ ω D ∂μ.restrict E' = ∫⁻ ω in o ⁻¹' A, κ' (g (o ω)) D ∂μ.restrict E') :
    Given (P.restrict {p | p.1 ∈ E}) (fun p => F p.1) (fun p => p.2 i) κ := by
  have hr : μ.restrict E = μ.restrict E' := Measure.restrict_congr_set hEE
  refine given_of_ker hP hθ (hE'.congr hEE.symm) ?_ hκ hN ?_ hκe hκ1 fun A D hA hD => ?_
  · rw [hr]; exact (hg.comp_aemeasurable ho).congr (hF.mono fun ω h => h.symm)
  · rw [hr]; filter_upwards [hF, hFN] with ω h1 h2; rw [h1]; exact h2
  · rw [hr]
    have h1 : (F ⁻¹' A : Set Ω) =ᵐ[μ.restrict E'] (o ⁻¹' (g ⁻¹' A) : Set Ω) := by
      filter_upwards [hF] with ω h1
      exact propext (by show F ω ∈ A ↔ g (o ω) ∈ A; rw [h1])
    rw [setLIntegral_congr h1, setLIntegral_congr h1, h _ D (hg hA) hD]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae hF] with ω h2
    rw [h2]

variable {r : SideRun} {e : End} {b : Bool} {n : ℕ}

theorem nd_iff {h : HField} (H : RunOK r e h) (b : Bool) (n : ℕ) :
    r.used h (b, n) ↔ ((psg r h b).cursor n).done = false := by
  obtain ⟨m, h0, h1⟩ := exists_end (H.ord b) (H.val b) (H.reg b)
  rw [used_iff b h0 h1]
  refine ⟨fun h => nd_le h0 h, fun h => ?_⟩
  by_contra hn
  have := nd_le h (Nat.lt_iff_add_one_le.1 (not_le.1 hn))
  rw [h1] at this
  exact absurd this (by simp)

theorem stoch_iff {h : HField} (H : RunOK r e h) (b : Bool) (n : ℕ) :
    r.stochastic h (b, n) ↔ Act (psg r h b) n := and_congr_left' (nd_iff H b n)

theorem pre_eq (r : SideRun) (h : HField) (b : Bool) (n : ℕ) :
    r.pre (b, n) h = ((ob (prr r b) (fun h => psg r h b) n h).1, (ob (prr r b) (fun h => psg r h b) n h).2.1) := by
  cases b <;> rfl

/-- The chart of a piece from its past. -/
def Cp (s : Side) (f : BankMap) (n : ℕ) (z : Pr) : SphereMap :=
  fun x => if x ∈ closure half then fillChart (outF s f z.1) ((z.2 n).2.2.2 x) else pole

theorem measurable_Cp (s : Side) (f : BankMap) (n : ℕ) : Measurable (Cp s f n) := by
  refine Measurable.of_eval fun x => ?_
  unfold Cp
  by_cases hx : x ∈ closure half
  · simp only [hx, ite_true]
    refine N7_3Fin.measurable_fillChart.comp (((measurable_outF s f).comp measurable_fst).prodMk ?_)
    exact (measurable_pi_apply x).comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
      ((measurable_pi_apply n).comp measurable_snd))))
  · simp only [hx, ite_false]; exact measurable_const

theorem rec_eq (r : SideRun) (h : HField) (b : Bool) (n : ℕ) :
    (r.pre (b, n) h).2 n = ((psg r h b).cursor n).record := by
  show ((r.pass h (b, n)).cursor (min n n)).record = _
  rw [min_self]; rfl

theorem launch_eq {h : HField} (H : RunOK r e h) (hn : ((psg r h b).cursor n).done = false) {x : Sph}
    (hx : x ∈ closure half) : fillChart (outF r.s (bk r.disk.chart) (r.pre (b, n) h).1)
      (((r.pre (b, n) h).2 n).2.2.2 x) = r.launchMap h (b, n) x := by
  have hT := (st_all (H.ord b) (H.val b) (H.reg b) n hn).1.trav.emb
  have h1 : ((r.pre (b, n) h).2 n).2.2.2 x = ((psg r h b).cursor n).chart x := by
    rw [rec_eq]
    show (if x ∈ closure half then ((psg r h b).cursor n).chart x else pole) = _
    rw [ite_eq_left hx]
  rw [h1]
  exact outF_frame H b (hT.maps hx)

/-- **The samples of the pieces that start at the tested end.** -/
theorem given_away {P : Measure (HField × (Leg → Curve))} (hk : ordinary r.k) [IsProbabilityMeasure r.law]
    (hP : P.map Prod.fst = r.law) (hr : ∀ᵐ h ∂r.law, RunOK r e h) {θ : Kernel HField Curve}
    (hθ : ∀ S : Set (HField × Curve), MeasurableSet S →
      P {p | (p.1, p.2 (aw e, n)) ∈ S} = ∫⁻ h, θ h (Prod.mk h ⁻¹' S) ∂r.law)
    (hF : Pass.fresh r.law r.k (prr r (aw e)) (fun h => psg r h (aw e))) (T : TailPlan)
    (hrect : ∀ (A : Set (Ob (Option (ℕ → Rc)))) (D : Set Curve), MeasurableSet A → MeasurableSet D →
      ∫⁻ h in (ob (prr r (aw e)) (fun h => psg r h (aw e)) n) ⁻¹' A, θ h D
          ∂r.law.restrict {h | Act (psg r h (aw e)) n} =
        ∫⁻ h in (ob (prr r (aw e)) (fun h => psg r h (aw e)) n) ⁻¹' A,
          chordal r.k (v0 r.k (r.outside (aw e, n)) |e.displacement r.u|) D
          ∂r.law.restrict {h | Act (psg r h (aw e)) n}) :
    Given (P.restrict {p | T.available r e (aw e, n) p.1}) (fun p => T.past r e (aw e, n) p.1)
      (fun p => p.2 (aw e, n)) (fun z => TailPlan.reference r e (aw e, n) z.2.2.2) := by
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have haw : Leg.away (aw e, n) e := (away_iff _ _).2 rfl
  have hE : {h | T.available r e (aw e, n) h} =ᵐ[r.law] {h | Act (psg r h (aw e)) n} := by
    filter_upwards [hr] with h H
    refine propext ⟨fun h1 => (stoch_iff H _ _).1 h1.1, fun h1 => ⟨(stoch_iff H _ _).2 h1, Or.inl haw⟩⟩
  have hFk : ∀ h, (psg r h (aw e)).k = r.k := fun h => psg_k _ _ _
  have hv := v0_eq r.k (r.outside (aw e, n)) |e.displacement r.u|
  have href : ∀ z : Pr × Curve × SphereMap × ℝ × ℝ, z.2.2.2 = (0, 0) →
      TailPlan.reference r e (aw e, n) z.2.2.2 =
        chordal r.k (v0 r.k (r.outside (aw e, n)) |e.displacement r.u|) := fun z hz => by
    rw [hz, hv]; rfl
  refine given_fact (o := ob (prr r (aw e)) (fun h => psg r h (aw e)) n)
    (g := fun o => ((o.1, o.2.1), Curve.const (pt 0), Cp r.s (bk r.disk.chart) n (o.1, o.2.1), ((0 : ℝ), (0 : ℝ))))
    (κ' := fun _ => chordal r.k (v0 r.k (r.outside (aw e, n)) |e.displacement r.u|))
    (N := {z | z.2.2.2 = ((0 : ℝ), (0 : ℝ))}) hP hθ hE (null_act hk hF hFk (fun h => psg_side r h (aw e)) n)
    ((measurable_fst.comp_aemeasurable (ae_ob_act hF hFk n))) ?_ ?_ measurable_const ?_ ?_
    (fun z hz => href z hz) (fun z hz => ?_) hrect
  · have h1 : Measurable fun o : Ob (Option (ℕ → Rc)) => ((o.1, o.2.1) : Pr) :=
      measurable_fst.prodMk (measurable_fst.comp measurable_snd)
    exact h1.prodMk (measurable_const.prodMk (((measurable_Cp _ _ _).comp h1).prodMk measurable_const))
  · filter_upwards [ae_restrict_of_ae hr, ae_restrict_mem₀ (null_act hk hF hFk (fun h => psg_side r h (aw e)) n)] with h H hact
    have hc : T.chart r e (aw e, n) h = Cp r.s (bk r.disk.chart) n (r.pre (aw e, n) h) := by
      funext x
      show (if x ∈ closure half then (if Leg.away (aw e, n) e then _ else _ : SphereMap) x else pole) =
        if x ∈ closure half then _ else pole
      by_cases hx : x ∈ closure half
      · rw [ite_eq_left hx, ite_eq_left hx, ite_eq_left haw]
        exact (launch_eq H hact.1 hx).symm
      · rw [ite_eq_right hx, ite_eq_right hx]
    unfold TailPlan.past TailPlan.gaps
    rw [hc, ite_eq_left haw, ite_eq_left haw, pre_eq]
  · exact (measurable_snd.comp (measurable_snd.comp measurable_snd)) (measurableSet_singleton _)
  · exact Eventually.of_forall fun _ => rfl
  · rw [href z hz]
    refine StageLaw.isProbabilityMeasure_chordal hk.1 (passWord_ordered (const_valid _))

end IGBlueprint.Lib.N10_7Fin

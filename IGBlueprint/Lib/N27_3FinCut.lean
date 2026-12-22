import IGBlueprint.Lib.N27_3FinSamp
import IGBlueprint.Lib.N27_3FinPar
import IGBlueprint.Lib.N27_3FinStage
import IGBlueprint.Lib.N27_3K1
import IGBlueprint.Lib.N27_3FinFam
import IGBlueprint.Lib.N27_3K2Good
import IGBlueprint.Lib.N27_5FinGateB

/-!
# Node 27.3: two arcs in the chart of one component

`chart_cut`: for a stage `n`, two cut times and a component of a bounded region off the two pasts there is one
chart of the half-plane as a function of the two records, such that for every typical set almost surely the two
arcs are the images of the two lines of one gate with a field in the typical set.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_3Fin

open IGBlueprint
open IGBlueprint.Lib.N27_3K1 (Dom)
open IGBlueprint.Lib.N27_5Fin (Lead GoodLine GateFacts ae_gateFacts)
open IGBlueprint.Lib.N28_2Fin (Fine)
open IGBlueprint.Lib.N22_1Fin (Good)

/-- Lines from a free root are simple and start at the root. -/
theorem ae_line {k : ℝ} (hk : flowing k) {b : Steps} (hb : b.valid) {x α c : ℝ} (hc : 0 < c)
    (hf : ∀ t : ℝ, |t - x| < c → t ≠ x → t ∉ b.changes ∧
      b.value t = (if t < x then -lam k else lam k) + -α * chi k) :
    ∀ᵐ h₀ ∂b.law, InjOn (b.line k x α h₀).run (Ico 0 1) ∧ (b.line k x α h₀).run 0 = pt x := by
  obtain ⟨w, hord, hcl, hw⟩ := exists_clear_word hk.1 hb hc hf
  have r3 : ∀ᵐ w ∂paired k w, InjOn w.1.run (Ico 0 1) := by
    refine ae_of_ae_map measurable_fst.aemeasurable (p := fun c : Curve => InjOn c.run (Ico 0 1)) ?_
    rw [N15_6.paired_fst hk.1 hord]
    exact N9_4Fin.ae_inj ⟨hk.1, hk.2.le⟩ (N27_1Fin.Clear.ready hord hc hcl)
  have r4 := r3.and (N4_1.ae_paired_geom hk.1 hord)
  rw [← hw] at r4
  filter_upwards [line_transfer hk hb r4] with h₀ ⟨c', hc', hinj, hgeo⟩
  rw [hc']
  refine ⟨line_inj hinj, ?_⟩
  obtain ⟨φ, -, -, hz, -, hr⟩ := exists_shift_clock c' x
  have h2 := hr 0
  rw [hz] at h2
  refine h2.trans ?_
  have h0 : c'.run 0 = pt 0 := hgeo.1
  show translate x (c'.run 0) = _
  rw [h0]; show pt ((0 : ℂ) + (x : ℂ)) = pt x; rw [zero_add]

/-- What is used of the chart of a component: the window `Ob` of the gate, the chart, its secants, its argument. -/
structure Sound (D : Set ℂ) (C : GateChart) : Prop where
  cap : points C.cap ⊆ H
  conn : IsConnected (points C.cap)
  diff : DifferentiableOn ℂ C.map H
  inj : InjOn C.map H
  maps : MapsTo C.map H D
  lift : Lift H C.map C.arg
  pair : PairLift H C.map C.turn
  diag : ∀ u ∈ H, Tendsto (C.turn u) (𝓝[≠] u) (𝓝 (C.arg u))

set_option linter.unusedVariables false in
/-- **Two arcs in the chart of one component.** The chart, its secants and its argument are functions of the two
records, for all typical sets at once. -/
theorem chart_cut {k : ℝ} (hk : flowing k) {Ω : Type} [MeasurableSpace Ω] {U : Window} {m : ℂ → ℝ} {P : Measure Ω}
    {z : Fin 2 → ℂ} {θ : Fin 2 → ℝ} {h : Ω → Fld U} {γ : Ω → Fin 2 → Ray} (hp : Dom U m)
    (hF : OrdinaryFamily (.proper U m) k P z θ h γ) {D : Set ℂ} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hDc : IsPreconnected Dᶜ) (hDU : closure D ⊆ points U) (n : ℕ) (S₀ : Fin 2 → ℝ) (q : ℂ) {s : ℝ}
    (hs : s = 1 ∨ s = -1) :
    ∃ (Φ : (Fin 2 → Rcd) → ℂ → ℂ) (t : (Fin 2 → Rcd) → ℂ → ℂ → ℝ) (a : (Fin 2 → Rcd) → ℂ → ℝ),
      (∀ u, Measurable fun r => Φ r u) ∧ ∀ T : GatePair → Set HField, Typical k T → ∀ᵐ x ∂P,
        let r : Fin 2 → Rcd := fun i => (S₀ i, (γ x i n).absolute (S₀ i))
        ∀ S₁ : Fin 2 → ℝ, (∀ i, S₀ i < S₁ i) → (∀ i, S₁ i ≤ Ray.endTime (around U (z i)) (γ x i) n) →
          (∀ i, ∀ w ∈ closure D, w - z i ∈ points (exhauster (around U (z i)) n)) →
          (∀ i, InjOn (γ x i n).η (Icc (S₀ i) (S₁ i))) → Ported D z r q →
          (∀ i, ∀ u ∈ Ioc (S₀ i) (S₁ i), (γ x i n).η u + z i ∈ chamber D z r q) →
          ∃ (c : Fin 2 → ℤ) (Ob : Window) (h₀ : HField), h₀ ∈ T (gte k s θ c) ∧
            Sound D ⟨Ob, Φ r, t r, a r⟩ ∧ coordField Ob (Φ r) (a r) (chi k) (h x) = restrictField Ob h₀ ∧
            ∀ i, ∃ τ, Lead k ⟨Ob, Φ r, t r, a r⟩ (Passage.ray U (z i) (γ x i) k (θ i))
              (boundaryPassage k (ang θ c i) ((gte k s θ c).steps.line k (rts s i) (ang θ c i) h₀)) τ
              (S₀ i) (S₁ i) (c i) := by
  have hsam := fun i => hF.2.2.2.2.1 i
  set V : Fin 2 → Window := fun i => exhauster (around U (z i)) n with hVdef
  set Tc : Fin 2 → PlaneRay → ℝ := fun i => capT (V i) (S₀ i) with hTc
  have hst := fun i => stage_law hk hp (hsam i) n
  have hstop : ∀ i, exitStop (exhauster (around U (z i)) n)
      (P.map fun x => (γ x i n, moveField (around U (z i)) (z i) (θ i * chi k) (h x))) (Tc i) := fun i => by
    obtain ⟨h1, h2, h3⟩ := hst i
    rw [h1.2]; exact (own_law hk h2 h3 (S₀ i)).2.2.1
  have hPr : IsProbabilityMeasure P := N27_3K1.Two.prob ⟨hp, hF, hstop⟩
  obtain ⟨M, K, hM, hK, hlaw⟩ := N27_3K1.jointLawM_free hk U m P z θ h γ hp.1 hp.2.1 hp.2.2.1 hp.2.2.2 hF n Tc hstop
  set R : Ω → Fin 2 → Rcd := fun x i => rcdAt (Tc i) (γ x i n) with hRdef
  have hRm : AEMeasurable R P := measurable_fst.comp_aemeasurable hK.1
  choose Ψ hΨm hΨ using fun i => stage_facts hk hp (hsam i) n (S₀ i)
  have hgood : ∀ᵐ x ∂P, ∀ i, γ x i n ∈ Good := (ae_all_iff.2 hΨ).mono fun x hx i => (hx i).1
  have hν : ∀ᵐ r ∂P.map R, ∀ i, (r i).2 ∈ Good := by
    refine (ae_map_iff hRm ?_).2 (hgood.mono fun x hx i => N22_1Fin.good_absolute (hx i) _)
    exact measurableSet_setOfPred.2 (Measurable.forall fun i =>
      measurableSet_setOfPred.1 ((measurable_snd.comp (measurable_pi_apply i)) N22_1Fin.measurableSet_good))
  have : IsProbabilityMeasure (P.map R) :=
    (Measure.isProbabilityMeasure_map_iff hRm).2 inferInstance
  obtain ⟨Φ, G, hΦm, hGm, hG, hch⟩ := N27_3K2.exists_chart_good hD hDb hDc z q hs (P.map R) hν
  have hch' := ae_of_ae_map hRm hch
  have hDU' : D ⊆ points U := subset_closure.trans hDU
  obtain ⟨a, haL, hread⟩ := exists_read_family hΦm hGm (U := U)
    (fun r hr => ⟨(hG r hr).1, (hG r hr).2.1, fun u hu => hDU' ((hG r hr).2.2 hu)⟩) (chi k)
  have hturn : ∀ r, ∃ t : ℂ → ℂ → ℝ, r ∈ G → PairLift H (Φ r) t ∧ ∀ u ∈ H, Tendsto (t u) (𝓝[≠] u) (𝓝 (a r u)) := by
    intro r
    by_cases hr : r ∈ G
    · obtain ⟨t, ht⟩ := exists_turn (hG r hr).1 (hG r hr).2.1 (haL r hr)
      exact ⟨t, fun _ => ht⟩
    · exact ⟨fun _ _ => 0, fun h => absurd h hr⟩
  choose t ht using hturn
  refine ⟨Φ, t, a, hΦm, fun T' hT' => ?_⟩
  choose Ob hObs using fun j => (exists_obs hk hs j : ∃ Ob, Obs k s j Ob)
  -- the almost sure properties of the gates
  let E : (Fin 2 → ℤ) → Set HField := fun c => {h₀ | h₀ ∈ T' (gte k s θ c) ∧ GateFacts k (gte k s θ c) h₀ ∧
    ∀ i, InjOn ((gte k s θ c).steps.line k (rts s i) (ang θ c i) h₀).run (Ico 0 1) ∧
      ((gte k s θ c).steps.line k (rts s i) (ang θ c i) h₀).run 0 = pt (rts s i)}
  have hE : ∀ c, ∀ᵐ h₀ ∂(gte k s θ c).steps.law, h₀ ∈ E c := fun c => by
    have hv := gte_valid (k := k) hs θ c
    filter_upwards [hT' _ hv, ae_gateFacts hk hv, ae_all_iff.2 fun i => ae_line hk hv.1 (by norm_num : (0 : ℝ) < 1 / 4)
      (gte_near hs θ c i)] with h₀ h1 h2 h3 using ⟨h1, h2, h3⟩
  have hhol : ∀ᵐ x ∂P, ∀ i, hol (R x i).2 = (R x i).2.trace (R x i).1 := hgood.mono fun x hx i => by
    exact (hol_absolute (hx i) _).trans (trace_absolute _ _).symm
  have hsample := ae_all_iff.2 fun j => ae_all_iff.2 fun N => ae_all_iff.2 fun c : Fin 2 → ℤ =>
    ae_all_iff.2 fun F₁ : Fin 2 → Rat3 => ae_all_iff.2 fun F₂ : Fin 2 → Rat3 => by
      obtain ⟨𝒳, hX, hXe⟩ := hread (Ob j N) ((hObs j).1 N).1
      exact exists_sample (z := z) (θ := θ) hk hK hhol hΦm ((hObs j).1 N).1 hX hXe (gte_valid (k := k) hs θ c).1 (hE c) (rts s)
        (ang θ c) (fun i => points (Bq (F₁ i))) (fun i => points (Bq (F₂ i))) (Ψ := fun i => Ψ i (F₁ i) (F₂ i))
        (fun i => hΨm i (F₁ i) (F₂ i))
  have hfine : ∀ᵐ x ∂P, ∀ i, Fine (around U (z i)) (γ x i) :=
    ae_all_iff.2 fun i => N28_2Fin.ae_fine N22_1Fin.n22_1_of N23_1Fin.n23_1 (N26_1Fin.flow_good k hF.1)
      (show (Seed.flow k 0 0).q < 4 from hF.1.2) hF.2.1 (hsam i)
  filter_upwards [hsample, hch', hlaw, ae_all_iff.2 hΨ, hfine] with x h1 h2 h3 h4 h5
  intro r S₁ h01 h1T hDV hinj hPort harc
  have hcap : ∀ i, capT (exhauster (around U (z i)) n) (S₀ i) (γ x i n) = S₀ i := fun i =>
    min_eq_left ((h01 i).le.trans (h1T i))
  have hRr : R x = r := funext fun i => by
    show (Tc i (γ x i n), (γ x i n).absolute (Tc i (γ x i n))) = _
    rw [show Tc i (γ x i n) = S₀ i from hcap i]
  rw [hRr] at h1 h2
  obtain ⟨hrG, dΦ, hBij, hA0, hA1⟩ := h2 hPort
  have hA : ∀ i, Anchored (Φ r) (z i) (r i) (rts s i) := Fin.forall_fin_two.2 ⟨hA0, hA1⟩
  rw [hRr] at h3
  obtain ⟨g, hgh, hμ, hgt⟩ := h3
  have hgeo : ∀ i, (γ x i n).geometricTo (Ray.endTime (around U (z i)) (γ x i) n) := fun i => (h4 i).2.1
  have hNew : ∀ i, New (γ x i n) (S₀ i) := fun i => (h4 i).2.2.2.1 ((h01 i).le.trans (h1T i))
  have hE' : ∀ i, N22_1Fin.Exhausts (around U (z i)) (exhauster (around U (z i))) := fun i =>
    (N27_3K1.laws_around hk hp (hsam i).1 0).ex
  have hVU : ∀ i, exhauster (around U (z i)) n ≤ around U (z i) := fun i =>
    subset_closure.trans ((hE' i).1 n).1.2.2.2
  obtain ⟨c, hc, j, N, F₁, F₂, L, hPl, hLO, hac⟩ := record_params hk hp.2.2.1 hp.1 hDU hVU hDV hgeo h01 h1T hNew
    (fun i => (h5 i).walks.continuous_η n) hPort harc dΦ hBij hA (haL r hrG) hgh hμ hgt hObs
  have hv := gte_valid (k := k) hs θ c
  have hObH := ((hObs j).1 N).1
  have hread' := fun i => (h4 i).2.2.2.2 (F₁ i) (F₂ i) (hPl i).into (by rw [hcap]; exact (hPl i).ready)
  have hsays : ∀ᵐ h₀ ∂(gte k s θ c).steps.law, Says k (U := U) z θ (Ob j N) (gte k s θ c).steps (rts s) (ang θ c)
      (fun i => points (Bq (F₁ i))) (fun i => points (Bq (F₂ i))) (fun i => Ψ i (F₁ i) (F₂ i)) (Φ r) (a r) r h₀ := by
    refine ae_all_iff.2 fun i => ?_
    have h6 := (hread' i).2
    rw [hcap] at h6
    have hsmall : 1 / ((j : ℝ) + 5) / 2 < 1 / 4 := by
      have : 1 / ((j : ℝ) + 5) ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) j])
      linarith
    filter_upwards [(hPl i).told _ h6 _ hv.1 (ang θ c i) (ang_off k θ c i)
      (fun t ht => gte_near hs θ c i t (ht.trans hsmall))] with h₀ h7
    have h8 := h7.says dΦ ⟨_, (hPl i).arc ⟨S₀ i, ⟨le_rfl, (h01 i).le⟩, rfl⟩⟩ hObH (hLO i)
    refine ⟨h8.1, fun f hf => (h8.2 f hf).trans ?_⟩
    show Ψ i (F₁ i) (F₂ i) (rcdAt (Tc i) (γ x i n), _) = Ψ i (F₁ i) (F₂ i) (r i, readF _ _ (((γ x i n).absolute (S₀ i)).trace (S₀ i)) _)
    rw [show rcdAt (Tc i) (γ x i n) = r i from congrFun hRr i, trace_absolute]
  obtain ⟨h₀, ⟨hT0, hGF, hli⟩, hcf, hcode⟩ := h1 j N c F₁ F₂ hrG hac hsays
  have hsub : chamber D z r q ⊆ D \ (hul (z 0) (r 0) ∪ hul (z 1) (r 1)) := connectedComponentIn_subset _ _
  have hhul : ∀ i, hul (z i) (r i) ⊆ hul (z 0) (r 0) ∪ hul (z 1) (r 1) := Fin.forall_fin_two.2
    ⟨subset_union_left, subset_union_right⟩
  have hgl : ∀ i, GoodLine (boundaryPassage k (ang θ c i) ((gte k s θ c).steps.line k (rts s i) (ang θ c i) h₀))
      (rts s i) := Fin.forall_fin_two.2 ⟨hGF.line₁, hGF.line₂⟩
  refine ⟨c, Ob j N, h₀, hT0, ⟨hObH, ((hObs j).1 N).2, dΦ, hBij.injOn, fun u hu => (hsub (hBij.mapsTo hu)).1,
    haL r hrG, (ht r hrG).1, (ht r hrG).2⟩, hcf, fun i => ?_⟩
  refine lead_of_place hk (h5 i) (h01 i) (h1T i) (hNew i).X ((hE' i).1 n).1.1 (h4 i).2.2.1
    (C := ⟨Ob j N, Φ r, t r, a r⟩) dΦ hBij.injOn (fun u hu h => (hsub (hBij.mapsTo hu)).2 (hhul i h)) (hA i) hObH
    (haL r hrG) (ht r hrG).1 (ht r hrG).2 (fun u hu => hDV i _ (subset_closure (hsub (hBij.mapsTo hu)).1)) (hc i)
    (hPl i) (hLO i) (hinj i) (ang_off k θ c i) (hli i).2 (hgl i) (hli i).1 (hcode i).1 ((hcode i).2.trans ?_)
  have h9 := (hread' i).1
  rw [hcap] at h9
  rw [h9]
  show Ψ i (F₁ i) (F₂ i) (r i, readF _ _ (((γ x i n).absolute (S₀ i)).trace (S₀ i)) _) =
    Ψ i (F₁ i) (F₂ i) (rcdAt (Tc i) (γ x i n), _)
  rw [show rcdAt (Tc i) (γ x i n) = r i from congrFun hRr i, trace_absolute]

end IGBlueprint.Lib.N27_3Fin

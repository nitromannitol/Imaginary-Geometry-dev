import IGBlueprint.Lib.N28_2FinPerDef
import IGBlueprint.Lib.N27_3FinCut
import IGBlueprint.Lib.N28_2P6Samp

/-!
# Node 28.2, piece P6: two arcs in the chart of one component, for sets which depend on the record

`chart_cut_rec`: `N27_3Fin.chart_cut` for typical sets which may depend on the two records, with a given compact
subset of the half-plane inside the window of the gate.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal
open IGBlueprint IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N28_2FinPer
open IGBlueprint.Lib.N27_5Fin (Lead regions)
open IGBlueprint.Lib.N28_2Fin (IsPath ratC)
open IGBlueprint.Lib.N27_3K1 (Dom)

namespace IGBlueprint.Lib.N28_2P6

open IGBlueprint.Lib.N27_5Fin (GoodLine GateFacts ae_gateFacts)
open IGBlueprint.Lib.N28_2Fin (Fine)
open IGBlueprint.Lib.N22_1Fin (Good)

set_option linter.unusedVariables false in
/-- **Two arcs in the chart of one component, for sets which depend on the record.** -/
theorem chart_cut_rec {k : ℝ} (hk : flowing k) {Ω : Type} [MeasurableSpace Ω] {U : Window} {m : ℂ → ℝ}
    {P : Measure Ω} {z : Fin 2 → ℂ} {θ : Fin 2 → ℝ} {h : Ω → Fld U} {γ : Ω → Fin 2 → Ray} (hp : Dom U m)
    (hF : OrdinaryFamily (.proper U m) k P z θ h γ) {D : Set ℂ} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hDc : IsPreconnected Dᶜ) (hDU : closure D ⊆ points U) (n : ℕ) (S₀ : Fin 2 → ℝ) (q : ℂ) {s : ℝ}
    (hs : s = 1 ∨ s = -1) :
    let R : Ω → Fin 2 → Rcd := fun x i => (S₀ i, (γ x i n).absolute (S₀ i))
    ∃ (Φ : (Fin 2 → Rcd) → ℂ → ℂ) (t : (Fin 2 → Rcd) → ℂ → ℂ → ℝ) (a : (Fin 2 → Rcd) → ℂ → ℝ),
      (∀ u, Measurable fun r => Φ r u) ∧ (∀ r, DifferentiableOn ℂ (Φ r) H ∧ InjOn (Φ r) H) ∧
      ∀ T : (Fin 2 → Rcd) → (Fin 2 → ℤ) → Set HField,
        (∀ c, ∀ᵐ w ∂(P.map R).prod (gte k s θ c).steps.law, w.2 ∈ T w.1 c) → ∀ᵐ x ∂P,
          ∀ S₁ : Fin 2 → ℝ, (∀ i, S₀ i < S₁ i) → (∀ i, S₁ i ≤ Ray.endTime (around U (z i)) (γ x i) n) →
            (∀ i, ∀ w ∈ closure D, w - z i ∈ points (exhauster (around U (z i)) n)) →
            (∀ i, InjOn (γ x i n).η (Icc (S₀ i) (S₁ i))) → Ported D z (R x) q →
            (∀ i, ∀ u ∈ Ioc (S₀ i) (S₁ i), (γ x i n).η u + z i ∈ chamber D z (R x) q) →
            BijOn (Φ (R x)) H (chamber D z (R x) q) ∧
            ∀ L ⊆ H, IsCompact L → ∃ (c : Fin 2 → ℤ) (Ob : Window) (h₀ : HField), h₀ ∈ T (R x) c ∧
              L ⊆ points Ob ∧ points Ob ⊆ H ∧ IsConnected (points Ob) ∧ Lift H (Φ (R x)) (a (R x)) ∧
              PairLift H (Φ (R x)) (t (R x)) ∧
              (∀ u ∈ H, Tendsto (t (R x) u) (𝓝[≠] u) (𝓝 (a (R x) u))) ∧
              coordField Ob (Φ (R x)) (a (R x)) (chi k) (h x) = restrictField Ob h₀ ∧
              ∀ i, ∃ τ, Lead k ⟨Ob, Φ (R x), t (R x), a (R x)⟩ (Passage.ray U (z i) (γ x i) k (θ i))
                (boundaryPassage k (ang θ c i) ((gte k s θ c).steps.line k (rts s i) (ang θ c i) h₀)) τ
                (S₀ i) (S₁ i) (c i) := by
  intro R₀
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
  -- the records at the cut times
  have hR₀ : ∀ᵐ x ∂P, R₀ x = fun i => (S₀ i, (R x i).2) := by
    filter_upwards [ae_all_iff.2 fun i => records_at hk hp (hsam i) n (S₀ i)] with x hx
    exact funext fun i => Prod.ext rfl (hx i)
  have hR₀m : AEMeasurable R₀ P := by
    have h1 : Measurable fun r : Fin 2 → Rcd => fun i => ((S₀ i, (r i).2) : Rcd) :=
      measurable_pi_iff.2 fun i => measurable_const.prodMk (measurable_snd.comp (measurable_pi_apply i))
    exact (h1.comp_aemeasurable hRm).congr (hR₀.mono fun x hx => hx.symm)
  classical
  refine ⟨fun r => if r ∈ G then Φ r else id, t, a, fun u => ?_, fun r => ?_, fun T' hT' => ?_⟩
  · have h1 : Measurable fun r => if r ∈ G then Φ r u else u := Measurable.ite hGm (hΦm u) measurable_const
    have h2 : (fun r => (if r ∈ G then Φ r else id) u) = fun r => if r ∈ G then Φ r u else u :=
      funext fun r => by split_ifs <;> rfl
    rw [h2]; exact h1
  · by_cases hr : r ∈ G
    · beta_reduce; rw [ite_eq_left hr]; exact ⟨(hG r hr).1, (hG r hr).2.1⟩
    · beta_reduce; rw [ite_eq_right hr]; exact ⟨differentiableOn_id, injOn_id _⟩
  -- the sets which depend on the record, on measurable sets of full measure
  have hW : ∀ c : Fin 2 → ℤ, ∃ W : Set ((Fin 2 → Rcd) × HField), MeasurableSet W ∧ (∀ w ∈ W, w.2 ∈ T' w.1 c) ∧
      ∀ᵐ x ∂P, ∀ᵐ h₀ ∂(gte k s θ c).steps.law, (R₀ x, h₀) ∈ W := fun c => by
    have hv := gte_valid (k := k) hs θ c
    have := N42_1Fin.prob_law hk hv.1
    have hB : ((P.map R₀).prod (gte k s θ c).steps.law) {w | w.2 ∈ T' w.1 c}ᶜ = 0 := hT' c
    refine ⟨(toMeasurable ((P.map R₀).prod (gte k s θ c).steps.law) {w | w.2 ∈ T' w.1 c}ᶜ)ᶜ,
      (measurableSet_toMeasurable _ _).compl, fun w hw => ?_, ?_⟩
    · by_contra h; exact hw (subset_toMeasurable _ _ h)
    · refine ae_of_ae_map hR₀m (Measure.ae_ae_of_ae_prod (p := fun w => w ∈ (toMeasurable _ _)ᶜ) ?_)
      rw [ae_iff]
      simp only [mem_compl_iff, not_not, ofPred_mem_eq]
      rw [measure_toMeasurable]; exact hB
  choose W hWm hWT hWa using hW
  choose Ob hObs using fun j => (exists_obs hk hs j : ∃ Ob, Obs k s j Ob)
  -- the almost sure properties of the gates
  let E : (Fin 2 → ℤ) → Set HField := fun c => {h₀ | GateFacts k (gte k s θ c) h₀ ∧
    ∀ i, InjOn ((gte k s θ c).steps.line k (rts s i) (ang θ c i) h₀).run (Ico 0 1) ∧
      ((gte k s θ c).steps.line k (rts s i) (ang θ c i) h₀).run 0 = pt (rts s i)}
  have hE : ∀ c, ∀ᵐ h₀ ∂(gte k s θ c).steps.law, h₀ ∈ E c := fun c => by
    have hv := gte_valid (k := k) hs θ c
    filter_upwards [ae_gateFacts hk hv, ae_all_iff.2 fun i => ae_line hk hv.1 (by norm_num : (0 : ℝ) < 1 / 4)
      (gte_near hs θ c i)] with h₀ h2 h3 using ⟨h2, h3⟩
  have hhol : ∀ᵐ x ∂P, ∀ i, hol (R x i).2 = (R x i).2.trace (R x i).1 := hgood.mono fun x hx i => by
    exact (hol_absolute (hx i) _).trans (trace_absolute _ _).symm
  have hsample := ae_all_iff.2 fun j => ae_all_iff.2 fun N => ae_all_iff.2 fun c : Fin 2 → ℤ =>
    ae_all_iff.2 fun F₁ : Fin 2 → Rat3 => ae_all_iff.2 fun F₂ : Fin 2 → Rat3 => by
      obtain ⟨𝒳, hX, hXe⟩ := hread (Ob j N) ((hObs j).1 N).1
      exact exists_sample_rec (z := z) (θ := θ) hk hK hhol hΦm ((hObs j).1 N).1 hX hXe (gte_valid (k := k) hs θ c).1 (hE c) (hWm c) (rts s) (ang θ c)
        (fun i => points (Bq (F₁ i))) (fun i => points (Bq (F₂ i))) (Ψ := fun i => Ψ i (F₁ i) (F₂ i))
        (fun i => hΨm i (F₁ i) (F₂ i))
  have hfine : ∀ᵐ x ∂P, ∀ i, Fine (around U (z i)) (γ x i) :=
    ae_all_iff.2 fun i => N28_2Fin.ae_fine N22_1Fin.n22_1_of N23_1Fin.n23_1 (N26_1Fin.flow_good k hF.1)
      (show (Seed.flow k 0 0).q < 4 from hF.1.2) hF.2.1 (hsam i)
  filter_upwards [hsample, hch', hlaw, ae_all_iff.2 hΨ, hfine, ae_all_iff.2 hWa] with x h1 h2 h3 h4 h5 hWx
  intro S₁ h01 h1T hDV hinj hPort harc
  set r : Fin 2 → Rcd := R₀ x with hrdef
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
  have hΦr : (if r ∈ G then Φ r else id) = Φ r := ite_eq_left hrG
  rw [hΦr]
  refine ⟨hBij, fun L₀ hL₀ hL₀c => ?_⟩
  -- the windows which contain the given compact set
  have hsel : ∀ j, ∃ φ : ℕ → ℕ, (∀ N', L₀ ⊆ points (Ob j (φ N'))) ∧ ∀ N, L₀ ⊆ points (Ob j N) → ∃ N', φ N' = N := by
    intro j
    obtain ⟨N₀, hN₀⟩ := (hObs j).2.1 L₀ hL₀c fun w hw => Or.inl (hL₀ hw)
    refine ⟨fun N => if L₀ ⊆ points (Ob j N) then N else N₀, fun N' => ?_, fun N hN => ⟨N, ite_eq_left hN⟩⟩
    by_cases h : L₀ ⊆ points (Ob j N')
    · beta_reduce; rw [ite_eq_left h]; exact h
    · beta_reduce; rw [ite_eq_right h]; exact fun w hw => hN₀ ⟨hw, hL₀ hw⟩
  choose φ hφL hφs using hsel
  have hObs' : ∀ j, Obs k s j fun N => Ob j (φ j N) := fun j => by
    refine ⟨fun N => (hObs j).1 _, fun L hL hw => ?_, fun U V f a g α β μ e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 N =>
      (hObs j).2.2 U V f a g α β μ e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 _⟩
    obtain ⟨N, hN⟩ := (hObs j).2.1 (L ∪ L₀) (hL.union hL₀c) (by
      rintro w (h | h)
      · exact hw w h
      · exact Or.inl (hL₀ h))
    obtain ⟨N', rfl⟩ := hφs j N fun w hw => hN ⟨Or.inr hw, hL₀ hw⟩
    exact ⟨N', fun w hw => hN ⟨Or.inl hw.1, hw.2⟩⟩
  have hgeo : ∀ i, (γ x i n).geometricTo (Ray.endTime (around U (z i)) (γ x i) n) := fun i => (h4 i).2.1
  have hNew : ∀ i, New (γ x i n) (S₀ i) := fun i => (h4 i).2.2.2.1 ((h01 i).le.trans (h1T i))
  have hE' : ∀ i, N22_1Fin.Exhausts (around U (z i)) (exhauster (around U (z i))) := fun i =>
    (N27_3K1.laws_around hk hp (hsam i).1 0).ex
  have hVU : ∀ i, exhauster (around U (z i)) n ≤ around U (z i) := fun i =>
    subset_closure.trans ((hE' i).1 n).1.2.2.2
  obtain ⟨c, hc, j, N₁, F₁, F₂, L, hPl, hLO, hac⟩ := record_params hk hp.2.2.1 hp.1 hDU hVU hDV hgeo h01 h1T hNew
    (fun i => (h5 i).walks.continuous_η n) hPort harc dΦ hBij hA (haL r hrG) hgh hμ hgt hObs'
  set N := φ j N₁ with hNdef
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
  obtain ⟨h₀, ⟨hGF, hli⟩, hT0, hcf, hcode⟩ := h1 j N c F₁ F₂ hrG hac hsays (hWx c)
  have hsub : chamber D z r q ⊆ D \ (hul (z 0) (r 0) ∪ hul (z 1) (r 1)) := connectedComponentIn_subset _ _
  have hhul : ∀ i, hul (z i) (r i) ⊆ hul (z 0) (r 0) ∪ hul (z 1) (r 1) := Fin.forall_fin_two.2
    ⟨subset_union_left, subset_union_right⟩
  have hgl : ∀ i, GoodLine (boundaryPassage k (ang θ c i) ((gte k s θ c).steps.line k (rts s i) (ang θ c i) h₀))
      (rts s i) := Fin.forall_fin_two.2 ⟨hGF.line₁, hGF.line₂⟩
  refine ⟨c, Ob j N, h₀, hWT c _ hT0, hφL j N₁, hObH, ((hObs j).1 N).2, haL r hrG, (ht r hrG).1, (ht r hrG).2, hcf,
    fun i => ?_⟩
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

end IGBlueprint.Lib.N28_2P6

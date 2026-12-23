import IGBlueprint.Lib.N79_1RulWstQad

/-!
# Step 1b of 79.1, part B: the conditional law and the projections in the capacity clock

`Pack.law`, `Pack.members`: the identities of `Past` at the observed times pass to each fixed capacity by `Lab.pass`. The limit from the right is
the continuity of `cfAt`, which IG I proves for each continuous driving function whose force coordinates are its geometric images.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N79_1RulWst
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_4Fin N79_1RulWll
open InteractingSLE InteractingSLE.Coupling InteractingSLE.Restart InteractingSLE.Ito
open InteractingSLE.Restart.DomainMarkov (ballsOpen avoidSet bheProc isBoundedHarmonicExtension_bheProc exists_pos_disjoint_fwdHull_rpath')
open InteractingSLE.Restart.DomainMarkov.K2 (HasSafeLaw HasSafeMembers)
open InteractingSLE.Restart.DomainMarkov.Aux79 (IsForceReg tendsto_cfAt_of_isForceReg norm_cfAt_le_one_of_isForceReg)
open InteractingSLE.Sec7.PocketTraversal
open QuantumZipper (fwdHull)
open IGBlueprint.Lib.N44_2Fin (Lab labF Seen Fm)
open IGBlueprint.Lib.N29_8Fin (cis_eq norm_cis bR)

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝒢 : ℕ → MeasurableSpace Ω} {B : ℕ → Set Ω} {τ : ℕ → Ω → ℝ≥0} {X : Ω → HalfPath}
  {c : Ω → ℝ≥0} {q : ℝ} {w : Word} {f : Ω → HField} {W : ℕ → Ω → ℝ} {N : Set Ω} {V : Ω → ℝ≥0} {Q : ℝ≥0 → Ω → ℝ} {r : ℕ → ℝ≥0}

/-- Before the stop, and the compact set is not yet swallowed. -/
def Off (N : Set Ω) (V : Ω → ℝ≥0) (Q : ℝ≥0 → Ω → ℝ) (K : Set ℂ) (ω : Ω) (s : ℝ≥0) : Prop :=
  ω ∉ N ∧ s < V ω ∧ Disjoint K (fwdHull (rpath fun u => Q u ω) s)

section
variable (h : Pack P 𝒢 B τ X c q w f W N V Q)
include h

theorem Pack.ext_iff {ω : Ω} (hω : ω ∉ N) {t : ℝ≥0} (ht : t ≤ c ω) {K : Set ℂ} (hK : K ⊆ H) :
    K ⊆ (X ω).exterior t ↔ Disjoint K (fwdHull (rpath fun u => Q u ω) ((X ω).cap t)) := by
  rw [ext_eq (h.val ω), (h.fv ω hω).hull t ht]
  exact ⟨fun h1 => disjoint_left.2 fun z hz => (h1 hz).2, fun h1 z hz => ⟨hK hz, disjoint_left.1 h1 hz⟩⟩

theorem Pack.off_iff {i : ℕ} {ω : Ω} (hω : ω ∈ B i \ N) {K : Set ℂ} (hK : K ⊆ H) (r : ℕ → ℝ≥0) :
    Off N V Q K ω (ss B τ X N V r (.inl i) ω) ↔ K ⊆ (X ω).exterior (τ i ω) := by
  rw [h.ext_iff hω.2 (h.early ω hω.2 i hω.1).le hK]
  have h1 := h.lt (r := r) hω
  rw [ss_l hω] at h1 ⊢
  exact ⟨fun h2 => h2.2.2, fun h2 => ⟨hω.2, h1, h2⟩⟩

theorem Pack.off_meas {K : Set ℂ} (hKc : IsCompact K) (hK : K ⊆ H) (j : ℕ ⊕ ℕ) :
    MeasurableSet[gg 𝒢 j] (bb B N j ∩ {ω | Off N V Q K ω (ss B τ X N V r j ω)}) := by
  rcases j with i | k
  · have h1 := @MeasurableSet.diff _ (𝒢 i) _ _ (h.obs.surv i hKc) (h.nn i)
    have e : bb B N (.inl i) ∩ {ω | Off N V Q K ω (ss B τ X N V r (.inl i) ω)} =
        (B i ∩ {ω | K ⊆ (X ω).exterior ((B i).indicator (τ i) ω)}) \ N := ?_
    · rw [e]; exact h1
    ext ω
    constructor
    · rintro ⟨a1, a2⟩
      have a3 := (h.off_iff a1 hK r).1 a2
      refine ⟨⟨a1.1, ?_⟩, a1.2⟩
      show K ⊆ (X ω).exterior ((B i).indicator (τ i) ω)
      rwa [indicator_of_mem a1.1]
    · rintro ⟨⟨a1, a2⟩, a3⟩
      have a2' : K ⊆ (X ω).exterior ((B i).indicator (τ i) ω) := a2
      rw [indicator_of_mem a1] at a2'
      exact ⟨⟨a1, a3⟩, (h.off_iff ⟨a1, a3⟩ hK r).2 a2'⟩
  · have e : bb B N (.inr k) ∩ {ω | Off N V Q K ω (ss B τ X N V r (.inr k) ω)} = ∅ := by
      refine eq_empty_of_forall_notMem ?_
      rintro ω ⟨-, -, a3, -⟩
      exact absurd a3 (not_lt.2 le_self_add)
    rw [e]; exact @MeasurableSet.empty _ mΩ

/-- The set stays off a little longer. -/
theorem Pack.off_right {K : Set ℂ} (hKc : IsCompact K) (hK : K ⊆ H) {ω : Ω} {u : ℝ≥0} (h1 : Off N V Q K ω u) : ∀ᶠ s in 𝓝[>] u, Off N V Q K ω s := by
  obtain ⟨δ, hδ, h2, h3⟩ := exists_pos_disjoint_fwdHull_rpath' (ζ := (V ω : ℝ≥0∞)) (h.cont ω).continuousOn (ENNReal.coe_lt_coe.2 h1.2.1) hKc hK h1.2.2
  filter_upwards [Ioo_mem_nhdsGT (lt_add_of_pos_right u hδ)] with s hs
  exact ⟨h1.1, hs.2.trans (ENNReal.coe_lt_coe.1 h2), h3 s hs.2.le⟩

theorem Pack.reg (ω : Ω) : IsForceReg Q (geomLW Q fun _ => w.xL) (geomRW Q fun _ => w.xR) (fun ω => (V ω : ℝ≥0∞)) ω :=
  ⟨h.start ω, (h.cont ω).continuousOn, fun i => (isForcePath_geomLW h.cont (fun _ => w.xL) ω i).1.continuousOn,
    fun i => (isForcePath_geomRW h.cont (fun _ => w.xR) ω i).1.continuousOn,
    fun t _ => ⟨fun i => geomLW_le h.cont (fun _ => w.xL) ω t i, fun i => le_geomRW h.cont (fun _ => w.xR) ω t i⟩⟩

variable (h1 : Function.Injective r) (h3 : ∀ a b : ℝ≥0, a < b → ∃ k, a < r k ∧ r k < b)

/-- An almost sure property may be made sure. -/
theorem Pack.trim {u : ℝ≥0} {D : Set Ω} (hD : MeasurableSet[labF (h.lab h1 h3) u] D) {p : Ω → Prop} (hp : ∀ᵐ ω ∂P, ω ∈ D → p ω) :
    ∃ E, MeasurableSet[labF (h.lab h1 h3) u] E ∧ (E : Set Ω) =ᵐ[P] D ∧ ∀ ω ∈ E, ω ∉ N ∧ p ω := by
  set M := toMeasurable P {ω | ¬ (ω ∈ D → p ω)} ∪ N with hM
  have h4 : MeasurableSet M := (measurableSet_toMeasurable _ _).union h.meas
  have h5 : P M = 0 := measure_union_null (by rw [measure_toMeasurable]; exact hp) h.zero
  refine ⟨D \ M, hD.diff ((h.lab h1 h3).seen_null h4 h5 ((h.lab h1 h3).const u)), ?_, fun ω hω => ⟨fun h6 => hω.2 (Or.inr h6), ?_⟩⟩
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 h5] with ω h6
    exact propext ⟨fun h7 => h7.1, fun h7 => ⟨h7, h6⟩⟩
  · by_contra h6
    exact hω.2 (Or.inl (subset_toMeasurable _ _ fun h7 => h6 (h7 hω.1)))

omit h in
theorem cisf (hf : ∀ φ : HTest, Integrable (fun ω => f ω φ) P) (φ : HTest) : AEStronglyMeasurable (fun ω => cis (f ω φ)) P := by
  have : Continuous cis := by unfold cis; fun_prop
  exact this.comp_aestronglyMeasurable (hf φ).1

/-- **The conditional law at each capacity.** -/
theorem Pack.law [IsProbabilityMeasure P] (ho : w.ordered) (hf : ∀ φ : HTest, Integrable (fun ω => f ω φ) P) :
    HasSafeLaw q w.ρL w.ρR P (labF (h.lab h1 h3)) univ (fun ω => (V ω : ℝ≥0∞)) Q (geomLW Q fun _ => w.xL) (geomRW Q fun _ => w.xR) f := by
  intro ψ u D hD hDs
  obtain ⟨E, hE, hED, hEp⟩ := h.trim h1 h3 hD hDs
  rw [← setIntegral_congr_set hED, ← setIntegral_congr_set hED]
  simp only [cis_eq]
  set U := bheProc q w.ρL w.ρR Q (geomLW Q fun _ => w.xL) (geomRW Q fun _ => w.xR) with hU
  have hKc : IsCompact (tsupport ψ) := ψ.hasCompactSupport.isCompact
  have hKH : tsupport ψ ⊆ H := ψ.tsupport_subset
  have hEo : ∀ ω ∈ E, Off N V Q (tsupport ψ) ω u := fun ω hω => ⟨(hEp ω hω).1, ENNReal.coe_lt_coe.1 (hEp ω hω).2.2.1, (hEp ω hω).2.2.2⟩
  have hY := cisf hf ψ
  have hchr : ∀ i, ∀ᵐ ω ∂P, ω ∈ B i \ N → Off N V Q (tsupport ψ) ω (ss B τ X N V r (.inl i) ω) →
      condExp (𝒢 i) P (fun ω => cis (f ω ψ)) ω = cfAt q Q U ψ 1 (fun _ => ss B τ X N V r (.inl i) ω) ω := fun i => by
    filter_upwards [h.past.law i ψ] with ω a1 a2 a3
    have a4 := (h.off_iff a2 hKH r).1 a3
    rw [a1 a2.1 a4, h.drive ω a2.2 i a2.1, (h.fv ω a2.2).chr h.cont ho (h.early ω a2.2 i a2.1).le a4, ss_l a2]
  refine (h.lab h1 h3).pass ((h.lab h1 h3).const u) hE (A := Off N V Q (tsupport ψ)) (R := fun ω s => cfAt q Q U ψ 1 (fun _ => s) ω)
    (K := 1) (fun n => h.off_meas hKc hKH _) hY (fun ω => (norm_cis _).le) (fun n => ?_)
    (fun ω s hs => norm_cfAt_le_one_of_isForceReg U ψ (h.reg ω) (r := fun _ => s) (ENNReal.coe_lt_coe.2 hs.2.1) hs.2.2)
    (fun ω hω => h.off_right hKc hKH (hEo ω hω)) (fun ω hω => ?_) fun n G hG hGs => ?_
  · generalize ee n = j
    have hm := h.off_meas (r := r) hKc hKH j
    rcases j with i | k
    · refine ⟨_, (stronglyMeasurable_condExp (m := 𝒢 i) (μ := P) (f := fun ω => cis (f ω ψ))).mono (h.past.le i), ?_⟩
      exact (ae_restrict_iff' (h.past.le i _ hm)).2 ((hchr i).mono fun ω a1 a2 => (a1 a2.1 a2.2).symm)
    · have e : bb B N (.inr k) ∩ {ω | Off N V Q (tsupport ψ) ω (ss B τ X N V r (.inr k) ω)} = ∅ := by
        refine eq_empty_of_forall_notMem ?_
        rintro ω ⟨-, -, a3, -⟩
        exact absurd a3 (not_lt.2 le_self_add)
      rw [e, Measure.restrict_empty]; exact aestronglyMeasurable_zero_measure _
  · refine tendsto_iff_seq_tendsto.2 fun t ht => ?_
    exact (tendsto_cfAt_of_isForceReg (fun ω s => isBoundedHarmonicExtension_bheProc ω s) ψ (h.reg ω)
      (ENNReal.coe_lt_coe.2 (hEo ω hω).2.1) (hEo ω hω).2.2 (ht.mono_right nhdsWithin_le_nhds)).2
  · generalize ee n = j at hG hGs ⊢
    rcases j with i | k
    · rw [← setIntegral_condExp (h.past.le i) (Integrable.of_bound hY 1 (ae_of_all _ fun ω => (norm_cis _).le)) hG]
      exact setIntegral_congr_ae (h.past.le i _ hG) ((hchr i).mono fun ω a1 a2 => a1 (hGs a2).1 (hGs a2).2)
    · have e : G = ∅ := by
        refine eq_empty_of_forall_notMem fun ω hω => ?_
        exact absurd (hGs hω).2.2.1 (not_lt.2 le_self_add)
      rw [e, setIntegral_empty, setIntegral_empty]

/-- **The projections at each capacity.** -/
theorem Pack.members [IsProbabilityMeasure P] (hf : ∀ φ : HTest, Integrable (fun ω => f ω φ) P) :
    HasSafeMembers P (labF (h.lab h1 h3)) univ (fun ω => (V ω : ℝ≥0∞)) Q f := by
  intro u Fb hFb D hD hDs g Ξ
  obtain ⟨E, hE, hED, hEp⟩ := h.trim h1 h3 hD hDs
  rw [← setIntegral_congr_set hED, ← setIntegral_congr_set hED]
  simp only [cis_eq]
  set K := ballsK Fb with hK
  set C := projFactor (ballsOpen Fb) g Ξ with hC
  have hKc : IsCompact K := isCompact_ballsK Fb
  have hVK : (ballsOpen Fb : Set ℂ) ⊆ K := ballsU_subset_ballsK Fb
  have hEo : ∀ ω ∈ E, Off N V Q K ω u := fun ω hω => ⟨(hEp ω hω).1, ENNReal.coe_lt_coe.1 (hEp ω hω).2.2.1, (hEp ω hω).2.2.2⟩
  have hY : ∀ φ : HTest, Integrable (fun ω => cis (f ω φ)) P := fun φ => Integrable.of_bound (cisf hf φ) 1 (ae_of_all _ fun ω => (norm_cis _).le)
  set Y : Ω → ℂ := fun ω => cis (f ω (LocalSets.lapTest (ballsOpen Fb) g + Ξ)) - C * cis (f ω Ξ) with hYd
  have hYi : Integrable Y P := (hY _).sub ((hY _).const_mul C)
  have key : ∫ ω in E, Y ω ∂P = ∫ ω in E, (0 : ℂ) ∂P := by
    refine (h.lab h1 h3).pass ((h.lab h1 h3).const u) hE (A := Off N V Q K) (R := fun _ _ => 0) (K := 1 + ‖C‖)
      (fun n => h.off_meas hKc hFb _) hYi.aestronglyMeasurable (fun ω => ?_)
      (fun n => aestronglyMeasurable_const) (fun ω s _ => by rw [norm_zero]; positivity) (fun ω hω => h.off_right hKc hFb (hEo ω hω))
      (fun ω _ => tendsto_const_nhds) fun n G hG hGs => ?_
    · refine (norm_sub_le _ _).trans (add_le_add (norm_cis _).le ?_)
      rw [norm_mul, norm_cis, mul_one]
    · generalize ee n = j at hG hGs
      rcases j with i | k
      · rw [integral_zero, hYd]
        rw [integral_sub (hY _).integrableOn ((hY _).const_mul C).integrableOn, integral_const_mul, sub_eq_zero]
        exact h.past.proj i (ballsOpen Fb) (hVK.trans hFb) g Ξ G hG fun ω hω =>
          ⟨(hGs hω).1.1, hVK.trans ((h.off_iff (hGs hω).1 hFb r).1 (hGs hω).2)⟩
      · have e : G = ∅ := by
          refine eq_empty_of_forall_notMem fun ω hω => ?_
          exact absurd (hGs hω).2.2.1 (not_lt.2 le_self_add)
        rw [e, setIntegral_empty, setIntegral_empty]
  rw [integral_zero, hYd] at key
  rwa [integral_sub (hY _).integrableOn ((hY _).const_mul C).integrableOn, integral_const_mul, sub_eq_zero] at key

end
end IGBlueprint.Lib.N79_1RulWst

import IGBlueprint.Lib.N78_MliExp
import IGBlueprint.Lib.N78_MliVar
import IGBlueprint.Lib.N78_MctGlu
import IGBlueprint.Lib.N78_MliCur

/-!
# Node 78.1, limit step: records, and the characters given the limit

* `cond_rec`: two measurable records which agree almost surely give the same conditional means.
* `chars_of_loc`: a local record gives Gaussian characters.
* `chars_lim`: the characters given the limit record of `LimitStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Mli

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N78_Mct (SetRec Loc)

/-! ### Null sets -/

section Null

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem cond_rec {K : Type*} [MeasurableSpace K] {L L' : Ω → K} (hL : Measurable L) (hL' : Measurable L') (h : L' =ᵐ[P] L) (f : Ω → E) :
    P[f | MeasurableSpace.comap L' inferInstance] =ᵐ[P] P[f | MeasurableSpace.comap L inferInstance] := by
  by_cases hf : Integrable f P
  swap
  · rw [condExp_of_not_integrable hf, condExp_of_not_integrable hf]
  have l1 := hL.comap_le
  have l2 := hL'.comap_le
  obtain ⟨g, hg, hge⟩ : ∃ g : K → E, StronglyMeasurable g ∧ P[f | MeasurableSpace.comap L' inferInstance] = g ∘ L' :=
    (stronglyMeasurable_condExp (m := MeasurableSpace.comap L' inferInstance)).exists_eq_measurable_comp
  have h1 : P[f | MeasurableSpace.comap L' inferInstance] =ᵐ[P] g ∘ L := by
    rw [hge]; filter_upwards [h] with ω h2; simp only [Function.comp_apply, h2]
  refine h1.trans (ae_eq_condExp_of_forall_setIntegral_eq l1 hf (fun s _ _ => (integrable_condExp.congr h1).integrableOn) (fun s hs _ => ?_)
    (hg.comp_measurable (comap_measurable L)).aestronglyMeasurable)
  obtain ⟨B, hB, rfl⟩ := hs
  have e : (L ⁻¹' B : Set Ω) =ᵐ[P] (L' ⁻¹' B : Set Ω) := by
    filter_upwards [h] with ω h2
    exact propext (show L ω ∈ B ↔ L' ω ∈ B by rw [h2])
  rw [setIntegral_congr_set e, setIntegral_congr_set e, setIntegral_congr_ae (l2 _ ⟨B, hB, rfl⟩) (h1.symm.mono fun ω h2 _ => h2),
    setIntegral_condExp l2 hf ⟨B, hB, rfl⟩]

end Null

/-- A σ-field between two records which agree almost surely. -/
theorem cond_between {Ω : Type*} {𝒢 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {K : Type*} [MeasurableSpace K] {L L' : Ω → K} (hL : Measurable L) (h : L' =ᵐ[P] L)
    (h1 : MeasurableSpace.comap L' inferInstance ≤ 𝒢) (h2 : 𝒢 ≤ MeasurableSpace.comap L inferInstance) (f : Ω → E) :
    P[f | 𝒢] =ᵐ[P] P[f | MeasurableSpace.comap L inferInstance] := by
  have hL' : Measurable L' := fun s hs => hL.comap_le _ (h2 _ (h1 _ ⟨s, hs, rfl⟩))
  have h3 := cond_rec (P := P) hL hL' h f
  exact (condExp_down h2 hL.comap_le (stronglyMeasurable_condExp.mono h1).aestronglyMeasurable h3.symm).trans h3

/-! ### The covariance off the set of a record -/

variable {K : Type} [MeasurableSpace K] {m : ℂ → ℝ} {L : HField → K} {S : K → Set Sph}

theorem pre_closed (hS : SetRec S) (k : K) : IsClosed (pt ⁻¹' S k) := (hS.1 k).preimage OnePoint.continuous_coe

theorem off_open (hS : SetRec S) (k : K) : IsOpen (H \ pt ⁻¹' S k) := QuantumZipper.isOpen_H.sdiff (pre_closed hS k)

theorem hit_open (hS : SetRec S) {U : Set ℂ} (hU : IsOpen U) : MeasurableSet {k | (pt ⁻¹' S k ∩ U).Nonempty} := by
  obtain ⟨F, hF, hFU⟩ : ∃ F : ℕ → Set ℂ, (∀ n, IsCompact (F n)) ∧ ⋃ n, F n = U := by
    obtain ⟨F, h1, -, h3, -⟩ := IsOpen.exists_iUnion_isClosed hU
    refine ⟨fun n => F (Nat.unpair n).1 ∩ Metric.closedBall 0 (Nat.unpair n).2, fun n => (isCompact_closedBall _ _).inter_left (h1 _), ?_⟩
    rw [← h3]; ext z
    simp only [mem_iUnion, mem_inter_iff]
    refine ⟨fun ⟨n, h, _⟩ => ⟨_, h⟩, fun ⟨a, ha⟩ => ?_⟩
    obtain ⟨b, hb⟩ := exists_nat_ge ‖z‖
    exact ⟨Nat.pair a b, by simpa using ha, by simpa using hb⟩
  have e : {k | (pt ⁻¹' S k ∩ U).Nonempty} = ⋃ n, {k | (S k ∩ pt '' F n).Nonempty} := by
    ext k
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨z, h1, h2⟩
      rw [← hFU] at h2
      obtain ⟨n, hn⟩ := mem_iUnion.1 h2
      exact ⟨n, pt z, h1, z, hn, rfl⟩
    · rintro ⟨n, _, h1, z, hz, rfl⟩
      exact ⟨z, h1, hFU ▸ mem_iUnion.2 ⟨n, hz⟩⟩
  rw [e]
  exact MeasurableSet.iUnion fun n => hS.2 _ ((hF n).image OnePoint.continuous_coe).isClosed

theorem cov_meas (hS : SetRec S) (φ : HTest) : Measurable fun k => gc (H \ pt ⁻¹' S k) φ φ := by
  have hA : @Measurable _ _ _ InteractingSLE.hittingSigma fun k => pt ⁻¹' S k := by
    refine @measurable_generateFrom _ _ _ _ _ ?_
    rintro _ ⟨U, hU, -, rfl⟩
    exact hit_open hS hU
  have h := Measurable.comp (InteractingSLE.LocalSets.measurable_zeroGFFTestCov_compl φ φ) hA
  convert h using 1
  · funext k
    have e : QuantumZipper.H \ InteractingSLE.LocalSets.relClosureH (pt ⁻¹' S k) = H \ pt ⁻¹' S k := by
      ext z
      simp only [InteractingSLE.LocalSets.relClosureH, Set.mem_sdiff, mem_inter_iff]
      constructor
      · rintro ⟨hz, h2⟩
        exact ⟨hz, fun h => h2 ⟨hz, subset_closure ⟨h, hz⟩⟩⟩
      · rintro ⟨hz, h2⟩
        exact ⟨hz, fun h => h2 ((closure_minimal inter_subset_left (pre_closed hS k)) h.2)⟩
    show _ = QuantumZipper.zeroGFFTestCov (QuantumZipper.H \ InteractingSLE.LocalSets.relClosureH (pt ⁻¹' S k)) φ φ
    rw [e]

/-! ### The field -/

theorem loc_int (hm : Harmonic H m) : LocallyIntegrableOn m (points hWin) := N37_3Cy.locInt_harmH hm

theorem gff_prob (hm : Harmonic H m) : IsProbabilityMeasure (gffLaw hWin m) := N25_2.isProbabilityMeasure_gffLaw N37_3.hWin_adm (loc_int hm)

theorem gff_gauss (hm : Harmonic H m) (φ : HTest) :
    (gffLaw hWin m).map (fun h : HField => h φ) = gaussianReal (∫ z, m z * φ z) (gc H φ φ).toNNReal := by
  have := gff_prob hm
  exact law_of_char (LQGMetric.measurable_distOn_apply φ).aemeasurable (cov_nonneg QuantumZipper.isOpen_H subset_rfl φ) fun t =>
    char_gff (loc_int hm) φ t

theorem gff_exp (hm : Harmonic H m) (φ : HTest) (t : ℝ) : Integrable (fun h : HField => Real.exp (t * h φ)) (gffLaw hWin m) := by
  have h1 := integrable_exp_mul_gaussianReal (μ := ∫ z, m z * φ z) (v := (gc H φ φ).toNNReal) t
  rw [← gff_gauss hm φ] at h1
  exact h1.comp_measurable (LQGMetric.measurable_distOn_apply φ)

theorem gff_int (hm : Harmonic H m) (φ : HTest) : Integrable (fun h : HField => h φ) (gffLaw hWin m) := by
  have h1 : Integrable (fun x : ℝ => x) (gaussianReal (∫ z, m z * φ z) (gc H φ φ).toNNReal) := (memLp_id_gaussianReal 1).integrable le_rfl
  rw [← gff_gauss hm φ] at h1
  exact h1.comp_measurable (LQGMetric.measurable_distOn_apply φ)

/-- **A local record gives Gaussian characters**, and its harmonic part is the conditional mean. -/
theorem chars_of_loc (hm : Harmonic H m) (hL : Measurable L) (hS : SetRec S) {g : K → ℂ → ℝ}
    (h : LocalLines (gffLaw hWin m) id L (fun k => pt ⁻¹' S k) g) :
    Chars (gffLaw hWin m) L (fun h => H \ pt ⁻¹' S (L h)) ∧
      ∀ φ : HTest, (gffLaw hWin m)[fun h : HField => h φ | observed L] =ᵐ[gffLaw hWin m] fun h => regular hWin (g (L h)) φ := by
  have := gff_prob hm
  obtain ⟨-, L', hL', hLe, hG⟩ := h
  have hA : ∀ᵐ h ∂gffLaw hWin m, IsOpen (H \ pt ⁻¹' S (L' h)) ∧ H \ pt ⁻¹' S (L' h) ⊆ QuantumZipper.H :=
    Eventually.of_forall fun h => ⟨off_open hS _, sdiff_subset⟩
  have h1 : ∀ φ : HTest, (gffLaw hWin m)[fun h : HField => h φ | observed L] =ᵐ[gffLaw hWin m] fun h => regular hWin (g (L h)) φ := fun φ => by
    refine (cond_rec hL hL' hLe _).symm.trans ((N4_5M.condExp_of_greenGiven hG hA φ (gff_int hm φ)).trans ?_)
    filter_upwards [hLe] with h h2; rw [h2]
  refine ⟨⟨hL, Eventually.of_forall fun h => ⟨off_open hS _, sdiff_subset⟩, gff_int hm, fun φ => ?_⟩, h1⟩
  refine (cond_rec hL hL' hLe _).symm.trans ((hG.2.2 φ).trans ?_)
  filter_upwards [hLe, h1 φ] with h h2 h3
  rw [h3, h2]

/-! ### The limit record -/

theorem setRec_beside (hS : SetRec S) : SetRec fun k : K × Curve => S k.1 ∪ k.2.trace :=
  (hS.comp measurable_fst).union (N78_Mct.setRec_trace.comp measurable_snd)

variable {Y : HField → Curve} {ρ : ℕ → K × Curve → Curve}

/-- The hypotheses of the limit step without the bound on the area. -/
structure Lim (P : Measure HField) (L : HField → K) (Y : HField → Curve) (ρ : ℕ → K × Curve → Curve) : Prop where
  mL : Measurable L
  mY : Measurable Y
  mρ : ∀ n, Measurable (ρ n)
  comp : ∀ n k, n ≤ k → ∀ h, ρ n (L h, ρ k (L h, Y h)) = ρ n (L h, Y h)
  parts : ∀ᵐ h ∂P, ∃ s : ℕ → ℝ, (∀ n, s n ∈ unitInterval ∧ ρ n (L h, Y h) = (Y h).part 0 (s n)) ∧
    ∃ u ∈ unitInterval, Tendsto s atTop (𝓝 u) ∧ (Y h).part 0 u = Y h

/-- The record of level `n`. -/
def rc (L : HField → K) (Y : HField → Curve) (ρ : ℕ → K × Curve → Curve) (n : ℕ) (h : HField) : K × Curve := (L h, ρ n (L h, Y h))

variable {P : Measure HField}

theorem Lim.meas (H : Lim P L Y ρ) (n : ℕ) : Measurable (rc L Y ρ n) := H.mL.prodMk ((H.mρ n).comp (H.mL.prodMk H.mY))

/-- The records increase. -/
def Lim.filt (H : Lim P L Y ρ) : Filtration ℕ (inferInstance : MeasurableSpace HField) where
  seq n := observed (rc L Y ρ n)
  mono' := fun n k hnk => by
    have e : rc L Y ρ n = (fun x : K × Curve => (x.1, ρ n x)) ∘ rc L Y ρ k := funext fun h => by
      show _ = (L h, ρ n (L h, ρ k (L h, Y h)))
      rw [H.comp n k hnk h]; rfl
    have h1 : Measurable fun x : K × Curve => (x.1, ρ n x) := measurable_fst.prodMk (H.mρ n)
    show observed (rc L Y ρ n) ≤ observed (rc L Y ρ k)
    rw [e]
    exact (h1.comp (comap_measurable (rc L Y ρ k))).comap_le
  le' n := (H.meas n).comap_le

theorem Lim.sup_le (H : Lim P L Y ρ) : ⨆ n, H.filt n ≤ observed fun h => (L h, Y h) := iSup_le fun n => by
  have h1 : Measurable fun x : K × Curve => (x.1, ρ n x) := measurable_fst.prodMk (H.mρ n)
  exact (h1.comp (comap_measurable fun h => (L h, Y h))).comap_le

theorem Lim.cond [IsFiniteMeasure P] (H : Lim P L Y ρ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (f : HField → E) :
    P[f | ⨆ n, H.filt n] =ᵐ[P] P[f | observed fun h => (L h, Y h)] := by
  have hle : ⨆ n, H.filt n ≤ (inferInstance : MeasurableSpace HField) := iSup_le fun n => H.filt.le n
  have m1 : ∀ n, Measurable[⨆ n, H.filt n] fun h => ρ n (L h, Y h) := fun n =>
    ((measurable_snd.comp (comap_measurable (rc L Y ρ n))).mono (le_iSup (fun n => (H.filt n : MeasurableSpace HField)) n) le_rfl)
  have mL : Measurable[⨆ n, H.filt n] L :=
    ((measurable_fst.comp (comap_measurable (rc L Y ρ 0))).mono (le_iSup (fun n => (H.filt n : MeasurableSpace HField)) 0) le_rfl)
  obtain ⟨Y', mY', hY'⟩ := lim_sub hle m1 (H.parts.mono fun h ⟨s, h1, u, _, h2, h3⟩ => ⟨s, u, fun n => (h1 n).2, h2, h3⟩)
  refine cond_between (P := P) (L := fun h => (L h, Y h)) (L' := fun h => (L h, Y' h)) (H.mL.prodMk H.mY) ?_ ?_ H.sup_le f
  · filter_upwards [hY'] with h h1; rw [h1]
  · exact (mL.prodMk mY').comap_le

/-- **The characters given the limit.** -/
theorem chars_lim (hm : Harmonic IGBlueprint.H m) (hS : SetRec S) (H : Lim (gffLaw hWin m) L Y ρ)
    (hn : ∀ n, Loc m (rc L Y ρ n) (fun k : K × Curve => S k.1 ∪ k.2.trace)) :
    Chars (gffLaw hWin m) (fun h => (L h, Y h)) (fun h => IGBlueprint.H \ pt ⁻¹' (S (L h) ∪ (Y h).trace)) := by
  have := gff_prob hm
  have hS2 := setRec_beside hS
  have hR : Measurable fun h => (L h, Y h) := H.mL.prodMk H.mY
  refine ⟨hR, Eventually.of_forall fun h => ⟨off_open hS2 (L h, Y h), sdiff_subset⟩, gff_int hm, fun φ => ?_⟩
  have hc : ∀ n, (gffLaw hWin m)[fun h : HField => cis (h φ) | H.filt n] =ᵐ[gffLaw hWin m]
      fun ω => charGaussian ((gffLaw hWin m)[fun h : HField => h φ | H.filt n] ω)
        (gc (IGBlueprint.H \ pt ⁻¹' (S (L ω) ∪ (ρ n (L ω, Y ω)).trace)) φ φ) := fun n => by
    obtain ⟨g, hg⟩ := hn n
    exact (chars_of_loc hm (H.meas n) hS2 hg).1.2.2.2 φ
  have h1 := N4_5L.condExp_limit H.filt (LQGMetric.measurable_distOn_apply φ) hc
    (m' := (gffLaw hWin m)[fun h : HField => h φ | ⨆ n, H.filt n])
    (v' := fun ω => gc (IGBlueprint.H \ pt ⁻¹' (S (L ω) ∪ (Y ω).trace)) φ φ) ?_
  · filter_upwards [H.cond (fun h : HField => cis (h φ)), h1, H.cond (fun h : HField => h φ)] with ω a1 a2 a3
    rw [← a1, a2, a3]
  · filter_upwards [tendsto_ae_condExp (μ := gffLaw hWin m) (ℱ := H.filt) fun h : HField => h φ, H.parts] with ω a1 ⟨s, b1, u, hu, b2, b3⟩
    refine ⟨a1, ?_⟩
    have tr : ∀ {t : ℝ}, t ∈ unitInterval → ((Y ω).part 0 t).trace = (Y ω).run '' Icc 0 t := fun {t} ht => by
      ext x; constructor
      · rintro ⟨a, ha, rfl⟩
        refine ⟨t * a, ⟨mul_nonneg ht.1 ha.1, by nlinarith [ht.1, ha.2]⟩, (N17_1Fin.part_run (Y ω) ht ha).symm⟩
      · rintro ⟨a, ha, rfl⟩
        rcases ht.1.eq_or_lt with h0 | h0
        · have : a = 0 := le_antisymm (h0 ▸ ha.2) ha.1
          exact ⟨0, unitInterval.zero_mem, by rw [N17_1Fin.part_run (Y ω) ht unitInterval.zero_mem, mul_zero, this]⟩
        · have h2 : a / t ∈ unitInterval := ⟨div_nonneg ha.1 h0.le, (div_le_one h0).2 ha.2⟩
          exact ⟨a / t, h2, by rw [N17_1Fin.part_run (Y ω) ht h2, mul_div_cancel₀ _ h0.ne']⟩
    refine cov_lim (p := (Y ω).run u) (fun n => off_open hS2 (L ω, ρ n (L ω, Y ω))) (fun n => sdiff_subset) (off_open hS2 (L ω, Y ω))
      (fun n => ?_) (fun O hO => ?_) φ
    · refine sdiff_subset_sdiff_right (preimage_mono (union_subset_union_right _ ?_))
      rw [(b1 n).2, tr (b1 n).1]
      rintro _ ⟨a, ha, rfl⟩
      exact ⟨a, ⟨ha.1, ha.2.trans (b1 n).1.2⟩, rfl⟩
    · have h2 := (N17_2Window.continuous_run (Y ω)).continuousAt (x := u) hO
      obtain ⟨δ, hδ, h3⟩ := Metric.mem_nhds_iff.1 h2
      filter_upwards [Metric.tendsto_nhds.1 b2 δ hδ] with n hn x hx
      have hx1 := hx.1.2
      have hx2 : pt x ∈ (Y ω).trace := by
        by_contra h
        exact hx.2 ⟨hx.1.1, fun h' => h'.elim (fun h' => hx1 (Or.inl h')) h⟩
      rw [← b3, tr hu] at hx2
      obtain ⟨a, ha, hax⟩ := hx2
      have h4 : s n < a := by
        by_contra h; push Not at h
        refine hx1 (Or.inr ?_)
        show pt x ∈ (ρ n (L ω, Y ω)).trace
        rw [(b1 n).2, tr (b1 n).1]
        exact ⟨a, ⟨ha.1, h⟩, hax⟩
      rw [← hax]
      refine h3 ?_
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at *
      constructor <;> linarith [ha.2, hn.1, hn.2]

end IGBlueprint.Lib.N78_Mli

import IGBlueprint.Lib.N24_3FinRC

/-! # Node 24.3: right continuity of the past from uniqueness -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory TopologicalSpace
open scoped Real ENNReal Classical

namespace IGBlueprint.Lib.N24_3Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1Fin LQGMetric
open IGBlueprint.Lib.N21_3 (readSigma_le)

variable {U V : Window} {p : Seed} {J : Measure (ExitPair U)}

theorem adm_trace {e : PlaneRay} (h : Adm p V e) (hV : exitWindow V U) {s : ℝ} (hs : s ≤ e.exitTime V) :
    IsCompact (e.trace s) ∧ e.trace s ⊆ points U :=
  ⟨(hull_trace (h.geometricTo_le le_rfl) hs).comp,(h.trace_subset hV.1 hs).trans hV.2.2.2⟩

theorem rest_ne {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ points U) (h0 : (0:ℂ) ∈ points U) : (points U \ K).Nonempty := by
  by_contra h
  have h1 : points U = K := (sdiff_eq_empty.1 (not_nonempty_iff_eq_empty.1 h)).antisymm hKU
  have h2 : IsClopen (points U) := ⟨by rw [h1]; exact hK.isClosed,U.isOpen⟩
  have h3 := h2.eq_univ ⟨0,h0⟩
  rw [h1] at h3
  exact noncompact_univ ℂ (h3 ▸ hK)

/-- **The Green form off the trace is right continuous in time.** -/
theorem green_right {e : PlaneRay} (h : Adm p V e) (hV : exitWindow V U) (hU : ZBAdmissible U) (φ : Test U) {t : ℝ} {s : ℕ → ℝ}
    (hts : ∀ n, t ≤ s n) (hs : Tendsto s atTop (𝓝 t)) :
    Tendsto (fun n => greenCov (points U \ e.trace (cap V (s n) e)) φ φ) atTop
      (𝓝 (greenCov (points U \ e.trace (cap V t e)) φ φ)) := by
  have h0U : (0:ℂ) ∈ points U := hV.2.2.2 (subset_closure hV.1)
  have hc : ∀ r, IsCompact (e.trace (cap V r e)) ∧ e.trace (cap V r e) ⊆ points U := fun r => adm_trace h hV (min_le_right _ _)
  let A : Opens ℂ := ⟨points U \ e.trace (cap V t e),U.isOpen.sdiff (hc t).1.isClosed⟩
  let An : ℕ → Opens ℂ := fun n => ⟨points U \ e.trace (cap V (s n) e),U.isOpen.sdiff (hc (s n)).1.isClosed⟩
  have hA : Anch A := (anch_of_adm hU ⟨0,h0U⟩).mono fun z hz => hz.1
  have hct : ∀ n, cap V t e ≤ cap V (s n) e := fun n => min_le_min_right _ (hts n)
  let φ' : TestC := ⟨φ,φ.contDiff,φ.hasCompactSupport,by simp⟩
  refine green_exhaust (A := A) (An := An) hA (fun n => rest_ne (hc (s n)).1 (hc (s n)).2 h0U)
    (fun n => sdiff_subset_sdiff_right (trace_mono e (hct n))) (fun K hK hKA => ?_) φ'
  -- the path stays off K for a short time
  have h1 : ∀ᶠ r in 𝓝 (cap V t e), e.η r ∉ K := by
    refine h.continuous_η.continuousAt.eventually (hK.isClosed.isOpen_compl.mem_nhds fun h2 => (hKA h2).2 ?_)
    exact mem_insert_of_mem _ ⟨_,mem_Iic.2 le_rfl,rfl⟩
  obtain ⟨δ,hδ,h2⟩ := Metric.eventually_nhds_iff.1 h1
  have h3 : Tendsto (fun n => cap V (s n) e) atTop (𝓝 (cap V t e)) := hs.min tendsto_const_nhds
  filter_upwards [Metric.tendsto_nhds.1 h3 δ hδ] with n hn z hz
  refine ⟨(hKA hz).1,fun h4 => ?_⟩
  rcases h4 with rfl | ⟨r,hr,rfl⟩
  · exact (hKA hz).2 (mem_insert _ _)
  · rcases le_or_gt r (cap V t e) with h5 | h5
    · exact (hKA hz).2 (mem_insert_of_mem _ ⟨r,h5,rfl⟩)
    · refine h2 ?_ hz
      rw [Real.dist_eq] at hn ⊢
      rw [abs_of_nonneg (sub_nonneg.2 (hct n))] at hn
      rw [abs_of_pos (sub_pos.2 h5)]
      have : r ≤ cap V (s n) e := hr
      linarith

theorem norm_char_sq (m v : ℝ) : ‖charGaussian m v‖^2 = Real.exp (-v) := by
  unfold charGaussian
  rw [Complex.norm_exp,← Real.exp_nat_mul]
  congr 1
  simp
  ring

theorem green_nn {e : PlaneRay} (h : Adm p V e) (hV : exitWindow V U) (hU : ZBAdmissible U) (φ : Test U) {s : ℝ}
    (hs : s ≤ e.exitTime V) : 0 ≤ greenCov (points U \ e.trace s) φ φ := by
  have h0U : (0:ℂ) ∈ points U := hV.2.2.2 (subset_closure hV.1)
  have hc := adm_trace h hV hs
  let A : Opens ℂ := ⟨points U \ e.trace s,U.isOpen.sdiff hc.1.isClosed⟩
  have hA : Anch A := (anch_of_adm hU ⟨0,h0U⟩).mono fun z hz => hz.1
  let φ' : TestC := ⟨φ,φ.contDiff,φ.hasCompactSupport,by simp⟩
  exact gc_nonneg hA (rest_ne hc.1 hc.2 h0U) φ'

/-- Conditional characters at a stop are bounded by one. -/
theorem char_bdd [IsProbabilityMeasure J] (hJ : ∀ᵐ x ∂J, Adm p V x.1) (hV : exitWindow V U) (hU : ZBAdmissible U) {τ : PlaneRay → ℝ}
    (hle : ∀ᵐ x ∂J, τ x.1 ≤ x.1.exitTime V) {M : ExitPair U → Fld U}
    (hG : GreenGiven J (sg J τ) Prod.snd M (fun x => points U \ x.1.trace (τ x.1))) (φ : Test U) :
    (∀ᵐ x ∂J, ‖(J[fun x => cis (x.2 φ)|sg J τ]) x‖ ≤ 1) ∧
      (∀ᵐ x ∂J, ‖(J[fun x => cis (x.2 φ)|sg J τ]) x‖^2 = Real.exp (-greenCov (points U \ x.1.trace (τ x.1)) φ φ)) := by
  have h1 : ∀ᵐ x ∂J, ‖(J[fun x => cis (x.2 φ)|sg J τ]) x‖^2 = Real.exp (-greenCov (points U \ x.1.trace (τ x.1)) φ φ) := by
    filter_upwards [hG.2.2 φ] with x hx
    rw [hx,norm_char_sq]
  refine ⟨?_,h1⟩
  filter_upwards [h1,hJ,hle] with x h2 h3 h4
  have h5 : ‖(J[fun x => cis (x.2 φ)|sg J τ]) x‖^2 ≤ 1^2 := by
    rw [h2,one_pow]
    exact Real.exp_le_one_iff.2 (neg_nonpos.2 (green_nn h3 hV hU φ h4))
  exact le_of_sq_le_sq h5 zero_le_one

theorem cis_meas (φ : Test U) : StronglyMeasurable fun x : ExitPair U => cis (x.2 φ) :=
  (measurable_test measurable_snd φ).stronglyMeasurable

variable {m₀ : ℂ → ℝ}

/-- The conditional law of the field at a stop. -/
theorem stop_given (hE : ExitPrescription p m₀ V J) {τ : PlaneRay → ℝ} (hτ : exitStop V J τ) :
    ∃ M : ExitPair U → Fld U, (∀ᵐ x ∂J, x.1.grounded p m₀ (τ x.1) (M x)) ∧
      GreenGiven J (sg J τ) Prod.snd M (fun x => points U \ x.1.trace (τ x.1)) := hE.2.2 τ hτ

theorem cap_bdd (hE : ExitPrescription p m₀ V J) (hV : exitWindow V U) (hU : ZBAdmissible U) (φ : Test U) (r : ℝ) :
    (∀ᵐ x ∂J, ‖(J[fun x => cis (x.2 φ)|sg J (cap V r)]) x‖ ≤ 1) ∧
      (∀ᵐ x ∂J, ‖(J[fun x => cis (x.2 φ)|sg J (cap V r)]) x‖^2 = Real.exp (-greenCov (points U \ x.1.trace (cap V r x.1)) φ φ)) := by
  have := hE.1.1
  obtain ⟨M,-,hM⟩ := stop_given hE (stop_min hE.2.1 r)
  exact char_bdd hE.2.1 hV hU (Eventually.of_forall fun x => min_le_right _ _) hM φ

/-- The field is independent of the immediate future, given the past. -/
theorem orth_exit (hE : ExitPrescription p m₀ V J) (hV : exitWindow V U) (hU : ZBAdmissible U) (φ : Test U) {t : ℝ}
    {A : Set (ExitPair U)} (hA : MeasurableSet A) (h : ∀ s, t < s → ∃ D, MeasurableSet D ∧ ∀ᵐ x ∂J, x ∈ A ↔ x.1.absolute s ∈ D)
    {S : Set (ExitPair U)} (hS : MeasurableSet[sg J (cap V t)] S) :
    ∫ x in S ∩ A, cis (x.2 φ) ∂J = ∫ x in S ∩ A, (J[fun x => cis (x.2 φ)|sg J (cap V t)]) x ∂J := by
  have := hE.1.1
  have hJ : ∀ᵐ x ∂J, Adm p V x.1 := hE.2.1
  have hb := cap_bdd hE hV hU φ
  have hs : ∀ n : ℕ, t < t+1/((n:ℝ)+1) := fun n => lt_add_of_pos_right _ (by positivity)
  refine orth (𝒢₀ := sg J (cap V t)) (𝒢 := fun n : ℕ => sg J (cap V (t+1/((n:ℝ)+1)))) (readSigma_le _ _) (fun n => readSigma_le _ _)
    (fun n => cap_mono hJ (hs n).le) (cis_meas φ).aestronglyMeasurable (Eventually.of_forall fun x => (norm_cis _).le) (hb t).1
    (fun n => (hb _).1) ?_ (fun n => mem_cap hJ hA (h _ (hs n))) hS
  rw [integral_congr_ae (hb t).2]
  have e := fun n : ℕ => integral_congr_ae (hb (t+1/((n:ℝ)+1))).2
  refine Tendsto.congr (fun n => (e n).symm) ?_
  have hlim : Tendsto (fun n : ℕ => t+1/((n:ℝ)+1)) atTop (𝓝 t) := by
    have := (tendsto_const_nhds (x := t)).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rwa [add_zero] at this
  have hsm : ∀ n : ℕ, AEStronglyMeasurable (fun x : ExitPair U => Real.exp (-greenCov (points U \ x.1.trace (cap V (t+1/((n:ℝ)+1)) x.1)) φ φ)) J := fun n => by
    refine AEStronglyMeasurable.congr ?_ (hb (t+1/((n:ℝ)+1))).2
    exact ((stronglyMeasurable_condExp.mono (readSigma_le _ _)).norm.pow 2).aestronglyMeasurable
  refine tendsto_integral_of_dominated_convergence (fun _ => 1) hsm (integrable_const _) (fun n => ?_) ?_
  · filter_upwards [hJ] with x hx
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.2 (neg_nonpos.2 (green_nn hx hV hU φ (min_le_right _ _)))
  · filter_upwards [hJ] with x hx
    exact (Real.continuous_exp.tendsto _).comp (green_right hx hV hU φ (fun n => (hs n).le) hlim).neg

theorem exitStop_ac {Q : Measure (ExitPair U)} (h : J ≪ Q) {τ : PlaneRay → ℝ} (hτ : exitStop V Q τ) : exitStop V J τ := by
  have h1 : J.map Prod.fst ≪ Q.map Prod.fst := h.map measurable_fst
  refine ⟨⟨hτ.1.1.mono_ac h1,fun t => ?_⟩,h.ae_le hτ.2⟩
  obtain ⟨B,hB,h2⟩ := hτ.1.2 t
  exact ⟨B,hB,h1.ae_le h2⟩

theorem readSigma_ac {H : Type} [MeasurableSpace H] {Q : Measure (ExitPair U)} (h : J ≪ Q) (h' : Q ≪ J) (F : ExitPair U → H) :
    readSigma J F = readSigma Q F := by
  ext A
  rw [mem_readSigma,mem_readSigma]
  exact and_congr_right fun _ => ⟨fun ⟨C,hC,h1⟩ => ⟨C,hC,h'.ae_le h1⟩,fun ⟨C,hC,h1⟩ => ⟨C,hC,h.ae_le h1⟩⟩

/-- **The changed law again has the exit prescription.** -/
theorem chg_prescr (hE : ExitPrescription p m₀ V J) (hV : exitWindow V U) (hUd : properData U m₀) {t : ℝ}
    {A : Set (ExitPair U)} (hA : MeasurableSet A) (h : ∀ s, t < s → ∃ D, MeasurableSet D ∧ ∀ᵐ x ∂J, x ∈ A ↔ x.1.absolute s ∈ D) :
    ExitPrescription p m₀ V (chg (sg J (cap V t)) J A) := by
  have := hE.1.1
  have hJ : ∀ᵐ x ∂J, Adm p V x.1 := hE.2.1
  have hU := hUd.1.2
  have hm₀ := readSigma_le J (rec (cap V t))
  have hac := chg_ac (J := J) (𝒢₀ := sg J (cap V t)) A
  have hca := ac_chg (J := J) hm₀ hA
  have hpr := chg_prob (J := J) hm₀ hA
  have hb₀ := fun φ : Test U => (cap_bdd hE hV hU φ t).1
  have hY : ∀ φ : Test U, ∀ x : ExitPair U, ‖cis (x.2 φ)‖ ≤ 1 := fun φ x => (norm_cis _).le
  refine ⟨N26_1Fin.gff_of_char hU (harm_loc hUd.2.2.2.2) measurable_snd fun φ => ?_,hac.ae_le hE.2.1,fun τ hτ => ?_⟩
  · rw [← N26_1Fin.gff_char hU hE.1 φ]
    refine chg_same hm₀ hA (cis_meas φ).aestronglyMeasurable (Eventually.of_forall (hY φ)) ?_
    have h1 := wt_orth (J := J) hm₀ hA (cis_meas φ) (hY φ) (hb₀ φ) (fun S hS => orth_exit hE hV hU φ hA h hS)
      (D := univ) (@MeasurableSet.univ _ (sg J (cap V t)))
    simpa only [indicator_univ] using h1
  · have hτ' := exitStop_ac hca hτ
    obtain ⟨M,hM1,hM2⟩ := stop_given hE hτ'
    refine ⟨M,hac.ae_le hM1,hM2.1.mono_ac hac,?_,fun φ => ?_⟩
    · intro B hB
      obtain ⟨C,hC,h1⟩ := hM2.2.1 B hB
      exact ⟨C,by rw [← readSigma_ac hca hac]; exact hC,hac.ae_le h1⟩
    · show (chg _ J A)[fun x => cis (x.2 φ)|readSigma (chg _ J A) (rec τ)] =ᵐ[chg _ J A] _
      rw [← readSigma_ac hca hac]
      let E : Set (ExitPair U) := {x | hτ'.1.1.mk τ x.1 ≤ t}
      have hE1 : MeasurableSet E := measurableSet_le (hτ'.1.1.measurable_mk.comp measurable_fst) measurable_const
      have hE2 : ∀ᵐ x ∂J, x ∈ E ↔ τ x.1 ≤ t := by
        filter_upwards [ae_fst hτ'.1.1.ae_eq_mk] with x hx
        show hτ'.1.1.mk τ x.1 ≤ t ↔ _
        rw [← hx]
      have g1 : MeasurableSet[sg J τ] E := mem_readSigma.2 ⟨hE1,Prod.fst ⁻¹' Iic t,measurable_fst measurableSet_Iic,hE2⟩
      have g0 : MeasurableSet[sg J (cap V t)] E := by
        have := before hJ hτ' hE1 hE2 (@MeasurableSet.univ _ (sg J τ))
        rwa [univ_inter] at this
      have hch := tilt (J := J) (𝒢 := sg J τ) hm₀ (readSigma_le _ _) hA g0 g1 (fun S hS => before hJ hτ' hE1 hE2 hS)
        (fun S hS => after hJ hE1 hE2 hτ'.2 hS) (after_right hJ hE1 hE2 hA h) (cis_meas φ) (hY φ)
        (char_bdd hJ hV hU hτ'.2 hM2 φ).1 (fun S hS => orth_exit hE hV hU φ hA h hS) (hb₀ φ)
      exact hch.trans (hac.ae_le (hM2.2.2 φ))

/-- **The past of the exit law is right continuous.** -/
theorem right_cont (hE : ExitPrescription p m₀ V J) (hQ : ∀ J', ExitPrescription p m₀ V J' → J' = J) (hV : exitWindow V U)
    (hUd : properData U m₀) {t : ℝ} {A : Set (ExitPair U)} (hA : MeasurableSet A)
    (h : ∀ s, t < s → ∃ D, MeasurableSet D ∧ ∀ᵐ x ∂J, x ∈ A ↔ x.1.absolute s ∈ D) :
    ∃ D, MeasurableSet D ∧ ∀ᵐ x ∂J, x ∈ A ↔ x.1.absolute t ∈ D := by
  have := hE.1.1
  have hJ : ∀ᵐ x ∂J, Adm p V x.1 := hE.2.1
  obtain ⟨D,hD,h1⟩ := known_of_chg (J := J) (readSigma_le _ _) hA (hQ _ (chg_prescr hE hV hUd hA h))
  obtain ⟨-,D',hD',h2⟩ := mem_readSigma.1 hD
  obtain ⟨g,hg,h3⟩ := min_read hJ (stop_min hJ t) t
  refine ⟨(fun e => (g e,e)) ⁻¹' D',(hg.prodMk measurable_id) hD',?_⟩
  filter_upwards [h1,h2,h3,hJ] with x h1 h2 h3 h4
  rw [h1,h2,mem_preimage,← h3,min_eq_left (min_le_left _ _),abs_frozen h4 t]
  rfl

end IGBlueprint.Lib.N24_3Fin

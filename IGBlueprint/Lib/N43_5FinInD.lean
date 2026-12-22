import IGBlueprint.Lib.N43_5FinInC
import IGBlueprint.Lib.N43_5FinAsm

/-!
# Node 43.5: the kernel of the record of the second stage

`kern_of_char`: a record with the characters of the free field off a removed set has a kernel `Kern`. `exists_kern`: this for the
record of the second stage at the time `t`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N43_5Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N43_3Fin
open IGBlueprint.Lib.N43_2Fin (R25.Repaired25_6)
open IGBlueprint.Lib.N28_2Fin (RayStd encR decR measurable_encR measurable_decR decR_encR)
open IGBlueprint.Lib.N42_1Fin (fib GaussOn recT core normS RC cutStage)

/-- A function of the record is known by the record. -/
theorem sig_fun {P : Measure HField} [IsProbabilityMeasure P] {D Y : Type} [MeasurableSpace D] [StandardBorelSpace D] [MeasurableSpace Y] {d : HField → D}
    (hd : Measurable d) {F : HField → Y} {Φ : D → Y} (he : ∀ᵐ h ∂P, F h = Φ (d h)) :
    readSigma P F ≤ readSigma P d := by
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have : MeasurableSpace.CountablySeparated D := inferInstance
  intro A hA
  obtain ⟨hAm, _, ⟨B, hB, rfl⟩, h1⟩ := N42_1Fin.mem_readSigma.1 hA
  refine N42_1Fin.mem_readSigma.2 ⟨hAm, N42_1Fin.known_of_const hAm.nullMeasurableSet ?_⟩
  have h2 : ∀ᵐ h ∂P, h ∈ A ↔ Φ (d h) ∈ B := by
    filter_upwards [h1, he] with h a1 a2
    rw [a1, mem_preimage, a2]
  filter_upwards [InteractingSLE.Exist.Staged.ae_ae_eq_of_comap (P := P) hd, CondKernelAe.ae_ae_condExpKernel (m := observed d) h2, h2] with h₀ a1 a2 a3
  filter_upwards [a1, a2] with h b1 b2
  rw [b2, a3, b1]

/-- **A kernel from the characters.** -/
theorem kern_of_char {P : Measure HField} [IsProbabilityMeasure P] {m : ℂ → ℝ} (hP : gffLaw hWin m = P) (hm : Mean m)
    (hint : ∀ φ : HTest, Integrable (fun h : HField => h φ) P) {D Y : Type} [MeasurableSpace D] [MeasurableSpace Y] {d : HField → D}
    (hd : Measurable d) {F : HField → Y} (hF : AEMeasurable F P) (hs : readSigma P F = readSigma P d) {S : Y → Set ℂ}
    (sets : ∀ O : Set ℂ, IsOpen O → O ⊆ H → MeasurableSet {y | Disjoint (S y) O}) {A : HField → Set ℂ}
    (hA : ∀ᵐ h ∂P, IsOpen (A h) ∧ A h = H \ S (F h))
    (hc : ∀ φ : HTest, P[fun h : HField => cis (h φ) | observed d] =ᵐ[P]
      fun h => charGaussian (P[fun h : HField => h φ | observed d] h) (greenCov (A h) φ φ)) :
    ∃ M : HField → HField, Measurable[observed d] M ∧ Kern P F S M ∧
      ∀ φ : HTest, P[fun h : HField => cis (h φ) | observed d] =ᵐ[P] fun h => charGaussian (M h φ) (greenCov (A h) φ φ) := by
  subst hP
  obtain ⟨M, hM, hMe, hMh⟩ := N42_1Fin.exists_mean (N37_3Cy.locInt_harmH hm.1) (harmonicDist_regular hm) hd
    (A := A) (hA.mono fun h a => ⟨a.1, a.2.symm ▸ sdiff_subset⟩) hint hc
  have hle : observed d ≤ (inferInstance : MeasurableSpace HField) := hd.comap_le
  have h1 : ∀ φ : HTest, (gffLaw hWin m)[fun h : HField => cis (h φ) | observed d] =ᵐ[gffLaw hWin m]
      fun h => charGaussian (M h φ) (greenCov (A h) φ φ) := fun φ => by
    filter_upwards [hc φ, hMe φ] with h a1 a2
    rw [a2]; exact a1
  refine ⟨M, hM, ⟨hF, sets, hA.mono fun h a => a.2 ▸ a.1, ⟨(hM.mono hle le_rfl).aemeasurable, fun B hB => ⟨M ⁻¹' B, ?_, ae_of_all _ fun _ => Iff.rfl⟩,
    fun φ => ?_⟩, ?_⟩, h1⟩
  · rw [hs]; exact N42_1Fin.observed_le_readSigma hd _ (hM hB)
  · rw [hs]
    refine (N42_1Fin.condExp_readSigma hd (N42_1Fin.integrable_cis (hint φ).aestronglyMeasurable)).trans ((h1 φ).trans ?_)
    filter_upwards [hA] with h a
    rw [a.2]
  · filter_upwards [hMh, hA] with h a1 a2
    rw [← a2.2]; exact a1

theorem mean_unsigned (K : ℝ) (w : Word) : Mean (w.unsigned K).mean := by
  have h := N25_6Fin.mean_spec (steps_valid K w)
  refine ⟨h.1, ?_⟩
  obtain ⟨C, hC⟩ := h.2.1
  exact ⟨C, fun z hz => hC z hz⟩

/-- Removed curves are measurable marks. -/
theorem sets_rem {O : Set ℂ} (hO : IsOpen O) : MeasurableSet {y : YR | Disjoint (remS y) O} := by
  have h (g : YR → Curve) (hg : Measurable g) : MeasurableSet {y : YR | Disjoint (g y).finiteTrace O} := by
    have h := (hg (N4_5ZR.measurableSet_meet hO)).compl
    convert h using 1
    ext a
    simp only [mem_ofPred_eq, mem_compl_iff, mem_preimage, not_nonempty_iff_eq_empty, disjoint_iff_inter_eq_empty]
  have e : {y : YR | Disjoint (remS y) O} = {y | Disjoint y.2.1.finiteTrace O} ∩ {y | Disjoint y.2.2.finiteTrace O} := by
    ext y; exact disjoint_union_left
  rw [e]
  exact (h _ (measurable_fst.comp measurable_snd)).inter (h _ (measurable_snd.comp measurable_snd))

/-- The covariance off the removed curves is measurable. -/
theorem mea_cov (φ : HTest) : Measurable fun y : YR => greenCov (H \ remS y) φ φ := by
  refine N21_2Fin.measurable_greenCov_open (fun y => ?_) (fun C hC => ?_) φ φ
  · exact QuantumZipper.isOpen_H.sdiff ((ChartChoice.isClosed_finiteTrace _).union (ChartChoice.isClosed_finiteTrace _))
  · by_cases hCH : C ⊆ H
    · have hC' : IsCompact (pt '' C) := hC.image OnePoint.continuous_coe
      have h (g : YR → Curve) (hg : Measurable g) : MeasurableSet {y : YR | Disjoint (g y).trace (pt '' C)} := hg (N4_1.measurableSet_disjoint_trace hC')
      have e : {y : YR | C ⊆ H \ remS y} = {y | Disjoint y.2.1.trace (pt '' C)} ∩ {y | Disjoint y.2.2.trace (pt '' C)} := by
        ext y
        constructor
        · intro h1
          exact ⟨disjoint_right.2 fun _ ⟨x, hx, e⟩ h2 => (h1 hx).2 (.inl (show pt x ∈ _ from e ▸ h2)),
            disjoint_right.2 fun _ ⟨x, hx, e⟩ h2 => (h1 hx).2 (.inr (show pt x ∈ _ from e ▸ h2))⟩
        · rintro ⟨h1, h2⟩ x hx
          exact ⟨hCH hx, fun h3 => h3.elim (fun h => disjoint_left.1 h1 h ⟨x, hx, rfl⟩) fun h => disjoint_left.1 h2 h ⟨x, hx, rfl⟩⟩
      rw [e]
      exact (h _ (measurable_fst.comp measurable_snd)).inter (h _ (measurable_snd.comp measurable_snd))
    · convert MeasurableSet.empty (α := YR)
      ext y
      exact ⟨fun h => hCH (h.trans sdiff_subset), fun h => h.elim⟩

variable {K : ℝ} {w : Word} {z : ℂ}

/-- **The domain of the family** is what the two curves leave open. -/
theorem dom_eq {h : HField} {t : ℝ≥0∞} {r : HField → RC} (f : Facts K w z h) (hs : cod K w z h ∈ ES w z → ∃ σ, Stop K w z t (r h) h σ) :
    domF (dual K) (cod K w z) (ES w z) (US z) (mS K z) (vS K w z) (TS z t) (BS z) h = H \ remS (recF K w z r h) := by
  have e1 : (crv w z (cod K w z h, r h)).1 = (inp K w z h).first := by unfold crv; rw [f.dec]; rfl
  have e2 : H \ remS (recF K w z r h) = off (inp K w z h).first \ (crv w z (cod K w z h, r h)).2.finiteTrace := by
    show H \ (_ ∪ _) = (H \ _) \ _
    rw [sdiff_sdiff, ← e1]; rfl
  rw [e2]
  unfold domF
  by_cases hE : cod K w z h ∈ ES w z
  · rw [ite_eq_left hE]
    obtain ⟨σ, s⟩ := hs hE
    rw [trace_second f hE s]
    have e3 : cutF (dual K) (cod K w z) (US z) (mS K z) (vS K w z) (TS z t) h = σ := s.life
    rw [e3]
    show _ '' (H \ range (cutStage (stS K w z h) _).η) = _
    rw [N42_1Fin.range_cutStage]
    congr 3
    ext x
    simp [ENNReal.coe_le_coe]
  · rw [ite_eq_right hE]
    have e4 : (crv w z (cod K w z h, r h)).2 = (inp K w z h).first := by
      refine Eq.trans (ite_eq_right hE) ?_
      exact e1
    rw [e4, f.dom]
    unfold off
    rw [sdiff_sdiff, union_self]

/-- **The curves are measurable.** -/
theorem aem_recF [IsProbabilityMeasure (w.unsigned K).law] (hK : 8 ≤ K) (hz : z ∈ H) (hF : ∀ᵐ h ∂(w.unsigned K).law, Facts K w z h) {t : ℝ≥0∞} {r : HField → RC}
    (hr : Measurable r) (hs : ∀ᵐ h ∂(w.unsigned K).law, cod K w z h ∈ ES w z → ∃ σ, Stop K w z t (r h) h σ) :
    AEMeasurable (recF K w z r) (w.unsigned K).law := by
  have hfst := aem_initial (w := w) hK hz .left
  have hE := null_ES hK hz hF
  have e1 : ∀ᵐ h ∂(w.unsigned K).law, (inp K w z h).first = (crv w z (cod K w z h, r h)).1 := hF.mono fun h f => by
    unfold crv; rw [f.dec]; rfl
  have h1 : AEMeasurable (fun h => (crv w z (cod K w z h, r h)).1) (w.unsigned K).law := hfst.congr e1
  refine ((mea_cod hK hz).prodMk hr).aemeasurable.prodMk (h1.prodMk (f := fun h => (crv w z (cod K w z h, r h)).1) (g := fun h => (crv w z (cod K w z h, r h)).2) ?_)
  have h2 : AEMeasurable (fun h => (N42_1Fin.decR (r h)).1.path.map (lS z (cod K w z h)).chart) ((w.unsigned K).law.restrict {h | cod K w z h ∈ ES w z}) := by
    have hb : ∀ᵐ h ∂(w.unsigned K).law.restrict {h | cod K w z h ∈ ES w z}, Facts K w z h ∧ cod K w z h ∈ ES w z ∧ ∃ σ, Stop K w z t (r h) h σ := by
      filter_upwards [ae_restrict_of_ae hF, ae_restrict_mem₀ hE, ae_restrict_of_ae hs] with h a b c using ⟨a, b, c b⟩
    obtain ⟨L, hL, hag⟩ := exists_nice (a := fun h => inp K w z h) (l := fun h => (inp K w z h).slit) (z₀ := z) (fun _ => rfl)
      (hfst.mono_measure Measure.restrict_le_self) (hb.mono fun h hh => ⟨hh.1.arc hh.2.1, (hh.1.sec hh.2.1).valid⟩)
    have hpm : Measurable fun h => Curve.ofRaw (PathMeasurable.raw (N42_1Fin.decR (r h)).1) :=
      PathMeasurable.measurable_path'.comp (measurable_fst.comp (N42_1Fin.measurable_decR.comp hr))
    have hpe : ∀ᵐ h ∂(w.unsigned K).law.restrict {h | cod K w z h ∈ ES w z}, (N42_1Fin.decR (r h)).1.path = Curve.ofRaw (PathMeasurable.raw (N42_1Fin.decR (r h)).1) := by
      filter_upwards [hb] with h hh
      obtain ⟨-, -, σ', s⟩ := hh
      rw [s.cut]
      exact PathMeasurable.path_eq_raw (PathLimitMeas.stopped_good s.reg.cont σ')
    have h3 := aem_chart (l := fun h => (inp K w z h).slit) hL hag (hb.mono fun h hh => (hh.1.sec hh.2.1).valid.1.2)
      (c := fun h => (N42_1Fin.decR (r h)).1.path) ⟨_, hpm, hpe⟩ (by
        filter_upwards [hb] with h hh
        obtain ⟨f, hE, σ', s⟩ := hh
        obtain ⟨Φ, τ, P, hf⟩ := pln_of_valid (f.arc hE) (f.sec hE).valid
        obtain ⟨S, hS⟩ := s.reach
        rw [f.slit] at hS
        rw [s.cut, Joi.path_eq s.reg.cont, N19_2.trace_ofRaw]
        rintro _ ⟨u, rfl⟩
        have hx : ((σ' : ℝ) * u).toNNReal ≤ σ' := Real.toNNReal_le_iff_le_coe.2 (mul_le_of_le_one_right σ'.coe_nonneg u.2.2)
        exact N9_4Fin.mem_shut.2 ((Joi.val P (f.arc hE) hS ⟨bot_le, hx.trans s.le_hit⟩).mem P fun e => by rw [e]; exact hS.zero).1)
    refine h3.congr (hb.mono fun h hh => ?_)
    show _ = (N42_1Fin.decR (r h)).1.path.map (lS z (cod K w z h)).chart
    rw [hh.1.slit]
  rw [← Measure.restrict_univ (μ := (w.unsigned K).law), ← union_compl_self {h | cod K w z h ∈ ES w z}, aemeasurable_union_iff]
  refine ⟨h2.congr ?_, (h1.mono_measure Measure.restrict_le_self).congr ?_⟩
  · filter_upwards [ae_restrict_mem₀ hE] with h hh using (ite_eq_left hh).symm
  · filter_upwards [ae_restrict_mem₀ hE.compl] with h hh using (ite_eq_right hh).symm

end IGBlueprint.Lib.N43_5Fin

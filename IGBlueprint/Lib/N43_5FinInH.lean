import IGBlueprint.Lib.N43_5FinInG
import IGBlueprint.Lib.N43_5FinOddP
import IGBlueprint.Lib.N43_5FinGro

/-!
# Node 43.5: the kernel after a wrong landing

`second_kernel`: the field given the ray and the second stage of the positive colour has a free kernel off the two arcs; its mean
inherits the boundary values on the real line and, after a wrong landing, it is a Poisson word in every component.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N43_5Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N43_3Fin
open IGBlueprint.Lib.N43_2Fin (R25.Repaired25_6)
open IGBlueprint.Lib.N42_1Fin (RC)

variable {K : ℝ} {w : Word} {z : ℂ}

/-! ### The trivial record -/

theorem gff_unsigned : GFF (w.unsigned K).law id (w.unsigned K).mean :=
  N25_2.gff_gffLaw N4_1.hWin_adm' (N37_3Cy.locInt_harmH (mean_unsigned K w).1)

/-- The kernel of the trivial record. -/
theorem kern_triv {P : Measure HField} [IsProbabilityMeasure P] {m : ℂ → ℝ} (hm : Mean m)
    (hc : ∀ φ : HTest, ∫ h : HField, cis (h φ) ∂P = charGaussian (∫ z, m z * φ z) (greenCov H φ φ)) :
    Kern P (fun _ : HField => ()) (fun _ => (∅ : Set ℂ)) fun _ => regular hWin m := by
  have hs : observed (fun _ : HField => ()) = (⊥ : MeasurableSpace HField) := MeasurableSpace.comap_const ()
  have hH : H \ (∅ : Set ℂ) = H := sdiff_empty
  refine ⟨aemeasurable_const, fun O _ _ => by simp, ae_of_all _ fun _ => hH.symm ▸ QuantumZipper.isOpen_H, ⟨aemeasurable_const, fun B _ => ?_, fun φ => ?_⟩,
    ae_of_all _ fun _ => hH.symm ▸ harmonicDist_regular hm⟩
  · by_cases h : regular hWin m ∈ B
    · refine ⟨univ, MeasurableSet.univ, ae_of_all _ fun _ => ?_⟩
      simp [h]
    · refine ⟨∅, @MeasurableSet.empty _ (_), ae_of_all _ fun _ => ?_⟩
      simp [h]
  · refine (N42_1Fin.condExp_readSigma measurable_const (N42_1Fin.integrable_cis
      (LQGMetric.measurable_distOn_apply φ).aestronglyMeasurable)).trans ?_
    rw [hs, condExp_bot]
    refine ae_of_all _ fun _ => ?_
    show ∫ h : HField, cis (h φ) ∂P = _
    rw [hc φ]
    show _ = charGaussian (regular hWin m φ) (greenCov (H \ (∅ : Set ℂ)) φ φ)
    rw [hH, N25_2.regular_apply (N37_3Cy.locInt_harmH hm.1)]

/-! ### The removed set is connected to the outside -/

theorem conn_rem {h : HField} {t : ℝ≥0∞} {ρ : RC} (f : Facts K w z h) (hr : (inp K w z h).first.finish ∉ half) (hs : cod K w z h ∈ ES w z → ∃ σ, Stop K w z t ρ h σ) :
    IsConnected (pt '' (H \ remP w z (cod K w z h, ρ)))ᶜ := by
  have e1 : (crv w z (cod K w z h, ρ)).1 = (inp K w z h).first := by unfold crv; rw [f.dec]; rfl
  set c₁ := (inp K w z h).first with hc₁
  set c₂ := (crv w z (cod K w z h, ρ)).2 with hc₂
  have hmem : c₁.finish ∈ c₂.trace := by
    by_cases hE : cod K w z h ∈ ES w z
    · obtain ⟨σ, s⟩ := hs hE
      have hl := (f.sec hE).valid
      obtain ⟨Φ, τ, P, hf⟩ := pln_of_valid (f.arc hE) hl
      obtain ⟨S, hS⟩ := s.reach
      rw [f.slit] at hS
      have e2 : c₂ = (RootData.stopped (stS K w z h) σ).path.map (inp K w z h).slit.chart := by
        have e0 : c₂ = (N42_1Fin.decR ρ).1.path.map (lS z (cod K w z h)).chart := ite_eq_left hE
        rw [e0, s.cut, f.slit]
      have htr2 : (RootData.stopped (stS K w z h) σ).path.trace ⊆ closure half := by
        rw [Joi.path_eq s.reg.cont, N19_2.trace_ofRaw]
        rintro _ ⟨u, rfl⟩
        have hx : ((σ : ℝ) * u).toNNReal ≤ σ := Real.toNNReal_le_iff_le_coe.2 (mul_le_of_le_one_right σ.coe_nonneg u.2.2)
        exact N9_4Fin.mem_shut.2 ((Joi.val P (f.arc hE) hS ⟨bot_le, hx.trans s.le_hit⟩).mem P fun e => by rw [e]; exact hS.zero).1
      have h1 := (N43_4Fin.map_ends htr2 (N43_4Fin.chart_cont hl)).1
      have h2 : (RootData.stopped (stS K w z h) σ).path.start = pt 0 := by
        rw [Joi.path_eq s.reg.cont, N4_3Rep.start_ofRaw]
        show pt ((stS K w z h).η ((σ : ℝ) * (0 : ℝ)).toNNReal) = _
        rw [mul_zero, Real.toNNReal_zero, hS.zero]
      have h3 : (inp K w z h).slit.chart (pt 0) = c₁.finish := by
        have h0 := Joi.val P (f.arc hE) hS (s := 0) ⟨le_rfl, bot_le⟩
        rw [hS.zero] at h0
        have hm := h0.mem P fun _ => rfl
        rw [Joi.chart_pt hf hm.1 hm.2, (f.arc hE).finish]
        rcases h0 with ⟨-, h4⟩ | ⟨h4, -⟩ | ⟨x, r, h4, -⟩
        · rw [h4]; rfl
        · exact absurd h4 (lt_irrefl _)
        · exact absurd h4 (lt_irrefl _)
      rw [h2, h3, ← e2] at h1
      rw [← h1]
      exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    · have e2 : c₂ = c₁ := (ite_eq_right hE : c₂ = _).trans e1
      rw [e2]
      exact ⟨1, right_mem_Icc.2 zero_le_one, rfl⟩
  have e : (pt '' (H \ remP w z (cod K w z h, ρ)))ᶜ = (pt '' off c₁)ᶜ ∪ c₂.trace := by
    have e3 : H \ remP w z (cod K w z h, ρ) = off c₁ \ c₂.finiteTrace := by
      show H \ (_ ∪ _) = (H \ _) \ _
      rw [sdiff_sdiff, ← e1]
    rw [e3]
    ext p
    induction p using OnePoint.rec with
    | infty =>
      have h1 : ∀ A : Set ℂ, (OnePoint.infty : Sph) ∉ pt '' A := by rintro A ⟨x, -, hx⟩; exact OnePoint.coe_ne_infty _ hx
      simp [h1]
    | coe x =>
      have h1 : ∀ A : Set ℂ, (x : Sph) ∈ pt '' A ↔ x ∈ A := fun A => OnePoint.coe_injective.mem_set_image
      have h3 : x ∈ c₂.finiteTrace ↔ (x : Sph) ∈ c₂.trace := Iff.rfl
      rw [mem_compl_iff, mem_union, mem_compl_iff, h1, h1, ← h3, Set.mem_sdiff]
      tauto
  rw [e]
  refine (connected_off hr).union ⟨c₁.finish, ?_, hmem⟩ ?_
  · rintro ⟨x, hx, he⟩
    exact hr ⟨x, hx.1, he⟩
  · rw [N19_2.trace_eq_range]; exact isConnected_range c₂.rep.continuous

theorem run_finish {γ : Ray} {c : Curve} {x : ℝ} (h : Rst.Run z γ c x) : c.finish = realPt x := by
  obtain ⟨φ, E, hw, -, h2, -⟩ := h.walk
  rw [h2, N4_3Rep.finish_ofRaw]
  show whl z _ _ φ 1 = _
  rw [whl_one]

theorem real_half (x : ℝ) : realPt x ∉ half := by
  rintro ⟨y, hy, e⟩
  have : y = (x : ℂ) := OnePoint.coe_injective e
  rw [this] at hy
  exact lt_irrefl (0 : ℝ) (by simpa using (show 0 < ((x : ℝ) : ℂ).im from hy))

/-- The trace of the second arc. -/
theorem trace_crv {h : HField} {t : ℝ≥0∞} {ρ : RC} {σ : ℝ≥0} (f : Facts K w z h) (hE : cod K w z h ∈ ES w z) (s : Stop K w z t ρ h σ) :
    (crv w z (cod K w z h, ρ)).2.trace = (inp K w z h).slit.chart '' ((fun x => pt ((stS K w z h).η x)) '' Icc 0 σ) := by
  have hl := (f.sec hE).valid
  obtain ⟨Φ, τ, P, hf⟩ := pln_of_valid (f.arc hE) hl
  obtain ⟨S, hS⟩ := s.reach
  rw [f.slit] at hS
  have e0 : (crv w z (cod K w z h, ρ)).2 = (N42_1Fin.decR ρ).1.path.map (lS z (cod K w z h)).chart := ite_eq_left hE
  have hm : ∀ u : unitInterval, ((σ : ℝ) * u).toNNReal ≤ σ := fun u => Real.toNNReal_le_iff_le_coe.2 (mul_le_of_le_one_right σ.coe_nonneg u.2.2)
  have htr2 : (RootData.stopped (stS K w z h) σ).path.trace ⊆ closure half := by
    rw [Joi.path_eq s.reg.cont, N19_2.trace_ofRaw]
    rintro _ ⟨u, rfl⟩
    exact N9_4Fin.mem_shut.2 ((Joi.val P (f.arc hE) hS ⟨bot_le, (hm u).trans s.le_hit⟩).mem P fun e => by rw [e]; exact hS.zero).1
  have h1 : ((RootData.stopped (stS K w z h) σ).path.map (inp K w z h).slit.chart).trace = (inp K w z h).slit.chart '' (RootData.stopped (stS K w z h) σ).path.trace := by
    rw [N17_2Chart.map_eq isClosed_closure.isCompact htr2 (N43_4Fin.chart_cont hl), N19_2.trace_ofRaw, N19_2.trace_eq_range]
    ext p; constructor
    · rintro ⟨u, rfl⟩; exact ⟨_, ⟨u, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨u, rfl⟩, rfl⟩; exact ⟨u, rfl⟩
  rw [e0, s.cut, f.slit, h1]
  congr 1
  rw [Joi.path_eq s.reg.cont, N19_2.trace_ofRaw]
  ext p
  constructor
  · rintro ⟨u, rfl⟩; exact ⟨_, ⟨bot_le, hm u⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    rcases (bot_le : (0 : ℝ≥0) ≤ σ).eq_or_lt with h0 | h0
    · refine ⟨0, ?_⟩
      show pt ((stS K w z h).η ((σ : ℝ) * (0 : ℝ)).toNNReal) = _
      rw [mul_zero, Real.toNNReal_zero, show x = 0 from le_antisymm (hx.2.trans h0.symm.le) bot_le]
    · have h0' : (0 : ℝ) < σ := h0
      refine ⟨⟨x / σ, div_nonneg x.coe_nonneg h0'.le, (div_le_one h0').2 (NNReal.coe_le_coe.2 hx.2)⟩, ?_⟩
      show pt ((stS K w z h).η ((σ : ℝ) * (x / σ : ℝ)).toNNReal) = _
      rw [mul_div_cancel₀ _ h0'.ne', Real.toNNReal_coe]

/-- **The kernel given the second stage.** -/
theorem second_kernel (h25 : R25.Repaired25_6) (h27 : type_of% @IGBlueprint.n27_6) (hK : 8 ≤ K) (hw : w.twoEnded K) (hz : z ∈ H) :
    ∃ r M, RecAt K w z ⊤ r M ∧ ∀ᵐ h ∂(w.unsigned K).law, inheritsOn H (H \ remP w z (cod K w z h, r h)) (regular hWin (w.unsigned K).mean) (M h) ∧
      (cod K w z h ∈ ES w z → poissonPieces (dual K) (H \ remP w z (cod K w z h, r h)) (M h)) := by
  have hF := ae_facts h25 h27 hK hw hz
  have hm := mean_unsigned K w
  have hfd := gff_unsigned (K := K) (w := w)
  obtain ⟨r, M, R⟩ := exists_recAt h25 h27 hK hw hz ⊤
  have hP := R.prob
  refine ⟨r, M, R, ?_⟩
  choose rq Mq Rq using fun q : ℚ => exists_recAt h25 h27 hK hw hz (ENNReal.ofReal q)
  have hfin : ∀ᵐ h ∂(w.unsigned K).law, (inp K w z h).first.finish ∉ half := by
    filter_upwards [hF] with h f
    rw [run_finish f.run]; exact real_half _
  have hodd : ∀ q : ℚ, ∀ᵐ h ∂(w.unsigned K).law, inheritsOn (H \ remS (recF K w z (rq q) h)) (H \ remS (recF K w z r h)) (Mq q h) (M h) := fun q => by
    refine oddStep _ _ _ _ _ _ _ _ hm hfd (Rq q).kern R.kern (sig_le (Rq q) R) ?_
    filter_upwards [hF, hfin, (Rq q).stop, R.stop] with h f h1 h2 h3
    refine ⟨?_, conn_rem f h1 h2⟩
    refine union_subset_union (Subset.refl (crv w z (cod K w z h, r h)).1.finiteTrace) ?_
    show (crv w z (cod K w z h, rq q h)).2.finiteTrace ⊆ (crv w z (cod K w z h, r h)).2.finiteTrace
    by_cases hE : cod K w z h ∈ ES w z
    · obtain ⟨σ, s⟩ := h2 hE
      obtain ⟨σ', s'⟩ := h3 hE
      have hle : σ ≤ σ' := ENNReal.coe_le_coe.1 (by rw [s.time, s'.time, min_eq_right le_top]; exact min_le_right _ _)
      have h4 : (crv w z (cod K w z h, rq q h)).2.trace ⊆ (crv w z (cod K w z h, r h)).2.trace := by
        rw [trace_crv f hE s, trace_crv f hE s']
        exact image_mono (image_mono (Icc_subset_Icc_right hle))
      exact fun x hx => h4 hx
    · rw [show (crv w z (cod K w z h, rq q h)).2 = _ from ite_eq_right hE, show (crv w z (cod K w z h, r h)).2 = _ from ite_eq_right hE]
  have hreal := oddStep _ _ _ _ _ _ _ _ hm hfd (kern_triv hm fun φ => by
      have h1 := N42_1Fin.char_gff (N37_3Cy.locInt_harmH hm.1) φ 1
      simp only [one_mul, one_pow] at h1
      exact h1) R.kern (by
        rw [R.sig]
        exact (N30_2Ker.readSigma_mono (f := fun _ => ()) measurable_const (ae_of_all _ fun _ => rfl))) (ae_of_all _ fun h => ⟨empty_subset _, by
        rw [sdiff_empty]; show IsConnected halfᶜ; exact N15_3Acc.isConnected_compl_half⟩)
  filter_upwards [hF, R.stop, R.kern.harm, growStep _ _ _ _ _ hm hfd R.kern, hreal, ae_all_iff.2 hodd, ae_all_iff.2 fun q => (Rq q).stop,
    ae_all_iff.2 fun q => (Rq q).kern.harm, ae_all_iff.2 fun q => (Rq q).word] with h f a1 a2 a3 a4 a5 a6 a7 a8
  refine ⟨by rw [sdiff_empty] at a4; exact a4, fun hE => ?_⟩
  obtain ⟨σ, s⟩ := a1 hE
  refine pieces_of f hE s a2 a3 fun q => ?_
  obtain ⟨σq, sq⟩ := a6 q hE
  refine ⟨rq q h, σq, Mq q h, sq, a7 q, a5 q, ?_⟩
  have h9 := a8 q hE
  have h10 : cutF (dual K) (cod K w z) (US z) (mS K z) (vS K w z) (TS z (ENNReal.ofReal q)) h = σq := sq.life
  unfold wordF at h9
  rw [h10] at h9
  exact h9

end IGBlueprint.Lib.N43_5Fin

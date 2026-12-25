import IGBlueprint.Lib.PrintedP4UMFWhole
import IGBlueprint.Lib.PrintedP4UMFValues
import IGBlueprint.Lib.PrintedP4UnionFullThm
import IGBlueprint.Lib.P4R1DKnown

/-!
# The mean off the traces, with whole lines, is known to the record on a standard Borel space

Proof of `UnionMeanFull` on a standard Borel space, from the statement on the one-sided ends of the
components of the complement of stopped and whole lines (`OneSidedEndsFull`), which is a hypothesis
here.
-/

set_option autoImplicit false
-- the hypotheses keep the names they have in the theorems
set_option linter.unusedVariables false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric InnerProductSpace
open scoped Classical NNReal ENNReal Real
open IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N27_3Fin
open IGBlueprint.Lib.N62_8Fin

namespace IGBlueprint.PrintedIV

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.P4R1D QuantumZipper

/-- `UnionMeanFull` on a standard Borel space. -/
def UnionMeanFullStd : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] {p q N : ℕ} (P : Measure Ω)
    [IsProbabilityMeasure P]
    (k : ℝ), flowing k → ∀ (b : Steps), b.valid →
  ∀ (h : Ω → HField), InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes →
    HasLawOn P h b.law →
  ∀ (x φ : Fin p → ℝ) (z : Fin q → ℂ) (θ : Fin q → ℝ)
    (η : Fin p → Ω → ℝ≥0 → ℂ) (ζ : Fin p → Ω → ℝ≥0∞) (γ : Fin q → Ω → Ray),
    (∀ i, InteractingSLE.IsFlowLine k b.value b.changes (x i) (φ i) P h (η i) (ζ i)) →
    (∀ i, RaySample (.proper hWin b.mean) (.flow k 0 0) P (z i) (θ i) h (γ i)) →
  ∀ (ξ : Fin N → Fin p ⊕ Fin q) (σ : Fin N → Ω → ℝ≥0∞) (ρ : Fin N → Ω → ℝ) (w : Fin N → Bool),
    (∀ j, AEMeasurable (σ j) P) → (∀ j, AEMeasurable (ρ j) P) →
    (∀ j i, ξ j = .inl i → ∀ᵐ ω ∂P, σ j ω ≤ ζ i ω) →
    (∀ j i, ξ j = .inl i → ∀ t : ℝ≥0∞, Known P
      (observed (fun ω => ((fun l : {l : Fin N // l < j} => fullRec η ζ z γ k θ ξ σ ρ w l.1 ω),
        linePast (η i) (ζ i) t ω))) {ω | σ j ω ≤ t}) →
    (∀ j i, ξ j = .inr i → w j = false → ∀ t : ℝ, Known P
      (observed (fun ω => ((fun l : {l : Fin N // l < j} => fullRec η ζ z γ k θ ξ σ ρ w l.1 ω),
        rayPast (z i) (γ i) k (θ i) t ω))) {ω | ρ j ω ≤ t}) →
  ∀ (M : Ω → HField), AEMeasurable M P →
    (∀ᵐ ω ∂P, HarmonicDist (M ω) (fullRest η z γ k θ ξ σ ρ w ω)) →
    GreenGiven P
      (readSigma P (fun ω => (fun j => fullRec η ζ z γ k θ ξ σ ρ w j ω, M ω))) h M
      (fullRest η z γ k θ ξ σ ρ w) →
    BoundaryNarrow x φ →
    ∀ χ : HTest, ∃ F : StopRecord N → ℝ, Measurable F ∧
      ∀ᵐ ω ∂P, M ω χ = F (fun j => fullRec η ζ z γ k θ ξ σ ρ w j ω)

/-- The trace of a stopped line is closed and needs no limit points. -/
theorem umfLine_closed {η : ℝ≥0 → ℂ} {ζ s : ℝ≥0∞} (hs : s ≤ ζ)
    (hc : ContinuousOn η {t : ℝ≥0 | (t : ℝ≥0∞) ≤ ζ}) (hr : ζ ≠ 0 → N5_2.Regular η ζ) :
    IsClosed (η '' {t : ℝ≥0 | (t : ℝ≥0∞) ≤ s}) := by
  have hcs : ContinuousOn η {t : ℝ≥0 | (t : ℝ≥0∞) ≤ s} := hc.mono fun t ht => le_trans ht hs
  rcases eq_or_ne s ⊤ with h | h
  swap
  · have e : {t : ℝ≥0 | (t : ℝ≥0∞) ≤ s} = Iic s.toNNReal := by
      ext t
      conv_lhs => rw [← ENNReal.coe_toNNReal h]
      exact ENNReal.coe_le_coe
    rw [e] at hcs ⊢
    have : Icc 0 s.toNNReal = Iic s.toNNReal := by
      ext t
      simp
    rw [← this] at hcs ⊢
    exact (isCompact_Icc.image_of_continuousOn hcs).isClosed
  have hz : ζ = ⊤ := top_le_iff.1 (h ▸ hs)
  have e : {t : ℝ≥0 | (t : ℝ≥0∞) ≤ s} = univ := eq_univ_of_forall fun t => show (t : ℝ≥0∞) ≤ s from h ▸ le_top
  rw [e] at hcs ⊢
  have hcont : Continuous η := continuousOn_univ.1 hcs
  have htr := (hr (hz ▸ ENNReal.top_ne_zero)).2 hz
  refine isClosed_of_closure_subset fun v hv => ?_
  have hK : IsCompact (closedBall v 1) := isCompact_closedBall v 1
  have h1 : ∀ᶠ t in atTop, η t ∉ closedBall v 1 := by
    have h2 : (pt '' closedBall v 1)ᶜ ∈ 𝓝 pole :=
      (OnePoint.isOpen_compl_image_coe.2 ⟨hK.isClosed, hK⟩).mem_nhds (by
        rintro ⟨y, -, hy⟩
        exact OnePoint.coe_ne_infty y hy)
    filter_upwards [htr h2] with t ht hmem
    exact ht ⟨η t, hmem, rfl⟩
  obtain ⟨T, hT⟩ := eventually_atTop.1 h1
  have hcpt : IsClosed (η '' Icc 0 T) := (isCompact_Icc.image hcont).isClosed
  refine image_mono (subset_univ (Icc 0 T)) (hcpt.closure_subset ?_)
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨y, ⟨t, -, rfl⟩, hy⟩ := Metric.mem_closure_iff.1 hv (min ε 1) (lt_min hε one_pos)
  refine ⟨η t, ⟨t, ⟨zero_le, ?_⟩, rfl⟩, hy.trans_le (min_le_left _ _)⟩
  by_contra htT
  refine hT t (le_of_lt (not_le.1 htT)) (mem_closedBall'.2 ?_)
  exact (hy.trans_le (min_le_right _ _)).le

/-- A stopped line is joined to the real line inside its trace. -/
theorem umfLine_joined {η : ℝ≥0 → ℂ} {ζ s : ℝ≥0∞} (hs : s ≤ ζ)
    (hc : ContinuousOn η {t : ℝ≥0 | (t : ℝ≥0∞) ≤ ζ}) (hr : ζ ≠ 0 → N5_2.Regular η ζ) :
    ∃ E : Set ℝ, E.Countable ∧ ∀ x0 ∉ E,
      (∃ y : ℝ, (y : ℂ) ∈ closure (η '' {t : ℝ≥0 | (t : ℝ≥0∞) ≤ s})) →
      ∀ v ∈ closure (η '' {t : ℝ≥0 | (t : ℝ≥0∞) ≤ s}), v ≠ (x0 : ℂ) →
        ∃ T ⊆ closure (η '' {t : ℝ≥0 | (t : ℝ≥0∞) ≤ s}) \ {(x0 : ℂ)},
          IsPreconnected T ∧ v ∈ T ∧ ∃ y : ℝ, (y : ℂ) ∈ T := by
  have hcl := umfLine_closed hs hc hr
  rw [hcl.closure_eq]
  set J : Set ℝ := {u : ℝ | 0 ≤ u ∧ (u.toNNReal : ℝ≥0∞) ≤ s} with hJ
  have hJo : J.OrdConnected := ⟨fun a ha c hc u hu => ⟨ha.1.trans hu.1,
    le_trans (ENNReal.coe_le_coe.2 (Real.toNNReal_le_toNNReal hu.2)) hc.2⟩⟩
  have himg : (fun u : ℝ => η u.toNNReal) '' J = η '' {t : ℝ≥0 | (t : ℝ≥0∞) ≤ s} := by
    apply Subset.antisymm
    · rintro _ ⟨u, hu, rfl⟩
      exact ⟨u.toNNReal, hu.2, rfl⟩
    · rintro _ ⟨t, ht, rfl⟩
      exact ⟨t, ⟨t.2, by rwa [Real.toNNReal_coe]⟩, by simp only [Real.toNNReal_coe]⟩
  have hPc : ContinuousOn (fun u : ℝ => η u.toNNReal) J :=
    hc.comp continuous_real_toNNReal.continuousOn fun u hu => le_trans hu.2 hs
  have hempty : (η '' {t : ℝ≥0 | (t : ℝ≥0∞) ≤ s}) \ ((fun u : ℝ => η u.toNNReal) '' J) = ∅ := by
    rw [himg, sdiff_self]
  refine joined_of_path (S := η '' {t : ℝ≥0 | (t : ℝ≥0∞) ≤ s}) hJo hPc himg.subset
    (himg.symm.subset.trans subset_closure) (hempty ▸ countable_empty) fun v hv => ?_
  rw [hempty] at hv
  exact hv.elim

/-- A whole line has no more dimension than its stopped pieces. -/
theorem umfRay_dim {P : ℝ → ℂ} {I : Set ℝ} {z : ℂ} {d : ℝ≥0∞} (hI : IsOpen I) (hd : IsLowerSet I)
    (hP : ContinuousOn P I) (hb : ∀ s ∈ I, ‖P s - z‖ ≤ 4 * Real.exp s)
    (hland : (∃ w : ℝ, Tendsto P (late I) (𝓝 (w : ℂ))) ∨ Tendsto P (late I) (Bornology.cobounded ℂ))
    (h : ∀ τ : ℝ, dimH (closure (P '' (I ∩ Iic τ)) ∩ QuantumZipper.H) ≤ d) :
    dimH (closure (P '' I) ∩ QuantumZipper.H) ≤ d := by
  have hsub : closure (P '' I) ∩ QuantumZipper.H ⊆
      (⋃ n : ℕ, closure (P '' (I ∩ Iic (n : ℝ))) ∩ QuantumZipper.H) ∪ {z} := by
    rintro v ⟨hv, hvH⟩
    have h1 := umfRay_closure (T := univ) hI hd hP hb isClosed_univ hland
    rw [inter_univ] at h1
    rcases h1 hv with (⟨u, hu, rfl⟩ | h2) | h2
    · obtain ⟨n, hn⟩ := exists_nat_ge u
      exact Or.inl (mem_iUnion.2 ⟨n, subset_closure ⟨u, ⟨hu, hn⟩, rfl⟩, hvH⟩)
    · exact Or.inr h2
    · exact absurd h2.1 (ne_of_gt hvH)
  refine (dimH_mono hsub).trans ?_
  rw [dimH_union, dimH_singleton, dimH_iUnion]
  exact sup_le (iSup_le fun n => h n) zero_le

/-- **The mean off stopped and whole lines is known to the record, on a standard Borel space.** -/
theorem union_mean_full_std_of (hCol : OneSidedEndsFull) : UnionMeanFullStd := by
  intro Ω _ _ p q N P _ k hk b hb h hh hlaw x φ z θ η ζ γ hη hγ ξ σ ρ w hσ hρ hσζ hb1 hb2 M hM
    hharm hgreen hnar χ
  have hk0 : 0 < k := hk.1
  have hk4 : k < 4 := hk.2
  set R : Ω → StopRecord N := fun ω j => fullRec η ζ z γ k θ ξ σ ρ w j ω with hRd
  have hrec : AEMeasurable R P :=
    (unionLawFull_holds P k hk b hb h hh hlaw x φ z θ η ζ γ hη hγ ξ σ ρ w hσ hρ hσζ hb1 hb2).1
  have hGm : readSigma P (fun ω => (R ω, M ω)) ≤ ‹MeasurableSpace Ω› :=
    MeasurableSpace.generateFrom_le fun _ hA => hA.1
  have hG : readSigma P R ≤ readSigma P (fun ω => (R ω, M ω)) := by
    refine MeasurableSpace.generateFrom_mono ?_
    rintro A ⟨hA, B, ⟨S, hS, rfl⟩, hAB⟩
    exact ⟨hA, (fun ω => (R ω, M ω)) ⁻¹' (Prod.fst ⁻¹' S), ⟨_, measurable_fst hS, rfl⟩, hAB⟩
  have hvals := union_values_full (readSigma P (fun ω => (R ω, M ω))) P hGm k hk b hb h hh hlaw x φ
    z θ η ζ γ hη hγ (fun i ω => completedTrace (η i ω) (ζ i ω))
    (fun i => N6_3Line.aemeasurable_completed hk0 (hη i)) (fun _ => ae_of_all _ fun _ => rfl)
    ξ σ ρ w hσζ hrec hG M hharm hgreen
  set S : Fin N → Ω → Set ℂ := fun j ω => fullSeen η z γ k θ ξ σ ρ w j ω with hSd
  have hrest : ∀ ω, fullRest η z γ k θ ξ σ ρ w ω = H \ ⋃ j, S j ω := fun _ => rfl
  have hSL : ∀ j i ω₁, ξ j = .inl i →
      S j ω₁ = closure (η i ω₁ '' {t : ℝ≥0 | (t : ℝ≥0∞) ≤ σ j ω₁}) := fun j i ω₁ hji => by
    simp only [hSd, fullSeen, hji, Sum.elim_inl]
    rfl
  have hSR : ∀ j i ω₁, ξ j = .inr i →
      S j ω₁ = closure ((Passage.ray hWin (z i) (γ i ω₁) k (θ i)).pos ''
        (if w j then (Passage.ray hWin (z i) (γ i ω₁) k (θ i)).I
          else (Passage.ray hWin (z i) (γ i ω₁) k (θ i)).I ∩ Iic (ρ j ω₁))) := fun j i ω₁ hji => by
    simp only [hSd, fullSeen, hji, Sum.elim_inr]
    split_ifs <;> rfl
  have hcl : ∀ j ω, IsClosed (S j ω) := fun j ω => by
    cases hji : ξ j with
    | inl i => rw [hSL j i ω hji]; exact isClosed_closure
    | inr i => rw [hSR j i ω hji]; exact isClosed_closure
  have hHo : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
  have hV : ∀ᵐ ω ∂P, IsOpen (fullRest η z γ k θ ξ σ ρ w ω) ∧
      fullRest η z γ k θ ξ σ ρ w ω ⊆ H :=
    ae_of_all _ fun ω => ⟨hHo.sdiff (isClosed_iUnion_of_finite fun j => hcl j ω), sdiff_subset⟩
  have hgr := ae_log_growth hb hlaw hGm hgreen hV
  have hneg := ae_negSob_mean hb hlaw hGm hgreen hV
  -- the stops of the boundary lines and of the interior lines, numbered
  let eL : Fin (Fintype.card {j : Fin N // (ξ j).isLeft}) ≃ {j : Fin N // (ξ j).isLeft} :=
    (Fintype.equivFin _).symm
  let eR : Fin (Fintype.card {j : Fin N // (ξ j).isRight}) ≃ {j : Fin N // (ξ j).isRight} :=
    (Fintype.equivFin _).symm
  let lo := fun a => (ξ (eL a).1).getLeft (eL a).2
  let ro := fun a => (ξ (eR a).1).getRight (eR a).2
  have hlo : ∀ a, ξ (eL a).1 = .inl (lo a) := fun a => (Sum.inl_getLeft _ _).symm
  have hro : ∀ a, ξ (eR a).1 = .inr (ro a) := fun a => (Sum.inr_getRight _ _).symm
  have hcol := hCol P k hk b hb h hh hlaw (fun a => x (lo a)) (fun a => φ (lo a))
    (fun a a' => hnar (lo a) (lo a')) (fun a => z (ro a)) (fun a => θ (ro a))
    (fun a => η (lo a)) (fun a => ζ (lo a)) (fun a => γ (ro a)) (fun a => hη (lo a))
    (fun a => hγ (ro a))
  have hfine : ∀ᵐ ω ∂P, ∀ i, Fine (around hWin (z i)) (γ i ω) := ae_all_iff.2 fun i =>
    N28_2Fin.ae_fine N22_1Fin.n22_1_of N23_1Fin.n23_1 (N26_1Fin.flow_good k hk)
      (show (Seed.flow k 0 0).q < 4 from hk.2) (N43_1Fin.half_fits hb) (hγ i)
  have hzH : ∀ i, z i ∈ H := fun i => N4_1.points_hWin ▸ (hγ i).1
  have hland := ae_all_iff.2 fun i =>
    OneSidedLife.ae_landing k hk b hb h hlaw (z i) (hzH i) (θ i) (γ i) (hγ i)
  have hline := ae_all_iff.2 fun i => ae_line_facts hk (hη i)
  have hdl := ae_all_iff.2 fun i => ae_line_dim hk0 (by linarith : k < 8) (hη i)
  have hdr := ae_all_iff.2 fun i => ae_ray_dim hk hb (hγ i)
  have hle : ∀ᵐ ω ∂P, ∀ j i, ξ j = .inl i → σ j ω ≤ ζ i ω :=
    ae_all_iff.2 fun j => ae_all_iff.2 fun i => by
      by_cases h : ξ j = .inl i
      · filter_upwards [hσζ j i h] with ω h' _ using h'
      · exact ae_of_all _ fun _ h' => absurd h' h
  have hχ : AEMeasurable (fun ω => M ω χ) P :=
    ((measurable_pi_apply χ).comp (comap_measurable _)).comp_aemeasurable hM
  haveI h1 : StandardBorelSpace ((ℝ≥0∞ × ℝ≥0∞ × (ℚ≥0 → ℂ)) × (ℝ × (ℚ → ℂ)) × Bool) := by
    infer_instance
  haveI : StandardBorelSpace (Fin N → (ℝ≥0∞ × ℝ≥0∞ × (ℚ≥0 → ℂ)) × (ℝ × (ℚ → ℂ)) × Bool) :=
    @StandardBorelSpace.pi_countable (Fin N) _ _ _ (fun _ => h1)
  suffices key : ∃ F₀, Measurable F₀ ∧ ∀ᵐ ω ∂P, M ω χ = F₀ (flatRec (R ω)) by
    obtain ⟨F₀, hF₀, hFR⟩ := key
    exact ⟨fun r => F₀ (flatRec r), hF₀.comp measurable_flatRec, hFR⟩
  have hgood := hharm.and (hgr.and (hneg.and (hvals.and (hfine.and (hline.and (hdl.and
    (hdr.and (hle.and (hland.and hcol)))))))))
  refine factor_of_same (measurable_flatRec.comp_aemeasurable hrec) hχ hgood ?_
  rintro ω ω' ⟨h1, hgr1, hneg1, hval1, hf1, hl1, hdl1, hdr1, hle1, hld1, hcol1⟩
    ⟨h1', hgr2, hneg2, hval2, hf2, hl2, hdl2, hdr2, hle2, -, -⟩ hflat
  obtain ⟨v, hv, hr⟩ := h1
  obtain ⟨v', hv', hr'⟩ := h1'
  obtain ⟨C, hC⟩ := hgr1
  obtain ⟨C', hC'⟩ := hgr2
  have hgv := Exists.intro (p := fun D : ℝ => ∀ u ∈ fullRest η z γ k θ ξ σ ρ w ω,
    |v u| ≤ D * (1 + Real.log (1 + ‖u‖)
      + Real.log (1 + 1 / infDist u (fullRest η z γ k θ ξ σ ρ w ω)ᶜ))) C (hC v hv hr)
  have hgv' := Exists.intro (p := fun D : ℝ => ∀ u ∈ fullRest η z γ k θ ξ σ ρ w ω',
    |v' u| ≤ D * (1 + Real.log (1 + ‖u‖)
      + Real.log (1 + 1 / infDist u (fullRest η z γ k θ ξ σ ρ w ω')ᶜ))) C' (hC' v' hv' hr')
  have hj : ∀ j, fullRec η ζ z γ k θ ξ σ ρ w j ω = fullRec η ζ z γ k θ ξ σ ρ w j ω' :=
    fun j => congrFun (flatRec_injective hflat) j
  -- the stopped lines agree
  have hsameL : ∀ j i, ξ j = .inl i →
      σ j ω' = σ j ω ∧ EqOn (η i ω) (η i ω') {t : ℝ≥0 | (t : ℝ≥0∞) ≤ σ j ω} := by
    intro j i hji
    have h1 := hj j
    unfold fullRec at h1
    rw [hji] at h1
    simp only [Sum.elim_inl, Sum.inl.injEq, Prod.mk.injEq] at h1
    obtain ⟨hs, hp⟩ := h1
    rw [← hs] at hp
    refine ⟨hs.symm, ?_⟩
    have hs1 : σ j ω ≤ ζ i ω := hle1 j i hji
    have hs2 : σ j ω ≤ ζ i ω' := hs ▸ hle2 j i hji
    refine eqOn_of_linePast ((hl1 i).1.mono fun t ht => le_trans ht hs1)
      ((hl2 i).1.mono fun t ht => le_trans ht hs2) fun u => ?_
    have h2 := congrFun (congrArg Prod.snd hp) u
    simp only [linePast] at h2
    rwa [min_eq_left ((min_le_right _ _).trans hs1),
      min_eq_left ((min_le_right _ _).trans hs2)] at h2
  have hsameS : ∀ j i, ξ j = .inr i → w j = false → ρ j ω' = ρ j ω ∧
      AgreeBefore (Passage.ray hWin (z i) (γ i ω) k (θ i))
        (Passage.ray hWin (z i) (γ i ω') k (θ i)) (ρ j ω) := by
    intro j i hji hw
    have h1 := hj j
    unfold fullRec at h1
    rw [hji] at h1
    simp only [Sum.elim_inr, hw, Bool.false_eq_true, if_false, Sum.inr.injEq, Prod.mk.injEq] at h1
    obtain ⟨hs, hp⟩ := h1
    rw [← hs] at hp
    exact ⟨hs.symm, agree_of_rayPast (hf1 i) (hf2 i) hp⟩
  have hsameW : ∀ j i, ξ j = .inr i → w j = true →
      rayWhole (z i) (γ i) k (θ i) ω = rayWhole (z i) (γ i) k (θ i) ω' := by
    intro j i hji hw
    have h1 := hj j
    unfold fullRec at h1
    rw [hji] at h1
    simp only [Sum.elim_inr, hw, if_true, Sum.inr.injEq, Prod.mk.injEq, true_and] at h1
    exact h1
  have htr : ∀ j, S j ω' = S j ω := by
    intro j
    cases hji : ξ j with
    | inl i =>
      obtain ⟨hs, he⟩ := hsameL j i hji
      rw [hSL j i ω' hji, hSL j i ω hji, hs]
      exact congrArg closure (image_congr he).symm
    | inr i =>
      rw [hSR j i ω' hji, hSR j i ω hji]
      cases hw : w j
      · simp only [Bool.false_eq_true, if_false]
        obtain ⟨hs, ha⟩ := hsameS j i hji hw
        obtain ⟨o1, d1, c1⟩ := ray_live (k := k) (θ := θ i) (hf1 i)
        obtain ⟨o2, d2, c2⟩ := ray_live (k := k) (θ := θ i) (hf2 i)
        rw [hs]
        exact (trace_of_agree ha o1 d1 c1 o2 d2 c2).symm
      · simp only [if_true]
        exact (umfWhole_trace (hf1 i) (hf2 i) (hsameW j i hji hw)).2.2.symm
  have hVeq : fullRest η z γ k θ ξ σ ρ w ω' = fullRest η z γ k θ ξ σ ρ w ω := by
    rw [hrest, hrest, iUnion_congr htr]
  rw [hVeq] at hv' hr' hgv'
  set U := ⋃ j, S j ω with hUd
  have hUc : IsClosed U := isClosed_iUnion_of_finite fun j => hcl j ω
  -- the live times, the landing and the start of the interior lines
  have hlive : ∀ i, (Passage.ray hWin (z i) (γ i ω) k (θ i)).I.Nonempty := fun i =>
    ⟨_, IGBlueprint.Lib.N25_6Fin.endTime_alive (V := around hWin (z i)) (γ := γ i ω) 0⟩
  have hlands : ∀ i, let A := Passage.ray hWin (z i) (γ i ω) k (θ i)
      (∃ u : ℝ, Tendsto A.pos (late A.I) (𝓝 (u : ℂ))) ∨
        Tendsto A.pos (late A.I) (Bornology.cobounded ℂ) := by
    intro i A
    obtain ⟨u₀, hu₀⟩ := hlive i
    have hlI : late A.I ≤ 𝓟 A.I :=
      iInf₂_le_of_le u₀ hu₀ (principal_mono.2 inter_subset_left)
    have he : OneSidedLife.rpos (γ i ω) (z i) =ᶠ[late A.I] A.pos :=
      Filter.Eventually.filter_mono hlI (eventually_principal.2 fun t ht =>
        (umfRay_pos (k := k) (θ := θ i) (hf1 i) ht).symm)
    rcases hld1 i with ⟨u, hu⟩ | hu
    · exact Or.inl ⟨u, hu.congr' he⟩
    · exact Or.inr (hu.congr' he)
  have hpieces : ∀ j, IsPreconnected (S j ω) ∧ ((S j ω).Nontrivial ∨ S j ω ⊆ range Complex.ofReal) ∧
      ∃ E : Set ℝ, E.Countable ∧ ∀ x0 ∉ E, (∃ y : ℝ, (y : ℂ) ∈ S j ω) → ∀ u ∈ S j ω,
        u ≠ (x0 : ℂ) → ∃ T ⊆ S j ω \ {(x0 : ℂ)}, IsPreconnected T ∧ u ∈ T ∧ ∃ y : ℝ, (y : ℂ) ∈ T := by
    intro j
    cases hji : ξ j with
    | inl i =>
      rw [hSL j i ω hji]
      have hoc : {t : ℝ≥0 | (t : ℝ≥0∞) ≤ σ j ω}.OrdConnected :=
        ⟨fun _ _ _ hv _ hw => le_trans (ENNReal.coe_le_coe.2 hw.2) hv⟩
      have hs := hle1 j i hji
      refine ⟨(hoc.isPreconnected.image _ ((hl1 i).1.mono fun t ht => le_trans ht hs)).closure, ?_,
        umfLine_joined hs (hl1 i).1 fun h => ((hl1 i).2.2.2 h).1⟩
      have hx : (x i : ℂ) ∈ closure (η i ω '' {t : ℝ≥0 | (t : ℝ≥0∞) ≤ σ j ω}) :=
        subset_closure ⟨0, by simp, (hl1 i).2.1⟩
      rcases (closure (η i ω '' {t : ℝ≥0 | (t : ℝ≥0∞) ≤ σ j ω})).subsingleton_or_nontrivial
        with h | h
      · exact Or.inr fun u hu => ⟨x i, h hx hu⟩
      · exact Or.inl h
    | inr i =>
      rw [hSR j i ω hji]
      set A := Passage.ray hWin (z i) (γ i ω) k (θ i) with hA
      obtain ⟨o1, d1, c1⟩ := ray_live (k := k) (θ := θ i) (hf1 i)
      have hb' : ∀ s ∈ A.I, ‖A.pos s - z i‖ ≤ 4 * Real.exp s := fun s hs =>
        norm_ray_le (k := k) (θ := θ i) (hf1 i) hs
      have hzi : 0 < (z i).im := hzH i
      obtain ⟨u₀, hu₀⟩ := hlive i
      have d1' : IsLowerSet A.I := fun a b hba ha => d1 a ha hba
      have hfin : ∀ T : Set ℝ, IsClosed T → IsLowerSet T → (A.I ∩ T).Nonempty →
          IsPreconnected (closure (A.pos '' (A.I ∩ T))) ∧
          ∃ E : Set ℝ, E.Countable ∧ ∀ x0 ∉ E, (∃ y : ℝ, (y : ℂ) ∈ closure (A.pos '' (A.I ∩ T))) →
            ∀ u ∈ closure (A.pos '' (A.I ∩ T)), u ≠ (x0 : ℂ) →
              ∃ Q ⊆ closure (A.pos '' (A.I ∩ T)) \ {(x0 : ℂ)}, IsPreconnected Q ∧ u ∈ Q ∧
                ∃ y : ℝ, (y : ℂ) ∈ Q := by
        intro T hT hTl hne
        have hoc : (A.I ∩ T).OrdConnected :=
          ⟨fun a ha c hc u hu => ⟨d1' hu.2 hc.1, hTl hu.2 hc.2⟩⟩
        exact ⟨(hoc.isPreconnected.image _ (c1.mono inter_subset_left)).closure,
          umfRay_joined o1 d1' c1 hb' hzi hT hTl hne (hlands i)⟩
      have h0 := (ray_trace_facts (k := k) (θ := θ i) (hf1 i) 0).2.2
      cases hw : w j
      · simp only [Bool.false_eq_true, if_false]
        have hne : (A.I ∩ Iic (ρ j ω)).Nonempty :=
          ⟨min u₀ (ρ j ω), d1' (min_le_left _ _) hu₀, show min u₀ (ρ j ω) ≤ ρ j ω from min_le_right _ _⟩
        have h2 := hfin (Iic (ρ j ω)) isClosed_Iic (isLowerSet_Iic _) hne
        exact ⟨h2.1, Or.inl (ray_trace_facts (k := k) (θ := θ i) (hf1 i) (ρ j ω)).2.2, h2.2⟩
      · simp only [if_true]
        have h2 := hfin univ isClosed_univ isLowerSet_univ ⟨u₀, hu₀, mem_univ _⟩
        rw [inter_univ] at h2
        exact ⟨h2.1, Or.inl (h0.mono (closure_mono (image_mono inter_subset_left))), h2.2⟩
  -- the set of the theorem on the ends is the union of the traces
  have hU' : (⋃ a, closure (η (lo a) ω '' {u : ℝ≥0 | (u : ℝ≥0∞) ≤ σ (eL a).1 ω}))
      ∪ (⋃ a, closure ((Passage.ray hWin (z (ro a)) (γ (ro a) ω) k (θ (ro a))).pos ''
        (if w (eR a).1 then (Passage.ray hWin (z (ro a)) (γ (ro a) ω) k (θ (ro a))).I
          else (Passage.ray hWin (z (ro a)) (γ (ro a) ω) k (θ (ro a))).I ∩ Iic (ρ (eR a).1 ω))))
      = U := by
    apply Subset.antisymm
    · refine union_subset (iUnion_subset fun a => ?_) (iUnion_subset fun a => ?_)
      · rw [← hSL _ _ ω (hlo a)]
        exact subset_iUnion (fun j => S j ω) _
      · rw [← hSR _ _ ω (hro a)]
        exact subset_iUnion (fun j => S j ω) _
    refine iUnion_subset fun j => ?_
    cases hji : ξ j with
    | inl i =>
      set a := eL.symm ⟨j, by rw [hji]; rfl⟩ with ha
      have h1 : (eL a).1 = j := by rw [ha, eL.apply_symm_apply]
      have h2 : lo a = i := Sum.inl.inj ((hlo a).symm.trans (h1.symm ▸ hji))
      refine Subset.trans ?_ (subset_union_left.trans' (subset_iUnion _ a))
      rw [hSL j i ω hji, h1, h2]
    | inr i =>
      set a := eR.symm ⟨j, by rw [hji]; rfl⟩ with ha
      have h1 : (eR a).1 = j := by rw [ha, eR.apply_symm_apply]
      have h2 : ro a = i := Sum.inr.inj ((hro a).symm.trans (h1.symm ▸ hji))
      refine Subset.trans ?_ (subset_union_right.trans' (subset_iUnion _ a))
      rw [hSR j i ω hji, h1, h2]
  have hends := hcol1 (fun a => σ (eL a).1 ω) (fun a => hle1 _ _ (hlo a)) (fun a => ρ (eR a).1 ω)
    (fun a => w (eR a).1)
  dsimp only at hends
  rw [hU'] at hends
  have hUS : U ∪ range Complex.ofReal
      = (⋃ j : {j : Fin N // (S j ω).Nontrivial}, S j.1 ω) ∪ range Complex.ofReal := by
    apply Subset.antisymm
    · refine union_subset (iUnion_subset fun j => ?_) subset_union_right
      rcases (hpieces j).2.1 with h | h
      · exact (subset_iUnion (fun j : {j : Fin N // (S j ω).Nontrivial} => S j.1 ω)
          ⟨j, h⟩).trans subset_union_left
      · exact h.trans subset_union_right
    · exact union_subset_union_left _ (iUnion_subset fun j => subset_iUnion (fun j => S j ω) j.1)
  have hjoin : ∃ E : Set ℝ, E.Countable ∧ ∀ x0 ∉ E, ∀ j : {j : Fin N // (S j ω).Nontrivial},
      (∃ y : ℝ, (y : ℂ) ∈ S j.1 ω) → ∀ u ∈ S j.1 ω, u ≠ (x0 : ℂ) →
        ∃ T ⊆ S j.1 ω \ {(x0 : ℂ)}, IsPreconnected T ∧ u ∈ T ∧ ∃ y : ℝ, (y : ℂ) ∈ T := by
    choose E hE hEj using fun j => (hpieces j).2.2
    exact ⟨⋃ j, E j, countable_iUnion hE, fun x0 hx0 j =>
      hEj j.1 x0 fun h => hx0 (mem_iUnion.2 ⟨_, h⟩)⟩
  have heq : EqOn v v' (H \ U) := by
    refine eqOn_of_collar_full (k := k) (b := b) (M := M ω) (M' := M ω') hUc
      (S := fun j : {j : Fin N // (S j ω).Nontrivial} => S j.1 ω) hUS (fun j => (hpieces j.1).1)
      (fun j => hcl j.1 ω) (fun j => j.2) hjoin hv hr hgv hv' hr' hgv' ?_ ?_ ?_ hends
    · intro a r hrT
      have hji := hro a
      cases hw : w (eR a).1
      · simp only [hw, Bool.false_eq_true, if_false] at hrT
        obtain ⟨hrI, hrρ⟩ := hrT
        obtain ⟨hρ', hag⟩ := hsameS _ _ hji hw
        refine ⟨(hval1.1 _ _ hji) r hrI fun _ => hrρ, ?_⟩
        have hrI' : r ∈ (Passage.ray hWin (z (ro a)) (γ (ro a) ω') k (θ (ro a))).I := by
          have h1 : r ∈ (Passage.ray hWin (z (ro a)) (γ (ro a) ω) k (θ (ro a))).I
              ∩ Iio (ρ (eR a).1 ω) := ⟨hrI, hrρ⟩
          rw [hag.live] at h1
          exact h1.1
        have h2 := (hval2.1 _ _ hji) r hrI' fun _ => by rw [hρ']; exact hrρ
        rw [hVeq] at h2
        exact banked_of_agree hag hrρ _ _ h2
      · simp only [hw, if_true] at hrT
        have hW := hsameW _ _ hji hw
        refine ⟨(hval1.1 _ _ hji) r hrT fun h => absurd (hw.symm.trans h) (by decide), ?_⟩
        have hrI' : r ∈ (Passage.ray hWin (z (ro a)) (γ (ro a) ω') k (θ (ro a))).I :=
          (umfWhole_trace (hf1 _) (hf2 _) hW).1 ▸ hrT
        have h2 := (hval2.1 _ _ hji) r hrI' fun h => absurd (hw.symm.trans h) (by decide)
        rw [hVeq] at h2
        obtain ⟨n, hn⟩ := exists_nat_gt r
        exact banked_of_agree (umfWhole_agree (hf1 _) (hf2 _) hW n) hn _ _ h2
    · rintro a r ⟨hrI, hrp⟩
      have hji := hlo a
      refine ⟨(hval1.2.1 _ _ hji) r hrI hrp, ?_⟩
      obtain ⟨hs, he⟩ := hsameL _ _ hji
      have hs1 := hle1 _ _ hji
      have hs2 : σ (eL a).1 ω ≤ ζ (lo a) ω' := hs ▸ hle2 _ _ hji
      have hs0 : σ (eL a).1 ω ≠ 0 := by
        obtain ⟨u, hu, -⟩ := hrp
        exact (lt_of_le_of_lt zero_le hu).ne'
      have hz1 : ζ (lo a) ω ≠ 0 := fun h => hs0 (le_zero_iff.1 (h ▸ hs1))
      have hz2 : ζ (lo a) ω' ≠ 0 := fun h => hs0 (le_zero_iff.1 (h ▸ hs2))
      obtain ⟨g1, i1, s1⟩ := (hl1 (lo a)).2.2.2 hz1
      obtain ⟨g2, -, s2⟩ := (hl2 (lo a)).2.2.2 hz2
      have h01 : (η (lo a) ω 0).im = 0 := by rw [(hl1 (lo a)).2.1]; simp
      have h02 : (η (lo a) ω' 0).im = 0 := by rw [(hl2 (lo a)).2.1]; simp
      obtain ⟨r₁, hr₁, -, hmem, htrans⟩ := banked_same_line (k := k) (θ := φ (lo a)) g1 g2 i1 s1
        s2 h01 h02 (hl1 (lo a)).2.2.1 (hl2 (lo a)).2.2.1 hs1 hs2 he hrI hrp
      have h2 := (hval2.2.1 _ _ hji) r₁ hr₁ (by rw [hs]; exact hmem)
      rw [hVeq] at h2
      exact htrans _ _ h2
    · intro y hyU hyJ
      refine ⟨hval1.2.2 y (fun j h => hyU (mem_iUnion.2 ⟨j, h⟩)) hyJ, ?_⟩
      have h2 := hval2.2.2 y (fun j h => hyU (mem_iUnion.2 ⟨j, htr j ▸ h⟩)) hyJ
      rw [hVeq] at h2
      exact h2
  have hdim : ∀ j, dimH (S j ω ∩ H) ≤ ENNReal.ofReal (1 + k / 8) := by
    intro j
    cases hji : ξ j with
    | inl i =>
      rw [hSL j i ω hji]
      exact hdl1 i _ (hle1 j i hji)
    | inr i =>
      rw [hSR j i ω hji]
      cases hw : w j
      · simp only [Bool.false_eq_true, if_false]
        exact hdr1 i _
      · simp only [if_true]
        obtain ⟨o1, d1, c1⟩ := ray_live (k := k) (θ := θ i) (hf1 i)
        exact umfRay_dim o1 (fun a b hba ha => d1 a ha hba) c1 (fun s hs => norm_ray_le (k := k) (θ := θ i) (hf1 i) hs)
          (hlands i) (hdr1 i)
  have hdimU : dimH (U ∩ H) ≤ ENNReal.ofReal (1 + k / 8) := by
    rw [hUd, iUnion_inter, dimH_iUnion]
    exact iSup_le hdim
  have hMM : M ω = M ω' := by
    refine eq_off_thin hUc hUc (d := 1 + k / 8) (by linarith) hdimU hdimU hneg1 hneg2
      fun ψ hψ => ?_
    rw [union_self] at hψ
    rw [hr ψ hψ, hr' ψ hψ]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    by_cases hu : u ∈ tsupport ψ
    · simp only [heq (hψ hu)]
    · simp only [image_eq_zero_of_notMem_tsupport hu, mul_zero]
  rw [hMM]

end IGBlueprint.PrintedIV

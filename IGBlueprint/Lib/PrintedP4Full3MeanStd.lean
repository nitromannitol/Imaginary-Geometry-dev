import IGBlueprint.Lib.PrintedP4Full3Values
import IGBlueprint.Lib.PrintedP4UMFStd
import IGBlueprint.Lib.PrintedP4WholeEnds

/-!
# The mean with stops in `[-∞, ∞]` is known to the record, on a standard Borel space

The argument of the version with real stops: two samples with the same record have the same mean.
The theorem on the ends is used for each set of interior stops which are not empty.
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

variable {N : ℕ}

/-- The record in coordinates. -/
def flat2 (r : Rec2 N) : Fin N → Bool × (ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ))) × (Bool × Bool × ℝ) × (ℚ → ℂ) :=
  fun j => Sum.elim (fun a => (true, a, (false, false, 0), 0))
    (fun e => (false, (0, 0, 0), (decide (e.1 = ⊤), decide (e.1 = ⊥), e.1.toReal), e.2)) (r j)

theorem measurable_flat2 : Measurable (flat2 (N := N)) := by
  have hd : ∀ c : EReal, Measurable fun e : EReal × (ℚ → ℂ) => decide (e.1 = c) := fun c => by
    refine measurable_to_countable' fun a => ?_
    have hm : MeasurableSet {e : EReal × (ℚ → ℂ) | e.1 = c} := measurable_fst (measurableSet_singleton c)
    cases a
    · have e : (fun e : EReal × (ℚ → ℂ) => decide (e.1 = c)) ⁻¹' {false} = {e | e.1 = c}ᶜ := by
        ext x; simp
      rw [e]; exact hm.compl
    · have e : (fun e : EReal × (ℚ → ℂ) => decide (e.1 = c)) ⁻¹' {true} = {e | e.1 = c} := by
        ext x; simp
      rw [e]; exact hm
  refine measurable_pi_iff.2 fun j => Measurable.comp ?_ (measurable_pi_apply j)
  refine Measurable.sumElim (measurable_const.prodMk (measurable_id.prodMk measurable_const)) ?_
  exact measurable_const.prodMk (measurable_const.prodMk
    (((hd ⊤).prodMk ((hd ⊥).prodMk (measurable_ereal_toReal.comp measurable_fst))).prodMk
      measurable_snd))

theorem flat2_injective : Function.Injective (flat2 (N := N)) := by
  intro r r' h
  funext j
  have hj := congrFun h j
  unfold flat2 at hj
  rcases e : r j with a | a <;> rcases e' : r' j with a' | a' <;>
    rw [e, e'] at hj <;> simp only [Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq] at hj
  · rw [hj.2.1]
  · exact absurd hj.1 (by decide)
  · exact absurd hj.1 (by decide)
  · obtain ⟨-, -, ⟨h1, h2, h3⟩, h4⟩ := hj
    have h5 : a.1 = a'.1 := by
      by_cases ht : a.1 = ⊤
      · rw [ht, decide_eq_true rfl] at h1
        rw [ht, of_decide_eq_true h1.symm]
      by_cases hb : a.1 = ⊥
      · rw [hb, decide_eq_true rfl] at h2
        rw [hb, of_decide_eq_true h2.symm]
      have ht' : a'.1 ≠ ⊤ := fun c => ht (of_decide_eq_true (h1.trans (decide_eq_true c)))
      have hb' : a'.1 ≠ ⊥ := fun c => hb (of_decide_eq_true (h2.trans (decide_eq_true c)))
      rw [← EReal.coe_toReal ht hb, ← EReal.coe_toReal ht' hb', h3]
    exact congrArg _ (Prod.ext h5 h4)

/-- **The mean off stopped lines is known to the record, on a standard Borel space.** -/
theorem full2_mean_std {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] {p q N : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] (k : ℝ) (hk : flowing k) (b : Steps) (hb : b.valid)
    (h : Ω → HField) (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes)
    (hlaw : HasLawOn P h b.law) (x φ : Fin p → ℝ) (z : Fin q → ℂ) (θ : Fin q → ℝ)
    (η : Fin p → Ω → ℝ≥0 → ℂ) (ζ : Fin p → Ω → ℝ≥0∞) (γ : Fin q → Ω → Ray)
    (hη : ∀ i, InteractingSLE.IsFlowLine k b.value b.changes (x i) (φ i) P h (η i) (ζ i))
    (hγ : ∀ i, RaySample (.proper hWin b.mean) (.flow k 0 0) P (z i) (θ i) h (γ i))
    (ξ : Fin N → Fin p ⊕ Fin q) (σ : Fin N → Ω → ℝ≥0∞) (ρ : Fin N → Ω → EReal)
    (hσ : ∀ j, AEMeasurable (σ j) P) (hρ : ∀ j, AEMeasurable (ρ j) P)
    (hσζ : ∀ j i, ξ j = .inl i → ∀ᵐ ω ∂P, σ j ω ≤ ζ i ω)
    (M : Ω → HField) (hM : AEMeasurable M P)
    (hharm : ∀ᵐ ω ∂P, HarmonicDist (M ω) (rest2 η z γ k θ ξ σ ρ ω))
    (hgreen : GreenGiven P
      (readSigma P (fun ω => (rec2 η ζ z γ k θ ξ σ ρ ω, M ω))) h M
      (rest2 η z γ k θ ξ σ ρ))
    (hnar : BoundaryNarrow x φ) (χ : HTest) :
    ∃ F : Rec2 N → ℝ, Measurable F ∧ ∀ᵐ ω ∂P, M ω χ = F (rec2 η ζ z γ k θ ξ σ ρ ω) := by
  have hCol : OneSidedEndsFull := oneSidedEndsFull
  have hk0 : 0 < k := hk.1
  have hk4 : k < 4 := hk.2
  set R : Ω → Rec2 N := rec2 η ζ z γ k θ ξ σ ρ with hRd
  have hrec : AEMeasurable R P := full2_aemeasurable P hk hb hh hlaw hη hγ hσ hρ
  have hGm : readSigma P (fun ω => (R ω, M ω)) ≤ ‹MeasurableSpace Ω› :=
    MeasurableSpace.generateFrom_le fun _ hA => hA.1
  have hG : readSigma P R ≤ readSigma P (fun ω => (R ω, M ω)) := by
    refine MeasurableSpace.generateFrom_mono ?_
    rintro A ⟨hA, B, ⟨S, hS, rfl⟩, hAB⟩
    exact ⟨hA, (fun ω => (R ω, M ω)) ⁻¹' (Prod.fst ⁻¹' S), ⟨_, measurable_fst hS, rfl⟩, hAB⟩
  have hvals := full2_values_core (readSigma P (fun ω => (R ω, M ω))) P hGm k hk b hb h hh hlaw x φ
    z θ η ζ γ hη hγ ξ σ ρ hσ hρ hσζ hG M hharm hgreen
  set S : Fin N → Ω → Set ℂ := fun j ω => seen2 η z γ k θ ξ σ ρ j ω with hSd
  have hrest : ∀ ω, rest2 η z γ k θ ξ σ ρ ω = H \ ⋃ j, S j ω := fun _ => rfl
  have hSL : ∀ j i ω₁, ξ j = .inl i →
      S j ω₁ = closure (η i ω₁ '' {t : ℝ≥0 | (t : ℝ≥0∞) ≤ σ j ω₁}) := fun j i ω₁ hji => by
    simp only [hSd, seen2, hji, Sum.elim_inl]
    rfl
  have hSR : ∀ j i ω₁, ξ j = .inr i →
      S j ω₁ = if ρ j ω₁ = ⊤ then closure ((Passage.ray hWin (z i) (γ i ω₁) k (θ i)).pos ''
          (Passage.ray hWin (z i) (γ i ω₁) k (θ i)).I)
        else if ρ j ω₁ = ⊥ then ∅ else closure ((Passage.ray hWin (z i) (γ i ω₁) k (θ i)).pos ''
          ((Passage.ray hWin (z i) (γ i ω₁) k (θ i)).I ∩ Iic (ρ j ω₁).toReal)) := fun j i ω₁ hji => by
    simp only [hSd, seen2, hji, Sum.elim_inr]
    split_ifs <;> rfl
  have hcl : ∀ j ω, IsClosed (S j ω) := fun j ω => by
    cases hji : ξ j with
    | inl i => rw [hSL j i ω hji]; exact isClosed_closure
    | inr i =>
      rw [hSR j i ω hji]
      split_ifs
      · exact isClosed_closure
      · exact isClosed_empty
      · exact isClosed_closure
  have hHo : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
  have hV : ∀ᵐ ω ∂P, IsOpen (rest2 η z γ k θ ξ σ ρ ω) ∧
      rest2 η z γ k θ ξ σ ρ ω ⊆ H :=
    ae_of_all _ fun ω => ⟨hHo.sdiff (isClosed_iUnion_of_finite fun j => hcl j ω), sdiff_subset⟩
  have hgr := ae_log_growth hb hlaw hGm hgreen hV
  have hneg := ae_negSob_mean hb hlaw hGm hgreen hV
  -- the stops of the boundary lines and of the interior lines, numbered
  let eL : Fin (Fintype.card {j : Fin N // (ξ j).isLeft}) ≃ {j : Fin N // (ξ j).isLeft} :=
    (Fintype.equivFin _).symm
  let eR : ∀ A : Finset (Fin N), Fin (Fintype.card {j : Fin N // (ξ j).isRight ∧ j ∈ A})
      ≃ {j : Fin N // (ξ j).isRight ∧ j ∈ A} := fun A => (Fintype.equivFin _).symm
  let lo := fun a => (ξ (eL a).1).getLeft (eL a).2
  let ro := fun A a => (ξ (eR A a).1).getRight (eR A a).2.1
  have hlo : ∀ a, ξ (eL a).1 = .inl (lo a) := fun a => (Sum.inl_getLeft _ _).symm
  have hro : ∀ A a, ξ (eR A a).1 = .inr (ro A a) := fun A a => (Sum.inr_getRight _ _).symm
  have hcol := ae_all_iff.2 fun A : Finset (Fin N) =>
    hCol P k hk b hb h hh hlaw (fun a => x (lo a)) (fun a => φ (lo a))
      (fun a a' => hnar (lo a) (lo a')) (fun a => z (ro A a)) (fun a => θ (ro A a))
      (fun a => η (lo a)) (fun a => ζ (lo a)) (fun a => γ (ro A a)) (fun a => hη (lo a))
      (fun a => hγ (ro A a))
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
  haveI h1 : StandardBorelSpace (Bool × (ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ))) × (Bool × Bool × ℝ) × (ℚ → ℂ)) := by
    infer_instance
  haveI : StandardBorelSpace (Fin N → Bool × (ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ))) × (Bool × Bool × ℝ) × (ℚ → ℂ)) :=
    @StandardBorelSpace.pi_countable (Fin N) _ _ _ (fun _ => h1)
  suffices key : ∃ F₀, Measurable F₀ ∧ ∀ᵐ ω ∂P, M ω χ = F₀ (flat2 (R ω)) by
    obtain ⟨F₀, hF₀, hFR⟩ := key
    exact ⟨fun r => F₀ (flat2 r), hF₀.comp measurable_flat2, hFR⟩
  have hgood := hharm.and (hgr.and (hneg.and (hvals.and (hfine.and (hline.and (hdl.and
    (hdr.and (hle.and (hland.and hcol)))))))))
  refine factor_of_same (measurable_flat2.comp_aemeasurable hrec) hχ hgood ?_
  rintro ω ω' ⟨h1, hgr1, hneg1, hval1, hf1, hl1, hdl1, hdr1, hle1, hld1, hcol1⟩
    ⟨h1', hgr2, hneg2, hval2, hf2, hl2, hdl2, hdr2, hle2, -, -⟩ hflat
  obtain ⟨v, hv, hr⟩ := h1
  obtain ⟨v', hv', hr'⟩ := h1'
  obtain ⟨C, hC⟩ := hgr1
  obtain ⟨C', hC'⟩ := hgr2
  have hgv := Exists.intro (p := fun D : ℝ => ∀ u ∈ rest2 η z γ k θ ξ σ ρ ω,
    |v u| ≤ D * (1 + Real.log (1 + ‖u‖)
      + Real.log (1 + 1 / infDist u (rest2 η z γ k θ ξ σ ρ ω)ᶜ))) C (hC v hv hr)
  have hgv' := Exists.intro (p := fun D : ℝ => ∀ u ∈ rest2 η z γ k θ ξ σ ρ ω',
    |v' u| ≤ D * (1 + Real.log (1 + ‖u‖)
      + Real.log (1 + 1 / infDist u (rest2 η z γ k θ ξ σ ρ ω')ᶜ))) C' (hC' v' hv' hr')
  have hj : ∀ j, rec2 η ζ z γ k θ ξ σ ρ ω j = rec2 η ζ z γ k θ ξ σ ρ ω' j :=
    fun j => congrFun (flat2_injective hflat) j
  -- the stopped lines agree
  have hsameL : ∀ j i, ξ j = .inl i →
      σ j ω' = σ j ω ∧ EqOn (η i ω) (η i ω') {t : ℝ≥0 | (t : ℝ≥0∞) ≤ σ j ω} := by
    intro j i hji
    have h1 := hj j
    unfold rec2 at h1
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
  have hray2 : ∀ j i, ξ j = .inr i → ρ j ω' = ρ j ω ∧
      (ρ j ω = ⊤ → rayWhole (z i) (γ i) k (θ i) ω = rayWhole (z i) (γ i) k (θ i) ω') ∧
      (ρ j ω ≠ ⊤ → ρ j ω ≠ ⊥ → rayPast (z i) (γ i) k (θ i) (ρ j ω).toReal ω
        = rayPast (z i) (γ i) k (θ i) (ρ j ω).toReal ω') := by
    intro j i hji
    have h1 := hj j
    unfold rec2 at h1
    rw [hji] at h1
    simp only [Sum.elim_inr, Sum.inr.injEq, Prod.mk.injEq] at h1
    obtain ⟨hs, hp⟩ := h1
    rw [← hs] at hp
    refine ⟨hs.symm, fun ht => ?_, fun ht hb' => ?_⟩
    · rwa [ite_eq_left ht, ite_eq_left ht] at hp
    · rwa [ite_eq_right ht, ite_eq_right ht, ite_eq_right hb', ite_eq_right hb'] at hp
  have hρeq : ∀ j i, ξ j = .inr i → ρ j ω' = ρ j ω := fun j i h => (hray2 j i h).1
  have hsameS : ∀ j i, ξ j = .inr i → ρ j ω ≠ ⊤ → ρ j ω ≠ ⊥ →
      AgreeBefore (Passage.ray hWin (z i) (γ i ω) k (θ i))
        (Passage.ray hWin (z i) (γ i ω') k (θ i)) (ρ j ω).toReal := fun j i hji ht hb' =>
    agree_of_rayPast (hf1 i) (hf2 i) ((hray2 j i hji).2.2 ht hb')
  have hsameW : ∀ j i, ξ j = .inr i → ρ j ω = ⊤ →
      rayWhole (z i) (γ i) k (θ i) ω = rayWhole (z i) (γ i) k (θ i) ω' :=
    fun j i hji ht => (hray2 j i hji).2.1 ht
  have htr : ∀ j, S j ω' = S j ω := by
    intro j
    cases hji : ξ j with
    | inl i =>
      obtain ⟨hs, he⟩ := hsameL j i hji
      rw [hSL j i ω' hji, hSL j i ω hji, hs]
      exact congrArg closure (image_congr he).symm
    | inr i =>
      rw [hSR j i ω' hji, hSR j i ω hji, hρeq j i hji]
      split_ifs with ht hb'
      · exact (umfWhole_trace (hf1 i) (hf2 i) (hsameW j i hji ht)).2.2.symm
      · rfl
      · obtain ⟨o1, d1, c1⟩ := ray_live (k := k) (θ := θ i) (hf1 i)
        obtain ⟨o2, d2, c2⟩ := ray_live (k := k) (θ := θ i) (hf2 i)
        exact (trace_of_agree (hsameS j i hji ht hb') o1 d1 c1 o2 d2 c2).symm
  have hVeq : rest2 η z γ k θ ξ σ ρ ω' = rest2 η z γ k θ ξ σ ρ ω := by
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
      split_ifs with ht hbot
      · have h2 := hfin univ isClosed_univ isLowerSet_univ ⟨u₀, hu₀, mem_univ _⟩
        rw [inter_univ] at h2
        exact ⟨h2.1, Or.inl (h0.mono (closure_mono (image_mono inter_subset_left))), h2.2⟩
      · exact ⟨isPreconnected_empty, Or.inr (empty_subset _), ∅, countable_empty,
          fun _ _ _ u hu => hu.elim⟩
      · have hne : (A.I ∩ Iic (ρ j ω).toReal).Nonempty :=
          ⟨min u₀ (ρ j ω).toReal, d1' (min_le_left _ _) hu₀,
            show min u₀ (ρ j ω).toReal ≤ (ρ j ω).toReal from min_le_right _ _⟩
        have h2 := hfin (Iic (ρ j ω).toReal) isClosed_Iic (isLowerSet_Iic _) hne
        exact ⟨h2.1, Or.inl (ray_trace_facts (k := k) (θ := θ i) (hf1 i) (ρ j ω).toReal).2.2, h2.2⟩
  -- the set of the theorem on the ends is the union of the traces
  set A₀ : Finset (Fin N) := Finset.univ.filter fun j => ∀ i, ξ j = .inr i → ρ j ω ≠ ⊥ with hA₀
  have hmem : ∀ j, j ∈ A₀ ↔ ∀ i, ξ j = .inr i → ρ j ω ≠ ⊥ := fun j => by simp [hA₀]
  have hbot : ∀ a, ρ (eR A₀ a).1 ω ≠ ⊥ := fun a => (hmem _).1 (eR A₀ a).2.2 _ (hro A₀ a)
  have hS2 : ∀ a, S (eR A₀ a).1 ω
      = closure ((Passage.ray hWin (z (ro A₀ a)) (γ (ro A₀ a) ω) k (θ (ro A₀ a))).pos ''
        (if decide (ρ (eR A₀ a).1 ω = ⊤)
          then (Passage.ray hWin (z (ro A₀ a)) (γ (ro A₀ a) ω) k (θ (ro A₀ a))).I
          else (Passage.ray hWin (z (ro A₀ a)) (γ (ro A₀ a) ω) k (θ (ro A₀ a))).I
            ∩ Iic (ρ (eR A₀ a).1 ω).toReal)) := fun a => by
    rw [hSR _ _ ω (hro A₀ a)]
    by_cases ht : ρ (eR A₀ a).1 ω = ⊤
    · simp [ht]
    · simp [ht, hbot a]
  have hU' : (⋃ a, closure (η (lo a) ω '' {u : ℝ≥0 | (u : ℝ≥0∞) ≤ σ (eL a).1 ω}))
      ∪ (⋃ a, closure ((Passage.ray hWin (z (ro A₀ a)) (γ (ro A₀ a) ω) k (θ (ro A₀ a))).pos ''
        (if decide (ρ (eR A₀ a).1 ω = ⊤)
          then (Passage.ray hWin (z (ro A₀ a)) (γ (ro A₀ a) ω) k (θ (ro A₀ a))).I
          else (Passage.ray hWin (z (ro A₀ a)) (γ (ro A₀ a) ω) k (θ (ro A₀ a))).I
            ∩ Iic (ρ (eR A₀ a).1 ω).toReal))) = U := by
    apply Subset.antisymm
    · refine union_subset (iUnion_subset fun a => ?_) (iUnion_subset fun a => ?_)
      · rw [← hSL _ _ ω (hlo a)]
        exact subset_iUnion (fun j => S j ω) _
      · rw [← hS2 a]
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
      by_cases hj0 : j ∈ A₀
      swap
      · have hb' : ρ j ω = ⊥ := by_contra fun hb' => hj0 ((hmem j).2 fun _ _ => hb')
        rw [hSR j i ω hji, hb']
        simp
      set a := (eR A₀).symm ⟨j, by rw [hji]; rfl, hj0⟩ with ha
      have h1 : (eR A₀ a).1 = j := by rw [ha, (eR A₀).apply_symm_apply]
      refine Subset.trans ?_ (subset_union_right.trans' (subset_iUnion _ a))
      rw [← hS2 a, h1]
  have hends := hcol1 A₀ (fun a => σ (eL a).1 ω) (fun a => hle1 _ _ (hlo a))
    (fun a => (ρ (eR A₀ a).1 ω).toReal) (fun a => decide (ρ (eR A₀ a).1 ω = ⊤))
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
      have hji := hro A₀ a
      by_cases ht : ρ (eR A₀ a).1 ω = ⊤
      · simp only [ht, decide_true, if_true] at hrT
        have hW := hsameW _ _ hji ht
        refine ⟨(hval1.1 _ _ hji) r hrT (by rw [ht]; exact EReal.coe_lt_top _), ?_⟩
        have hrI' : r ∈ (Passage.ray hWin (z (ro A₀ a)) (γ (ro A₀ a) ω') k (θ (ro A₀ a))).I :=
          (umfWhole_trace (hf1 _) (hf2 _) hW).1 ▸ hrT
        have h2 := (hval2.1 _ _ hji) r hrI' (by rw [hρeq _ _ hji, ht]; exact EReal.coe_lt_top _)
        rw [hVeq] at h2
        obtain ⟨n, hn⟩ := exists_nat_gt r
        exact banked_of_agree (umfWhole_agree (hf1 _) (hf2 _) hW n) hn _ _ h2
      · simp only [ht, decide_false, Bool.false_eq_true, if_false] at hrT
        obtain ⟨hrI, hrρ⟩ := hrT
        have hag := hsameS _ _ hji ht (hbot a)
        have hlt : (r : EReal) < ρ (eR A₀ a).1 ω := by
          rw [← EReal.coe_toReal ht (hbot a)]
          exact_mod_cast hrρ
        refine ⟨(hval1.1 _ _ hji) r hrI hlt, ?_⟩
        have hrI' : r ∈ (Passage.ray hWin (z (ro A₀ a)) (γ (ro A₀ a) ω') k (θ (ro A₀ a))).I := by
          have h1 : r ∈ (Passage.ray hWin (z (ro A₀ a)) (γ (ro A₀ a) ω) k (θ (ro A₀ a))).I
              ∩ Iio (ρ (eR A₀ a).1 ω).toReal := ⟨hrI, hrρ⟩
          rw [hag.live] at h1
          exact h1.1
        have h2 := (hval2.1 _ _ hji) r hrI' (by rw [hρeq _ _ hji]; exact hlt)
        rw [hVeq] at h2
        exact banked_of_agree hag hrρ _ _ h2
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
      split_ifs
      · obtain ⟨o1, d1, c1⟩ := ray_live (k := k) (θ := θ i) (hf1 i)
        exact umfRay_dim o1 (fun a b hba ha => d1 a ha hba) c1 (fun s hs => norm_ray_le (k := k) (θ := θ i) (hf1 i) hs)
          (hlands i) (hdr1 i)
      · simp
      · exact hdr1 i _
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

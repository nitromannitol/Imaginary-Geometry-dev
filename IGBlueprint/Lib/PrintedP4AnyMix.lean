import IGBlueprint.Lib.PrintedP4Full3Mixture

/-! IG IV Theorem 1.8, stops in any order: given the positions alone, the mixture. The proof is that
of `full2_mixture`, which uses no order of the stops. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Classical NNReal ENNReal Real

namespace IGBlueprint.PrintedIV

open IGBlueprint IGBlueprint.Lib

variable {Ω : Type} [MeasurableSpace Ω] {p q N : ℕ}

variable {k : ℝ} {b : Steps} {h : Ω → HField} {x φ : Fin p → ℝ} {z : Fin q → ℂ} {θ : Fin q → ℝ}
  {η : Fin p → Ω → ℝ≥0 → ℂ} {ζ : Fin p → Ω → ℝ≥0∞} {γ : Fin q → Ω → Ray}
  {ξ : Fin N → Fin p ⊕ Fin q} {σ : Fin N → Ω → ℝ≥0∞} {ρ : Fin N → Ω → EReal}

/-- Given the positions alone, the law is a mixture. The stops may be in any order. -/
theorem any_mixture (P : Measure Ω) [IsProbabilityMeasure P] (hk : flowing k) (hb : b.valid)
    (hη : ∀ i, InteractingSLE.IsFlowLine k b.value b.changes (x i) (φ i) P h (η i) (ζ i))
    (hγ : ∀ i, RaySample (.proper hWin b.mean) (.flow k 0 0) P (z i) (θ i) h (γ i))
    (hσζ : ∀ j i, ξ j = .inl i → ∀ᵐ ω ∂P, σ j ω ≤ ζ i ω) (M : Ω → HField)
    (hR : AEMeasurable (rec2 η ζ z γ k θ ξ σ ρ) P)
    (hgreen : GreenGiven P (readSigma P (rec2 η ζ z γ k θ ξ σ ρ)) h M
      (rest2 η z γ k θ ξ σ ρ)) :
    let geo := fun ω j => Sum.map id (Prod.map id (fun f q => Complex.exp (f q)))
      (rec2 η ζ z γ k θ ξ σ ρ ω j)
    ∃ (J : Ω → (Fin N → ℤ)) (K : Rec2 N → Measure (Fin N → ℤ))
      (Mv : Rec2 N × (Fin N → ℤ) → HField),
      Given P geo J K ∧ Measurable Mv ∧ (∀ᵐ ω ∂P, M ω = Mv (geo ω, J ω)) ∧
      ∀ ψ : HTest, condExp (readSigma P geo) P (fun ω => cis (h ω ψ)) =ᵐ[P]
        fun ω => ∑' a : Fin N → ℤ,
          ((K (geo ω) {a}).toReal : ℂ) *
            charGaussian (Mv (geo ω, a) ψ) (greenCov (rest2 η z γ k θ ξ σ ρ ω) ψ ψ) := by
  intro geo
  let record : Ω → Rec2 N := rec2 η ζ z γ k θ ξ σ ρ
  let seen : Fin N → Ω → Set ℂ := seen2 η z γ k θ ξ σ ρ
  let all : Ω → Set ℂ := fun ω => ⋃ j, seen j ω
  let rest : Ω → Set ℂ := rest2 η z γ k θ ξ σ ρ
  have hrec : AEMeasurable record P := hR
  have hcont : ∀ i, ∀ᵐ ω ∂P, ContinuousOn (η i ω) {t : ℝ≥0 | (t : ℝ≥0∞) ≤ ζ i ω} :=
    fun i => ae_line_continuous (hη i)
  have hfine : ∀ i, ∀ᵐ ω ∂P, N28_2Fin.Fine (around hWin (z i)) (γ i ω) :=
    fun i => ae_ray_fine hk hb (hγ i)
  -- the positions, the labels and the recovery of the record
  let T : (Fin N → (ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ))) ⊕ (EReal × (ℚ → ℂ))) →
      (Fin N → (ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ))) ⊕ (EReal × (ℚ → ℂ))) := fun r j =>
    Sum.map id (Prod.map id (fun f q => Complex.exp (f q))) (r j)
  let code : (Fin N → (ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ))) ⊕ (EReal × (ℚ → ℂ))) → (Fin N → ℤ) := fun r j =>
    Sum.elim (fun _ => 0) (fun b => liftCode b.2) (r j)
  let Λ : (Fin N → (ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ))) ⊕ (EReal × (ℚ → ℂ))) × (Fin N → ℤ) →
      (Fin N → (ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ))) ⊕ (EReal × (ℚ → ℂ))) := fun x j =>
    Sum.map id (fun b => (b.1, if b.1 = ⊥ then 0 else liftOf b.2 (x.2 j))) (x.1 j)
  have hexp : Measurable fun (f : ℚ → ℂ) (q : ℚ) => Complex.exp (f q) :=
    measurable_pi_iff.2 fun q => Complex.measurable_exp.comp (measurable_pi_apply q)
  have hT : Measurable T := measurable_pi_iff.2 fun j =>
    (measurable_id.sumMap (measurable_id.prodMap hexp)).comp (measurable_pi_apply j)
  have hcode : Measurable code := measurable_pi_iff.2 fun j =>
    (Measurable.sumElim measurable_const (measurable_liftCode.comp measurable_snd)).comp
      (measurable_pi_apply j)
  have hΛ : Measurable Λ := measurable_from_prod_countable_left fun a =>
    measurable_pi_iff.2 fun j => (measurable_id.sumMap (measurable_fst.prodMk
      (Measurable.ite (measurable_fst (measurableSet_singleton ⊥)) measurable_const
        (measurable_liftOf.comp (measurable_snd.prodMk measurable_const))))).comp
      (measurable_pi_apply j)
  -- the points from which the traces are read
  let zj : Fin N → ℂ := fun j => Sum.elim (fun _ => 0) z (ξ j)
  let pt : Fin N × (ℚ≥0 ⊕ ℚ) → (Fin N → (ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ))) ⊕ (EReal × (ℚ → ℂ))) → ℂ :=
    fun i g => Sum.elim
      (fun s => Sum.elim (fun a => a.2.2 s) (fun _ => 0) (g i.1))
      (fun t => Sum.elim (fun _ => 0) (fun b => zj i.1 + b.2 t) (g i.1)) i.2
  let c : Fin N × (ℚ≥0 ⊕ ℚ) → Set (Fin N → (ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ))) ⊕ (EReal × (ℚ → ℂ))) :=
    fun i => (fun g => g i.1) ⁻¹' Sum.elim (fun _ => range Sum.inl)
      (fun t => Sum.inr '' {b | b.1 ≠ ⊥ ∧ ¬ liftTail b.2 t}) i.2
  have hpt : ∀ i, Measurable (pt i) := by
    rintro ⟨j, s | t⟩
    · exact (Measurable.sumElim (f := fun a : ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ)) => a.2.2 s)
        (g := fun _ : EReal × (ℚ → ℂ) => (0 : ℂ))
        ((measurable_pi_apply s).comp measurable_snd.snd) measurable_const).comp
        (measurable_pi_apply j)
    · exact (Measurable.sumElim (f := fun _ : ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ)) => (0 : ℂ))
        (g := fun b : EReal × (ℚ → ℂ) => zj j + b.2 t) measurable_const
        (((measurable_pi_apply t).comp measurable_snd).const_add _)).comp (measurable_pi_apply j)
  have hc : ∀ i, MeasurableSet (c i) := by
    rintro ⟨j, s | t⟩
    · exact measurable_pi_apply j measurableSet_range_inl
    · exact measurable_pi_apply j ((measurable_fst (measurableSet_singleton ⊥)).compl.inter
        (measurable_snd (measurableSet_liftTail t)).compl).inr_image
  let V : HTest → (Fin N → (ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ))) ⊕ (EReal × (ℚ → ℂ))) → ℝ := fun ψ g =>
    greenCov (H \ closure {y | ∃ i, g ∈ c i ∧ pt i g = y}) ψ ψ
  have hV : ∀ ψ, Measurable (V ψ) := fun ψ => measurable_greenCov_cloud pt c hpt hc ψ ψ
  -- on a sample
  have hsample : ∀ᵐ ω ∂P, Λ (geo ω, code (record ω)) = record ω ∧
      closure {y | ∃ i, geo ω ∈ c i ∧ pt i (geo ω) = y} = all ω := by
    have h1 : ∀ᵐ ω ∂P, ∀ j i, ξ j = .inl i → σ j ω ≤ ζ i ω :=
      ae_all_iff.2 fun j => ae_all_iff.2 fun i => by
        by_cases hj : ξ j = .inl i
        · exact (hσζ j i hj).mono fun ω hω _ => hω
        · exact ae_of_all _ fun _ h => absurd h hj
    filter_upwards [h1, ae_all_iff.2 hcont, ae_all_iff.2 hfine] with ω hs hco hf
    let S : Fin N → Set ℂ := fun j => {y | ∃ s, geo ω ∈ c (j, s) ∧ pt (j, s) (geo ω) = y}
    have key : ∀ j, Λ (geo ω, code (record ω)) j = record ω j ∧ closure (S j) = seen j ω := by
      intro j
      rcases hj : ξ j with i | i
      · have er : record ω j = .inl (σ j ω, linePast (η i) (ζ i) (σ j ω) ω) := by
          show Sum.elim _ _ (ξ j) = _
          rw [hj]
          rfl
        have eg : geo ω j = .inl (σ j ω, linePast (η i) (ζ i) (σ j ω) ω) := by
          show Sum.map id _ (record ω j) = _
          rw [er]
          rfl
        have es : seen j ω = lineSeen (η i) (σ j) ω := by
          show Sum.elim _ _ (ξ j) = _
          rw [hj]
          rfl
        refine ⟨by simp only [Λ, eg, er, Sum.map_inl, id_eq], ?_⟩
        have eS : S j = range fun s : ℚ≥0 => (linePast (η i) (ζ i) (σ j ω) ω).2 s := by
          ext y
          simp only [S, c, pt, mem_ofPred_eq, mem_preimage, eg, Sum.exists, Sum.elim_inl,
            Sum.elim_inr, mem_range, Sum.inl.injEq, exists_eq, true_and, mem_image,
            reduceCtorEq, and_false, exists_false, false_and, or_false]
        rw [eS, es]
        exact (closure_linePast_trace (η i ω) (ζ i ω) (σ j ω) (hs j i hj) (hco i)).symm
      · set b : EReal × (ℚ → ℂ) := (ρ j ω, if ρ j ω = ⊤ then rayWhole (z i) (γ i) k (θ i) ω
          else if ρ j ω = ⊥ then 0
          else rayPast (z i) (γ i) k (θ i) (ρ j ω).toReal ω) with hb
        have er : record ω j = .inr b := by
          show Sum.elim _ _ (ξ j) = _
          rw [hj]
          rfl
        have eg : geo ω j = .inr (b.1, fun q => Complex.exp (b.2 q)) := by
          show Sum.map id _ (record ω j) = _
          rw [er]
          rfl
        have es : seen j ω = if ρ j ω = ⊤ then rayAll (z i) (γ i) k (θ i) ω
            else if ρ j ω = ⊥ then ∅
            else raySeen (z i) (γ i) k (θ i) (fun ω => (ρ j ω).toReal) ω := by
          show Sum.elim _ _ (ξ j) = _
          rw [hj]
          rfl
        have hlr : (b.1 ≠ ⊥ → Liftable b.2) ∧ seen j ω =
            closure ((fun q : ℚ => z i + Complex.exp (b.2 q)) ''
              {q | b.1 ≠ ⊥ ∧ ¬ liftTail (fun q => Complex.exp (b.2 q)) q}) := by
          by_cases hbot : ρ j ω = ⊥
          · refine ⟨fun h => absurd hbot h, ?_⟩
            have h0 : {q : ℚ | b.1 ≠ ⊥ ∧ ¬ liftTail (fun q => Complex.exp (b.2 q)) q} = ∅ :=
              eq_empty_of_forall_notMem fun q h => h.1 hbot
            have htop : ρ j ω ≠ ⊤ := by rw [hbot]; exact bot_ne_top
            rw [h0, image_empty, closure_empty, es, ite_eq_right htop, ite_eq_left hbot]
          have hset : {q : ℚ | b.1 ≠ ⊥ ∧ ¬ liftTail (fun q => Complex.exp (b.2 q)) q} =
              {q : ℚ | ¬ liftTail (fun q => Complex.exp (b.2 q)) q} := by
            ext q
            exact and_iff_right hbot
          by_cases htop : ρ j ω = ⊤
          · have eb : b.2 = rayWhole (z i) (γ i) k (θ i) ω := by
              show (if ρ j ω = ⊤ then _ else _) = _
              exact ite_eq_left htop
            have h2 := liftable_of_ray (z i) (γ i ω) k (θ i) (hf i) univ
              id continuous_id monotone_id (fun _ => mem_univ _) (fun _ _ => rfl)
              (fun t ht => absurd (mem_univ t) ht) (fun _ _ _ _ => mem_univ _) b.2
              (fun q => by rw [eb]; rfl)
            refine ⟨fun _ => h2.1, ?_⟩
            rw [hset, es, ite_eq_left htop, ← h2.2]
            simp only [inter_univ]
            rfl
          · have eb : b.2 = rayPast (z i) (γ i) k (θ i) (ρ j ω).toReal ω := by
              show (if ρ j ω = ⊤ then _ else _) = _
              exact (ite_eq_right htop).trans (ite_eq_right hbot)
            have h2 := liftable_of_ray (z i) (γ i ω) k (θ i) (hf i) (Iic (ρ j ω).toReal)
              (fun t => min t (ρ j ω).toReal) (continuous_id.min continuous_const)
              (fun _ _ h => min_le_min_right _ h)
              (fun t => show min t (ρ j ω).toReal ≤ (ρ j ω).toReal from min_le_right _ _)
              (fun _ h => min_eq_left h)
              (fun t ht s hts => by
                have h3 : (ρ j ω).toReal ≤ t := (not_le.1 ht).le
                rw [min_eq_right h3, min_eq_right (h3.trans hts)])
              (fun _ _ h h' => le_trans h h') b.2 (fun q => by rw [eb]; rfl)
            refine ⟨fun _ => h2.1, ?_⟩
            rw [hset, es, ite_eq_right htop, ite_eq_right hbot, ← h2.2]
            rfl
        constructor
        · have ea : code (record ω) j = liftCode b.2 := by
            simp only [code, er, Sum.elim_inr]
          change Sum.map id (fun b => (b.1, if b.1 = ⊥ then 0
            else liftOf b.2 (code (record ω) j))) (geo ω j) = record ω j
          rw [eg, er, ea, Sum.map_inr]
          refine congrArg Sum.inr (Prod.ext rfl ?_)
          show (if b.1 = ⊥ then 0 else liftOf (fun q => Complex.exp (b.2 q)) (liftCode b.2)) = b.2
          split_ifs with h
          · have htop : ρ j ω ≠ ⊤ := by rw [show ρ j ω = ⊥ from h]; exact bot_ne_top
            exact ((ite_eq_right htop).trans (ite_eq_left h)).symm
          · exact liftOf_code (hlr.1 h)
        have eS : S j = (fun q : ℚ => z i + Complex.exp (b.2 q)) ''
            {q | b.1 ≠ ⊥ ∧ ¬ liftTail (fun q => Complex.exp (b.2 q)) q} := by
          have ez : zj j = z i := by simp only [zj, hj, Sum.elim_inr]
          ext y
          simp only [S, c, pt, mem_ofPred_eq, mem_preimage, eg, Sum.exists, Sum.elim_inl,
            Sum.elim_inr, mem_range, reduceCtorEq, exists_false, false_and, false_or, mem_image,
            Sum.inr.injEq, exists_eq_right, ez]
        rw [eS, hlr.2]
    refine ⟨funext fun j => (key j).1, ?_⟩
    have e : {y | ∃ i, geo ω ∈ c i ∧ pt i (geo ω) = y} = ⋃ j, S j := by
      ext y
      simp only [S, mem_ofPred_eq, mem_iUnion, Prod.exists]
    rw [e, closure_iUnion_of_finite]
    exact iUnion_congr fun j => (key j).2
  have hG : GreenGiven P (readSigma P record) h M rest := hgreen
  have hmix := mixture_of_labels (P := P) (h := h) (M := M) (rest := rest) record geo T hT
    (fun _ => rfl) (fun ω => code (record ω)) (hcode.comp_aemeasurable hrec) Λ hΛ hrec
    (hsample.mono fun _ h => h.1) V hV
    (fun ψ => hsample.mono fun ω hω => by
      change greenCov (H \ all ω) ψ ψ = greenCov (H \ closure _) ψ ψ
      rw [hω.2])
    hG
  obtain ⟨K, Mv, h1, h2, h3, h4⟩ := hmix
  exact ⟨fun ω => code (record ω), K, Mv, h1, h2, h3, h4⟩

end IGBlueprint.PrintedIV

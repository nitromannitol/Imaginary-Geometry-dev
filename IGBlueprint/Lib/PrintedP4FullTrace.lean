import IGBlueprint.Lib.PrintedP4Full
import IGBlueprint.Lib.PrintedP4FullLift
import IGBlueprint.Lib.PrintedP4FullMixture
import IGBlueprint.Lib.N21_2FinOut

/-! IG IV Theorem 1.8 in the half plane, the last clause: given the positions alone the mean takes
countably many values and the law of the field is the mixture of the Gaussian laws with these means.
The positions fix the variance, since the traces are read from them. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Classical NNReal ENNReal Real

namespace IGBlueprint.PrintedIV

open IGBlueprint IGBlueprint.Lib

/-- The covariance of the domain left by a measurably chosen countable set of points. -/
theorem measurable_greenCov_cloud {G ι : Type} [MeasurableSpace G] [Countable ι] (p : ι → G → ℂ)
    (c : ι → Set G) (hp : ∀ i, Measurable (p i)) (hc : ∀ i, MeasurableSet (c i)) (f g : ℂ → ℝ) :
    Measurable fun x => greenCov (H \ closure {y | ∃ i, x ∈ c i ∧ p i x = y}) f g := by
  have hH : IsOpen H := QuantumZipper.isOpen_H
  refine N21_2Fin.measurable_greenCov_open (fun x => hH.sdiff isClosed_closure) (fun K hK => ?_) f g
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp
  by_cases hKH : K ⊆ H
  swap
  · have e : {x : G | K ⊆ H \ closure {y | ∃ i, x ∈ c i ∧ p i x = y}} = ∅ :=
      eq_empty_of_forall_notMem fun x hx => hKH (Subset.trans hx sdiff_subset)
    rw [e]
    exact MeasurableSet.empty
  have e : {x : G | K ⊆ H \ closure {y | ∃ i, x ∈ c i ∧ p i x = y}} =
      ⋃ n : ℕ, ⋂ i, ((c i)ᶜ ∪ {x | 1 / ((n : ℝ) + 1) ≤ infDist (p i x) K}) := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, mem_iInter, mem_union, mem_compl_iff]
    constructor
    · intro h
      obtain ⟨δ, hδ, hδK⟩ := hK.exists_thickening_subset_open
        (isClosed_closure (s := {y | ∃ i, x ∈ c i ∧ p i x = y})).isOpen_compl
        (fun y hy => (h hy).2)
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
      refine ⟨n, fun i => or_iff_not_imp_left.2 fun hi => le_of_not_gt fun hlt => ?_⟩
      exact hδK (mem_thickening_iff_infDist_lt hne |>.2 (hlt.trans hn))
        (subset_closure ⟨i, not_not.1 hi, rfl⟩)
    · rintro ⟨n, hn⟩ y hy
      refine ⟨hKH hy, fun hyc => ?_⟩
      obtain ⟨_, ⟨i, hi, rfl⟩, hd⟩ := Metric.mem_closure_iff.1 hyc _
        (Nat.one_div_pos_of_nat (n := n) (α := ℝ))
      have h1 := infDist_le_dist_of_mem (x := p i x) hy
      rw [dist_comm] at h1
      exact absurd ((hn i).resolve_left (not_not.2 hi)) (not_le.2 (h1.trans_lt hd))
  rw [e]
  exact MeasurableSet.iUnion fun n => MeasurableSet.iInter fun i => (hc i).compl.union
    (measurableSet_le measurable_const ((continuous_infDist_pt K).measurable.comp (hp i)))

/-- The closed trace of a boundary line up to a time is read from its record. -/
theorem closure_linePast_trace (η : ℝ≥0 → ℂ) (ζ t : ℝ≥0∞) (ht : t ≤ ζ)
    (hc : ContinuousOn η {s : ℝ≥0 | (s : ℝ≥0∞) ≤ ζ}) :
    closure (η '' {s : ℝ≥0 | (s : ℝ≥0∞) ≤ t}) =
      closure (range fun q : ℚ≥0 => η (min (min ((q : ℝ≥0) : ℝ≥0∞) t) ζ).toNNReal) := by
  have hval : ∀ q : ℚ≥0, ((q : ℝ≥0) : ℝ≥0∞) ≤ t →
      η (min (min ((q : ℝ≥0) : ℝ≥0∞) t) ζ).toNNReal = η q := fun q hq => by
    rw [min_eq_left hq, min_eq_left (hq.trans ht), ENNReal.toNNReal_coe]
  apply Subset.antisymm
  · refine closure_minimal ?_ isClosed_closure
    rintro _ ⟨s, hs, rfl⟩
    rcases eq_or_ne s 0 with rfl | h0
    · refine subset_closure ⟨0, ?_⟩
      change η (min (min (((0 : ℚ≥0) : ℝ≥0) : ℝ≥0∞) t) ζ).toNNReal = η 0
      have h := hval 0 (by simp)
      rw [NNRat.cast_zero] at h ⊢
      exact h
    have hdense : s ∈ closure (Iio s ∩ range fun q : ℚ≥0 => (q : ℝ≥0)) := by
      refine Metric.mem_closure_iff.2 fun ε hε => ?_
      have hs0 : (0 : ℝ) < s := NNReal.coe_pos.2 (pos_iff_ne_zero.2 h0)
      obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn
        (show max ((s : ℝ) - ε) 0 < s from max_lt (by linarith) hs0)
      have hr0 : 0 ≤ r := by exact_mod_cast ((le_max_right _ _).trans_lt hr1).le
      have e : (((r.toNNRat : ℚ≥0) : ℝ≥0) : ℝ) = r := by
        have h := map_nnratCast NNReal.toRealHom r.toNNRat
        rw [NNReal.coe_toRealHom] at h
        rw [h, ← Rat.cast_nnratCast, Rat.coe_toNNRat r hr0]
      refine ⟨(r.toNNRat : ℝ≥0), ⟨?_, r.toNNRat, rfl⟩, ?_⟩
      · exact NNReal.coe_lt_coe.1 (by rw [e]; exact hr2)
      · rw [NNReal.dist_eq, e, abs_lt]
        have := (le_max_left _ _).trans_lt hr1
        constructor <;> linarith
    have hsζ : (s : ℝ≥0∞) ≤ ζ := le_trans hs ht
    have hw : ContinuousWithinAt η (Iio s ∩ range fun q : ℚ≥0 => (q : ℝ≥0)) s :=
      (hc s hsζ).mono fun u hu => (ENNReal.coe_le_coe.2 (le_of_lt hu.1)).trans hsζ
    refine closure_mono ?_ (hw.mem_closure_image hdense)
    rintro _ ⟨u, ⟨hu, q, rfl⟩, rfl⟩
    exact ⟨q, hval q ((ENNReal.coe_le_coe.2 (le_of_lt hu)).trans hs)⟩
  · refine closure_mono ?_
    rintro _ ⟨q, rfl⟩
    refine ⟨_, ?_, rfl⟩
    have h1 : min (min ((q : ℝ≥0) : ℝ≥0∞) t) ζ = min ((q : ℝ≥0) : ℝ≥0∞) t :=
      min_eq_left ((min_le_right _ _).trans ht)
    change ((min (min ((q : ℝ≥0) : ℝ≥0∞) t) ζ).toNNReal : ℝ≥0∞) ≤ t
    rw [h1, ENNReal.coe_toNNReal ((min_le_left _ _).trans_lt ENNReal.coe_lt_top).ne]
    exact min_le_right _ _

/-- **The mixture clause of the full statement**, from the mean which is read from the record. -/
theorem halfPlane_mixture {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (k : ℝ) {h M : Ω → HField} {p q N : ℕ} (z : Fin q → ℂ) (θ : Fin q → ℝ)
    (η : Fin p → Ω → ℝ≥0 → ℂ) (ζ : Fin p → Ω → ℝ≥0∞) (γ : Fin q → Ω → Ray)
    (ξ : Fin N → Fin p ⊕ Fin q) (σ : Fin N → Ω → ℝ≥0∞) (ρ : Fin N → Ω → ℝ) (w : Fin N → Bool)
    (hcont : ∀ i, ∀ᵐ ω ∂P, ContinuousOn (η i ω) {t : ℝ≥0 | (t : ℝ≥0∞) ≤ ζ i ω})
    (hfine : ∀ i, ∀ᵐ ω ∂P, N28_2Fin.Fine (around hWin (z i)) (γ i ω))
    (hσζ : ∀ j i, ξ j = .inl i → ∀ᵐ ω ∂P, σ j ω ≤ ζ i ω) :
    let rec₁ : Fin N → Ω → (ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ))) ⊕ (ℝ × (ℚ → ℂ)) := fun j ω =>
      Sum.elim (fun i => .inl (σ j ω, linePast (η i) (ζ i) (σ j ω) ω))
        (fun i => .inr (if w j then (0, rayWhole (z i) (γ i) k (θ i) ω)
          else (ρ j ω, rayPast (z i) (γ i) k (θ i) (ρ j ω) ω))) (ξ j)
    let record := fun ω j => rec₁ j ω
    let geo := fun ω j => Sum.map id (Prod.map id (fun f q => Complex.exp (f q))) (rec₁ j ω)
    let seen : Fin N → Ω → Set ℂ := fun j ω =>
      Sum.elim (fun i => lineSeen (η i) (σ j) ω)
        (fun i => if w j then rayAll (z i) (γ i) k (θ i) ω
          else raySeen (z i) (γ i) k (θ i) (ρ j) ω) (ξ j)
    let all : Ω → Set ℂ := fun ω => ⋃ j, seen j ω
    let rest : Ω → Set ℂ := fun ω => H \ all ω
    AEMeasurable record P → GreenGiven P (readSigma P record) h M rest →
      ∃ (J : Ω → (Fin N → ℤ))
        (K : (Fin N → (ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ))) ⊕ (ℝ × (ℚ → ℂ))) → Measure (Fin N → ℤ))
        (Mv : (Fin N → (ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ))) ⊕ (ℝ × (ℚ → ℂ))) × (Fin N → ℤ) → HField),
        Given P geo J K ∧ Measurable Mv ∧ (∀ᵐ ω ∂P, M ω = Mv (geo ω, J ω)) ∧
        ∀ ψ : HTest, condExp (readSigma P geo) P (fun ω => cis (h ω ψ)) =ᵐ[P]
          fun ω => ∑' a : Fin N → ℤ,
            ((K (geo ω) {a}).toReal : ℂ) *
              charGaussian (Mv (geo ω, a) ψ) (greenCov (rest ω) ψ ψ) := by
  intro rec₁ record geo seen all rest hrec hG
  -- the positions, the labels and the recovery of the record
  let T : (Fin N → (ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ))) ⊕ (ℝ × (ℚ → ℂ))) →
      (Fin N → (ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ))) ⊕ (ℝ × (ℚ → ℂ))) := fun r j =>
    Sum.map id (Prod.map id (fun f q => Complex.exp (f q))) (r j)
  let code : (Fin N → (ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ))) ⊕ (ℝ × (ℚ → ℂ))) → (Fin N → ℤ) := fun r j =>
    Sum.elim (fun _ => 0) (fun b => liftCode b.2) (r j)
  let Λ : (Fin N → (ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ))) ⊕ (ℝ × (ℚ → ℂ))) × (Fin N → ℤ) →
      (Fin N → (ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ))) ⊕ (ℝ × (ℚ → ℂ))) := fun x j =>
    Sum.map id (fun b => (b.1, liftOf b.2 (x.2 j))) (x.1 j)
  have hexp : Measurable fun (f : ℚ → ℂ) (q : ℚ) => Complex.exp (f q) :=
    measurable_pi_iff.2 fun q => Complex.measurable_exp.comp (measurable_pi_apply q)
  have hT : Measurable T := measurable_pi_iff.2 fun j =>
    (measurable_id.sumMap (measurable_id.prodMap hexp)).comp (measurable_pi_apply j)
  have hcode : Measurable code := measurable_pi_iff.2 fun j =>
    (Measurable.sumElim measurable_const (measurable_liftCode.comp measurable_snd)).comp
      (measurable_pi_apply j)
  have hΛ : Measurable Λ := measurable_from_prod_countable_left fun a => measurable_pi_iff.2 fun j =>
    (measurable_id.sumMap (measurable_fst.prodMk
      (measurable_liftOf.comp (measurable_snd.prodMk measurable_const)))).comp
      (measurable_pi_apply j)
  -- the points from which the traces are read
  let zj : Fin N → ℂ := fun j => Sum.elim (fun _ => 0) z (ξ j)
  let pt : Fin N × (ℚ≥0 ⊕ ℚ) → (Fin N → (ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ))) ⊕ (ℝ × (ℚ → ℂ))) → ℂ :=
    fun i g => Sum.elim
      (fun s => Sum.elim (fun a => a.2.2 s) (fun _ => 0) (g i.1))
      (fun t => Sum.elim (fun _ => 0) (fun b => zj i.1 + b.2 t) (g i.1)) i.2
  let c : Fin N × (ℚ≥0 ⊕ ℚ) → Set (Fin N → (ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ))) ⊕ (ℝ × (ℚ → ℂ))) :=
    fun i => (fun g => g i.1) ⁻¹' Sum.elim (fun _ => range Sum.inl)
      (fun t => Sum.inr '' {b | ¬ liftTail b.2 t}) i.2
  have hpt : ∀ i, Measurable (pt i) := by
    rintro ⟨j, s | t⟩
    · exact (Measurable.sumElim (f := fun a : ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ)) => a.2.2 s)
        (g := fun _ : ℝ × (ℚ → ℂ) => (0 : ℂ))
        ((measurable_pi_apply s).comp measurable_snd.snd) measurable_const).comp
        (measurable_pi_apply j)
    · exact (Measurable.sumElim (f := fun _ : ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ)) => (0 : ℂ))
        (g := fun b : ℝ × (ℚ → ℂ) => zj j + b.2 t) measurable_const
        (((measurable_pi_apply t).comp measurable_snd).const_add _)).comp (measurable_pi_apply j)
  have hc : ∀ i, MeasurableSet (c i) := by
    rintro ⟨j, s | t⟩
    · exact measurable_pi_apply j measurableSet_range_inl
    · exact measurable_pi_apply j (measurable_snd (measurableSet_liftTail t)).compl.inr_image
  let V : HTest → (Fin N → (ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ))) ⊕ (ℝ × (ℚ → ℂ))) → ℝ := fun ψ g =>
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
          simp only [record, rec₁, hj, Sum.elim_inl]
        have eg : geo ω j = .inl (σ j ω, linePast (η i) (ζ i) (σ j ω) ω) := by
          simp only [geo, rec₁, hj, Sum.elim_inl, Sum.map_inl, id_eq]
        have es : seen j ω = lineSeen (η i) (σ j) ω := by
          simp only [seen, hj, Sum.elim_inl]
        refine ⟨by simp only [Λ, eg, er, Sum.map_inl, id_eq], ?_⟩
        have eS : S j = range fun s : ℚ≥0 => (linePast (η i) (ζ i) (σ j ω) ω).2 s := by
          ext y
          simp only [S, c, pt, mem_ofPred_eq, mem_preimage, eg, Sum.exists, Sum.elim_inl,
            Sum.elim_inr, mem_range, Sum.inl.injEq, exists_eq, true_and, mem_image,
            reduceCtorEq, and_false, exists_false, false_and, or_false]
        rw [eS, es]
        exact (closure_linePast_trace (η i ω) (ζ i ω) (σ j ω) (hs j i hj) (hco i)).symm
      · set b : ℝ × (ℚ → ℂ) := if w j then (0, rayWhole (z i) (γ i) k (θ i) ω)
          else (ρ j ω, rayPast (z i) (γ i) k (θ i) (ρ j ω) ω) with hb
        have er : record ω j = .inr b := by
          simp only [record, rec₁, hj, Sum.elim_inr, hb]
        have eg : geo ω j = .inr (b.1, fun q => Complex.exp (b.2 q)) := by
          simp only [geo, rec₁, hj, Sum.elim_inr, Sum.map_inr, ← hb]
          rfl
        have es : seen j ω = if w j then rayAll (z i) (γ i) k (θ i) ω
            else raySeen (z i) (γ i) k (θ i) (ρ j) ω := by
          simp only [seen, hj, Sum.elim_inr]
        have hlr : Liftable b.2 ∧ seen j ω =
            closure ((fun q : ℚ => z i + Complex.exp (b.2 q)) ''
              {q | ¬ liftTail (fun q => Complex.exp (b.2 q)) q}) := by
          rcases hw : w j with _ | _
          · have eb : b.2 = rayPast (z i) (γ i) k (θ i) (ρ j ω) ω := by
              simp [hb, hw]
            have h2 := liftable_of_ray (z i) (γ i ω) k (θ i) (hf i) (Iic (ρ j ω))
              (fun t => min t (ρ j ω)) (continuous_id.min continuous_const)
              (fun _ _ h => min_le_min_right _ h)
              (fun t => show min t (ρ j ω) ≤ ρ j ω from min_le_right _ _)
              (fun _ h => min_eq_left h)
              (fun t ht s hts => by
                have h3 : ρ j ω ≤ t := (not_le.1 ht).le
                rw [min_eq_right h3, min_eq_right (h3.trans hts)])
              (fun _ _ h h' => le_trans h h') b.2 (fun q => by rw [eb]; rfl)
            refine ⟨h2.1, ?_⟩
            rw [es, hw, ← h2.2]
            simp only [Bool.false_eq_true, ite_false]
            rfl
          · have eb : b.2 = rayWhole (z i) (γ i) k (θ i) ω := by
              simp [hb, hw]
            have h2 := liftable_of_ray (z i) (γ i ω) k (θ i) (hf i) univ
              id continuous_id monotone_id (fun _ => mem_univ _) (fun _ _ => rfl)
              (fun t ht => absurd (mem_univ t) ht) (fun _ _ _ _ => mem_univ _) b.2
              (fun q => by rw [eb]; rfl)
            refine ⟨h2.1, ?_⟩
            rw [es, hw, ← h2.2]
            simp only [ite_true, inter_univ]
            rfl
        constructor
        · have ea : code (record ω) j = liftCode b.2 := by
            simp only [code, er, Sum.elim_inr]
          change Sum.map id (fun b => (b.1, liftOf b.2 (code (record ω) j))) (geo ω j) = record ω j
          rw [eg, er, ea, Sum.map_inr]
          exact congrArg Sum.inr (Prod.ext rfl (liftOf_code hlr.1))
        have eS : S j = (fun q : ℚ => z i + Complex.exp (b.2 q)) ''
            {q | ¬ liftTail (fun q => Complex.exp (b.2 q)) q} := by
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
  have hmix := mixture_of_labels (P := P) (h := h) (M := M) (rest := rest) record geo T hT
    (fun _ => rfl) (fun ω => code (record ω)) (hcode.comp_aemeasurable hrec) Λ hΛ hrec
    (hsample.mono fun _ h => h.1) V hV
    (fun ψ => hsample.mono fun ω hω => by
      change greenCov (H \ all ω) ψ ψ = greenCov (H \ closure _) ψ ψ
      rw [hω.2])
    hG
  obtain ⟨K, Mv, h1, h2, h3, h4⟩ := hmix
  exact ⟨fun ω => code (record ω), K, Mv, h1, h2, h3, h4⟩

/-- A boundary flow line is continuous up to its end time, almost surely. -/
theorem ae_line_continuous {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k : ℝ} {b : Steps} {h : Ω → HField} {x φ : ℝ} {η : Ω → ℝ≥0 → ℂ} {ζ : Ω → ℝ≥0∞}
    (hη : InteractingSLE.IsFlowLine k b.value b.changes x φ P h η ζ) :
    ∀ᵐ ω ∂P, ContinuousOn (η ω) {t : ℝ≥0 | (t : ℝ≥0∞) ≤ ζ ω} := by
  obtain ⟨_, _, W, _, _, _, _, _, htr⟩ := hη
  filter_upwards [htr] with ω hω
  have h1 := hω.2.1.add (continuousOn_const (c := (x : ℂ)))
  exact h1.congr fun t _ => by simp

/-- A sampled interior line satisfies the pointwise facts of a ray, almost surely. -/
theorem ae_ray_fine {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k θ : ℝ} {b : Steps} {h : Ω → HField} {z : ℂ} {γ : Ω → Ray} (hk : flowing k) (hb : b.valid)
    (hγ : RaySample (.proper hWin b.mean) (.flow k 0 0) P z θ h γ) :
    ∀ᵐ ω ∂P, N28_2Fin.Fine (around hWin z) (γ ω) :=
  N28_2Fin.ae_fine N22_1Fin.n22_1_of N23_1Fin.n23_1 (N26_1Fin.flow_good k hk) hk.2
    (N43_1Fin.half_fits hb) hγ

end IGBlueprint.PrintedIV

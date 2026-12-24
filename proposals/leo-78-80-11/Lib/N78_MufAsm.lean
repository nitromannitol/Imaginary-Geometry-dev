import IGBlueprint.Lib.N78_MufTri

/-!
# Node 78.1: `FreePieces` from the steps

The hits are made disjoint. On each of them the pair is drawn again from what is kept (`redraw_lintegral`), and the new crossing has free pieces (`LawStep`).
Where there is no hit there is no complete chamber, and nothing is to prove. The conditional laws are glued by `glue`, and `pieces_mean` takes the mean.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Muf
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.E3
open IGBlueprint.Lib.N78_Mok (full)

attribute [-instance] IGBlueprint.curveTopology

/-- Without complete chambers a law on ordered partners has free pieces. -/
theorem pieces_empty {p : PairParameters} {w : AnnularCut × Curve} {s : Bool} (h : full w.1 w.2 s = ∅) {κ : Measure Curve} [IsProbabilityMeasure κ]
    (ho : ∀ᵐ B ∂κ, w.1.ordered (if s then (w.2, B) else (B, w.2))) : Pieces p w s κ := by
  have hE : IsEmpty (full w.1 w.2 s) := by rw [h]; exact inferInstance
  refine ⟨ho, fun D hD => absurd (h ▸ hD) (notMem_empty D), ?_⟩
  exact iIndepFun.of_subsingleton

/-- The number of a hit. -/
def lv (n : ℕ) : ℕ := (Nat.unpair n).1
def ln (n : ℕ) : ℕ := (Nat.unpair n).2

/-- The hits, made disjoint. -/
def first (H : ℕ → Set (DirectedPair × (Ray × Ray))) (n : ℕ) : Set (DirectedPair × (Ray × Ray)) := H n \ ⋃ i ∈ Iio n, H i

theorem steps_free (hcov : CoverStep) (htw : TwinStep) (hlaw : LawStep) (hkm : KeptMeas) (hhm : HitMeas) : FreePieces := by
  intro p P hp hP u hu δ hm hf ht J hJ e S D htr j hU hH
  subst J
  have hC : StandardBorelSpace Curve := N56_3Fin.borel_curve
  have hCut : StandardBorelSpace AnnularCut := Root802.cut_standard
  have : IsProbabilityMeasure P := hP.1
  let _ := S.ms
  have := S.fin
  have := S.sb
  obtain ⟨κ, hκm, hκ⟩ := kernel_of_source N78_TrlFin.halfRayConv hp S
  set Pk := P ⊗ₘ κ with hPk
  set XG : S.Ω → DirectedPair × (Ray × Ray) := fun ω => (S.X ω, S.Γ ω) with hXG
  have hXGm : AEMeasurable XG S.μ := S.hX.prodMk S.hΓ
  have hXGl : S.μ.map XG = Pk := source_law S hκ
  obtain ⟨g, hg, hgc⟩ := N78_CrsFin.exists_cross
  -- the variables
  set wq : DirectedPair × (Ray × Ray) → AnnularCut × Curve := fun q => wOf e δ u D j q.1 q.2 with hwq
  have hred := red_aem (D := D) hp hP hu hm hf κ hκ
  have hwqm : AEMeasurable wq Pk :=
    (measurable_fst.prodMk ((measurable_pr j).comp measurable_snd.fst)).comp_aemeasurable hred
  set W : S.Ω → AnnularCut × Curve := fun ω => cxW j (S.trial δ u D ω) with hW
  set C : S.Ω → Curve := fun ω => cxC j (S.trial δ u D ω) with hCdef
  have hWm : AEMeasurable W S.μ := (measurable_cxW j).comp_aemeasurable htr
  have hCm : AEMeasurable C S.μ := (measurable_cxC j).comp_aemeasurable htr
  have hWq : ∀ ω, W ω = wq (XG ω) := fun ω => cxW_field j _ _ _
  set c : (AnnularCut × Curve) × DirectedPair → Curve := fun z => pr (g (z.1.1, z.2)) (!j) with hc
  have hcm : Measurable c := (measurable_pr (!j)).comp (hg.comp (measurable_fst.fst.prodMk measurable_snd))
  have hsel : ∀ x γ v, Succeeds e δ u D x γ → (trialMap e δ u D x γ v).crossing = g ((trialMap e δ u D x γ v).data, x) := fun x γ v h => by
    have a := (N78_CrsFin.trial_read hgc e δ u D x γ v ((test_iff x γ v).2 h)).2
    rwa [(suc_facts h v).2.2.2.2.2.2.2] at a
  -- the events
  set Suc : Set (DirectedPair × (Ray × Ray)) := {q | Succeeds e δ u D q.1 q.2} with hSuc
  have hSucm : NullMeasurableSet Suc Pk := by
    have a := hred.nullMeasurableSet_preimage (measurable_snd.snd (measurableSet_singleton true))
    refine a.congr (Eventually.of_forall fun q => propext ?_)
    exact test_iff q.1 q.2 0
  set H : ℕ → Set (DirectedPair × (Ray × Ray)) := fun n => {q | Hit e δ u D j (lv n) (ln n) q.1 q.2} with hHdef
  have hHm : ∀ n, NullMeasurableSet (H n) Pk := fun n => hhm p P hp hP u hu δ hm hf ht e D κ hκ j (lv n) (ln n)
  have hHS : ∀ n, H n ⊆ Suc := fun n q hq => hq.1
  have hfm : ∀ n, NullMeasurableSet (first H n) Pk := fun n =>
    (hHm n).diff (NullMeasurableSet.biUnion (to_countable _) fun i _ => hHm i)
  set Ev : ℕ → Set (DirectedPair × (Ray × Ray)) := fun n => Nat.casesOn n (Suc \ ⋃ i, H i) (first H) with hEq
  have hEqm : ∀ n, NullMeasurableSet (Ev n) Pk := fun n => by
    cases n with
    | zero => exact hSucm.diff (NullMeasurableSet.iUnion hHm)
    | succ n => exact hfm n
  have hEqS : ∀ n, Ev n ⊆ Suc := fun n => by
    cases n with
    | zero => exact sdiff_subset
    | succ n => exact sdiff_subset.trans (hHS n)
  have hEqd : Pairwise (Function.onFun Disjoint Ev) := by
    have a : ∀ i k, i < k → Disjoint (first H i) (first H k) := fun i k hik =>
      disjoint_left.2 fun q h1 h2 => h2.2 (mem_iUnion₂.2 ⟨i, hik, h1.1⟩)
    have b : ∀ k, Disjoint (Ev 0) (Ev (k + 1)) := fun k => disjoint_left.2 fun q h1 h2 => h1.2 (mem_iUnion.2 ⟨k, h2.1⟩)
    intro i k hik
    cases i with
    | zero => cases k with
      | zero => exact absurd rfl hik
      | succ k => exact b k
    | succ i => cases k with
      | zero => exact (b i).symm
      | succ k =>
        rcases lt_or_gt_of_ne (fun h : i = k => hik (congrArg _ h)) with h | h
        · exact a i k h
        · exact (a k i h).symm
  have hEqU : ⋃ n, Ev n = Suc := by
    refine Subset.antisymm (iUnion_subset hEqS) fun q hq => ?_
    by_cases h : ∃ n, q ∈ H n
    · refine mem_iUnion.2 ⟨Nat.find h + 1, Nat.find_spec h, fun h2 => ?_⟩
      obtain ⟨i, hi, hqi⟩ := mem_iUnion₂.1 h2
      exact Nat.find_min h hi hqi
    · exact mem_iUnion.2 ⟨0, hq, fun h2 => h (mem_iUnion.1 h2)⟩
  -- the good points
  have hlaw' : ∀ᵐ x ∂P, ∀ n : ℕ, _ := ae_all_iff.2 fun n : ℕ => hlaw p P hp hP u hu j (lv n) (ln n)
  choose G hG hGt using fun n : ℕ => htw p P hp hP u hu δ ht e D j (lv n) (ln n)
  set G' : Set DirectedPair := {x | (∀ n, x ∈ G n) ∧ κ x = (auxLaw p e x false).prod (auxLaw p e x true)} with hG'
  have hG'a : ∀ᵐ x ∂P, x ∈ G' := by
    filter_upwards [ae_all_iff.2 hG, hκ] with x a b using ⟨a, b⟩
  have hkept : ∀ n : ℕ, AEMeasurable (kept j (u - (lv n : ℝ)) (ln n)) P := fun n => hkm p P hp hP u hu j (lv n) (ln n)
  have twin : ∀ n, ∀ x ∈ G', ∀ y ∈ G', kept j (u - (lv n : ℝ)) (ln n) x = kept j (u - (lv n : ℝ)) (ln n) y → ∀ γ, (x, γ) ∈ first H n →
      (y, γ) ∈ first H n ∧ wq (y, γ) = wq (x, γ) ∧ κ y = κ x := by
    intro n x hx y hy hxy γ hq
    obtain ⟨a1, a2, a3⟩ := hGt n x (hx.1 n) y (hy.1 n) hxy γ hq.1
    refine ⟨⟨a1, fun h2 => hq.2 ?_⟩, a2, by rw [hx.2, hy.2, a3, a3]⟩
    obtain ⟨i, hi, h3⟩ := mem_iUnion₂.1 h2
    exact mem_iUnion₂.2 ⟨i, hi, hit_move a1.1 hq.1.1 a2.symm (congrArg Prod.fst hxy) h3⟩
  -- the kernels
  set V : ℕ → S.Ω → (Curve × Curve × Curve) × Curve := fun n => Nat.casesOn n (fun ω => (default, C ω))
    fun n ω => (kept j (u - (lv n : ℝ)) (ln n) (S.X ω), default) with hV
  let R (n : ℕ) : Kernel ((AnnularCut × Curve) × ((Curve × Curve × Curve) × Curve)) DirectedPair :=
    (redraw P j (u - (lv n : ℝ)) (ln n)).comap (fun z => z.2.1) measurable_snd.fst
  have hRm : ∀ n, IsMarkovKernel (R n) := fun n => by
    have : IsMarkovKernel (redraw P j (u - (lv n : ℝ)) (ln n)) := by unfold redraw; infer_instance
    exact Kernel.IsMarkovKernel.comap _ measurable_snd.fst
  have hf' : Measurable fun z : ((AnnularCut × Curve) × ((Curve × Curve × Curve) × Curve)) × DirectedPair => c (z.1.1, z.2) :=
    hcm.comp (measurable_fst.fst.prodMk measurable_snd)
  let Q : ℕ → Kernel ((AnnularCut × Curve) × ((Curve × Curve × Curve) × Curve)) Curve := fun n => Nat.casesOn n
    (Kernel.deterministic (fun z : (AnnularCut × Curve) × ((Curve × Curve × Curve) × Curve) => z.2.2) measurable_snd.snd) fun n => pushK (R n) hf'
  have hQ : ∀ n, IsMarkovKernel (Q n) := fun n => by
    cases n with
    | zero => exact inferInstanceAs (IsMarkovKernel (Kernel.deterministic _ _))
    | succ n => exact pushK_markov (R n) hf'
  -- the source on success
  set Su : Set S.Ω := XG ⁻¹' Suc with hSu
  have hSum : NullMeasurableSet Su S.μ := null_pull hXGm (hXGl ▸ hSucm)
  set M := S.μ.restrict Su with hM
  have hEm : ∀ n, NullMeasurableSet (XG ⁻¹' Ev n) S.μ := fun n => null_pull hXGm (hXGl ▸ hEqm n)
  have hMr : ∀ n, M.restrict (XG ⁻¹' Ev n) = S.μ.restrict (XG ⁻¹' Ev n) := fun n =>
    Measure.restrict_restrict_of_subset (preimage_mono (hEqS n))
  have hWM : AEMeasurable W M := hWm.restrict
  have hCM : AEMeasurable C M := hCm.restrict
  have hσ : onSuccess (S.R δ u D) = M.map (S.trial δ u D) := by
    have a : S.trial δ u D ⁻¹' {x | x.test = true} = Su := by
      ext ω; exact test_iff _ _ _
    show (S.μ.map (S.trial δ u D)).restrict {x | x.test = true} = _
    rw [Measure.restrict_map_of_aemeasurable htr N78_CrsFin.test_meas, a]
  have hσω : ∀ {q : OuterTrial → Prop}, (∀ᵐ x ∂onSuccess (S.R δ u D), q x) → ∀ᵐ ω ∂S.μ, ω ∈ Su → q (S.trial δ u D ω) := fun h => by
    rw [hσ] at h
    exact (ae_restrict_iff'₀ hSum).1 (ae_of_ae_map htr.restrict h)
  have hσW : (onSuccess (S.R δ u D)).map (cxW j) = M.map W := by
    rw [hσ, AEMeasurable.map_map_of_aemeasurable (measurable_cxW j).aemeasurable htr.restrict]; rfl
  have hheld : ∀ᵐ x ∂onSuccess (S.R δ u D), CutHeld p j (cxW j x) := (ae_of_ae_map (measurable_cxW j).aemeasurable hH).mono fun x h => h.1
  have hPω : ∀ {q : DirectedPair → Prop}, (∀ᵐ x ∂P, q x) → ∀ᵐ ω ∂S.μ, q (S.X ω) := fun h => by
    rw [← S.law] at h
    exact ae_of_ae_map S.hX h
  have kV : ∀ n, AEMeasurable (V n) (M.restrict (XG ⁻¹' Ev n)) := fun n => by
    rw [hMr n]
    cases n with
    | zero => exact aemeasurable_const.prodMk hCm.restrict
    | succ n =>
      refine AEMeasurable.prodMk ?_ aemeasurable_const
      exact (AEMeasurable.comp_aemeasurable (g := kept j (u - (lv n : ℝ)) (ln n)) (S.law.symm ▸ hkept n) S.hX).restrict
  have kI : ∀ n, ∀ Φ : (AnnularCut × Curve) × Curve → ℝ≥0∞, Measurable Φ → ∫⁻ ω in XG ⁻¹' Ev n, Φ (W ω, C ω) ∂M =
      ∫⁻ ω in XG ⁻¹' Ev n, ∫⁻ b, Φ (W ω, b) ∂Q n (W ω, V n ω) ∂M := fun n Φ hΦ => by
    rw [hMr n]
    cases n with
    | zero =>
      refine lintegral_congr fun ω => ?_
      have hs : Measurable fun b : Curve => Φ (W ω, b) := hΦ.comp measurable_prodMk_left
      exact (lintegral_dirac' (C ω) hs).symm
    | succ n =>
      have hΨ : Measurable fun z : (AnnularCut × Curve) × DirectedPair => Φ (z.1, c z) := hΦ.comp (measurable_fst.prodMk hcm)
      have a := redraw_lintegral (κ := κ) (hkept n) hG'a (hfm n) (R := wq) hwqm.restrict (twin n) hΨ
      have hin : Measurable fun z : (AnnularCut × Curve) × (Curve × Curve × Curve) =>
          ∫⁻ y, Φ (z.1, c (z.1, y)) ∂redraw P j (u - (lv n : ℝ)) (ln n) z.2 := by
        have : IsMarkovKernel (redraw P j (u - (lv n : ℝ)) (ln n)) := by unfold redraw; infer_instance
        exact (hΨ.comp (measurable_fst.fst.prodMk measurable_snd)).lintegral_kernel_prod_right'
          (κ := (redraw P j (u - (lv n : ℝ)) (ln n)).comap (fun z : (AnnularCut × Curve) × (Curve × Curve × Curve) => z.2) measurable_snd)
      have hfst : AEMeasurable (fun q : DirectedPair × (Ray × Ray) => kept j (u - (lv n : ℝ)) (ln n) q.1) Pk := by
        have h1 : AEMeasurable (kept j (u - (lv n : ℝ)) (ln n)) (Pk.map Prod.fst) := by
          rw [show Pk.map Prod.fst = P from Measure.fst_compProd P κ]; exact hkept n
        exact h1.comp_aemeasurable measurable_fst.aemeasurable
      have b1 := lintegral_pull (μ := S.μ) hXGm (E := first H n) (hXGl ▸ hfm n) (g := fun q => Φ (wq q, c (wq q, q.1))) (by
        rw [hXGl]
        exact (hΨ.comp_aemeasurable (hwqm.prodMk measurable_fst.aemeasurable)).restrict)
      have b2 := lintegral_pull (μ := S.μ) hXGm (E := first H n) (hXGl ▸ hfm n)
        (g := fun q => ∫⁻ y, Φ (wq q, c (wq q, y)) ∂redraw P j (u - (lv n : ℝ)) (ln n) (kept j (u - (lv n : ℝ)) (ln n) q.1)) (by
        rw [hXGl]
        exact (hin.comp_aemeasurable (hwqm.prodMk hfst)).restrict)
      rw [hXGl] at b1 b2
      have c1 : ∫⁻ ω in XG ⁻¹' first H n, Φ (W ω, C ω) ∂S.μ = ∫⁻ ω in XG ⁻¹' first H n, Φ (wq (XG ω), c (wq (XG ω), (XG ω).1)) ∂S.μ := by
        refine lintegral_congr_ae ((ae_restrict_mem₀ (hEm (n + 1))).mono fun ω hω => ?_)
        have h1 : C ω = c (W ω, S.X ω) := congrArg (fun B : DirectedPair => pr B (!j)) (hsel (S.X ω) (S.Γ ω) (S.U ω) (hEqS (n + 1) hω))
        show Φ (W ω, C ω) = Φ (wq (XG ω), c (wq (XG ω), S.X ω))
        rw [h1, hWq ω]
      refine c1.trans (b1.trans (a.trans (b2.symm.trans (lintegral_congr fun ω => ?_))))
      have h2 : Measurable fun b : Curve => Φ (W ω, b) := hΦ.comp measurable_prodMk_left
      have h3 := lintegral_map (μ := redraw P j (u - (lv n : ℝ)) (ln n) (kept j (u - (lv n : ℝ)) (ln n) (S.X ω))) h2
        (g := fun y => c (W ω, y)) (hcm.comp measurable_prodMk_left)
      refine Eq.trans ?_ h3.symm
      show ∫⁻ y, Φ (wq (XG ω), c (wq (XG ω), y)) ∂_ = _
      rw [← hWq ω]
  have kG : ∀ n, ∀ᵐ ω ∂M.restrict (XG ⁻¹' Ev n), Pieces p (W ω) (!j) (Q n (W ω, V n ω)) := fun n => by
    rw [hMr n]
    cases n with
    | zero =>
      have h1 := hσω hheld
      have h2 : ∀ᵐ ω ∂S.μ, ω ∈ Su → j = true → (S.trial δ u D ω).data.outer.region ⊆ pt '' Metric.ball 0 1 := by
        by_cases hj : j = true
        · exact (hσω (hU hj)).mono fun ω h a _ => h a
        · exact Eventually.of_forall fun ω _ a => absurd a hj
      have h3 := hPω (hcov p P hp hP u hu δ ht e D j)
      filter_upwards [ae_restrict_mem₀ (hEm 0), ae_restrict_of_ae h1, ae_restrict_of_ae h2, ae_restrict_of_ae h3] with ω a1 a2 a3 a4
      have hs : Succeeds e δ u D (S.X ω) (S.Γ ω) := a1.1
      obtain ⟨-, -, -, -, D₀, hD₀, hD₁⟩ := a2 hs
      have ho : (S.trial δ u D ω).data.outer = obs e δ (S.X ω) (S.Γ ω) := (suc_facts hs _).1
      have hW0 : wOf e δ u D j (S.X ω) (S.Γ ω) = W ω := (hWq ω).symm
      rcases a4 (S.Γ ω) hs (fun hj => ho ▸ a3 hs hj) (by rw [hW0]; exact ⟨D₀, hD₀, hD₁⟩) with h | ⟨k, m, h⟩
      · rw [hW0] at h
        have hcr := (suc_facts hs (S.U ω)).2.2.2.2.2.2.1.1.1
        have hdir : IsProbabilityMeasure (Measure.dirac (C ω)) := Measure.dirac.isProbabilityMeasure
        refine pieces_empty (κ := Measure.dirac (C ω)) h ?_
        rw [ae_dirac_eq]
        show (W ω).1.ordered (if (!j) then ((W ω).2, C ω) else (C ω, (W ω).2))
        have e1 : (if (!j) then ((W ω).2, C ω) else (C ω, (W ω).2) : DirectedPair) = (S.trial δ u D ω).crossing := by
          cases j <;> rfl
        rw [e1]
        exact hcr
      · refine absurd (mem_iUnion.2 ⟨Nat.pair k m, ?_⟩) a1.2
        show Hit e δ u D j (lv (Nat.pair k m)) (ln (Nat.pair k m)) (S.X ω) (S.Γ ω)
        rw [lv, ln, Nat.unpair_pair]
        exact h
    | succ n =>
      have h1 := hPω hlaw'
      have h2 := hPω hG'a
      have h3 := hPω (ae_of_ae_map (hkept n) (redraw_same (hkept n) hG'a))
      filter_upwards [ae_restrict_mem₀ (hEm (n + 1)), ae_restrict_of_ae h1, ae_restrict_of_ae h2, ae_restrict_of_ae h3, ae_restrict_of_ae (hσω hheld)]
        with ω a1 a2 a3 a4 a5
      have hh : Hit e δ u D j (lv n) (ln n) (S.X ω) (S.Γ ω) := a1.1
      obtain ⟨hs, hk, hb, hmi, D₀, hD₀, hD₁, hD₂⟩ := hh
      obtain ⟨f1, f2, f3, f4, f5, f6, f7, -⟩ := suc_facts hs 0
      rw [hk] at f2 f3
      have a6 : CutHeld p j (wq (XG ω)) := hWq ω ▸ a5 (hEqS (n + 1) a1)
      show Pieces p (W ω) (!j) ((redraw P j (u - (lv n : ℝ)) (ln n) (kept j (u - (lv n : ℝ)) (ln n) (S.X ω))).map fun y => c (W ω, y))
      rw [hWq ω]
      refine a2 n _ (trialMap e δ u D (S.X ω) (S.Γ ω) 0).crossing f2 f3 f4 f5 f6 f7 a6 (fun hj => f1.symm ▸ hb hj) hmi D₀ hD₀ hD₁ hD₂ _ (hcm.comp measurable_prodMk_left) ?_
      refine a4.mono fun y hy => ?_
      obtain ⟨b1, b2, -⟩ := twin n _ a3 y hy.2 hy.1.symm (S.Γ ω) a1
      have hsy : Succeeds e δ u D y (S.Γ ω) := b1.1.1
      have g7 := (suc_facts hsy 0).2.2.2.2.2.2.1
      have i1 : (trialMap e δ u D y (S.Γ ω) 0).data = (wq (XG ω)).1 := congrArg Prod.fst b2
      refine ⟨(trialMap e δ u D y (S.Γ ω) 0).crossing, ?_, congrArg Prod.snd b2, ?_⟩
      · rw [i1] at g7; exact g7
      · have i2 := hsel y (S.Γ ω) 0 hsy
        rw [i1] at i2
        exact congrArg (fun B : DirectedPair => pr B (!j)) i2.symm
  have kM : ∀ᵐ w ∂M.map W, ∀ (L : Measure (ℕ × ((Curve × Curve × Curve) × Curve))) [IsProbabilityMeasure L]
      (K : Kernel (ℕ × ((Curve × Curve × Curve) × Curve)) Curve) [IsMarkovKernel K], (∀ᵐ v ∂L, Pieces p w (!j) (K v)) → Pieces p w (!j) (L.bind K) := by
    rw [← hσW]
    filter_upwards [hH] with w hw L _ K _ h
    exact pieces_mean hw.1.1 hw.1.2.1 h
  have kU : M.restrict (⋃ n, XG ⁻¹' Ev n) = M := by
    rw [← preimage_iUnion, hEqU]
    exact Measure.restrict_restrict_of_subset Subset.rfl
  have key : ∃ K : AnnularCut × Curve → Measure Curve, Given M W C K ∧ ∀ᵐ w ∂M.map W, Pieces p w (!j) (K w) := by
    have stdU : StandardBorelSpace ((Curve × Curve × Curve) × Curve) := inferInstance
    exact @glue S.Ω (AnnularCut × Curve) ((Curve × Curve × Curve) × Curve) Curve _ _ _ _ _ stdU _ _ M inferInstance W hWM C hCM (fun n => XG ⁻¹' Ev n)
      (fun n => (hEm n).mono_ac Measure.restrict_le_self.absolutelyContinuous) (fun i k hik => (hEqd hik).preimage XG) kU V kV Q hQ kI
      (fun w κ => Pieces p w (!j) κ) kG kM
  obtain ⟨K, hK, hKp⟩ := key
  refine ⟨K, given_transfer hK (measurable_cxW j).aemeasurable (measurable_cxC j).aemeasurable ?_, hσW ▸ hKp⟩
  rw [hσ, AEMeasurable.map_map_of_aemeasurable ((measurable_cxW j).prodMk (measurable_cxC j)).aemeasurable htr.restrict]
  rfl

end IGBlueprint.Lib.N78_Muf

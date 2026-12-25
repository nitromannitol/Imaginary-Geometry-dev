import IGBlueprint.Lib.PrintedP4BdryTipDef
import IGBlueprint.Lib.PrintedP4UnionFreeManyAll
import IGBlueprint.Lib.PrintedP4UnionCont

/-!
# The stop of a boundary line is read away from the other lines

On the event that the other traces miss a disk, the stop of a boundary line among several stopped
and whole flow lines is determined by the field away from a smaller disk together with the past of its
own line. The induction over the stops is the one used for the free tip of an interior line.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical NNReal ENNReal NNRat Real
open InteractingSLE InteractingSLE.Restart InteractingSLE.Sec6 IGBlueprint.Lib
open LQGMetric (DistOn TestOn)

namespace IGBlueprint.PrintedIV.BdryTip

open IGBlueprint.PrintedIV
open IGBlueprint.PrintedIV.LineLocal (exists_factor aeSigma)

/-- A time cut at `u` is the infimum of the rational times up to `u` which are after it. -/
theorem min_iInf_nnrat_le {a u : ℝ≥0∞} {c : ℚ≥0 → Prop}
    (hc : ∀ n : ℚ≥0, ((n : ℝ≥0) : ℝ≥0∞) ≤ u → (c n ↔ a ≤ ((n : ℝ≥0) : ℝ≥0∞))) (ha : a ≤ u) :
    min (⨅ n : ℚ≥0, if ((n : ℝ≥0) : ℝ≥0∞) ≤ u ∧ c n then ((n : ℝ≥0) : ℝ≥0∞) else ⊤) u = a := by
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun d hd => ?_)
    (le_min (le_iInf fun n => ?_) ha)
  · rcases le_or_gt u d with h1 | h1
    · exact (min_le_right _ _).trans h1
    obtain ⟨v, hv0, h2, h3⟩ := ENNReal.lt_iff_exists_rat_btwn.1 hd
    have e : ((v.toNNRat : ℝ≥0) : ℝ≥0∞) = (Real.toNNReal v : ℝ≥0∞) := by
      have h4 : ((v.toNNRat : ℚ≥0) : ℚ) = v := Rat.coe_toNNRat v hv0
      congr 1
      apply NNReal.eq
      have h6 := map_nnratCast NNReal.toRealHom (Rat.toNNRat v)
      rw [← Rat.cast_nnratCast, h4] at h6
      rw [Real.coe_toNNReal _ (by exact_mod_cast hv0)]
      exact h6
    rw [← e] at h2 h3
    have h5 := (h3.trans h1).le
    refine (min_le_left _ _).trans (iInf_le_of_le v.toNNRat ?_)
    rw [if_pos ⟨h5, (hc _ h5).2 h2.le⟩]
    exact h3.le
  · split_ifs with h
    · exact (hc n h.1).1 h.2
    · exact le_top

open UnionFreeMany in
/-- **The stop of a boundary line is read from the field away from a disk and its own past.** -/
theorem stop_local {Ω : Type} [MeasurableSpace Ω] {p q N : ℕ} (P : Measure Ω)
    [IsProbabilityMeasure P] (k : ℝ) (hk : flowing k) (b : Steps) (hb : b.valid)
    (h : Ω → HField) (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes)
    (hlaw : HasLawOn P h b.law) (x φ : Fin p → ℝ) (z : Fin q → ℂ) (θ : Fin q → ℝ)
    (η : Fin p → Ω → ℝ≥0 → ℂ) (ζ : Fin p → Ω → ℝ≥0∞) (γ : Fin q → Ω → Ray)
    (hη : ∀ i, InteractingSLE.IsFlowLine k b.value b.changes (x i) (φ i) P h (η i) (ζ i))
    (hγ : ∀ i, RaySample (.proper hWin b.mean) (.flow k 0 0) P (z i) (θ i) h (γ i))
    (ξ : Fin N → Fin p ⊕ Fin q) (σ : Fin N → Ω → ℝ≥0∞) (ρ : Fin N → Ω → ℝ) (wh : Fin N → Bool)
    (hσζ : ∀ j i, ξ j = .inl i → ∀ᵐ ω ∂P, σ j ω ≤ ζ i ω)
    (hord1 : ∀ j i, ξ j = .inl i → ∀ t : ℝ≥0∞, Known P
      (observed (fun ω => ((fun l : {l : Fin N // l < j} => fullRec η ζ z γ k θ ξ σ ρ wh l.1 ω),
        linePast (η i) (ζ i) t ω))) {ω | σ j ω ≤ t})
    (hord2 : ∀ j i, ξ j = .inr i → wh j = false → ∀ t : ℝ, Known P
      (observed (fun ω => ((fun l : {l : Fin N // l < j} => fullRec η ζ z γ k θ ξ σ ρ wh l.1 ω),
        rayPast (z i) (γ i) k (θ i) t ω))) {ω | ρ j ω ≤ t})
    (hmonoσ : ∀ (j l : Fin N) (i : Fin p), j < l → ξ j = .inl i → ξ l = .inl i →
      ∀ᵐ ω ∂P, σ j ω ≤ σ l ω)
    (j : Fin N) (i : Fin p) (hj : ξ j = .inl i)
    (c : ℂ) (t r : ℝ) (ht : 0 < t) (htr : t < r) (hr : r < c.im) (u : ℝ≥0∞) :
    ∃ F : Set (Fld (win (points hWin \ Metric.closedBall c t)) × (ℝ≥0∞ × (ℚ≥0 → ℂ))),
      MeasurableSet F ∧
      ∀ᵐ ω ∂P, Disjoint (otherSeenBdry η z γ k θ ξ σ ρ wh i ω) (Metric.ball c r) →
        (σ j ω ≤ u ↔ (restrictField (win (points hWin \ Metric.closedBall c t)) (h ω),
          linePast (η i) (ζ i) u ω) ∈ F) := by

  have hline : ∀ i, LineReads P b h (η i) (ζ i) := fun i u₀ hu₀ U hUH G hGm hd =>
    line_read P k (x i) (φ i) hk b hb h hh (η i) (ζ i) (hη i) u₀ hu₀ U hUH G hGm hd
  have hray : ∀ i, RayReads P h (z i) (γ i) := fun i u₀ W hW G hd =>
    ray_read P k (θ i) hk b hb h hlaw u₀ (z i) (γ i) (hγ i) W (hγ i).1 hW G hd
  have hS : ∀ i', ∀ᵐ ω ∂P, UnionFree.Sound (.flow k 0 0) (around hWin (z i')) (γ i' ω) :=
    fun i' => UnionFree.ae_sound hk hb (hγ i')
  -- the earlier stops of the line `i` are before the stop `j`
  have hmo : ∀ᵐ ω ∂P, ∀ l, l ≤ j → ξ l = .inl i → σ l ω ≤ σ j ω := by
    refine ae_all_iff.2 fun l => ?_
    by_cases hl : l < j ∧ ξ l = .inl i
    · filter_upwards [hmonoσ l j i hl.1 hl.2 hj] with ω h1 _ _
      exact h1
    · refine ae_of_all _ fun ω h1 h2 => ?_
      rcases h1.lt_or_eq with h3 | h3
      · exact absurd ⟨h3, h2⟩ hl
      · rw [h3]
  obtain ⟨s, hts, hsr⟩ := exists_between htr
  have hsc : s < c.im := hsr.trans hr
  have hball : Metric.closedBall c s ⊆ Metric.ball c r := Metric.closedBall_subset_ball hsr
  choose Pb hPb hbf using fun i' => line_far P k (x i') (φ i') b hb h hh (η i') (ζ i') (hη i')
    (hline i') c t s ht hts hsc
  choose Tr Lr hTr hLr hrf using fun i' =>
    ray_far P b hb h hh (z i') (γ i') (hray i') c t s ht hts hsc
  -- one step: the record of the stop `l` from the earlier records
  have step : ∀ l : Fin N, ∃ g : (Fin N → (ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ))) ⊕ (ℝ × (ℚ → ℂ))) ×
      (Fld (win (points hWin \ Metric.closedBall c t)) × (ℝ≥0∞ × (ℚ≥0 → ℂ))) →
        (ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ))) ⊕ (ℝ × (ℚ → ℂ)), Measurable g ∧
      ∃ flag : Set ((Fin N → (ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ))) ⊕ (ℝ × (ℚ → ℂ))) ×
        (Fld (win (points hWin \ Metric.closedBall c t)) × (ℝ≥0∞ × (ℚ≥0 → ℂ)))), MeasurableSet
            flag ∧
      ∀ᵐ ω ∂P, Disjoint (otherSeenBdry η z γ k θ ξ σ ρ wh i ω) (Metric.ball c r) →
        ∀ A : Fin N → (ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ))) ⊕ (ℝ × (ℚ → ℂ)),
          (∀ l' < l, A l' = fullRec η ζ z γ k θ ξ σ ρ wh l' ω) →
          let y := (restrictField (win (points hWin \ Metric.closedBall c t)) (h ω),
            linePast (η i) (ζ i) u ω)
          (ξ l = .inl i → ((A, y) ∈ flag ↔ σ l ω ≤ u)) ∧
            ((ξ l = .inl i → σ l ω ≤ u) → g (A, y) = fullRec η ζ z γ k θ ξ σ ρ wh l ω) := by
    intro l
    have hres : Measurable fun w : (Fin N → (ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ))) ⊕ (ℝ × (ℚ → ℂ))) ×
        (Fld (win (points hWin \ Metric.closedBall c t)) × (ℝ≥0∞ × (ℚ≥0 → ℂ))) =>
          fun l' : {l' : Fin N // l' < l} => w.1 l'.1 :=
      measurable_pi_iff.2 fun l' => (measurable_pi_apply _).comp measurable_fst
    have hfar : Measurable fun w : (Fin N → (ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ))) ⊕ (ℝ × (ℚ → ℂ))) ×
        (Fld (win (points hWin \ Metric.closedBall c t)) × (ℝ≥0∞ × (ℚ≥0 → ℂ))) => w.2.1 :=
      measurable_fst.comp measurable_snd
    have hown : Measurable fun w : (Fin N → (ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ))) ⊕ (ℝ × (ℚ → ℂ))) ×
        (Fld (win (points hWin \ Metric.closedBall c t)) × (ℝ≥0∞ × (ℚ≥0 → ℂ))) => w.2.2 :=
      measurable_snd.comp measurable_snd
    -- the trace of this stop misses the disk
    have hmiss : ∀ ω, ξ l ≠ .inl i →
        Disjoint (otherSeenBdry η z γ k θ ξ σ ρ wh i ω) (Metric.ball c r) →
        Disjoint (fullSeen η z γ k θ ξ σ ρ wh l ω) (Metric.ball c r) := fun ω hl hdis =>
      hdis.mono_left (subset_iUnion₂ (s := fun l (_ : ξ l ≠ .inl i) =>
        fullSeen η z γ k θ ξ σ ρ wh l ω) l hl)
    rcases hξ : ξ l with i' | i'
    · -- a boundary line
      by_cases hi : i' = i
      · -- an earlier stop of the line `i` itself
        subst hi
        have hC : ∀ n : ℚ≥0, ∃ C : Set (({l' : Fin N // l' < l} →
              (ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ))) ⊕ (ℝ × (ℚ → ℂ))) × (ℝ≥0∞ × (ℚ≥0 → ℂ))),
            MeasurableSet C ∧ ∀ᵐ ω ∂P, (σ l ω ≤ ((n : ℝ≥0) : ℝ≥0∞) ↔
              ((fun l' : {l' : Fin N // l' < l} => fullRec η ζ z γ k θ ξ σ ρ wh l'.1 ω),
                linePast (η i') (ζ i') ((n : ℝ≥0) : ℝ≥0∞) ω) ∈ C) := fun n => by
          obtain ⟨B, ⟨C, hC, rfl⟩, hB⟩ := hord1 l i' hξ ((n : ℝ≥0) : ℝ≥0∞)
          exact ⟨C, hC, hB⟩
        choose C hCm hC using hC
        set c' : ℚ≥0 → (Fin N → (ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ))) ⊕ (ℝ × (ℚ → ℂ))) ×
            (Fld (win (points hWin \ Metric.closedBall c t)) × (ℝ≥0∞ × (ℚ≥0 → ℂ))) → Prop := fun n
                w =>
          ((fun l' : {l' : Fin N // l' < l} => w.1 l'.1),
            pastCut ((n : ℝ≥0) : ℝ≥0∞) w.2.2) ∈ C n with hc'
        obtain ⟨Bu, ⟨Cu, hCu, rfl⟩, hCue⟩ := hord1 l i' hξ u
        set S : (Fin N → (ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ))) ⊕ (ℝ × (ℚ → ℂ))) ×
            (Fld (win (points hWin \ Metric.closedBall c t)) × (ℝ≥0∞ × (ℚ≥0 → ℂ))) → ℝ≥0∞ := fun w
                =>
          min (⨅ n : ℚ≥0, if ((n : ℝ≥0) : ℝ≥0∞) ≤ u ∧ c' n w then ((n : ℝ≥0) : ℝ≥0∞) else ⊤) u
          with hSdef
        have hSm : Measurable S := by
          refine (Measurable.iInf fun n =>
            Measurable.ite ?_ measurable_const measurable_const).min measurable_const
          have h1 : MeasurableSet {w | c' n w} :=
            (hres.prodMk (measurable_pastCut.comp (measurable_const.prodMk hown))) (hCm n)
          by_cases hn : ((n : ℝ≥0) : ℝ≥0∞) ≤ u
          · simpa only [hn, true_and] using h1
          · simp only [hn, false_and, setOf_false, MeasurableSet.empty]
        refine ⟨fun w => .inl (S w, pastCut (S w) w.2.2), measurable_inl.comp
          (hSm.prodMk (measurable_pastCut.comp (hSm.prodMk hown))),
          {w | ((fun l' : {l' : Fin N // l' < l} => w.1 l'.1), w.2.2) ∈ Cu},
          (hres.prodMk hown) hCu, ?_⟩
        filter_upwards [ae_all_iff.2 hC, hCue,
          ae_pastCut P k (x i') (φ i') b h (η i') (ζ i') (hη i')] with ω h2 h3 hcut _ A hA y
        have hA' : (fun l' : {l' : Fin N // l' < l} => A l'.1) =
            fun l' : {l' : Fin N // l' < l} => fullRec η ζ z γ k θ ξ σ ρ wh l'.1 ω :=
          funext fun l' => hA _ l'.2
        refine ⟨fun _ => ?_, fun hu => ?_⟩
        · show ((fun l' : {l' : Fin N // l' < l} => A l'.1), y.2) ∈ Cu ↔ _
          rw [hA']
          exact h3.symm
        have hu' : σ l ω ≤ u := hu rfl
        have hSe : S (A, y) = σ l ω := by
          refine min_iInf_nnrat_le (c := fun n => c' n (A, y)) (fun n hn => ?_) hu'
          show ((fun l' : {l' : Fin N // l' < l} => A l'.1), pastCut _ y.2) ∈ C n ↔ _
          rw [hA', show pastCut ((n : ℝ≥0) : ℝ≥0∞) y.2
            = linePast (η i') (ζ i') ((n : ℝ≥0) : ℝ≥0∞) ω from (hcut _ _ hn).symm]
          exact (h2 n).symm
        show Sum.inl (S (A, y), pastCut (S (A, y)) y.2) = _
        rw [hSe, show pastCut (σ l ω) y.2 = linePast (η i') (ζ i') (σ l ω) ω from
          (hcut _ _ hu').symm]
        unfold fullRec
        rw [hξ]
        rfl
      · -- another boundary line
        have hne : ξ l ≠ .inl i := by rw [hξ]; exact fun h' => hi (Sum.inl_injective h')
        have hC : ∀ n : ℚ≥0, ∃ C : Set (({l' : Fin N // l' < l} →
              (ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ))) ⊕ (ℝ × (ℚ → ℂ))) × (ℝ≥0∞ × (ℚ≥0 → ℂ))),
            MeasurableSet C ∧ ∀ᵐ ω ∂P, (σ l ω ≤ ((n : ℝ≥0) : ℝ≥0∞) ↔
              ((fun l' : {l' : Fin N // l' < l} => fullRec η ζ z γ k θ ξ σ ρ wh l'.1 ω),
                linePast (η i') (ζ i') ((n : ℝ≥0) : ℝ≥0∞) ω) ∈ C) := fun n => by
          obtain ⟨B, ⟨C, hC, rfl⟩, hB⟩ := hord1 l i' hξ ((n : ℝ≥0) : ℝ≥0∞)
          exact ⟨C, hC, hB⟩
        choose C hCm hC using hC
        set c' : ℚ≥0 → (Fin N → (ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ))) ⊕ (ℝ × (ℚ → ℂ))) ×
            (Fld (win (points hWin \ Metric.closedBall c t)) × (ℝ≥0∞ × (ℚ≥0 → ℂ))) → Prop := fun n
                w =>
          ((fun l' : {l' : Fin N // l' < l} => w.1 l'.1),
            pastCut ((n : ℝ≥0) : ℝ≥0∞) (Pb i' w.2.1)) ∈ C n with hc'
        set S : (Fin N → (ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ))) ⊕ (ℝ × (ℚ → ℂ))) ×
            (Fld (win (points hWin \ Metric.closedBall c t)) × (ℝ≥0∞ × (ℚ≥0 → ℂ))) → ℝ≥0∞ := fun w
                =>
          ⨅ n : ℚ≥0, if c' n w then ((n : ℝ≥0) : ℝ≥0∞) else ⊤ with hSdef
        have hSm : Measurable S := by
          refine Measurable.iInf fun n => Measurable.ite ?_ measurable_const measurable_const
          exact (hres.prodMk (measurable_pastCut.comp
            (measurable_const.prodMk ((hPb i').comp hfar)))) (hCm n)
        refine ⟨fun w => .inl (S w, pastCut (S w) (Pb i' w.2.1)), measurable_inl.comp
          (hSm.prodMk (measurable_pastCut.comp (hSm.prodMk ((hPb i').comp hfar)))),
          univ, MeasurableSet.univ, ?_⟩
        filter_upwards [hbf i', ae_all_iff.2 hC, hσζ l i' hξ] with ω h1 h2 h3 hdis A hA y
        refine ⟨fun h' => absurd (Sum.inl_injective h') hi, fun _ => ?_⟩
        have hav : ∀ v : ℝ≥0, (v : ℝ≥0∞) ≤ σ l ω → η i' ω v ∉ Metric.closedBall c s := by
          intro v hv hmem
          have h4 : η i' ω v ∈ fullSeen η z γ k θ ξ σ ρ wh l ω := by
            unfold fullSeen
            rw [hξ]
            exact subset_closure (mem_image_of_mem _ hv)
          exact disjoint_left.1 (hmiss ω hne hdis) h4 (hball hmem)
        obtain ⟨B, hB1, hB2, hB3⟩ := h1 (σ l ω) h3 hav
        have hA' : (fun l' : {l' : Fin N // l' < l} => A l'.1) =
            fun l' : {l' : Fin N // l' < l} => fullRec η ζ z γ k θ ξ σ ρ wh l'.1 ω :=
          funext fun l' => hA _ l'.2
        have hSe : S (A, y) = σ l ω := by
          refine iInf_nnrat (c := fun n => c' n (A, y)) (fun n hn => ?_) hB1 hB2
          show ((fun l' : {l' : Fin N // l' < l} => A l'.1), pastCut _ (Pb i' y.1)) ∈ C n ↔ _
          rw [hA', show pastCut ((n : ℝ≥0) : ℝ≥0∞) (Pb i' y.1) = _ from hB3 _ hn]
          exact (h2 n).symm
        show Sum.inl (S (A, y), pastCut (S (A, y)) (Pb i' y.1)) = _
        rw [hSe, show pastCut (σ l ω) (Pb i' y.1) = _ from hB3 _ hB1]
        unfold fullRec
        rw [hξ]
        rfl
    · rcases hwl : wh l with _ | _
      swap
      · -- a whole line
        have hne : ξ l ≠ .inl i := by rw [hξ]; exact Sum.inr_ne_inl
        refine ⟨fun w => .inr (0, fun a => if ((a : ℝ) : EReal) < Tr i' w.2.1
            then Lr i' w.2.1 a else 0), measurable_inr.comp (measurable_const.prodMk
          (measurable_pi_iff.2 fun a => Measurable.ite
            (measurableSet_lt measurable_const ((hTr i').comp hfar))
            ((measurable_pi_apply a).comp ((hLr i').comp hfar)) measurable_const)),
          univ, MeasurableSet.univ, ?_⟩
        filter_upwards [hS i', hrf i'] with ω S' h3 hdis A hA y
        refine ⟨fun h' => absurd h' Sum.inr_ne_inl, fun _ => ?_⟩
        have htr : fullSeen η z γ k θ ξ σ ρ wh l ω =
            closure ((Passage.ray hWin (z i') (γ i' ω) k (θ i')).pos ''
              (Passage.ray hWin (z i') (γ i' ω) k (θ i')).I) := by
          unfold fullSeen
          rw [hξ]
          simp only [Sum.elim_inr, hwl, if_true]
          rfl
        have hm := hmiss ω hne hdis
        rw [htr] at hm
        have hz : z i' ∉ Metric.closedBall c s := fun h' =>
          disjoint_left.1 hm (closure_mono (image_mono inter_subset_left)
            (start_mem_closure (k := k) (θ := θ i') (r := 0) S')) (hball h')
        obtain ⟨hL, hlive, hhit⟩ := h3 hz
        have hbefore : ∀ a : ℝ, Ray.live (around hWin (z i')) (γ i' ω) a →
            (a : EReal) < Tr i' y.1 := by
          intro a hla
          by_contra hcon
          obtain ⟨τ, -, h5, h6⟩ := hhit a (not_lt.1 hcon) hla
          refine disjoint_left.1 hm (subset_closure ⟨τ, h5, ?_⟩) (hball h6)
          exact ray_pos _ _ _ _ _
        have hrw : (fun a : ℚ => if ((a : ℝ) : EReal) < Tr i' y.1 then Lr i' y.1 a else 0)
            = rayWhole (z i') (γ i') k (θ i') ω := by
          funext a
          by_cases hlv : Ray.live (around hWin (z i')) (γ i' ω) (a : ℝ)
          · have h1 : rayWhole (z i') (γ i') k (θ i') ω a
                = Ray.logPath (around hWin (z i')) (γ i' ω) (a : ℝ) :=
              if_pos (show (a : ℝ) ∈ (Passage.ray hWin (z i') (γ i' ω) k (θ i')).I from hlv)
            rw [if_pos (hbefore _ hlv), h1]
            exact hL a (hbefore _ hlv)
          · have h1 : rayWhole (z i') (γ i') k (θ i') ω a = 0 :=
              if_neg (show (a : ℝ) ∉ (Passage.ray hWin (z i') (γ i' ω) k (θ i')).I from hlv)
            rw [if_neg (fun h' => hlv (hlive _ h')), h1]
        show Sum.inr (0, fun a : ℚ => if ((a : ℝ) : EReal) < Tr i' y.1
            then Lr i' y.1 a else 0) = _
        rw [hrw]
        unfold fullRec
        rw [hξ]
        simp only [Sum.elim_inr, hwl, if_true]
      have hC : ∀ v : ℚ, ∃ C : Set (({l' : Fin N // l' < l} →
            (ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ))) ⊕ (ℝ × (ℚ → ℂ))) × (ℚ → ℂ)),
          MeasurableSet C ∧ ∀ᵐ ω ∂P, (ρ l ω ≤ v ↔
            ((fun l' : {l' : Fin N // l' < l} => fullRec η ζ z γ k θ ξ σ ρ wh l'.1 ω),
              rayPast (z i') (γ i') k (θ i') v ω) ∈ C) := fun v => by
        obtain ⟨B, ⟨C, hC, rfl⟩, hB⟩ := hord2 l i' hξ hwl v
        exact ⟨C, hC, hB⟩
      choose C hCm hC using hC
      have hne : ξ l ≠ .inl i := by rw [hξ]; exact Sum.inr_ne_inl
      set c' : ℚ → (Fin N → (ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ))) ⊕ (ℝ × (ℚ → ℂ))) ×
          (Fld (win (points hWin \ Metric.closedBall c t)) × (ℝ≥0∞ × (ℚ≥0 → ℂ))) → Prop := fun v
              w =>
        ((fun l' : {l' : Fin N // l' < l} => w.1 l'.1),
          rayRead (Tr i' w.2.1) (Lr i' w.2.1) v) ∈ C v with hc'
      set S : (Fin N → (ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ))) ⊕ (ℝ × (ℚ → ℂ))) ×
          (Fld (win (points hWin \ Metric.closedBall c t)) × (ℝ≥0∞ × (ℚ≥0 → ℂ))) → ℝ := fun w =>
        (⨅ v : ℚ, if c' v w then ((v : ℝ) : EReal) else ⊤).toReal with hSdef
      have hread : ∀ {r' : (Fin N → (ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ))) ⊕ (ℝ × (ℚ → ℂ))) ×
          (Fld (win (points hWin \ Metric.closedBall c t)) × (ℝ≥0∞ × (ℚ≥0 → ℂ))) → ℝ},
              Measurable r' →
          Measurable fun w => rayRead (Tr i' w.2.1) (Lr i' w.2.1) (r' w) := fun hr' =>
        measurable_rayRead ((hTr i').comp hfar) ((hLr i').comp hfar) hr'
      have hSm : Measurable S := by
        refine measurable_ereal_toReal.comp (Measurable.iInf fun v =>
          Measurable.ite ?_ measurable_const measurable_const)
        exact (hres.prodMk (hread measurable_const)) (hCm v)
      refine ⟨fun w => .inr (S w, rayRead (Tr i' w.2.1) (Lr i' w.2.1) (S w)), measurable_inr.comp
        (hSm.prodMk (hread hSm)), univ, MeasurableSet.univ, ?_⟩
      filter_upwards [ae_all_iff.2 hC, hS i', hrf i'] with ω h2 S' h3 hdis A hA y
      refine ⟨fun h' => absurd h' Sum.inr_ne_inl, fun _ => ?_⟩
      have htr : fullSeen η z γ k θ ξ σ ρ wh l ω =
          closure ((Passage.ray hWin (z i') (γ i' ω) k (θ i')).pos ''
            ((Passage.ray hWin (z i') (γ i' ω) k (θ i')).I ∩ Iic (ρ l ω))) := by
        unfold fullSeen
        rw [hξ]
        simp only [Sum.elim_inr, hwl, Bool.false_eq_true, if_false]
        rfl
      have hm := hmiss ω hne hdis
      rw [htr] at hm
      have hz : z i' ∉ Metric.closedBall c s := fun h' =>
        disjoint_left.1 hm (start_mem_closure S') (hball h')
      obtain ⟨hL, hlive, hhit⟩ := h3 hz
      set Tv := Tr i' y.1 with hTv
      have hbefore : ∀ a : ℝ, Ray.live (around hWin (z i')) (γ i' ω) a → a ≤ ρ l ω →
          (a : EReal) < Tv := by
        intro a hla ha
        by_contra hcon
        obtain ⟨τ, h4, h5, h6⟩ := hhit a (not_lt.1 hcon) hla
        have h7 : τ ≤ a := EReal.coe_le_coe_iff.1 (h4 ▸ not_lt.1 hcon)
        refine disjoint_left.1 hm (subset_closure ⟨τ, ⟨h5, h7.trans ha⟩, ?_⟩) (hball h6)
        exact ray_pos _ _ _ _ _
      obtain ⟨B, hB, hBr⟩ : ∃ B : EReal, (ρ l ω : EReal) < B ∧
          ∀ r' : ℝ, (r' : EReal) < B → ∀ a : ℝ, Ray.live (around hWin (z i')) (γ i' ω) a →
            a ≤ r' → (a : EReal) < Tv := by
        by_cases hlt : (ρ l ω : EReal) < Tv
        · exact ⟨Tv, hlt, fun r' hr' a _ ha => (EReal.coe_le_coe_iff.2 ha).trans_lt hr'⟩
        refine ⟨⊤, EReal.coe_lt_top _, fun r' _ a hla _ => ?_⟩
        rcases le_or_gt a (ρ l ω) with h4 | h4
        · exact hbefore a hla h4
        · exact absurd (hbefore _ (live_mono h4.le hla) le_rfl) hlt
      have hval : ∀ r' : ℝ, (∀ a : ℝ, Ray.live (around hWin (z i')) (γ i' ω) a → a ≤ r' →
            (a : EReal) < Tv) →
          rayRead Tv (Lr i' y.1) r' = rayPast (z i') (γ i') k (θ i') r' ω := fun r' hr' =>
        rayRead_eq S' hL hlive hr'
      have hA' : (fun l' : {l' : Fin N // l' < l} => A l'.1) =
          fun l' : {l' : Fin N // l' < l} => fullRec η ζ z γ k θ ξ σ ρ wh l'.1 ω :=
        funext fun l' => hA _ l'.2
      have hSe : S (A, y) = ρ l ω := by
        refine iInf_rat (c := fun v => c' v (A, y)) (fun v hv => ?_) hB
        show ((fun l' : {l' : Fin N // l' < l} => A l'.1), rayRead Tv (Lr i' y.1) v) ∈ C v ↔ _
        rw [hA', hval v (hBr v hv)]
        exact (h2 v).symm
      show Sum.inr (S (A, y), rayRead Tv (Lr i' y.1) (S (A, y))) = _
      rw [hSe, hval _ (hbefore)]
      unfold fullRec
      rw [hξ]
      simp only [Sum.elim_inr, hwl, Bool.false_eq_true, if_false]
  choose g hg flag hflag hstep using step
  -- the records, one stop after the other
  set R : ℕ → (Fld (win (points hWin \ Metric.closedBall c t)) × (ℝ≥0∞ × (ℚ≥0 → ℂ))) →
      (Fin N → (ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ))) ⊕ (ℝ × (ℚ → ℂ))) := fun n =>
    Nat.rec (motive := fun _ => (Fld (win (points hWin \ Metric.closedBall c t)) × (ℝ≥0∞ × (ℚ≥0 →
        ℂ))) →
        (Fin N → (ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ))) ⊕ (ℝ × (ℚ → ℂ))))
      (fun _ _ => .inr (0, fun _ => 0))
      (fun n R y l => if l.val = n then g l (R y, y) else R y l) n with hR
  have hRm : ∀ n, Measurable (R n) := by
    intro n
    induction n with
    | zero => exact measurable_const
    | succ n ih =>
      refine measurable_pi_iff.2 fun l => ?_
      show Measurable fun y => if l.val = n then g l (R n y, y) else R n y l
      split_ifs
      · exact (hg l).comp (ih.prodMk measurable_id)
      · exact (measurable_pi_apply l).comp ih
  refine ⟨{y | ∀ l : Fin N, l ≤ j → ξ l = .inl i → (R l.val y, y) ∈ flag l}, ?_, ?_⟩
  · rw [setOf_forall]
    refine MeasurableSet.iInter fun l => ?_
    by_cases hl : l ≤ j ∧ ξ l = .inl i
    · simp only [hl.1, hl.2, forall_const]
      exact ((hRm _).prodMk measurable_id) (hflag l)
    · have : {y : Fld (win (points hWin \ Metric.closedBall c t)) × (ℝ≥0∞ × (ℚ≥0 → ℂ)) |
          l ≤ j → ξ l = .inl i → (R l.val y, y) ∈ flag l} = univ :=
        eq_univ_of_forall fun _ h1 h2 => absurd ⟨h1, h2⟩ hl
      rw [this]
      exact MeasurableSet.univ
  filter_upwards [ae_all_iff.2 hstep, hmo] with ω h1 h2 hdis
  set y := (restrictField (win (points hWin \ Metric.closedBall c t)) (h ω),
    linePast (η i) (ζ i) u ω) with hy
  have hrec : ∀ n : ℕ, (∀ l : Fin N, l.val < n → ξ l = .inl i → σ l ω ≤ u) →
      ∀ l : Fin N, l.val < n → R n y l = fullRec η ζ z γ k θ ξ σ ρ wh l ω := by
    intro n
    induction n with
    | zero => exact fun _ l hl => absurd hl (Nat.not_lt_zero _)
    | succ n ih =>
      intro H l hl
      have ih' := ih fun l hl => H l (Nat.lt_succ_of_lt hl)
      show (if l.val = n then g l (R n y, y) else R n y l) = _
      split_ifs with hln
      · exact (h1 l hdis (R n y) fun l' hl' => ih' l' (hln ▸ hl')).2 (H l hl)
      · exact ih' l (lt_of_le_of_ne (Nat.lt_succ_iff.1 hl) hln)
  have hflagl : ∀ l : Fin N, (∀ l' : Fin N, l'.val < l.val → ξ l' = .inl i → σ l' ω ≤ u) →
      ξ l = .inl i → ((R l.val y, y) ∈ flag l ↔ σ l ω ≤ u) := fun l H hl =>
    (h1 l hdis (R l.val y) fun l' hl' => hrec _ H l' hl').1 hl
  constructor
  · intro hu l hl hli
    have hall : ∀ l' : Fin N, l' ≤ j → ξ l' = .inl i → σ l' ω ≤ u := fun l' h3 h4 =>
      (h2 l' h3 h4).trans hu
    exact (hflagl l (fun l' h3 => hall l' ((Fin.lt_def.2 h3).le.trans hl)) hli).2 (hall l hl hli)
  · intro hF
    have hall : ∀ n : ℕ, ∀ l : Fin N, l.val = n → l ≤ j → ξ l = .inl i → σ l ω ≤ u := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro l hln hl hli
        refine (hflagl l (fun l' h3 h4 => ?_) hli).1 (hF l hl hli)
        exact ih _ (hln ▸ h3) l' rfl ((Fin.lt_def.2 h3).le.trans hl) h4
    exact hall _ j rfl le_rfl hj

end IGBlueprint.PrintedIV.BdryTip

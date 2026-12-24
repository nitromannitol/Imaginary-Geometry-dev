import IGBlueprint.Lib.PrintedP4Full3Defs
import IGBlueprint.Lib.PrintedP4UnionFreeManyAll

/-!
# The free tip of an interior line when the stops are in `[-∞, ∞]`

The induction over the stops of `union_free_tip_germ_many`. A stop may draw nothing (`⊥`), which is
known from the earlier records, or draw the whole line (`⊤`), in which case the line is read from the
field off a smaller disk with no stopping time. The tip is taken at the stop cut off at a natural
number, so that it is a real number.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical NNReal ENNReal Real
open InteractingSLE InteractingSLE.Restart InteractingSLE.Sec6 IGBlueprint.Lib
open LQGMetric (DistOn TestOn)

namespace IGBlueprint.PrintedIV

open LineLocal (exists_factor aeSigma)

namespace FullTip

/-- One entry of the record. -/
abbrev Entry : Type := (ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ))) ⊕ (EReal × (ℚ → ℂ))

/-- A stop read from the events `stop ≤ v` at the rationals `v` below a bound. -/
lemma iInf_rat_ereal {R B : EReal} {c : ℚ → Prop}
    (hc : ∀ v : ℚ, ((v : ℝ) : EReal) < B → (c v ↔ R ≤ ((v : ℝ) : EReal)))
    (hB : R < B ∨ (R = ⊤ ∧ B = ⊤)) :
    (⨅ v : ℚ, if c v then (((v : ℝ)) : EReal) else ⊤) = R := by
  refine le_antisymm ?_ (le_iInf fun v => ?_)
  · rcases hB with hB | ⟨hR, -⟩
    swap
    · rw [hR]
      exact le_top
    refine le_of_forall_gt_imp_ge_of_dense fun a ha => ?_
    obtain ⟨v, h1, h2⟩ := EReal.exists_rat_btwn_of_lt (lt_min ha hB)
    have h3 : c v := (hc v (h2.trans_le (min_le_right _ _))).2 h1.le
    exact (iInf_le _ v).trans (by rw [if_pos h3]; exact (h2.trans_le (min_le_left _ _)).le)
  · split_ifs with h1
    swap
    · exact le_top
    by_cases h2 : ((v : ℝ) : EReal) < B
    · exact (hc v h2).1 h1
    rcases hB with hB | ⟨-, hB⟩
    · exact hB.le.trans (not_lt.1 h2)
    · exact absurd (hB ▸ EReal.coe_lt_top _) h2

/-- The same for a stop known to be at most `u`, from the events at the rationals up to `u`. -/
lemma iInf_rat_le_ereal {R : EReal} {u : ℝ} {c : ℚ → Prop}
    (hc : ∀ v : ℚ, (v : ℝ) ≤ u → (c v ↔ R ≤ ((v : ℝ) : EReal))) (hR : R ≤ (u : EReal)) :
    min (⨅ v : ℚ, if (v : ℝ) ≤ u ∧ c v then (((v : ℝ)) : EReal) else ⊤) (u : EReal) = R := by
  refine le_antisymm ?_ (le_min (le_iInf fun v => ?_) hR)
  swap
  · split_ifs with h1
    · exact (hc v h1.1).1 h1.2
    · exact le_top
  rcases hR.lt_or_eq with hlt | heq
  swap
  · rw [heq]
    exact min_le_right _ _
  refine le_of_forall_gt_imp_ge_of_dense fun a ha => ?_
  obtain ⟨v, h1, h2⟩ := EReal.exists_rat_btwn_of_lt (lt_min ha hlt)
  have hvu : (v : ℝ) ≤ u := EReal.coe_le_coe_iff.1 (h2.trans_le (min_le_right _ _)).le
  have h3 : (v : ℝ) ≤ u ∧ c v := ⟨hvu, (hc v hvu).2 h1.le⟩
  exact (min_le_left _ _).trans ((iInf_le _ v).trans
    (by rw [if_pos h3]; exact (h2.trans_le (min_le_left _ _)).le))

/-- The stop cut off at `M`, as a real number. -/
lemma cut_le_iff (r : EReal) (u : ℝ) (M : ℕ) :
    (min r (((M : ℝ)) : EReal)).toReal ≤ u ↔
      (M : ℝ) ≤ u ∨ (r ≤ (u : EReal) ∧ (u < 0 → r ≠ ⊥)) := by
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  induction r using EReal.rec with
  | bot =>
    rw [min_eq_left bot_le, EReal.toReal_bot]
    refine ⟨fun h => Or.inr ⟨bot_le, fun h' => absurd h (not_le.2 h')⟩, ?_⟩
    rintro (h | ⟨-, h⟩)
    · exact hM.trans h
    · exact not_lt.1 fun h' => h h' rfl
  | top =>
    rw [min_eq_right le_top, EReal.toReal_coe]
    refine ⟨Or.inl, ?_⟩
    rintro (h | ⟨h, -⟩)
    · exact h
    · exact absurd (top_le_iff.1 h) (EReal.coe_ne_top u)
  | coe s =>
    rw [← EReal.coe_strictMono.monotone.map_min, EReal.toReal_coe, min_le_iff,
      EReal.coe_le_coe_iff]
    constructor
    · rintro (h | h)
      · exact Or.inr ⟨h, fun _ => EReal.coe_ne_bot s⟩
      · exact Or.inl h
    · rintro (h | ⟨h, -⟩)
      · exact Or.inr h
      · exact Or.inl h

end FullTip

open FullTip

variable {Ω : Type} [MeasurableSpace Ω] {p q N : ℕ} {k : ℝ} {b : Steps} {h : Ω → HField}
  {x φ : Fin p → ℝ} {z : Fin q → ℂ} {θ : Fin q → ℝ}
  {η : Fin p → Ω → ℝ≥0 → ℂ} {ζ : Fin p → Ω → ℝ≥0∞} {γ : Fin q → Ω → Ray}
  {ξ : Fin N → Fin p ⊕ Fin q} {σ : Fin N → Ω → ℝ≥0∞} {ρ : Fin N → Ω → EReal}

open UnionFreeMany in
/-- **Lemma tip: an interior line at its free tip**, at a finite stop among stops in `[-∞, ∞]`. -/
theorem full2_tip_holds (P : Measure Ω) [IsProbabilityMeasure P]
    (H₀ : Full2Hyp P k b h x φ z θ η ζ γ ξ σ ρ) :
    ∀ᵐ ω ∂P, ∀ j i, ξ j = .inr i → (∀ l, ξ l = ξ j → l ≤ j) →
      let A := Passage.ray hWin (z i) (γ i ω) k (θ i)
      ∀ s : ℝ, ρ j ω = (s : EReal) → s ∈ A.I → A.pos s ∉ others2 η z γ k θ ξ σ ρ j ω →
        tipGerm (z i) (γ i ω) k (θ i) (h ω) (others2 η z γ k θ ξ σ ρ j ω)
          (rest2 η z γ k θ ξ σ ρ ω) s := by
  have hk := H₀.hk
  have hb := H₀.hb
  have hh := H₀.hh
  have hlaw := H₀.hlaw
  have hη := H₀.hη
  have hγ := H₀.hγ
  have hmono := H₀.hmono
  have hζ := H₀.hζ
  refine ae_all_iff.2 fun j => ae_all_iff.2 fun i => ?_
  by_cases hj' : ξ j = .inr i ∧ ∀ l, ξ l = ξ j → l ≤ j
  swap
  · exact ae_of_all _ fun ω h1 h2 => absurd ⟨h1, h2⟩ hj'
  obtain ⟨hj, hlast⟩ := hj'
  have hline : ∀ i, LineReads P b h (η i) (ζ i) := fun i u₀ hu₀ U hUH G hGm hd =>
    line_read P k (x i) (φ i) hk b hb h hh (η i) (ζ i) (hη i) u₀ hu₀ U hUH G hGm hd
  have hray : ∀ i, RayReads P h (z i) (γ i) := fun i u₀ W hW G hd =>
    ray_read P k (θ i) hk b hb h hlaw u₀ (z i) (γ i) (hγ i) W (hγ i).1 hW G hd
  have hS : ∀ i', ∀ᵐ ω ∂P, UnionFree.Sound (.flow k 0 0) (around hWin (z i')) (γ i' ω) :=
    fun i' => UnionFree.ae_sound hk hb (hγ i')
  -- the earlier stops of the line `i` are before the stop `j`
  have hmo : ∀ᵐ ω ∂P, ∀ l, l ≤ j → ξ l = .inr i → ρ l ω ≤ ρ j ω := by
    refine ae_all_iff.2 fun l => ?_
    by_cases hl : l < j ∧ ξ l = .inr i
    · filter_upwards [hmono l j hl.1 (hl.2.trans hj.symm)] with ω h1 _ _
      exact h1.2
    · refine ae_of_all _ fun ω h1 h2 => ?_
      rcases h1.lt_or_eq with h3 | h3
      · exact absurd ⟨h3, h2⟩ hl
      · rw [h3]
  have hT : ∀ ω, IsClosed (others2 η z γ k θ ξ σ ρ j ω) := fun ω =>
    isClosed_iUnion_of_finite fun l => isClosed_iUnion_of_finite fun _ => by
      unfold seen2
      rcases ξ l with a | a
      · exact isClosed_closure
      · simp only [Sum.elim_inr]
        split_ifs
        · exact isClosed_closure
        · exact isClosed_empty
        · exact isClosed_closure
  -- the event that the stop `j` is at most `u`, and that it draws nothing, read off a disk
  have hrd : ∀ (c : ℂ) (t r : ℝ), 0 < t → t < r → r < c.im → ∀ u : ℝ,
      ∃ F G : Set (Fld (win (points hWin \ Metric.closedBall c t)) × (ℚ → ℂ)),
        MeasurableSet F ∧ MeasurableSet G ∧
        ∀ᵐ ω ∂P, Disjoint (others2 η z γ k θ ξ σ ρ j ω) (Metric.ball c r) →
          let y := (restrictField (win (points hWin \ Metric.closedBall c t)) (h ω),
            rayPast (z i) (γ i) k (θ i) u ω)
          (ρ j ω ≤ (u : EReal) ↔ y ∈ F) ∧ (ρ j ω ≤ (u : EReal) → (ρ j ω = ⊥ ↔ y ∈ G)) := by
    intro c t r ht htr hr u
    obtain ⟨s, hts, hsr⟩ := exists_between htr
    have hsc : s < c.im := hsr.trans hr
    have hball : Metric.closedBall c s ⊆ Metric.ball c r := Metric.closedBall_subset_ball hsr
    choose Pb hPb hbf using fun i' => line_far P k (x i') (φ i') b hb h hh (η i') (ζ i') (hη i')
      (hline i') c t s ht hts hsc
    choose Tr Lr hTr hLr hrf using fun i' =>
      ray_far P b hb h hh (z i') (γ i') (hray i') c t s ht hts hsc
    -- the stops which draw nothing are read from the earlier records
    have hbot : ∀ l i', ξ l = .inr i' → ∃ C : Set ({l' : Fin N // l' < l} → Entry),
        MeasurableSet C ∧ ∀ᵐ ω ∂P, (ρ l ω = ⊥ ↔
          (fun l' : {l' : Fin N // l' < l} => rec2 η ζ z γ k θ ξ σ ρ ω l'.1) ∈ C) := by
      intro l i' hl
      obtain ⟨B, ⟨C, hC, rfl⟩, hB⟩ := H₀.hzero l i' hl
      exact ⟨C, hC, hB⟩
    -- one step: the record of the stop `l` from the earlier records
    have step : ∀ l : Fin N, ∃ g : (Fin N → Entry) ×
        (Fld (win (points hWin \ Metric.closedBall c t)) × (ℚ → ℂ)) → Entry, Measurable g ∧
        ∃ flag : Set ((Fin N → Entry) ×
          (Fld (win (points hWin \ Metric.closedBall c t)) × (ℚ → ℂ))), MeasurableSet flag ∧
        ∀ᵐ ω ∂P, Disjoint (others2 η z γ k θ ξ σ ρ j ω) (Metric.ball c r) →
          ∀ A : Fin N → Entry, (∀ l' < l, A l' = rec2 η ζ z γ k θ ξ σ ρ ω l') →
            let y := (restrictField (win (points hWin \ Metric.closedBall c t)) (h ω),
              rayPast (z i) (γ i) k (θ i) u ω)
            (ξ l = .inr i → ((A, y) ∈ flag ↔ ρ l ω ≤ (u : EReal))) ∧
              ((ξ l = .inr i → ρ l ω ≤ (u : EReal)) → g (A, y) = rec2 η ζ z γ k θ ξ σ ρ ω l) := by
      intro l
      have hres : Measurable fun w : (Fin N → Entry) ×
          (Fld (win (points hWin \ Metric.closedBall c t)) × (ℚ → ℂ)) =>
            fun l' : {l' : Fin N // l' < l} => w.1 l'.1 :=
        measurable_pi_iff.2 fun l' => (measurable_pi_apply _).comp measurable_fst
      have hfar : Measurable fun w : (Fin N → Entry) ×
          (Fld (win (points hWin \ Metric.closedBall c t)) × (ℚ → ℂ)) => w.2.1 :=
        measurable_fst.comp measurable_snd
      have hown : Measurable fun w : (Fin N → Entry) ×
          (Fld (win (points hWin \ Metric.closedBall c t)) × (ℚ → ℂ)) => w.2.2 :=
        measurable_snd.comp measurable_snd
      -- the trace of this stop misses the disk
      have hmiss : ∀ ω, ξ l ≠ .inr i →
          Disjoint (others2 η z γ k θ ξ σ ρ j ω) (Metric.ball c r) →
          Disjoint (seen2 η z γ k θ ξ σ ρ l ω) (Metric.ball c r) := fun ω hl hdis =>
        hdis.mono_left (subset_iUnion₂ (s := fun l (_ : ξ l ≠ ξ j) =>
          seen2 η z γ k θ ξ σ ρ l ω) l (by rw [hj]; exact hl))
      rcases hξ : ξ l with i' | i'
      · -- a boundary line
        have hne : ξ l ≠ .inr i := by rw [hξ]; exact Sum.inl_ne_inr
        have hC : ∀ n : ℚ≥0, ∃ C : Set (({l' : Fin N // l' < l} → Entry) ×
              (ℝ≥0∞ × (ℚ≥0 → ℂ))),
            MeasurableSet C ∧ ∀ᵐ ω ∂P, (σ l ω ≤ ((n : ℝ≥0) : ℝ≥0∞) ↔
              ((fun l' : {l' : Fin N // l' < l} => rec2 η ζ z γ k θ ξ σ ρ ω l'.1),
                linePast (η i') (ζ i') ((n : ℝ≥0) : ℝ≥0∞) ω) ∈ C) := fun n => by
          obtain ⟨B, ⟨C, hC, rfl⟩, hB⟩ := H₀.hsl l i' hξ ((n : ℝ≥0) : ℝ≥0∞)
          exact ⟨C, hC, hB⟩
        choose C hCm hC using hC
        set c' : ℚ≥0 → (Fin N → Entry) ×
            (Fld (win (points hWin \ Metric.closedBall c t)) × (ℚ → ℂ)) → Prop := fun n w =>
          ((fun l' : {l' : Fin N // l' < l} => w.1 l'.1),
            pastCut ((n : ℝ≥0) : ℝ≥0∞) (Pb i' w.2.1)) ∈ C n with hc'
        set S : (Fin N → Entry) ×
            (Fld (win (points hWin \ Metric.closedBall c t)) × (ℚ → ℂ)) → ℝ≥0∞ := fun w =>
          ⨅ n : ℚ≥0, if c' n w then ((n : ℝ≥0) : ℝ≥0∞) else ⊤ with hSdef
        have hSm : Measurable S := by
          refine Measurable.iInf fun n => Measurable.ite ?_ measurable_const measurable_const
          exact (hres.prodMk (measurable_pastCut.comp
            (measurable_const.prodMk ((hPb i').comp hfar)))) (hCm n)
        refine ⟨fun w => .inl (S w, pastCut (S w) (Pb i' w.2.1)), measurable_inl.comp
          (hSm.prodMk (measurable_pastCut.comp (hSm.prodMk ((hPb i').comp hfar)))),
          univ, MeasurableSet.univ, ?_⟩
        filter_upwards [hbf i', ae_all_iff.2 hC, hζ l i' hξ] with ω h1 h2 h3 hdis A hA y
        refine ⟨fun h' => absurd (hξ ▸ h') (by rw [hξ]; exact Sum.inl_ne_inr), fun _ => ?_⟩
        have hav : ∀ v : ℝ≥0, (v : ℝ≥0∞) ≤ σ l ω → η i' ω v ∉ Metric.closedBall c s := by
          intro v hv hmem
          have h4 : η i' ω v ∈ seen2 η z γ k θ ξ σ ρ l ω := by
            unfold seen2
            rw [hξ]
            exact subset_closure (mem_image_of_mem _ hv)
          exact disjoint_left.1 (hmiss ω hne hdis) h4 (hball hmem)
        obtain ⟨B, hB1, hB2, hB3⟩ := h1 (σ l ω) h3 hav
        have hA' : (fun l' : {l' : Fin N // l' < l} => A l'.1) =
            fun l' : {l' : Fin N // l' < l} => rec2 η ζ z γ k θ ξ σ ρ ω l'.1 :=
          funext fun l' => hA _ l'.2
        have hSe : S (A, y) = σ l ω := by
          refine iInf_nnrat (c := fun n => c' n (A, y)) (fun n hn => ?_) hB1 hB2
          show ((fun l' : {l' : Fin N // l' < l} => A l'.1), pastCut _ (Pb i' y.1)) ∈ C n ↔ _
          rw [hA', show pastCut ((n : ℝ≥0) : ℝ≥0∞) (Pb i' y.1) = _ from hB3 _ hn]
          exact (h2 n).symm
        show Sum.inl (S (A, y), pastCut (S (A, y)) (Pb i' y.1)) = _
        rw [hSe, show pastCut (σ l ω) (Pb i' y.1) = _ from hB3 _ hB1]
        unfold rec2
        rw [hξ]
        rfl
      · obtain ⟨C0, hC0m, hC0⟩ := hbot l i' hξ
        have hG : MeasurableSet {w : (Fin N → Entry) ×
            (Fld (win (points hWin \ Metric.closedBall c t)) × (ℚ → ℂ)) |
              (fun l' : {l' : Fin N // l' < l} => w.1 l'.1) ∈ C0} := hres hC0m
        have hC : ∀ v : ℚ, ∃ C : Set (({l' : Fin N // l' < l} → Entry) × (ℚ → ℂ)),
            MeasurableSet C ∧ ∀ᵐ ω ∂P, (ρ l ω ≤ ((v : ℝ) : EReal) ↔
              ((fun l' : {l' : Fin N // l' < l} => rec2 η ζ z γ k θ ξ σ ρ ω l'.1),
                rayPast (z i') (γ i') k (θ i') v ω) ∈ C) := fun v => by
          obtain ⟨B, ⟨C, hC, rfl⟩, hB⟩ := H₀.hsr l i' hξ v
          exact ⟨C, hC, hB⟩
        choose C hCm hC using hC
        by_cases hi : i' = i
        · -- an earlier stop of the line `i` itself
          subst hi
          set c' : ℚ → (Fin N → Entry) ×
              (Fld (win (points hWin \ Metric.closedBall c t)) × (ℚ → ℂ)) → Prop := fun v w =>
            ((fun l' : {l' : Fin N // l' < l} => w.1 l'.1), fun a => w.2.2 (min a v)) ∈ C v with hc'
          obtain ⟨Bu, ⟨Cu, hCu, rfl⟩, hCue⟩ := H₀.hsr l i' hξ u
          set S : (Fin N → Entry) ×
              (Fld (win (points hWin \ Metric.closedBall c t)) × (ℚ → ℂ)) → EReal := fun w =>
            min (⨅ v : ℚ, if (v : ℝ) ≤ u ∧ c' v w then ((v : ℝ) : EReal) else ⊤) (u : EReal)
            with hSdef
          have hSm : Measurable S := by
            refine (Measurable.iInf fun v =>
              Measurable.ite ?_ measurable_const measurable_const).min measurable_const
            have h1 : MeasurableSet {w | c' v w} :=
              (hres.prodMk (measurable_pi_iff.2 fun a => (measurable_pi_apply _).comp hown)) (hCm v)
            by_cases hv : (v : ℝ) ≤ u
            · simpa only [hv, true_and] using h1
            · simp only [hv, false_and, setOf_false, MeasurableSet.empty]
          have hSr : Measurable fun w => (S w).toReal := measurable_ereal_toReal.comp hSm
          refine ⟨fun w => .inr (if (fun l' : {l' : Fin N // l' < l} => w.1 l'.1) ∈ C0
              then (⊥, 0) else (S w, rayCut (S w).toReal w.2.2)), measurable_inr.comp
              (Measurable.ite hG measurable_const (hSm.prodMk (measurable_rayCut hSr hown))),
            {w | ((fun l' : {l' : Fin N // l' < l} => w.1 l'.1), w.2.2) ∈ Cu},
            (hres.prodMk hown) hCu, ?_⟩
          filter_upwards [ae_all_iff.2 hC, hS i', hCue, hC0] with ω h2 S' h3 h0 _ A hA y
          have hA' : (fun l' : {l' : Fin N // l' < l} => A l'.1) =
              fun l' : {l' : Fin N // l' < l} => rec2 η ζ z γ k θ ξ σ ρ ω l'.1 :=
            funext fun l' => hA _ l'.2
          refine ⟨fun _ => ?_, fun hu => ?_⟩
          · show ((fun l' : {l' : Fin N // l' < l} => A l'.1), y.2) ∈ Cu ↔ _
            rw [hA']
            exact h3.symm
          have hu' : ρ l ω ≤ (u : EReal) := hu rfl
          have htop : ρ l ω ≠ ⊤ := fun h' => EReal.coe_ne_top u (top_le_iff.1 (h' ▸ hu'))
          have hrec : rec2 η ζ z γ k θ ξ σ ρ ω l = .inr (ρ l ω, if ρ l ω = ⊤
              then rayWhole (z i') (γ i') k (θ i') ω else if ρ l ω = ⊥ then 0
              else rayPast (z i') (γ i') k (θ i') (ρ l ω).toReal ω) := by
            unfold rec2
            rw [hξ]
            rfl
          show Sum.inr (if (fun l' : {l' : Fin N // l' < l} => A l'.1) ∈ C0
            then (⊥, 0) else (S (A, y), rayCut (S (A, y)).toReal y.2)) = _
          rw [hrec, if_neg htop, hA']
          by_cases hb0 : ρ l ω = ⊥
          · rw [if_pos (h0.1 hb0), if_pos hb0, hb0]
          rw [if_neg (fun h' => hb0 (h0.2 h')), if_neg hb0]
          have hrr : (((ρ l ω).toReal : ℝ) : EReal) = ρ l ω := EReal.coe_toReal htop hb0
          have hru : (ρ l ω).toReal ≤ u := EReal.coe_le_coe_iff.1 (hrr.le.trans hu')
          have hpast : ∀ v : ℚ, (v : ℝ) ≤ u →
              (fun a => y.2 (min a v)) = rayPast (z i') (γ i') k (θ i') v ω := by
            intro v hv
            funext a
            show valAt (around hWin (z i')) (γ i' ω) (min ((min a v : ℚ) : ℝ) u) =
              valAt (around hWin (z i')) (γ i' ω) (min (a : ℝ) v)
            rw [min_eq_left ((Rat.cast_le.2 (min_le_right a v)).trans hv), Rat.cast_min]
          have hSe : S (A, y) = ρ l ω := by
            refine iInf_rat_le_ereal (c := fun v => c' v (A, y)) (fun v hv => ?_) hu'
            show ((fun l' : {l' : Fin N // l' < l} => A l'.1), fun a => y.2 (min a v)) ∈ C v ↔ _
            rw [hA', hpast v hv]
            exact (h2 v).symm
          have hcut : rayCut (ρ l ω).toReal y.2
              = rayPast (z i') (γ i') k (θ i') (ρ l ω).toReal ω :=
            rayCut_eq S' hru
          rw [hSe, hcut]
        · -- another interior line
          have hne : ξ l ≠ .inr i := by rw [hξ]; exact fun h' => hi (Sum.inr_injective h')
          set c' : ℚ → (Fin N → Entry) ×
              (Fld (win (points hWin \ Metric.closedBall c t)) × (ℚ → ℂ)) → Prop := fun v w =>
            ((fun l' : {l' : Fin N // l' < l} => w.1 l'.1),
              rayRead (Tr i' w.2.1) (Lr i' w.2.1) v) ∈ C v with hc'
          set S : (Fin N → Entry) ×
              (Fld (win (points hWin \ Metric.closedBall c t)) × (ℚ → ℂ)) → EReal := fun w =>
            ⨅ v : ℚ, if c' v w then ((v : ℝ) : EReal) else ⊤ with hSdef
          have hread : ∀ {r' : (Fin N → Entry) ×
              (Fld (win (points hWin \ Metric.closedBall c t)) × (ℚ → ℂ)) → ℝ}, Measurable r' →
              Measurable fun w => rayRead (Tr i' w.2.1) (Lr i' w.2.1) (r' w) := fun hr' =>
            measurable_rayRead ((hTr i').comp hfar) ((hLr i').comp hfar) hr'
          have hSm : Measurable S := by
            refine Measurable.iInf fun v =>
              Measurable.ite ?_ measurable_const measurable_const
            exact (hres.prodMk (hread measurable_const)) (hCm v)
          have hSr : Measurable fun w => (S w).toReal := measurable_ereal_toReal.comp hSm
          have hwm : Measurable fun w : (Fin N → Entry) ×
              (Fld (win (points hWin \ Metric.closedBall c t)) × (ℚ → ℂ)) =>
              fun a : ℚ => if ((a : ℝ) : EReal) < Tr i' w.2.1 then Lr i' w.2.1 a else 0 :=
            measurable_pi_iff.2 fun a => Measurable.ite
              (measurableSet_lt measurable_const ((hTr i').comp hfar))
              ((measurable_pi_apply a).comp ((hLr i').comp hfar)) measurable_const
          have htopm : MeasurableSet {w | S w = ⊤} := hSm (measurableSet_singleton ⊤)
          refine ⟨fun w => .inr (if (fun l' : {l' : Fin N // l' < l} => w.1 l'.1) ∈ C0
              then (⊥, 0) else (S w, if S w = ⊤
                then (fun a : ℚ => if ((a : ℝ) : EReal) < Tr i' w.2.1 then Lr i' w.2.1 a else 0)
                else rayRead (Tr i' w.2.1) (Lr i' w.2.1) (S w).toReal)),
            measurable_inr.comp (Measurable.ite hG measurable_const
              (hSm.prodMk (Measurable.ite htopm hwm (hread hSr)))),
            univ, MeasurableSet.univ, ?_⟩
          filter_upwards [ae_all_iff.2 hC, hS i', hrf i', hC0] with ω h2 S' h3 h0 hdis A hA y
          refine ⟨fun h' => absurd (Sum.inr_injective h') hi, fun _ => ?_⟩
          have hA' : (fun l' : {l' : Fin N // l' < l} => A l'.1) =
              fun l' : {l' : Fin N // l' < l} => rec2 η ζ z γ k θ ξ σ ρ ω l'.1 :=
            funext fun l' => hA _ l'.2
          have hrec : rec2 η ζ z γ k θ ξ σ ρ ω l = .inr (ρ l ω, if ρ l ω = ⊤
              then rayWhole (z i') (γ i') k (θ i') ω else if ρ l ω = ⊥ then 0
              else rayPast (z i') (γ i') k (θ i') (ρ l ω).toReal ω) := by
            unfold rec2
            rw [hξ]
            rfl
          show Sum.inr (if (fun l' : {l' : Fin N // l' < l} => A l'.1) ∈ C0
            then (⊥, 0) else (S (A, y), if S (A, y) = ⊤
              then (fun a : ℚ => if ((a : ℝ) : EReal) < Tr i' y.1 then Lr i' y.1 a else 0)
              else rayRead (Tr i' y.1) (Lr i' y.1) (S (A, y)).toReal)) = _
          rw [hrec, hA']
          by_cases hb0 : ρ l ω = ⊥
          · have h01 : ρ l ω ≠ ⊤ := by rw [hb0]; exact bot_ne_top
            rw [if_pos (h0.1 hb0), if_neg h01, if_pos hb0, hb0]
          rw [if_neg (fun h' => hb0 (h0.2 h'))]
          have htr : seen2 η z γ k θ ξ σ ρ l ω = if ρ l ω = ⊤
              then rayAll (z i') (γ i') k (θ i') ω else if ρ l ω = ⊥ then ∅
              else raySeen (z i') (γ i') k (θ i') (fun ω => (ρ l ω).toReal) ω := by
            unfold seen2
            rw [hξ]
            rfl
          have hm := hmiss ω hne hdis
          rw [htr] at hm
          set Tv := Tr i' y.1 with hTv
          have hval : ∀ (hz : z i' ∉ Metric.closedBall c s) (r' : ℝ),
              (∀ a : ℝ, Ray.live (around hWin (z i')) (γ i' ω) a → a ≤ r' → (a : EReal) < Tv) →
              rayRead Tv (Lr i' y.1) r' = rayPast (z i') (γ i') k (θ i') r' ω := fun hz r' hr' =>
            rayRead_eq S' (h3 hz).1 (h3 hz).2.1 hr'
          by_cases htop : ρ l ω = ⊤
          · rw [if_pos htop] at hm
            have hz : z i' ∉ Metric.closedBall c s := fun h' =>
              disjoint_left.1 hm (closure_mono (image_mono inter_subset_left)
                (start_mem_closure (k := k) (θ := θ i') (r := 0) S')) (hball h')
            obtain ⟨hL, hlive, hhit⟩ := h3 hz
            have hbefore : ∀ a : ℝ, Ray.live (around hWin (z i')) (γ i' ω) a →
                (a : EReal) < Tv := by
              intro a hla
              by_contra hcon
              obtain ⟨τ, -, h5, h6⟩ := hhit a (not_lt.1 hcon) hla
              refine disjoint_left.1 hm (subset_closure ⟨τ, h5, ?_⟩) (hball h6)
              exact ray_pos _ _ _ _ _
            have hrw : (fun a : ℚ => if ((a : ℝ) : EReal) < Tv then Lr i' y.1 a else 0)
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
            have hSe : S (A, y) = ⊤ := by
              refine iInf_rat_ereal (c := fun v => c' v (A, y)) (B := ⊤) (fun v _ => ?_)
                (Or.inr ⟨rfl, rfl⟩)
              show ((fun l' : {l' : Fin N // l' < l} => A l'.1), rayRead Tv (Lr i' y.1) v) ∈ C v ↔ _
              rw [hA', hval hz v (fun a ha _ => hbefore a ha)]
              refine (h2 v).symm.trans ?_
              rw [htop]
            rw [if_pos htop, if_pos hSe, hSe, htop, hrw]
          · rw [if_neg htop, if_neg hb0] at hm
            have hrr : (((ρ l ω).toReal : ℝ) : EReal) = ρ l ω := EReal.coe_toReal htop hb0
            set rl : ℝ := (ρ l ω).toReal with hrl
            have hz : z i' ∉ Metric.closedBall c s := fun h' =>
              disjoint_left.1 hm (start_mem_closure S') (hball h')
            obtain ⟨hL, hlive, hhit⟩ := h3 hz
            have hbefore : ∀ a : ℝ, Ray.live (around hWin (z i')) (γ i' ω) a → a ≤ rl →
                (a : EReal) < Tv := by
              intro a hla ha
              by_contra hcon
              obtain ⟨τ, h4, h5, h6⟩ := hhit a (not_lt.1 hcon) hla
              have h7 : τ ≤ a := EReal.coe_le_coe_iff.1 (h4 ▸ not_lt.1 hcon)
              refine disjoint_left.1 hm (subset_closure ⟨τ, ⟨h5, h7.trans ha⟩, ?_⟩) (hball h6)
              exact ray_pos _ _ _ _ _
            obtain ⟨B, hB, hBr⟩ : ∃ B : EReal, (rl : EReal) < B ∧
                ∀ r' : ℝ, (r' : EReal) < B → ∀ a : ℝ, Ray.live (around hWin (z i')) (γ i' ω) a →
                  a ≤ r' → (a : EReal) < Tv := by
              by_cases hlt : (rl : EReal) < Tv
              · exact ⟨Tv, hlt, fun r' hr' a _ ha => (EReal.coe_le_coe_iff.2 ha).trans_lt hr'⟩
              refine ⟨⊤, EReal.coe_lt_top _, fun r' _ a hla _ => ?_⟩
              rcases le_or_gt a rl with h4 | h4
              · exact hbefore a hla h4
              · exact absurd (hbefore _ (live_mono h4.le hla) le_rfl) hlt
            have hSe : S (A, y) = ρ l ω := by
              refine iInf_rat_ereal (c := fun v => c' v (A, y)) (B := B) (fun v hv => ?_)
                (Or.inl (hrr ▸ hB))
              show ((fun l' : {l' : Fin N // l' < l} => A l'.1), rayRead Tv (Lr i' y.1) v) ∈ C v ↔ _
              rw [hA', hval hz v (hBr v hv)]
              exact (h2 v).symm
            have hSt : S (A, y) ≠ ⊤ := by rw [hSe]; exact htop
            rw [if_neg htop, if_neg hb0, if_neg hSt, hSe, ← hrl, hval hz _ hbefore]
    choose g hg flag hflag hstep using step
    -- the records, one stop after the other
    set R : ℕ → (Fld (win (points hWin \ Metric.closedBall c t)) × (ℚ → ℂ)) →
        (Fin N → Entry) := fun n =>
      Nat.rec (motive := fun _ => (Fld (win (points hWin \ Metric.closedBall c t)) × (ℚ → ℂ)) →
          (Fin N → Entry))
        (fun _ _ => .inr (0, 0))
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
    obtain ⟨C0, hC0m, hC0⟩ := hbot j i hj
    refine ⟨{y | ∀ l : Fin N, l ≤ j → ξ l = .inr i → (R l.val y, y) ∈ flag l},
      {y | (fun l' : {l' : Fin N // l' < j} => R j.val y l'.1) ∈ C0}, ?_, ?_, ?_⟩
    · rw [setOf_forall]
      refine MeasurableSet.iInter fun l => ?_
      by_cases hl : l ≤ j ∧ ξ l = .inr i
      · simp only [hl.1, hl.2, forall_const]
        exact ((hRm _).prodMk measurable_id) (hflag l)
      · have : {y : Fld (win (points hWin \ Metric.closedBall c t)) × (ℚ → ℂ) |
            l ≤ j → ξ l = .inr i → (R l.val y, y) ∈ flag l} = univ :=
          eq_univ_of_forall fun _ h1 h2 => absurd ⟨h1, h2⟩ hl
        rw [this]
        exact MeasurableSet.univ
    · exact (measurable_pi_iff.2 fun l' : {l' : Fin N // l' < j} =>
        (measurable_pi_apply l'.1).comp (hRm j.val)) hC0m
    filter_upwards [ae_all_iff.2 hstep, hmo, hC0] with ω h1 h2 h0 hdis
    intro y
    have hrec : ∀ n : ℕ, (∀ l : Fin N, l.val < n → ξ l = .inr i → ρ l ω ≤ (u : EReal)) →
        ∀ l : Fin N, l.val < n → R n y l = rec2 η ζ z γ k θ ξ σ ρ ω l := by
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
    have hflagl : ∀ l : Fin N,
        (∀ l' : Fin N, l'.val < l.val → ξ l' = .inr i → ρ l' ω ≤ (u : EReal)) →
        ξ l = .inr i → ((R l.val y, y) ∈ flag l ↔ ρ l ω ≤ (u : EReal)) := fun l H hl =>
      (h1 l hdis (R l.val y) fun l' hl' => hrec _ H l' hl').1 hl
    have hearlier : ρ j ω ≤ (u : EReal) → ∀ l' : Fin N, l' ≤ j → ξ l' = .inr i →
        ρ l' ω ≤ (u : EReal) := fun hu l' h3 h4 => (h2 l' h3 h4).trans hu
    refine ⟨⟨fun hu l hl hli => ?_, fun hF => ?_⟩, fun hu => ?_⟩
    · exact (hflagl l (fun l' h3 => hearlier hu l' ((Fin.lt_def.2 h3).le.trans hl)) hli).2
        (hearlier hu l hl hli)
    · have hall : ∀ n : ℕ, ∀ l : Fin N, l.val = n → l ≤ j → ξ l = .inr i →
          ρ l ω ≤ (u : EReal) := by
        intro n
        induction n using Nat.strong_induction_on with
        | _ n ih =>
          intro l hln hl hli
          refine (hflagl l (fun l' h3 h4 => ?_) hli).1 (hF l hl hli)
          exact ih _ (hln ▸ h3) l' rfl ((Fin.lt_def.2 h3).le.trans hl) h4
      exact hall _ j rfl le_rfl hj
    · have hR' : (fun l' : {l' : Fin N // l' < j} => R j.val y l'.1) =
          fun l' : {l' : Fin N // l' < j} => rec2 η ζ z γ k θ ξ σ ρ ω l'.1 :=
        funext fun l' => hrec j.val
          (fun l hl => hearlier hu l (Fin.lt_def.2 hl).le) l'.1 l'.2
      show _ ↔ (fun l' : {l' : Fin N // l' < j} => R j.val y l'.1) ∈ C0
      rw [hR']
      exact h0
  -- the stop cut off at `M` is read off a disk
  have hloc : ∀ M : ℕ, ∀ (c : ℂ) (t r : ℝ), 0 < t → t < r → r < c.im → ∀ u : ℝ,
      ∃ F : Set (Fld (win (points hWin \ Metric.closedBall c t)) × (ℚ → ℂ)), MeasurableSet F ∧
        ∀ᵐ ω ∂P, Disjoint (others2 η z γ k θ ξ σ ρ j ω) (Metric.ball c r) →
          ((min (ρ j ω) (((M : ℝ)) : EReal)).toReal ≤ u ↔
            (restrictField (win (points hWin \ Metric.closedBall c t)) (h ω),
              rayPast (z i) (γ i) k (θ i) u ω) ∈ F) := by
    intro M c t r ht htr hr u
    by_cases hMu : (M : ℝ) ≤ u
    · exact ⟨univ, MeasurableSet.univ, ae_of_all _ fun ω _ =>
        iff_of_true ((cut_le_iff _ _ _).2 (Or.inl hMu)) (mem_univ _)⟩
    obtain ⟨F, G, hF, hG, hFG⟩ := hrd c t r ht htr hr u
    refine ⟨F ∩ {y | u < 0 → y ∉ G}, hF.inter ?_, ?_⟩
    · by_cases hu0 : u < 0
      · simp only [hu0, forall_const]
        exact hG.compl
      · simp only [hu0, IsEmpty.forall_iff, setOf_true, MeasurableSet.univ]
    filter_upwards [hFG] with ω h1 hdis
    obtain ⟨h1F, h1G⟩ := h1 hdis
    rw [cut_le_iff, or_iff_right hMu]
    exact ⟨fun ⟨a, b'⟩ => ⟨h1F.1 a, fun hu0 hm => b' hu0 ((h1G a).2 hm)⟩,
      fun ⟨a, b'⟩ => ⟨h1F.2 a, fun hu0 hm => b' hu0 ((h1G (h1F.2 a)).1 hm)⟩⟩
  have htip := fun M : ℕ => UnionFree.tip_germ_of_local
    (τ := fun ω => (min (ρ j ω) (((M : ℝ)) : EReal)).toReal)
    (T := others2 η z γ k θ ξ σ ρ j) hk hb hlaw (hγ i) hT (hloc M)
  filter_upwards [ae_all_iff.2 htip, hmo] with ω h1 h2
  intro _ _ A s hs hI hpos
  obtain ⟨M, hM⟩ := exists_nat_ge s
  have hτ : (min (ρ j ω) (((M : ℝ)) : EReal)).toReal = s := by
    rw [hs, min_eq_left (EReal.coe_le_coe_iff.2 hM), EReal.toReal_coe]
  have htipM := h1 M
  rw [hτ] at htipM
  -- the complement of the other traces and of the line `i` is the complement of all traces
  have hset : H \ (others2 η z γ k θ ξ σ ρ j ω ∪ closure (A.pos '' (A.I ∩ Iic s)))
      = rest2 η z γ k θ ξ σ ρ ω := by
    have hseen : ∀ l, ξ l = .inr i → seen2 η z γ k θ ξ σ ρ l ω = if ρ l ω = ⊤
        then rayAll (z i) (γ i) k (θ i) ω else if ρ l ω = ⊥ then ∅
        else raySeen (z i) (γ i) k (θ i) (fun ω => (ρ l ω).toReal) ω := fun l hl => by
      unfold seen2
      rw [hl]
      rfl
    have hjs : seen2 η z γ k θ ξ σ ρ j ω = closure (A.pos '' (A.I ∩ Iic s)) := by
      have htop : ρ j ω ≠ ⊤ := by rw [hs]; exact EReal.coe_ne_top s
      have hbot' : ρ j ω ≠ ⊥ := by rw [hs]; exact EReal.coe_ne_bot s
      have hsv : (ρ j ω).toReal = s := by rw [hs, EReal.toReal_coe]
      rw [hseen j hj, if_neg htop, if_neg hbot']
      show closure (A.pos '' (A.I ∩ Iic (ρ j ω).toReal)) = _
      rw [hsv]
    unfold rest2
    congr 1
    refine Subset.antisymm (union_subset ?_ ?_) (iUnion_subset fun l => ?_)
    · exact iUnion₂_subset fun l _ => subset_iUnion (fun l => seen2 η z γ k θ ξ σ ρ l ω) l
    · rw [← hjs]
      exact subset_iUnion (fun l => seen2 η z γ k θ ξ σ ρ l ω) j
    · by_cases hl : ξ l = .inr i
      · have hlj : l ≤ j := hlast l (hl.trans hj.symm)
        have hle : ρ l ω ≤ (s : EReal) := hs ▸ h2 l hlj hl
        have htop : ρ l ω ≠ ⊤ := fun h' => EReal.coe_ne_top s (top_le_iff.1 (h' ▸ hle))
        rw [hseen l hl, if_neg htop]
        split_ifs with hb0
        · exact empty_subset _
        have hle' : (ρ l ω).toReal ≤ s := by
          have := EReal.toReal_le_toReal hle hb0 (EReal.coe_ne_top s)
          rwa [EReal.toReal_coe] at this
        exact (closure_mono (image_mono (inter_subset_inter_right _
          (Iic_subset_Iic.2 hle')))).trans subset_union_right
      · exact (subset_iUnion₂ (s := fun l (_ : ξ l ≠ ξ j) =>
          seen2 η z γ k θ ξ σ ρ l ω) l (by rw [hj]; exact hl)).trans subset_union_left
  rw [← hset]
  exact htipM hI hpos

end IGBlueprint.PrintedIV

#print axioms IGBlueprint.PrintedIV.full2_tip_holds

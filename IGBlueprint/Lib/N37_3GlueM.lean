import IGBlueprint.Lib.N37_3Exh

/-!
# Node 37.3: the glued stage is continuous exactly when it lives forever

* `not_continuous_of_bump`: a function equal to `g` before `L > 0` whose value at `L` has norm
  `bump g L` is not continuous.
* `allCont_glue`: a consistent glueSt of continuous stages with infinite lifetime is continuous.
* `not_continuous_glue`: with finite positive lifetime the glued trace and driver are not continuous.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N37_3Ed

open IGBlueprint IGBlueprint.RootData IGBlueprint.Lib.N37_3Kl
open scoped Classical

/-- **The bump breaks continuity.** -/
theorem not_continuous_of_bump {E : Type*} [NormedAddCommGroup E] {f g : ℝ≥0 → E} {L : ℝ≥0}
    (hL : 0 < L) (hfg : ∀ s < L, f s = g s) (hfL : ‖f L‖ = bump g (L : ℝ≥0∞)) :
    ¬ Continuous f := by
  intro hf
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := L)).exists_bound_of_continuousOn
    hf.continuousOn
  set S : ℝ≥0∞ := ⨆ q : ℚ, if ((N37_3.gq q : ℝ≥0) : ℝ≥0∞) < (L : ℝ≥0∞) then
    ENNReal.ofReal ‖g (N37_3.gq q)‖ else 0 with hS
  have hSle : S ≤ ENNReal.ofReal C := iSup_le fun q => by
    split_ifs with h
    · rw [← hfg _ (ENNReal.coe_lt_coe.1 h)]
      exact ENNReal.ofReal_le_ofReal (hC _ ⟨bot_le, (ENNReal.coe_lt_coe.1 h).le⟩)
    · exact bot_le
  have hSfin : S ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hSle
  have hle : ∀ q : ℚ, N37_3.gq q < L → ‖f (N37_3.gq q)‖ ≤ S.toReal := fun q h => by
    rw [hfg _ h]
    have : ENNReal.ofReal ‖g (N37_3.gq q)‖ ≤ S :=
      le_iSup_of_le q (by rw [if_pos (ENNReal.coe_lt_coe.2 h)])
    exact (ENNReal.ofReal_le_iff_le_toReal hSfin).1 this
  have hL' : (0 : ℝ) < L := hL
  have hq : ∀ n : ℕ, ∃ q : ℚ, max 0 ((L : ℝ) - 1 / ((n : ℝ) + 1)) < q ∧ (q : ℝ) < L := by
    intro n
    have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    exact exists_rat_btwn (max_lt hL' (by linarith))
  choose q hq1 hq2 using hq
  have hgq : ∀ n, ((N37_3.gq (q n) : ℝ≥0) : ℝ) = q n := fun n =>
    Real.coe_toNNReal _ (le_of_lt (lt_of_le_of_lt (le_max_left _ _) (hq1 n)))
  have hlt : ∀ n, N37_3.gq (q n) < L := fun n => by
    rw [← NNReal.coe_lt_coe, hgq]; exact hq2 n
  have htend : Tendsto (fun n => N37_3.gq (q n)) atTop (𝓝 L) := by
    rw [← NNReal.tendsto_coe]
    simp only [hgq]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun n : ℕ => (L : ℝ) - 1 / ((n : ℝ) + 1))
      (h := fun _ => (L : ℝ)) ?_ tendsto_const_nhds (fun n => ((le_max_right _ _).trans (hq1 n).le))
      (fun n => (hq2 n).le)
    have h2 := (tendsto_const_nhds (x := (L : ℝ))).sub
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [sub_zero] at h2
    exact h2
  have hlim := ((hf.tendsto L).comp htend).norm
  have h1 : ‖f L‖ ≤ S.toReal := le_of_tendsto hlim (Eventually.of_forall fun n => hle _ (hlt n))
  rw [hfL] at h1
  unfold bump at h1
  linarith

theorem continuousAt_of_eq_Iio {E : Type*} [TopologicalSpace E] {f g : ℝ≥0 → E} {a t : ℝ≥0}
    (ht : t < a) (h : ∀ s < a, f s = g s) (hg : ContinuousAt g t) : ContinuousAt f t :=
  hg.congr (eventually_of_mem (Iio_mem_nhds ht) fun s hs => (h s hs).symm)

/-- **A consistent glueSt of continuous stages living forever is continuous.** -/
theorem allCont_glue {b : ℕ → Stage} {τ : ℕ → ℝ≥0} (hb : Consistent b τ)
    (hc : ∀ j, AllCont (b j)) (hL : (glueSt b τ).life = ⊤) : AllCont (glueSt b τ) := by
  have key : ∀ t : ℝ≥0, ∃ j, t < τ j := fun t =>
    exists_lt_of_lt_life (by rw [hL]; exact ENNReal.coe_lt_top)
  refine ⟨⟨continuous_iff_continuousAt.2 fun t => ?_, fun e i =>
    continuous_iff_continuousAt.2 fun t => ?_⟩, continuous_iff_continuousAt.2 fun t => ?_⟩
  · obtain ⟨j, hj⟩ := key t
    exact continuousAt_of_eq_Iio hj (fun s hs => (glueSt_apply hb hs).2.1) (hc j).1.1.continuousAt
  · obtain ⟨j, hj⟩ := key t
    exact continuousAt_of_eq_Iio hj (fun s hs => (glueSt_apply hb hs).2.2 e i)
      ((hc j).1.2 e i).continuousAt
  · obtain ⟨j, hj⟩ := key t
    exact continuousAt_of_eq_Iio hj (fun s hs => (glueSt_apply hb hs).1) (hc j).2.continuousAt

/-- **With finite positive lifetime the glued trace and driver are discontinuous.** -/
theorem not_continuous_glue {b : ℕ → Stage} {τ : ℕ → ℝ≥0} (hpos : ∃ j, 0 < τ j)
    (hL : (glueSt b τ).life ≠ ⊤) : ¬ Continuous (glueSt b τ).η ∧ ¬ Continuous (glueSt b τ).W := by
  set L := ⨆ j, ((τ j : ℝ≥0) : ℝ≥0∞) with hLdef
  have hL' : L ≠ ⊤ := hL
  set Ln := L.toNNReal with hLn
  have hLe : L = (Ln : ℝ≥0∞) := (ENNReal.coe_toNNReal hL').symm
  obtain ⟨j, hj⟩ := hpos
  have hpos' : 0 < Ln := by
    have : ((τ j : ℝ≥0) : ℝ≥0∞) ≤ (Ln : ℝ≥0∞) := hLe ▸ le_iSup (fun j => ((τ j : ℝ≥0) : ℝ≥0∞)) j
    exact lt_of_lt_of_le hj (ENNReal.coe_le_coe.1 this)
  have hlt : ∀ s < Ln, (s : ℝ≥0∞) < L := fun s hs => by rw [hLe]; exact ENNReal.coe_lt_coe.2 hs
  have hnl : ¬ ((Ln : ℝ≥0∞) < L) := by rw [hLe]; exact lt_irrefl _
  constructor
  · refine not_continuous_of_bump (g := fun s => (b (idx τ s)).η s) hpos' (fun s hs => ?_) ?_
    · show (if (s : ℝ≥0∞) < L then (b (idx τ s)).η s else _) = _
      rw [if_pos (hlt s hs)]
    · show ‖(if ((Ln : ℝ≥0∞)) < L then (b (idx τ Ln)).η Ln else
        ((bump (fun s => (b (idx τ s)).η s) L : ℝ) : ℂ))‖ = _
      rw [if_neg hnl, Complex.norm_real, Real.norm_of_nonneg (by unfold bump; positivity), ← hLe]
  · refine not_continuous_of_bump (g := fun s => (b (idx τ s)).W s) hpos' (fun s hs => ?_) ?_
    · show (if (s : ℝ≥0∞) < L then (b (idx τ s)).W s else _) = _
      rw [if_pos (hlt s hs)]
    · show ‖(if ((Ln : ℝ≥0∞)) < L then (b (idx τ Ln)).W Ln else
        bump (fun s => (b (idx τ s)).W s) L)‖ = _
      rw [if_neg hnl, Real.norm_of_nonneg (by unfold bump; positivity), ← hLe]

/-! ### Measurability of the glueSt -/

theorem idx_eq_iff (τ : ℕ → ℝ≥0) (t : ℝ≥0) (k : ℕ) :
    idx τ t = k ↔ (t < τ k ∧ ∀ i < k, ¬ t < τ i) ∨ ((∀ j, ¬ t < τ j) ∧ k = 0) := by
  unfold idx
  by_cases hex : ∃ j, t < τ j
  · rw [dif_pos hex, Nat.find_eq_iff]
    constructor
    · intro h; exact Or.inl h
    · rintro (h | ⟨h, -⟩)
      · exact h
      · exact absurd hex (fun ⟨j, hj⟩ => h j hj)
  · rw [dif_neg hex]
    push Not at hex
    constructor
    · rintro rfl; exact Or.inr ⟨fun j => not_lt.2 (hex j), rfl⟩
    · rintro (⟨h, -⟩ | ⟨-, rfl⟩)
      · exact absurd h (not_lt.2 (hex k))
      · rfl

theorem measurable_decide' {α : Type*} [MeasurableSpace α] {p : α → Prop} [DecidablePred p]
    (hp : MeasurableSet {x | p x}) : Measurable fun x => decide (p x) := by
  refine measurable_to_bool ?_
  have e : (fun x => decide (p x)) ⁻¹' {true} = {x | p x} := by ext x; simp
  rw [e]; exact hp

theorem measurable_idx {α : Type*} [MeasurableSpace α] {τ : ℕ → α → ℝ≥0}
    (hτ : ∀ j, Measurable (τ j)) (t : ℝ≥0) : Measurable fun x => idx (fun j => τ j x) t := by
  refine measurable_to_countable' fun k => ?_
  have e : (fun x => idx (fun j => τ j x) t) ⁻¹' {k} =
      ({x | t < τ k x} ∩ ⋂ i, {x | i < k → ¬ t < τ i x}) ∪ ((⋂ j, {x | ¬ t < τ j x}) ∩ {_x | k = 0}) := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, idx_eq_iff, mem_union, mem_inter_iff,
      mem_setOf_eq, mem_iInter]
  rw [e]
  refine ((measurableSet_lt measurable_const (hτ k)).inter (MeasurableSet.iInter fun i => ?_)).union
    ((MeasurableSet.iInter fun j => (measurableSet_lt measurable_const (hτ j)).compl).inter
      (MeasurableSet.const _))
  by_cases hik : i < k
  · have e : {x | i < k → ¬ t < τ i x} = {x | t < τ i x}ᶜ := by
      ext x; simp only [mem_setOf_eq, mem_compl_iff]; exact ⟨fun h => h hik, fun h _ => h⟩
    rw [e]; exact (measurableSet_lt measurable_const (hτ i)).compl
  · have e : {x | i < k → ¬ t < τ i x} = univ := by
      ext x; simp only [mem_setOf_eq, mem_univ, iff_true]; exact fun h => absurd h hik
    rw [e]; exact MeasurableSet.univ

theorem measurable_pick {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {F : ℕ → α → β}
    (hF : ∀ j, Measurable (F j)) {I : α → ℕ} (hI : Measurable I) :
    Measurable fun x => F (I x) x := by
  have h : Measurable fun p : α × ℕ => F p.2 p.1 :=
    measurable_from_prod_countable_left fun j => hF j
  exact h.comp (measurable_id.prodMk hI)

theorem allCont_zStage : AllCont N37_3K0.zStage :=
  ⟨⟨continuous_const, fun _ _ => continuous_const⟩, continuous_const⟩

/-- **The glueSt of a measurable consistent family of continuous stages is measurable.** -/
theorem measurable_glue {α : Type*} [MeasurableSpace α] {b : ℕ → α → Stage}
    (hb : ∀ j, Measurable (b j)) (hc : ∀ j x, AllCont (b j x)) {τ : ℕ → α → ℝ≥0}
    (hτ : ∀ j, Measurable (τ j)) (hcons : ∀ x, Consistent (fun j => b j x) fun j => τ j x)
    (hpos : ∀ x, ∃ j, 0 < τ j x) :
    Measurable fun x => glueSt (fun j => b j x) fun j => τ j x := by
  set L : α → ℝ≥0∞ := fun x => ⨆ j, ((τ j x : ℝ≥0) : ℝ≥0∞) with hLdef
  have hL : Measurable L := Measurable.iSup fun j => measurable_coe_nnreal_ennreal.comp (hτ j)
  have hI := measurable_idx hτ
  have hWr : ∀ t, Measurable fun x => (b (idx (fun j => τ j x) t) x).W t := fun t =>
    measurable_pick (fun j => (N37_3Stage.measurable_W_at t).comp (hb j)) (hI t)
  have hηr : ∀ t, Measurable fun x => (b (idx (fun j => τ j x) t) x).η t := fun t =>
    measurable_pick (fun j => (measurable_etaK t).comp (hb j)) (hI t)
  have hlt : ∀ t : ℝ≥0, MeasurableSet {x | (t : ℝ≥0∞) < L x} := fun t =>
    measurableSet_lt measurable_const hL
  have hbumpW : Measurable fun x => bump (fun s => (b (idx (fun j => τ j x) s) x).W s) (L x) := by
    unfold bump
    refine (Measurable.ennreal_toReal (Measurable.iSup fun q => Measurable.ite (hlt _)
      (ENNReal.measurable_ofReal.comp (measurable_norm.comp (hWr _))) measurable_const)).add_const 1
  have hbumpη : Measurable fun x => bump (fun s => (b (idx (fun j => τ j x) s) x).η s) (L x) := by
    unfold bump
    refine (Measurable.ennreal_toReal (Measurable.iSup fun q => Measurable.ite (hlt _)
      (ENNReal.measurable_ofReal.comp (measurable_norm.comp (hηr _))) measurable_const)).add_const 1
  have hW : Measurable fun x => (glueSt (fun j => b j x) fun j => τ j x).W :=
    measurable_pi_iff.2 fun t => Measurable.ite (hlt t) (hWr t) hbumpW
  have hV : Measurable fun x => (glueSt (fun j => b j x) fun j => τ j x).V :=
    measurable_pi_iff.2 fun e => measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun t =>
      measurable_pick (fun j => (N37_3Stage.measurable_V_at e i t).comp (hb j)) (hI t)
  have hη : Measurable fun x => (glueSt (fun j => b j x) fun j => τ j x).η :=
    measurable_pi_iff.2 fun t => Measurable.ite (hlt t) (hηr t)
      (Complex.measurable_ofReal.comp hbumpη)
  have hcontL : ∀ x, (AllCont (glueSt (fun j => b j x) fun j => τ j x) ↔ L x = ⊤) ∧
      ((∃ _ : Continuous (glueSt (fun j => b j x) fun j => τ j x).η, True) ↔ L x = ⊤) := by
    intro x
    by_cases hx : L x = ⊤
    · have h := allCont_glue (hcons x) (fun j => hc j x) hx
      exact ⟨⟨fun _ => hx, fun _ => h⟩, ⟨fun _ => hx, fun _ => ⟨h.2, trivial⟩⟩⟩
    · have h := not_continuous_glue (b := fun j => b j x) (hpos x) hx
      exact ⟨⟨fun h' => absurd h'.1.1 h.2, fun h' => absurd h' hx⟩,
        ⟨fun ⟨h', _⟩ => absurd h' h.1, fun h' => absurd h' hx⟩⟩
  have hmL : MeasurableSet {x | L x = ⊤} := hL (measurableSet_singleton ⊤)
  have hdec : Measurable fun x => decide (Continuous (glueSt (fun j => b j x) fun j => τ j x).W ∧
      ∀ s i, Continuous ((glueSt (fun j => b j x) fun j => τ j x).V s i)) := by
    have e : (fun x => decide (Continuous (glueSt (fun j => b j x) fun j => τ j x).W ∧
        ∀ s i, Continuous ((glueSt (fun j => b j x) fun j => τ j x).V s i))) =
        fun x => decide (L x = ⊤) := funext fun x => by
      rw [decide_eq_decide]
      constructor
      · intro h
        by_contra hx
        exact (not_continuous_glue (b := fun j => b j x) (hpos x) hx).2 h.1
      · intro hx
        exact (allCont_glue (hcons x) (fun j => hc j x) hx).1
    rw [e]; exact measurable_decide' hmL
  have hD : Measurable fun x => (glueSt (fun j => b j x) fun j => τ j x).toDrive :=
    StageLaw.measurable_of_comap (hW.prodMk (hV.prodMk (hL.prodMk hdec)))
  have hfl : Measurable fun x => decide (Continuous (glueSt (fun j => b j x) fun j => τ j x).η) := by
    have e : (fun x => decide (Continuous (glueSt (fun j => b j x) fun j => τ j x).η)) =
        fun x => decide (L x = ⊤) := funext fun x => by
      rw [decide_eq_decide]
      constructor
      · intro h
        by_contra hx
        exact (not_continuous_glue (b := fun j => b j x) (hpos x) hx).1 h
      · intro hx
        exact (allCont_glue (hcons x) (fun j => hc j x) hx).2
    rw [e]; exact measurable_decide' hmL
  exact StageLaw.measurable_of_comap (hD.prodMk (hη.prodMk hfl))

end IGBlueprint.Lib.N37_3Ed

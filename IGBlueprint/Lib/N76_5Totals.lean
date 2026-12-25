import IGBlueprint.Lib.N76_5Compensate
import IGBlueprint.Lib.N76_1Readings

/-! The compensation identity for a function of the bead time and the two shore totals before it. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical BoundedContinuousFunction

namespace IGBlueprint.N765

/-- The length of a shore of a bead, read from its field. -/
def beadLen (γ : ℝ) (s : Side) (h : Fld quantumStrip) : ℝ≥0∞ :=
  stripLengthLimit γ (stripShore h s) univ

theorem measurable_beadLen (γ : ℝ) (s : Side) : Measurable (beadLen γ s) :=
  (Measure.measurable_coe .univ).comp ((Lib.N76_1Readings.measurable_stripLengthLimit γ).comp
    ((Lib.N76_1Readings.quantumReadingsMeasurable γ).2.2.1 s))

/-- The two shore totals of the beads before time `t`. -/
def totals (γ : ℝ) (D : BeadSequence) (t : ℝ) : ℝ≥0∞ × ℝ≥0∞ :=
  (sideMass γ D .left (Ioo 0 t), sideMass γ D .right (Ioo 0 t))

/-- Beads with time in `[0,2]` and a shore longer than `1/(m+1)`. -/
def piece (γ : ℝ) (m : ℕ) : Set (ℝ × Fld quantumStrip) :=
  Icc 0 2 ×ˢ {h | (m + 1 : ℝ≥0∞)⁻¹ < beadLen γ .left h ∨ (m + 1 : ℝ≥0∞)⁻¹ < beadLen γ .right h}

theorem measurableSet_piece (γ : ℝ) (m : ℕ) : MeasurableSet (piece γ m) :=
  measurableSet_Icc.prod ((measurableSet_lt measurable_const (measurable_beadLen γ .left)).union
    (measurableSet_lt measurable_const (measurable_beadLen γ .right)))

/-- The shore total of the beads of the piece `m` before time `t`. -/
def pieceSum (γ : ℝ) (m : ℕ) (s : Side) (D : BeadSequence) (t : ℝ) : ℝ≥0∞ :=
  ∑' k, if beadPoint D k ∈ piece γ m ∧ (D k).1 ∈ Ioo 0 t then beadLen γ s (D k).2.field else 0

def pieceTotals (γ : ℝ) (m : ℕ) (D : BeadSequence) (t : ℝ) : ℝ≥0∞ × ℝ≥0∞ :=
  (pieceSum γ m .left D t, pieceSum γ m .right D t)

theorem measurable_beadSum (γ : ℝ) (s : Side) {α : Type*} [MeasurableSpace α]
    {S : Set (ℝ × Fld quantumStrip)} (hS : MeasurableSet S) {d : α → BeadSequence} {t : α → ℝ}
    (hd : Measurable d) (ht : Measurable t) :
    Measurable fun a => ∑' k, if beadPoint (d a) k ∈ S ∧ (d a k).1 ∈ Ioo 0 (t a)
      then beadLen γ s (d a k).2.field else 0 := by
  refine Measurable.ennreal_tsum fun k => ?_
  have hp : Measurable fun a => beadPoint (d a) k := (measurable_beadPoint k).comp hd
  refine Measurable.ite ((hp hS).inter ?_) ((measurable_beadLen γ s).comp hp.snd) measurable_const
  exact (measurableSet_lt measurable_const hp.fst).inter (measurableSet_lt hp.fst ht)

theorem tendsto_pieceSum (γ : ℝ) (s : Side) (D : BeadSequence) {t : ℝ} (ht : t ≤ 2) :
    Tendsto (fun m => pieceSum γ m s D t) atTop (𝓝 (sideMass γ D s (Ioo 0 t))) := by
  set g : ℕ → ℕ → ℝ≥0∞ := fun m k =>
    if beadPoint D k ∈ piece γ m ∧ (D k).1 ∈ Ioo 0 t then beadLen γ s (D k).2.field else 0 with hg
  have hmono : Monotone g := by
    intro m n hmn k
    have hinv : (n + 1 : ℝ≥0∞)⁻¹ ≤ (m + 1 : ℝ≥0∞)⁻¹ :=
      ENNReal.inv_le_inv.2 (by exact_mod_cast Nat.add_le_add_right hmn 1)
    simp only [hg]
    split_ifs with h1 h2
    · exact le_rfl
    · exact (h2 ⟨⟨h1.1.1, h1.1.2.imp (lt_of_le_of_lt hinv) (lt_of_le_of_lt hinv)⟩, h1.2⟩).elim
    · exact zero_le
    · exact le_rfl
  have hsup : ∀ k, ⨆ m, g m k =
      if (D k).1 ∈ Ioo 0 t then beadLen γ s (D k).2.field else 0 := by
    intro k
    refine le_antisymm (iSup_le fun m => ?_) ?_
    · simp only [hg]
      split_ifs with h1 h2
      · exact le_rfl
      · exact (h2 h1.2).elim
      all_goals exact zero_le
    · split_ifs with h1
      swap
      · exact zero_le
      rcases eq_or_ne (beadLen γ s (D k).2.field) 0 with h0 | h0
      · rw [h0]; exact zero_le
      obtain ⟨m, hm⟩ := ENNReal.exists_inv_nat_lt h0
      have hm' : (m + 1 : ℝ≥0∞)⁻¹ < beadLen γ s (D k).2.field :=
        lt_of_le_of_lt (ENNReal.inv_le_inv.2 le_self_add) hm
      have hmem : beadPoint D k ∈ piece γ m := by
        refine ⟨⟨h1.1.le, h1.2.le.trans ht⟩, ?_⟩
        cases s
        · exact Or.inl hm'
        · exact Or.inr hm'
      refine le_iSup_of_le m ?_
      simp only [hg, if_pos (And.intro hmem h1), le_refl]
  have hlim : sideMass γ D s (Ioo 0 t) = ⨆ m, ∑' k, g m k := by
    have h1 := lintegral_iSup (μ := Measure.count) (f := g) (fun _ => measurable_of_countable _) hmono
    simp only [lintegral_count] at h1
    rw [← h1]
    refine tsum_congr fun k => ?_
    rw [hsup k]
    by_cases h : (D k).1 ∈ Ioo 0 t
    · rw [if_pos h, if_pos h]; rfl
    · rw [if_neg h, if_neg h]
  rw [hlim]
  exact tendsto_atTop_iSup fun m n hmn => ENNReal.tsum_le_tsum fun k => hmono hmn k

/-- **Compensation with the shore totals.** `hQ` is the finiteness of the disk law on long shores,
`hLib` the Poisson facts of the library (uniqueness and the Mecke formula). -/
theorem bead_compensation_totals {γ W : ℝ} {P : Measure BeadSequence} (h : quantumWedge γ W P)
    (hQ : ∀ N, diskHeightLaw γ W N → BeadCounts P N →
      ∀ s (ε : ℝ≥0∞), 0 < ε → N {f | ε < beadLen γ s f} < ⊤)
    (hLib : ∀ M : Measure (ℝ × Fld quantumStrip), IsFiniteMeasure M →
      ∃ L₀, PoissonUnique M L₀ ∧ MeckeIdentity M L₀) :
    ∃ N : Measure (Fld quantumStrip), diskHeightLaw γ W N ∧ BeadCounts P N ∧
      ∀ (m₀ : ℕ) (A : Set (ℝ × Fld quantumStrip)), MeasurableSet A → A ⊆ piece γ m₀ →
        ∀ φ : ℝ × ℝ≥0∞ × ℝ≥0∞ → ℝ≥0∞, Measurable φ →
          ∫⁻ D, ∑' n, A.indicator (fun x => φ (x.1, totals γ D x.1)) (beadPoint D n) ∂P =
            ∫⁻ x in A, ∫⁻ D, φ (x.1, totals γ D x.1) ∂P ∂(volume.restrict (Ioi 0)).prod N := by
  have hP : IsProbabilityMeasure P := h.1
  obtain ⟨N, hN, hcnt, hc⟩ := bead_compensation h
  refine ⟨N, hN, hcnt, fun m₀ A hA hAm φ hφ => ?_⟩
  have : SFinite N := by
    obtain ⟨X, G, hX, hG, e⟩ := hN
    have := hX.1
    have := hG.1
    rw [e]; unfold diskSamples weight; infer_instance
  set I := (volume.restrict (Ioi (0 : ℝ))).prod N with hI
  have hfin : ∀ m, I (piece γ m) < ⊤ := by
    intro m
    have hε : (0 : ℝ≥0∞) < (m + 1 : ℝ≥0∞)⁻¹ := ENNReal.inv_pos.2 (by simp)
    rw [hI, piece, Measure.prod_prod]
    refine ENNReal.mul_lt_top ?_ ?_
    · exact lt_of_le_of_lt (Measure.restrict_apply_le _ _) measure_Icc_lt_top
    · exact lt_of_le_of_lt (measure_union_le _ _)
        (ENNReal.add_lt_top.2 ⟨hQ N hN hcnt .left _ hε, hQ N hN hcnt .right _ hε⟩)
  have hAfin : I A < ⊤ := lt_of_le_of_lt (measure_mono hAm) (hfin m₀)
  have hpiece : Monotone (piece γ) := by
    intro m n hmn x hx
    have hinv : (n + 1 : ℝ≥0∞)⁻¹ ≤ (m + 1 : ℝ≥0∞)⁻¹ :=
      ENNReal.inv_le_inv.2 (by exact_mod_cast Nat.add_le_add_right hmn 1)
    exact ⟨hx.1, hx.2.imp (lt_of_le_of_lt hinv) (lt_of_le_of_lt hinv)⟩
  -- the identity on a finite piece
  have hstep : ∀ m, m₀ ≤ m → ∀ ψ : ℝ × ℝ≥0∞ × ℝ≥0∞ → ℝ≥0∞, Measurable ψ →
      ∫⁻ D, ∑' n, A.indicator (fun x => ψ (x.1, pieceTotals γ m D x.1)) (beadPoint D n) ∂P =
        ∫⁻ x in A, ∫⁻ D, ψ (x.1, pieceTotals γ m D x.1) ∂P ∂I := by
    intro m hm ψ hψ
    have hAS : A ⊆ piece γ m := hAm.trans (hpiece hm)
    obtain ⟨hfinite, hrest⟩ := hc (piece γ m) (measurableSet_piece γ m) (hfin m)
    have : IsFiniteMeasure (I.restrict (piece γ m)) := isFiniteMeasure_restrict.2 (hfin m).ne
    obtain ⟨L₀, hU, hM⟩ := hLib _ this
    let κ := finKernel (Y := ℝ × Fld quantumStrip)
    let Z : Side → Measure (ℝ × Fld quantumStrip) → ℝ → ℝ≥0∞ := fun s C t =>
      ∫⁻ y, {y | y.1 ∈ Ioo 0 t}.indicator (fun y => beadLen γ s y.2) y ∂κ C
    let F : ℝ × Fld quantumStrip → Measure (ℝ × Fld quantumStrip) → ℝ≥0∞ := fun x C =>
      A.indicator (fun x => ψ (x.1, Z .left C x.1, Z .right C x.1)) x
    have hZ : ∀ s, Measurable fun p : (ℝ × Fld quantumStrip) × Measure (ℝ × Fld quantumStrip) =>
        Z s p.2 p.1.1 := by
      intro s
      have hg : Measurable fun q : ((ℝ × Fld quantumStrip) × Measure (ℝ × Fld quantumStrip)) ×
          (ℝ × Fld quantumStrip) =>
          {q | q.2.1 ∈ Ioo 0 q.1.1.1}.indicator (fun q => beadLen γ s q.2.2) q := by
        refine ((measurable_beadLen γ s).comp measurable_snd.snd).indicator ?_
        exact (measurableSet_lt measurable_const measurable_snd.fst).inter
          (measurableSet_lt measurable_snd.fst measurable_fst.fst.fst)
      exact hg.lintegral_kernel_prod_right' (κ := κ.comap Prod.snd measurable_snd)
    have hF : Measurable fun p : (ℝ × Fld quantumStrip) × Measure (ℝ × Fld quantumStrip) =>
        F p.1 p.2 :=
      (hψ.comp (measurable_fst.fst.prodMk ((hZ .left).prodMk (hZ .right)))).indicator
        (measurable_fst hA)
    have hsum : ∀ D, beadConfig (piece γ m) D univ < ⊤ → ∀ s t,
        Z s (beadConfig (piece γ m) D) t = pieceSum γ m s D t := by
      intro D hD s t
      have hg : Measurable fun y : ℝ × Fld quantumStrip =>
          {y | y.1 ∈ Ioo 0 t}.indicator (fun y => beadLen γ s y.2) y :=
        ((measurable_beadLen γ s).comp measurable_snd).indicator
          (measurable_fst measurableSet_Ioo)
      change ∫⁻ y, _ ∂finKernel (beadConfig (piece γ m) D) = _
      rw [finKernel_eq hD, lintegral_beadConfig (measurableSet_piece γ m) hg]
      refine tsum_congr fun k => ?_
      by_cases h1 : beadPoint D k ∈ piece γ m
      · by_cases h2 : (D k).1 ∈ Ioo 0 t
        · rw [if_pos ⟨h1, h2⟩, indicator_of_mem h1,
            indicator_of_mem (show beadPoint D k ∈ {y | y.1 ∈ Ioo 0 t} from h2)]
          rfl
        · rw [if_neg fun h => h2 h.2, indicator_of_mem h1,
            indicator_of_notMem (show beadPoint D k ∉ {y | y.1 ∈ Ioo 0 t} from h2)]
      · rw [if_neg fun h => h1 h.1, indicator_of_notMem h1]
    have hadd : ∀ D, beadConfig (piece γ m) D univ < ⊤ → ∀ s (x : ℝ × Fld quantumStrip),
        Z s (beadConfig (piece γ m) D + Measure.dirac x) x.1 = pieceSum γ m s D x.1 := by
      intro D hD s x
      have hD' : (beadConfig (piece γ m) D + Measure.dirac x) univ < ⊤ := by
        rw [Measure.add_apply]; exact ENNReal.add_lt_top.2 ⟨hD, by simp⟩
      have hg : Measurable fun y : ℝ × Fld quantumStrip =>
          {y | y.1 ∈ Ioo 0 x.1}.indicator (fun y => beadLen γ s y.2) y :=
        ((measurable_beadLen γ s).comp measurable_snd).indicator
          (measurable_fst measurableSet_Ioo)
      rw [← hsum D hD]
      change ∫⁻ y, _ ∂finKernel _ = ∫⁻ y, _ ∂finKernel (beadConfig (piece γ m) D)
      rw [finKernel_eq hD', finKernel_eq hD, lintegral_add_measure, lintegral_dirac' _ hg,
        indicator_of_notMem (show x ∉ {y | y.1 ∈ Ioo 0 x.1} from fun h => lt_irrefl _ h.2), add_zero]
    have key := hrest L₀ hU hM F hF
    have eL : ∫⁻ D, ∑' n, (piece γ m).indicator (fun x => F x (beadConfig (piece γ m) D))
        (beadPoint D n) ∂P =
        ∫⁻ D, ∑' n, A.indicator (fun x => ψ (x.1, pieceTotals γ m D x.1)) (beadPoint D n) ∂P := by
      refine lintegral_congr_ae ?_
      filter_upwards [hfinite] with D hD
      refine tsum_congr fun n => ?_
      by_cases h1 : beadPoint D n ∈ A
      · rw [indicator_of_mem (hAS h1), indicator_of_mem h1]
        change A.indicator _ _ = _
        rw [indicator_of_mem h1, hsum D hD, hsum D hD]
        rfl
      · rw [indicator_of_notMem h1]
        refine indicator_apply_eq_zero.2 fun _ => ?_
        exact indicator_of_notMem h1 _
    have eR : ∫⁻ x in piece γ m, ∫⁻ D, F x (beadConfig (piece γ m) D + Measure.dirac x) ∂P ∂I =
        ∫⁻ x in A, ∫⁻ D, ψ (x.1, pieceTotals γ m D x.1) ∂P ∂I := by
      have e : ∀ x, ∫⁻ D, F x (beadConfig (piece γ m) D + Measure.dirac x) ∂P =
          A.indicator (fun x => ∫⁻ D, ψ (x.1, pieceTotals γ m D x.1) ∂P) x := by
        intro x
        by_cases h1 : x ∈ A
        · rw [indicator_of_mem h1]
          refine lintegral_congr_ae ?_
          filter_upwards [hfinite] with D hD
          change A.indicator _ _ = _
          rw [indicator_of_mem h1, hadd D hD, hadd D hD]
          rfl
        · rw [indicator_of_notMem h1]
          have : ∀ D : BeadSequence, F x (beadConfig (piece γ m) D + Measure.dirac x) = 0 :=
            fun D => indicator_of_notMem h1 _
          simp [this]
      simp_rw [e]
      rw [lintegral_indicator hA, Measure.restrict_restrict hA, inter_eq_left.2 hAS]
    rw [← eL, key, eR]
  -- the two measures of the time and the totals
  have htot : Measurable fun p : ℝ × BeadSequence => totals γ p.2 p.1 := by
    have : ∀ s, Measurable fun p : ℝ × BeadSequence => sideMass γ p.2 s (Ioo 0 p.1) := by
      intro s
      refine Measurable.ennreal_tsum fun k => ?_
      have hp : Measurable fun p : ℝ × BeadSequence => beadPoint p.2 k :=
        (measurable_beadPoint k).comp measurable_snd
      exact Measurable.ite ((measurableSet_lt measurable_const hp.fst).inter
        (measurableSet_lt hp.fst measurable_fst)) ((measurable_beadLen γ s).comp hp.snd)
        measurable_const
    exact (this .left).prodMk (this .right)
  set E : Set (BeadSequence × ℕ) := {p | beadPoint p.1 p.2 ∈ A} with hE
  set a : BeadSequence × ℕ → ℝ × ℝ≥0∞ × ℝ≥0∞ := fun p =>
    ((p.1 p.2).1, totals γ p.1 (p.1 p.2).1) with ha
  set b : (ℝ × Fld quantumStrip) × BeadSequence → ℝ × ℝ≥0∞ × ℝ≥0∞ := fun p =>
    (p.1.1, totals γ p.2 p.1.1) with hb
  have hEm : MeasurableSet E :=
    (measurable_from_prod_countable_left fun n => measurable_beadPoint n) hA
  have ham : Measurable a := by
    refine measurable_from_prod_countable_left fun n => ?_
    have ht : Measurable fun D : BeadSequence => (D n).1 := (measurable_beadPoint n).fst
    exact ht.prodMk (htot.comp (ht.prodMk measurable_id))
  have hbm : Measurable b :=
    measurable_fst.fst.prodMk (htot.comp (measurable_fst.fst.prodMk measurable_snd))
  set μ₁ := ((P.prod Measure.count).restrict E).map a with hμ₁
  set μ₂ := ((I.restrict A).prod P).map b with hμ₂
  have e₁ : ∀ ψ : ℝ × ℝ≥0∞ × ℝ≥0∞ → ℝ≥0∞, Measurable ψ → ∫⁻ z, ψ z ∂μ₁ =
      ∫⁻ D, ∑' n, A.indicator (fun x => ψ (x.1, totals γ D x.1)) (beadPoint D n) ∂P := by
    intro ψ hψ
    rw [hμ₁, lintegral_map hψ ham, ← lintegral_indicator hEm,
      lintegral_prod (E.indicator fun p => ψ (a p))
        (((hψ.comp ham).indicator hEm).aemeasurable)]
    refine lintegral_congr fun D => ?_
    rw [lintegral_count]
    rfl
  have : IsFiniteMeasure (I.restrict A) := isFiniteMeasure_restrict.2 hAfin.ne
  have e₂ : ∀ ψ : ℝ × ℝ≥0∞ × ℝ≥0∞ → ℝ≥0∞, Measurable ψ → ∫⁻ z, ψ z ∂μ₂ =
      ∫⁻ x in A, ∫⁻ D, ψ (x.1, totals γ D x.1) ∂P ∂I := by
    intro ψ hψ
    rw [hμ₂, lintegral_map hψ hbm, lintegral_prod (fun p => ψ (b p)) (hψ.comp hbm).aemeasurable]
  -- the limit of the pieces, for bounded continuous functions
  have hcont : ∀ f : ℝ × ℝ≥0∞ × ℝ≥0∞ →ᵇ ℝ≥0, ∫⁻ z, f z ∂μ₁ = ∫⁻ z, f z ∂μ₂ := by
    intro f
    set ψ : ℝ × ℝ≥0∞ × ℝ≥0∞ → ℝ≥0∞ := fun z => (f z : ℝ≥0∞) with hψdef
    have hψ : Measurable ψ := f.continuous.measurable.coe_nnreal_ennreal
    set C : ℝ≥0∞ := (nndist f 0 : ℝ≥0∞) with hC
    have hψC : ∀ z, ψ z ≤ C := fun z => by
      have := BoundedContinuousFunction.NNReal.upper_bound f z
      exact ENNReal.coe_le_coe.2 this
    have hCt : C ≠ ⊤ := ENNReal.coe_ne_top
    have hlim : ∀ (D : BeadSequence) (t : ℝ), t ≤ 2 →
        Tendsto (fun m => ψ (t, pieceTotals γ m D t)) atTop (𝓝 (ψ (t, totals γ D t))) := by
      intro D t ht
      have h2 : Tendsto (fun m => (t, pieceTotals γ m D t)) atTop (𝓝 (t, totals γ D t)) :=
        tendsto_const_nhds.prodMk_nhds
          ((tendsto_pieceSum γ .left D ht).prodMk_nhds (tendsto_pieceSum γ .right D ht))
      exact ENNReal.tendsto_coe.2 ((f.continuous.tendsto _).comp h2)
    have hbound : ∫⁻ D, ∑' n, A.indicator (fun _ => C) (beadPoint D n) ∂P ≠ ⊤ := by
      have := hstep m₀ le_rfl (fun _ => C) measurable_const
      rw [this]
      simp only [lintegral_const, measure_univ, mul_one, Measure.restrict_apply_univ]
      exact ENNReal.mul_ne_top hCt hAfin.ne
    have hm1 : ∀ m, Measurable fun D : BeadSequence =>
        ∑' n, A.indicator (fun x => ψ (x.1, pieceTotals γ m D x.1)) (beadPoint D n) := by
      intro m
      refine Measurable.ennreal_tsum fun n => ?_
      have ht : Measurable fun D : BeadSequence => (D n).1 := (measurable_beadPoint n).fst
      have hz : ∀ s, Measurable fun D : BeadSequence => pieceSum γ m s D (D n).1 := fun s =>
        measurable_beadSum γ s (measurableSet_piece γ m) measurable_id ht
      exact (hψ.comp (ht.prodMk ((hz .left).prodMk (hz .right)))).indicator
        (measurable_beadPoint n hA)
    have hL : Tendsto (fun m => ∫⁻ D, ∑' n,
        A.indicator (fun x => ψ (x.1, pieceTotals γ m D x.1)) (beadPoint D n) ∂P) atTop
        (𝓝 (∫⁻ D, ∑' n, A.indicator (fun x => ψ (x.1, totals γ D x.1)) (beadPoint D n) ∂P)) := by
      refine tendsto_lintegral_of_dominated_convergence
        (fun D => ∑' n, A.indicator (fun _ => C) (beadPoint D n)) hm1 (fun m => ?_) hbound ?_
      · exact Eventually.of_forall fun D => ENNReal.tsum_le_tsum fun n =>
          indicator_le_indicator (hψC _)
      · have hb : ∀ᵐ D ∂P, ∑' n, A.indicator (fun _ => C) (beadPoint D n) < ⊤ := by
          refine ae_lt_top ?_ hbound
          exact Measurable.ennreal_tsum fun n => measurable_const.indicator (measurable_beadPoint n hA)
        filter_upwards [hb] with D hD
        have := tendsto_lintegral_of_dominated_convergence (μ := Measure.count)
          (F := fun m n => A.indicator (fun x => ψ (x.1, pieceTotals γ m D x.1)) (beadPoint D n))
          (f := fun n => A.indicator (fun x => ψ (x.1, totals γ D x.1)) (beadPoint D n))
          (fun n => A.indicator (fun _ => C) (beadPoint D n)) (fun _ => measurable_of_countable _)
          (fun m => Eventually.of_forall fun n => indicator_le_indicator (hψC _))
          (by rw [lintegral_count]; exact hD.ne)
          (Eventually.of_forall fun n => by
            by_cases h1 : beadPoint D n ∈ A
            · simp only [indicator_of_mem h1]
              exact hlim D _ (hAm h1).1.2
            · simp only [indicator_of_notMem h1, tendsto_const_nhds])
        simpa only [lintegral_count] using this
    have hR : Tendsto (fun m => ∫⁻ x in A, ∫⁻ D, ψ (x.1, pieceTotals γ m D x.1) ∂P ∂I) atTop
        (𝓝 (∫⁻ x in A, ∫⁻ D, ψ (x.1, totals γ D x.1) ∂P ∂I)) := by
      have hj : ∀ m, Measurable fun p : (ℝ × Fld quantumStrip) × BeadSequence =>
          ψ (p.1.1, pieceTotals γ m p.2 p.1.1) := by
        intro m
        have hz : ∀ s, Measurable fun p : (ℝ × Fld quantumStrip) × BeadSequence =>
            pieceSum γ m s p.2 p.1.1 := fun s =>
          measurable_beadSum γ s (measurableSet_piece γ m) measurable_snd measurable_fst.fst
        exact hψ.comp (measurable_fst.fst.prodMk ((hz .left).prodMk (hz .right)))
      refine tendsto_lintegral_of_dominated_convergence (fun _ => C)
        (fun m => (hj m).lintegral_prod_right') (fun m => ?_) ?_ ?_
      · exact Eventually.of_forall fun x => (lintegral_mono fun D => hψC _).trans (by simp)
      · rw [lintegral_const, Measure.restrict_apply_univ]
        exact ENNReal.mul_ne_top hCt hAfin.ne
      · filter_upwards [ae_restrict_mem hA] with x hx
        refine tendsto_lintegral_of_dominated_convergence (fun _ => C)
          (fun m => (hj m).comp measurable_prodMk_left)
          (fun m => Eventually.of_forall fun D => hψC _) (by simpa using hCt)
          (Eventually.of_forall fun D => hlim D _ (hAm hx).1.2)
    rw [e₁ ψ hψ, e₂ ψ hψ]
    refine tendsto_nhds_unique (hL.congr' ?_) hR
    filter_upwards [eventually_ge_atTop m₀] with m hm
    exact hstep m hm ψ hψ
  have : IsFiniteMeasure μ₂ := by rw [hμ₂]; infer_instance
  have : IsFiniteMeasure μ₁ := by
    refine ⟨?_⟩
    have h1 := hcont (BoundedContinuousFunction.const _ 1)
    simp only [BoundedContinuousFunction.const_apply, ENNReal.coe_one, lintegral_const, one_mul] at h1
    rw [h1]; exact measure_lt_top _ _
  have e : μ₁ = μ₂ := ext_of_forall_lintegral_eq_of_IsFiniteMeasure hcont
  rw [← e₁ φ hφ, ← e₂ φ hφ, e]

end IGBlueprint.N765

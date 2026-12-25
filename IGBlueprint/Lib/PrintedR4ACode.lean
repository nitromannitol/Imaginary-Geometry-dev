import IGBlueprint.Lib.PrintedR4ADriveStmt
import IGBlueprint.Lib.AeOfMapEq
import IGBlueprint.Lib.PrintedR4ATrace
import InteractingSLE.Spec.Supplement.LPTrace

/-!
# Carrying a property of the drive from one coupling to another

The drive at rational times, its law from the events at finitely many times, and the transfer of
the simplicity of the line by that law.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical NNReal ENNReal

namespace IGBlueprint.PrintedIV.R4A.Transfer

open IGBlueprint IGBlueprint.PrintedIV
open InteractingSLE

theorem dense_nnrat : Dense (range fun q : ℚ≥0 => (q : ℝ≥0)) := by
  refine dense_of_exists_between fun a b hab => ?_
  obtain ⟨q, haq, hqb⟩ := exists_rat_btwn (NNReal.coe_lt_coe.2 hab)
  have hq : (0 : ℚ) ≤ q := by exact_mod_cast (a.coe_nonneg.trans_lt haq).le
  have e : ((q.toNNRat : ℝ≥0) : ℝ) = (q : ℝ) :=
    (map_nnratCast NNReal.toRealHom q.toNNRat).trans
      ((Rat.cast_nnratCast (K := ℝ) q.toNNRat).symm.trans
        (congrArg (fun r : ℚ => (r : ℝ)) (Rat.coe_toNNRat q hq)))
  refine ⟨_, ⟨q.toNNRat, rfl⟩, ?_, ?_⟩
  · exact NNReal.coe_lt_coe.1 (lt_of_lt_of_eq haq e.symm)
  · exact NNReal.coe_lt_coe.1 (lt_of_eq_of_lt e hqb)

theorem exists_nnrat_between {a b : ℝ≥0∞} (h : a < b) :
    ∃ q : ℚ≥0, a < ((q : ℝ≥0) : ℝ≥0∞) ∧ ((q : ℝ≥0) : ℝ≥0∞) < b := by
  obtain ⟨c, hac, hcb⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 h
  obtain ⟨d, hcd, hdb⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hcb
  obtain ⟨_, ⟨q, rfl⟩, h1, h2⟩ :=
    dense_nnrat.exists_between (ENNReal.coe_lt_coe.1 hcd)
  exact ⟨q, hac.trans (ENNReal.coe_lt_coe.2 h1), (ENNReal.coe_lt_coe.2 h2).trans hdb⟩

/-- The drive at rational times before the lifetime, with a mark for "before". -/
def code {Ω : Type} (W : ℝ≥0 → Ω → ℝ) (ζ : Ω → ℝ≥0∞) (ω : Ω) : ℚ≥0 → ℝ × Bool :=
  fun q => if ((q : ℝ≥0) : ℝ≥0∞) < ζ ω then (W q ω, true) else (0, false)

theorem measurable_killed {Ω : Type} [MeasurableSpace Ω] {nL nR : ℕ} {W : ℝ≥0 → Ω → ℝ}
    {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞}
    (hX : IsMeasurableKilledDriving W VL VR ζ) (r : ℝ≥0) :
    MeasurableSet {ω | (r : ℝ≥0∞) < ζ ω} ∧
      Measurable (fun ω => if (r : ℝ≥0∞) < ζ ω then W r ω else 0) := by
  have h1 : MeasurableSet {ω | (r : ℝ≥0∞) < ζ ω} := by
    simpa using hX r univ MeasurableSet.univ
  refine ⟨h1, fun B hB => ?_⟩
  have h2 := hX r (Prod.fst ⁻¹' B) (measurable_fst hB)
  have e : (fun ω => if (r : ℝ≥0∞) < ζ ω then W r ω else 0) ⁻¹' B
      = {ω | (r : ℝ≥0∞) < ζ ω ∧ (W r ω, fun i => VL i r ω, fun i => VR i r ω) ∈ Prod.fst ⁻¹' B}
        ∪ ({ω | (r : ℝ≥0∞) < ζ ω}ᶜ ∩ {_ω | (0 : ℝ) ∈ B}) := by
    ext ω
    by_cases h : (r : ℝ≥0∞) < ζ ω <;> simp [h]
  rw [e]
  exact h2.union (h1.compl.inter (MeasurableSet.const _))

theorem measurable_code {Ω : Type} [MeasurableSpace Ω] {nL nR : ℕ} {W : ℝ≥0 → Ω → ℝ}
    {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞}
    (hX : IsMeasurableKilledDriving W VL VR ζ) : Measurable (code W ζ) := by
  refine Measurable.of_eval fun q => ?_
  obtain ⟨h1, h2⟩ := measurable_killed hX (q : ℝ≥0)
  have e : (fun ω => code W ζ ω q) = fun ω =>
      (if ((q : ℝ≥0) : ℝ≥0∞) < ζ ω then W q ω else 0,
        if ((q : ℝ≥0) : ℝ≥0∞) < ζ ω then true else false) := by
    funext ω
    by_cases h : ((q : ℝ≥0) : ℝ≥0∞) < ζ ω <;> simp [code, h]
  rw [e]
  exact h2.prodMk (Measurable.ite h1 measurable_const measurable_const)

/-- The event that the drive lives beyond all times of `R` and lies with the field in `E`. -/
def cyl {Ω Y : Type} (h : Ω → Y) (W : ℝ≥0 → Ω → ℝ) (ζ : Ω → ℝ≥0∞) (R : Finset ℚ≥0)
    (E : Set (Y × (R → ℝ))) : Set Ω :=
  {ω | (h ω, fun q : R => W ((q : ℚ≥0) : ℝ≥0) ω) ∈ E ∧
    ∀ q ∈ R, ((q : ℝ≥0) : ℝ≥0∞) < ζ ω}

/-- The killed version of the field and the drive on `R`, which is measurable. -/
def killedOn {Ω Y : Type} (h : Ω → Y) (W : ℝ≥0 → Ω → ℝ) (ζ : Ω → ℝ≥0∞) (R : Finset ℚ≥0)
    (ω : Ω) : Y × (R → ℝ) :=
  (h ω, fun q => if (((q : ℚ≥0) : ℝ≥0) : ℝ≥0∞) < ζ ω then W ((q : ℚ≥0) : ℝ≥0) ω else 0)

theorem cyl_eq {Ω Y : Type} (h : Ω → Y) (W : ℝ≥0 → Ω → ℝ) (ζ : Ω → ℝ≥0∞) (R : Finset ℚ≥0)
    (E : Set (Y × (R → ℝ))) :
    cyl h W ζ R E = killedOn h W ζ R ⁻¹' E ∩ {ω | ∀ q ∈ R, ((q : ℝ≥0) : ℝ≥0∞) < ζ ω} := by
  ext ω
  have key : (∀ q ∈ R, ((q : ℝ≥0) : ℝ≥0∞) < ζ ω) →
      killedOn h W ζ R ω = (h ω, fun q : R => W ((q : ℚ≥0) : ℝ≥0) ω) := by
    intro hR
    unfold killedOn
    congr 1
    funext q
    rw [if_pos (hR q q.2)]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by rw [mem_preimage, key h2]; exact h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by rw [mem_preimage, key h2] at h1; exact h1, h2⟩

theorem measurableSet_cyl {Y : Type} [MeasurableSpace Y] {Ω : Type} [MeasurableSpace Ω]
    {h : Ω → Y} {W : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} {nL nR : ℕ} {VL : Fin nL → ℝ≥0 → Ω → ℝ}
    {VR : Fin nR → ℝ≥0 → Ω → ℝ} (hm : Measurable h) (hX : IsMeasurableKilledDriving W VL VR ζ)
    (R : Finset ℚ≥0) {E : Set (Y × (R → ℝ))} (hE : MeasurableSet E) :
    MeasurableSet (cyl h W ζ R E) := by
  rw [cyl_eq]
  have hF : Measurable (killedOn h W ζ R) :=
    hm.prodMk (Measurable.of_eval fun q => (measurable_killed hX _).2)
  refine (hF hE).inter ?_
  have e : {ω | ∀ q ∈ R, ((q : ℝ≥0) : ℝ≥0∞) < ζ ω}
      = ⋂ q ∈ R, {ω | ((q : ℝ≥0) : ℝ≥0∞) < ζ ω} := by
    ext; simp
  rw [e]
  exact R.measurableSet_biInter fun q _ => (measurable_killed hX _).1

/-- Equal probabilities of the events on finitely many times give one law of the pair of the
other variable and the code. -/
theorem code_law_of_cyl {Y : Type} [MeasurableSpace Y]
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → Y}
    {W : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} {nL nR : ℕ} {VL : Fin nL → ℝ≥0 → Ω → ℝ}
    {VR : Fin nR → ℝ≥0 → Ω → ℝ}
    {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {h' : Ω' → Y}
    {W' : ℝ≥0 → Ω' → ℝ} {ζ' : Ω' → ℝ≥0∞} {VL' : Fin nL → ℝ≥0 → Ω' → ℝ}
    {VR' : Fin nR → ℝ≥0 → Ω' → ℝ}
    (hm : Measurable h) (hm' : Measurable h')
    (hX : IsMeasurableKilledDriving W VL VR ζ) (hX' : IsMeasurableKilledDriving W' VL' VR' ζ')
    (cyl_law : ∀ (R : Finset ℚ≥0) (E : Set (Y × (R → ℝ))), MeasurableSet E →
      P (cyl h W ζ R E) = P' (cyl h' W' ζ' R E)) :
    P'.map (fun ω => (h' ω, code W' ζ' ω)) = P.map (fun ω => (h ω, code W ζ ω)) := by
  have hc : Measurable (fun ω => (h ω, code W ζ ω)) := hm.prodMk (measurable_code hX)
  have hc' : Measurable (fun ω => (h' ω, code W' ζ' ω)) := hm'.prodMk (measurable_code hX')
  -- finitely many times
  have fin : ∀ U : Finset ℚ≥0,
      P'.map (fun ω => (h' ω, fun q : U => code W' ζ' ω q))
        = P.map (fun ω => (h ω, fun q : U => code W ζ ω q)) := by
    intro U
    have hu : Measurable (fun y : Y × (ℚ≥0 → ℝ × Bool) => (y.1, fun q : U => y.2 q)) :=
      measurable_fst.prodMk (Measurable.of_eval fun q =>
        (measurable_pi_apply (q : ℚ≥0)).comp measurable_snd)
    have hΦ : Measurable (fun ω => (h ω, fun q : U => code W ζ ω q)) := hu.comp hc
    have hΦ' : Measurable (fun ω => (h' ω, fun q : U => code W' ζ' ω q)) := hu.comp hc'
    refine Measure.ext fun E hE => ?_
    rw [Measure.map_apply hΦ' hE, Measure.map_apply hΦ hE]
    let flags : Y × (U → ℝ × Bool) → (U → Bool) := fun y q => (y.2 q).2
    have hfl : Measurable flags :=
      Measurable.of_eval fun q => ((measurable_pi_apply q).comp measurable_snd).snd
    have split : ∀ {Ω₀ : Type} [MeasurableSpace Ω₀] (μ : Measure Ω₀)
        (Φ : Ω₀ → Y × (U → ℝ × Bool)), Measurable Φ →
        μ (Φ ⁻¹' E) = ∑ p : U → Bool, μ (Φ ⁻¹' (E ∩ flags ⁻¹' {p})) := by
      intro Ω₀ _ μ Φ hΦ
      rw [← measure_biUnion_finset]
      · congr 1
        ext ω
        simp
      · intro p _ p' _ hpp'
        exact Disjoint.preimage _ (Disjoint.mono inter_subset_right inter_subset_right
          ((disjoint_singleton.2 hpp').preimage _))
      · exact fun p _ => hΦ (hE.inter (hfl (measurableSet_singleton p)))
    rw [split P' _ hΦ', split P _ hΦ]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hmono : ∀ q q' : U, (q : ℚ≥0) ≤ q' → p q' = true → p q = true
    swap
    · have empty : ∀ {Ω₀ : Type} (h₀ : Ω₀ → Y) (W₀ : ℝ≥0 → Ω₀ → ℝ) (ζ₀ : Ω₀ → ℝ≥0∞),
          (fun ω => (h₀ ω, fun q : U => code W₀ ζ₀ ω q)) ⁻¹' (E ∩ flags ⁻¹' {p}) = ∅ := by
        intro Ω₀ h₀ W₀ ζ₀
        refine eq_empty_of_forall_notMem fun ω hω => hmono fun q q' hqq' hq' => ?_
        have hf : ∀ r : U, p r = true ↔ (((r : ℚ≥0) : ℝ≥0) : ℝ≥0∞) < ζ₀ ω := by
          intro r
          have := congrFun (show flags (h₀ ω, fun q : U => code W₀ ζ₀ ω q) = p from hω.2) r
          rw [← this]
          by_cases hr : (((r : ℚ≥0) : ℝ≥0) : ℝ≥0∞) < ζ₀ ω <;> simp [flags, code, hr]
        rw [hf] at hq' ⊢
        exact lt_of_le_of_lt (ENNReal.coe_le_coe.2 (NNRat.cast_le.2 hqq')) hq'
      rw [empty, empty, measure_empty, measure_empty]
    set R : Finset ℚ≥0 := U.filter (fun q => ∃ hq : q ∈ U, p ⟨q, hq⟩ = true) with hR
    have hRU : ∀ q ∈ R, q ∈ U := fun q hq => (Finset.mem_filter.1 hq).1
    have hRp : ∀ q : U, (q : ℚ≥0) ∈ R ↔ p q = true := by
      intro q
      simp only [hR, Finset.mem_filter]
      exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨q.2, q.2, h⟩⟩
    let ext0 : Y × (R → ℝ) → Y × (U → ℝ × Bool) := fun y =>
      (y.1, fun q => if hq : (q : ℚ≥0) ∈ R then (y.2 ⟨q, hq⟩, true) else (0, false))
    have hext : Measurable ext0 := by
      refine measurable_fst.prodMk (Measurable.of_eval fun q => ?_)
      by_cases hq : (q : ℚ≥0) ∈ R
      · simp only [dif_pos hq]
        exact ((measurable_pi_apply (⟨q, hq⟩ : R)).comp measurable_snd).prodMk measurable_const
      · simp only [dif_neg hq]
        exact measurable_const
    set E1 : Set (Y × (R → ℝ)) := ext0 ⁻¹' (E ∩ flags ⁻¹' {p}) with hE1
    have hE1m : MeasurableSet E1 := hext (hE.inter (hfl (measurableSet_singleton p)))
    -- the event with these marks
    have ev : ∀ {Ω₀ : Type} (h₀ : Ω₀ → Y) (W₀ : ℝ≥0 → Ω₀ → ℝ) (ζ₀ : Ω₀ → ℝ≥0∞),
        (fun ω => (h₀ ω, fun q : U => code W₀ ζ₀ ω q)) ⁻¹' (E ∩ flags ⁻¹' {p})
          = cyl h₀ W₀ ζ₀ R E1 ∩ {ω | ∀ q : U, p q = false →
              ¬ (((q : ℚ≥0) : ℝ≥0) : ℝ≥0∞) < ζ₀ ω} := by
      intro Ω₀ h₀ W₀ ζ₀
      ext ω
      have hf : ∀ r : U, flags (h₀ ω, fun q : U => code W₀ ζ₀ ω q) r = true ↔
          (((r : ℚ≥0) : ℝ≥0) : ℝ≥0∞) < ζ₀ ω := by
        intro r
        by_cases hr : (((r : ℚ≥0) : ℝ≥0) : ℝ≥0∞) < ζ₀ ω <;> simp [flags, code, hr]
      have glue : (∀ q ∈ R, ((q : ℝ≥0) : ℝ≥0∞) < ζ₀ ω) →
          (∀ q : U, p q = false → ¬ (((q : ℚ≥0) : ℝ≥0) : ℝ≥0∞) < ζ₀ ω) →
          ext0 (h₀ ω, fun q : R => W₀ ((q : ℚ≥0) : ℝ≥0) ω)
            = (h₀ ω, fun q : U => code W₀ ζ₀ ω q) := by
        intro h1 h2
        refine Prod.ext rfl (funext fun q => ?_)
        by_cases hq : (q : ℚ≥0) ∈ R
        · simp only [ext0, dif_pos hq, code, if_pos (h1 _ hq)]
        · have hpq : p q = false := by
            simpa using mt (hRp q).2 hq
          simp only [ext0, dif_neg hq, code, if_neg (h2 q hpq)]
      constructor
      · intro hω
        have hp : flags (h₀ ω, fun q : U => code W₀ ζ₀ ω q) = p := hω.2
        have h1 : ∀ q ∈ R, ((q : ℝ≥0) : ℝ≥0∞) < ζ₀ ω := by
          intro q hq
          have := (hRp ⟨q, hRU q hq⟩).1 hq
          rw [← hp, hf] at this
          exact this
        have h2 : ∀ q : U, p q = false → ¬ (((q : ℚ≥0) : ℝ≥0) : ℝ≥0∞) < ζ₀ ω := by
          intro q hq hlt
          rw [← hf, hp, hq] at hlt
          exact Bool.false_ne_true hlt
        refine ⟨⟨?_, h1⟩, h2⟩
        rw [hE1, mem_preimage, glue h1 h2]
        exact hω
      · rintro ⟨⟨hω, h1⟩, h2⟩
        rw [hE1, mem_preimage, glue h1 h2] at hω
        exact hω
    rw [ev, ev]
    by_cases hall : ∀ q : U, p q = true
    · have triv : ∀ {Ω₀ : Type} (ζ₀ : Ω₀ → ℝ≥0∞), {ω | ∀ q : U, p q = false →
          ¬ (((q : ℚ≥0) : ℝ≥0) : ℝ≥0∞) < ζ₀ ω} = univ := by
        intro Ω₀ ζ₀
        refine eq_univ_of_forall fun ω q hq => ?_
        rw [hall q] at hq
        exact absurd hq (by simp)
      rw [triv, triv, inter_univ, inter_univ]
      exact (cyl_law R _ hE1m).symm
    · -- the first time without a mark
      set N : Finset U := Finset.univ.filter (fun q => p q = false) with hN
      have hNne : N.Nonempty := by
        obtain ⟨q, hq⟩ := not_forall.1 hall
        exact ⟨q, by simpa [hN] using hq⟩
      set m : U := N.min' hNne with hmdef
      have hmN : p m = false := (Finset.mem_filter.1 (N.min'_mem hNne)).2
      set R2 : Finset ℚ≥0 := insert (m : ℚ≥0) R with hR2
      let res : Y × (R2 → ℝ) → Y × (R → ℝ) := fun y =>
        (y.1, fun q => y.2 ⟨q, Finset.mem_insert_of_mem q.2⟩)
      have hres : Measurable res :=
        measurable_fst.prodMk (Measurable.of_eval fun q =>
          (measurable_pi_apply _).comp measurable_snd)
      have ev2 : ∀ {Ω₀ : Type} (h₀ : Ω₀ → Y) (W₀ : ℝ≥0 → Ω₀ → ℝ) (ζ₀ : Ω₀ → ℝ≥0∞),
          cyl h₀ W₀ ζ₀ R E1 ∩ {ω | ∀ q : U, p q = false →
              ¬ (((q : ℚ≥0) : ℝ≥0) : ℝ≥0∞) < ζ₀ ω}
            = cyl h₀ W₀ ζ₀ R E1 \ cyl h₀ W₀ ζ₀ R2 (res ⁻¹' E1) := by
        intro Ω₀ h₀ W₀ ζ₀
        ext ω
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨h1, fun h3 => h2 m hmN (h3.2 _ (Finset.mem_insert_self _ _))⟩
        · rintro ⟨h1, h2⟩
          refine ⟨h1, fun q hq hlt => h2 ⟨h1.1, fun r hr => ?_⟩⟩
          rcases Finset.mem_insert.1 hr with rfl | hr
          · have hmq : (m : ℚ≥0) ≤ q :=
              Subtype.coe_le_coe.2 (N.min'_le q (by simpa [hN] using hq))
            exact lt_of_le_of_lt (ENNReal.coe_le_coe.2 (NNRat.cast_le.2 hmq)) hlt
          · exact h1.2 r hr
      have sub : ∀ {Ω₀ : Type} (h₀ : Ω₀ → Y) (W₀ : ℝ≥0 → Ω₀ → ℝ) (ζ₀ : Ω₀ → ℝ≥0∞),
          cyl h₀ W₀ ζ₀ R2 (res ⁻¹' E1) ⊆ cyl h₀ W₀ ζ₀ R E1 := by
        intro Ω₀ h₀ W₀ ζ₀ ω hω
        exact ⟨hω.1, fun q hq => hω.2 q (Finset.mem_insert_of_mem hq)⟩
      rw [ev2, ev2, measure_sdiff (sub _ _ _)
          (measurableSet_cyl hm' hX' R2 (hres hE1m)).nullMeasurableSet (measure_ne_top _ _),
        measure_sdiff (sub _ _ _)
          (measurableSet_cyl hm hX R2 (hres hE1m)).nullMeasurableSet (measure_ne_top _ _),
        cyl_law R _ hE1m,
        cyl_law R2 _ (hres hE1m)]
  -- all times
  let S : Set (Set (Y × (ℚ≥0 → ℝ × Bool))) :=
    {s | ∃ (U : Finset ℚ≥0) (E : Set (Y × (U → ℝ × Bool))), MeasurableSet E ∧
      s = (fun y => (y.1, fun q : U => y.2 q)) ⁻¹' E}
  have hu : ∀ U : Finset ℚ≥0,
      Measurable (fun y : Y × (ℚ≥0 → ℝ × Bool) => (y.1, fun q : U => y.2 q)) := fun U =>
    measurable_fst.prodMk (Measurable.of_eval fun q =>
      (measurable_pi_apply (q : ℚ≥0)).comp measurable_snd)
  have hgen : (inferInstance : MeasurableSpace (Y × (ℚ≥0 → ℝ × Bool)))
      = MeasurableSpace.generateFrom S := by
    refine le_antisymm (sup_le ?_ ?_) (MeasurableSpace.generateFrom_le ?_)
    · rintro _ ⟨B, hB, rfl⟩
      exact MeasurableSpace.measurableSet_generateFrom
        ⟨∅, Prod.fst ⁻¹' B, measurable_fst hB, rfl⟩
    · refine Measurable.comap_le ?_
      refine @measurable_pi_lambda _ _ _ (MeasurableSpace.generateFrom S) _ _ fun q A hA => ?_
      exact MeasurableSpace.measurableSet_generateFrom
        ⟨{q}, {y | y.2 ⟨q, Finset.mem_singleton_self q⟩ ∈ A},
          ((measurable_pi_apply _).comp measurable_snd) hA, rfl⟩
    · rintro s ⟨U, E, hE, rfl⟩
      exact hu U hE
  have hpi : IsPiSystem S := by
    rintro _ ⟨U, E, hE, rfl⟩ _ ⟨V, F, hF, rfl⟩ _
    have r1 : Measurable (fun y : Y × ((U ∪ V : Finset ℚ≥0) → ℝ × Bool) =>
        (y.1, fun q : U => y.2 ⟨q, Finset.mem_union_left _ q.2⟩)) :=
      measurable_fst.prodMk (Measurable.of_eval fun q =>
        (measurable_pi_apply _).comp measurable_snd)
    have r2 : Measurable (fun y : Y × ((U ∪ V : Finset ℚ≥0) → ℝ × Bool) =>
        (y.1, fun q : V => y.2 ⟨q, Finset.mem_union_right _ q.2⟩)) :=
      measurable_fst.prodMk (Measurable.of_eval fun q =>
        (measurable_pi_apply _).comp measurable_snd)
    exact ⟨U ∪ V, _, (r1 hE).inter (r2 hF), rfl⟩
  haveI : IsProbabilityMeasure (P'.map (fun ω => (h' ω, code W' ζ' ω))) :=
    inferInstance
  haveI : IsProbabilityMeasure (P.map (fun ω => (h ω, code W ζ ω))) :=
    inferInstance
  refine ext_of_generate_finite S hgen hpi ?_ (by simp)
  rintro s ⟨U, E, hE, rfl⟩
  have := congrArg (fun μ : Measure (Y × (U → ℝ × Bool)) => μ E) (fin U)
  have m1 : Measurable (fun ω => (h' ω, fun q : U => code W' ζ' ω q)) := (hu U).comp hc'
  have m2 : Measurable (fun ω => (h ω, fun q : U => code W ζ ω q)) := (hu U).comp hc
  simp only [Measure.map_apply m1 hE, Measure.map_apply m2 hE] at this
  rw [Measure.map_apply hc' (hu U hE), Measure.map_apply hc (hu U hE)]
  exact this

/-- One law of the drive and the force points at finitely many times gives one law of the code. -/
theorem code_law_of_drive {nL nR : ℕ}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ}
    {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {W' : ℝ≥0 → Ω' → ℝ} {ζ' : Ω' → ℝ≥0∞} {VL' : Fin nL → ℝ≥0 → Ω' → ℝ}
    {VR' : Fin nR → ℝ≥0 → Ω' → ℝ}
    (hX : IsMeasurableKilledDriving W VL VR ζ) (hX' : IsMeasurableKilledDriving W' VL' VR' ζ')
    (hD : ∀ (n : ℕ) (ts : Fin n → ℝ≥0) (A : Fin n → Set (ℝ × (Fin nL → ℝ) × (Fin nR → ℝ))),
      (∀ j, MeasurableSet (A j)) →
      P {ω | ∀ j, (ts j : ℝ≥0∞) < ζ ω ∧
          (W (ts j) ω, (fun i => VL i (ts j) ω), fun i => VR i (ts j) ω) ∈ A j} =
        P' {ω | ∀ j, (ts j : ℝ≥0∞) < ζ' ω ∧
          (W' (ts j) ω, (fun i => VL' i (ts j) ω), fun i => VR' i (ts j) ω) ∈ A j}) :
    P'.map (code W' ζ') = P.map (code W ζ) := by
  have key : ∀ (R : Finset ℚ≥0) (E : Set (Unit × (R → ℝ))), MeasurableSet E →
      P (cyl (fun _ => ()) W ζ R E) = P' (cyl (fun _ => ()) W' ζ' R E) := by
    intro R E hE
    set G : Set Ω := {ω | ∀ q ∈ R, ((q : ℝ≥0) : ℝ≥0∞) < ζ ω} with hG
    set G' : Set Ω' := {ω | ∀ q ∈ R, ((q : ℝ≥0) : ℝ≥0∞) < ζ' ω} with hG'
    have hF : Measurable (fun ω => fun q : R =>
        if (((q : ℚ≥0) : ℝ≥0) : ℝ≥0∞) < ζ ω then W ((q : ℚ≥0) : ℝ≥0) ω else 0) :=
      Measurable.of_eval fun q => (measurable_killed hX _).2
    have hF' : Measurable (fun ω => fun q : R =>
        if (((q : ℚ≥0) : ℝ≥0) : ℝ≥0∞) < ζ' ω then W' ((q : ℚ≥0) : ℝ≥0) ω else 0) :=
      Measurable.of_eval fun q => (measurable_killed hX' _).2
    -- the events on boxes
    have box : ∀ B : R → Set ℝ, (∀ q, MeasurableSet (B q)) →
        (P.restrict G).map (fun ω => fun q : R =>
          if (((q : ℚ≥0) : ℝ≥0) : ℝ≥0∞) < ζ ω then W ((q : ℚ≥0) : ℝ≥0) ω else 0)
            (univ.pi B) =
        (P'.restrict G').map (fun ω => fun q : R =>
          if (((q : ℚ≥0) : ℝ≥0) : ℝ≥0∞) < ζ' ω then W' ((q : ℚ≥0) : ℝ≥0) ω else 0)
            (univ.pi B) := by
      intro B hB
      have hBm : MeasurableSet (univ.pi B) := MeasurableSet.univ_pi hB
      rw [Measure.map_apply hF hBm, Measure.map_apply hF' hBm,
        Measure.restrict_apply (hF hBm), Measure.restrict_apply (hF' hBm)]
      set e := R.equivFin with he
      have := hD R.card (fun i => (((e.symm i : R) : ℚ≥0) : ℝ≥0))
        (fun i => B (e.symm i) ×ˢ univ) (fun i => (hB _).prod MeasurableSet.univ)
      have conv : ∀ {Ω₀ : Type} (W₀ : ℝ≥0 → Ω₀ → ℝ) (ζ₀ : Ω₀ → ℝ≥0∞)
          (V₀ : Fin nL → ℝ≥0 → Ω₀ → ℝ) (U₀ : Fin nR → ℝ≥0 → Ω₀ → ℝ),
          (fun ω => fun q : R => if (((q : ℚ≥0) : ℝ≥0) : ℝ≥0∞) < ζ₀ ω then
              W₀ ((q : ℚ≥0) : ℝ≥0) ω else 0) ⁻¹' (univ.pi B)
              ∩ {ω | ∀ q ∈ R, ((q : ℝ≥0) : ℝ≥0∞) < ζ₀ ω}
            = {ω | ∀ j, ((((e.symm j : R) : ℚ≥0) : ℝ≥0) : ℝ≥0∞) < ζ₀ ω ∧
              (W₀ (((e.symm j : R) : ℚ≥0) : ℝ≥0) ω,
                (fun i => V₀ i (((e.symm j : R) : ℚ≥0) : ℝ≥0) ω),
                fun i => U₀ i (((e.symm j : R) : ℚ≥0) : ℝ≥0) ω) ∈ B (e.symm j) ×ˢ univ} := by
        intro Ω₀ W₀ ζ₀ V₀ U₀
        ext ω
        simp only [mem_inter_iff, mem_preimage, mem_univ_pi, mem_ofPred_eq, mem_prod, mem_univ,
          and_true]
        constructor
        · rintro ⟨h1, h2⟩ j
          have h3 := h2 _ (e.symm j).2
          have h4 := h1 (e.symm j)
          rw [if_pos h3] at h4
          exact ⟨h3, h4⟩
        · intro H
          have h2 : ∀ q ∈ R, ((q : ℝ≥0) : ℝ≥0∞) < ζ₀ ω := fun q hq => by
            simpa using (H (e ⟨q, hq⟩)).1
          refine ⟨fun q => ?_, h2⟩
          have h3 := (H (e q)).2
          rw [Equiv.symm_apply_apply] at h3
          rwa [if_pos (h2 _ q.2)]
      rw [hG, hG', conv W ζ VL VR, conv W' ζ' VL' VR']
      exact this
    have same : (P.restrict G).map (fun ω => fun q : R =>
          if (((q : ℚ≥0) : ℝ≥0) : ℝ≥0∞) < ζ ω then W ((q : ℚ≥0) : ℝ≥0) ω else 0) =
        (P'.restrict G').map (fun ω => fun q : R =>
          if (((q : ℚ≥0) : ℝ≥0) : ℝ≥0∞) < ζ' ω then W' ((q : ℚ≥0) : ℝ≥0) ω else 0) := by
      refine ext_of_generate_finite _ generateFrom_pi.symm isPiSystem_pi (fun s hs => ?_) ?_
      · obtain ⟨B, hB, rfl⟩ := hs
        exact box B fun q => hB q (mem_univ q)
      · simpa only [pi_univ] using box (fun _ => univ) fun _ => MeasurableSet.univ
    have hsec : MeasurableSet ((fun v : R → ℝ => ((), v)) ⁻¹' E) :=
      (measurable_const.prodMk measurable_id) hE
    have := congrArg (fun μ : Measure (R → ℝ) => μ ((fun v : R → ℝ => ((), v)) ⁻¹' E)) same
    simp only [Measure.map_apply hF hsec, Measure.map_apply hF' hsec,
      Measure.restrict_apply (hF hsec), Measure.restrict_apply (hF' hsec)] at this
    rw [cyl_eq, cyl_eq]
    exact this
  have := code_law_of_cyl (P := P) (P' := P') (h := fun _ => ()) (h' := fun _ => ())
    measurable_const measurable_const hX hX' key
  have p : Measurable (fun y : Unit × (ℚ≥0 → ℝ × Bool) => y.2) := measurable_snd
  have h2 := congrArg (Measure.map fun y : Unit × (ℚ≥0 → ℝ × Bool) => y.2) this
  rwa [Measure.map_map p (measurable_const.prodMk (measurable_code hX')),
    Measure.map_map p (measurable_const.prodMk (measurable_code hX))] at h2

/-- Two drives with one code have one lifetime and agree before it. -/
theorem eq_of_code_eq {Ω Ω' : Type} {W : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} {W' : ℝ≥0 → Ω' → ℝ}
    {ζ' : Ω' → ℝ≥0∞} {ω : Ω} {ω' : Ω'} (e : code W ζ ω = code W' ζ' ω')
    (hc : ContinuousOn (fun r => W r ω) {r : ℝ≥0 | (r : ℝ≥0∞) < ζ ω})
    (hc' : ContinuousOn (fun r => W' r ω') {r : ℝ≥0 | (r : ℝ≥0∞) < ζ' ω'}) :
    ζ ω = ζ' ω' ∧ EqOn (fun r => W r ω) (fun r => W' r ω') {r : ℝ≥0 | (r : ℝ≥0∞) < ζ ω} := by
  have flag : ∀ q : ℚ≥0, ((q : ℝ≥0) : ℝ≥0∞) < ζ ω ↔ ((q : ℝ≥0) : ℝ≥0∞) < ζ' ω' := by
    intro q
    have := congrArg Prod.snd (congrFun e q)
    by_cases h : ((q : ℝ≥0) : ℝ≥0∞) < ζ ω <;> by_cases h' : ((q : ℝ≥0) : ℝ≥0∞) < ζ' ω' <;>
      simp [code, h, h'] at this ⊢
  have hζ : ζ ω = ζ' ω' := by
    rcases lt_trichotomy (ζ ω) (ζ' ω') with h | h | h
    · obtain ⟨q, h1, h2⟩ := exists_nnrat_between h
      exact absurd ((flag q).2 h2) (not_lt.2 h1.le)
    · exact h
    · obtain ⟨q, h1, h2⟩ := exists_nnrat_between h
      exact absurd ((flag q).1 h2) (not_lt.2 h1.le)
  refine ⟨hζ, ?_⟩
  set S : Set ℝ≥0 := {r : ℝ≥0 | (r : ℝ≥0∞) < ζ ω} with hS
  have hSo : IsOpen S := isOpen_Iio.preimage ENNReal.continuous_coe
  have hd : Dense (range fun q : ℚ≥0 => (q : ℝ≥0)) := dense_nnrat
  refine EqOn.of_subset_closure (s := S ∩ range fun q : ℚ≥0 => (q : ℝ≥0)) ?_ hc
    (by rw [hS, hζ]; exact hc') inter_subset_left (hd.open_subset_closure_inter hSo)
  rintro _ ⟨hr, q, rfl⟩
  have h1 : ((q : ℝ≥0) : ℝ≥0∞) < ζ ω := hr
  have := congrArg Prod.fst (congrFun e q)
  simpa [code, h1, (flag q).1 h1] using this

/-- The line before the lifetime depends only on the drive before the lifetime. -/
theorem traceFn_eqOn {w w' : ℝ≥0 → ℝ} {ζ : ℝ≥0∞}
    (h : EqOn w w' {r : ℝ≥0 | (r : ℝ≥0∞) < ζ}) :
    EqOn (traceFn w) (traceFn w') {r : ℝ≥0 | (r : ℝ≥0∞) < ζ} := by
  intro r hr
  by_cases h0 : r = 0
  · simp [traceFn, h0]
  · rw [traceFn, traceFn, if_neg h0, if_neg h0]
    exact InteractingSLE.LP.traceAt_congr fun v hv =>
      h (lt_of_le_of_lt (ENNReal.coe_le_coe.2 hv) hr)

/-- **A property of the drive is carried over by the law of the code**, when it depends only on
the drive before the lifetime. -/
theorem ae_of_code_law {Ω Ω' : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace Ω'] {μ : Measure Ω} [IsFiniteMeasure μ] {μ' : Measure Ω'}
    {W : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} {W' : ℝ≥0 → Ω' → ℝ} {ζ' : Ω' → ℝ≥0∞}
    (hX : Measurable (code W ζ)) (hX' : Measurable (code W' ζ'))
    (hl : μ'.map (code W' ζ') = μ.map (code W ζ)) (Q : (ℝ≥0 → ℝ) → ℝ≥0∞ → Prop)
    (hQ : ∀ (w w' : ℝ≥0 → ℝ) (T : ℝ≥0∞), w 0 = 0 → w' 0 = 0 →
      ContinuousOn w {r : ℝ≥0 | (r : ℝ≥0∞) < T} → ContinuousOn w' {r : ℝ≥0 | (r : ℝ≥0∞) < T} →
      EqOn w w' {r : ℝ≥0 | (r : ℝ≥0∞) < T} → Q w T → Q w' T)
    (hc : ∀ᵐ ω ∂μ, W 0 ω = 0 ∧ ContinuousOn (fun r => W r ω) {r : ℝ≥0 | (r : ℝ≥0∞) < ζ ω})
    (hc' : ∀ᵐ ω ∂μ', W' 0 ω = 0 ∧ ContinuousOn (fun r => W' r ω) {r : ℝ≥0 | (r : ℝ≥0∞) < ζ' ω})
    (hi : ∀ᵐ ω ∂μ, Q (fun r => W r ω) (ζ ω)) : ∀ᵐ ω ∂μ', Q (fun r => W' r ω) (ζ' ω) := by
  set S : Set (ℚ≥0 → ℝ × Bool) := {c | ∃ ω, code W ζ ω = c ∧ (W 0 ω = 0 ∧
    ContinuousOn (fun r => W r ω) {r : ℝ≥0 | (r : ℝ≥0∞) < ζ ω}) ∧
    Q (fun r => W r ω) (ζ ω)} with hS
  have h1 : ∀ᵐ ω ∂μ, code W ζ ω ∈ S := by
    filter_upwards [hc, hi] with ω h h' using ⟨ω, rfl, h, h'⟩
  have h2 := IGBlueprint.Lib.ae_mem_of_map_eq_standardBorel hX.aemeasurable hX'.aemeasurable hl h1
  filter_upwards [h2, hc'] with ω' ⟨ω, e, hcω, hiω⟩ hcω'
  obtain ⟨hζ, heq⟩ := eq_of_code_eq e hcω.2 hcω'.2
  rw [← hζ]
  exact hQ _ _ _ hcω.1 hcω'.1 hcω.2 (by rw [hζ]; exact hcω'.2) heq hiω

end IGBlueprint.PrintedIV.R4A.Transfer

import IGBlueprint.Lib.PrintedP4UnionValues
import IGBlueprint.Lib.PrintedP4UnionFree
import IGBlueprint.Lib.N26_1GeometricRead

/-!
# The boundary flow line continued after the interior line has been stopped

The boundary line is stopped at `σ`, the interior line at `τ`, and the boundary line is then drawn
on to a time `σ'`. This is the third step of the alternating construction of Theorem 1.8 of
Imaginary Geometry IV, with one boundary line and one interior line.

`union_line_continuation_of_law`: given the record of all three steps, the continued line has the
flow line values of the conditional mean, and the field is a zero boundary GFF off the traces plus
a mean which is known to the record.

* When the interior line is stopped first (`RayThenLine`) this is proved from `union_law` at
  `(σ', τ)`, which is again an adapted order, and `union_values`.
* When the boundary line is stopped first (`LineThenRay`) there are three steps, and the law of the
  union at `(σ', τ)` given the record alone is the hypothesis `hthree`. It is not proved here.

Both cases use that the first stopping time `σ` of the boundary line can be read from the later
record (`exists_readTime`).

The statement is a property of the continued line, not the equality with the flow line of the
conditional field: uniqueness is not given. Also not given: the values at contact points and at the
tip, lines after the hit, and more than two lines. The condition that the continued line stays in
the half plane and off the interior line is stated as in Theorem 1.8; the proof does not use it.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical NNReal ENNReal
open IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N62_8Fin

namespace IGBlueprint.PrintedIV

open LineLocal (dyad dyad_le tendsto_dyad)

variable {Ω : Type} [MeasurableSpace Ω]

/-- The stopped boundary line cut again at the time `s`, computed from its rational samples. -/
def pastCut (s : ℝ≥0∞) (p : ℝ≥0∞ × (ℚ≥0 → ℂ)) : ℝ≥0∞ × (ℚ≥0 → ℂ) :=
  (if p.1 ≤ s then p.1 else ⊤,
    fun q => limUnder atTop fun n => p.2 (dyad n (min ((q : ℝ≥0) : ℝ≥0∞) s).toNNReal))

lemma measurable_pastCut :
    Measurable fun x : ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ)) => pastCut x.1 x.2 := by
  refine Measurable.prodMk ?_ (measurable_pi_iff.2 fun q => ?_)
  · have h1 : Measurable fun x : ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ)) => x.2.1 :=
      measurable_fst.comp measurable_snd
    exact Measurable.ite (measurableSet_le h1 measurable_fst) h1 measurable_const
  refine (StronglyMeasurable.limUnder (l := atTop) fun n => Measurable.stronglyMeasurable ?_).measurable
  have h1 : Measurable fun p : (ℝ≥0∞ × (ℚ≥0 → ℂ)) × ℕ => p.1.2 ((p.2 : ℚ≥0) / 2 ^ n) :=
    measurable_from_prod_countable_left fun j => by
      show Measurable fun y : ℝ≥0∞ × (ℚ≥0 → ℂ) => y.2 ((j : ℚ≥0) / 2 ^ n)
      exact (measurable_pi_apply _).comp measurable_snd
  have h2 : Measurable fun x : ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ)) =>
      ⌊(min ((q : ℝ≥0) : ℝ≥0∞) x.1).toNNReal * 2 ^ n⌋₊ :=
    Nat.measurable_floor.comp
      ((ENNReal.measurable_toNNReal.comp (measurable_const.min measurable_fst)).mul_const _)
  exact h1.comp (measurable_snd.prodMk h2)

lemma known_of_factor {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {P : Measure Ω}
    {f : Ω → X} {g : Ω → Y} (φ : Y → X) (hφ : Measurable φ) (h : ∀ ω, f ω = φ (g ω)) {A : Set Ω}
    (hA : Known P (observed f) A) : Known P (observed g) A := by
  obtain ⟨B, hB, he⟩ := hA
  obtain ⟨C, hC, rfl⟩ := MeasurableSpace.measurableSet_comap.1 hB
  refine ⟨g ⁻¹' (φ ⁻¹' C), MeasurableSpace.measurableSet_comap.2 ⟨_, hφ hC, rfl⟩, ?_⟩
  filter_upwards [he] with ω hω
  rw [hω]
  simp only [mem_preimage, h ω]

/-- The line cut at `s` is read from the line cut at any later time. -/
lemma ae_pastCut (P : Measure Ω) (k x φ : ℝ) (b : Steps) (h : Ω → HField)
    (η : Ω → ℝ≥0 → ℂ) (ζ : Ω → ℝ≥0∞)
    (hη : InteractingSLE.IsFlowLine k b.value b.changes x φ P h η ζ) :
    ∀ᵐ ω ∂P, ∀ s t : ℝ≥0∞, s ≤ t → linePast η ζ s ω = pastCut s (linePast η ζ t ω) := by
  obtain ⟨_, _, _, _, _, _, -, -, htr⟩ := hη
  filter_upwards [htr] with ω hω s t hst
  have hcont : Continuous fun v : ℝ≥0 => η ω (min (v : ℝ≥0∞) (ζ ω)).toNNReal := by
    have hne : ∀ v : ℝ≥0, min (v : ℝ≥0∞) (ζ ω) ≠ ⊤ := fun v =>
      ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _)
    have h1 : Continuous fun v : ℝ≥0 => (min (v : ℝ≥0∞) (ζ ω)).toNNReal :=
      ENNReal.continuousOn_toNNReal.comp_continuous (ENNReal.continuous_coe.min continuous_const) hne
    have h2 : Continuous fun v : ℝ≥0 => η ω (min (v : ℝ≥0∞) (ζ ω)).toNNReal - x :=
      hω.2.1.comp_continuous h1 fun v => by
        show (((min (v : ℝ≥0∞) (ζ ω)).toNNReal : ℝ≥0) : ℝ≥0∞) ≤ ζ ω
        rw [ENNReal.coe_toNNReal (hne v)]
        exact min_le_right _ _
    exact (h2.add (continuous_const (y := (x : ℂ)))).congr fun v => sub_add_cancel _ _
  refine Prod.ext ?_ (funext fun q => ?_)
  · show (if ζ ω ≤ s then ζ ω else ⊤) =
      if (if ζ ω ≤ t then ζ ω else ⊤) ≤ s then (if ζ ω ≤ t then ζ ω else ⊤) else ⊤
    by_cases hs : ζ ω ≤ s
    · rw [if_pos hs, if_pos (hs.trans hst), if_pos hs]
    · rw [if_neg hs]
      by_cases ht : ζ ω ≤ t
      · rw [if_pos ht, if_neg hs]
      · rw [if_neg ht]
        split_ifs <;> rfl
  have hfin : min ((q : ℝ≥0) : ℝ≥0∞) s ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _)
  set m : ℝ≥0 := (min ((q : ℝ≥0) : ℝ≥0∞) s).toNNReal with hm
  have hmc : (m : ℝ≥0∞) = min ((q : ℝ≥0) : ℝ≥0∞) s := ENNReal.coe_toNNReal hfin
  show η ω (min (min ((q : ℝ≥0) : ℝ≥0∞) s) (ζ ω)).toNNReal = limUnder atTop fun n =>
    η ω (min (min (((dyad n m : ℚ≥0) : ℝ≥0) : ℝ≥0∞) t) (ζ ω)).toNNReal
  rw [← hmc]
  refine (Tendsto.limUnder_eq ?_).symm
  refine ((hcont.tendsto m).comp (tendsto_dyad m)).congr fun n => ?_
  have hle : (((dyad n m : ℚ≥0) : ℝ≥0) : ℝ≥0∞) ≤ t := by
    refine (ENNReal.coe_le_coe.2 (dyad_le n m)).trans ?_
    rw [hmc]
    exact (min_le_right _ _).trans hst
  simp only [Function.comp_apply, min_eq_left hle]

/-- **Reading a stopping time of the line.** If `{σ ≤ s}` is known from an observation `O` and the
line up to `s`, then `min σ t` is one measurable function of `t`, `O` and the line up to `t`. -/
lemma exists_readTime {β : Type} [MeasurableSpace β] (P : Measure Ω) (η : Ω → ℝ≥0 → ℂ)
    (ζ : Ω → ℝ≥0∞) (O : Ω → β) (σ : Ω → ℝ≥0∞)
    (hcut : ∀ᵐ ω ∂P, ∀ s t : ℝ≥0∞, s ≤ t → linePast η ζ s ω = pastCut s (linePast η ζ t ω))
    (hσ : ∀ s : ℝ≥0∞, Known P (observed (fun ω => (O ω, linePast η ζ s ω))) {ω | σ ω ≤ s}) :
    ∃ G : ℝ≥0∞ × β × (ℝ≥0∞ × (ℚ≥0 → ℂ)) → ℝ≥0∞, Measurable G ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0∞, G (t, O ω, linePast η ζ t ω) = min (σ ω) t := by
  have hsets : ∀ s : ℚ≥0, ∃ C : Set (β × (ℝ≥0∞ × (ℚ≥0 → ℂ))), MeasurableSet C ∧
      ∀ᵐ ω ∂P, σ ω ≤ ((s : ℝ≥0) : ℝ≥0∞) ↔ (O ω, linePast η ζ ((s : ℝ≥0) : ℝ≥0∞) ω) ∈ C := by
    intro s
    obtain ⟨B, hB, he⟩ := hσ ((s : ℝ≥0) : ℝ≥0∞)
    obtain ⟨C, hC, rfl⟩ := MeasurableSpace.measurableSet_comap.1 hB
    exact ⟨C, hC, he⟩
  choose C hC he using hsets
  set I : ℝ≥0∞ × β × (ℝ≥0∞ × (ℚ≥0 → ℂ)) → ℝ≥0∞ := fun y =>
    ⨅ s : ℚ≥0, if ((s : ℝ≥0) : ℝ≥0∞) ≤ y.1 ∧
      (y.2.1, pastCut ((s : ℝ≥0) : ℝ≥0∞) y.2.2) ∈ C s then ((s : ℝ≥0) : ℝ≥0∞) else ⊤ with hI
  have hIm : Measurable I := Measurable.iInf fun s => by
    refine Measurable.ite ((measurableSet_le measurable_const measurable_fst).inter ?_)
      measurable_const measurable_const
    have h1 : Measurable fun y : ℝ≥0∞ × β × (ℝ≥0∞ × (ℚ≥0 → ℂ)) =>
        pastCut ((s : ℝ≥0) : ℝ≥0∞) y.2.2 :=
      measurable_pastCut.comp (measurable_const.prodMk (measurable_snd.comp measurable_snd))
    exact ((measurable_fst.comp measurable_snd).prodMk h1) (hC s)
  refine ⟨fun y => min y.1 (I y), measurable_fst.min hIm, ?_⟩
  filter_upwards [hcut, ae_all_iff.2 he] with ω h1 h2 t
  have hmem : ∀ s : ℚ≥0, ((s : ℝ≥0) : ℝ≥0∞) ≤ t →
      ((O ω, pastCut ((s : ℝ≥0) : ℝ≥0∞) (linePast η ζ t ω)) ∈ C s ↔
        σ ω ≤ ((s : ℝ≥0) : ℝ≥0∞)) := fun s hs => by
    rw [← h1 _ t hs]
    exact (h2 s).symm
  show min t (I (t, O ω, linePast η ζ t ω)) = min (σ ω) t
  refine le_antisymm (le_min ?_ (min_le_left _ _)) (le_min (min_le_right _ _) ?_)
  · by_cases htσ : t ≤ σ ω
    · exact (min_le_left _ _).trans htσ
    refine (min_le_right _ _).trans (le_of_forall_gt_imp_ge_of_dense fun u hu => ?_)
    obtain ⟨q, hq0, hq1, hq2⟩ := ENNReal.lt_iff_exists_rat_btwn.1 (lt_min hu (not_le.1 htσ))
    have hcast : (((q.toNNRat : ℚ≥0) : ℝ≥0) : ℝ≥0∞) = (Real.toNNReal q : ℝ≥0∞) := by
      congr 1
      apply NNReal.eq
      rw [Real.coe_toNNReal _ (by exact_mod_cast hq0)]
      conv_rhs => rw [← Rat.coe_toNNRat q hq0, Rat.cast_nnratCast]
      rfl
    rw [← hcast] at hq1 hq2
    have hqt := (hq2.trans_le (min_le_right _ _)).le
    refine (iInf_le _ q.toNNRat).trans ?_
    rw [if_pos ⟨hqt, (hmem _ hqt).2 hq1.le⟩]
    exact (hq2.trans_le (min_le_left _ _)).le
  · refine le_iInf fun s => ?_
    split_ifs with hs
    · exact (min_le_left _ _).trans ((hmem s hs.1).1 hs.2)
    · exact le_top

/-- **The boundary line continued past the stop of the interior line.** `hthree` is the law of the
union after the three steps, given the record alone; it is used only when the boundary line is
stopped first. -/
theorem union_line_continuation_of_law (P : Measure Ω) [IsProbabilityMeasure P]
    (k x φ θ : ℝ) (z : ℂ) (hk : flowing k) (b : Steps) (hb : b.valid)
    (h : Ω → HField) (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes)
    (hlaw : HasLawOn P h b.law)
    (γ : Ω → Ray) (hγ : RaySample (.proper hWin b.mean) (.flow k 0 0) P z θ h γ)
    (η : Ω → ℝ≥0 → ℂ) (ζ : Ω → ℝ≥0∞)
    (hη : InteractingSLE.IsFlowLine k b.value b.changes x φ P h η ζ)
    (X : Ω → Curve) (hXm : AEMeasurable X P) (hX : ∀ᵐ ω ∂P, X ω = completedTrace (η ω) (ζ ω))
    (σ : Ω → ℝ≥0∞) (τ : Ω → ℝ) (hσ : AEMeasurable σ P) (hτ : AEMeasurable τ P)
    (hσζ : ∀ᵐ ω ∂P, σ ω ≤ ζ ω)
    (hord : LineThenRay P η ζ z γ k θ σ τ ∨ RayThenLine P η ζ z γ k θ σ τ)
    (σ' : Ω → ℝ≥0∞) (hσ' : AEMeasurable σ' P)
    (hle : ∀ᵐ ω ∂P, σ ω ≤ σ' ω) (hσ'ζ : ∀ᵐ ω ∂P, σ' ω ≤ ζ ω)
    (hstop : ∀ t : ℝ≥0∞, Known P
      (observed (fun ω => (τ ω, σ ω, rayPast z γ k θ (τ ω) ω, linePast η ζ t ω))) {ω | σ' ω ≤ t})
    (_hoff : ∀ᵐ ω ∂P, ∀ v : ℝ≥0, σ ω < v → (v : ℝ≥0∞) < σ' ω →
      η ω v ∈ H ∧ η ω v ∉ raySeen z γ k θ τ ω)
    (hthree : LineThenRay P η ζ z γ k θ σ τ →
      AEMeasurable (unionRec η ζ z γ k θ σ' τ) P ∧
        ∃ M : Ω → HField,
          (∀ᵐ ω ∂P, HarmonicDist (M ω) (unionRest η z γ k θ σ' τ ω)) ∧
          GreenGiven P (readSigma P (unionRec η ζ z γ k θ σ' τ)) h M
            (unionRest η z γ k θ σ' τ)) :
    let rec₂ := fun ω => (unionRec η ζ z γ k θ σ τ ω, unionRec η ζ z γ k θ σ' τ ω)
    AEMeasurable rec₂ P ∧
      ∃ M : Ω → HField,
        (∀ᵐ ω ∂P, HarmonicDist (M ω) (unionRest η z γ k θ σ' τ ω)) ∧
        GreenGiven P (readSigma P rec₂) h M (unionRest η z γ k θ σ' τ) ∧
        ∀ᵐ ω ∂P,
          let A := Passage.ray hWin z (γ ω) k θ
          let B := boundaryPassage k φ (X ω)
          let V := unionRest η z γ k θ σ' τ ω
          let E := closure (η ω '' {t : ℝ≥0 | (t : ℝ≥0∞) ≤ σ' ω})
          let F := closure (A.pos '' (A.I ∩ Iic (τ ω)))
          (∀ r ∈ A.I, r < τ ω → A.pos r ∈ H → A.pos r ∉ E → BankedIn k (M ω) A V r) ∧
          (∀ r ∈ B.I, B.pos r ∈ η ω '' {t : ℝ≥0 | (t : ℝ≥0∞) < σ' ω} → B.pos r ∈ H → B.pos r ∉ F →
            BankedIn k (M ω) B V r) ∧
          (∀ y : ℝ, (y : ℂ) ∉ E → (y : ℂ) ∉ F → y ∉ b.changes →
            Tendsto (hvalue (M ω)) (𝓝[V] (y : ℂ)) (𝓝 (b.value y))) := by
  intro rec₂
  have hcut := ae_pastCut P k x φ b h η ζ hη
  -- the first stopping time is read from the interior line and the boundary line
  obtain ⟨G, hGm, hG⟩ := exists_readTime P η ζ
    (fun ω => (τ ω, rayPast z γ k θ (τ ω) ω)) σ hcut (by
      intro s
      rcases hord with hL | hR
      · exact known_of_factor Prod.snd measurable_snd (fun _ => rfl) (hL.1 s)
      · exact known_of_factor (fun y => (y.1.1, y.1.2, y.2))
          ((measurable_fst.comp measurable_fst).prodMk
            ((measurable_snd.comp measurable_fst).prodMk measurable_snd)) (fun _ => rfl) (hR.2 s))
  have hm₀ : AEMeasurable (unionRec η ζ z γ k θ σ τ) P :=
    (union_law P k x φ θ z hk b hb h hh hlaw γ hγ η ζ hη σ τ hσ hτ hσζ hord).1
  have hlaw' : AEMeasurable (unionRec η ζ z γ k θ σ' τ) P ∧
      ∃ M : Ω → HField,
        (∀ᵐ ω ∂P, HarmonicDist (M ω) (unionRest η z γ k θ σ' τ ω)) ∧
        GreenGiven P (readSigma P (unionRec η ζ z γ k θ σ' τ)) h M
          (unionRest η z γ k θ σ' τ) := by
    rcases hord with hL | hR
    · exact hthree hL
    refine union_law P k x φ θ z hk b hb h hh hlaw γ hγ η ζ hη σ' τ hσ' hτ hσ'ζ
      (Or.inr ⟨hR.1, fun t => ?_⟩)
    -- `σ'` is a stopping time without `σ`, which is read from the rest
    obtain ⟨B₁, hB₁, he₁⟩ := hstop t
    obtain ⟨E₁, hE₁, rfl⟩ := MeasurableSpace.measurableSet_comap.1 hB₁
    obtain ⟨B₂, hB₂, he₂⟩ := hR.2 t
    obtain ⟨E₂, hE₂, rfl⟩ := MeasurableSpace.measurableSet_comap.1 hB₂
    set g := fun ω => (τ ω, rayPast z γ k θ (τ ω) ω, linePast η ζ t ω)
    set ψ : ℝ × (ℚ → ℂ) × (ℝ≥0∞ × (ℚ≥0 → ℂ)) → ℝ × ℝ≥0∞ × (ℚ → ℂ) × (ℝ≥0∞ × (ℚ≥0 → ℂ)) :=
      fun y => (y.1, G (t, (y.1, y.2.1), y.2.2), y.2.1, y.2.2) with hψ
    have hψm : Measurable ψ := by
      have h1 : Measurable fun y : ℝ × (ℚ → ℂ) × (ℝ≥0∞ × (ℚ≥0 → ℂ)) => G (t, (y.1, y.2.1), y.2.2) :=
        hGm.comp (measurable_const.prodMk
          ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
            (measurable_snd.comp measurable_snd)))
      exact measurable_fst.prodMk (h1.prodMk measurable_snd)
    refine ⟨g ⁻¹' (E₂ ∩ ψ ⁻¹' E₁), MeasurableSpace.measurableSet_comap.2 ⟨_, hE₂.inter (hψm hE₁), rfl⟩, ?_⟩
    filter_upwards [he₁, he₂, hG, hle] with ω h1 h2 h3 h4
    change σ' ω ≤ t ↔ g ω ∈ E₂ ∧ ψ (g ω) ∈ E₁
    have h5 : σ ω ≤ t → ψ (g ω) = (τ ω, σ ω, rayPast z γ k θ (τ ω) ω, linePast η ζ t ω) := by
      intro hs
      have h6 : G (t, (τ ω, rayPast z γ k θ (τ ω) ω), linePast η ζ t ω) = σ ω :=
        (h3 t).trans (min_eq_left hs)
      simp only [hψ, g, h6]
    constructor
    · intro hs
      have hs' := h4.trans hs
      refine ⟨h2.1 hs', ?_⟩
      rw [h5 hs']
      exact h1.1 hs
    · rintro ⟨ha, hb'⟩
      have hs' : σ ω ≤ t := h2.2 ha
      rw [h5 hs'] at hb'
      exact h1.2 hb'
  obtain ⟨hm', M, hharm, hgreen⟩ := hlaw'
  -- the record of the first two steps is a function of the last record
  set Φ : (ℝ≥0∞ × ℝ) × (ℝ≥0∞ × (ℚ≥0 → ℂ)) × (ℚ → ℂ) →
      (ℝ≥0∞ × ℝ) × (ℝ≥0∞ × (ℚ≥0 → ℂ)) × (ℚ → ℂ) := fun r =>
    ((G (r.1.1, (r.1.2, r.2.2), r.2.1), r.1.2),
      pastCut (G (r.1.1, (r.1.2, r.2.2), r.2.1)) r.2.1, r.2.2) with hΦ
  have hΦm : Measurable Φ := by
    have h1 : Measurable fun r : (ℝ≥0∞ × ℝ) × (ℝ≥0∞ × (ℚ≥0 → ℂ)) × (ℚ → ℂ) =>
        G (r.1.1, (r.1.2, r.2.2), r.2.1) :=
      hGm.comp ((measurable_fst.comp measurable_fst).prodMk
        (((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)).prodMk
          (measurable_fst.comp measurable_snd)))
    exact (h1.prodMk (measurable_snd.comp measurable_fst)).prodMk
      ((measurable_pastCut.comp (h1.prodMk (measurable_fst.comp measurable_snd))).prodMk
        (measurable_snd.comp measurable_snd))
  have hsig : readSigma P rec₂ = readSigma P (unionRec η ζ z γ k θ σ' τ) := by
    refine IGBlueprint.Lib.N26_1.readSigma_eq_of_mutual_factor Prod.snd measurable_snd
      (ae_of_all _ fun _ => rfl) (fun r => (Φ r, r)) (hΦm.prodMk measurable_id) ?_
    filter_upwards [hG, hcut, hle] with ω h1 h2 h3
    have h4 : G (σ' ω, (τ ω, rayPast z γ k θ (τ ω) ω), linePast η ζ (σ' ω) ω) = σ ω :=
      (h1 (σ' ω)).trans (min_eq_left h3)
    refine Prod.ext ?_ rfl
    show Φ (unionRec η ζ z γ k θ σ' τ ω) = unionRec η ζ z γ k θ σ τ ω
    simp only [hΦ, unionRec, h4, ← h2 _ _ h3]
  have hle' : readSigma P (unionRec η ζ z γ k θ σ' τ) ≤ (inferInstance : MeasurableSpace Ω) :=
    MeasurableSpace.generateFrom_le fun _ hA => hA.1
  refine ⟨hm₀.prodMk hm', M, hharm, ?_, ?_⟩
  · rw [hsig]; exact hgreen
  exact union_values _ P hle' k x φ θ z hk b hb h hh hlaw γ hγ η ζ hη X hXm hX σ' τ hσ' hτ hσ'ζ
    hm' le_rfl M hharm hgreen

end IGBlueprint.PrintedIV

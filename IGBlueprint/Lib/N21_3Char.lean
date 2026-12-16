import IGBlueprint.Marks

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

/-! # Node 21.3, step 2(ii): the record filtration and the conditional characters

IG.tex 9172-9180: "In the completed marked filtration let `Z_f` be the conditional character for a
regular field test of mass in `ωℤ`." Under a plane prescription (`PlanePrescription`), the field
given the record at any deterministic cut `t` is Gaussian modulo `r` around a mean `M_t` with the
Green covariance of the outside of the trace (`ModGreenGiven`). Here:

* `recFilt J ρ`: the record filtration `t ↦ readSigma J (record at t)`. It is monotone since the
  record at `s ≤ t` is a measurable function of the record at `t` (`record_eq`, `measurable_recMap`).
* `exists_charMart`: there are means `M_t` with the prescribed conditional law at every cut, and for
  every resonant test `φ` the conditional characters `Z_φ(t) = charGaussian (M_t φ) (G_t(φ, φ))`
  agree a.e. with the martingale `t ↦ E[χ_φ(h) | 𝓖_t]`. -/

namespace IGBlueprint.Lib.N21_3

open IGBlueprint

/-! ### Reading σ-algebras -/

section Read

variable {Ω H H' : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace H] [MeasurableSpace H']

theorem readSigma_mono (P : Measure Ω) {F : Ω → H} {G : Ω → H'}
    (h : observed F ≤ observed G) : readSigma P F ≤ readSigma P G :=
  MeasurableSpace.generateFrom_mono fun _ hA => ⟨hA.1, by
    obtain ⟨B, hB, hAB⟩ := hA.2
    exact ⟨B, h _ hB, hAB⟩⟩

theorem readSigma_le (P : Measure Ω) (F : Ω → H) : readSigma P F ≤ mΩ :=
  MeasurableSpace.generateFrom_le fun _ hA => hA.1

theorem observed_comp_le {F : Ω → H} {g : H → H'} (hg : Measurable g) :
    observed (g ∘ F) ≤ observed F := by
  unfold observed
  rw [← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hg.comap_le

end Read

/-! ### The record at an earlier cut -/

theorem measurable_some_comp {α β : Type} [MeasurableSpace α] [MeasurableSpace β] {g : α → β}
    (hg : Measurable g) : Measurable fun x => (some (g x) : Option β) := by
  refine measurable_generateFrom fun B hB => ?_
  rcases hB with rfl | ⟨A, hA, rfl⟩
  · convert MeasurableSet.empty
    ext x; simp
  · have : (fun x => (some (g x) : Option β)) ⁻¹' (some '' A) = g ⁻¹' A := by
      ext x; simp
    rw [this]; exact hg hA

theorem measurable_reciprocal (ρ : ℝ) :
    Measurable fun x : ℝ × ℝ => CircleWord.reciprocal x.1 x.2 ρ := by
  have hl : Measurable fun x : ℝ × ℝ => ([(x.2, ρ, (1 : ℤ))] : List (ℝ × ℝ × ℤ)) := by
    rw [measurable_iff_comap_le]
    show MeasurableSpace.comap _ (MeasurableSpace.comap _ _) ≤ _
    rw [MeasurableSpace.comap_comp]
    refine measurable_iff_comap_le.1 (measurable_pi_iff.2 fun i => ?_)
    rcases i with _ | i
    · exact measurable_some_comp (measurable_snd.prodMk measurable_const)
    · simp only [Function.comp_apply, List.getElem?_cons_succ, List.getElem?_nil]
      exact measurable_const
  rw [measurable_iff_comap_le]
  show MeasurableSpace.comap _ (MeasurableSpace.comap _ _) ≤ _
  rw [MeasurableSpace.comap_comp]
  exact measurable_iff_comap_le.1 (measurable_fst.prodMk hl)

/-- The record at the cut `s`, read from a later record. -/
def recMap (ρ s : ℝ) (y : ℝ × (ℝ → ℂ × ℝ × ℂ) × CircleWord) :
    ℝ × (ℝ → ℂ × ℝ × ℂ) × CircleWord :=
  (s, fun u => y.2.1 (min u s),
    CircleWord.reciprocal (-(y.2.1 s).1.arg) (-(y.2.1 s).1.arg - (y.2.1 s).2.1) ρ)

theorem measurable_recMap (ρ s : ℝ) : Measurable (recMap ρ s) := by
  have hp : Measurable fun y : ℝ × (ℝ → ℂ × ℝ × ℂ) × CircleWord => y.2.1 :=
    measurable_fst.comp measurable_snd
  have hs : Measurable fun y : ℝ × (ℝ → ℂ × ℝ × ℂ) × CircleWord => y.2.1 s :=
    (measurable_pi_apply s).comp hp
  have ha : Measurable fun y : ℝ × (ℝ → ℂ × ℝ × ℂ) × CircleWord => -(y.2.1 s).1.arg :=
    (Complex.measurable_arg.comp (measurable_fst.comp hs)).neg
  refine measurable_const.prodMk ((measurable_pi_iff.2 fun u =>
    (measurable_pi_apply (min u s)).comp hp).prodMk ?_)
  exact (measurable_reciprocal ρ).comp
    (ha.prodMk (ha.sub (measurable_fst.comp (measurable_snd.comp hs))))

theorem record_eq (e : PlaneRay) (ρ : ℝ) {s t : ℝ} (hst : s ≤ t) :
    e.record ρ s = recMap ρ s (e.record ρ t) := by
  simp only [PlaneRay.record, recMap, PlaneRay.initial, PlaneRay.v, PlaneRay.w, fracTurn,
    PlaneRay.past, min_eq_left hst, min_self]
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  funext u
  show (cis (e.U (min u s)), e.X (min u s), e.η (min u s)) =
    (cis (e.U (min (min u s) t)), e.X (min (min u s) t), e.η (min (min u s) t))
  rw [min_eq_left ((min_le_right u s).trans hst)]

/-! ### The record filtration -/

variable {p : Seed}

/-- The record filtration of a plane pair law. -/
def recFilt (J : Measure (PlanePair p)) (ρ : ℝ) : Filtration ℝ (inferInstance : MeasurableSpace (PlanePair p)) where
  seq t := readSigma J fun x : PlanePair p => x.1.record ρ t
  mono' s t hst := readSigma_mono J (by
    have e : (fun x : PlanePair p => x.1.record ρ s) =
        recMap ρ s ∘ fun x : PlanePair p => x.1.record ρ t :=
      funext fun x => record_eq x.1 ρ hst
    rw [e]
    exact observed_comp_le (measurable_recMap ρ s))
  le' t := readSigma_le J _

theorem recordStop_const (J : Measure (PlanePair p)) (t : ℝ) :
    RecordStop (J.map Prod.fst) PlaneRay.past (fun _ => t) := by
  refine ⟨aemeasurable_const, fun s => ?_⟩
  by_cases h : t ≤ s
  · exact ⟨univ, @MeasurableSet.univ PlaneRay (observed fun ω : PlaneRay => ω.past s),
      .of_forall fun ω => by simp [h]⟩
  · exact ⟨∅, @MeasurableSet.empty PlaneRay (observed fun ω : PlaneRay => ω.past s),
      .of_forall fun ω => by simp [h]⟩

/-- **Conditional characters.** Under a plane prescription there are means `M t` with the
prescribed conditional law at every deterministic cut; for every resonant test the conditional
characters agree a.e. with the martingale of conditional expectations of the field character in
the record filtration. -/
theorem exists_charMart (J : Measure (PlanePair p)) (hJ : PlanePrescription p J) :
    ∃ M : ℝ → PlanePair p → PlaneField,
      (∀ t, (∀ᵐ x ∂J, x.1.hasBanks p t ∧
        ∃ n : ℤ, Represents (M t x) (x.1.outside t) (fun z => x.1.mean p t z + n * p.r)) ∧
        ModGreenGiven J (recFilt J p.ρ t) Prod.snd (M t) (fun x => x.1.outside t)) ∧
      ∀ φ : PlaneTest, resonant p.r φ →
        Martingale (fun t => J[fun x : PlanePair p => x.2.character φ | recFilt J p.ρ t])
          (recFilt J p.ρ) J ∧
        ∀ t, J[fun x : PlanePair p => x.2.character φ | recFilt J p.ρ t] =ᵐ[J]
          fun x => charGaussian (M t x φ) (greenCov (x.1.outside t) φ φ) := by
  have hM : ∀ t : ℝ, ∃ M : PlanePair p → PlaneField,
      (∀ᵐ x ∂J, x.1.hasBanks p t ∧
        ∃ n : ℤ, Represents (M x) (x.1.outside t) (fun z => x.1.mean p t z + n * p.r)) ∧
      ModGreenGiven J (recFilt J p.ρ t) Prod.snd M (fun x => x.1.outside t) := fun t =>
    hJ.2.2.2 (fun _ => t) (recordStop_const J t)
  choose M hM using hM
  haveI : IsProbabilityMeasure J := hJ.1
  refine ⟨M, hM, fun φ hφ => ⟨martingale_condExp _ _ _, fun t => (hM t).2.2.2 φ hφ⟩⟩

end IGBlueprint.Lib.N21_3

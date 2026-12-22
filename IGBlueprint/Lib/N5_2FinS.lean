import IGBlueprint.Lib.N5_2FinQ
import IGBlueprint.Lib.N5_2FinD
import IGBlueprint.Lib.N4_5ConditionalAll

/-!
# Node 5.2, final assembly, part S: the second line reaches the holder, almost surely

* `ae_kernel_pair`: an almost sure property of a pair holds under the conditional laws, without
  measurability;
* `ae_hits`: almost surely, for every pocket of the first line with the seed of the second line on
  its base and a legal word over its base, the second line first meets the first line off the closed
  ray of the pocket side.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N5_2Fin

open IGBlueprint IGBlueprint.Lib

/-- An almost sure property of a pair holds under the conditional laws. -/
theorem ae_kernel_pair {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] [Nonempty Y]
    {π : Measure (X × Y)} [IsFiniteMeasure π] {K : X → Measure Y} (hG : Given π Prod.fst Prod.snd K)
    {Q : X × Y → Prop} (h : ∀ᵐ z ∂π, Q z) :
    ∀ᵐ x ∂π.map Prod.fst, ∀ᵐ y ∂K x, Q (x, y) := by
  set S : Set (X × Y) := (toMeasurable π {z | ¬ Q z})ᶜ with hS
  have hSm : MeasurableSet S := (measurableSet_toMeasurable _ _).compl
  have hSQ : ∀ z ∈ S, Q z := fun z hz => by
    by_contra hq
    exact hz (subset_toMeasurable _ _ hq)
  have h1 : ∀ᵐ z ∂π, (z.1, z.2) ∈ S := by
    have h2 : π (toMeasurable π {z | ¬ Q z}) = 0 := by
      rw [measure_toMeasurable]
      exact ae_iff.1 h
    exact measure_eq_zero_iff_ae_notMem.1 h2
  filter_upwards [ae_kernel_of_ae hG hSm h1] with x hx
  filter_upwards [hx] with y hy using hSQ _ hy

variable {Ω : Type} [MeasurableSpace Ω]

theorem base_point {p : Pocket} {c : Curve} (hp : p.ofChord c) {y : ℝ} (hy : realPt y ∈ p.base) :
    ∃ ρ, 0 < ρ ∧ p.atReal (p.side.sign * ρ) = y := by
  obtain ⟨-, -, -, -, hS⟩ := N5_2L.pocket_chart hp
  obtain ⟨_, ⟨x, hx, rfl⟩, he⟩ := hy
  refine ⟨p.side.sign * x, hx, ?_⟩
  rw [← mul_assoc, sign_sq', one_mul]
  have h1 := (hS x hx).symm.trans he
  have h2 : ((p.atReal x : ℝ) : ℂ) = (y : ℂ) := OnePoint.coe_injective h1
  exact_mod_cast h2

/-- **The second line reaches the holder of every pocket with its seed on the base.** -/
theorem ae_hits {P : Measure Ω} [IsProbabilityMeasure P] {k : ℝ} (hk : flowing k)
    (h41 : Local41 k) {b : Steps} (hb : b.valid) {u v θ : ℝ} (hwu : (b.word k u θ).ready)
    {h₁ h₂ : Ω → HField} {A B : Ω → Curve} (hh : ∀ ω, h₂ ω = shiftField (v - u) (h₁ ω))
    (hA : PathOf k (b.word k u θ) P h₁ A) (hB : PathOf k (b.word k v θ) P h₂ B)
    (hT : ∀ᵐ ω ∂P, Tame (A ω)) :
    ∀ᵐ ω ∂P, ∀ p : Pocket, p.eligible (b.word k u θ) (A ω) → (p.last < 1 ∨ (A ω).run 1 = pole) →
      realPt (v - u) ∈ p.base →
      (∀ s : Side, ∀ x ∈ s.ray, realPt (x + v - u) ∈ p.base → -2 < (b.word k v θ).cum s |x|) →
      Hits (v - u) (flk p.side 0) (A ω) (B ω) := by
  have hk0 := hk.1
  have hord : ordinary k := ⟨hk.1, hk.2.le⟩
  have hvo : (b.word k v θ).ordered := N5_2.word_ordered b k v θ
  by_cases hvr : (b.word k v θ).ready
  swap
  · refine Eventually.of_forall fun ω p hp _ hy hleg => absurd ?_ hvr
    obtain ⟨ρ, hρ, hρy⟩ := base_point hp.1 hy
    exact ready_of_base hp.1 hk0 hb u θ hρ hρy hleg
  obtain ⟨Φ⟩ := nonempty_fam h41 hvr
  -- the law of the pair and of the shifted field
  have hπ : IsProbabilityMeasure (paired k (b.word k u θ)) := by
    rw [← hA.2]; exact (Measure.isProbabilityMeasure_map_iff hA.1).2 inferInstance
  have hlaw1 : P.map h₁ = (b.word k u θ).field k := by
    rw [← N37_3.paired_snd hk0 hwu.1, ← hA.2]
    exact (AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hA.1).symm
  have hlaw2 : P.map h₂ = (b.word k v θ).field k := by
    rw [← N37_3.paired_snd hk0 hvo, ← hB.2]
    exact (AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hB.1).symm
  have hm1 : AEMeasurable h₁ P := measurable_snd.comp_aemeasurable hA.1
  have hshift : ((b.word k u θ).field k).map (shiftField (v - u)) = (b.word k v θ).field k := by
    rw [← hlaw1, AEMeasurable.map_map_of_aemeasurable (measurable_shiftField _).aemeasurable hm1,
      ← hlaw2]
    exact congrArg (fun f => P.map f) (funext fun ω => (hh ω).symm)
  have hgood : ∀ᵐ z ∂paired k (b.word k u θ), Φ.good (shiftField (v - u) z.2) := by
    have h1 := Φ.ae_good hk0 hvo
    rw [← hshift] at h1
    have h2 := ae_of_ae_map (measurable_shiftField _).aemeasurable h1
    rw [← N37_3.paired_snd hk0 hwu.1] at h2
    exact ae_of_ae_map measurable_snd.aemeasurable h2
  obtain ⟨K, hK, hKf⟩ := N4_5ConditionalAll.C2 hord hwu
  have hKg := ae_kernel_pair hK hgood
  have hG := (N15_6.fieldGraph_graphPath hk0 hvo).1
  -- one side at a time
  have hside : ∀ s : Side, ∀ᵐ z ∂paired k (b.word k u θ),
      (Tame z.1 ∧ ∃ p : Pocket, p.side = s ∧ p.eligible (b.word k u θ) z.1 ∧
        (p.last < 1 ∨ z.1.run 1 = pole) ∧ realPt (v - u) ∈ p.base ∧
        ∀ s : Side, ∀ x ∈ s.ray, realPt (x + v - u) ∈ p.base → -2 < (b.word k v θ).cum s |x|) →
      Hits (v - u) (flk s 0) z.1 (graphPath k (b.word k v θ) (shiftField (v - u) z.2)) := by
    intro s
    have hSm : MeasurableSet {z : Curve × HField |
        Hits (v - u) (flk s 0) z.1 (graphPath k (b.word k v θ) (shiftField (v - u) z.2))} :=
      (measurable_fst.prodMk (hG.comp ((measurable_shiftField (v - u)).comp measurable_snd)))
        (measurableSet_hits (v - u) (isClosed_flk s 0))
    refine ae_of_given_on (F := Prod.fst) (G := Prod.snd) hK hSm
      (A := fun c => Tame c ∧ ∃ p : Pocket, p.side = s ∧ p.eligible (b.word k u θ) c ∧
        (p.last < 1 ∨ c.run 1 = pole) ∧ realPt (v - u) ∈ p.base ∧
        ∀ s : Side, ∀ x ∈ s.ray, realPt (x + v - u) ∈ p.base →
          -2 < (b.word k v θ).cum s |x|) ?_
    filter_upwards [hKf, hKg, hK.2.2.2.1] with c h1 h2 h3
    rintro ⟨ht, p, rfl, hp, hl, hy, hleg⟩
    obtain ⟨ρ, hρ, hρy⟩ := base_point hp.1 hy
    have := h3
    exact key_kernel hp.1 ht hl hk h41 hb hρ hρy hleg Φ (h1.1 p hp) h2
  have hall : ∀ᵐ z ∂paired k (b.word k u θ), ∀ s : Side,
      (Tame z.1 ∧ ∃ p : Pocket, p.side = s ∧ p.eligible (b.word k u θ) z.1 ∧
        (p.last < 1 ∨ z.1.run 1 = pole) ∧ realPt (v - u) ∈ p.base ∧
        ∀ s : Side, ∀ x ∈ s.ray, realPt (x + v - u) ∈ p.base → -2 < (b.word k v θ).cum s |x|) →
      Hits (v - u) (flk s 0) z.1 (graphPath k (b.word k v θ) (shiftField (v - u) z.2)) := by
    filter_upwards [hside .left, hside .right] with z h1 h2 s
    cases s
    · exact h1
    · exact h2
  rw [← hA.2] at hall
  have hgr := (N15_6.fieldGraph_graphPath hk0 hvo).2
  rw [← hB.2] at hgr
  filter_upwards [ae_of_ae_map hA.1 hall, ae_of_ae_map hB.1 hgr, hT] with ω h1 h2 h3
  intro p hp hl hy hleg
  have h4 := h1 p.side ⟨h3, p, rfl, hp, hl, hy, hleg⟩
  have h5 : graphPath k (b.word k v θ) (shiftField (v - u) (h₁ ω)) = B ω := by
    rw [← hh ω]; exact h2
  rwa [← h5]

end IGBlueprint.Lib.N5_2Fin

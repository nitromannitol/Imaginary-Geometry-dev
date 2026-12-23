import IGBlueprint.Lib.N64_2FinSlI
import IGBlueprint.Lib.N64_2FinSlH

/-!
# Node 64.2: the choice of the code

`Sel`: the two walks `V`, a measurable choice `G` of the code, the set `A` of the walks with a cell around the target. `exists_sel`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N64_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin IGBlueprint.Lib.N47_2FinLaw

variable {K : ℝ} {v w : Word} {e : Sph} {g : HField} {u τ : ℂ}

/-- The measurable choice for standard Borel spaces. -/
theorem select {X Y : Type} [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y] {R : Set (X × Y)}
    (hR : MeasurableSet R) (μ : Measure X) [IsFiniteMeasure μ] : ∃ G : X → Y, Measurable G ∧ ∀ᵐ x ∂μ, (∃ y, (x, y) ∈ R) → (x, G x) ∈ R := by
  let _ := upgradeStandardBorel X
  let _ := upgradeStandardBorel Y
  exact N29_12Fin.exists_selection hR.analyticSet μ

/-- The walks, the code and the set where there is a cell around the target. -/
structure Sel (K : ℝ) (w : Word) [StandardBorelSpace HField] [IsProbabilityMeasure (w.field K)] (e : Sph) (u τ : ℂ) (V : HField → Curve × Curve)
    (G : Curve × Curve → Pk) (A : Set (Curve × Curve)) : Prop where
  hK : narrow K
  hw : w.branching K
  he : e ∈ frontier half
  h0 : e ≠ pt 0
  nf : ¬ (wordAt K w e).filling K
  ov : Over K w e u τ
  mV : Measurable V
  mG : Measurable G
  mA : MeasurableSet A
  hit : ∀ x ∈ A, Hit K (base K (wordAt K w e)) τ x (G x)
  ae : ∀ᵐ g ∂w.field K, Typ K w e g ∧ two K w e g = V g ∧
    GoodAt K (base K (wordAt K w e)) (V g).1 (V g).2 ((condDistrib id V (w.field K) (V g)).map (outF K e)) ∧
    (V g ∈ A ↔ ∃ C, (TargetFrame.mk K w e g).surrounds C u) ∧ (V g ∈ A → Btw (V g).1 (V g).2 (G (V g)).1.1) ∧
    (w.returnRange K → ∀ q : ℚ, q ≠ 0 → realPt q ∉ (two K w e g).1.trace ∧ realPt q ∉ (two K w e g).2.trace)

theorem exists_sel (hK : narrow K) (hw : w.branching K) (he : e ∈ frontier half) (h0 : e ≠ pt 0) (hu : u ∈ H) (hf : ¬ (wordAt K w e).filling K)
    [StandardBorelSpace HField] [IsProbabilityMeasure (w.field K)] : ∃ τ V G A, Sel K w e u τ V G A := by
  obtain ⟨τ, hτ⟩ := exists_over (K := K) (w := w) he h0 hu
  have h2 := two_ae (e := e) hK hw he h0
  set V := h2.mk (two K w e) with hVd
  have hV : Measurable V := h2.measurable_mk
  have hVe : two K w e =ᵐ[w.field K] V := h2.ae_eq_mk
  have hgood := good_law hK hw he h0 hV hVe
  set p := base K (wordAt K w e) with hp
  have hB0 : ∀ n, ∃ t : Set (Curve × Curve), MeasurableSet t ∧ t =ᵐ[(w.field K).map V] {x : Curve × Curve | Btw x.1 x.2 n} := fun n => by
    obtain ⟨t, -, ht, hte⟩ := (um_btw (X := Curve × Curve) measurable_fst measurable_snd n ((w.field K).map V) inferInstance).exists_measurable_superset_ae_eq
    exact ⟨t, ht, hte⟩
  choose B hB hBe using hB0
  have hR := meas_hits hK.1 p τ hB
  obtain ⟨G, hG, hGs⟩ := select hR ((w.field K).map V)
  refine ⟨τ, V, G, {x | (x, G x) ∈ Hits K p τ B}, hK, hw, he, h0, hf, hτ, hV, hG, hR.preimage (measurable_id.prodMk hG), fun x hx => hx.2, ?_⟩
  have hmis : ∀ᵐ g ∂w.field K, w.returnRange K → ∀ q : ℚ, q ≠ 0 → realPt q ∉ (two K w e g).1.trace ∧ realPt q ∉ (two K w e g).2.trace := by
    by_cases hr : w.returnRange K
    · exact (miss_ae hK hr he h0).mono fun g h _ => h
    · exact ae_of_all _ fun g h => absurd h hr
  have hBe' : ∀ᵐ g ∂w.field K, ∀ n, V g ∈ B n ↔ Btw (V g).1 (V g).2 n :=
    ae_all_iff.2 fun n => (ae_of_ae_map hV.aemeasurable (hBe n)).mono fun g h => Iff.of_eq h
  filter_upwards [typ_ae hK hw he h0, hVe, hgood, ae_of_ae_map hV.aemeasurable hGs, hBe', hmis] with g a1 a2 a3 a4 a5 a6
  have a2' : two K w e g = V g := a2
  refine ⟨a1, a2, a3, ⟨fun h => ?_, ?_⟩, fun h => (a5 _).1 h.1, a6⟩
  · obtain ⟨b1, b2⟩ := h
    have b3 := (a5 _).1 b1
    have b4 := b2.rel
    have b6 : pt τ ∈ (G (V g)).2.1.cham.U := ⟨_, ⟨_, b2.h1, b2.e1⟩, rfl⟩
    obtain ⟨y, hy⟩ : ∃ y, y = G (V g) := ⟨_, rfl⟩
    have b3' : Btw (V g).1 (V g).2 y.1.1 := hy ▸ b3
    have b4' : N47_2FinLaw.Rel K p (V g).1 (V g).2 y.1.1 y.2.1 := hy ▸ b4
    rw [← hy] at b6
    rw [← a2'] at b3' b4'
    have b5 := a1.gap_of b3' b4'
    exact ⟨_, (a1.sur_iff he h0 hτ).2 ⟨_, b5, b6, rfl⟩⟩
  · rintro ⟨C, hC⟩
    obtain ⟨D, hD, b1, -⟩ := (a1.sur_iff he h0 hτ).1 hC
    rw [← a2'] at a3
    obtain ⟨y, b2, b3⟩ := a1.exists_hit hf a3 hD b1
    refine a4 ⟨y, (a5 _).2 ?_, ?_⟩
    · rw [← a2']; exact b2
    · show Hit K p τ (V g) y
      rw [← a2']; exact b3

end IGBlueprint.Lib.N64_2Fin

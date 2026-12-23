import IGBlueprint.Lib.N59_1FinTrkPos
import IGBlueprint.Lib.N59_1FinPar
import IGBlueprint.Lib.N62_8FinSt
import IGBlueprint.Lib.N61_4FinGrm
import IGBlueprint.Lib.N6_3FinKer

/-!
# Node 59.1, Step 1: the clock of a flow stage

`Clk`: the walk on `[t₀, t₁]` is the path of a stage in a chart `G`, and `κ` is the time of the stage. `exists_clk`: such a clock.
`Clk.tail`: the walk after a time is the path of the later stage. `Clk.image`: the points of the walk until a time.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N59_1Fin

open IGBlueprint.Lib.N42_1Fin (Reg)
open IGBlueprint.Lib.N43_1Fin (Rst)
open QuantumZipper (Hbar)

variable {A : Curve} {G : SphereMap} {X b : Stage} {t₀ t₁ t : ℝ} {κ : ℝ → ℝ≥0} {v v' : Word} {T : ℝ≥0}

theorem path_one (hg : X.generated) : X.path.run 1 = X.endPoint := N6_3Fin.path_finish_eq hg

theorem reg_simple (hX : Reg v X) (hl : 0 < X.life) : X.path.Simple := by
  obtain ⟨τ, R, hrun⟩ := N62_8Fin.stage_clock hX hl 0
  have h1 : ∀ s ∈ Ico (0 : ℝ) 1, X.path.run s ≠ X.path.run 1 := fun s hs he => by
    rw [hrun s hs, path_one hX.gen] at he
    unfold Stage.endPoint at he
    split_ifs at he with h
    · exact OnePoint.coe_ne_infty _ he
    · have h2 := ENNReal.coe_toNNReal h
      have h3 := R.lt s hs
      have h4 := hX.inj h3.le h2.le (OnePoint.coe_injective he)
      rw [h4, h2] at h3
      exact h3.ne rfl
  have h2 : ∀ s ∈ Ico (0 : ℝ) 1, ∀ r ∈ Ico (0 : ℝ) 1, X.path.run s = X.path.run r → s = r := fun s hs r hr he => by
    rw [hrun s hs, hrun r hr] at he
    exact R.mono.injOn hs hr (hX.inj (R.lt s hs).le (R.lt r hr).le (OnePoint.coe_injective he))
  intro s hs r hr he
  rcases hs.2.eq_or_lt with e | e <;> rcases hr.2.eq_or_lt with e' | e'
  · rw [e, e']
  · rw [e] at he; exact absurd he.symm (h1 r ⟨hr.1, e'⟩)
  · rw [e'] at he; exact absurd he (h1 s ⟨hs.1, e⟩)
  · exact h2 s ⟨hs.1, e⟩ r ⟨hr.1, e'⟩ he

/-- **An image of a simple curve is a piece**, when it has the same points and the same start. -/
theorem part_of_map (hA : A.Simple) (h0 : 0 ≤ t₀) (h01 : t₀ < t₁) (h1 : t₁ ≤ 1) {B : Curve} (hB : B.Simple)
    (hs : B.trace ⊆ closure half) (hc : ContinuousOn G (closure half)) (hi : InjOn G B.trace) (h : G B.start = A.run t₀)
    (he : G '' B.trace = A.run '' Icc t₀ t₁) : B.map G = A.part t₀ t₁ := by
  obtain ⟨h2, -, h3⟩ := N7_3Fin.map_facts hs hc
  have h4 := arc_eq (N61_4Fin.map_simple hs hc hi hB) hA le_rfl one_pos le_rfl h0 h01 h1 (h2.trans h) (h3.trans he)
  rwa [N1_1.part_zero_one] at h4

/-- The clock of a flow stage. -/
structure Clk (A : Curve) (G : SphereMap) (X : Stage) (t₀ t₁ : ℝ) (κ : ℝ → ℝ≥0) : Prop where
  zero_le : 0 ≤ t₀
  lt_end : t₀ < t₁
  le_one : t₁ ≤ 1
  mono : ∀ s ∈ Icc t₀ t₁, ∀ t ∈ Icc t₀ t₁, s < t → t < 1 → κ s < κ t
  zero : κ t₀ = 0
  lt : ∀ t ∈ Ico t₀ t₁, (κ t : ℝ≥0∞) < X.life
  le : ∀ t ∈ Icc t₀ t₁, t < 1 → (κ t : ℝ≥0∞) ≤ X.life
  run : ∀ t ∈ Icc t₀ t₁, t < 1 → A.run t = G (pt (X.η (κ t)))
  surj : ∀ T : ℝ≥0, (T : ℝ≥0∞) < X.life → ∃ t ∈ Ico t₀ t₁, κ t = T
  fin : A.run t₁ = G X.endPoint

theorem life_of_end (hG : G pole = pole) (hf : A.finish = pole) (h : A.run t₁ = G X.endPoint) (hA : A.Simple)
    (h0 : 0 ≤ t₁) (h1 : t₁ < 1) : X.life ≠ ⊤ := fun hl => by
  have h2 : A.run t₁ = A.run 1 := by
    rw [h]; unfold Stage.endPoint; rw [ite_eq_left hl, hG]; exact hf.symm
  exact h1.ne (hA ⟨h0, h1.le⟩ ⟨zero_le_one, le_rfl⟩ h2)

/-- **The clock of a flow stage.** -/
theorem exists_clk (hA : A.Simple) (hf : A.finish = pole) (h0 : 0 ≤ t₀) (h01 : t₀ < t₁) (h1 : t₁ ≤ 1) (hX : Reg v X)
    (hl : 0 < X.life) (hc : ContinuousOn G (closure half)) (hi : InjOn G X.path.trace) (hG : G pole = pole)
    (h : X.path.map G = A.part t₀ t₁) : ∃ κ, Clk A G X t₀ t₁ κ := by
  obtain ⟨τ, R, hrun⟩ := N62_8Fin.stage_clock hX hl 0
  obtain ⟨φ, hφ⟩ := map_param hA h0 h01 h1 (hc.mono (N4_1.trace_path_subset hX.gen)) hi (reg_simple hX hl) h
  have h01' : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hsurj : ∀ t : ℝ, ∃ s, t ∈ Icc t₀ t₁ → s ∈ Icc (0 : ℝ) 1 ∧ φ s = t := fun t => by
    by_cases ht : t ∈ Icc t₀ t₁
    · obtain ⟨s, h2, h3⟩ := hφ.surj ht; exact ⟨s, fun _ => ⟨h2, h3⟩⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose ψ hψ using hsurj
  have hlt : ∀ t ∈ Ico t₀ t₁, ψ t ∈ Ico (0 : ℝ) 1 := fun t ht => by
    obtain ⟨h2, h3⟩ := hψ t ⟨ht.1, ht.2.le⟩
    refine ⟨h2.1, h2.2.lt_of_ne fun e => ht.2.ne ?_⟩
    rw [← h3, e, hφ.one]
  have hend : A.run t₁ = G X.endPoint := by
    rw [← hφ.one, hφ.run 1 h11, path_one hX.gen]
  have hfin : t₁ < 1 → X.life ≠ ⊤ := fun h2 => life_of_end hG hf hend hA (h0.trans h01.le) h2
  set κ : ℝ → ℝ≥0 := fun t => if t < t₁ then τ (ψ t) else X.life.toNNReal with hκ
  have k1 : ∀ t ∈ Ico t₀ t₁, κ t = τ (ψ t) := fun t ht => ite_eq_left ht.2
  have k2 : κ t₁ = X.life.toNNReal := ite_eq_right (lt_irrefl _)
  have hlt' : ∀ t ∈ Ico t₀ t₁, (κ t : ℝ≥0∞) < X.life := fun t ht => by rw [k1 t ht]; exact R.lt _ (hlt t ht)
  have cases : ∀ t ∈ Icc t₀ t₁, t < 1 → t ∈ Ico t₀ t₁ ∨ (t = t₁ ∧ t₁ < 1) := fun t ht h2 => by
    rcases ht.2.lt_or_eq with e | e
    exacts [Or.inl ⟨ht.1, e⟩, Or.inr ⟨e, e ▸ h2⟩]
  refine ⟨κ, h0, h01, h1, fun s hs t ht hst ht1 => ?_, ?_, hlt', fun t ht ht1 => ?_, fun t ht ht1 => ?_, fun T hT => ?_, hend⟩
  · have hs' : s ∈ Ico t₀ t₁ := ⟨hs.1, hst.trans_le ht.2⟩
    rcases cases t ht ht1 with h2 | ⟨h2, h3⟩
    · rw [k1 s hs', k1 t h2]
      refine R.mono (hlt s hs') (hlt t h2) ?_
      by_contra hc
      have h4 := hφ.mono.monotoneOn (hψ t ht).1 (hψ s hs).1 (not_lt.1 hc)
      rw [(hψ t ht).2, (hψ s hs).2] at h4
      exact absurd hst (not_lt.2 h4)
    · rw [h2, k2]
      have h4 := hlt' s hs'
      rw [← ENNReal.coe_toNNReal (hfin h3)] at h4
      exact ENNReal.coe_lt_coe.1 h4
  · have h2 : t₀ ∈ Ico t₀ t₁ := ⟨le_rfl, h01⟩
    rw [k1 _ h2, ← R.zero]
    congr 1
    exact hφ.mono.injOn (hψ t₀ ⟨le_rfl, h01.le⟩).1 h01' ((hψ t₀ ⟨le_rfl, h01.le⟩).2.trans hφ.zero.symm)
  · rcases cases t ht ht1 with h2 | ⟨h2, h3⟩
    · exact (hlt' t h2).le
    · rw [h2, k2, ENNReal.coe_toNNReal (hfin h3)]
  · rcases cases t ht ht1 with h2 | ⟨h2, h3⟩
    · rw [k1 t h2, ← hrun _ (hlt t h2), ← hφ.run _ (hψ t ht).1, (hψ t ht).2]
    · rw [h2, k2, hend]; unfold Stage.endPoint; rw [ite_eq_right (hfin h3)]
  · obtain ⟨u, hu, rfl⟩ := R.surj T hT
    have hu' : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1, hu.2.le⟩
    have h2 : φ u ∈ Ico t₀ t₁ := by
      constructor
      · rw [← hφ.zero]; exact hφ.mono.monotoneOn h01' hu' hu.1
      · rw [← hφ.one]; exact hφ.mono hu' h11 hu.2
    refine ⟨φ u, h2, ?_⟩
    rw [k1 _ h2]
    congr 1
    exact hφ.mono.injOn (hψ _ ⟨h2.1, h2.2.le⟩).1 hu' (hψ _ ⟨h2.1, h2.2.le⟩).2

namespace Clk

variable (h : Clk A G X t₀ t₁ κ)
include h

theorem inv {s t : ℝ} (hs : s ∈ Icc t₀ t₁) (ht : t ∈ Icc t₀ t₁) (hs1 : s < 1) (hlt : κ s < κ t) : s < t := by
  by_contra hc
  rcases (not_lt.1 hc).lt_or_eq with h1 | h1
  · exact absurd hlt (h.mono t ht s hs h1 hs1).asymm
  · rw [h1] at hlt; exact lt_irrefl _ hlt

theorem inj {s t : ℝ} (hs : s ∈ Icc t₀ t₁) (ht : t ∈ Icc t₀ t₁) (hs1 : s < 1) (ht1 : t < 1) (he : κ s = κ t) : s = t := by
  rcases lt_trichotomy s t with h1 | h1 | h1
  · exact absurd he (h.mono s hs t ht h1 ht1).ne
  · exact h1
  · exact absurd he.symm (h.mono t ht s hs h1 hs1).ne

theorem pos (ht : t ∈ Ioc t₀ t₁) (ht1 : t < 1) : 0 < κ t := by
  have := h.mono t₀ ⟨le_rfl, h.lt_end.le⟩ t ⟨ht.1.le, ht.2⟩ ht.1 ht1
  rwa [h.zero] at this

/-- The points of the walk until a time. -/
theorem image (ht : t ∈ Icc t₀ t₁) (ht1 : t < 1) : A.run '' Icc t₀ t = G '' ((fun r => pt (X.η r)) '' Icc 0 (κ t)) := by
  ext p
  constructor
  · rintro ⟨s, hs, rfl⟩
    have hs' : s ∈ Icc t₀ t₁ := ⟨hs.1, hs.2.trans ht.2⟩
    refine ⟨_, ⟨κ s, ⟨bot_le, ?_⟩, rfl⟩, (h.run s hs' (hs.2.trans_lt ht1)).symm⟩
    rcases hs.2.lt_or_eq with e | e
    · exact (h.mono s hs' t ht e ht1).le
    · rw [e]
  · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩
    rcases hr.2.lt_or_eq with e | e
    · obtain ⟨s, hs, rfl⟩ := h.surj r ((ENNReal.coe_lt_coe.2 e).trans_le (h.le t ht ht1))
      have hs1 : s < 1 := hs.2.trans_le h.le_one
      exact ⟨s, ⟨hs.1, (h.inv ⟨hs.1, hs.2.le⟩ ht hs1 e).le⟩, h.run s ⟨hs.1, hs.2.le⟩ hs1⟩
    · exact ⟨t, ⟨ht.1, le_rfl⟩, by rw [h.run t ht ht1, e]⟩

/-- **The walk after a time is the path of the later stage.** -/
theorem tail (hA : A.Simple) (hX : Reg v X) (hR : Rst X b T) (hb : Reg v' b) (ht : t ∈ Ico t₀ t₁)
    (hT : κ t = T) (hc : ContinuousOn (G ∘ X.zipChart T) (closure half)) (hz : X.zipChart T pole = pole)
    (hi : InjOn G X.path.trace) : InjOn (G ∘ X.zipChart T) b.path.trace ∧ b.path.map (G ∘ X.zipChart T) = A.part t t₁ := by
  have hbl : 0 < b.life := by rw [hR.life]; exact tsub_pos_of_lt hR.lt
  obtain ⟨τ, R, hrun⟩ := N62_8Fin.stage_clock hb hbl 0
  have htip : ∀ s : ℝ≥0, X.zipChart T (pt (b.η s)) = pt (X.η (T + s)) :=
    N4_6PathTip.tip_eq_all hR.ga hR.gb hR.Wa hR.Wb hR.a0 hR.b0 hR.pos hR.lt hR.life hR.shift
  have hend : X.zipChart T b.endPoint = X.endPoint := by
    unfold Stage.endPoint
    by_cases hl : X.life = ⊤
    · rw [ite_eq_left hl, ite_eq_left (by rw [hR.life, hl, ENNReal.top_sub_coe]), hz]
    · have hbl' : b.life ≠ ⊤ := by rw [hR.life]; exact ENNReal.sub_ne_top hl
      rw [ite_eq_right hl, ite_eq_right hbl', htip]
      congr 2
      rw [← ENNReal.coe_inj, ENNReal.coe_add, ENNReal.coe_toNNReal hbl', ENNReal.coe_toNNReal hl, hR.life]
      exact add_tsub_cancel_of_le hR.lt.le
  have hadd : ∀ s : ℝ≥0, (s : ℝ≥0∞) < b.life → ((T + s : ℝ≥0) : ℝ≥0∞) < X.life := fun s hs => by
    rw [hR.life] at hs
    rw [ENNReal.coe_add, add_comm]; exact lt_tsub_iff_right.1 hs
  -- the points of the later path
  have hpts : ∀ s ∈ Icc (0 : ℝ) 1, X.zipChart T (b.path.run s) ∈ X.path.trace ∧
      ∃ u ∈ Icc t t₁, A.run u = G (X.zipChart T (b.path.run s)) := fun s hs => by
    rcases hs.2.lt_or_eq with e | e
    · rw [hrun s ⟨hs.1, e⟩, htip]
      have h1 := hadd _ (R.lt s ⟨hs.1, e⟩)
      refine ⟨N42_1Fin.mem_path hX.gen _, ?_⟩
      obtain ⟨u, hu, h2⟩ := h.surj _ h1
      have hu1 : u < 1 := hu.2.trans_le h.le_one
      refine ⟨u, ⟨?_, hu.2.le⟩, by rw [h.run u ⟨hu.1, hu.2.le⟩ hu1, h2]⟩
      by_contra hc
      have h3 := h.mono u ⟨hu.1, hu.2.le⟩ t ⟨ht.1, ht.2.le⟩ (not_le.1 hc) (ht.2.trans_le h.le_one)
      rw [h2, hT] at h3
      exact absurd h3 (not_lt.2 le_self_add)
    · rw [e, path_one hb.gen, hend]
      exact ⟨⟨1, ⟨zero_le_one, le_rfl⟩, path_one hX.gen⟩, t₁, ⟨ht.2.le, le_rfl⟩, h.fin⟩
  have hbs := reg_simple hb hbl
  have hin : InjOn (G ∘ X.zipChart T) b.path.trace := by
    rintro _ ⟨s, hs, rfl⟩ _ ⟨r, hr, rfl⟩ he
    have h1 := hi (hpts s hs).1 (hpts r hr).1 he
    have key : ∀ s ∈ Icc (0 : ℝ) 1, ∀ r ∈ Icc (0 : ℝ) 1, s < 1 → X.zipChart T (b.path.run s) = X.zipChart T (b.path.run r) →
        b.path.run s = b.path.run r := fun s hs r hr hs1 h1 => by
      rcases hr.2.lt_or_eq with e | e
      · rw [hrun s ⟨hs.1, hs1⟩, hrun r ⟨hr.1, e⟩] at h1 ⊢
        rw [htip, htip] at h1
        have h2 := hX.inj (hadd _ (R.lt s ⟨hs.1, hs1⟩)).le (hadd _ (R.lt r ⟨hr.1, e⟩)).le (OnePoint.coe_injective h1)
        rw [add_left_cancel h2]
      · exfalso
        rw [e, hrun s ⟨hs.1, hs1⟩, path_one hb.gen, hend, htip] at h1
        have h3 := hadd _ (R.lt s ⟨hs.1, hs1⟩)
        unfold Stage.endPoint at h1
        split_ifs at h1 with hl
        · exact OnePoint.coe_ne_infty _ h1
        · have h4 := ENNReal.coe_toNNReal hl
          rw [hX.inj h3.le h4.le (OnePoint.coe_injective h1), h4] at h3
          exact h3.ne rfl
    rcases hs.2.lt_or_eq with e | e
    · exact key s hs r hr e h1
    · rcases hr.2.lt_or_eq with e' | e'
      · exact (key r hr s hs e' h1.symm).symm
      · rw [e, e']
  refine ⟨hin, part_of_map hA (h.zero_le.trans ht.1) ht.2 h.le_one hbs (N4_1.trace_path_subset hb.gen) hc hin ?_ ?_⟩
  · show G (X.zipChart T (b.path.run 0)) = _
    rw [hrun 0 ⟨le_rfl, one_pos⟩, htip, R.zero, add_zero, h.run t ⟨ht.1, ht.2.le⟩ (ht.2.trans_le h.le_one), hT]
  · ext p
    constructor
    · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
      obtain ⟨-, u, hu, h1⟩ := hpts s hs
      exact ⟨u, hu, h1⟩
    · rintro ⟨u, hu, rfl⟩
      rcases hu.2.lt_or_eq with e | e
      · have hu' : u ∈ Ico t₀ t₁ := ⟨ht.1.trans hu.1, e⟩
        have hu1 : u < 1 := e.trans_le h.le_one
        have h1 : T ≤ κ u := by
          rcases hu.1.lt_or_eq with e' | e'
          · rw [← hT]; exact (h.mono t ⟨ht.1, ht.2.le⟩ u ⟨hu'.1, e.le⟩ e' hu1).le
          · rw [← hT, e']
        have h2 : ((κ u - T : ℝ≥0) : ℝ≥0∞) < b.life := by
          rw [hR.life, lt_tsub_iff_right, ← ENNReal.coe_add, tsub_add_cancel_of_le h1]
          exact h.lt u hu'
        obtain ⟨s, hs, h3⟩ := R.surj _ h2
        refine ⟨_, ⟨s, ⟨hs.1, hs.2.le⟩, rfl⟩, ?_⟩
        show G (X.zipChart T (b.path.run s)) = _
        rw [hrun s hs, htip, h3, add_tsub_cancel_of_le h1, h.run u ⟨hu'.1, e.le⟩ hu1]
      · refine ⟨_, ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩, ?_⟩
        show G (X.zipChart T (b.path.run 1)) = _
        rw [path_one hb.gen, hend, e, h.fin]

end Clk

end IGBlueprint.Lib.N59_1Fin

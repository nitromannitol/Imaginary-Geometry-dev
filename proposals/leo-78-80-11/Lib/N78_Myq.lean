import IGBlueprint.Lib.N27_1Decoder
import IGBlueprint.Lib.N4_6RestartFamily
import IGBlueprint.Lib.N37_3Opening
import IGBlueprint.Lib.N37_3Stage
import IGBlueprint.Lib.N62_4ReadyCarrier
import IGBlueprint.Lib.N6_4InteriorPiece
import IGBlueprint.Lib.N15_6
import IGBlueprint.Lib.N9_8D

/-!
# Node 78.1, `HeadStep`, 1: one decoder for all words, and the field after a stop

`exists_decoder`: in one nest ONE Borel map of (word, field) reads the path of every ready word up to the edge.
`ae_restart_param`: at a restart an almost sure property of the pair (path, field) of a word, which may depend on the word, holds for the restarted word.
`law_part`: so at a prefix stop with the tip in the open half plane the decoder reads the lifted future from the active field.
`exists_stage`: one Borel stage of the field, for which almost sure properties of the coupled law can be read.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N78_Myq
open IGBlueprint IGBlueprint.Lib InteractingSLE InteractingSLE.Exist.Staged IGBlueprint.Lib.N2_3KK IGBlueprint.Lib.N27_1 IGBlueprint.Lib.N4_6

/-- **One decoder for all ready words** in a nest. -/
theorem exists_decoder {k : ℝ} (hk : 0 < k) {N : Nest} (hN : N.valid) :
    ∃ G : Word × Fld N.middle.inside → Curve, Measurable G ∧ ∀ u : Word, u.ready → atOpening N k u fun f => G (u, f) := by
  have hE : IsClosed N.inner.edge.trace := N9_8.isClosed_trace _
  have hr := N37_3.measurable_restrict_middle hN
  let Ψ : Curve × HField → Fld N.middle.inside × Curve := fun x => (restrictField N.middle.inside x.2, x.1.through N.inner.edge.trace)
  have hΨ : Measurable Ψ := (hr.comp measurable_snd).prodMk ((N37_3.measurable_through hE).comp measurable_fst)
  let κ : Kernel Word (Fld N.middle.inside × Curve) := (pairedKernel k).map Ψ
  have : IsMarkovKernel κ := Kernel.IsMarkovKernel.map _ hΨ
  have : StandardBorelSpace (Fld N.middle.inside) := LQGMetric.standardBorelSpace_distOn _
  obtain ⟨G, hG, hs⟩ := exists_measurable_graph κ
  refine ⟨G, hG, fun u hu => ⟨hG.comp measurable_prodMk_left, ?_⟩⟩
  obtain ⟨g, hg, he⟩ := N37_3.exists_atOpening hk hu hN
  have hκ : κ u = (paired k u).map Ψ := by
    change ((pairedKernel k).map Ψ) u = _
    rw [Kernel.map_apply _ hΨ, pairedKernel_spec hk hu.1]
  have h1 : ∀ᵐ p ∂κ u, g p.1 = p.2 := by
    rw [hκ]
    exact (ae_map_iff hΨ.aemeasurable (measurableSet_eq_fun (hg.comp measurable_fst) measurable_snd)).2 he
  have h2 := hs u g hg h1
  have h3 : (κ u).fst = (paired k u).map fun x => restrictField N.middle.inside x.2 := by
    rw [hκ, Measure.fst]
    exact Measure.map_map measurable_fst hΨ
  rw [h3] at h2
  filter_upwards [ae_of_ae_map (hr.comp measurable_snd).aemeasurable h2, he] with x a b
  exact a.trans b

/-- **A restart and a property which depends on the word.** -/
theorem ae_restart_param {k : ℝ} (hk : 0 < k) {nL nR : ℕ} {Ω : Type} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (R : Restart k nL nR m P) {A : Set (Word × (Curve × HField))} (hA : MeasurableSet A)
    (hu : ∀ u : Word, u.ready → ∀ᵐ x ∂paired k u, (u, x) ∈ A) :
    ∀ᵐ ω ∂P, ω ∈ R.F → (R.u ω).ready → (R.u ω, R.Y ω) ∈ A := by
  have hF : MeasurableSet[m] (R.F ∩ {ω | (R.u ω).ready}) := R.mF.inter (R.mu N62_4.measurableSet_ready_word)
  set d : Ω → WordData nL nR := fun ω => encN nL nR (R.u ω) with hd
  have hdm : Measurable[m] d := (measurable_encN nL nR).comp R.mu
  have hdw : ∀ ω, wordOf (d ω) = R.u ω := fun ω => wordOf_encN (R.lenL ω) (R.lenR ω)
  have hB : MeasurableSet {q : WordData nL nR × Ω | (wordOf q.1, R.Y q.2) ∈ A} :=
    ((measurable_wordOf.comp measurable_fst).prodMk (R.mY.comp measurable_snd)) hA
  have h := InteractingSLE.Theorem14.Disintegrate.ae_imp_of_ae_condExpKernel_param (P := P) R.le hdm hB hF ?_
  · filter_upwards [h] with ω h1 h2 h3
    have h4 := h1 ⟨h2, h3⟩
    simp only [mem_setOf_eq, hdw ω] at h4
    exact h4
  · filter_upwards [R.law] with ω₀ h₀ h1
    have h2 : ∀ᵐ x ∂(condExpKernel P m ω₀).map R.Y, (R.u ω₀, x) ∈ A := by
      rw [h₀ h1.1 (show (R.u ω₀).ready from h1.2).1]
      exact hu _ h1.2
    filter_upwards [ae_of_ae_map R.mY.aemeasurable h2] with ω h3
    show (wordOf (d ω₀), R.Y ω) ∈ A
    rw [hdw ω₀]
    exact h3

/-- The cut times of a prefix stop with the tip in the open half plane. -/
def Ev (S : PrefixStop) (a : Stage) (t : ℝ≥0) : Prop :=
  a.path ∈ S.hits ∧ (t : ℝ≥0∞) < a.life ∧ a.segment t = S.cut a.path ∧ a.η t ∈ H

/-- The words after such a cut. -/
def Cl (u : Word) : Prop := u.ready ∧ ∀ s, u.cum s 0 = 0

theorem hyp {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ready) {S : PrefixStop} (hS : S.Valid) : RestartHyp k w (Ev S) Cl := by
  refine N4_6RestartFamily.restartHyp_of_family hk hw.1 (fun n : ℕ => N4_6PrefixStop.aliveHitN S n) ?_ ?_
  · intro Ω _ P _ 𝓕 W VL VR B ζ h hC hX n
    exact N4_6PrefixStop.isStoppingTime_aliveHitN hk hC hX hS n
  · intro a B hg hW hp t ht
    obtain ⟨hpath, htL, hcut, hH⟩ := ht
    have ht0 : 0 < t := by
      by_contra hn
      have ht' : t = 0 := le_antisymm (not_lt.1 hn) bot_le
      rw [ht', hg.1.1] at hH
      simp [H, QuantumZipper.H] at hH
    have htn : t ≤ ((⌈(t : ℝ)⌉₊ : ℕ) : ℝ≥0) := by exact_mod_cast Nat.le_ceil (t : ℝ)
    exact ⟨ht0, htL, ⌈(t : ℝ)⌉₊, N4_6PrefixStop.aliveHitN_eq_of_cut hS hg hW hp.1 htL hpath hcut htn, N15_1M.ready_reword_of_path hp htL,
      fun s => N6_4.interior_cum_zero hg hp htL hH s⟩

/-- **The Markov property at a stop, with the field.** -/
theorem law_part {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ready) {S : PrefixStop} (hS : S.Valid) {A : Set (Word × (Curve × HField))} (hA : MeasurableSet A)
    (hu : ∀ u : Word, u.ready → ∀ᵐ x ∂paired k u, (u, x) ∈ A) :
    ∀ᵐ p ∂coupled k w, ∀ t : ℝ≥0, Ev S p.1 t → Cl (p.1.reword w t) ∧ (p.1.reword w t, (p.1.liftedFuture t, p.1.active k p.2 t)) ∈ A := by
  obtain ⟨π, hπ, hC, hSB, hπ', ι, hι, m, R, hred⟩ := hyp hk hw hS
  have h : ∀ᵐ ω ∂Exist.Param12.liftμ.{0} π, ∀ i, ω ∈ (R i).F → ((R i).u ω).ready → ((R i).u ω, (R i).Y ω) ∈ A :=
    ae_all_iff.2 fun i => ae_restart_param hk (R i) hA hu
  refine ae_coupled_of_canon hk hw.1 hC ?_
  have hlift : ∀ᵐ y ∂Exist.Param12.liftμ.{0} π, ∀ t : ℝ≥0, Ev S (canonPair w (y.1.down, y.2)).1 t →
      Cl ((canonPair w (y.1.down, y.2)).1.reword w t) ∧ ((canonPair w (y.1.down, y.2)).1.reword w t,
        ((canonPair w (y.1.down, y.2)).1.liftedFuture t, (canonPair w (y.1.down, y.2)).1.active k (canonPair w (y.1.down, y.2)).2 t)) ∈ A := by
    filter_upwards [h, hred] with y hy hry t ht
    obtain ⟨i, hiF, hiu, hiY, hcl⟩ := hry t ht
    refine ⟨hcl, ?_⟩
    have hY := hy i hiF (by rw [hiu]; exact hcl.1)
    rwa [hiY, hiu] at hY
  rw [Exist.Param12.liftμ, Exist.Param12.measurableEmbedding_liftUp.ae_map_iff] at hlift
  filter_upwards [hlift] with y hy t ht
  exact hy t ht

/-- **One stage of the field** for all almost sure properties of the coupled law. -/
theorem exists_stage {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ready) : ∃ f : HField → Stage, Measurable f ∧
    (∀ᵐ h ∂w.field k, (f h).path = graphPath k w h) ∧ ∀ p : Stage × HField → Prop, (∀ᵐ x ∂coupled k w, p x) → ∀ᵐ h ∂w.field k, p (f h, h) := by
  obtain ⟨-, f, hf, he⟩ := N37_3Stage.recovers_stage hk hw.1
  have hm : Measurable fun g : HField => (f g, g) := hf.prodMk measurable_id
  have h6 : (w.field k).map (fun g => (f g, g)) = coupled k w := by
    rw [← N37_3.coupled_snd hk hw.1, Measure.map_map hm measurable_snd]
    refine (Measure.map_congr ?_).trans Measure.map_id
    filter_upwards [he] with x hx
    exact Prod.ext hx rfl
  have key : ∀ p : Stage × HField → Prop, (∀ᵐ x ∂coupled k w, p x) → ∀ᵐ h ∂w.field k, p (f h, h) := fun p hp => by
    rw [← h6] at hp
    exact ae_of_ae_map hm.aemeasurable hp
  refine ⟨f, hf, ?_, key⟩
  have h3 : ∀ᵐ x ∂coupled k w, graphPath k w x.2 = x.1.path :=
    ae_of_ae_map (N37_3.aemeasurable_pathPair hk hw.1) (N15_6.fieldGraph_graphPath hk hw.1).2
  exact (key _ h3).mono fun h a => a.symm

end IGBlueprint.Lib.N78_Myq

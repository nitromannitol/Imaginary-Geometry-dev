import IGBlueprint.Lib.N8_2FinEsc
import IGBlueprint.Lib.N8_1FinAlign
import IGBlueprint.Lib.N8_1FinAct
import IGBlueprint.Lib.N61_1F
import IGBlueprint.Lib.N15_3Mirror
import IGBlueprint.Lib.N7_2FinLife

/-!
# Node 10.3: means over chords with one mark on each side

`V k l r Φ y`: the mean of `Φ` over the chords of the word with a left mark of weight `l` at `-y.1` and a
right mark of weight `r` at `y.2`. `ae_chord`: these chords go from `0` to the pole and are simple.
`scaled`, `mirrored`: scaling and reflection. `move`: chords for marks that converge to interior positions
are equal with probability tending to one, in a joint law.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N10_3Fin

open IGBlueprint
open IGBlueprint.Lib.N8_2Fin (U ordered_U legal_U UC)
open IGBlueprint.Lib.N8_1Fin (rdr rdr_spec)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel
attribute [-instance] curveTopology

variable {k l r : ℝ} {y : ℝ × ℝ}

/-- Bounded uniformly continuous tests. -/
structure Test (Φ : Curve → ℝ≥0∞) (M : ℝ≥0∞) : Prop where
  cont : Continuous Φ
  uc : UC Φ
  bdd : ∀ c, Φ c ≤ M
  fin : M ≠ ⊤

theorem Test.meas {Φ : Curve → ℝ≥0∞} {M : ℝ≥0∞} (h : Test Φ M) : Measurable Φ := h.cont.measurable

def V (k l r : ℝ) (Φ : Curve → ℝ≥0∞) (y : ℝ × ℝ) : ℝ≥0∞ := ∫⁻ c, Φ c ∂chordal k (U l r y)

theorem ready_U (hl : -2 < l) (hr : -2 < r) (h1 : 0 ≤ y.1) (h2 : 0 ≤ y.2) : (U l r y).ready :=
  N5_2.ready_of_legal (legal_U hl hr h1 h2)

theorem prob_U (hk : ordinary k) (h1 : 0 ≤ y.1) (h2 : 0 ≤ y.2) :
    IsProbabilityMeasure (chordal k (U l r y)) :=
  StageLaw.isProbabilityMeasure_chordal hk.1 (ordered_U h1 h2)

theorem V_le (hk : ordinary k) (h1 : 0 ≤ y.1) (h2 : 0 ≤ y.2) {Φ : Curve → ℝ≥0∞} {M : ℝ≥0∞}
    (hb : ∀ c, Φ c ≤ M) : V k l r Φ y ≤ M := by
  have := prob_U (l := l) (r := r) hk h1 h2
  refine (lintegral_mono hb).trans ?_
  rw [lintegral_const, measure_univ, mul_one]

/-- The stage of almost every chord of a legal word. -/
theorem ae_rdr (hk : ordinary k) {w : Word} (hw : w.legal) :
    ∀ᵐ c ∂chordal k w, (rdr k w c).path = c ∧ N7_3Fin.Facts w (rdr k w c) ∧ (rdr k w c).life = ⊤ := by
  have hr := N5_2.ready_of_legal hw
  obtain ⟨h1, h2, h3, -⟩ := rdr_spec hk hr
  have h4 := N7_2Fin.ae_facts hk hr
  rw [← h2] at h4
  filter_upwards [h3, ae_of_ae_map h1.aemeasurable h4] with c h5 h6
  exact ⟨h5.1, h5.2, h6.2.2.2.2.2 hw⟩

theorem ae_chord (hk : ordinary k) {w : Word} (hw : w.legal) :
    ∀ᵐ c ∂chordal k w, halfChord c ∧ c.Simple := by
  filter_upwards [ae_rdr hk hw] with c hc
  obtain ⟨h1, h2, h3⟩ := hc
  rw [← h1]
  have h4 := N8_2Fin.cont_path h2.gen
  exact ⟨⟨h4.2, StrongMarkov.path_finish' h2.gen h3, h4.1⟩,
    N7_3Fin.path_simple h2.gen h2.simple (by rw [h3]; exact ENNReal.zero_lt_top) fun h => absurd h3 h⟩

/-! ### Scaling and reflection -/

theorem law_scaled (hk : ordinary k) (h1 : 0 ≤ y.1) (h2 : 0 ≤ y.2) {ρ : ℝ} (hρ : 0 < ρ) :
    chordal k (U l r (ρ * y.1, ρ * y.2)) = (chordal k (U l r y)).map fun c => c.map (dilation ρ) := by
  rw [← N8_2Fin.wdil_U, N61_1.chordal_wdil' hk.1 (ordered_U h1 h2) hρ]

theorem scaled (hk : ordinary k) (h1 : 0 ≤ y.1) (h2 : 0 ≤ y.2) {ρ : ℝ} (hρ : 0 < ρ)
    {Φ : Curve → ℝ≥0∞} (hΦ : Measurable Φ) :
    V k l r Φ (ρ * y.1, ρ * y.2) = ∫⁻ c, Φ (c.map (dilation ρ)) ∂chordal k (U l r y) := by
  unfold V
  rw [law_scaled hk h1 h2 hρ, lintegral_map hΦ (N8_1Fin.measurable_dil hρ.ne')]

/-- The mirror image of a curve. -/
def mir : Curve → Curve := N1_1.cmap N1_1.iso_mirror

theorem measurable_mir : Measurable mir := N1_1.measurable_cmap N1_1.iso_mirror

theorem swap_U : (U l r y).swap = U r l (y.2, y.1) := by simp [U, Word.swap]

theorem law_mirrored (hk : ordinary k) (h1 : 0 ≤ y.1) (h2 : 0 ≤ y.2) :
    chordal k (U r l (y.2, y.1)) = (chordal k (U l r y)).map mir := by
  rw [← swap_U]
  exact N15_3.chordal_swap hk.1 (ordered_U h1 h2)

theorem Test.mir {Φ : Curve → ℝ≥0∞} {M : ℝ≥0∞} (h : Test Φ M) : Test (Φ ∘ N10_3Fin.mir) M where
  cont := h.cont.comp (N1_1.continuous_cmap N1_1.iso_mirror)
  uc := fun ε hε => by
    obtain ⟨δ, h1, h2⟩ := h.uc ε hε
    exact ⟨δ, h1, fun a b hab => h2 _ _ (by
      rw [show dist (N10_3Fin.mir a) (N10_3Fin.mir b) = dist a b from N1_1.dist_cmap _ a b]; exact hab)⟩
  bdd := fun c => h.bdd _
  fin := h.fin

theorem mirrored (hk : ordinary k) (h1 : 0 ≤ y.1) (h2 : 0 ≤ y.2) {Φ : Curve → ℝ≥0∞} (hΦ : Measurable Φ) :
    V k r l Φ (y.2, y.1) = V k l r (Φ ∘ mir) y := by
  unfold V
  rw [law_mirrored hk h1 h2, lintegral_map hΦ measurable_mir]
  rfl

/-! ### Moving interior marks -/

theorem shift_eq {w v : Word} {c : Curve} (h : c.finish = pole) :
    N8_1Fin.shiftC w v c = c := by
  unfold N8_1Fin.shiftC
  rw [h, N8_1Fin.fac_pole]
  have e : (dilation 1 : SphereMap) = id := funext N8_1Fin.dilation_one
  rw [e]
  exact N61_1.map_id_curve c

/-- **Marks that converge to interior positions.** -/
theorem move (hk : ordinary k) (hl : -2 < l) (hr : -2 < r) (h1 : 0 < y.1) (h2 : 0 < y.2)
    {z : ℕ → ℝ × ℝ} (hz1 : ∀ n, 0 < (z n).1) (hz2 : ∀ n, 0 < (z n).2) (hz : Tendsto z atTop (𝓝 y)) :
    ∃ δ : ℕ → ℝ≥0∞, Tendsto δ atTop (𝓝 0) ∧ ∀ (n : ℕ) (Ψ : Curve → ℝ≥0∞) (M : ℝ≥0∞), Measurable Ψ →
      (∀ c, Ψ c ≤ M) → ∫⁻ c, Ψ c ∂chordal k (U l r y) ≤ ∫⁻ c, Ψ c ∂chordal k (U l r (z n)) + M * δ n := by
  obtain ⟨hm, ha⟩ := N8_2Fin.moving_U (K := k) hl hr h1 h2 hz1 hz2 hz
  obtain ⟨J, hJ, hlim⟩ := N8_1Fin.shift_coupling hk hm ha
  refine ⟨_, hlim, fun n Ψ M hΨ hM => ?_⟩
  obtain ⟨e1, e2⟩ := hJ n
  set B := toMeasurable (J n) (N8_1Fin.Bad (U l r y) (U l r (z n))) with hB
  have hBm : MeasurableSet B := measurableSet_toMeasurable _ _
  have hae : ∀ᵐ p ∂J n, halfChord p.1 := by
    have := ae_chord hk (legal_U hl hr h1.le h2.le)
    rw [← e1] at this
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable this] with p hp using hp.1
  rw [← e1, ← e2, lintegral_map hΨ measurable_fst, lintegral_map hΨ measurable_snd]
  have h3 : ∫⁻ p, B.indicator (fun _ => M) p ∂J n = M * J n (N8_1Fin.Bad (U l r y) (U l r (z n))) := by
    rw [lintegral_indicator_const hBm, hB, measure_toMeasurable]
  rw [← h3, ← lintegral_add_left (f := fun p : Curve × Curve => Ψ p.2) (hΨ.comp measurable_snd)]
  refine lintegral_mono_ae ?_
  filter_upwards [hae] with p hp
  by_cases hpB : p ∈ B
  · rw [indicator_of_mem hpB]
    exact (hM _).trans le_add_self
  · have h4 : p ∉ N8_1Fin.Bad (U l r y) (U l r (z n)) := fun h => hpB (subset_toMeasurable _ _ h)
    have h5 : p.2 = N8_1Fin.shiftC (U l r y) (U l r (z n)) p.1 := not_not.1 h4
    rw [shift_eq hp.2.1] at h5
    rw [h5]
    exact le_self_add

end IGBlueprint.Lib.N10_3Fin

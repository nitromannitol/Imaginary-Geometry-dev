import IGBlueprint.Lib.N8_1FinHit
import IGBlueprint.Lib.N8_1FinSb
import IGBlueprint.Lib.AeFactor
import IGBlueprint.Lib.N4_1Mk
import IGBlueprint.Lib.N4_5K

/-!
# Node 8.1: values of a pass

`rdr k w` reads the stage of a ready word off its path. `val k s Φ n x` is the mean of `Φ` at the arc
of a pass along the side `s` continued from the state `x`, on the event that at most `n` pieces are
needed. `gd` is the set of states from which every continuation is regular.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N8_1Fin

open IGBlueprint
open IGBlueprint.Lib.N3_2 (BankDomain BankMap fillChart fill_at fill_cont)
open IGBlueprint.Lib.N7_3Fin (Facts region_law)

theorem reader_joint {k : ℝ} {w : Word} (hk : ordinary k) (hw : w.ready) :
    ∃ G : Curve → Stage, Measurable G ∧ (chordal k w).map G = stageLaw k w ∧
      (∀ᵐ c ∂chordal k w, (G c).path = c ∧ Facts w (G c)) ∧
      (paired k w).map (fun p => (G p.1, p.2)) = coupled k w := by
  obtain ⟨G, K, hG, -, hmap, hae⟩ := region_law hk hw
  have h2 : (paired k w).map Prod.fst = chordal k w := N15_6.paired_fst hk.1 hw.1
  have h1 : (coupled k w).map Prod.fst = stageLaw k w := N15_6.coupled_fst hk.1 hw.1
  refine ⟨G, hG, ?_, ?_, hmap⟩
  · have hm : Measurable fun p : Curve × HField => (G p.1, p.2) :=
      (hG.comp measurable_fst).prodMk measurable_snd
    rw [← h1, ← hmap, ← h2, Measure.map_map hG measurable_fst, Measure.map_map measurable_fst hm]
    rfl
  · rw [← h2]
    filter_upwards [hae] with c hc using ⟨hc.1, hc.2.1⟩

/-- The stage of the word `w` read off its path. -/
def rdr (k : ℝ) (w : Word) : Curve → Stage :=
  if h : ordinary k ∧ w.ready then (reader_joint h.1 h.2).choose else fun _ => default

theorem rdr_spec {k : ℝ} {w : Word} (hk : ordinary k) (hw : w.ready) :
    Measurable (rdr k w) ∧ (chordal k w).map (rdr k w) = stageLaw k w ∧
      (∀ᵐ c ∂chordal k w, (rdr k w c).path = c ∧ Facts w (rdr k w c)) ∧
      (paired k w).map (fun p => (rdr k w p.1, p.2)) = coupled k w := by
  unfold rdr
  rw [dite_eq_left ⟨hk, hw⟩]
  exact (reader_joint hk hw).choose_spec

theorem sampler_paired {S : ℝ × Word × HField → Stage} (hS : Sampler S) {k : ℝ} {w : Word}
    (hk : ordinary k) (hw : w.ready) :
    ∀ᵐ p ∂paired k w, S (k, w, p.2) = rdr k w p.1 := by
  obtain ⟨h1, -, -, h2⟩ := rdr_spec hk hw
  have h3 := hS.2 k hk w hw
  rw [← h2] at h3
  exact ae_of_ae_map ((h1.comp measurable_fst).prodMk measurable_snd).aemeasurable h3

theorem ae_rdr {S : ℝ × Word × HField → Stage} (hS : Sampler S) {k : ℝ} {w : Word}
    (hk : ordinary k) (hw : w.ready) {p : Stage → Prop}
    (h : ∀ᵐ h ∂w.field k, p (S (k, w, h))) : ∀ᵐ c ∂chordal k w, p (rdr k w c) := by
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have : IsProbabilityMeasure (paired k w) := N4_5K.isProb_paired hk hw
  have h2 : (paired k w).map Prod.fst = chordal k w := N15_6.paired_fst hk.1 hw.1
  have h3 : (paired k w).map Prod.snd = w.field k := N4_1.paired_snd' hk.1 hw.1
  rw [← h3] at h
  have h4 := ae_of_ae_map measurable_snd.aemeasurable h
  rw [← h2]
  refine AeFactor.ae_map_of_ae measurable_fst (p := fun c => p (rdr k w c)) ?_
  filter_upwards [h4, sampler_paired hS hk hw] with q h5 h6
  rwa [← h6]

theorem lintegral_rdr {S : ℝ × Word × HField → Stage} (hS : Sampler S) {k : ℝ} {w : Word}
    (hk : ordinary k) (hw : w.ready) {Λ : Stage → ℝ≥0∞}
    (h : AEMeasurable (fun h => Λ (S (k, w, h))) (w.field k)) :
    AEMeasurable (fun c => Λ (rdr k w c)) (chordal k w) ∧
      ∫⁻ h, Λ (S (k, w, h)) ∂w.field k = ∫⁻ c, Λ (rdr k w c) ∂chordal k w := by
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have : IsProbabilityMeasure (paired k w) := N4_5K.isProb_paired hk hw
  have h2 : (paired k w).map Prod.fst = chordal k w := N15_6.paired_fst hk.1 hw.1
  have h3 : (paired k w).map Prod.snd = w.field k := N4_1.paired_snd' hk.1 hw.1
  have hj := sampler_paired hS hk hw
  rw [← h3] at h
  have h4 : AEMeasurable (fun p : Curve × HField => Λ (S (k, w, p.2))) (paired k w) :=
    h.comp_measurable measurable_snd
  have h5 : AEMeasurable (fun c => Λ (rdr k w c)) ((paired k w).map Prod.fst) := by
    refine AeFactor.aemeasurable_of_factor (φ := h4.mk _) measurable_fst h4.measurable_mk ?_
    filter_upwards [h4.ae_eq_mk, hj] with p h6 h7
    rw [← h6, h7]
  refine ⟨h2 ▸ h5, ?_⟩
  rw [← h2, ← h3, lintegral_map' h measurable_snd.aemeasurable,
    lintegral_map' h5 measurable_fst.aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [hj] with p h7
  rw [h7]

/-! ### Values -/

/-- The path traversed after one more piece `c`. -/
def arcOf (x : St) (c : Curve) : Curve := x.1.join (c.map (fillChart x.2.2))

/-- The state after an active piece that dies. -/
def actS (x : St) (a : Stage) : St :=
  (arcOf x a.path, a.reword x.2.1 a.life.toNNReal,
    bk (fillChart x.2.2 ∘ a.zipChart a.life.toNNReal))

def sit (s : Side) (w : Word) : Set ℝ := w.sites s ∩ s.ray

/-- The next site on the side `s`. -/
def nxt (s : Side) (w : Word) : ℝ := s.sign * sInf (abs '' sit s w)

/-- The state after a connector. -/
def conS (k : ℝ) (s : Side) (x : St) : St :=
  (arcOf x (linePiece 0 (nxt s x.2.1)), x.2.1.atNewRoot k (nxt s x.2.1),
    bk (fillChart x.2.2 ∘ translate (nxt s x.2.1 : ℂ)))

/-- The value after an active piece. -/
def outS (Φ : Curve → ℝ≥0∞) (V : St → ℝ≥0∞) (x : St) (a : Stage) : ℝ≥0∞ :=
  if a.life = ⊤ then Φ (arcOf x a.path) else V (actS x a)

def val (k : ℝ) (s : Side) (Φ : Curve → ℝ≥0∞) : ℕ → St → ℝ≥0∞
  | 0, _ => 0
  | n + 1, x => if x.2.1.ready then
        ∫⁻ c, outS Φ (val k s Φ n) x (rdr k x.2.1 c) ∂chordal k x.2.1
      else if sit s x.2.1 = ∅ then Φ (arcOf x (alongRay s)) else val k s Φ n (conS k s x)

/-- The states from which the pass is regular for `n` more pieces: the states satisfy `I`, the
final arcs satisfy `G`, and the values are measurable in the next piece. -/
def gd (k : ℝ) (s : Side) (Φ : Curve → ℝ≥0∞) (G : Curve → Prop) (I : St → Prop) : ℕ → St → Prop
  | 0, x => I x
  | n + 1, x => I x ∧
      (x.2.1.ready →
        AEMeasurable (fun c => outS Φ (val k s Φ n) x (rdr k x.2.1 c)) (chordal k x.2.1) ∧
        ∀ᵐ c ∂chordal k x.2.1,
          ((rdr k x.2.1 c).life = ⊤ → G (arcOf x (rdr k x.2.1 c).path)) ∧
          ((rdr k x.2.1 c).life ≠ ⊤ → gd k s Φ G I n (actS x (rdr k x.2.1 c)))) ∧
      (¬ x.2.1.ready → (sit s x.2.1 = ∅ → G (arcOf x (alongRay s))) ∧
        (sit s x.2.1 ≠ ∅ → gd k s Φ G I n (conS k s x)))

theorem gd_inv {k : ℝ} {s : Side} {Φ : Curve → ℝ≥0∞} {G : Curve → Prop} {I : St → Prop} {n : ℕ}
    {x : St} (h : gd k s Φ G I n x) : I x := by
  cases n
  · exact h
  · exact h.1

theorem val_le {k : ℝ} (hk : ordinary k) {s : Side} {Φ : Curve → ℝ≥0∞} {M : ℝ≥0∞}
    (hΦ : ∀ c, Φ c ≤ M) (n : ℕ) (x : St) : val k s Φ n x ≤ M := by
  induction n generalizing x with
  | zero => exact zero_le
  | succ n ih =>
    unfold val
    split_ifs with h1 h2
    · have : IsProbabilityMeasure (chordal k x.2.1) := by
        have : IsProbabilityMeasure (paired k x.2.1) := N4_5K.isProb_paired hk h1
        rw [← N15_6.paired_fst hk.1 h1.1]
        exact (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 this
      calc _ ≤ ∫⁻ _, M ∂chordal k x.2.1 := lintegral_mono fun c => by
            unfold outS
            split_ifs
            · exact hΦ _
            · exact ih _
        _ = M := by rw [lintegral_const, measure_univ, mul_one]
    · exact hΦ _
    · exact ih _

end IGBlueprint.Lib.N8_1Fin

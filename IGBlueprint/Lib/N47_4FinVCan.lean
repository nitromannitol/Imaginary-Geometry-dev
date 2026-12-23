import IGBlueprint.Lib.N47_4FinVMes
import IGBlueprint.Lib.N47_3FinAep
import IGBlueprint.Lib.N8_2FinCong

/-!
# Node 47.4: words with the same cumulatives have the same strands

`Can k`: a strand has the path of the strand which is sampled from the canonical word. Almost surely all launched strands are in `Can k`
(`can_ae`), so two strands with the same field and words with the same cumulatives agree (`can_same`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N47_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin

variable {k : ℝ} {w v : Word}

/-- The path, for all stages. -/
def pth (a : Stage) : Curve := Curve.ofRaw (PathMeasurable.raw a)

theorem measurable_pth : Measurable pth := PathMeasurable.measurable_path'

/-- The strands with the path of the canonical strand. -/
def Can (k : ℝ) : Set (Word × (Stage × HField)) := {p | pth p.2.1 = pth (sampleStage (k, p.1.atNewRoot k 0, p.2.2))}

theorem root0_cum (hk : 0 < k) (hw : w.ordered) (s : Side) {r : ℝ} (hr : 0 ≤ r) : (w.atNewRoot k 0).cum s r = w.cum s r := by
  have h1 := N7_4Fin.root_cum (s := s) (y := 0) hk hw (by simp) hr
  rwa [mul_zero, add_zero] at h1

theorem root0_ordered : (w.atNewRoot k 0).ordered := N5_2.word_ordered _ _ _ _

theorem turn_cum' (w : Word) (δ : ℝ) (s : Side) (r : ℝ) (hr : 0 ≤ r) : (turnW k w δ).cum s r = w.cum s r + s.sign * (δ * chi k / lam k) := by
  rw [N14_1.cum_list', N14_1.cum_list']
  cases s <;> simp [turnW, Word.atSide, Side.select, Side.sign, hr] <;> ring

theorem measurableSet_can : MeasurableSet (Can k) := by
  have h1 : Measurable fun p : Word × (Stage × HField) => pth (sampleStage (k, p.1.atNewRoot k 0, p.2.2)) :=
    measurable_pth.comp (sampler.1.comp (measurable_const.prodMk
      ((measurable_atNewRoot measurable_fst k measurable_const).prodMk (measurable_snd.comp measurable_snd))))
  exact measurableSet_eq_fun (measurable_pth.comp (measurable_fst.comp measurable_snd)) h1

theorem can_ae (hk : ordinary k) (hw : w.ready) : ∀ᵐ p ∂coupled k w, (w, p) ∈ Can k := by
  set v := w.atNewRoot k 0 with hv
  have hc : ∀ s r, 0 ≤ r → v.cum s r = w.cum s r := fun s r hr => root0_cum hk.1 hw.1 s hr
  have hvr : v.ready := N42_1Fin.ready_iff.2 ⟨root0_ordered, fun s => by rw [hc s 0 le_rfl]; exact (N42_1Fin.ready_iff.1 hw).2 s⟩
  have he : paired k v = paired k w := N33_1FinBd.paired_eq_of_heights hk.1 root0_ordered hw.1 finite_empty
    fun y _ => congrFun (N14_1.heights_eq_of_cum root0_ordered hw.1 hc) y
  have hmv := N4_1.aemeasurable_pathPair (k := k) hk.1 (w := v) root0_ordered
  have hmw := N4_1.aemeasurable_pathPair (k := k) hk.1 hw.1
  have hS : MeasurableSet {q : Curve × HField | q.1 = pth (sampleStage (k, v, q.2))} :=
    measurableSet_eq_fun measurable_fst (measurable_pth.comp (sampler.1.comp (measurable_const.prodMk (measurable_const.prodMk measurable_snd))))
  have h1 : ∀ᵐ q ∂paired k v, q.1 = pth (sampleStage (k, v, q.2)) := by
    refine (ae_map_iff hmv hS).2 ?_
    filter_upwards [sampler.2 k hk v hvr, N4_1.ae_good2 hk.1 root0_ordered] with p hp hg
    show p.1.path = _
    rw [hp]
    exact PathMeasurable.path_eq_raw hg.1
  rw [he] at h1
  filter_upwards [ae_of_ae_map hmw h1, N4_1.ae_good2 hk.1 hw.1] with p hp hg
  show pth p.1 = _
  rw [show pth p.1 = p.1.path from (PathMeasurable.path_eq_raw hg.1).symm]
  exact hp

theorem pre_of_reg {a : Stage} (h : Reg w a) : N8_2Fin.Pre a :=
  ⟨h.gen, h.inj.mono (show {t : ℝ≥0 | (t : ℝ≥0∞) < a.life} ⊆ {t : ℝ≥0 | (t : ℝ≥0∞) ≤ a.life} from fun t (ht : (t : ℝ≥0∞) < a.life) => show (t : ℝ≥0∞) ≤ a.life from ht.le), h.fr.1, h.zero, fun t ht => (h.fr.2.2.2 t ht).1⟩

/-- **Two strands in the same field with the same cumulatives agree.** -/
theorem can_same (hk : 0 < k) (hw : w.ordered) (hv : v.ordered) (hc : ∀ s r, 0 ≤ r → w.cum s r = v.cum s r) {a b : Stage} {g : HField}
    (ha : Reg w a) (hb : Reg v b) (h1 : (w, (a, g)) ∈ Can k) (h2 : (v, (b, g)) ∈ Can k) : N8_3Fin.Same a b := by
  refine (pre_of_reg ha).same (pre_of_reg hb) ?_
  have h3 : pth a = pth (sampleStage (k, w.atNewRoot k 0, g)) := h1
  have h4 : pth b = pth (sampleStage (k, v.atNewRoot k 0, g)) := h2
  have e : ∀ {w : Word} {a : Stage}, Reg w a → a.path = pth a := fun h =>
    PathMeasurable.path_eq_raw (N4_1.good2_of_generated h.gen g).1
  rw [e ha, e hb, h3, h4, N8_2Fin.atNewRoot_congr hk hw hv hc]

end IGBlueprint.Lib.N47_4Fin

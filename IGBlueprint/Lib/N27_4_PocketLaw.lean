import IGBlueprint.Lib.N62_4NormJoint
import IGBlueprint.Lib.N14_1Cum
import IGBlueprint.Lib.N23_1Chordal
import IGBlueprint.Lib.N5_4GraphLaw
import IGBlueprint.Lib.N27_4PosCutActual

/-!
# Node 27.4: the law of the incoming curve in the pocket of the held receiver

One curve of the reference pair is held. The other one, read in its single pocket together with the
pocket field, is the zipper of the one-mark word with weight `d / λ - 2` on the side of the held
curve (`exists_pocket_law`). `pocketStage` is its Loewner stage, as a function of the field.

The word read by a pocket is known only through its cumulative weights. This is enough, because the
joint law of a curve and its field depends only on them (`paired_eq_of_cum`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib

/-- The joint law of a curve and its field depends only on the cumulative weights of the word. -/
theorem paired_eq_of_cum {k : ℝ} (hk : 0 < k) {w v : Word} (hw : w.ordered) (hv : v.ordered)
    (hc : ∀ s r, 0 ≤ r → w.cum s r = v.cum s r) : paired k w = paired k v := by
  have he := N14_1.heights_eq_of_cum (k := k) hw hv hc
  have hf : N7_1N.fw k w = N7_1N.fw k v := by
    show Steps.word ⟨w.heights k, N7_1H.marksF w⟩ k 0 0 =
      Steps.word ⟨v.heights k, N7_1H.marksF v⟩ k 0 0
    rw [N14_1.word_congr_jumps (N14_1.jumpSet_eq hk he), he]
  rw [← N62_4.paired_normalized hk hw, ← N62_4.paired_normalized hk hv, hf]

/-- The cumulative weight at `0` is the one just beyond `0`. -/
theorem eventually_cum_eq_zero (v : Word) (s : Side) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), v.cum s r = v.cum s 0 := by
  have h1 : ∀ i : Fin (v.atSide s).length, ∀ᶠ r in 𝓝[>] (0 : ℝ),
      (|((v.atSide s).get i).1| ≤ r ↔ |((v.atSide s).get i).1| ≤ 0) := fun i => by
    by_cases h : |((v.atSide s).get i).1| ≤ 0
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact iff_of_true (h.trans (le_of_lt (show (0 : ℝ) < r from hr))) h
    · filter_upwards [Ioo_mem_nhdsGT (not_le.1 h)] with r hr
      exact iff_of_false (not_le.2 hr.2) h
  filter_upwards [Filter.eventually_all.2 h1] with r hr
  unfold Word.cum
  exact Finset.sum_congr rfl fun i _ => if_congr (hr i) rfl rfl

theorem word_one_cum_self (s : Side) (b : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (Word.one s 0 b).cum s r = b := by
  rw [N14_1.cum_list']
  cases s <;> simp [Word.one, Word.atSide, Side.select, hr]

theorem word_one_cum_opp (s : Side) (b r : ℝ) : (Word.one s.opp 0 b).cum s r = 0 := by
  rw [N14_1.cum_list']
  cases s <;> simp [Word.one, Word.atSide, Side.select, Side.opp]

theorem sign_mul_mem_ray (s : Side) {r : ℝ} (hr : 0 < r) : s.sign * r ∈ s.ray := by
  change 0 < s.sign * (s.sign * r)
  cases s <;> simpa [Side.sign] using hr

theorem abs_sign_mul (s : Side) {r : ℝ} (hr : 0 < r) : |s.sign * r| = r := by
  rw [abs_mul, show |s.sign| = 1 by cases s <;> simp [Side.sign], one_mul, abs_of_pos hr]

/-- A pocket on side `s` that reads weight zero there has the cumulative weights of the one-mark
word at the held curve. -/
theorem cum_eq_one_of_readsWord {p : Pocket} {c : Curve} {s : Side} {w_opp v : Word} {b : ℝ}
    (hp : p.ofChord c) (hs : p.side = s) (hw0 : ∀ x ∈ s.ray, w_opp.cum s |x| = 0)
    (hv : p.readsWord w_opp v b) (s' : Side) (r : ℝ) (hr : 0 ≤ r) :
    v.cum s' r = (Word.one s.opp 0 b).cum s' r := by
  have hray : ∀ x ∈ s.ray, p.atReal x ∈ s.ray := fun x hx => by
    have hmem := hp.2.2.2.2.2.1 ⟨realPt x, ⟨x, by rw [hs]; exact hx, rfl⟩, rfl⟩
    rw [hs] at hmem
    obtain ⟨y, hy, hye⟩ := hmem
    have hxy : p.atReal x = y := by
      change (value (p.chart (realPt x))).re = y
      rw [← hye]
      change (value (pt (y : ℂ))).re = y
      rw [N21_3.value_pt, Complex.ofReal_re]
    rwa [hxy]
  have hpos : ∀ r : ℝ, 0 < r → v.cum s r = 0 := fun r hr => by
    have h1 := hv.2.2 (s.sign * r) (by rw [hs]; exact sign_mul_mem_ray s hr)
    unfold Pocket.read at h1
    rw [hs, abs_sign_mul s hr] at h1
    rw [h1]
    exact hw0 _ (hray _ (sign_mul_mem_ray s hr))
  have hside : ∀ r : ℝ, 0 ≤ r → v.cum s r = 0 := fun r hr => by
    rcases hr.eq_or_lt with h0 | h0
    · obtain ⟨t, ht, ht0⟩ := ((eventually_cum_eq_zero v s).and self_mem_nhdsWithin).exists
      rw [← h0, ← ht]
      exact hpos t ht0
    · exact hpos r h0
  have hopp : ∀ r : ℝ, 0 ≤ r → v.cum s.opp r = b := fun r hr => by
    have h1 := hv.2.1 r hr
    rwa [hs] at h1
  by_cases h : s' = s
  · subst h
    rw [hside r hr, word_one_cum_opp]
  · have h' : s' = s.opp := by
      revert h
      cases s <;> cases s' <;> simp [Side.opp]
    subst h'
    rw [hopp r hr, word_one_cum_self _ _ hr]

/-- The stage of the incoming curve in the pocket, as a function of the pocket field. -/
def pocketStage (k b : ℝ) (s : Side) (p : Pocket) (h : HField) : Stage :=
  N62_4.uniformStageGraph ((k, Word.one s.opp 0 b), p.inPocket k h)

/-- The uniform stage of a field has the graph path of that field. -/
theorem ae_uniformStageGraph_path {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) :
    ∀ᵐ h ∂w.field k, (N62_4.uniformStageGraph ((k, w), h)).path = graphPath k w h := by
  have hS := N62_4.uniformStageGraph_law hk hw
  have hfg : ∀ᵐ p ∂paired k w, graphPath k w p.2 = p.1 := (N5_4.fieldGraph_graphPath hk hw).2
  have hm := N4_1.aemeasurable_pathPair hk hw
  rw [← hS.2] at hm
  have hmap : (w.field k).map
      (fun h => ((N62_4.uniformStageGraph ((k, w), h)).path, h)) = paired k w := by
    unfold paired
    rw [← hS.2]
    exact (AEMeasurable.map_map_of_aemeasurable hm hS.1).symm
  rw [← hmap] at hfg
  exact (ae_of_ae_map (hm.comp_aemeasurable hS.1) hfg).mono fun h hh => hh.symm

/-- A curve and its field with a paired law: the uniform stage of the field is coupled to it, and
its path is the curve. -/
theorem uniformStage_of_pathOf {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) {Ω : Type}
    [MeasurableSpace Ω] {μ : Measure Ω} {h : Ω → HField} {c : Ω → Curve} (hc : PathOf k w μ h c) :
    HasLawOn μ (fun ω => (N62_4.uniformStageGraph ((k, w), h ω), h ω)) (coupled k w) ∧
      ∀ᵐ ω ∂μ, (N62_4.uniformStageGraph ((k, w), h ω)).path = c ω := by
  have hm : AEMeasurable h μ := measurable_snd.comp_aemeasurable hc.1
  have hlaw : μ.map h = w.field k := by
    rw [← N4_1.paired_snd' hk hw, ← hc.2,
      AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hc.1]
    rfl
  have hS := N62_4.uniformStageGraph_law hk hw
  have hG : Measurable fun x : HField => (N62_4.uniformStageGraph ((k, w), x), x) :=
    (N62_4.measurable_uniformStageGraph.comp (measurable_const.prodMk measurable_id)).prodMk
      measurable_id
  refine ⟨⟨hG.comp_aemeasurable hm, ?_⟩, ?_⟩
  · change μ.map ((fun x : HField => (N62_4.uniformStageGraph ((k, w), x), x)) ∘ h) = coupled k w
    rw [← AEMeasurable.map_map_of_aemeasurable hG.aemeasurable hm, hlaw, hS.2]
  · have h1 := ae_uniformStageGraph_path hk hw
    rw [← hlaw] at h1
    have h2 : ∀ᵐ p ∂paired k w, graphPath k w p.2 = p.1 := (N5_4.fieldGraph_graphPath hk hw).2
    rw [← hc.2] at h2
    filter_upwards [ae_of_ae_map hm h1, ae_of_ae_map hc.1 h2] with ω h3 h4
    exact h3.trans h4

/-- **The pocket law.** Hold a simple interior half-chord `c`, and let the second curve be read
from `c` on side `s` with weight zero on the far bank. In the single pocket of `c` on side `s`, the
second curve and its field are the zipper of the one-mark word at the held curve. -/
theorem exists_pocket_law {k d : ℝ} (hk : flowing k) (hd : 0 < d) {s : Side} {w_opp : Word}
    (hw0 : ∀ x ∈ s.ray, w_opp.cum s |x| = 0) {c : Curve} (hc_simp : c.Simple)
    (hc_ch : halfChord c) (hc_int : MapsTo c.run (Ioo 0 1) half)
    {μ : Measure (Curve × HField)} (hR : ReadsSecond k s w_opp (d / lam k - 2) c μ) :
    ∃ p : Pocket, p.ofChord c ∧ p.side = s ∧ p.first = 0 ∧ p.last = 1 ∧
      HasLawOn μ (fun y => (pocketStage k (d / lam k - 2) s p y.2, p.inPocket k y.2))
        (coupled k (Word.one s.opp 0 (d / lam k - 2))) ∧
      (∀ᵐ y ∂μ, (pocketStage k (d / lam k - 2) s p y.2).path = p.branch y.1) ∧
      ∀ᵐ y ∂μ.map Prod.fst, Pasted c y s := by
  obtain ⟨p, hp_of, hp_side, hp0, hp1⟩ := exists_single_pocket_of_interior hc_simp hc_ch hc_int s
  obtain ⟨v, hv, hpath, -⟩ := hR.2.1 p hp_of hp_side
  have hb : -2 < d / lam k - 2 := by linarith [div_pos hd (N4_3.lam_pos hk.1)]
  have hone : (Word.one s.opp 0 (d / lam k - 2)).ordered :=
    (N23_1.legal_one_of_side (Or.inl rfl) hb).1
  have hpath' : PathOf k (Word.one s.opp 0 (d / lam k - 2)) μ (fun y => p.inPocket k y.2)
      (fun y => p.branch y.1) := by
    refine ⟨hpath.1, hpath.2.trans ?_⟩
    exact paired_eq_of_cum hk.1 hv.1 hone (cum_eq_one_of_readsWord hp_of hp_side hw0 hv)
  obtain ⟨h1, h2⟩ := uniformStage_of_pathOf hk.1 hone hpath'
  exact ⟨p, hp_of, hp_side, hp0, hp1, h1, h2, hR.1.2.1⟩

/-- The stage of the incoming curve in the pocket is a generated proper simple half-chord with
infinite life. -/
theorem ae_pocketStage_good {k d : ℝ} (hk : flowing k) (hd : 0 < d) {s : Side} {p : Pocket}
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {h : Ω → HField}
    (hQ : HasLawOn μ (fun ω => (pocketStage k (d / lam k - 2) s p (h ω), p.inPocket k (h ω)))
      (coupled k (Word.one s.opp 0 (d / lam k - 2)))) :
    ∀ᵐ ω ∂μ, (pocketStage k (d / lam k - 2) s p (h ω)).generated ∧
      Continuous (pocketStage k (d / lam k - 2) s p (h ω)).W ∧
      (pocketStage k (d / lam k - 2) s p (h ω)).W 0 = 0 ∧
      (pocketStage k (d / lam k - 2) s p (h ω)).life = ⊤ := by
  have hb : -2 < d / lam k - 2 := by linarith [div_pos hd (N4_3.lam_pos hk.1)]
  have h1 := ae_coupled_stage ⟨hk.1, hk.2.le⟩
    (N23_1.legal_one_of_side (s := s.opp) (x := 0) (Or.inl rfl) hb)
  rw [← hQ.2] at h1
  exact ae_of_ae_map hQ.1 h1

end IGBlueprint.Lib.N27_4

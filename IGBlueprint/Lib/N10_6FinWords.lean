import IGBlueprint.Lib.N10_6FinRst
import IGBlueprint.Lib.N10_6FinTv
import InteractingSLE.WangWu.SideValues

/-!
# Node 10.6, part D: the word at an alive cut

* `ae_st`: almost surely the force points of a stage are the images of the marks before the
  lifetime;
* `wd_weights`, `wd_ordered`, `wd_left`, `wd_right`: the word of these images has the weights of
  `w` and marks within `b` of the images of `±b`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N10_6Fin

open IGBlueprint InteractingSLE.MartChar.RealFlow IGBlueprint.Lib.StrongMarkov
  IGBlueprint.Lib.StageMarkov IGBlueprint.Lib.N4_6PrefixStop

theorem continuous_stSt (w : Word) {a : Stage} (ha : a ∈ ContStage) :
    Continuous fun t => stSt w t a := by
  refine Continuous.prodMk (continuous_pi fun i => ?_) (continuous_pi fun j => ?_)
  · exact (ha.2 .left i.val).sub ha.1
  · exact (ha.2 .right j.val).sub ha.1

theorem continuous_sI1 (w : Word) (b : ℝ) (a : Stage) : Continuous fun t => (sI w b t a).1 := by
  have h1 : Continuous fun t : ℝ≥0 => Wr a t := (continuous_Wr a).comp NNReal.continuous_coe
  refine Continuous.prodMk (continuous_pi fun i => ?_) (continuous_pi fun j => ?_)
  · exact (((continuousOn_rightImg (continuous_Wr a).neg _).comp_continuous
      NNReal.continuous_coe fun t => t.coe_nonneg).neg).sub h1
  · exact ((continuousOn_rightImg (continuous_Wr a) _).comp_continuous
      NNReal.continuous_coe fun t => t.coe_nonneg).sub h1

theorem dense_rat : DenseRange fun q : ℚ => (q : ℝ).toNNReal := by
  have h1 : DenseRange Real.toNNReal :=
    Function.Surjective.denseRange fun t => ⟨(t : ℝ), Real.toNNReal_coe⟩
  have h2 : DenseRange ((↑) : ℚ → ℝ) := Rat.denseRange_cast
  exact h1.comp h2 continuous_real_toNNReal

/-- **The force points are the images of the marks** before the lifetime. -/
theorem ae_st {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) (b : ℝ) :
    ∀ᵐ a ∂stageLaw k w, ∀ t : ℝ≥0, (t : ℝ≥0∞) < a.life → stSt w t a = (sI w b t a).1 := by
  have hGd := ae_Gd hk hw
  have hrat : ∀ᵐ a ∂stageLaw k w, ∀ q : ℚ, (((q : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) < a.life →
      cSt w (fun _ => (q : ℝ).toNNReal) a = (sI w b (q : ℝ).toNNReal a).1 := by
    obtain ⟨e, X, ⟨hXm, ⟨F, B, hE⟩, hfrz⟩, -, hlaw⟩ : IsStageLaw k w (stageLaw k w) :=
      Classical.epsilon_spec (StageLaw.exists_isStageLaw hk hw)
    rw [ae_all_iff]
    intro q
    set t := (q : ℝ).toNNReal
    have hm : MeasurableSet {a : Stage | (t : ℝ≥0∞) < a.life →
        cSt w (fun _ => t) a = (sI w b t a).1} := by
      refine (measurableSet_lt measurable_const PathMeasurable.measurable_life).imp ?_
      exact measurableSet_eq_fun (measurable_cSt w measurable_const)
        (measurable_fst.comp (measurable_sI_at w b measurable_const))
    rw [← hlaw]
    refine (ae_map_iff hXm.aemeasurable hm).2 ?_
    filter_upwards [hfrz, hE.2.2.2.2.2] with ω hf hp ht
    have hc : X ω ∈ ContStage := ⟨hf.1.1, hf.1.2.1⟩
    rw [cSt_eq w _ hc]
    have hWe : Wr (X ω) = InteractingSLE.Ito.rpath (X ω).W := Wr_eq hc
    have hWt : Wr (X ω) t = (X ω).W t := by
      rw [hWe]; show (X ω).W (t : ℝ).toNNReal = _; rw [Real.toNNReal_coe]
    refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
    · have h := InteractingSLE.WangWu.vL_eq_neg_rightImg hp hc.1 ht i
      show (X ω).toDrive.left w i t - (X ω).W t = -rightImg _ _ _ - Wr (X ω) t
      rw [hWt, hWe]
      exact congrArg (· - (X ω).W t) h
    · have h := InteractingSLE.WangWu.vR_eq_rightImg hp hc.1 ht j
      show (X ω).toDrive.right w j t - (X ω).W t = rightImg _ _ _ - Wr (X ω) t
      rw [hWt, hWe]
      exact congrArg (· - (X ω).W t) h
  filter_upwards [hGd, hrat] with a ha hq t ht
  have hc := Gd.cont ha
  have hcl : IsClosed {t : ℝ≥0 | stSt w t a = (sI w b t a).1} :=
    isClosed_eq (continuous_stSt w hc) (continuous_sI1 w b a)
  have hU : IsOpen {t : ℝ≥0 | (t : ℝ≥0∞) < a.life} :=
    isOpen_lt ENNReal.continuous_coe continuous_const
  have h1 := dense_rat.open_subset_closure_inter hU ht
  refine closure_minimal ?_ hcl h1
  rintro _ ⟨hx, q, rfl⟩
  have := hq q hx
  rwa [cSt_eq w _ hc] at this

/-! ### The word of the images -/

variable {w : Word} {b : ℝ} {l r : List ℝ}

theorem wd_weights (hw : w.hasWeights l r) (s : St w.left.length w.right.length) :
    (wd w s).hasWeights l r := by
  have key : ∀ (L : Marks) (f : Fin L.length → ℝ),
      (List.ofFn fun i => (f i, (L.get i).2)).map Prod.snd = L.map Prod.snd := by
    intro L f
    refine List.ext_getElem (by simp) fun n h1 h2 => by simp
  exact ⟨(key w.left s.1).trans hw.1, (key w.right s.2).trans hw.2⟩

theorem mem_wd_left {s : St w.left.length w.right.length} {m : ℝ × ℝ} (hm : m ∈ (wd w s).left) :
    ∃ i, m.1 = s.1 i := by
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hm
  exact ⟨i, rfl⟩

theorem mem_wd_right {s : St w.left.length w.right.length} {m : ℝ × ℝ}
    (hm : m ∈ (wd w s).right) : ∃ j, m.1 = s.2 j := by
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hm
  exact ⟨i, rfl⟩

theorem xL_mem (hw : w.ordered) (hb : ∀ x ∈ w.marks, |x| ≤ b) (i : Fin w.left.length) :
    0 ≤ -w.xL i ∧ -w.xL i ≤ b := by
  have h1 : w.xL i ≤ 0 := hw.2.1 i
  have h2 := hb (w.xL i) (Or.inr (Or.inl ⟨i, rfl⟩))
  rw [abs_of_nonpos h1] at h2
  exact ⟨by linarith, h2⟩

theorem xR_mem (hw : w.ordered) (hb : ∀ x ∈ w.marks, |x| ≤ b) (j : Fin w.right.length) :
    0 ≤ w.xR j ∧ w.xR j ≤ b := by
  have h1 : 0 ≤ w.xR j := hw.2.2.2 j
  have h2 := hb (w.xR j) (Or.inr (Or.inr ⟨j, rfl⟩))
  rw [abs_of_nonneg h1] at h2
  exact ⟨h1, h2⟩

theorem sI_ordered (hw : w.ordered) (b : ℝ) (t : ℝ≥0) (a : Stage) :
    InteractingSLE.IsOrderedForceWord (sI w b t a).1.1 (sI w b t a).1.2 := by
  have hW := continuous_Wr a
  refine ⟨fun i j hij => ?_, fun i => ?_, fun i j hij => ?_, fun j => ?_⟩
  · have h := rightImg_mono_index hW.neg t.coe_nonneg (neg_le_neg (hw.1 hij))
    show -rightImg (fun s => -Wr a s) _ t - Wr a t ≤ -rightImg (fun s => -Wr a s) _ t - Wr a t
    exact sub_le_sub_right (neg_le_neg h) _
  · have h : -Wr a t ≤ rightImg (fun s => -Wr a s) (-w.xL i) t := le_rightImg hW.neg _ t.coe_nonneg
    show -rightImg (fun s => -Wr a s) _ t - Wr a t ≤ 0
    linarith
  · exact sub_le_sub_right (rightImg_mono_index hW t.coe_nonneg (hw.2.2.1 hij)) _
  · exact sub_nonneg.2 (le_rightImg hW _ t.coe_nonneg)

theorem wd_ordered {s : St w.left.length w.right.length}
    (h : InteractingSLE.IsOrderedForceWord s.1 s.2) : (wd w s).ordered := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  unfold Word.ordered InteractingSLE.IsOrderedForceWord
  refine ⟨fun i j hij => ?_, fun i => ?_, fun i j hij => ?_, fun i => ?_⟩
  · rw [xL_wd, xL_wd]; exact h1 (show Fin.cast _ i ≤ Fin.cast _ j from hij)
  · rw [xL_wd]; exact h2 _
  · rw [xR_wd, xR_wd]; exact h3 (show Fin.cast _ i ≤ Fin.cast _ j from hij)
  · rw [xR_wd]; exact h4 _

/-- Two images of points at distance at most `b` stay at distance at most `b`. -/
theorem img_close {W : ℝ → ℝ} (hW : Continuous W) (h0 : W 0 = 0) {x : ℝ} (hx : 0 ≤ x)
    (hxb : x ≤ b) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ rightImg W b t - rightImg W x t ∧ rightImg W b t - rightImg W x t ≤ b := by
  refine ⟨sub_nonneg.2 (rightImg_mono_index hW ht hxb), ?_⟩
  have h := InteractingSLE.Restart.FCDet.rightImg_sub_anti hW hxb le_rfl ht
  rw [rightImg_zero hW h0 (hx.trans hxb), rightImg_zero hW h0 hx] at h
  linarith

theorem wd_left {a : Stage} (ha : a ∈ Gd) (hw : w.ordered) (hb : ∀ x ∈ w.marks, |x| ≤ b)
    (t : ℝ≥0) : ∀ m ∈ (wd w (sI w b t a).1).left, |m.1 + (sI w b t a).2.1| ≤ b := by
  intro m hm
  obtain ⟨i, hi⟩ := mem_wd_left hm
  have h0 : Wr a 0 = 0 := by rw [Wr_eq (Gd.cont ha)]; exact zeroRD (Gd.gst ha)
  obtain ⟨h1, h2⟩ := img_close (W := fun s => -Wr a s) (continuous_Wr a).neg (by simp [h0])
    (xL_mem hw hb i).1 (xL_mem hw hb i).2 t.coe_nonneg
  rw [hi]
  show |-rightImg (fun s => -Wr a s) (-w.xL i) t - Wr a t +
    (rightImg (fun s => -Wr a s) b t + Wr a t)| ≤ b
  rw [abs_le]
  constructor <;> linarith

theorem wd_right {a : Stage} (ha : a ∈ Gd) (hw : w.ordered) (hb : ∀ x ∈ w.marks, |x| ≤ b)
    (t : ℝ≥0) : ∀ m ∈ (wd w (sI w b t a).1).right, |m.1 - (sI w b t a).2.2| ≤ b := by
  intro m hm
  obtain ⟨j, hj⟩ := mem_wd_right hm
  have h0 : Wr a 0 = 0 := by rw [Wr_eq (Gd.cont ha)]; exact zeroRD (Gd.gst ha)
  obtain ⟨h1, h2⟩ := img_close (continuous_Wr a) h0 (xR_mem hw hb j).1 (xR_mem hw hb j).2
    t.coe_nonneg
  rw [hj]
  show |rightImg (Wr a) (w.xR j) t - Wr a t - (rightImg (Wr a) b t - Wr a t)| ≤ b
  rw [abs_le]
  constructor <;> linarith

theorem reword_eq_wd (w : Word) (t : ℝ≥0) (a : Stage) : a.reword w t = wd w (stSt w t a) := rfl

end IGBlueprint.Lib.N10_6Fin

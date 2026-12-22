import IGBlueprint.Lib.N8_4FinDie

/-!
# Node 8.4: the word with two marks

`die`: the first piece of the word with bottom weight `-2 - β` and weight `2 β` at `1` lands beyond `1`,
when `β < 0`. `tw_dil`: these words are exchanged by the dilations.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N8_4Fin

open IGBlueprint IGBlueprint.Lib.N8_1Fin
open IGBlueprint.Lib.N7_3Fin (Fit Facts)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

variable {k : ℝ} {s : Side} {β : ℝ}

/-- The word with two marks on the side of the pass. -/
def tw (k : ℝ) (s : Side) (β a : ℝ) : Word := passWord k s ((⟨β, []⟩ : Wall).changeBottom a)

theorem tw_valid (β : ℝ) {a : ℝ} (ha : 0 < a) : ((⟨β, []⟩ : Wall).changeBottom a).valid :=
  cb_valid ((N7_3Fin.valid_iff _).2 ⟨List.Pairwise.nil, by simp⟩) ha (by simp)

theorem tw_ready (hk : ordinary k) (s : Side) (hβ : β < 0) {a : ℝ} (ha : 0 < a) : (tw k s β a).ready :=
  (pw_ready hk s (tw_valid β ha)).2 (by show 0 < -β; linarith)

theorem tw_cum (s : Side) {a : ℝ} (ha : 0 < a) {r : ℝ} (hr : 0 ≤ r) :
    (r < a → (tw k s β a).cum s r = -2 - β) ∧ (a ≤ r → (tw k s β a).cum s r = -2 + β) ∧
      (tw k s β a).cum s.opp r = avoid k := by
  obtain ⟨h1, h2⟩ := pw_cum (k := k) s (tw_valid β ha) hr
  obtain ⟨h3, h4⟩ := cb_val (u := (⟨β, []⟩ : Wall)) (a := a) (by simp) r
  refine ⟨fun h => ?_, fun h => ?_, h2⟩
  · unfold tw
    rw [h1, h3 h]
    ring
  · unfold tw
    rw [h1, h4 h, N7_3Fin.val_eq]
    simp

theorem tw_side (k : ℝ) (s : Side) (β : ℝ) {a : ℝ} (ha : 0 < a) :
    (tw k s β a).atSide s = [(0, -2 + -β), (s.sign * a, 2 * β)] ∧
      (tw k s β a).atSide s.opp = [(0, avoid k)] := by
  obtain ⟨h1, h2⟩ := pw_side (k := k) s (tw_valid β ha)
  exact ⟨h1, h2⟩

/-- **The first piece dies**, on the right. -/
theorem die_right (hk : ordinary k) (hβ : β < 0) :
    ∀ᵐ c ∂chordal k (tw k .right β 1), c.finish ≠ pole := by
  set w := tw k .right β 1 with hwdef
  have hw : w.ready := tw_ready hk .right hβ one_pos
  obtain ⟨e1, e2⟩ := tw_side k .right β one_pos
  have e1' : w.right = [(0, -2 + -β), (1 * 1, 2 * β)] := e1
  have e2' : w.left = [(0, avoid k)] := e2
  have hk1 := hk.1
  have htr : w.total .right < avoid k := by
    have : w.total .right = -2 + β := by
      show (∑ i : Fin w.right.length, (w.right.get i).2) = _
      rw [e1']
      simp [Fin.sum_univ_succ]
      ring
    rw [this]
    unfold avoid
    linarith
  have htl : -2 < w.total .left := by
    have : w.total .left = avoid k := by
      show (∑ i : Fin w.left.length, (w.left.get i).2) = _
      rw [e2']
      simp
    rw [this]
    unfold avoid
    linarith
  have hx1 : IsGreatest (w.sites .right) 1 := by
    have h : ∀ x, x ∈ w.sites .right ↔ x = 0 ∨ x = 1 := fun x => by
      show (∃ b, (x, b) ∈ w.right) ↔ _
      rw [e1']
      constructor
      · rintro ⟨b, hb⟩
        simp only [mul_one, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hb
        exact hb.imp And.left And.left
      · rintro (rfl | rfl)
        · exact ⟨-2 + -β, by simp⟩
        · exact ⟨2 * β, by simp⟩
    exact ⟨(h 1).2 (.inr rfl), fun x hx => by rcases (h x).1 hx with rfl | rfl <;> norm_num⟩
  have h26 := IGBlueprint.n2_6 k w hk.1 hw htr htl 1 hx1
  obtain ⟨e, X, h, ⟨hXm, ⟨F, B, hSC⟩, hfg⟩, -, -⟩ : IsCoupledLaw k w (coupled k w) :=
    Classical.epsilon_spec (n2_3.1 k hk.1 w hw.1).1.exists
  have hR : Runs k w e.law X := ⟨hXm, ⟨F, B, hSC.1, hSC.2.1.1⟩, hfg⟩
  have hlaw : e.law.map X = stageLaw k w :=
    (N2_3.isStageLaw_unique hk.1 hw.1 (N2_6.isStageLaw_stageLaw hk.1 hw.1)
      ⟨e, X, hR, hXm.aemeasurable, rfl⟩).symm
  have h28 := IGBlueprint.n2_8 k w hk hw
  rw [← hlaw] at h28 h26
  have key : ∀ᵐ a ∂stageLaw k w, a.life ≠ ⊤ := by
    rw [← hlaw]
    have hm : MeasurableSet {a : Stage | a.life ≠ ⊤} :=
      (N2_5.measurable_stage_obs.2.2 (measurableSet_singleton ⊤)).compl
    rw [ae_map_iff hXm.aemeasurable hm]
    filter_upwards [ae_of_ae_map hXm.aemeasurable h28, ae_of_ae_map hXm.aemeasurable h26,
      hSC.2.1.1.2.2.2.2, hfg] with ω h1 h2 hp hg
    rcases h2 with h2 | ⟨t, ht⟩ | h2
    · norm_num at h2
    · intro hl
      have h4 := h1.2.2 .right 1 (by simp [Side.ray, Side.sign]) t ht
      have h5 := N5_2Fin.legal_record hw.1 hg.2 hp (by rw [hl]; exact ENNReal.coe_lt_top) h4.1
      rw [abs_one] at h4
      rw [(tw_cum (k := k) (β := β) .right one_pos (abs_nonneg _)).2.1 h4.2] at h5
      linarith
    · exact h2.1.ne
  obtain ⟨g1, g2, g3, -⟩ := rdr_spec hk hw
  rw [← g2] at key
  filter_upwards [g3, ae_of_ae_map g1.aemeasurable key,
    ae_of_ae_map (f := rdr k w) (μ := chordal k w) g1.aemeasurable (by
      rw [g2]
      exact N8_1Fin.aeFit hk .right w hw fun r hr =>
        (tw_cum (k := k) (β := β) .right one_pos hr).2.2.ge)] with c h1 h2 h3
  rw [← h1.1]
  obtain ⟨xa, Sa, -, -⟩ := h3.stop_at (lt_top_iff_ne_top.2 h2)
  rw [Sa.fin]
  exact OnePoint.coe_ne_infty _

theorem tw_ext {w v : Word} (s : Side) (h1 : w.atSide s = v.atSide s) (h2 : w.atSide s.opp = v.atSide s.opp) :
    w = v := by
  obtain ⟨l, r⟩ := w
  obtain ⟨l', r'⟩ := v
  cases s
  · exact congrArg₂ Word.mk h1 h2
  · exact congrArg₂ Word.mk h2 h1

/-- **The first piece dies.** -/
theorem die (hk : ordinary k) (s : Side) (hβ : β < 0) :
    ∀ᵐ c ∂chordal k (tw k s β 1), c.finish ≠ pole := by
  cases s with
  | right => exact die_right hk hβ
  | left =>
    have e : tw k .left β 1 = (tw k .right β 1).swap := by
      obtain ⟨e1, e2⟩ := tw_side k .right β one_pos
      obtain ⟨e3, e4⟩ := tw_side k .left β one_pos
      refine tw_ext .left ?_ ?_
      · rw [e3]
        show _ = (tw k .right β 1).swap.left
        unfold Word.swap
        rw [show (tw k .right β 1).right = _ from e1]
        simp [Side.sign]
      · rw [e4]
        show _ = (tw k .right β 1).swap.right
        unfold Word.swap
        rw [show (tw k .right β 1).left = _ from e2]
        simp
    rw [e, N15_3.chordal_swap hk.1 (tw_ready hk .right hβ one_pos).1]
    show ∀ᵐ c ∂(chordal k (tw k .right β 1)).map mirE, _
    rw [mirE.measurableEmbedding.ae_map_iff]
    filter_upwards [die_right hk hβ] with c hc h
    refine hc ?_
    have h1 : (mir c).finish = mirror c.finish := N15_3.finish_cmap c
    have h2 : mirror c.finish = pole := h1.symm.trans h
    rw [← N1_1.mirror_mirror c.finish, h2]
    rfl

/-- The words with two marks are exchanged by dilations. -/
theorem tw_dil (hk : ordinary k) (s : Side) (hβ : β < 0) {d : ℝ} (hd : 0 < d) :
    chordal k (tw k s β d) = (chordal k (tw k s β 1)).map fun c => c.map (dilation d) := by
  set d' : ℝ≥0 := ⟨d, hd.le⟩ with hd'
  have hd0 : 0 < d' := hd
  have hd2 : (d' ^ 2)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero 2 hd0.ne')
  have h := N61_1.chordal_wdil hk.1 (tw_ready hk s hβ one_pos).1 hd2
  have e : (√(((d' ^ 2)⁻¹ : ℝ≥0) : ℝ))⁻¹ = d := by
    rw [NNReal.coe_inv, NNReal.coe_pow, Real.sqrt_inv, Real.sqrt_sq d'.coe_nonneg, inv_inv]
    rfl
  rw [e] at h
  rw [← h]
  congr 1
  obtain ⟨e1, e2⟩ := tw_side k s β one_pos
  obtain ⟨e3, e4⟩ := tw_side k s β hd
  have e5 : ∀ (w : Word) (σ : Side), (N61_1.wdil d w).atSide σ = (w.atSide σ).map fun p => (d * p.1, p.2) :=
    fun w σ => by cases σ <;> rfl
  refine tw_ext s ?_ ?_
  · rw [e3, e5, e1]
    simp [mul_comm]
  · rw [e4, e5, e2]
    simp

end IGBlueprint.Lib.N8_4Fin

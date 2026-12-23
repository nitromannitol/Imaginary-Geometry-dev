import IGBlueprint.Lib.N16_1FinNear

/-!
# Node 16.1: a chord with a small weight has a fold

* `noFold_off`: a chord without a fold gives a chord with a far right weight without a fold;
* `noFold_ret`: the same for the weight `0` and the weight `K-6-b` at every point `x > 0`;
* `noFold_near`: and back to the adjacent chord with the critical total weight;
* **`fold_pos`**: for `b < crit K` the chord with the weights `b` and `a` has a fold with positive probability.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N16_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.StrongMarkov IGBlueprint.Lib.N15_4Fin

attribute [-instance] curveTopology

local notation "I" => unitInterval

theorem off_halfChord {K b ℓ a : ℝ} (hK : 0 < K) (hb : -2 < b) (ha : -2 < a) (hℓ : 0 < ℓ) :
    ∀ᵐ d ∂chordal K (offWord b ℓ a), halfChord d := by
  have hw := legal_off hb ha hℓ
  obtain ⟨Ω, mΩ, P, X, η, S⟩ := N5_4Fin.exists_sample hK hw.1
  obtain ⟨γ, hγ, hγP, hγae⟩ := sample_path hK hw S
  rw [hγP]
  refine (ae_map_iff hγ.aemeasurable measurableSet_halfChord).2 ?_
  filter_upwards [hγae] with ω h
  rw [h.2]
  exact h.1.halfChord

/-- **To the far weight.** -/
theorem noFold_off {K b a : ℝ} (hK : narrow K) (hb : -2 < b) (hb' : b < crit K) (ha : -2 < a)
    (h : ∀ᵐ c ∂adjLaw K b a, ¬ Fold 0 c) :
    ∃ ℓ > 0, ∀ᵐ d ∂chordal K (offWord b ℓ a), ¬ Fold 0 d := by
  have hK0 : 0 < K := by linarith [hK.1]
  have := N3_2.prob_adj hK0 b a
  have hvis : ∀ᵐ c ∂adjLaw K b a, realPt (-1) ∈ c.trace := by
    filter_upwards [ae_visit hK hb hb' ha] with c h
    exact h _ (by norm_num)
  have h1 := rst_ae hK0 hb ha one_pos hvis (p := fun z => ¬ Fold 0 z.2) (by
    filter_upwards [hvis, h, ae_halfChord hK0 hb ha] with c h1 h2 h3 hf
    obtain ⟨-, -, h4⟩ := tail_run h3 h1
    have hτ := ft_mem {realPt (-1)} c
    rw [h4] at hf
    obtain ⟨s, hs, t, ht, hst, hR⟩ := fold_part hτ mem_I1 hτ.2 hf
    exact h2 ⟨s, ⟨hτ.1.trans hs.1, hs.2⟩, t, ⟨hτ.1.trans ht.1, ht.2⟩, hst, hR⟩)
  obtain ⟨c, s, t, ⟨hF, hseg, -⟩, hd⟩ := h1.exists
  refine ⟨ell s t, hF.ell_pos, ?_⟩
  filter_upwards [hd, off_halfChord hK0 hb ha hF.ell_pos] with d h2 h3 hf
  obtain ⟨U, -, hc⟩ := segChart_chord hF.good hF.pos
  refine h2 (fold_map (q := 0) h3.2.2 (by rw [← hseg]; exact hc.1.2) (fun y z hy hyz => ?_) hf)
  obtain ⟨Y, Y', h4, h5, h6, h7⟩ := hF.left_mono (neg_lt_neg hyz) (neg_neg_of_pos hy)
  rw [← hseg, h6, h7]
  exact ⟨Y', Y, one_pos.trans h4, h5, rfl⟩

theorem mob_neg {x z : ℝ} (hx : 0 < x) (hz : 0 < z) {w : Sph} (h : mob x⁻¹ w = realPt (-z)) :
    w = realPt (-(z * x / (x + z))) := by
  apply (mob_mob x⁻¹).bij.1
  have h1 : 1 + x⁻¹ * -(z * x / (x + z)) = x / (x + z) := by field_simp; ring
  have h2 : 0 < x / (x + z) := by positivity
  rw [h, mob_real (by rw [h1]; exact h2.ne'), h1]
  congr 1
  field_simp

/-- **The read back chord.** -/
theorem noFold_ret {K b x : ℝ} (hK : narrow K) (hb : -2 < b) (hb' : b < crit K) (hx : 0 < x)
    (h : ∀ᵐ c ∂adjLaw K b 0, ¬ Fold 0 c) : ∀ᵐ d ∂chordal K (offWord b x (K - 6 - b)), ¬ Fold 0 d := by
  have hmth : Measurable fun c : Curve => (c.through {realPt (-x)}).map (mob x⁻¹) :=
    (N61_1.measurable_cmap (continuous_mob _)).comp (N37_3.measurable_through isClosed_singleton)
  rw [← off_law hK hb hb' hx]
  refine (ae_map_iff hmth.aemeasurable (measurableSet_fold 0).compl).2 ?_
  filter_upwards [h] with c h1 hf
  have hτ := ft_mem {realPt (-x)} c
  set e := c.through {realPt (-x)} with he
  have hF : ContinuousOn (mob x⁻¹ ∘ e.run) I :=
    (continuous_mob _).comp_continuousOn (N1_2.continuousOn_run e)
  obtain ⟨s, hs, t, ht, hst, y, z, hy, hyz, hR⟩ := ord_of_ofFun hF hf
  have e1 := mob_neg hx (hy.trans hyz) (congrArg Prod.fst hR)
  have e2 := mob_neg hx hy (congrArg Prod.snd hR)
  have h2 : Fold 0 e := by
    refine ⟨s, hs, t, ht, hst, y * x / (x + y), z * x / (x + z), by positivity, ?_, by rw [e1, e2]⟩
    rw [div_lt_div_iff₀ (by positivity) (by linarith)]
    nlinarith [mul_pos hx hx]
  obtain ⟨s, hs, t, ht, hst, hR⟩ := fold_part mem_I0 hτ hτ.1 h2
  exact h1 ⟨s, ⟨hs.1, hs.2.trans hτ.2⟩, t, ⟨ht.1, ht.2.trans hτ.2⟩, hst, hR⟩

/-- **Back to the adjacent chord.** -/
theorem noFold_near {K b a : ℝ} (hK : narrow K) (hb : -2 < b) (hb' : b < crit K) (ha : -2 < a)
    (h : ∀ ℓ > 0, ∀ᵐ d ∂chordal K (offWord b ℓ a), ¬ Fold 0 d) : ∀ᵐ c ∂adjLaw K b a, ¬ Fold 0 c := by
  have hK0 : 0 < K := by linarith [hK.1]
  have hv := ae_visit hK hb hb' ha
  have key : ∀ n : ℕ, ∀ᵐ c ∂adjLaw K b a, ¬ Fold (1 / ((n : ℝ) + 1)) c := by
    intro n
    set q : ℝ := 1 / ((n : ℝ) + 1) with hq
    have hq0 : 0 < q := by positivity
    have hvis : ∀ᵐ c ∂adjLaw K b a, realPt (-q) ∈ c.trace := by
      filter_upwards [hv] with c h
      exact h _ (by linarith)
    have h1 := rst_of hK0 hb ha hq0 hvis (E := {z | ¬ Fold q z.2})
      (measurable_snd (measurableSet_fold q)).compl (fun s t hF => by
        filter_upwards [h _ hF.ell_pos, off_halfChord hK0 hb ha hF.ell_pos] with d h2 h3 hf
        obtain ⟨U, -, hc⟩ := segChart_chord hF.good hF.pos
        have hFc : ContinuousOn (segChart (s.segment t) ∘ d.run) I :=
          hc.1.2.comp (N1_2.continuousOn_run d) fun r hr => run_closed h3 hr
        obtain ⟨r, hr, r', hr', hrr, y, z, hy, hyz, hR⟩ := ord_of_ofFun hFc hf
        have e1 : segChart (s.segment t) (d.run r) = realPt (-z) := congrArg Prod.fst hR
        have e2 : segChart (s.segment t) (d.run r') = realPt (-y) := congrArg Prod.snd hR
        obtain ⟨v, hv0, hv1⟩ := hF.left_inv (run_closed h3 hr) (hy.trans hyz) e1
        obtain ⟨v', hv0', hv1'⟩ := hF.left_inv (run_closed h3 hr') hy e2
        rw [hv1] at e1
        rw [hv1'] at e2
        refine h2 ⟨r, hr, r', hr', hrr, -v', -v, by linarith, ?_, by rw [hv1, hv1', neg_neg, neg_neg]⟩
        rcases lt_trichotomy v v' with h4 | h4 | h4
        · linarith
        · rw [h4, e2] at e1
          have := N15_5Fin.realPt_injective e1
          linarith
        · obtain ⟨Y, Y', -, h5, h6, h7⟩ := hF.left_mono h4 hv0
          rw [e2] at h6
          rw [e1] at h7
          have h8 := N15_5Fin.realPt_injective h6
          have h9 := N15_5Fin.realPt_injective h7
          linarith)
    filter_upwards [h1, hvis, ae_halfChord hK0 hb ha, ae_nice hK0 (N3_2.ordered_adj b a)] with c h2 h3 h4 h5 hf
    obtain ⟨a', ha', rfl⟩ := h5 h4.2.1
    obtain ⟨s, hs, t, ht, hst, y, z, hy, hyz, hR⟩ := id hf
    have e1 : a'.path.run s = realPt (-z) := congrArg Prod.fst hR
    obtain ⟨r, hr, hrs, hrq⟩ := ha'.order (Or.inl ⟨neg_lt_neg (hy.trans hyz), neg_neg_of_pos hq0⟩) hs e1 h3
    have h6 := (firstTime_le hr hrq).trans hrs
    obtain ⟨-, -, h7⟩ := tail_run h4 h3
    refine h2 ?_
    show Fold q ((stopAt q).tail a'.path)
    rw [h7]
    exact fold_part_of (ft_mem _ _) mem_I1 ⟨h6, hs.2⟩ ⟨h6.trans hst, ht.2⟩ hst ⟨y, z, hy, hyz, hR⟩
  filter_upwards [ae_all_iff.2 key] with c h1 hf
  obtain ⟨s, hs, t, ht, hst, y, z, hy, hyz, hR⟩ := hf
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hy
  exact h1 n ⟨s, hs, t, ht, hst, y, z, hn, hyz, hR⟩

/-- **A small weight gives a fold.** -/
theorem fold_pos {K b a : ℝ} (hK : narrow K) (hb : -2 < b) (hb' : b < crit K) (ha : -2 < a) :
    ¬ ∀ᵐ c ∂adjLaw K b a, ¬ Fold 0 c := by
  intro h
  have hc : crit K = K / 2 - 4 := rfl
  obtain ⟨ℓ, hℓ, h1⟩ := noFold_off hK hb hb' ha h
  have h2 := noFold_drop (by linarith [hK.1]) hb ha hℓ h1
  exact fold_crit hK hb hb' (noFold_near hK hb hb' (by linarith [hK.1]) fun x hx => noFold_ret hK hb hb' hx h2)

/-- **The left case.** -/
theorem reverse_left {K b a : ℝ} (hK : narrow K) (hb : -2 < b) (hb' : b < crit K) (ha : -2 < a) {w : Word}
    (hw : w.ordered) : reverseLaw (adjLaw K b a) ≠ chordal K w := fun h =>
  fold_pos hK hb hb' ha (noFold_of_reverse hK hb hb' ha hw h)

end IGBlueprint.Lib.N16_1Fin

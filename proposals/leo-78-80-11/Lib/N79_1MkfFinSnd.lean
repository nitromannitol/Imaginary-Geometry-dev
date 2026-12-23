import IGBlueprint.Lib.N79_1MkfFin
import IGBlueprint.Lib.N79_1FedSndWin

/-!
# Node 79.1: the contacts of the second line, without `MarkFree`

`markFree_of_total`: the clause of `MarkFree` for total weight at least `avoid q`. `second_heights`: a contact of the second line is at a height between `I.driver` and `I.driver + 2π`, or the
line was before at the point one turn above or below. So all fresh contacts are in this window (`second_fresh_window`). If `avoid p.q ≤ p.ρ`, all contacts
are fresh and in the window (`second_fresh_of_total`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Mkf

open IGBlueprint IGBlueprint.QLines IGBlueprint.Lib.N79_1F IGBlueprint.Lib.N79_1FedSnd
open IGBlueprint.Lib.N79_1Fed (Fresh hgtA Rp edge_val base_re)
open IGBlueprint.Lib.N23_1 (radialCoverTip)
open IGBlueprint.Lib.N23_1Fin (AllGen)

/-- `MarkFree` with the condition on the total weight which its proof needs. -/
theorem markFree_of_total : ∀ q α β w v : ℝ, flowing q → -2 < α → -2 < β → avoid q ≤ α + 2 + β → w - v ∈ Ioo 0 (2 * π) →
    ∀ᵐ r ∂radial q 0 (forceWord w v α β), ∀ t : ℝ≥0, 0 < t → (radialCoverTip r.W t).im = 0 → (radialCoverTip r.W t).re ∈ Ioo (w - 2 * π) w :=
  fun _ _ _ _ _ hq hα hβ hc hx => window_of_total hq hα hβ hc (Ioo_subset_Icc_self hx)

variable {p : PairParameters} {I : AnnularCut} {x : ℝ} {r : Radial} {A : Curve}

/-- The line `A` was before the time `t` at the point one turn above or below. -/
def Back (A : Curve) (t : ℝ) : Prop :=
  ∃ t' ∈ Ico (0:ℝ) t, A.run t' = pt (value (A.run t) + (2 * π : ℝ) * Complex.I) ∨ A.run t' = pt (value (A.run t) - (2 * π : ℝ) * Complex.I)

theorem Back.not_fresh {t : ℝ} (h : Back A t) : ¬ Fresh A t := by
  obtain ⟨t', ht', e | e⟩ := h
  · intro hf
    refine hf t' ht' 1 ?_
    rw [e]; push_cast; ring_nf
  · intro hf
    refine hf t' ht' (-1) ?_
    rw [e]; push_cast; ring_nf

/-- **The heights of the contacts**, for one path. -/
theorem heights_of (hI : I.marked) (hs : I.separated) (ht : TipRead I) (hA : AllGen r.W) (hc : Continuous (radialCoverTip r.W))
    (he : ∀ t : ℝ≥0, Complex.exp (Complex.I * radialCoverTip r.W t) = radialTip r.W t) {P : Prop}
    (hm : ∀ t : ℝ≥0, 0 < t → (radialCoverTip r.W t).im = 0 → (radialCoverTip r.W t).re ∈ Ioo ((refRay I).w I.time - 2 * π) ((refRay I).w I.time) ∨
      (P ∧ ∃ s < t, radialCoverTip r.W t = radialCoverTip r.W s + 2 * π ∨ radialCoverTip r.W t = radialCoverTip r.W s - 2 * π))
    (hl : RefLineAt I x r true A) {t : ℝ} (htt : t ∈ Ico (0:ℝ) 1) (hb : A.run t ∈ I.base) :
    hgtA A t ∈ Ioo I.driver (I.driver + 2 * π) ∨ (P ∧ Back A t) := by
  obtain ⟨α, -, hanti, hper, hd, -, -, ⟨-, -, -, -, hα⟩, -⟩ := ref_data hI ht
  have hst : A.run 0 = pt ((I.force : ℂ) * Complex.I) := hl.2.1
  rcases htt.1.eq_or_lt with h0 | h0
  · have h1 : I.force - I.driver ∈ Ioo 0 (2 * π) := hs
    have h2 : hgtA A t = I.force := by unfold hgtA; rw [← h0, hst]; simp [value]
    rw [h2]; exact Or.inl ⟨by linarith [h1.1], by linarith [h1.2]⟩
  obtain ⟨τ, Pt, hP⟩ := hl.path
  obtain ⟨φ, hφ⟩ := hP.clock
  have hmt : t ∈ unitInterval := ⟨htt.1, htt.2.le⟩
  have h1 := hφ ⟨t, hmt⟩
  set u : ℝ≥0 := (φ ⟨t, hmt⟩ : ℝ).toNNReal * τ with hu
  have huτ : u ≤ τ := (hP.mul_le (φ ⟨t, hmt⟩).2).2
  have hre : (Pt u).re = 0 := base_re (I := I) (h1 ▸ hb)
  have h2 := edge_val hA hc he hα hP huτ hre
  have hu0 : 0 < u := by
    rw [pos_iff_ne_zero]; intro e
    have h3 := hφ ⟨0, ⟨le_rfl, zero_le_one⟩⟩
    rw [IGBlueprint.Lib.N46_1.iso_zero, Real.toNNReal_zero, zero_mul] at h3
    rw [e, ← h3] at h1
    exact h0.ne' (hl.1 hmt ⟨le_rfl, zero_le_one⟩ h1)
  have h4 : hgtA A t = (Pt u).im := by unfold hgtA; rw [h1]; rfl
  refine (hm u hu0 (by rw [h2]; exact Complex.ofReal_im _)).imp (fun h3 => ?_) fun h3 => ⟨h3.1, ?_⟩
  · rw [h2, Complex.ofReal_re, ← hd, ← hper] at h3
    rw [h4]
    exact ⟨hanti.lt_iff_gt.1 h3.2, hanti.lt_iff_gt.1 h3.1⟩
  · obtain ⟨-, s, hsu, h3⟩ := h3
    have hsτ : s ≤ τ := hsu.le.trans huτ
    -- the earlier point is on the inner edge
    have hsim : (radialCoverTip r.W s).im = 0 := by
      have e := congrArg Complex.im h2
      rw [Complex.ofReal_im] at e
      rcases h3 with h3 | h3 <;> rw [h3] at e <;> simpa using e
    have hsre : (Pt s).re = 0 := by
      refine le_antisymm (not_lt.1 fun h5 => ?_) (hP.re s hsτ).1
      obtain ⟨a1, a2, -⟩ := hP.ins s hsτ h5
      obtain ⟨-, -, hlt, -⟩ := ref_strip hI ht
      have h6 : ‖stubMap I (Pt s)‖ < 1 := hlt _ a1
      rw [a2, N79_1Fed.tip_norm he, hsim, neg_zero, Real.exp_zero] at h6
      exact lt_irrefl _ h6
    have h5 := edge_val hA hc he hα hP hsτ hsre
    -- the time of the earlier point
    have hτ := hP.pos
    have hv : ((s / τ : ℝ≥0) : ℝ) ∈ unitInterval := ⟨NNReal.coe_nonneg _, by exact_mod_cast (div_le_one₀ hτ).2 hsτ⟩
    set t' : unitInterval := φ.symm ⟨_, hv⟩ with ht'
    have h6 : A.run t' = pt (Pt s) := by
      rw [hφ t', ht', φ.apply_symm_apply, Real.toNNReal_coe, div_mul_cancel₀ _ hτ.ne']
    have h7 : (t' : ℝ) < t := by
      have : t' < ⟨t, hmt⟩ := by
        rw [ht', φ.symm_apply_lt, ← Subtype.coe_lt_coe]
        have h8 : s / τ < (φ ⟨t, hmt⟩ : ℝ).toNNReal := by rw [div_lt_iff₀ hτ]; exact hsu
        have h9 := NNReal.coe_lt_coe.2 h8
        rwa [Real.coe_toNNReal _ (φ ⟨t, hmt⟩).2.1] at h9
      exact this
    have h8 : value (A.run t) = Pt u := by rw [h1]; rfl
    have h9 (z : ℂ) (hz : z.re = 0) : z = (z.im : ℂ) * Complex.I := Complex.ext (by simp [hz]) (by simp)
    refine ⟨t', ⟨t'.2.1, h7⟩, ?_⟩
    rw [h6, h8, h9 _ hre, h9 _ hsre]
    rcases h3 with h3 | h3 <;> rw [h2, h5] at h3
    · have e : α (Pt s).im = α ((Pt u).im + 2 * π) := by
        rw [hper]
        have : α (Pt u).im = α (Pt s).im + 2 * π := by exact_mod_cast h3
        linarith
      left
      rw [hanti.injective e]; push_cast; ring_nf
    · have e : α ((Pt s).im + 2 * π) = α (Pt u).im := by
        rw [hper]
        have : α (Pt u).im = α (Pt s).im - 2 * π := by exact_mod_cast h3
        linarith
      right
      rw [← hanti.injective e]; push_cast; ring_nf

/-- The heights of the contacts of the second line, in all cases at once. -/
theorem second_core (P : PairParameters → Prop) (hc : ∀ p : PairParameters, p.good → ∃ K, Case p.q p.right p.left K ∧ (K < π → P p)) :
    InRefsAt true fun p I _ _ A => ∀ t ∈ Ico (0:ℝ) 1, A.run t ∈ I.base → hgtA A t ∈ Ioo I.driver (I.driver + 2 * π) ∨ (P p ∧ Back A t) := by
  intro p I hp hI hs ht x hx L hL
  have h1 := (ref_force_mem hI ht).2 hs
  have hg : (refRay I).w I.time - refForce I ∈ Ioo 0 (2 * π) := ⟨by linarith [h1.2], by linarith [h1.1]⟩
  obtain ⟨hr, hl⟩ := weights_gt p hp
  obtain ⟨K, hK, hKP⟩ := hc p hp
  have key : ∀ᵐ y ∂L (refWordAt p I true), (AllGen y.1.W ∧ Continuous (radialCoverTip y.1.W) ∧ Function.Injective (radialCoverTip y.1.W) ∧
      (∀ t : ℝ≥0, Complex.exp (Complex.I * radialCoverTip y.1.W t) = radialTip y.1.W t) ∧ Tendsto (radialTip y.1.W) atTop (𝓝 0) ∧ y.1.W 0 = refForce I) ∧
      ∀ t : ℝ≥0, 0 < t → (radialCoverTip y.1.W t).im = 0 → (radialCoverTip y.1.W t).re ∈ Ioo ((refRay I).w I.time - 2 * π) ((refRay I).w I.time) ∨
        (K < π ∧ ∃ s < t, radialCoverTip y.1.W t = radialCoverTip y.1.W s + 2 * π ∨ radialCoverTip y.1.W t = radialCoverTip y.1.W s - 2 * π) := by
    refine ae_of_ae_map (f := Prod.fst) measurable_fst.aemeasurable (p := fun r : Radial => (AllGen r.W ∧ Continuous (radialCoverTip r.W) ∧
      Function.Injective (radialCoverTip r.W) ∧ (∀ t : ℝ≥0, Complex.exp (Complex.I * radialCoverTip r.W t) = radialTip r.W t) ∧
      Tendsto (radialTip r.W) atTop (𝓝 0) ∧ r.W 0 = refForce I) ∧
      ∀ t : ℝ≥0, 0 < t → (radialCoverTip r.W t).im = 0 → (radialCoverTip r.W t).re ∈ Ioo ((refRay I).w I.time - 2 * π) ((refRay I).w I.time) ∨
        (K < π ∧ ∃ s < t, radialCoverTip r.W t = radialCoverTip r.W s + 2 * π ∨ radialCoverTip r.W t = radialCoverTip r.W s - 2 * π)) ?_
    rw [(hL.2 _ (refWordAt_ordered p I hp hI hs ht true)).1.1, zero_div]
    exact (ae_forceWord hp.1 hr hl ⟨hg.1.le, hg.2.le⟩).and (contact_core hp.1 hr hl hK ⟨hg.1.le, hg.2.le⟩)
  filter_upwards [key] with y hy A hA _ _ t htt hb
  exact heights_of hI hs ht hy.1.1 hy.1.2.1 hy.1.2.2.2.1 (fun t h1 h2 => (hy.2 t h1 h2).imp_right fun h => ⟨hKP h.1, h.2⟩) hA htt hb

/-- **The heights of the contacts of the second line**: in one open turn, or one turn from an earlier point of the line. -/
theorem second_heights : InRefsAt true fun _ I _ _ A => ∀ t ∈ Ico (0:ℝ) 1, A.run t ∈ I.base →
    hgtA A t ∈ Ioo I.driver (I.driver + 2 * π) ∨ Back A t := by
  intro p I hp hI hs ht x hx L hL
  filter_upwards [second_core (fun _ => True) (fun _ _ => ⟨0, Or.inl rfl, fun _ => trivial⟩) p I hp hI hs ht x hx L hL] with y hy A hA h hh t htt hb
  exact (hy A hA h hh t htt hb).imp_right And.right

/-- **The fresh contacts of the second line are in one open turn.** -/
theorem second_fresh_window : InRefsAt true fun _ I _ _ A => ∀ t ∈ Ico (0:ℝ) 1, A.run t ∈ I.base → Fresh A t →
    hgtA A t ∈ Ioo I.driver (I.driver + 2 * π) := by
  intro p I hp hI hs ht x hx L hL
  filter_upwards [second_heights p I hp hI hs ht x hx L hL] with y hy A hA h hh t htt hb hf
  exact (hy A hA h hh t htt hb).resolve_right fun h' => h'.not_fresh hf

/-- **For `avoid p.q ≤ p.ρ` all contacts of the second line are fresh and in one open turn.** -/
theorem second_fresh_of_total : InRefsAt true fun p I _ _ A => avoid p.q ≤ p.ρ → ∀ t ∈ Ico (0:ℝ) 1, A.run t ∈ I.base →
    hgtA A t ∈ Ioo I.driver (I.driver + 2 * π) ∧ Fresh A t := by
  intro p I hp hI hs ht x hx L hL
  have hc : ∀ p : PairParameters, p.good → ∃ K, Case p.q p.right p.left K ∧ (K < π → ¬ avoid p.q ≤ p.ρ) := fun p _ => by
    by_cases h : avoid p.q ≤ p.ρ
    · exact ⟨4, Or.inr ⟨rfl, by unfold PairParameters.ρ at h; linarith⟩, fun h' => by linarith [Real.pi_lt_four]⟩
    · exact ⟨0, Or.inl rfl, fun _ => h⟩
  filter_upwards [second_core _ hc p I hp hI hs ht x hx L hL] with y hy A hA h hh hρ t htt hb
  have hw : ∀ t ∈ Ico (0:ℝ) 1, A.run t ∈ I.base → hgtA A t ∈ Ioo I.driver (I.driver + 2 * π) := fun t htt hb =>
    (hy A hA h hh t htt hb).resolve_right fun h' => h'.1 hρ
  exact ⟨hw t htt hb, fresh_of_window hA hw htt hb⟩

end IGBlueprint.Lib.N79_1Mkf

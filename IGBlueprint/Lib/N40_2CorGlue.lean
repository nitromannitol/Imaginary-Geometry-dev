import IGBlueprint.Lib.N40_2CorNice
import IGBlueprint.Lib.N21_1PairRawPrefix
import IGBlueprint.Lib.N21_1PairPrefixCongr
import IGBlueprint.Lib.N23_1AccessAtCut
import IGBlueprint.Lib.RadSewC

/-!
# Node 40.2, corrected form: gluing two nice drivers

`Nice.glue`: a nice driver which is followed to time `T` and then continued by a second nice driver which
starts at the same place, with the same gap, is nice.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_2Cor
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N23_1 RadSew IGBlueprint.Lib.N23_1Fin

/-- Follow `f` to time `T`, then `g`. -/
def splice (f g : Angle) (T : ℝ≥0) : Angle := fun t => if t < T then f t else g (t - T)

variable {f g W X W' X' W₁ X₁ W₂ X₂ : Angle} {T : ℝ≥0}

theorem splice_le (h : f T = g 0) {t : ℝ≥0} (ht : t ≤ T) : splice f g T t = f t := by
  unfold splice
  rcases ht.lt_or_eq with h1 | rfl
  · rw [ite_eq_left h1]
  · rw [ite_eq_right (lt_irrefl _), tsub_self, h]

theorem splice_ge {t : ℝ≥0} (ht : T ≤ t) : splice f g T t = g (t - T) := ite_eq_right (not_lt.2 ht)

theorem splice_add (u : ℝ≥0) : splice f g T (T + u) = g u := by
  rw [splice_ge le_self_add, add_tsub_cancel_left]

theorem continuous_splice (hf : Continuous f) (hg : Continuous g) (h : f T = g 0) :
    Continuous (splice f g T) := by
  have : splice f g T = fun t => if t ≤ T then f t else g (t - T) := by
    funext t
    split_ifs with h1
    · exact splice_le h h1
    · exact splice_ge (not_le.1 h1).le
  rw [this]
  refine Continuous.if_le hf (hg.comp (continuous_id.sub continuous_const)) continuous_id continuous_const ?_
  rintro t rfl
  simpa using h

theorem coverTip_congr {t : ℝ≥0} (h : EqOn W W' (Iic t)) : radialCoverTip W t = radialCoverTip W' t := by
  unfold radialCoverTip
  rw [N28_1Fin.radialCoverInv_congr (radialInv_eq_of_prefix h), h self_mem_Iic]

/-- The window rule reads the driver on the window and the gap at its start. -/
theorem windowRule_congr {r r' δ : ℝ≥0} (hW : ∀ u ≤ δ, W (r + u) = W' (r' + u)) (hX : X r = X' r')
    (h : WindowRule W X r δ) : WindowRule W' X' r' δ := by
  have hc : ∀ u ≤ δ, radialCoverTip (shiftW W r) u = radialCoverTip (shiftW W' r') u := fun u hu =>
    coverTip_congr fun v (hv : v ≤ u) => hW v (hv.trans hu)
  have h0 : W r = W' r' := by simpa using hW 0 zero_le
  refine ⟨h.1.congr fun u hu => hc u hu, fun u hu0 hu c hcu => ?_⟩
  rw [← h0, ← hX]
  exact h.2 u hu0 hu c (by rw [hc u hu, hcu])

theorem windowRule_mono {r δ δ' : ℝ≥0} (hd : δ' ≤ δ) (h : WindowRule W X r δ) : WindowRule W X r δ' :=
  ⟨h.1.mono (Iic_subset_Iic.2 hd), fun u hu0 hu => h.2 u hu0 (hu.trans hd)⟩

/-- Past and future of a driver are generated: so is the driver. -/
theorem gen_concat (hW : Continuous W) {R : ℝ≥0} (h1 : ∀ t ≤ R, diskGenerated W t)
    (h1c : ContinuousOn (radialTip W) (Icc 0 R)) (h2 : ∀ t, diskGenerated (shiftW W R) t)
    (h2c : Continuous (radialTip (shiftW W R))) :
    (∀ t, diskGenerated W t) ∧ Continuous (radialTip W) := by
  refine ⟨fun t => ?_, ?_⟩
  · rcases le_total t R with h | h
    · exact h1 t h
    · have := diskGenerated_add hW (h1 R le_rfl) (fun ρ (_ : ρ ≤ t - R) => h2 ρ)
      rwa [add_tsub_cancel_of_le h] at this
  · rw [continuous_iff_continuousAt]
    intro t
    have := continuousOn_tip_add hW (ρ := t + 1) (h1 R le_rfl) (fun ρ _ => h2 ρ) h1c h2c.continuousOn
    refine this.continuousAt (mem_of_superset (Iio_mem_nhds (lt_add_one t)) fun u hu => ⟨zero_le, ?_⟩)
    exact (le_of_lt hu).trans le_add_self

theorem allGen_splice (h₁ : AllGen W₁) (h₂ : AllGen W₂) (hw : W₁ T = W₂ 0) : AllGen (splice W₁ W₂ T) := by
  have hc := continuous_splice h₁.cont h₂.cont hw
  have key (s : ℝ≥0) : (∀ t, diskGenerated (shiftW (splice W₁ W₂ T) s) t) ∧
      Continuous (radialTip (shiftW (splice W₁ W₂ T) s)) := by
    rcases le_total T s with hs | hs
    · have he : shiftW (splice W₁ W₂ T) s = shiftW W₂ (s - T) := by
        funext u
        simp only [shiftW]
        rw [splice_ge (hs.trans le_self_add)]
        congr 1
        rw [add_comm s u, add_tsub_assoc_of_le hs, add_comm]
      rw [he]
      exact ⟨h₂.gen _, h₂.tip _⟩
    · have hE : ∀ u ≤ T - s, shiftW (splice W₁ W₂ T) s u = shiftW W₁ s u := fun u hu =>
        splice_le hw ((add_le_add_right hu s).trans (add_tsub_cancel_of_le hs).le)
      have hR : shiftW (shiftW (splice W₁ W₂ T) s) (T - s) = W₂ := by
        funext u
        simp only [shiftW]
        rw [← add_assoc, add_tsub_cancel_of_le hs, splice_add]
      have hpre (t : ℝ≥0) (ht : t ≤ T - s) : EqOn (shiftW W₁ s) (shiftW (splice W₁ W₂ T) s) (Iic t) :=
        fun u hu => (hE u (le_trans hu ht)).symm
      refine gen_concat (continuous_shiftW hc s) (R := T - s) (fun t ht => ?_) ?_ ?_ ?_
      · exact diskGenerated_of_prefix (hpre t ht) (h₁.gen s t)
      · refine (h₁.tip s).continuousOn.congr fun t ht => ?_
        unfold radialTip
        rw [radialInv_eq_of_prefix (hpre t ht.2), hpre t ht.2 self_mem_Iic]
      · rw [hR]; exact h₂.gen0
      · rw [hR]; exact h₂.tip0
  exact ⟨hc, fun s => (key s).1, fun s => (key s).2⟩

theorem forceEq_splice (h₁ : ForceEq W₁ X₁) (h₂ : ForceEq W₂ X₂) (hw : W₁ T = W₂ 0) (hx : X₁ T = X₂ 0) :
    ForceEq (splice W₁ W₂ T) (splice X₁ X₂ T) := by
  have hc := continuous_splice h₁.cont h₂.cont hx
  have hs : (fun u => splice X₁ X₂ T (T + u)) = X₂ := funext fun u => splice_add u
  have hnc : ∀ t, noCollisionTime (splice X₁ X₂ T) t := by
    intro t
    have hle : ∀ t ≤ T, noCollisionTime (splice X₁ X₂ T) t := fun t ht =>
      N21_1Pair.noCollisionTime_congr_on (fun u hu => (splice_le hx (hu.trans ht)).symm) (h₁.coll t)
    rcases le_total t T with h | h
    · exact hle t h
    · have := N21_1Pair.noCollisionTime_append (X := splice X₁ X₂ T) (t := t - T) (hle T le_rfl) (by
        rw [hs]; exact h₂.coll _)
      rwa [add_tsub_cancel_of_le h] at this
  have hC : ∀ t ≤ T, cotInt (splice X₁ X₂ T) t = cotInt X₁ t := fun t ht =>
    N21_1Pair.cotInt_congr_on fun u hu => splice_le hx (hu.trans ht)
  refine ⟨hc, fun t => ?_, hnc, fun t => ?_⟩
  · unfold splice
    split_ifs
    · exact h₁.mem t
    · exact h₂.mem _
  · rw [splice_le hw (zero_le : 0 ≤ T), splice_le hx (zero_le : 0 ≤ T)]
    rcases le_total t T with h | h
    · rw [splice_le hw h, splice_le hx h, hC t h]
      exact h₁.eqn t
    · obtain ⟨u, rfl⟩ := exists_add_of_le h
      have hsp := ChartRad.cotInt_split (G := splice X₁ X₂ T)
        (fun t => GapContraction.intervalIntegrable_cot hc (hnc t)) T u.coe_nonneg
      rw [Real.toNNReal_coe, hC T le_rfl] at hsp
      have hi : (∫ v in (0 : ℝ)..u, Real.cot (splice X₁ X₂ T (T + v.toNNReal) / 2)) = cotInt X₂ u := by
        unfold cotInt
        exact intervalIntegral.integral_congr fun v _ => by simp only [splice_add]
      rw [hsp, hi, splice_add, splice_add]
      have h1 := h₁.eqn T
      have h2 := h₂.eqn u
      rw [← hw, ← hx] at h2
      linarith

/-- **Gluing of nice drivers.** -/
theorem Nice.glue (h₁ : Nice W₁ X₁) (h₂ : Nice W₂ X₂) (hw : W₁ T = W₂ 0) (hx : X₁ T = X₂ 0) :
    Nice (splice W₁ W₂ T) (splice X₁ X₂ T) := by
  have hold {r δ : ℝ≥0} (hr : r + δ ≤ T) (h : WindowRule W₁ X₁ r δ) :
      WindowRule (splice W₁ W₂ T) (splice X₁ X₂ T) r δ :=
    windowRule_congr (fun u hu => (splice_le hw ((add_le_add_right hu r).trans hr)).symm)
      (splice_le hx (le_self_add.trans hr)).symm h
  have hnew {r δ : ℝ≥0} (h : WindowRule W₂ X₂ r δ) :
      WindowRule (splice W₁ W₂ T) (splice X₁ X₂ T) (T + r) δ :=
    windowRule_congr (fun u _ => by rw [add_assoc, splice_add]) (splice_add r).symm h
  have hcut {r δ : ℝ≥0} (hr : r ≤ T) (h : WindowRule W₁ X₁ r δ) :
      WindowRule (splice W₁ W₂ T) (splice X₁ X₂ T) r (min δ (T - r)) :=
    hold ((add_le_add_right (min_le_right _ _) r).trans (add_tsub_cancel_of_le hr).le)
      (windowRule_mono (min_le_left _ _) h)
  refine ⟨allGen_splice h₁.gen h₂.gen hw, forceEq_splice h₁.force h₂.force hw hx, ?_, ?_⟩
  · intro t ε hε
    rcases le_or_gt t T with ht | ht
    · obtain ⟨r, δ, h1, h2, h3, h4⟩ := h₁.past t ε hε
      have hr : r ≤ t := by
        rcases h1 with h | h
        · rw [h.1]; exact zero_le
        · exact h.le
      refine ⟨r, _, h1, h2, ?_, hcut (hr.trans ht) h4⟩
      rcases min_cases δ (T - r) with h | h
      · rw [h.1]; exact h3
      · rw [h.1, add_tsub_cancel_of_le (hr.trans ht)]; exact ht
    · obtain ⟨r, δ, h1, h2, h3, h4⟩ := h₂.past (t - T) ε hε
      have h1' : r < t - T := by
        rcases h1 with h | h
        · exact absurd h.2 (tsub_pos_of_lt ht).ne'
        · exact h
      refine ⟨T + r, δ, Or.inr (lt_tsub_iff_left.1 h1'), ?_, ?_, hnew h4⟩
      · rw [NNReal.coe_sub ht.le] at h2
        rw [NNReal.coe_add]; linarith
      · rw [add_assoc]; exact tsub_le_iff_left.1 h3
  · intro t
    rcases lt_or_ge t T with ht | ht
    · obtain ⟨r, δ, h1, h2, h3⟩ := h₁.next t
      refine ⟨r, _, h1, ?_, hcut (h1.trans ht.le) h3⟩
      rcases min_cases δ (T - r) with h | h
      · rw [h.1]; exact h2
      · rw [h.1, add_tsub_cancel_of_le (h1.trans ht.le)]; exact ht
    · obtain ⟨r, δ, h1, h2, h3⟩ := h₂.next (t - T)
      refine ⟨T + r, δ, ?_, ?_, hnew h3⟩
      · rw [add_comm]; exact (le_tsub_iff_right ht).1 h1
      · rw [add_assoc]; exact (tsub_lt_iff_left ht).1 h2

/-- The lifted tip of a nice driver never returns, from any start. -/
theorem Nice.injective (h : Nice W X) (s : ℝ≥0) : Function.Injective (radialCoverTip (shiftW W s)) := by
  have h0 := coverTip_injective' h.gen h.force h.past h.next
  intro a b hab
  have e (u : ℝ≥0) : radialCoverTip W (s + u) = radialCoverInv W s (radialCoverTip (shiftW W s) u) := by
    have := coverTip_step h.gen (u := s) (v := s + u) le_self_add
    rwa [add_tsub_cancel_left] at this
  exact add_left_cancel (h0 ((e a).trans ((congrArg _ hab).trans (e b).symm)))

end IGBlueprint.Lib.N40_2Cor

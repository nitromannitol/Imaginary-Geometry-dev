import IGBlueprint.Lib.N77_3FinSpa
import IGBlueprint.Lib.N43_3FinChoHit
import IGBlueprint.Lib.N7_3FinLife
import IGBlueprint.Lib.N47_2FinWalFlo
import IGBlueprint.Lib.N8_2FinCong

/-!
# Node 77.3: the restarted word at far points, and the end of a chord

`cum_zip`: at a real point which is not on the path, the partial sum of the restarted word is the one of the word.
`ae_finish`: the chord of a ready word ends at infinity or at a real point where the sum is at most `-2`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical Real NNReal ENNReal

namespace IGBlueprint.Lib.N77_3Fin.Sup

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin (Reg eq_of_loc)
open IGBlueprint.Lib.N7_3Fin (loc Drv Facts)
open InteractingSLE (IsIntegratedSLEPath)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

variable {k : ℝ} {w : Word}

/-- **The sums of the restarted word** at a real point off the path. -/
theorem cum_zip {a : Stage} (hr : Reg w a) (hw : w.ordered) {T : ℝ≥0} (h0 : 0 < T) (hT : (T : ℝ≥0∞) ≤ a.life) {s : Side}
    {x y : ℝ} (hx : x ∈ s.ray) (h1 : a.zipChart T (realPt x) = realPt y) (h2 : realPt y ∉ (a.segment T).trace) :
    y ∈ s.ray ∧ (a.reword w T).cum s |x| = w.cum s |y| := by
  obtain ⟨W, -, hd, b1, -, -, b4, b5⟩ := hr.alive h0 hT
  rcases b1 s x hx with h6 | ⟨y', hy, h6, h7, h8⟩
  · exact absurd (h1 ▸ h6) h2
  obtain rfl : y' = y := N7_3Fin.realPt_inj (h6.symm.trans h1)
  refine ⟨hy, ?_⟩
  have ho := b5 hw
  rw [b4] at ho ⊢
  rw [N8_2Fin.cum_pushed, N14_1.cum_list']
  congr 1
  refine List.map_congr_left fun p hp => ?_
  have e : |loc s W T p.1| ≤ |x| ↔ |p.1| ≤ |y'| := by
    have hp1 : 0 ≤ s.sign * loc s W T p.1 := by
      have hm : (loc s W T p.1, p.2) ∈ (N7_3Fin.pushed w W T).atSide s := by
        rw [N7_3Fin.atSide_pushed]; exact List.mem_map.2 ⟨p, hp, rfl⟩
      exact side_nonneg ho hm
    rw [abs_side hp1, abs_side (le_of_lt hx), abs_side (side_nonneg hw hp), abs_side (le_of_lt hy), ← h8]
    by_cases hpy : p.1 = y'
    · rw [hpy, hd.loc_self hy h7]; exact iff_of_true le_rfl le_rfl
    · rw [hd.order hy h7 hpy]
      exact ⟨le_of_lt, fun h => lt_of_le_of_ne h fun h' => hpy (by
        have := congrArg (s.sign * ·) h'
        simpa only [← mul_assoc, N7_3Fin.sign_sq, one_mul] using this)⟩
  simp only [e]

/-! ### The end of a chord -/

/-- The points at which a chord can end. -/
def Fsh (w : Word) : Set Sph := {p | p = pole ∨ ∃ (s : Side) (x : ℝ), x ∈ s.ray ∧ p = realPt x ∧ w.cum s |x| ≤ -2}

theorem meas_cum (w : Word) (s : Side) : Measurable fun x : ℝ => w.cum s |x| := by
  unfold Word.cum
  exact Finset.measurable_sum _ fun i _ =>
    Measurable.ite (measurableSet_le measurable_const continuous_abs.measurable) measurable_const measurable_const

theorem fsh_meas (w : Word) : MeasurableSet (Fsh w) := by
  have h1 : MeasurableEmbedding realPt :=
    OnePoint.isOpenEmbedding_coe.measurableEmbedding.comp Complex.isometry_ofReal.isClosedEmbedding.measurableEmbedding
  have e : Fsh w = {pole} ∪ ⋃ s : Side, realPt '' {x | x ∈ s.ray ∧ w.cum s |x| ≤ -2} := by
    ext p
    simp only [Fsh, mem_ofPred_eq, singleton_union, mem_insert_iff, mem_iUnion, mem_image]
    refine or_congr Iff.rfl (exists_congr fun s => exists_congr fun x => ?_)
    exact ⟨fun h => ⟨⟨h.1, h.2.2⟩, h.2.1.symm⟩, fun h => ⟨h.1.1, h.2.symm, h.1.2⟩⟩
  rw [e]
  have : Finite Side := Finite.of_injective (fun s : Side => match s with | .left => true | .right => false) (by
    intro a b h; cases a <;> cases b <;> simp_all)
  have : Countable Side := Finite.to_countable
  refine (measurableSet_singleton _).union (MeasurableSet.iUnion fun s => h1.measurableSet_image.2 ?_)
  refine MeasurableSet.inter ?_ (measurableSet_le (meas_cum w s) measurable_const)
  exact (isOpen_lt continuous_const (continuous_const.mul continuous_id)).measurableSet

theorem fin_of {a : Stage} {b : ℝ≥0 → ℝ} (hw : w.ready) (hF : Facts w a) (hR : Reg w a)
    (hp : IsIntegratedSLEPath k w.xL w.xR w.ρL w.ρR a.W (fun i t => a.toDrive.left w i t)
      (fun i t => a.toDrive.right w i t) b a.life) : a.path.finish ∈ Fsh w := by
  rw [N6_3Fin.path_finish_eq hF.gen]
  unfold Stage.endPoint
  by_cases hl : a.life = ⊤
  · rw [ite_eq_left hl]; exact .inl rfl
  rw [ite_eq_right hl]
  have hfp := hp.isForcePath
  have hWc : Continuous a.W := hF.frozen.1
  set T := a.life.toNNReal with hTdef
  have hζ : (T : ℝ≥0∞) = a.life := ENNReal.coe_toNNReal hl
  have hpos : 0 < a.life := pos_iff_ne_zero.2 fun h0 => hw.2 (hfp.threshold_of_eq_zero h0)
  have hT : 0 < T := by
    rw [← hζ] at hpos
    exact ENNReal.coe_pos.1 hpos
  have hLc : ∀ i, Continuous fun t => a.toDrive.left w i t := fun i => hF.frozen.2.1 .left i
  have hRc : ∀ j, Continuous fun t => a.toDrive.right w j t := fun j => hF.frozen.2.1 .right j
  have hlim : Tendsto (fun s => (a.W s, fun i => a.toDrive.left w i s, fun i => a.toDrive.right w i s))
      (𝓝[<] T) (𝓝 (a.W T, fun i => a.toDrive.left w i T, fun i => a.toDrive.right w i T)) := by
    have hc : Continuous (fun s => (a.W s, fun i => a.toDrive.left w i s, fun i => a.toDrive.right w i s)) :=
      hWc.prodMk ((continuous_pi hLc).prodMk (continuous_pi hRc))
    exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hsw : ∀ (s' : Side) (x : ℝ), x ∈ s'.ray → (∀ v : ℝ≥0, v < T → a.toDrive.exposed x v) →
      ¬ a.toDrive.exposed x T → N2_8.NewRecord a s' T := fun s' x hx h1 h2 =>
    (hF.simple.2.2 s' x hx T ⟨hT.ne', hζ.le, h2, h1⟩).1
  obtain ⟨s, key⟩ : ∃ s, N2_8.NewRecord a s T := by
    rcases hfp.threshold_of_tendsto hT hζ hlim with h | h
    · have hS' : (∑ i ∈ Finset.univ.filter (fun i => -a.toDrive.left w i T = -a.W T), w.ρL i) ≤ -2 := by
        simpa only [neg_inj] using h
      obtain ⟨x, hx, h1, h2⟩ := N7_3Fin.swallowed_of_threshold hp.reflect.isForcePath hWc.neg (fun i => (hRc i).neg)
        (fun i => (hLc i).neg) hT hζ hS'
      refine ⟨.left, hsw .left (-x) (by simpa [Side.ray, Side.sign] using hx) (fun v hv => ?_) fun h => h2 ?_⟩
      · refine (N15_2.exposed_negDrive a.toDrive (-x) v).1 ?_
        rw [neg_neg]
        exact h1 v hv
      · have h4 := (N15_2.exposed_negDrive a.toDrive (-x) T).2 h
        rw [neg_neg] at h4
        exact h4
    · obtain ⟨x, hx, h1, h2⟩ := N7_3Fin.swallowed_of_threshold hfp hWc hLc hRc hT hζ h
      exact ⟨.right, hsw .right x (by simpa [Side.ray, Side.sign] using hx) h1 h2⟩
  have him : a.η T = ((a.η T).re : ℂ) := Complex.ext rfl (by rw [key.1]; simp)
  exact .inr ⟨s, (a.η T).re, key.2.1, congrArg pt him, N5_2Fin.dead_end hw.1 hF.gen hF.frozen hp hζ key.2.1 him fun t ht =>
    (hR.swallow hT hζ.le key.2.1 him).2.2.2 t ht⟩

/-- **The end of a chord.** -/
theorem ae_finish (hk : ordinary k) (hw : w.ready) : ∀ᵐ X ∂chordal k w, X.finish ∈ Fsh w :=
  N43_3Fin.Cho.ae_path_mem hk.1 hw (N7_4Fin.ae_regular hk hw) (N17_2Ends.continuous_finish.measurable (fsh_meas w))
    fun _ _ h hp => fin_of hw h.1 h.2 hp

end IGBlueprint.Lib.N77_3Fin.Sup

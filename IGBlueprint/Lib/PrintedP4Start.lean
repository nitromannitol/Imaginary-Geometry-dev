import IGBlueprint.S43Landing
import IGBlueprint.Lib.PrintedP4Line
import IGBlueprint.Lib.N42_2_MoveLaw
import IGBlueprint.Lib.N43_4FinCrd
import IGBlueprint.Lib.N47_2FinPieDsc
import InteractingSLE.Spec.Supplement.W5CommonSeedShift

/-!
# A boundary flow line from any start, and the covering by interior rays

The word of `(x, θ)` is ready exactly when both inequalities `b(x⁻) + θχ < λ` and `b(x⁺) + θχ > -λ` hold.
The word at `x` is the word at `0` of the data moved by `x`.
Hence node 43.1, which is stated for the start `0`, covers the line from any start `x` by the rays of the field itself:
its conditional form is applied with the translation by `x` as the chart, so that no ray has to be translated.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.PrintedIV

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_2 IGBlueprint.Lib.N43_1Fin
open InteractingSLE.PiecewiseConstantBoundaryData (leftLim rightLim jumpSet)

variable {k x θ : ℝ} {b : Steps}

private theorem seed_sum {n : ℕ} (g : Fin (n + 1) → ℝ × ℝ) (h0 : (g 0).1 = 0) (h1 : ∀ j : Fin n, (g j.succ).1 ≠ 0)
    (l : List (ℝ × ℝ)) (hl : l = List.ofFn g) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin l.length => (l.get i).1 = 0), (l.get i).2 = (g 0).2 := by
  simp only [List.get_eq_getElem]
  rw [Finset.sum_filter]
  refine (Fin.sum_univ_fun_getElem l (fun p : ℝ × ℝ => if p.1 = 0 then p.2 else 0)).trans ?_
  rw [hl, List.map_ofFn, List.sum_ofFn, Fin.sum_univ_succ]
  simp [h0, h1]

/-- **The ready words are the non-trivial ones.** -/
theorem ready_iff (hk : 0 < k) (b : Steps) (x θ : ℝ) :
    (b.word k x θ).ready ↔
      leftLim b.value x + θ * chi k < lam k ∧ -lam k < rightLim b.value x + θ * chi k := by
  have hl : 0 < lam k := div_pos Real.pi_pos (Real.sqrt_pos.2 hk)
  have hL : ∑ i ∈ Finset.univ.filter (fun i => (b.word k x θ).xL i = 0), (b.word k x θ).ρL i =
      -(leftLim b.value x + θ * chi k) / lam k - 1 := by
    refine seed_sum (fun i => (InteractingSLE.flowLineXL b.value b.changes x i,
      InteractingSLE.flowLineRhoL k b.value b.changes x θ i)) rfl (fun j => ?_) _ rfl
    show ((jumpSet b.value b.changes).filter (· < x)).orderEmbOfFin rfl (Fin.rev j) - x ≠ 0
    exact (sub_neg.2 (Finset.mem_filter.1 (Finset.orderEmbOfFin_mem _ rfl (Fin.rev j))).2).ne
  have hR : ∑ i ∈ Finset.univ.filter (fun i => (b.word k x θ).xR i = 0), (b.word k x θ).ρR i =
      (rightLim b.value x + θ * chi k) / lam k - 1 := by
    refine seed_sum (fun i => (InteractingSLE.flowLineXR b.value b.changes x i,
      InteractingSLE.flowLineRhoR k b.value b.changes x θ i)) rfl (fun j => ?_) _ rfl
    show ((jumpSet b.value b.changes).filter (x < ·)).orderEmbOfFin rfl j - x ≠ 0
    exact (sub_pos.2 (Finset.mem_filter.1 (Finset.orderEmbOfFin_mem _ rfl j)).2).ne'
  unfold Word.ready InteractingSLE.ForceWord.ThresholdCondition
  rw [and_iff_right (show (b.word k x θ).ordered from word_ordered b k x θ), hL, hR, not_or, not_le, not_le]
  refine and_congr ?_ ?_
  · rw [lt_sub_iff_add_lt, neg_div, show (-2 : ℝ) + 1 = -1 by norm_num, neg_lt_neg_iff, div_lt_one hl]
  · rw [lt_sub_iff_add_lt, show (-2 : ℝ) + 1 = -1 by norm_num, lt_div_iff₀ hl, neg_one_mul]

private theorem left_move (T S : Finset ℝ) (x : ℝ) (g : ℝ → ℝ × ℝ) (hT : T = S.image (· - x)) :
    List.ofFn (fun i : Fin (T.filter (· < 0)).card => g ((T.filter (· < 0)).orderEmbOfFin rfl (Fin.rev i))) =
      List.ofFn (fun i : Fin (S.filter (· < x)).card =>
        g ((S.filter (· < x)).orderEmbOfFin rfl (Fin.rev i) - x)) := by
  subst hT
  rw [List.ofFn_congr (InteractingSLE.Supp9.card_filter_lt_image_sub S x)]
  refine congrArg _ (funext fun i => ?_)
  rw [InteractingSLE.Supp9.orderEmbOfFin_filter_lt_image_sub]
  congr 3
  ext
  simp [Fin.val_rev, InteractingSLE.Supp9.card_filter_lt_image_sub]

private theorem right_move (T S : Finset ℝ) (x : ℝ) (g : ℝ → ℝ × ℝ) (hT : T = S.image (· - x)) :
    List.ofFn (fun i : Fin (T.filter (0 < ·)).card => g ((T.filter (0 < ·)).orderEmbOfFin rfl i)) =
      List.ofFn (fun i : Fin (S.filter (x < ·)).card => g ((S.filter (x < ·)).orderEmbOfFin rfl i - x)) := by
  subst hT
  rw [List.ofFn_congr (InteractingSLE.Supp9.card_filter_gt_image_sub S x)]
  refine congrArg _ (funext fun i => ?_)
  rw [InteractingSLE.Supp9.orderEmbOfFin_filter_gt_image_sub]
  rfl

/-- **The word at `x` is the word at `0` of the moved data.** -/
theorem word_moved (b : Steps) (k x θ : ℝ) : (b.moved x).word k 0 θ = b.word k x θ := by
  have hJ := InteractingSLE.Supp9.jumpSet_comp_add b.value b.changes x
  unfold Steps.word Steps.moved
  refine congr (congrArg Word.mk ?_) ?_
  · refine (List.ofFn_succ ..).trans (Eq.trans ?_ (List.ofFn_succ ..).symm)
    refine congr (congrArg List.cons (Prod.ext rfl ?_)) ?_
    · show -(leftLim (fun t => b.value (t + x)) 0 + θ * QuantumZipper.chiC k) / InteractingSLE.sleLambda k - 1 =
        -(leftLim b.value x + θ * QuantumZipper.chiC k) / InteractingSLE.sleLambda k - 1
      rw [InteractingSLE.Exist.leftLim_comp_add, zero_add]
    · refine (left_move _ _ x (fun y => (y - 0, (rightLim (fun t => b.value (t + x)) y -
        leftLim (fun t => b.value (t + x)) y) / InteractingSLE.sleLambda k)) hJ).trans ?_
      simp only [InteractingSLE.Exist.rightLim_comp_add, InteractingSLE.Exist.leftLim_comp_add, sub_zero,
        sub_add_cancel]
      rfl
  · refine (List.ofFn_succ ..).trans (Eq.trans ?_ (List.ofFn_succ ..).symm)
    refine congr (congrArg List.cons (Prod.ext rfl ?_)) ?_
    · show (rightLim (fun t => b.value (t + x)) 0 + θ * QuantumZipper.chiC k) / InteractingSLE.sleLambda k - 1 =
        (rightLim b.value x + θ * QuantumZipper.chiC k) / InteractingSLE.sleLambda k - 1
      rw [InteractingSLE.Exist.rightLim_comp_add, zero_add]
    · refine (right_move _ _ x (fun y => (y - 0, (rightLim (fun t => b.value (t + x)) y -
        leftLim (fun t => b.value (t + x)) y) / InteractingSLE.sleLambda k)) hJ).trans ?_
      simp only [InteractingSLE.Exist.rightLim_comp_add, InteractingSLE.Exist.leftLim_comp_add, sub_zero,
        sub_add_cancel]
      rfl

/-- **43.1 from any start.** The rays are those of the data `b` itself, whatever `x` is. -/
theorem pieces_at (hk : flowing k) (hb : b.valid) (hr : (b.word k x θ).ready) {z : ℕ → ℂ} (hz : denseList hWin z) :
    ∀ᵐ h ∂b.law, (sampleStage (k, b.word k x θ, startField k x θ h)).interiorPieces (translate (x : ℂ))
      (geometries hWin z (fun n => halfRay k θ b (z n) h)) := by
  have hC : conditionalHelpers k θ := cell hk (n27_3 k hk).1 (version_of n28_3 hk) θ
  have hF : ∀ n, HalfVersion k θ b (z n) (halfRay k θ b (z n)) := fun n =>
    half_version n27_3 n28_3 hk hb (hz.1 ⟨n, rfl⟩)
  have hP : IsProbabilityMeasure b.law := by
    rw [← N42_1Fin.field_word hk.1 hb]; exact N7_1F.isProb_word k _
  have hHt := half_greenian.2.1
  have hlaw : (Background.proper hWin b.mean).law = b.law := ite_eq_right hHt
  have hSF : SameField (.proper hWin b.mean) k b.law z (fun _ => θ) id fun h n => halfRay k θ b (z n) h :=
    ⟨hk, half_fits hb, hP, ⟨aemeasurable_id, by rw [hlaw]; exact Measure.map_id⟩, fun n => (hF n).2⟩
  have hG : Given b.law (fun _ => ()) id fun _ => b.law := by
    refine ⟨aemeasurable_const, aemeasurable_id, aemeasurable_const, ae_of_all _ fun _ => hP, fun A S _ _ => ?_⟩
    by_cases hA : () ∈ A
    · have e : (fun _ : HField => ()) ⁻¹' A = univ := eq_univ_of_forall fun _ => hA
      rw [e, Measure.restrict_univ, lintegral_const, measure_univ, mul_one]
      congr 1
      ext h; simp [hA]
    · have e : (fun _ : HField => ()) ⁻¹' A = ∅ := eq_empty_of_forall_notMem fun _ => hA
      rw [e, Measure.restrict_empty, lintegral_zero_measure]
      have : {h : HField | () ∈ A ∧ id h ∈ S} = ∅ := eq_empty_of_forall_notMem fun h hh => hA hh.1
      rw [this, measure_empty]
  have himg : translate (x : ℂ) '' half = half := by
    refine Subset.antisymm (image_subset_iff.2 fun p hp => (N47_2Fin.Pie.tr_half x).2 hp) ?_
    rintro p ⟨w, hw, rfl⟩
    have hw' : w - x ∈ H := by
      show 0 < (w - x).im
      rw [Complex.sub_im, Complex.ofReal_im, sub_zero]; exact hw
    exact ⟨pt (w - x), ⟨_, hw', rfl⟩, show pt (w - x + x) = pt w by rw [sub_add_cancel]⟩
  have e0 : localCoord (translate (x : ℂ)) = fun w => w + (x : ℂ) := rfl
  have h1 := hC b.law (.proper hWin b.mean) id z (fun h n => halfRay k θ b (z n) h) (fun _ => ()) (fun _ => b.law)
    (fun _ => b.moved x) (fun _ => translate (x : ℂ)) (fun _ _ => 0) (moveField hWin (x : ℂ) 0) hSF hz hG
    (N42_2.steps_translate422 b x hb).1 (ae_of_all _ fun _ => by
      refine ⟨?_, ?_, ⟨continuousOn_const, fun w _ => ?_⟩, N42_2.moved_valid422 b x hb, by rw [word_moved]; exact hr,
        N42_2.steps_translate422 b x hb, ae_of_all _ fun h => ?_⟩
      · rw [himg]
        refine ⟨N1_2.isRegion_half, N1_2.isRegion_half,
          ⟨fun p hp => (N47_2Fin.Pie.tr_half x).2 hp, (N47_2Fin.Pie.tr_inj x).injOn, himg.symm.subset⟩,
          (N5_2.continuous_translate _).continuousOn, fun w _ _ => ?_⟩
        rw [e0]; exact differentiableAt_id.add_const _
      · rw [himg]; exact subset_rfl
      · have hd : deriv (localCoord (translate (x : ℂ))) w = 1 := by
          rw [e0]; exact ((hasDerivAt_id w).add_const _).deriv
        rw [hd]
        exact ⟨one_ne_zero, by simp [cis]⟩
      · show pullAdd hWin (fun w => w + (x : ℂ)) (fun _ => 0) h =
          pullAdd hWin (localCoord (translate (x : ℂ))) (fun _ => -chi k * 0) h
        rw [e0]
        simp only [mul_zero])
  have hne : NeZero (b.law.map fun _ => ()) := ⟨fun h => by
    have h2 := ((Measure.isProbabilityMeasure_map_iff (μ := b.law) (f := fun _ : HField => ())
      aemeasurable_const).2 hP).measure_univ
    rw [h] at h2; simp at h2⟩
  obtain ⟨_, h2⟩ := h1.exists
  refine h2.mono fun h h3 => ?_
  have e : boundarySample k θ (b.moved x) (moveField hWin (x : ℂ) 0 h) =
      sampleStage (k, b.word k x θ, startField k x θ h) := by
    unfold boundarySample
    rw [word_moved]
    exact congrArg (fun f => sampleStage (k, b.word k x θ, f)) (N43_4Fin.shift_moved x (θ * chi k) h)
  rw [e] at h3
  exact h3

/-- **A boundary line is covered by the interior rays of its field.** -/
theorem line_covered {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → HField}
    {X : Ω → Curve} (hk : flowing k) (hb : b.valid) (hlaw : HasLawOn P h b.law) (hX : BoundaryLine k b x θ P h X)
    (hr : (b.word k x θ).ready) {z : ℕ → ℂ} (hz : denseList hWin z) :
    ∀ᵐ ω ∂P, X ω = (sampleStage (k, b.word k x θ, startField k x θ (h ω))).path.map (translate (x : ℂ)) ∧
      (sampleStage (k, b.word k x θ, startField k x θ (h ω))).interiorPieces (translate (x : ℂ))
        (geometries hWin z (fun n => halfRay k θ b (z n) (h ω))) := by
  have h1 := pieces_at hk hb hr hz
  rw [← hlaw.2] at h1
  exact (line_stage hk hX hr).and (ae_of_ae_map hlaw.1 h1)

end IGBlueprint.PrintedIV

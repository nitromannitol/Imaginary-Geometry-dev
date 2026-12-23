import IGBlueprint.Lib.N46_3FinRep
import IGBlueprint.Lib.N46_3FinDefs
import IGBlueprint.Lib.N45_1Fin

/-!
# Node 46.3: two traversals with the same past up to a deck translation

`shl m d`: the traversal with the logarithm on another sheet. `twin`: if the lifted paths of two traversals agree up to a deck translation
until a time, then the domains, the drivers and the separators agree up to this time and this translation.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal Real

namespace IGBlueprint.Lib.N46_3Fin

open IGBlueprint InwardLift
open IGBlueprint.Lib.N45_1Fin (cis_turn radialInv_turn radialTip_turn diskGenerated_turn impression_turn)

variable {d b : InwardLift} {w v u x : ℝ → ℝ} {m : ℤ}

/-- The traversal with its logarithm on another sheet. -/
def shl (m : ℤ) (d : InwardLift) : InwardLift := ⟨d.X, fun t => deck m (d.L t)⟩

theorem deck_inj (m : ℤ) : Function.Injective (deck m) := fun a c h => by
  unfold deck at h; exact add_right_cancel h

theorem deck_exp (m : ℤ) (z : ℂ) : Complex.exp (deck m z) = Complex.exp z := by
  unfold deck fullTurn
  rw [show z + ((2 * π : ℝ) : ℂ) * (m : ℂ) * Complex.I = z + m * (2 * π * Complex.I) by push_cast; ring, Complex.exp_add,
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem shl_valid (h : d.valid) : (shl m d).valid := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨h1, h2, h3, ?_, fun t => ⟨?_, (h5 t).2⟩, h6, h7⟩
  · show Continuous fun t => d.L t + _
    exact h4.add continuous_const
  · show Complex.exp (deck m (d.L t)) = _
    rw [deck_exp]; exact (h5 t).1

theorem imp_shl (s y : ℝ) : (shl m d).impression s y = d.impression s y := rfl

theorem imp_turn (s y : ℝ) : (shl m d).impression s (y + fullTurn * m) = deck m (d.impression s y) := impression_turn d s y m

theorem shl_drives (h : d.drives w) : (shl m d).drives fun s => w s + fullTurn * m := by
  refine ⟨h.1, h.2.1.add continuous_const, fun s => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := h.2.2 s
  refine ⟨?_, ?_, fun y hy hy' => ?_, fun t => ?_⟩
  · show d.f s (cpt (w s + fullTurn * m)) = _
    rw [cpt, cis_turn]; exact h1
  · show (shl m d).impression s (w s + fullTurn * m) = deck m (d.liftAt s)
    rw [imp_turn, h2]
  · have e : y - fullTurn * m = w s := by
      refine h3 _ ?_ ?_
      · rw [← cis_turn (y - fullTurn * m) m, sub_add_cancel, hy, cis_turn]
      · refine deck_inj m ?_
        rw [← imp_turn, sub_add_cancel]; exact hy'
    linarith
  · obtain ⟨a1, a2, a3⟩ := h4 t
    show diskGenerated (fun r : ℝ≥0 => w (s + r) + fullTurn * m) t ∧ (∀ z ∈ closure D, d.f (s + t) (pt z) =
      d.f s (pt (radialInv (fun r : ℝ≥0 => w (s + r) + fullTurn * m) t z))) ∧
        ContinuousOn (radialTip (fun r : ℝ≥0 => w (s + r) + fullTurn * m)) (Icc 0 t)
    rw [diskGenerated_turn, radialInv_turn, radialTip_turn]
    exact ⟨a1, a2, a3⟩

theorem copy_shl (s : ℝ) (j : ℤ) : (shl m d).prefixCopy s j = d.prefixCopy s (j + m) := by
  show deck j '' ((fun t => deck m (d.L t)) '' _) = deck (j + m) '' (d.L '' _)
  rw [image_image, image_image]
  refine image_congr fun t _ => ?_
  rw [N29_5Fin.deck_add]

theorem deck_copy (s : ℝ) (j : ℤ) (z : ℂ) : deck m z ∈ d.prefixCopy s (j + m) ↔ z ∈ d.prefixCopy s j := by
  constructor
  · rintro ⟨y, hy, h⟩
    refine ⟨y, hy, deck_inj m ?_⟩
    rw [← h, N29_5Fin.deck_add, add_comm]
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, hy, by rw [N29_5Fin.deck_add, add_comm]⟩

theorem test_shl {s y z : ℝ} (h : d.test s y z) : (shl m d).test s (y + fullTurn * m) (z + fullTurn * m) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨by rwa [add_sub_add_right_eq_sub], fun j => ?_⟩
  obtain ⟨a1, a2⟩ := h2 j
  have e1 : Icc (z + fullTurn * m + fullTurn * j) (z + fullTurn * m + fullTurn * (j + 1)) =
      (fun t => t + fullTurn * m) '' Icc (z + fullTurn * j) (z + fullTurn * (j + 1)) := by
    rw [image_add_const_Icc]; congr 1 <;> ring
  have key : ∀ t (i : ℤ), (shl m d).impression s (t + fullTurn * m) ∈ (shl m d).prefixCopy s i ↔ d.impression s t ∈ d.prefixCopy s i :=
    fun t i => by rw [imp_turn, copy_shl, deck_copy]
  dsimp only
  rw [e1]
  refine ⟨?_, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact (key t j).2 (a1 ht)
  · rintro _ ⟨t, ht, rfl⟩
    have h3 := mem_closure_image (f := fun t : ℝ => t + fullTurn * m) (by fun_prop) (a2 ht)
    refine closure_mono ?_ h3
    rintro _ ⟨r, ⟨hr, hr'⟩, rfl⟩
    exact ⟨mem_image_of_mem _ hr, fun i hi hc => hr' i hi ((key r i).1 hc)⟩

theorem shl_shl (m n : ℤ) (d : InwardLift) : shl m (shl n d) = shl (m + n) d := by
  unfold shl; congr 1; funext t; exact N29_5Fin.deck_add _ _ _

theorem shl_zero (d : InwardLift) : shl 0 d = d := by
  unfold shl; cases d; congr 1; funext t; simp [deck]

theorem test_shl' {s y z : ℝ} (h : (shl m d).test s y z) : d.test s (y - fullTurn * m) (z - fullTurn * m) := by
  have := test_shl (m := -m) h
  rw [shl_shl, neg_add_cancel, shl_zero] at this
  convert this using 1 <;> push_cast <;> ring

theorem shl_separator (h : d.separator w v) : (shl m d).separator (fun s => w s + fullTurn * m) fun s => v s + fullTurn * m := by
  obtain ⟨⟨a1, a2, a3⟩, h2, h3⟩ := h
  refine ⟨⟨a1.add continuousOn_const, a2.add continuousOn_const, fun t ht => ?_⟩, ?_, h3.imp ?_ ?_⟩
  · simp only [add_sub_add_right_eq_sub]
    exact ⟨(a3 t ht).1, fun h => ((a3 t ht).2 h).add_const _⟩
  · intro a c ha hc
    have := h2 a c ha hc
    unfold BoundedVariationOn eVariationOn at this ⊢
    simpa only [edist_add_right] using this
  · rintro ⟨b1, b2⟩
    refine ⟨b1, fun s => ⟨?_, ?_⟩⟩
    · show accesses (d.f s) pole = {cpt (v s + fullTurn * m)}
      rw [cpt, cis_turn]; exact (b2 s).1
    · rw [add_sub_add_right_eq_sub]; exact (b2 s).2
  · rintro ⟨⟨b1, b2⟩, b3⟩
    refine ⟨⟨b1, b2.mono ?_⟩, fun s y hy => ?_⟩
    · rintro s ⟨y, hy⟩
      exact ⟨_, test_shl hy⟩
    · have h4 := test_shl' hy
      rw [add_sub_cancel_right] at h4
      linarith [b3 s _ h4]

/-- The region is read from the lifted path. -/
theorem region_lift (hd : d.valid) (hc : d.clock) (s : ℝ) :
    d.regionAt s = connectedComponentIn ((fun t => Complex.exp (d.liftAt t)) '' Iic s)ᶜ 0 := by
  show connectedComponentIn (d.X '' Iic (d.phys s))ᶜ 0 = _
  rw [← phys_image hc, image_image]
  congr 2
  exact image_congr fun t _ => (hd.2.2.2.2.1 _).1.symm

/-- **Two traversals with the same past.** -/
theorem twin (hd : d.valid) (hb : b.valid) (h1 : d.drives w) (h2 : b.drives u) (h3 : d.separator w v) (h4 : b.separator u x) {s₀ : ℝ}
    (h : ∀ s ≤ s₀, b.liftAt s = deck m (d.liftAt s)) {s : ℝ} (hs : s ≤ s₀) :
    b.regionAt s = d.regionAt s ∧ u s = w s + fullTurn * m ∧ x s = v s + fullTurn * m := by
  obtain ⟨-, -, h5⟩ := N45_1Fin.n45_1 _ (shl_valid (m := m) hd)
  obtain ⟨h6, -⟩ := h5 _ (shl_drives h1)
  obtain ⟨h7, h8⟩ := h6 b u hb h2 s fun t ht => (h t (le_trans ht hs)).symm
  refine ⟨?_, (h7 (mem_Iic.2 le_rfl)).symm, (h8 _ _ (shl_separator h3) h4 (mem_Iic.2 le_rfl)).symm⟩
  rw [region_lift hb h2.1, region_lift hd h1.1]
  congr 2
  refine image_congr fun t ht => ?_
  rw [h t (le_trans ht hs), deck_exp]

end IGBlueprint.Lib.N46_3Fin

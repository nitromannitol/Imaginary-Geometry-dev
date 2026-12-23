import IGBlueprint.Lib.N63_6FinMks
import IGBlueprint.Lib.N63_6FinTpk
import IGBlueprint.Lib.N62_8FinRigCmp

/-!
# Node 65.1: one set of samples for all charts, without a condition on the heights

`heights_of_fields`: if the fields of two words are readable and agree in two symmetric charts up to the constant `c`, then the heights of the
words differ by `c` in the charts. `exists_mark`: one Borel set of samples, full for every ready word, such that two of its members whose fields
agree in two symmetric charts have paths which follow each other. (`N63_6Fin.MarkStep` with the readings of the heights.)
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric Complex
open scoped NNReal ENNReal Real ComplexConjugate

namespace IGBlueprint.Lib.N65_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N63_6Fin (Sym Follow markStep read_near left_eq real_ball)
open IGBlueprint.Lib.N62_8Fin (Reads Carrier Goes exists_read_carrier exists_path_carrier bv_shift real_jets)

variable {L θ L' θ' : ℂ → ℂ}

/-! ### A chart seen from another real point -/

theorem gap_pos {u : ℝ} (hu : u ∈ Ioo (-1:ℝ) 1) : 0 < 1 - |u| := by
  have := abs_lt.2 hu; linarith

theorem gap_maps {u : ℝ} (hu : u ∈ Ioo (-1:ℝ) 1) : MapsTo (fun z : ℂ => (u:ℂ) + ((1 - |u| : ℝ):ℂ)*z) (ball 0 1) (ball 0 1) := fun z hz => by
  rw [mem_ball_zero_iff] at hz ⊢
  calc ‖(u:ℂ) + ((1 - |u| : ℝ):ℂ)*z‖ ≤ ‖(u:ℂ)‖ + ‖((1 - |u| : ℝ):ℂ)*z‖ := norm_add_le _ _
    _ = |u| + (1 - |u|)*‖z‖ := by rw [norm_mul, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (gap_pos hu)]
    _ < |u| + (1 - |u|)*1 := by have := mul_lt_mul_of_pos_left hz (gap_pos hu); linarith
    _ = 1 := by ring

/-- The chart `L` seen from the real point `u`. -/
def ctr (L : ℂ → ℂ) (u : ℝ) (z : ℂ) : ℂ := L (u + ((1 - |u| : ℝ):ℂ)*z) - L u
/-- Its logarithm. -/
def ctrT (θ : ℂ → ℂ) (u : ℝ) (z : ℂ) : ℂ := θ (u + ((1 - |u| : ℝ):ℂ)*z) + (Real.log (1 - |u|) : ℝ)

theorem gap_diff (u : ℝ) : Differentiable ℂ (fun z : ℂ => (u:ℂ) + ((1 - |u| : ℝ):ℂ)*z) := by fun_prop

theorem gap_inj {u : ℝ} (hu : u ∈ Ioo (-1:ℝ) 1) : Function.Injective (fun z : ℂ => (u:ℂ) + ((1 - |u| : ℝ):ℂ)*z) := fun _ _ h =>
  mul_left_cancel₀ (ofReal_ne_zero.2 (gap_pos hu).ne') (add_left_cancel h)

theorem gap_real {u x : ℝ} : (u:ℂ) + ((1 - |u| : ℝ):ℂ)*(x:ℂ) = ((u + (1 - |u|)*x : ℝ):ℂ) := by push_cast; ring

theorem gap_up {u : ℝ} (hu : u ∈ Ioo (-1:ℝ) 1) {z : ℂ} (hz : 0 < z.im) : 0 < ((u:ℂ) + ((1 - |u| : ℝ):ℂ)*z).im := by
  rw [add_im, ofReal_im, zero_add, im_ofReal_mul]; exact mul_pos (gap_pos hu) hz

theorem ctr_sym (S : Sym L θ) {u : ℝ} (hu : u ∈ Ioo (-1:ℝ) 1) : Sym (ctr L u) (ctrT θ u) where
  hol := (S.hol.comp (gap_diff u).differentiableOn (gap_maps hu)).sub_const _
  inj := fun z hz w hw h => gap_inj hu (S.inj (gap_maps hu hz) (gap_maps hu hw) (sub_left_injective h))
  zero := by simp [ctr]
  maps := fun z hz => by
    have h1 := S.maps (x := (u:ℂ) + ((1 - |u| : ℝ):ℂ)*z) ⟨gap_up hu hz.1, gap_maps hu hz.2⟩
    have h2 : (L (u:ℂ)).im = 0 := by rw [S.real hu]; exact ofReal_im _
    show 0 < (L _ - L u).im
    rw [sub_im, h2, sub_zero]; exact h1
  thol := (S.thol.comp (gap_diff u).differentiableOn (gap_maps hu)).add_const _
  texp := fun z hz => by
    have h1 := (S.deriv_at (gap_maps hu hz)).comp z (((hasDerivAt_id z).const_mul ((1 - |u| : ℝ):ℂ)).const_add (u:ℂ))
    have h2 : HasDerivAt (ctr L u) (exp (θ ((u:ℂ) + ((1 - |u| : ℝ):ℂ)*z)) * (((1 - |u| : ℝ):ℂ)*1)) z := h1.sub_const _
    rw [h2.deriv, mul_one]
    unfold ctrT
    rw [exp_add, ← ofReal_exp, Real.exp_log (gap_pos hu)]
  treal := real_jets ((S.thol.comp (gap_diff u).differentiableOn (gap_maps hu)).add_const _) fun x hx => by
    have h1 : u + (1 - |u|)*x ∈ Ioo (-1:ℝ) 1 := by
      have := gap_maps hu (real_ball (abs_lt.1 hx))
      dsimp only at this
      rw [gap_real, mem_ball_zero_iff, norm_real, Real.norm_eq_abs] at this
      exact abs_lt.1 this
    show (θ ((u:ℂ) + ((1 - |u| : ℝ):ℂ)*(x:ℂ)) + ((Real.log (1 - |u|) : ℝ):ℂ)).im = 0
    rw [gap_real, add_im, S.realT h1, ofReal_im, add_zero]

theorem ctr_field (S : Sym L θ) {u : ℝ} (hu : u ∈ Ioo (-1:ℝ) 1) (χ : ℝ) (g : HField) :
    coordField (hCap 1) (ctr L u) (fun z => (ctrT θ u z).im) χ (moveField hWin (((L u).re : ℝ):ℂ) 0 g) =
      coordField (hCap 1) (fun z : ℂ => (u:ℂ) + ((1 - |u| : ℝ):ℂ)*z) (fun _ => 0) χ (coordField (hCap 1) L (fun z => (θ z).im) χ g) := by
  have hcap : points (hCap 1) = halfDisk 1 := N63_6Fin.cap_points 1
  have S' := ctr_sym S hu
  have hs : halfDisk 1 ⊆ ball (0:ℂ) 1 := inter_subset_right
  have c1 : ContinuousOn (fun z => (θ z).im) (ball 0 1) := continuous_im.comp_continuousOn S.thol.continuousOn
  have c2 : ContinuousOn (fun z => (ctrT θ u z).im) (ball 0 1) := continuous_im.comp_continuousOn S'.thol.continuousOn
  have hg : MapsTo (fun z : ℂ => (u:ℂ) + ((1 - |u| : ℝ):ℂ)*z) (points (hCap 1)) (points (hCap 1)) := by
    rw [hcap]; exact fun z hz => ⟨gap_up hu hz.1, gap_maps hu hz.2⟩
  have e1 : moveField hWin (((L u).re : ℝ):ℂ) 0 g = coordField hWin (fun z : ℂ => z + (((L u).re : ℝ):ℂ)) (fun _ => 0) χ g := by
    unfold moveField coordField
    simp only [mul_zero]
  rw [e1, N14_1.coordField_comp_on (U := hWin) (V := hWin) (W := hCap 1) χ (f := fun z : ℂ => z + (((L u).re : ℝ):ℂ)) (a := fun _ => 0)
      (by fun_prop) (fun _ _ _ _ h => add_right_cancel h) (fun z hz => by
        have hz' : 0 < z.im := hz
        show 0 < (z + (((L u).re : ℝ):ℂ)).im
        simpa using hz') continuousOn_const (by rw [hcap]; exact S'.hol.mono hs) (by rw [hcap]; exact S'.inj.mono hs)
      (by rw [hcap]; exact S'.maps) (by rw [hcap]; exact c2.mono hs) (j := fun z => L ((u:ℂ) + ((1 - |u| : ℝ):ℂ)*z))
      (c := fun z => (θ ((u:ℂ) + ((1 - |u| : ℝ):ℂ)*z)).im) (fun z _ => by
        show L _ - L u + (((L u).re : ℝ):ℂ) = _
        rw [← S.real hu]; ring) (fun z _ => by
        show 0 + (θ _ + ((Real.log (1 - |u|) : ℝ):ℂ)).im = _
        rw [add_im, ofReal_im]; ring),
    N14_1.coordField_comp_on (U := hWin) (V := hCap 1) (W := hCap 1) χ (by rw [hcap]; exact S.hol.mono hs) (by rw [hcap]; exact S.inj.mono hs)
      (by rw [hcap]; exact S.maps) (by rw [hcap]; exact c1.mono hs) (gap_diff u).differentiableOn (gap_inj hu).injOn hg continuousOn_const
      (j := fun z => L ((u:ℂ) + ((1 - |u| : ℝ):ℂ)*z)) (c := fun z => (θ ((u:ℂ) + ((1 - |u| : ℝ):ℂ)*z)).im) (fun _ _ => rfl) (fun z _ => by
        show _ + (0:ℝ) = _
        rw [add_zero])]

/-- The reading of a field near a point which is no mark, from this point. -/
theorem read_at {k : ℝ} (hk : 0 < k) {w : Word} {g : HField} (hw : w.ordered) (hr : Reads k w g) {y : ℝ} (hy : y ∉ w.marks) :
    ∃ ε > 0, boundaryValue (moveField hWin (y:ℂ) 0 g) {x | Side.left.sign * (x - (0:ℝ)) ∈ Ioo 0 ε} (w.heights k y) := by
  obtain ⟨ε, hε, h1⟩ := read_near hk hw hr hy
  refine ⟨ε, hε, N63_6Fin.bv_move (fun x hx => ?_) h1⟩
  have hx' : -1 * (x - 0) ∈ Ioo 0 ε := hx
  constructor <;> linarith [hx'.1, hx'.2]

theorem move_shift (g : HField) (y c : ℝ) : moveField hWin (y:ℂ) 0 (shift g c) = shift (moveField hWin (y:ℂ) 0 g) c :=
  N21_2.pullAdd_shift_window (U := hWin) (V := hWin) (by fun_prop) (fun _ _ _ _ h => add_right_cancel h) (fun z hz => by
    have hz' : 0 < z.im := hz
    show 0 < (z + (y:ℂ)).im
    simpa using hz') continuousOn_const g c

/-- **Fields which agree in two charts up to a constant have heights which differ by the constant.** -/
theorem heights_of_fields {k c : ℝ} (hk : 0 < k) {w w' : Word} {g g' : HField} (hw : w.ordered) (hw' : w'.ordered) (hr : Reads k w g)
    (hr' : Reads k w' g') (S : Sym L θ) (S' : Sym L' θ')
    (he : coordField (hCap 1) L (fun u => (θ u).im) (chi k) g = coordField (hCap 1) L' (fun u => (θ' u).im) (chi k) (shift g' c))
    {u : ℝ} (hu : u ∈ Ioo (-1:ℝ) 1) (h1 : (L u).re ∉ w.marks) (h2 : (L' u).re ∉ w'.marks) :
    w.heights k (L u).re = w'.heights k (L' u).re + c := by
  obtain ⟨ε, hε, a1⟩ := read_at hk hw hr h1
  obtain ⟨ε', hε', a2⟩ := read_at hk hw' hr' h2
  have a3 := bv_shift (c := c) a2
  rw [← move_shift] at a3
  exact left_eq (ctr_sym S hu) (ctr_sym S' hu) hε hε' a1 a3 (by rw [ctr_field S hu, ctr_field S' hu, he])

/-! ### The set -/

/-- **One Borel set of samples for all charts.** -/
theorem exists_mark {k : ℝ} (hk : flowing k) : ∃ U : Set (Word × (Curve × HField)), Carrier k U ∧
    (∀ p ∈ U, Goes p.1 p.2.1 ∧ Reads k p.1 p.2.2) ∧
    ∀ p ∈ U, ∀ q ∈ U, ∀ (L θ L' θ' : ℂ → ℂ) (c : ℝ), Sym L θ → Sym L' θ' →
      coordField (hCap 1) L (fun u => (θ u).im) (chi k) p.2.2 = coordField (hCap 1) L' (fun u => (θ' u).im) (chi k) (shift q.2.2 c) →
      (∀ u ∈ Ioo (-1:ℝ) 1, (L u).re ∉ p.1.marks → (L' u).re ∉ q.1.marks → p.1.heights k (L u).re = q.1.heights k (L' u).re + c) ∧
      (c = 0 → ∀ r ∈ Ioo (0:ℝ) 1, Follow L L' p.2.1 q.2.1 r) := by
  obtain ⟨U₀, h1, h2, h3⟩ := markStep k hk
  obtain ⟨S₁, a1, a2⟩ := exists_read_carrier hk.1
  obtain ⟨S₂, b1, b2⟩ := exists_path_carrier (k := k) ⟨hk.1, hk.2.le⟩
  refine ⟨U₀ ∩ (S₁ ∩ S₂), ⟨h1.inter (a1.1.inter b1.1), fun p hp => a1.2.1 p hp.2.1, fun w hw => ?_⟩, fun p hp => ⟨b2 p hp.2.2, a2 p hp.2.1⟩, ?_⟩
  · filter_upwards [h2 w hw, a1.2.2 w hw, b1.2.2 w hw] with z x y z using ⟨x, y, z⟩
  · intro p hp q hq L θ L' θ' c S S' he
    have hh : ∀ u ∈ Ioo (-1:ℝ) 1, (L u).re ∉ p.1.marks → (L' u).re ∉ q.1.marks → p.1.heights k (L u).re = q.1.heights k (L' u).re + c :=
      fun u hu m1 m2 => heights_of_fields hk.1 (a1.2.1 p hp.2.1).1 (a1.2.1 q hq.2.1).1 (a2 p hp.2.1) (a2 q hq.2.1) S S' he hu m1 m2
    refine ⟨hh, fun hc => ?_⟩
    subst hc
    rw [N25_2Pin.shift_zero] at he
    exact h3 p hp.1 q hq.1 L θ L' θ' S S' he fun u hu m1 m2 => by rw [hh u hu m1 m2, add_zero]

end IGBlueprint.Lib.N65_1Fin

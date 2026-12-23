import IGBlueprint.Lib.N63_6FinScl
import IGBlueprint.Lib.N62_8FinDetRdg
import IGBlueprint.Lib.N62_8FinRdCar
import IGBlueprint.Lib.N42_1FinCum

/-!
# Node 63.6: heights read from fields which differ by a scaling

`scale_heights`: if the fields of two words are readable and one is the scaled other, the heights agree off the marks.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N63_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_8Fin (Reads bv_mono bv_restrict)

theorem scale_germ {l : ℝ} (hl : 0 < l) (y ε : ℝ) :
    N59_2Fin.Germ (fun z => (l:ℂ)*z) (fun z => z/l) y (l*y) ε (l*ε) where
  rhG := ⟨by fun_prop, fun x _ => by rw [← ofReal_mul]; exact ofReal_im _⟩
  rhΨ := ⟨by fun_prop, fun x _ => by rw [← ofReal_div]; exact ofReal_im _⟩
  injΨ := fun z _ w _ h => (div_left_inj' (ofReal_ne_zero.2 hl.ne')).1 h
  val := by push_cast; rfl
  re := fun z _ => by
    rw [deriv_const_mul _ differentiableAt_id, deriv_id'', mul_one, ofReal_re]; exact hl
  maps := fun z hz => by
    rw [mem_ball, dist_eq_norm] at hz ⊢
    have : (l:ℂ)*z - ((l*y:ℝ):ℂ) = l*(z-y) := by push_cast; ring
    rw [this, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hl]
    exact mul_lt_mul_of_pos_left hz hl
  left := fun z _ => by
    have : (l:ℂ) ≠ 0 := ofReal_ne_zero.2 hl.ne'
    field_simp

/-- A readable field has the height of its word near a point that is no mark. -/
theorem read_near {k : ℝ} (hk : 0 < k) {w : Word} {g : HField} (hw : w.ordered) (hr : Reads k w g) {y : ℝ} (hy : y ∉ w.marks) :
    ∃ ε > 0, boundaryValue g (Ioo (y - ε) (y + ε)) (w.heights k y) := by
  have hy0 : y ≠ 0 := fun h => hy (by rw [h]; exact mem_insert _ _)
  obtain ⟨s, hs⟩ : ∃ s : Side, y ∈ s.ray := by
    rcases lt_or_gt_of_ne hy0 with h | h
    · exact ⟨.left, by simpa [Side.ray, Side.sign] using h⟩
    · exact ⟨.right, by simpa [Side.ray, Side.sign] using h⟩
  have h1 : ∀ᶠ z in 𝓝 y, z ∈ s.ray := (isOpen_lt continuous_const (continuous_const.mul continuous_id)).mem_nhds hs
  have h2 : ∀ᶠ z in 𝓝 y, z ∉ w.marks := (N42_1Fin.marks_finite w).isClosed.isOpen_compl.mem_nhds hy
  obtain ⟨ε, hε, h3⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and (h2.and (N42_1Fin.heights_near k w hy)))
  rw [Real.ball_eq_Ioo] at h3
  refine ⟨ε, hε, ?_⟩
  · have h4 := hr s (Ioo (y-ε) (y+ε)) (w.cum s |y|) ⟨isOpen_Ioo, isConnected_Ioo (by linarith), fun x hx => (h3 x hx).1, fun x hx => by
      obtain ⟨a1, a2, a3⟩ := h3 x hx
      rw [N42_1Fin.heights_cum hw a1 a2, N42_1Fin.heights_cum hw hs hy] at a3
      have hs0 : s.sign * lam k ≠ 0 := mul_ne_zero (by cases s <;> simp [Side.sign]) (div_pos Real.pi_pos (Real.sqrt_pos.2 hk)).ne'
      linarith [mul_left_cancel₀ hs0 a3]⟩
    rwa [N42_1Fin.heights_cum hw hs hy]

theorem scale_heights {k l : ℝ} (hk : 0 < k) (hl : 0 < l) {w w' : Word} {g g' : HField} (hw : w.ordered) (hw' : w'.ordered) (hr : Reads k w g)
    (hr' : Reads k w' g') (hg : g = coordField hWin (fun z => (l:ℂ)*z) (fun _ => 0) (chi k) g') {y : ℝ} (hy : y ∉ w.marks)
    (hy' : l*y ∉ w'.marks) : w.heights k y = w'.heights k (l*y) := by
  obtain ⟨ε₁, hε₁, h1⟩ := read_near hk hw hr hy
  obtain ⟨ε₂, hε₂, h2⟩ := read_near hk hw' hr' hy'
  obtain ⟨ε, hε, he1, he2⟩ : ∃ ε > 0, ε ≤ ε₁ ∧ l*ε ≤ ε₂ :=
    ⟨min ε₁ (ε₂/l), by positivity, min_le_left _ _, by
      calc l*min ε₁ (ε₂/l) ≤ l*(ε₂/l) := mul_le_mul_of_nonneg_left (min_le_right _ _) hl.le
        _ = ε₂ := by field_simp⟩
  set U := win (ball (y:ℂ) ε ∩ H) with hU
  set V := win (ball ((l*y:ℝ):ℂ) (l*ε) ∩ H) with hV
  have hUp : points U = ball (y:ℂ) ε ∩ H := N59_2Fin.points_half y ε
  have hVp : points V = ball ((l*y:ℝ):ℂ) (l*ε) ∩ H := N59_2Fin.points_half (l*y) (l*ε)
  have hUW : U ≤ hWin := fun z hz => by
    have : z ∈ points U := hz
    rw [hUp] at this; exact this.2
  have hVW : V ≤ hWin := fun z hz => by
    have : z ∈ points V := hz
    rw [hVp] at this; exact this.2
  have hin : ∀ {p e v : ℝ}, Side.right.sign * (v - p) ∈ Ioo 0 e → v ∈ Ioo (p - e) (p + e) := fun h => by
    simp only [Side.sign, one_mul] at h; constructor <;> linarith [h.1, h.2]
  have hm : MapsTo (fun z => (l:ℂ)*z) (ball (y:ℂ) ε) (ball ((l*y:ℝ):ℂ) (l*ε)) := (scale_germ hl y ε).maps
  have b2 := N59_2Fin.bv_transport (scale_germ hl y (2*ε)) (ε := ε) (ε' := l*ε) (by linarith)
    (by nlinarith) hm hUp hVp (β := fun _ => 0) (β₀ := 0) continuousOn_const (fun _ _ => rfl) (s := .right)
    (bv_restrict hVW (I := {v | Side.right.sign * (v - l*y) ∈ Ioo 0 (l*ε)}) hVp h2 (fun v hv => by
      have := hin hv; exact ⟨by linarith [this.1], by linarith [this.2]⟩) fun v hv => hin hv)
  have b1 := bv_restrict hUW (I := {v | Side.right.sign * (v - y) ∈ Ioo 0 ε}) hUp h1 (fun v hv => by
      have := hin hv; exact ⟨by linarith [this.1], by linarith [this.2]⟩) fun v hv => hin hv
  have hmH : MapsTo (fun z => (l:ℂ)*z) (points hWin) (points hWin) := fun z hz => by
    have hz' : 0 < z.im := hz
    show 0 < ((l:ℂ)*z).im
    rw [im_ofReal_mul]; positivity
  have hinj : Function.Injective fun z : ℂ => (l:ℂ)*z := fun z w h => mul_left_cancel₀ (ofReal_ne_zero.2 hl.ne') h
  have e1 : restrictField U g = pullAdd U (fun z => (l:ℂ)*z) (fun _ => 0) (restrictField V g') := by
    have h4 := N14_1.coordField_restrict_ambient hVW (V := U) (f := fun z => (l:ℂ)*z) (a := fun _ => 0) (chi k)
      (by fun_prop) hinj.injOn (by rw [hUp, hVp]; exact fun z hz => ⟨hm hz.1, hmH hz.2⟩) continuousOn_const g'
    have h5 : restrictField U (coordField hWin (fun z => (l:ℂ)*z) (fun _ => 0) (chi k) g') =
        coordField U (fun z => (l:ℂ)*z) (fun _ => 0) (chi k) g' :=
      N21_2.restrictField_pullAdd hUW (by fun_prop) hinj.injOn hmH (by fun_prop) g'
    rw [hg, h5, ← h4]
    unfold coordField
    congr 1
    funext z; ring
  rw [e1] at b1
  have := N59_2Fin.boundaryValue_unique (I := {v | Side.right.sign * (v - y) ∈ Ioo 0 ε})
    (by simp only [Side.sign, one_mul]; exact isOpen_Ioo.preimage (by fun_prop)) ⟨y + ε/2, by
      simp only [Side.sign, one_mul, mem_ofPred_eq, mem_Ioo]; constructor <;> linarith⟩ b1 b2
  rw [this, add_zero]

end IGBlueprint.Lib.N63_6Fin

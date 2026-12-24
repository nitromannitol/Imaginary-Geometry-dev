import IGBlueprint.Lib.N11_4FrWDisc
import IGBlueprint.Lib.N11_4CupBeyond

/-!
# Node 11.4: the marks of a cut chord

`ray_alive`: a ray of the line which misses the slit is not swallowed. `mark_bounds`: the images of two marks of one
side, from the modulus of the chart at the tip and at the goal. `junk_image`: for a driver which is not continuous the
images of all marks are one unspecified point.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex OnePoint MeasureTheory
open scoped Real NNReal ENNReal ComplexConjugate

namespace IGBlueprint.Lib.N11_4FrW

open IGBlueprint.Lib.N11_4 InteractingSLE InteractingSLE.MartChar.RealFlow
open QuantumZipper (H fwdHull fwdMap fwdMapInv IsForwardSol)

/-- A ray of the line which misses the slit is not swallowed. -/
theorem ray_alive {S Ω K : Set ℂ} (h : Cut S Ω) (hK : K ⊆ H) (hKΩ : H \ K = Ω) {σ x : ℝ} (hσ : |σ| = 1)
    (hS : ∀ y : ℝ, x ≤ y → ((σ * y : ℝ) : ℂ) ∉ S) : ((σ * x : ℝ) : ℂ) ∉ closure K := by
  set R : Set ℂ := (fun y : ℝ => ((σ * y : ℝ) : ℂ)) '' Ici x with hR
  have hσ2 : σ * σ = 1 := by rw [← abs_mul_abs_self, hσ, one_mul]
  have hRc : IsClosed R := by
    have e : R = {z : ℂ | z.im = 0 ∧ x ≤ σ * z.re} := by
      ext z
      constructor
      · rintro ⟨y, hy, rfl⟩
        refine ⟨Complex.ofReal_im _, ?_⟩
        rw [Complex.ofReal_re, ← mul_assoc, hσ2, one_mul]
        exact hy
      · rintro ⟨h1, h2⟩
        refine ⟨σ * z.re, h2, Complex.ext ?_ ?_⟩
        · rw [Complex.ofReal_re, ← mul_assoc, hσ2, one_mul]
        · rw [Complex.ofReal_im, h1]
    rw [e]
    exact (isClosed_eq Complex.continuous_im continuous_const).inter
      (isClosed_le continuous_const (continuous_const.mul Complex.continuous_re))
  have hdis : Disjoint S R := disjoint_left.2 fun z hz ⟨y, hy, e⟩ => hS y hy (by rw [show ((σ * y : ℝ) : ℂ) = z from e]; exact hz)
  obtain ⟨η, hη, hη'⟩ := h.compact.exists_thickening_subset_open hRc.isOpen_compl
    (fun z hz hr => disjoint_left.1 hdis hz hr)
  have hcv : Convex ℝ R := by
    have e : R = (Complex.ofRealCLM.toLinearMap.comp (LinearMap.mulLeft ℝ σ)) '' Ici x := by
      rw [hR]
      refine image_congr fun y _ => ?_
      simp
    rw [e]
    exact (convex_Ici x).linear_image _
  set C : Set ℂ := thickening η R ∩ {z : ℂ | 0 < z.im} with hC
  have hCpc : IsPreconnected C :=
    ((hcv.thickening η).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have hCS : C ⊆ H \ S := by
    refine fun z hz => ⟨hz.2, fun hs => ?_⟩
    obtain ⟨w, hw, hd⟩ := mem_thickening_iff.1 hz.1
    exact hη' (mem_thickening_iff.2 ⟨z, hs, by rwa [dist_comm]⟩) hw
  -- a point of `C` far out
  obtain ⟨R0, hR0, hfar⟩ := h.far
  obtain ⟨R1, hR1⟩ := h.compact.isBounded.subset_closedBall 0
  set A : Set ℂ := {z | ‖z‖ ∈ Ioi (max R0 R1) ∧ 0 < z.im} with hA
  have hAΩ : A ⊆ Ω := by
    refine h.absorb (preconnected_annulus isPreconnected_Ioi fun r hr => ?_) (fun z hz => ⟨hz.2, fun hs => ?_⟩)
      ⟨((max R0 R1 + 1 : ℝ) : ℂ) * I, ?_, hfar _ ?_⟩
    · exact lt_of_lt_of_le (by linarith) ((le_max_left R0 R1).trans (le_of_lt hr))
    · have h1 := hR1 hs
      rw [mem_closedBall_zero_iff] at h1
      exact absurd (h1.trans (le_max_right R0 R1)) (not_le.2 hz.1)
    · have h1 : 0 < max R0 R1 + 1 := by linarith [le_max_left R0 R1]
      refine ⟨?_, ?_⟩
      · rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg h1.le]
        exact lt_add_one (max R0 R1)
      · simp only [Complex.mul_I_im, Complex.ofReal_re]
        exact h1
    · linarith [le_max_left R0 R1]
  have hCΩ : C ⊆ Ω := by
    refine h.absorb hCpc hCS ?_
    set y := max x (max R0 R1 + 1) with hy
    have hy0 : 0 < y := lt_of_lt_of_le (by linarith [le_max_left R0 R1]) (le_max_right _ _)
    set z : ℂ := ((σ * y : ℝ) : ℂ) + ((η / 2 : ℝ) : ℂ) * I with hz
    have him : z.im = η / 2 := by simp [hz]
    have hre : z.re = σ * y := by simp [hz]
    have hz0 : 0 < z.im := by rw [him]; positivity
    refine ⟨z, ⟨mem_thickening_iff.2 ⟨_, ⟨y, mem_Ici.2 (le_max_left _ _), rfl⟩, ?_⟩, hz0⟩, hAΩ ⟨?_, hz0⟩⟩
    · rw [dist_eq_norm, hz, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      linarith
    · have h1 := Complex.abs_re_le_norm z
      rw [hre, abs_mul, hσ, one_mul, abs_of_pos hy0] at h1
      exact lt_of_lt_of_le (by linarith [le_max_right x (max R0 R1 + 1)]) h1
  intro hcl
  have hx : ((σ * x : ℝ) : ℂ) ∈ thickening η R := self_subset_thickening hη _ ⟨x, mem_Ici.2 le_rfl, rfl⟩
  obtain ⟨z, hz, hzK⟩ := mem_closure_iff.1 hcl _ isOpen_thickening hx
  have h2 := hCΩ ⟨hz, hK hzK⟩
  rw [← hKΩ] at h2
  exact h2.2 hzK

/-- `marks_bound` with any point beyond the marks. -/
theorem marks_bound' {V : ℝ → ℝ} (hV : Continuous V) (hV0 : V 0 = 0) {t c C q M : ℝ} (ht : 0 ≤ t)
    (hq : 0 ≤ q) (hqM : q < M)
    (hlow : ∀ y : ℝ, 0 < y → ∀ u, IsForwardSol V (y:ℂ) t u → (u t).im = 0 → c ≤ ‖u t‖)
    (hex : ∃ u, IsForwardSol V (M:ℂ) t u)
    (hup : ∀ u, IsForwardSol V (M:ℂ) t u → (u t).im = 0 → ‖u t‖ ≤ C) :
    c ≤ rightImg V q t - V t ∧ rightImg V q t - V t ≤ C := by
  have key : ∀ y : ℝ, 0 < y → Alive V y t → ∃ u, IsForwardSol V (y:ℂ) t u ∧
      (u t).im = 0 ∧ ‖u t‖ = gImg V y t - V t := by
    intro y hy ha
    obtain ⟨u, hu, e⟩ := Restart.FCAux79.exists_isForwardSol_of_alive hV hV0 ht ha
    have h1 := QuantumZipper.re_pos_isForwardSol_real hV ht hu (by rwa [hV0]) t
      (right_mem_Icc.2 ht)
    rw [e, Complex.ofReal_re] at h1
    exact ⟨u, hu, by rw [e, Complex.ofReal_im], by
      rw [e, Complex.norm_real, Real.norm_of_nonneg h1.le]⟩
  have hne := imgSet_nonempty hV q ht
  have hlb : ∀ g ∈ imgSet V q t, V t + c ≤ g := by
    rintro _ ⟨y, hy, ha, rfl⟩
    have hy0 : 0 < y := hq.trans_lt hy
    obtain ⟨u, hu, him, e⟩ := key y hy0 ha
    have := hlow y hy0 u hu him
    rw [e] at this
    linarith
  have hM : 0 < M := hq.trans_lt hqM
  have hbdd : BddBelow (imgSet V q t) := ⟨V t + c, hlb⟩
  refine ⟨?_, ?_⟩
  · have := le_csInf hne hlb
    change V t + c ≤ rightImg V q t at this
    linarith
  · obtain ⟨v, hv⟩ := hex
    have ha : Alive V M t := Sec7.Lemma76E.alive_of_isForwardSol hV ht (by rwa [hV0]) hv
    have h2 : rightImg V q t ≤ gImg V M t := csInf_le hbdd ⟨M, hqM, ha, rfl⟩
    obtain ⟨u, hu, him, e⟩ := key M hM ha
    have h3 := hup u hu him
    rw [e] at h3
    linarith

/-- The bounds for the image of a point `q` on the side `σ`. -/
theorem side_bounds {Wr : ℝ → ℝ} (hWc : Continuous Wr) (hW0 : Wr 0 = 0) {t : ℝ} (ht : 0 ≤ t) {c C q M σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (hq : 0 ≤ q) (hqM : q < M)
    (hlow : ∀ x : ℝ, x ≠ 0 → ∀ v, IsForwardSol Wr (x:ℂ) t v → (v t).im = 0 → c ≤ ‖v t‖)
    (hex : ∃ v, IsForwardSol Wr ((σ * M : ℝ):ℂ) t v)
    (hup : ∀ v, IsForwardSol Wr ((σ * M : ℝ):ℂ) t v → (v t).im = 0 → ‖v t‖ ≤ C) :
    c ≤ rightImg (fun s => σ * Wr s) q t - σ * Wr t ∧
      rightImg (fun s => σ * Wr s) q t - σ * Wr t ≤ C := by
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have flip : ∀ (y : ℝ) (u : ℝ → ℂ), IsForwardSol (fun s => σ * Wr s) (y:ℂ) t u →
      ∃ v, IsForwardSol Wr ((σ * y : ℝ):ℂ) t v ∧ ‖v t‖ = ‖u t‖ ∧ (v t).im = σ * (u t).im := by
    intro y u hu
    rcases hσ with rfl | rfl
    · refine ⟨u, ?_, rfl, by rw [one_mul]⟩
      simpa only [one_mul] using hu
    · have h3 := isForwardSol_negate hu
      refine ⟨fun s => -u s, ?_, norm_neg _, by simp⟩
      have e1 : (fun s => -(-1 * Wr s)) = Wr := by
        funext s
        ring
      have e2 : -(y:ℂ) = ((-1 * y : ℝ):ℂ) := by
        push_cast
        ring
      rwa [e1, e2] at h3
  refine marks_bound' (V := fun s => σ * Wr s) (continuous_const.mul hWc) (by simp [hW0]) ht
    hq hqM ?_ ?_ ?_
  · intro y hy u hu hui
    obtain ⟨v, hv, hn, hi⟩ := flip y u hu
    rw [← hn]
    exact hlow _ (mul_ne_zero hσ0 hy.ne') v hv (by rw [hi, hui, mul_zero])
  · obtain ⟨v, hv⟩ := hex
    rcases hσ with rfl | rfl
    · refine ⟨v, ?_⟩
      simpa only [one_mul] using hv
    · have h3 := isForwardSol_negate hv
      refine ⟨fun s => -v s, ?_⟩
      have e1 : (fun s => -Wr s) = fun s => -1 * Wr s := by
        funext s
        ring
      have e2 : -((-1 * M : ℝ):ℂ) = (M:ℂ) := by
        push_cast
        ring
      rwa [e1, e2] at h3
  · intro u hu hui
    obtain ⟨v, hv, hn, hi⟩ := flip M u hu
    rw [← hn]
    exact hup v hv (by rw [hi, hui, mul_zero])

/-- The same for the images which `Stage.imageOf` gives. -/
theorem image_bounds {a : Stage} {t : ℝ≥0} (hac : Continuous a.W) (ha0 : a.W 0 = 0) {c C q M : ℝ} (hc : 0 ≤ c)
    (s : Side) (hq : 0 ≤ q) (hqM : q < M)
    (hlow : ∀ x : ℝ, x ≠ 0 → ∀ v, IsForwardSol a.toDrive.realDriver (x:ℂ) t v → (v t).im = 0 → c ≤ ‖v t‖)
    (hex : ∃ v, IsForwardSol a.toDrive.realDriver ((s.sign * M : ℝ):ℂ) t v)
    (hup : ∀ v, IsForwardSol a.toDrive.realDriver ((s.sign * M : ℝ):ℂ) t v → (v t).im = 0 → ‖v t‖ ≤ C) :
    c ≤ |a.imageOf s (s.sign * q) t - a.W t| ∧ |a.imageOf s (s.sign * q) t - a.W t| ≤ C := by
  set Wr := a.toDrive.realDriver with hWr
  have hWc : Continuous Wr := by
    show Continuous fun s : ℝ => a.W s.toNNReal
    fun_prop
  have hW0 : Wr 0 = 0 := by
    show a.W (0:ℝ).toNNReal = 0
    rw [Real.toNNReal_zero, ha0]
  have haW : a.W t = Wr t := by
    show a.W t = a.W (t:ℝ).toNNReal
    rw [Real.toNNReal_coe]
  have ht : (0:ℝ) ≤ t := t.coe_nonneg
  cases s with
  | right =>
    have h3 := side_bounds hWc hW0 ht (Or.inl rfl) hq hqM hlow hex hup
    simp only [one_mul] at h3
    have e3 : a.imageOf .right (Side.right.sign * q) t - a.W t = rightImg Wr q t - Wr t := by
      simp only [Side.sign, one_mul]
      rw [N10_6.imageOf_right hac ha0 hq, haW]
      rfl
    rw [e3, abs_of_nonneg (hc.trans h3.1)]
    exact h3
  | left =>
    have h3 := side_bounds hWc hW0 ht (Or.inr rfl) hq hqM hlow hex hup
    simp only [neg_one_mul] at h3
    have e3 : a.imageOf .left (Side.left.sign * q) t - a.W t =
        -(rightImg (fun s => -Wr s) q t - -Wr t) := by
      simp only [Side.sign, neg_one_mul]
      rw [N10_6.imageOf_left hac ha0 hq, haW]
      have e4 : (fun s : ℝ => -a.W s.toNNReal) = fun s => -Wr s := rfl
      rw [e4]
      ring
    rw [e3, abs_neg, abs_of_nonneg (hc.trans h3.1)]
    exact h3

/-- For a driver which is not continuous, all marks have one unspecified image. -/
theorem junk_image {a : Stage} (hac : ¬ Continuous a.W) (s : Side) (x : ℝ) :
    a.imageOf s x = Classical.epsilon fun _ : ℝ≥0 → ℝ => False := by
  have hjunk : s.select (IsLeftForceImage a.W x) (IsRightForceImage a.W x) = fun _ => False := by
    funext v
    cases s
    · exact propext ⟨fun h => hac h.1, False.elim⟩
    · exact propext ⟨fun h => hac h.1, False.elim⟩
  simp only [Stage.imageOf, hjunk]

/-- The reading after the cut, for a word with a mark at the start and one more on each side. -/
theorem after_cum {d : ChordData} {s : Side} {p q m : ℝ} (hw : d.w.atSide s = [(0, p), (s.sign * m, q)])
    (a : Stage) (t : ℝ≥0) (x : ℝ) :
    (d.after a t).w.cum s x = (if |a.imageOf s (s.sign * 0) t - a.W t| ≤ x then p else 0) +
      (if |a.imageOf s (s.sign * m) t - a.W t| ≤ x then q else 0) := by
  have e : (d.after a t).w.atSide s = (d.w.atSide s).map fun p => (a.imageOf s p.1 t - a.W t, p.2) := by
    cases s <;> rfl
  rw [cum_eq, e, hw]
  simp

end IGBlueprint.Lib.N11_4FrW

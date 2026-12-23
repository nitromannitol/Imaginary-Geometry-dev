import IGBlueprint.Lib.N42_2FinCover
import IGBlueprint.Lib.StrongMarkovConcat

/-!
# Node 42.2: a disc coordinate for the inverted chart

`slit_chart`: over the half plane and an interval of seen points, the inverted chart is a univalent
map of the disc, real on the real diameter. `exists_window`: a compact set of the half plane and of
seen points lies over such an interval with rational ends.
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N42_2

open IGBlueprint IGBlueprint.Lib.N5_2Fin IGBlueprint.Lib.N42_1Fin

variable {f : SphereMap} {q : Curve}

theorem side_right {r : ℝ} (h : 0 < r) : r ∈ Side.right.ray := by
  show 0 < (1 : ℝ) * r
  linarith

theorem side_left {r : ℝ} (h : r < 0) : r ∈ Side.left.ray := by
  show 0 < (-1 : ℝ) * r
  linarith

/-- Points between two seen points are seen. -/
theorem vis_between (hG : Geo f q) {a b : ℝ} (va : Vis422 f q (-a)) (vb : Vis422 f q b) (hb : 0 < b)
    {r : ℝ} (hr : r ≠ 0) (h1 : -a < r) (h2 : r < b) : Vis422 f q r := by
  rcases lt_or_gt_of_ne hr with h | h
  · refine va.shrink hG (side_left (by linarith)) (side_left h) ?_
    show (-1 : ℝ) * r ≤ -1 * -a
    linarith
  · refine vb.shrink hG (side_right hb) (side_right h) ?_
    show (1 : ℝ) * r ≤ 1 * b
    linarith

/-- The inverted chart at a seen point is real. -/
theorem Vis422.real (hG : Geo f q) {r : ℝ} (h : Vis422 f q r) :
    ∃ y : ℝ, inv422 f (realPt r) = realPt y := by
  obtain ⟨s, hs⟩ := exists_side h.1
  obtain ⟨y, -, -, -, h1, -⟩ := h.value hG hs
  exact ⟨_, h1⟩

/-- **The inverted chart over an interval of seen points.** -/
theorem slit_chart (hG : Geo f q) (hf : Hol f) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (va : Vis422 f q (-a)) (vb : Vis422 f q b) : ∃ S F : ℂ → ℂ, Sym 1 S ∧ Sym 1 F ∧
      (∀ z ∈ ball (0 : ℂ) 1, 0 ≤ z.im → inv422 f (pt (S z)) = pt (F z)) ∧
      (∀ x : ℝ, |x| < 1 → x ≠ 0 → Vis422 f q (S x).re) ∧
      ∀ ζ : ℂ, (0 < ζ.im ∨ ζ.im = 0 ∧ -a < ζ.re ∧ ζ.re < b) → ∃ z ∈ ball (0 : ℂ) 1, S z = ζ := by
  obtain ⟨S, hS, hSr, hSs⟩ := exists_slit ha hb
  have hvis : ∀ x : ℝ, |x| < 1 → x ≠ 0 → Vis422 f q (S x).re := fun x hx hx0 => by
    refine vis_between hG va vb hb (fun h => hx0 ?_) (hSr x hx).1 (hSr x hx).2
    have h1 : S x = S 0 := by rw [hS.real_eq hx, h, hS.zero, Complex.ofReal_zero]
    exact Complex.ofReal_eq_zero.1
      (hS.inj (Sym.mem_ball_real.2 hx) (mem_ball_self one_pos) h1)
  have hc := conf_inv hG hf
  -- the values are finite
  have hfin : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ z.im →
      inv422 f (pt (S z)) = pt (localCoord (inv422 f) (S z)) ∧
        (z.im = 0 → (localCoord (inv422 f) (S z)).im = 0) := by
    intro z hz hi
    rcases hi.eq_or_lt with h | h
    · have e : z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [← h])
      have hx : |z.re| < 1 := Sym.mem_ball_real.1 (e ▸ hz)
      obtain ⟨y, hy⟩ : ∃ y : ℝ, inv422 f (pt (S z)) = realPt y := by
        rw [e, hS.real_eq hx]
        by_cases h0 : z.re = 0
        · refine ⟨0, ?_⟩
          rw [h0, Complex.ofReal_zero, hS.zero, Complex.zero_re, Complex.ofReal_zero, inv422_zero hG]
          exact (congrArg pt Complex.ofReal_zero).symm
        · exact (hvis _ hx h0).real hG
      have h2 : localCoord (inv422 f) (S z) = (y : ℂ) := by
        show value (inv422 f (pt (S z))) = _
        rw [hy]
        rfl
      rw [h2]
      exact ⟨hy, fun _ => Complex.ofReal_im y⟩
    · have h1 : S z ∈ IGBlueprint.H := hS.up z hz h
      obtain ⟨h2, h3, -⟩ := inv422_up hG h1
      exact ⟨by rw [h3]; exact h2, fun h' => absurd h' h.ne'⟩
  set ψ : ℂ → ℂ := fun z => localCoord (inv422 f) (S z) with hψ
  have hup : MapsTo S (QuantumZipper.H ∩ ball 0 1) QuantumZipper.H := fun z hz => hS.up z hz.2 hz.1
  have hcont : ContinuousOn ψ (QuantumZipper.Hbar ∩ ball 0 1) := by
    intro z hz
    have h1 : ContinuousWithinAt (fun z => inv422 f (pt (S z))) (QuantumZipper.Hbar ∩ ball 0 1) z := by
      refine ContinuousWithinAt.comp (t := closure half) (g := inv422 f) (continuousOn_inv hG _ ?_) ?_ ?_
      · exact StrongMarkov.pt_mem_closure_half' (hS.nonneg hz.2 hz.1)
      · exact OnePoint.continuous_coe.continuousAt.comp_continuousWithinAt
          (hS.diff.continuousOn.mono inter_subset_right z hz)
      · exact fun w hw => StrongMarkov.pt_mem_closure_half' (hS.nonneg hw.2 hw.1)
    have h2 : inv422 f (pt (S z)) ≠ pole := by
      rw [(hfin z hz.2 hz.1).1]
      exact OnePoint.coe_ne_infty _
    exact (N4_5.continuousAt_value h2).tendsto.comp h1
  obtain ⟨F, hFd, hFi, hFe⟩ := N4_5U.exists_univalent_reflection (ψ := ψ) (R := 1)
    (hc.hol.comp (hS.diff.mono inter_subset_right) hup)
    (hc.inj.comp (hS.inj.mono inter_subset_right) hup)
    (hc.maps.comp hup) hcont (fun z hz h => (hfin z hz h.ge).2 h)
  have hFz : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ z.im → F z = ψ z := fun z hz hi => hFe ⟨hi, hz⟩
  refine ⟨S, F, hS, ⟨one_pos, hFd, hFi, fun x hx => ?_, fun z hz hi => ?_, ?_⟩, fun z hz hi => ?_,
    hvis, hSs⟩
  · have hx' := Sym.mem_ball_real.2 hx
    rw [hFz _ hx' (Complex.ofReal_im x).ge]
    exact (hfin _ hx' (Complex.ofReal_im x).ge).2 (Complex.ofReal_im x)
  · rw [hFz z hz hi.le]
    exact hc.maps (hup ⟨hi, hz⟩)
  · rw [hFz 0 (mem_ball_self one_pos) (by simp)]
    show value (inv422 f (pt (S 0))) = 0
    rw [hS.zero, inv422_zero hG]
    rfl
  · rw [hFz z hz hi]
    exact (hfin z hz hi).1

/-- On one side: a rational seen point beyond a compact set of seen points. -/
theorem exists_end (hG : Geo f q) {C : Set ℂ} (hC : IsCompact C)
    (h : ∀ ζ ∈ C, ζ.im = 0 → ζ.re = 0 ∨ Vis422 f q ζ.re) (s : Side) :
    ∃ p : ℚ, 0 < (p : ℝ) ∧ Vis422 f q (s.sign * p) ∧ ∀ ζ ∈ C, ζ.im = 0 → s.sign * ζ.re < p := by
  obtain ⟨r₀, hr₀, hv₀⟩ := exists_vis hG s
  have hK : IsCompact (insert r₀ (Complex.re '' (C ∩ {ζ | ζ.im = 0}))) :=
    ((hC.inter_right (isClosed_eq Complex.continuous_im continuous_const)).image
      Complex.continuous_re).insert r₀
  obtain ⟨x, hx, hmax⟩ := hK.exists_isMaxOn ⟨r₀, mem_insert _ _⟩
    (f := fun x => s.sign * x) (continuous_const.mul continuous_id).continuousOn
  have hx0 : 0 < s.sign * x := lt_of_lt_of_le hr₀ (hmax (mem_insert _ _))
  have hxv : Vis422 f q x := by
    rcases hx with rfl | ⟨ζ, ⟨hζ, hi⟩, rfl⟩
    · exact hv₀
    · refine (h ζ hζ hi).resolve_left fun h0 => ?_
      rw [h0, mul_zero] at hx0
      exact lt_irrefl _ hx0
  obtain ⟨r', hr', hlt, hv'⟩ := hxv.grow hG hx0
  obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn hlt
  have hp0 : 0 < (p : ℝ) := hx0.trans hp1
  have e : s.sign * (s.sign * (p : ℝ)) = p := by rw [← mul_assoc, N7_3Fin.sign_sq, one_mul]
  have hs : s.sign * (p : ℝ) ∈ s.ray := by
    show 0 < s.sign * (s.sign * (p : ℝ))
    rw [e]
    exact hp0
  refine ⟨p, hp0, hv'.shrink hG hr' hs (by rw [e]; exact hp2.le),
    fun ζ hζ hi => lt_of_le_of_lt (hmax (mem_insert_of_mem _ ⟨ζ, ⟨hζ, hi⟩, rfl⟩)) hp1⟩

/-- **A compact set over an interval of seen points.** -/
theorem exists_window (hG : Geo f q) {C : Set ℂ} (hC : IsCompact C)
    (h : ∀ ζ ∈ C, 0 < ζ.im ∨ ζ.im = 0 ∧ (ζ.re = 0 ∨ Vis422 f q ζ.re)) :
    ∃ a b : ℚ, 0 < (a : ℝ) ∧ 0 < (b : ℝ) ∧ Vis422 f q (-a) ∧ Vis422 f q b ∧
      ∀ ζ ∈ C, 0 < ζ.im ∨ ζ.im = 0 ∧ -a < ζ.re ∧ ζ.re < b := by
  have h' : ∀ ζ ∈ C, ζ.im = 0 → ζ.re = 0 ∨ Vis422 f q ζ.re := fun ζ hζ hi => by
    rcases h ζ hζ with h1 | h1
    · exact absurd hi h1.ne'
    · exact h1.2
  obtain ⟨a, ha, va, hal⟩ := exists_end hG hC h' .left
  obtain ⟨b, hb, vb, hbl⟩ := exists_end hG hC h' .right
  refine ⟨a, b, ha, hb, by simpa [Side.sign] using va, by simpa [Side.sign] using vb,
    fun ζ hζ => ?_⟩
  rcases h ζ hζ with h1 | h1
  · exact Or.inl h1
  · have h2 := hal ζ hζ h1.1
    have h3 := hbl ζ hζ h1.1
    simp only [Side.sign, neg_mul, one_mul] at h2 h3
    exact Or.inr ⟨h1.1, by linarith, h3⟩

end IGBlueprint.Lib.N42_2

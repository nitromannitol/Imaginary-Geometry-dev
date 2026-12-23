import IGBlueprint.Lib.N63_3FinBTra
import IGBlueprint.Lib.N63_3FinBCrv
import IGBlueprint.Lib.N63_3FinStr
import IGBlueprint.Lib.N63_6FinTpj
import IGBlueprint.Lib.N63_1FinShw

/-!
# Node 63.3: the germ between two charts at a genuine contact

`real_germ`: two charts which are real near `x₁` and `x₂`, with one value there, differ by a real germ. `mov_read`: the reading of the field next to a
genuine point, moved to `0`. `piece_arc`: the image of a part of a curve.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical ComplexConjugate

namespace IGBlueprint.Lib.N63_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_8Fin (Reads)

variable {M₁ M₂ : SphereMap} {x₁ x₂ r : ℝ}

/-- **The germ between two charts.** -/
theorem real_germ (I₁ : N63_1Fin.Inc M₁) (I₂ : N63_1Fin.Inc M₂) (hy₁ : ∀ᶠ x in 𝓝 x₁, M₁ (realPt x) ∈ range realPt)
    (hy₂ : ∀ᶠ x in 𝓝 x₂, M₂ (realPt x) ∈ range realPt) (h0 : M₁ (realPt x₁) = M₂ (realPt x₂)) (hr : 0 < r) :
    ∃ r₂ > 0, r₂ ≤ r ∧ InjOn M₂ (pt '' (closedBall (x₂ : ℂ) r₂ ∩ closure H)) ∧ ∃ G : ℂ → ℂ, ∃ R : ℝ, Gm G R ∧
      ∀ z : ℂ, 0 ≤ z.im → ‖z‖ < R → ‖G z‖ ≤ r₂ ∧ M₁ (pt (z + x₁)) = M₂ (pt (G z + x₂)) := by
  have hz0 : ((0 : ℝ) : ℂ) = 0 := Complex.ofReal_zero
  have J₁ := N63_1Fin.inc_shift I₁ x₁
  have e0 : (M₁ ∘ translate (x₁ : ℂ)) (pt 0) = M₂ (realPt x₂) := by
    rw [← h0]; show M₁ (pt (0 + (x₁ : ℂ))) = _; rw [zero_add]; rfl
  obtain ⟨r₂, hr₂, hr₂', hi, δ, hδ, T, T0, Tc, Td, Tu, Te⟩ := exists_tra J₁ I₂ hy₂ e0 hr
  obtain ⟨δ₁, hδ₁, hre⟩ := Metric.eventually_nhds_iff_ball.1 hy₁
  set R₀ := min δ δ₁ with hR₀
  have hR : 0 < R₀ := lt_min hδ hδ₁
  have hTr : ∀ z ∈ ball (((0 : ℝ) : ℂ)) R₀, z.im = 0 → (T z).im = 0 := fun z hz h => by
    rw [hz0, mem_ball_zero_iff] at hz
    obtain ⟨-, h1, h2⟩ := Te z h.ge (hz.le.trans (min_le_left _ _))
    have e : z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [h])
    obtain ⟨y, hy⟩ := hre (z.re + x₁) (by
      rw [mem_ball, Real.dist_eq, add_sub_cancel_right]
      exact ((Complex.abs_re_le_norm z).trans_lt hz).trans_le (min_le_right _ _))
    refine rl_of I₂ h1 (y := y) (h2.trans ?_)
    show M₁ (pt (z + (x₁ : ℂ))) = _
    rw [hy, e, ← Complex.ofReal_add]; rfl
  have hsub : ball (((0 : ℝ) : ℂ)) R₀ ∩ {z | 0 ≤ z.im} ⊆ {z | 0 ≤ z.im ∧ ‖z‖ ≤ δ} := fun z hz => by
    have h1 := hz.1
    rw [hz0, mem_ball_zero_iff] at h1
    exact ⟨hz.2, h1.le.trans (min_le_left _ _)⟩
  have hsub' : ∀ z ∈ ball (((0 : ℝ) : ℂ)) R₀, 0 < z.im → z ∈ halfDisk δ := fun z hz h => ⟨h, by
    rw [hz0] at hz; exact ball_subset_ball (min_le_left _ _) hz⟩
  obtain ⟨g, hg, hgu, hgl⟩ := N4_1.reflection_conj T 0 R₀ hR (Tc.mono hsub) (Td.mono fun z hz => hsub' z hz.1 hz.2) hTr
  have hgr : ∀ z ∈ ball (((0 : ℝ) : ℂ)) R₀, z.im = 0 → (g z).im = 0 := fun z hz h => by rw [hgu z hz h.ge]; exact hTr z hz h
  have hTi : InjOn T (halfDisk δ) := fun z hz w hw e => by
    have a1 := (Te z (le_of_lt hz.1) (by have := hz.2; rw [mem_ball_zero_iff] at this; exact this.le)).2.2
    have a2 := (Te w (le_of_lt hw.1) (by have := hw.2; rw [mem_ball_zero_iff] at this; exact this.le)).2.2
    rw [e, a2] at a1
    exact OnePoint.coe_injective (J₁.inj ⟨w, hw.1, rfl⟩ ⟨z, hz.1, rfl⟩ a1).symm
  obtain ⟨d, hd0, hdg⟩ := N4_6PositiveReal.reflected_deriv_positive hR hg hgr
    (fun z hz => by rw [hgu z hz.1 (le_of_lt hz.2)]; exact Tu (hsub' z hz.1 hz.2))
    (fun z hz w hw e => by
      rw [hgu z hz.1 (le_of_lt hz.2), hgu w hw.1 (le_of_lt hw.2)] at e
      exact hTi (hsub' z hz.1 hz.2) (hsub' w hw.1 hw.2) e)
  have hRH : N59_2Fin.RH g 0 R₀ := ⟨hg, fun x hx => hgr _ hx (by simp)⟩
  -- the derivative is positive near `0`
  obtain ⟨δ₂, hδ₂, hδ₂', hpos⟩ : ∃ δ₂ > 0, δ₂ ≤ R₀ ∧ ∀ z ∈ ball (((0 : ℝ) : ℂ)) δ₂, 0 < (deriv g z).re := by
    have h1 : ContinuousAt (fun z => (deriv g z).re) ((0 : ℝ) : ℂ) := Complex.continuous_re.continuousAt.comp
      ((hg.deriv isOpen_ball).continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hR)))
    have h2 : 0 < (deriv g ((0 : ℝ) : ℂ)).re := by rw [hdg]; exact hd0
    obtain ⟨e, he, h3⟩ := Metric.eventually_nhds_iff_ball.1 (h1.eventually (lt_mem_nhds h2))
    exact ⟨min e R₀, lt_min he hR, min_le_right _ _, fun z hz => h3 z (ball_subset_ball (min_le_left _ _) hz)⟩
  have hsb := ball_subset_ball (x := (((0 : ℝ) : ℂ))) hδ₂'
  have hlow : ∀ z ∈ ball (((0 : ℝ) : ℂ)) R₀, z.im < 0 → (g z).im < 0 := fun z hz h => by
    rw [hgl z hz h, Complex.conj_im, neg_lt_zero]
    have h1 : conj z ∈ ball (((0 : ℝ) : ℂ)) R₀ := by rw [hz0, mem_ball_zero_iff] at hz ⊢; rwa [Complex.norm_conj]
    exact Tu (hsub' _ h1 (by rw [Complex.conj_im]; linarith))
  obtain ⟨Ψ, R, ρ, hR', hRδ, hgm⟩ := N59_2Fin.exists_germ hδ₂ ⟨hg.mono hsb, fun x hx => hRH.real x (hsb hx)⟩ (fun z hz => hlow z (hsb hz)) hpos
  have hsc : ∀ z ∈ ball (0 : ℂ) R, z ∈ ball (((0 : ℝ) : ℂ)) R₀ := fun z hz => hsb (by rw [hz0]; exact ball_subset_ball hRδ hz)
  have hm : ∀ z : ℂ, ‖z‖ < R → z ∈ ball (((0 : ℝ) : ℂ)) R₀ := fun z hz => hsc z (by rwa [mem_ball_zero_iff])
  refine ⟨r₂, hr₂, hr₂', hi, fun z => g z - x₂, R, ⟨hR', ?_, ?_, ?_, fun z hz => ?_, fun x hx => ?_, fun z hz h => ?_⟩, fun z hz h => ?_⟩
  · exact (hg.mono hsc).sub_const _
  · intro z hz w hw e
    have h1 := hgm.injG
    rw [hz0] at h1
    exact h1 hz hw (sub_left_injective e)
  · show g 0 - x₂ = 0
    rw [hgu 0 (hsc 0 (mem_ball_self hR')) (by simp), T0, sub_self]
  · show 0 < (g z - (x₂ : ℂ)).im
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero, hgu z (hsc z hz.2) (le_of_lt hz.1)]
    exact Tu (hsub' z (hsc z hz.2) hz.1)
  · have h1 := hm (x : ℂ) (by rwa [Complex.norm_real, Real.norm_eq_abs])
    have h2 : deriv (fun z => g z - (x₂ : ℂ)) (x : ℂ) = deriv g x := deriv_sub_const _
    rw [h2]
    refine ⟨by rw [Complex.sub_im, Complex.ofReal_im, sub_zero]; exact hRH.real x h1, hRH.deriv.real x h1, hpos _ ?_⟩
    rw [hz0, mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact hx.trans_le hRδ
  · show (g z - (x₂ : ℂ)).im < 0
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero]; exact hlow z (hsc z hz) h
  · obtain ⟨h1, h2, h3⟩ := Te z hz (((hsub ⟨hm z h, hz⟩).2))
    show ‖g z - (x₂ : ℂ)‖ ≤ r₂ ∧ _ = M₂ (pt (g z - (x₂ : ℂ) + x₂))
    rw [sub_add_cancel, hgu z (hm z h) hz]
    exact ⟨by rw [← Complex.dist_eq]; exact h1, h3.symm⟩

/-- **The reading next to a genuine point.** -/
theorem mov_read {k v x : ℝ} {s : Side} {w : Word} {g : HField} (hr : Reads k w g) (hw : w.ordered) (hx : x ∈ s.ray) (hm : x ∉ w.marks)
    (hv : w.cum s |x| = v) : ∃ ε > 0, (∀ y ∈ ball x ε, y ∈ s.ray ∧ y ∉ w.marks ∧ w.cum s |y| = v) ∧
      boundaryValue (moveField hWin (x : ℂ) 0 g) {y | s.sign * y ∈ Ioo 0 ε} (s.sign * lam k * (1 + v)) := by
  have h1 := N14_1.eventually_cum_abs hw s hx hm
  have h2 : ∀ᶠ y in 𝓝 x, y ∉ w.marks := (N4_1.marks_finite w).isClosed.isOpen_compl.mem_nhds hm
  have h3 : ∀ᶠ y in 𝓝 x, 0 < s.sign * y := (isOpen_lt continuous_const (by fun_prop)).mem_nhds hx
  obtain ⟨ε, hε, h4⟩ := Metric.eventually_nhds_iff_ball.1 (h3.and (h2.and h1))
  have h5 : ∀ y ∈ ball x ε, y ∈ s.ray ∧ y ∉ w.marks ∧ w.cum s |y| = v := fun y hy => ⟨(h4 y hy).1, (h4 y hy).2.1, (h4 y hy).2.2.trans hv⟩
  refine ⟨ε, hε, h5, N63_6Fin.bv_move (I := ball x ε) (fun y hy => ?_) (hr s _ v ⟨isOpen_ball, ⟨⟨x, mem_ball_self hε⟩, ?_⟩, fun y hy => (h5 y hy).1, fun y hy => (h5 y hy).2.2⟩)⟩
  · have hy : s.sign * y ∈ Ioo 0 ε := hy
    rw [mem_ball, Real.dist_eq, add_sub_cancel_left]
    cases s <;> simp only [Side.sign] at hy <;> rw [abs_lt] <;> constructor <;> linarith [hy.1, hy.2]
  · exact (convex_ball x ε).isPreconnected

/-- **The image of a part of a curve.** -/
theorem piece_arc {c : Curve} {a b : ℝ} (hab : a ≤ b) {Φ : SphereMap} (hΦ : ContinuousOn Φ (c.run '' Icc a b)) :
    (c.part a b).map Φ = arc (fun t => Φ (c.run t)) a b := by
  have h1 : c.part a b = arc c.run a b := arc_part (φ := id) hab ⟨continuousOn_id, fun _ _ _ _ h => h, rfl, rfl, fun _ _ => rfl⟩
  rw [h1]
  unfold arc
  rw [N47_2Fin.map_ofFun (F := fun s => c.run (a + (b - a) * s)) ((N60_4Fin.run_cont c).comp (by fun_prop)).continuousOn (hΦ.mono ?_)]
  · rfl
  · rintro _ ⟨s, hs, rfl⟩; exact ⟨_, aff_in hab hs, rfl⟩

end IGBlueprint.Lib.N63_3Fin

import IGBlueprint.Lib.N65_1FinArmAvo
import IGBlueprint.Lib.N65_1FinArmCon

/-!
# Node 65.1, `ArmStep`: near a contact

`Cnt.lcl`: near the contact the chart of the chord is real, increasing on the line and injective on the closed half-plane.
`prev_hit`: if the images of the first points on the far parts of the line are not the image of the contact, then there are earlier contacts as near as one wishes.
`mis_use`: the image of the contact is not a point which the images of the chords avoid.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.Lib.N65_1Fin.ArmS

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (Slit)
open IGBlueprint.Lib.N64_4Fin (Arm)
open IGBlueprint.Lib.N63_3Fin (nmap nrun vv Oki nmap_vv lft)
open IGBlueprint.Lib.N6_5Fin (farBar isClosed_farBar)
open IGBlueprint.Lib.N62_6Fin (hdat)

theorem inj_real {x y : ℝ} (h : realPt x = realPt y) : x = y := N43_3Fin.realPt_injective h

/-- **The chart of the chord `j` near the contact.** -/
structure Lcl (a : Arrival) (j : ℕ) (x₀ y₀ R : ℝ) (ψ : ℝ → ℝ) : Prop where
  pos : 0 < R
  real : ∀ x, |x - x₀| < R → nmap a j (realPt x) = realPt (ψ x)
  mono : StrictMonoOn ψ {x | |x - x₀| < R}
  at0 : ψ x₀ = y₀
  inj : ∀ z w : ℂ, 0 ≤ z.im → 0 ≤ w.im → ‖z - x₀‖ < R → ‖w - x₀‖ < R → nmap a j (pt z) = nmap a j (pt w) → z = w

theorem Cnt.lcl {a : Arrival} {Θ : ℝ → ℝ} {t v τ x₀ y₀ : ℝ} {j : ℕ} (S : Slit a.stem a.z a.x a.port a.seam) (C : Cnt a Θ t v j τ x₀ y₀) :
    ∃ R ψ, Lcl a j x₀ y₀ R ψ := by
  obtain ⟨σ, hσ⟩ : ∃ σ : Side, σ.sign * a.port σ < σ.sign * vv a j x₀ := by
    rcases C.side with h4 | h4
    exacts [⟨_, h4.1⟩, ⟨_, h4.1⟩]
  have h1 := (N63_3Fin.oki_near C.oki).and ((N63_3Fin.vv_cont C.oki).tendsto.eventually (N63_3Fin.out_open a σ hσ))
  obtain ⟨R, hR, hb⟩ := Metric.eventually_nhds_iff.1 h1
  have hb' : ∀ x, |x - x₀| < R → (Oki a j x ∧ lft a j x = lft a j x₀) ∧ σ.sign * a.port σ < σ.sign * vv a j x := fun x hx => hb (by rwa [Real.dist_eq])
  set ψ : ℝ → ℝ := fun x => (N59_2Fin.hf a.stem (vv a j x)).re with hψ
  have hr : ∀ x, |x - x₀| < R → nmap a j (realPt x) = realPt (ψ x) := fun x hx => by
    obtain ⟨⟨h2, -⟩, h3⟩ := hb' x hx
    obtain ⟨p, hp, -⟩ := N63_3Fin.out_pt S σ h3
    rw [nmap_vv h2, hp]
    have : ψ x = (value (a.stem.hydroChart (realPt (vv a j x)))).re := rfl
    rw [this, hp]; exact congrArg realPt (Complex.ofReal_re p).symm
  have h0 : |x₀ - x₀| < R := by simpa using hR
  have hat : ψ x₀ = y₀ := inj_real ((hr x₀ h0).symm.trans C.img)
  refine ⟨R, ψ, hR, hr, fun x hx y hy hxy => ?_, hat, ?_⟩
  · obtain ⟨⟨h2, h3⟩, h4⟩ := hb' x hx
    obtain ⟨⟨h5, h6⟩, h7⟩ := hb' y hy
    exact N63_3Fin.hf_lt S σ h4 h7 (N63_3Fin.vv_mono S h2 h5 (h6.trans h3.symm) hxy)
  · obtain ⟨L, θ, hS, hL⟩ := exists_chart (nmap_inc S j) hR (fun y hy => ⟨_, hr y hy⟩) C.img
    have hRC : (R:ℂ) ≠ 0 := ofReal_ne_zero.2 hR.ne'
    have key : ∀ z : ℂ, 0 ≤ z.im → ‖z - x₀‖ < R → (z - x₀) / R ∈ ball (0:ℂ) 1 ∧ nmap a j (pt z) = pt (y₀ + L ((z - x₀) / R)) := fun z hz hzR => by
      have h1 : (z - x₀) / R ∈ ball (0:ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_div, norm_real, Real.norm_of_nonneg hR.le, div_lt_one hR]; exact hzR
      refine ⟨h1, ?_⟩
      have h2 := hL _ h1 (by
        rw [Complex.div_ofReal_im, sub_im, ofReal_im, sub_zero]; exact div_nonneg hz hR.le)
      rwa [mul_div_cancel₀ _ hRC, add_sub_cancel] at h2
    intro z w hz hw hzR hwR e
    obtain ⟨a1, a2⟩ := key z hz hzR
    obtain ⟨b1, b2⟩ := key w hw hwR
    rw [a2, b2] at e
    have h3 : L ((z - x₀) / R) = L ((w - x₀) / R) := add_left_cancel (OnePoint.coe_injective e)
    have h4 := hS.inj a1 b1 h3
    have h5 := (div_left_inj' hRC).1 h4
    exact sub_left_inj.1 h5

variable {c : Curve} {Ψ : SphereMap} {τ x₀ y₀ : ℝ}

/-- The curve stays near a real point for a short time. -/
theorem near_run (hcu : c.trace ⊆ closure half) (hx : c.run τ = realPt x₀) {r : ℝ} (hr : 0 < r) :
    ∃ θ > 0, ∀ s ∈ Icc (0:ℝ) 1, |s - τ| < θ → c.run s ∈ pt '' hdat x₀ r := by
  have hO : IsOpen (pt '' ball (x₀:ℂ) r) := OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball
  have h1 : ∀ᶠ s in 𝓝 τ, c.run s ∈ pt '' ball (x₀:ℂ) r :=
    (N17_2Window.continuous_run c).continuousAt.eventually (hO.mem_nhds (by rw [hx]; exact ⟨x₀, mem_ball_self hr, rfl⟩))
  obtain ⟨θ, hθ, h2⟩ := Metric.eventually_nhds_iff.1 h1
  refine ⟨θ, hθ, fun s hs hsτ => ?_⟩
  obtain ⟨z, hz, e⟩ := h2 (by rwa [Real.dist_eq])
  refine ⟨z, ⟨N59_2Fin.closure_half_im (by rw [show pt z = c.run s from e]; exact hcu ⟨s, hs, rfl⟩), ?_⟩, e⟩
  rw [← dist_eq_norm]; exact (mem_ball.1 hz).le

theorem hdat_sub {x x' r r' : ℝ} (h : |x - x'| + r ≤ r') : hdat x r ⊆ hdat x' r' := fun z hz => ⟨hz.1, by
  have h1 : ‖z - x'‖ ≤ ‖z - x‖ + ‖(x:ℂ) - x'‖ := by rw [show z - x' = (z - x) + ((x:ℂ) - x') by ring]; exact norm_add_le _ _
  have h2 : ‖(x:ℂ) - x'‖ = |x - x'| := by rw [← ofReal_sub, norm_real, Real.norm_eq_abs]
  linarith [hz.2]⟩

/-- **Earlier contacts.** -/
theorem prev_hit (A : Arm c) (hτ : τ ∈ Ioo (0:ℝ) 1) (hx : c.run τ = realPt x₀) {q : Side} (hq : 0 < q.sign * x₀)
    (h : ∀ y : ℚ, (0:ℝ) < y → Fst Ψ c q y ≠ Ψ (realPt x₀)) {θ δ : ℝ} (h0 : 0 ≤ θ) (hθ : θ < τ) (hδ : 0 < δ) :
    ∃ τ' ∈ Ioo θ τ, ∃ x', c.run τ' = realPt x' ∧ |x' - x₀| < δ ∧ q.sign * x' < q.sign * x₀ := by
  have hs : q.sign * q.sign = 1 := by cases q <;> norm_num [Side.sign]
  have hσ : q.sign = 1 ∨ q.sign = -1 := by cases q <;> simp [Side.sign]
  have hτI := Ioo_subset_Icc_self hτ
  -- the first part of the curve is away from the contact
  have hK : IsClosed (c.run '' Icc 0 θ) := (isCompact_Icc.image (N17_2Window.continuous_run c)).isClosed
  have hKx : realPt x₀ ∉ c.run '' Icc 0 θ := by
    rintro ⟨s, hs', e⟩
    have := A.simple ⟨hs'.1, hs'.2.trans (hθ.le.trans hτ.2.le)⟩ hτI (e.trans hx.symm)
    linarith [hs'.2]
  have h1 : ∀ᶠ x in 𝓝 x₀, realPt x ∉ c.run '' Icc 0 θ :=
    (OnePoint.continuous_coe.comp continuous_ofReal : Continuous realPt).continuousAt.eventually (hK.isOpen_compl.mem_nhds hKx)
  obtain ⟨η, hη, h2⟩ := Metric.eventually_nhds_iff.1 h1
  obtain ⟨y, hy1, hy2⟩ := exists_rat_btwn (show max (q.sign * x₀ - min η δ) 0 < q.sign * x₀ from max_lt (by linarith [lt_min hη hδ]) hq)
  have hy0 : (0:ℝ) < y := (le_max_right _ _).trans_lt hy1
  have hy3 : q.sign * x₀ - min η δ < y := (le_max_left _ _).trans_lt hy1
  obtain ⟨a1, a2, a3, -⟩ := N47_4Fin.run_firstTime_mem (isClosed_farBar q y) hτI (by rw [hx]; exact .inr ⟨q.sign * x₀, hy2.le, by
    show realPt (q.sign * (q.sign * x₀)) = _; rw [← mul_assoc, hs, one_mul]⟩)
  set T := c.firstTime (farBar q y) with hT
  have hT1 : T < 1 := a3.trans_lt hτ.2
  rcases a1 with a1 | ⟨r, hr, a1⟩
  · have := A.simple a2 ⟨zero_le_one, le_rfl⟩ (a1.trans A.finish.symm); linarith
  have hr : (y:ℝ) ≤ r := hr
  have a1 : c.run T = realPt (q.sign * r) := a1.symm
  have e1 : q.sign * (q.sign * r) = r := by rw [← mul_assoc, hs, one_mul]
  have hTτ : T < τ := lt_of_le_of_ne a3 fun e => h y hy0 (by unfold Fst; rw [← hT, e, hx])
  have hlt : r < q.sign * x₀ := by
    have := A.order hσ a2 hτI hTτ a1 hx (by rw [e1]; linarith) hq
    rwa [e1] at this
  have hd : |q.sign * r - x₀| < min η δ := by
    have e2 : q.sign * r - x₀ = q.sign * (r - q.sign * x₀) := by linear_combination x₀ * hs
    have e3 : |q.sign| = 1 := by cases q <;> simp [Side.sign]
    rw [e2, abs_mul, e3, one_mul, abs_sub_lt_iff]; constructor <;> linarith
  refine ⟨T, ⟨?_, hTτ⟩, q.sign * r, a1, hd.trans_le (min_le_right _ _), by rw [e1]; exact hlt⟩
  by_contra hc
  exact h2 (y := q.sign * r) (by rw [Real.dist_eq]; exact hd.trans_le (min_le_left _ _)) ⟨T, ⟨a2.1, not_lt.1 hc⟩, a1⟩

/-- **The image of the contact is not a fixed point.** -/
theorem mis_use (hcu : c.trace ⊆ closure half) (hc : ContinuousOn Ψ (closure half)) (hτ : τ ∈ Ioo (0:ℝ) 1) (hx : c.run τ = realPt x₀) {R : ℝ} (hR : 0 < R)
    (hreal : ∀ x, |x - x₀| < R → ∃ y, Ψ (realPt x) = realPt y) (hy : Ψ (realPt x₀) = realPt y₀) {ξ : ℝ}
    (h : ∀ x₁ r M a b : ℚ, (0:ℝ) < r → (0:ℝ) < a → (a:ℝ) ≤ b → (b:ℝ) < 1 → Mis Ψ c ξ x₁ r M a b) : ξ ≠ y₀ := by
  obtain ⟨M, hM⟩ := exists_rat_gt |y₀|
  have hO : IsOpen (pt '' ball (0:ℂ) M) := OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball
  have hcl : ∀ y : ℝ, realPt y ∈ closure half := fun y => N4_5.pt_mem_closure_half (by simp)
  have hcr : Continuous fun x : ℝ => Ψ (realPt x) :=
    continuousOn_univ.1 (hc.comp (OnePoint.continuous_coe.comp continuous_ofReal : Continuous realPt).continuousOn fun x _ => hcl x)
  have h1 : ∀ᶠ x in 𝓝 x₀, Ψ (realPt x) ∈ pt '' ball (0:ℂ) M := hcr.continuousAt.eventually (hO.mem_nhds (by
    show Ψ (realPt x₀) ∈ _
    rw [hy]; exact ⟨y₀, by rw [mem_ball_zero_iff, norm_real]; exact hM, rfl⟩))
  obtain ⟨R₁, hR₁, h2⟩ := Metric.eventually_nhds_iff.1 h1
  obtain ⟨r, hr0, hr⟩ := exists_rat_btwn (show 0 < min R R₁ / 2 by have := lt_min hR hR₁; linarith)
  obtain ⟨x₁, hx1, hx2⟩ := exists_rat_btwn (show x₀ - r/4 < x₀ by linarith)
  have hx3 : |(x₁:ℝ) - x₀| < r/4 := by rw [abs_sub_lt_iff]; constructor <;> linarith
  obtain ⟨θ, hθ, h3⟩ := near_run hcu hx (show (0:ℝ) < r/4 by linarith)
  obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show max 0 (τ - θ) < τ from max_lt hτ.1 (by linarith))
  obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show τ < min 1 (τ + θ) from lt_min hτ.2 (by linarith))
  have ha3 := (le_max_left _ _).trans_lt ha1
  have ha4 := (le_max_right _ _).trans_lt ha1
  have hb3 := hb2.trans_le (min_le_left _ _)
  have hb4 := hb2.trans_le (min_le_right _ _)
  have hab : (a:ℝ) ≤ b := (ha2.trans hb1).le
  have htr : (c.part a b).trace = c.run '' Icc (a:ℝ) b := N15_1.trace_part _ ha3.le hab hb3.le
  have hsub : (c.part a b).trace ⊆ pt '' hdat x₁ (r/2) := by
    rw [htr]; rintro _ ⟨s, hs, rfl⟩
    refine image_mono (hdat_sub ?_) (h3 s ⟨ha3.le.trans hs.1, hs.2.trans hb3.le⟩ (by rw [abs_sub_lt_iff]; constructor <;> linarith [hs.1, hs.2]))
    rw [abs_sub_comm]; linarith
  have h4 := h x₁ r M a b hr0 ha3 hab hb3 (fun y hy' => ?_) hsub
  · rintro rfl
    refine h4 ?_
    rw [map_tr _ _ (hc.mono fun p hp => ?_), htr]
    · exact ⟨_, ⟨τ, ⟨ha2.le, hb1.le⟩, rfl⟩, by rw [hx, hy]⟩
    · obtain ⟨z, hz, rfl⟩ := hsub hp; exact N4_5.pt_mem_closure_half hz.1
  · have h5 : |(y:ℝ) - x₀| < min R R₁ := by
      have := abs_add_le ((y:ℝ) - x₁) (x₁ - x₀)
      rw [sub_add_sub_cancel] at this; linarith
    obtain ⟨y', e⟩ := hreal y (h5.trans_le (min_le_left _ _))
    obtain ⟨z, hz, e'⟩ := h2 (y := (y:ℝ)) (by rw [Real.dist_eq]; exact h5.trans_le (min_le_right _ _))
    have e2 : z = (y':ℂ) := OnePoint.coe_injective (e'.trans e)
    rw [e2, mem_ball_zero_iff, norm_real, Real.norm_eq_abs] at hz
    exact ⟨y', ⟨(abs_lt.1 hz).1.le, (abs_lt.1 hz).2.le⟩, e.symm⟩

end IGBlueprint.Lib.N65_1Fin.ArmS

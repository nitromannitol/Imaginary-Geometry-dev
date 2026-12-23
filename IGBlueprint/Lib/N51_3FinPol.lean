import IGBlueprint.Lib.N51_3FinCro
import IGBlueprint.Lib.N36_2FinBlo
import IGBlueprint.Lib.N4_5
import IGBlueprint.Lib.N51_1FinTreFwd

/-!
# Node 51.3: a curve to infinity separates each point from infinity (2)

`pole_split`: if a curve to infinity separates boundary points on both sides, arbitrarily far away, from infinity before its end, then it separates each
interior point from infinity before its end.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N51_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N36_2Fin (Past Sv isClosed_past exists_cell past_mono far_nhds)
open IGBlueprint.Lib.N51_1Fin.Tre (Av trace_past)

local notation "I" => unitInterval

/-- A free ray gives an available target. -/
theorem ray_av {P : Set Sph} (hP : IsClosed P) (hp : pole ∉ P) {J : Set ℝ} (hJ : IsPreconnected J) (hcl : pole ∈ closure ((fun x : ℝ => pt x) '' J))
    (hd : ∀ x ∈ J, pt (x : ℂ) ∉ P) {x : ℝ} (hx : x ∈ J) :
    pt (x : ℂ) ∉ P ∧ pole ∉ P ∧ ∃ A, IsComp (half \ P) A ∧ pt (x : ℂ) ∈ closure A ∧ pole ∈ closure A := by
  have hc : Continuous fun x : ℝ => pt (x : ℂ) := OnePoint.continuous_coe.comp Complex.continuous_ofReal
  have hJ1 := hJ.image _ hc.continuousOn
  have h1 : IsPreconnected (((fun x : ℝ => pt x) '' J) ∪ {pole}) :=
    hJ1.subset_closure subset_union_left (union_subset subset_closure (singleton_subset_iff.2 hcl))
  have h2 : ((fun x : ℝ => pt x) '' J) ∪ {pole} ⊆ closure half := by
    rintro _ (⟨y, -, rfl⟩ | rfl)
    · exact N9_8.realPt_mem_closure_half y
    · exact N17_2Chart.pole_mem
  have h3 : Disjoint (((fun x : ℝ => pt x) '' J) ∪ {pole}) P := by
    rw [disjoint_left]
    rintro _ (⟨y, hy, rfl⟩ | rfl)
    · exact hd y hy
    · exact hp
  have h4 := cell_const hP h1 h2 h3 (Or.inl ⟨x, hx, rfl⟩) (Or.inr rfl)
  have c1 := exists_cell hP (N9_8.realPt_mem_closure_half x) (hd x hx)
  have c2 := exists_cell hP N17_2Chart.pole_mem hp
  obtain ⟨z, hz, hz'⟩ := c2.comp
  exact ⟨hd x hx, hp, _, ⟨z, c2.sub hz, hz'⟩, h4 ▸ c1.mem_closure, c2.mem_closure⟩

theorem pole_ray {J : Set ℝ} (h : ∀ R : ℝ, ∃ x ∈ J, R < |x|) : pole ∈ closure ((fun x : ℝ => pt x) '' J) := by
  rw [mem_closure_iff_nhds]
  intro O hO
  obtain ⟨r, -, hr⟩ := far_nhds hO
  obtain ⟨x, hx, hx'⟩ := h r
  exact ⟨_, hr _ (by rw [Complex.norm_real]; exact hx'), x, hx, rfl⟩

/-- **A curve to infinity separates each interior point from infinity before its end**, if it does so for boundary points on both sides. -/
theorem pole_split {c : Curve} (ht : c.trace ⊆ closure half) (h1 : c.run 1 = pole) (hoff : ∀ t ∈ Ico (0:ℝ) 1, c.run t ≠ pole)
    (hs : ∀ R : ℝ, ∃ a b : ℝ, a < -R ∧ R < b ∧ (∃ t ∈ Ico (0:ℝ) 1, ¬ Av (pt a) pole (c.part 0 t)) ∧ ∃ t ∈ Ico (0:ℝ) 1, ¬ Av (pt b) pole (c.part 0 t))
    {y : ℂ} (hy : y ∈ H) : ∃ ρ ∈ Ico (0:ℝ) 1, pt y ∉ Sv (Past c ρ) pole := by
  by_contra! hcon
  have hcr := N17_2Window.continuous_run c
  have hval : ∀ t ∈ Ico (0:ℝ) 1, c.run t = pt (value (c.run t)) := fun t ht' => by
    obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 (hoff t ht')
    rw [← hz]; rfl
  have hvc : ContinuousOn (fun t => value (c.run t)) (Ico 0 1) := fun t ht' =>
    (ContinuousAt.comp (f := c.run) (N4_5.continuousAt_value (hoff t ht')) hcr.continuousAt).continuousWithinAt
  have hpP : ∀ t ∈ Ico (0:ℝ) 1, pole ∉ Past c t := by
    rintro t ht' ⟨s, hs', e⟩; exact hoff s ⟨hs'.1, hs'.2.trans_lt ht'.2⟩ e
  -- after `t₃` the curve is far away
  obtain ⟨t₃, h3, h3'⟩ : ∃ t₃ ∈ Ico (0:ℝ) 1, ∀ t ∈ Ico t₃ 1, ‖y‖ < ‖value (c.run t)‖ := by
    have hO : IsOpen (pt '' closedBall (0:ℂ) ‖y‖)ᶜ := ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed.isOpen_compl
    obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 (hO.preimage hcr) 1 (by
      show c.run 1 ∉ _
      rw [h1]; rintro ⟨z, -, e⟩; exact OnePoint.coe_ne_infty z e)
    refine ⟨max 0 (1 - δ/2), ⟨le_max_left _ _, max_lt zero_lt_one (by linarith)⟩, fun t ht' => ?_⟩
    have ht0 : t ∈ Ico (0:ℝ) 1 := ⟨(le_max_left _ _).trans ht'.1, ht'.2⟩
    have h4 := hb (show t ∈ ball (1:ℝ) δ by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [(le_max_right _ _).trans ht'.1, ht'.2])
    by_contra! h5
    exact h4 ⟨_, by rwa [mem_closedBall_zero_iff], (hval t ht0).symm⟩
  obtain ⟨R₃, hR₃⟩ := isCompact_Icc.exists_bound_of_continuousOn (hvc.mono (show Icc 0 t₃ ⊆ Ico 0 1 from fun x hx => ⟨hx.1, hx.2.trans_lt h3.2⟩))
  obtain ⟨a, b, ha, hb, ⟨t₁, ht₁, h5⟩, t₂, ht₂, h6⟩ := hs (max ‖y‖ R₃)
  have hya : a < -‖y‖ := ha.trans_le (neg_le_neg (le_max_left _ _))
  have hyb : ‖y‖ < b := (le_max_left _ _).trans_lt hb
  have hRa : a < -R₃ := ha.trans_le (neg_le_neg (le_max_right _ _))
  have hRb : R₃ < b := (le_max_right _ _).trans_lt hb
  set s := max t₃ (max t₁ t₂) with hsd
  have hsI : s ∈ Ico (0:ℝ) 1 := ⟨h3.1.trans (le_max_left _ _), max_lt h3.2 (max_lt ht₁.2 ht₂.2)⟩
  have hs1 : t₁ ≤ s := (le_max_left _ _).trans (le_max_right _ _)
  have hs2 : t₂ ≤ s := (le_max_right _ _).trans (le_max_right _ _)
  have hs3 : t₃ ≤ s := le_max_left _ _
  have hsub : Icc t₃ s ⊆ Ico 0 1 := fun x hx => ⟨h3.1.trans hx.1, hx.2.trans_lt hsI.2⟩
  set M := (fun t => value (c.run t)) '' Icc t₃ s with hM
  have hMc : IsCompact M := isCompact_Icc.image_of_continuousOn (hvc.mono hsub)
  have hMp : IsPreconnected M := isPreconnected_Icc.image _ (hvc.mono hsub)
  have hM0 : ∀ z ∈ M, 0 ≤ z.im := by
    rintro _ ⟨t, ht', rfl⟩
    have h7 := hsub ht'
    exact N1_1.mem_closure_half (by rw [← hval t h7]; exact ht ⟨t, ⟨h7.1, h7.2.le⟩, rfl⟩)
  have hMy : ∀ z ∈ M, ‖y‖ < ‖z‖ := by
    rintro _ ⟨t, ht', rfl⟩; exact h3' t ⟨ht'.1, ht'.2.trans_lt hsI.2⟩
  -- a real point outside the ball which is on the curve is in `M`
  have inM : ∀ x : ℝ, R₃ < |x| → pt (x : ℂ) ∈ Past c s → (x : ℂ) ∈ M := by
    rintro x hx ⟨t, ht', e⟩
    have h7 : value (c.run t) = x := by rw [e]; rfl
    refine ⟨t, ⟨?_, ht'.2⟩, h7⟩
    by_contra! h8
    have := hR₃ t ⟨ht'.1, h8.le⟩
    rw [h7, Complex.norm_real] at this
    exact absurd hx (not_lt.2 this)
  have side : ∀ (J : Set ℝ) (x t : ℝ), IsPreconnected J → (∀ R : ℝ, ∃ x ∈ J, R < |x|) → x ∈ J → t ∈ Ico (0:ℝ) 1 → t ≤ s → (∀ x' ∈ J, R₃ < |x'|) →
      ¬ Av (pt x) pole (c.part 0 t) → ∃ x' ∈ J, (x' : ℂ) ∈ M := fun J x t hJ hJ' hx ht' hts hJR hn => by
    by_contra! h7
    refine hn ?_
    have e : (c.part 0 t).trace = Past c t := trace_past c ⟨ht'.1, ht'.2.le⟩
    have := ray_av (isClosed_past c t) (hpP t ht') hJ (pole_ray hJ')
      (fun x' hx' h8 => h7 x' hx' (inM x' (hJR x' hx') (past_mono c hts h8))) hx
    unfold Av; rw [e]; exact this
  obtain ⟨a', ha', haM⟩ := side (Iic a) a t₁ isPreconnected_Iic (fun R => ⟨min a (-(|R| + 1)), mem_Iic.2 (min_le_left _ _), by
    rw [abs_of_neg (lt_of_le_of_lt (min_le_right _ _) (by linarith [abs_nonneg R]))]
    linarith [min_le_right a (-(|R| + 1)), le_abs_self R]⟩) (le_refl a) ht₁ hs1 (fun x hx => lt_abs.2 (Or.inr (by linarith [mem_Iic.1 hx]))) h5
  obtain ⟨b', hb', hbM⟩ := side (Ici b) b t₂ isPreconnected_Ici (fun R => ⟨max b (|R| + 1), mem_Ici.2 (le_max_left _ _), by
    rw [abs_of_pos (lt_of_lt_of_le (by linarith [abs_nonneg R]) (le_max_right _ _))]
    linarith [le_max_right b (|R| + 1), le_abs_self R]⟩) (le_refl b) ht₂ hs2 (fun x hx => lt_abs.2 (Or.inl (hRb.trans_le hx))) h6
  -- the connected set from the real line to infinity
  have cl := exists_cell (isClosed_past c s) N17_2Chart.pole_mem (hpP s hsI)
  have hP2 : IsPreconnected (pt ⁻¹' Sv (Past c s) pole) := cl.conn.preimage_of_isOpenMap OnePoint.coe_injective
    OnePoint.isOpenEmbedding_coe.isOpenMap fun x hx => by obtain ⟨w, -, e⟩ := (cl.sub hx).1; exact ⟨w, e⟩
  have hseg : IsPreconnected (segment ℝ ((y.re : ℝ) : ℂ) y) := (convex_segment _ _).isPreconnected
  have hre := Complex.abs_re_le_norm y
  have hS : IsPreconnected (segment ℝ ((y.re : ℝ) : ℂ) y ∪ pt ⁻¹' Sv (Past c s) pole) :=
    hseg.union y (right_mem_segment ℝ _ _) (hcon s hsI) hP2
  have hsb : segment ℝ ((y.re : ℝ) : ℂ) y ⊆ closedBall 0 ‖y‖ :=
    (convex_closedBall (0:ℂ) ‖y‖).segment_subset (by rw [mem_closedBall_zero_iff, Complex.norm_real]; exact hre) (by rw [mem_closedBall_zero_iff])
  have hsi : segment ℝ ((y.re : ℝ) : ℂ) y ⊆ {z : ℂ | 0 ≤ z.im} :=
    (convex_halfSpace_im_ge (0:ℝ)).segment_subset (by simp) (show 0 ≤ y.im from (show 0 < y.im from hy).le)
  obtain ⟨RM, hRM⟩ := hMc.isBounded.exists_norm_le
  obtain ⟨N, n1, n2, n3⟩ := cl.near
  obtain ⟨r, hr, hr'⟩ := far_nhds (n1.mem_nhds n2)
  have hwn : ‖((max r (RM + 1) + 1 : ℝ) : ℂ) * Complex.I‖ = max r (RM + 1) + 1 := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith [le_max_left r (RM + 1)])]
  have hw : pt (((max r (RM + 1) + 1 : ℝ) : ℂ) * Complex.I) ∈ Sv (Past c s) pole := n3 ⟨hr' _ (by rw [hwn]; linarith [le_max_left r (RM + 1)]),
    _, by show 0 < (_ : ℂ).im; simp; linarith [le_max_left r (RM + 1)], rfl⟩
  have hfin := cross hMc hMp hM0 haM hbM (u := y.re) (by linarith [mem_Iic.1 ha', (abs_le.1 hre).1]) (by linarith [mem_Ici.1 hb', (abs_le.1 hre).2]) hS
    (by
      rintro z (hz | hz)
      · exact hsi hz
      · exact N1_1.mem_closure_half (subset_closure (cl.sub hz).1))
    (Or.inl (left_mem_segment ℝ _ _)) (by
      rw [disjoint_left]
      rintro z (hz | hz) hzM
      · exact absurd (hMy z hzM) (not_lt.2 (by simpa using hsb hz))
      · refine (cl.sub hz).2 ?_
        obtain ⟨t, ht', rfl⟩ := hzM
        rw [← hval t (hsub ht')]; exact ⟨t, ⟨(hsub ht').1, ht'.2⟩, rfl⟩)
    (R := RM + 1) (fun z hz => by linarith [hRM z hz]) (Or.inr hw)
  rw [hwn] at hfin
  linarith [le_max_right r (RM + 1)]

end IGBlueprint.Lib.N51_3Fin

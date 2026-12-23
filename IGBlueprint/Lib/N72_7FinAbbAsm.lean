import IGBlueprint.Lib.N72_7FinAbbCht
import IGBlueprint.Lib.N72_3FinCfgCrv

/-!
# Node 72.7, `AbkBnk`: the wall piece in the angle coordinate

`Pc`: the wall piece on its own clock, in the chart to the disc. `pc_back`: the path runs it backwards. `pc_dense`: no piece of it is on the circle. **`abkBnk`**.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_7Fin.Abk

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin.Roo (cv)
open IGBlueprint.Lib.N47_2Fin (Whole clk clk_mem clk_mono continuous_clk)
open IGBlueprint.Lib.N72_3Fin.Lap (em_cont em_bij)

local notation "E" => N72_3Fin.Lap.em
local notation "𝕀" => unitInterval

variable {r : Radial} {τ σ : ℝ≥0} {α g ε ρ η l c : ℝ} {A : Curve}

/-- The wall in the chart to the disc. -/
def gw (r : Radial) (τ : ℝ≥0) (A : Curve) (u : ℝ) : Sph := Gg r τ (value (A.run u))

theorem gg_cont (hA : N23_1Fin.AllGen r.W) : ContinuousOn (Gg r τ) {z | 0 ≤ z.im} :=
  OnePoint.continuous_coe.comp_continuousOn (Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul (em_cont hA)))

theorem gg_disc (hA : N23_1Fin.AllGen r.W) {z : ℂ} (hz : 0 < z.im) : Gg r τ z ∈ disc := by
  refine N72_2Fin.mem_disc.2 ?_
  rw [norm_exp_I, Real.exp_lt_one_iff]
  linarith [em_up (τ := τ) hA hz]

section
variable (R : Rg r.W τ α g ε ρ) (h : Fr r.W τ α g) (P : RP (r.rest τ) A ρ η σ l c)
include R h P

omit R in
theorem place {u : ℝ} (hu : u ∈ Icc l 1) : value (A.run u) ∈ Pl ρ ∧ A.run u = pt (value (A.run u)) := by
  obtain ⟨s, hs, e⟩ := P.seen u hu
  rw [e]
  refine ⟨⟨Fnr.cv_im (r := r.rest τ) (N28_1Fin.allGen_shift h.gen τ) s, P.near s hs.le, fun h0 => ?_⟩, rfl⟩
  exact (P.real u hu _ (e.trans (congrArg pt (re_place h0)))).1

theorem gw_inj (hA : A.Simple) : InjOn (gw r τ A) (Icc l 1) := fun u hu u' hu' e => by
  obtain ⟨h1, h2⟩ := place h P hu
  obtain ⟨h3, h4⟩ := place h P hu'
  have h5 := R.exp_eq h h1 h3.1 h3.2.1 (OnePoint.coe_injective e)
  exact hA ⟨P.time.1.le.trans hu.1, hu.2⟩ ⟨P.time.1.le.trans hu'.1, hu'.2⟩ (by rw [h2, h4, h5])

omit R in
theorem val_cont : ContinuousOn (fun u => value (A.run u)) (Icc l 1) := fun u hu => by
  refine ContinuousAt.continuousWithinAt (ContinuousAt.comp (f := A.run) (g := value) ?_ (N17_2Window.continuous_run A).continuousAt)
  rw [(place h P hu).2]; exact N59_2Fin.continuousAt_value

omit R in
theorem gw_cont : ContinuousOn (gw r τ A) (Icc l 1) := (gg_cont h.gen).comp (val_cont h P) fun _ hu => (place h P hu).1.1

/-- A point of the wall is met at the times of its lift. -/
theorem gw_hit {u : ℝ} (hu : u ∈ Icc l 1) {w : ℝ≥0} (hw : w ≤ τ + σ) (e : pt (r.tip w) = gw r τ A u) : ∃ s ≤ σ, w = τ + s ∧ A.run u = pt (cv (r.rest τ) s) := by
  obtain ⟨h1, h2⟩ := place h P hu
  obtain ⟨s, hs, e1, e2⟩ := R.hit h rfl h1 P.near hw (OnePoint.coe_injective e)
  exact ⟨s, hs, e1, by rw [e2]; exact h2⟩

omit R P in
theorem gw_tip {u : ℝ} {s : ℝ≥0} (e : A.run u = pt (cv (r.rest τ) s)) : gw r τ A u = pt (r.tip (τ + s)) := by
  unfold gw; rw [e, tip_em h.gen]; rfl

/-- **The path runs the wall backwards.** -/
theorem pc_back (hw : Whole r) {u u' : ℝ} (hu : u ∈ Icc l 1) (hu' : u' ∈ Icc l 1) (huu : u ≤ u') : (r.arc (τ + σ)).precedes (gw r τ A u') (gw r τ A u) := by
  have ht : 0 < τ + σ := add_pos_of_pos_of_nonneg h.pos zero_le
  have ht' : (0 : ℝ) < ((τ + σ : ℝ≥0) : ℝ) := ht
  have hmem : ∀ {v}, v ∈ Icc l 1 → gw r τ A v ∈ (r.arc (τ + σ)).trace := fun {v} hv => by
    obtain ⟨s, hs, e⟩ := P.seen v hv
    rw [gw_tip h e, hw.arc_trace]
    exact ⟨_, ⟨_, ⟨zero_le, add_le_add_right hs.le τ⟩, rfl⟩, rfl⟩
  refine ⟨hmem hu', hmem hu, ?_⟩
  rcases huu.eq_or_lt with rfl | huu
  · exact le_rfl
  obtain ⟨h1, h2⟩ := N17_2Step.firstTime_spec (hmem hu)
  set a := (r.arc (τ + σ)).firstTime {gw r τ A u} with ha
  -- the time of the path
  have h0 : clk r (τ + σ) 0 = 0 := by
    unfold clk
    rw [projIcc_of_mem _ (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ 𝕀)]
    exact congrArg Subtype.val (N4_3Rep.Phi_zero _ (hw.arc_ne ht))
  obtain ⟨x, hx, hxe⟩ := intermediate_value_Icc zero_le_one (continuous_clk (r := r) (τ + σ)).continuousOn (show a ∈ Icc (clk r (τ + σ) 0) (clk r (τ + σ) 1) by
    rw [h0, hw.clk_one ht]; exact h1)
  obtain ⟨w, hwx⟩ : ∃ w : ℝ≥0, (w : ℝ) = (τ + σ : ℝ≥0) * x := ⟨⟨_, mul_nonneg (NNReal.coe_nonneg _) hx.1⟩, rfl⟩
  have hwt : w ≤ τ + σ := by rw [← NNReal.coe_le_coe, hwx]; exact mul_le_of_le_one_right ht'.le hx.2
  have hrun := hw.arc_run ht hwt
  rw [hwx, mul_div_cancel_left₀ _ ht'.ne', hxe, h2] at hrun
  obtain ⟨s, hs, e1, e2⟩ := gw_hit R h P hu hwt hrun.symm
  obtain ⟨s', hs', e3⟩ := P.back u hu u' hu' huu s e2
  have hle : τ + s' ≤ w := by rw [e1]; exact add_le_add_right hs'.le τ
  have hrun' := hw.arc_run ht (hle.trans hwt)
  rw [← gw_tip h e3] at hrun'
  refine (N4_1.firstTime_le (clk_mem _ _) hrun').trans ?_
  rw [← hxe]
  refine clk_mono _ ?_
  rw [div_le_iff₀ ht', mul_comm, ← hwx]
  exact NNReal.coe_le_coe.2 hle

omit R in
/-- **No piece of the wall is on the circle.** -/
theorem pc_dense (hA : A.Simple) (hd : ∀ a b : ℝ, 0 < a → a < b → b < η → ∃ ξ ∈ Ioo a b, ∀ t, cv (r.rest τ) t ≠ (ξ : ℂ)) {u : ℝ} (hu : u ∈ Icc l 1) :
    gw r τ A u ∈ closure (gw r τ A '' Icc l 1 ∩ disc) := by
  by_contra hcon
  obtain ⟨N, hN, hN'⟩ : ∃ N ∈ 𝓝 (gw r τ A u), Disjoint N (gw r τ A '' Icc l 1 ∩ disc) := by
    rw [mem_closure_iff_nhds] at hcon; push Not at hcon
    obtain ⟨N, hN, e⟩ := hcon
    exact ⟨N, hN, disjoint_iff_inter_eq_empty.2 e⟩
  obtain ⟨δ, hδ, h1⟩ := Metric.mem_nhdsWithin_iff.1 (gw_cont h P u hu hN)
  have hreal : ∀ v ∈ Icc l 1, |v - u| < δ → A.run v = pt ((value (A.run v)).re : ℂ) := fun v hv hvu => by
    obtain ⟨h2, h3⟩ := place h P hv
    have h4 : (value (A.run v)).im = 0 := by
      by_contra h5
      exact Set.disjoint_left.1 hN' (h1 ⟨by rwa [Metric.mem_ball, Real.dist_eq], hv⟩) ⟨⟨v, hv, rfl⟩, gg_disc h.gen (h2.1.lt_of_ne' h5)⟩
    exact h3.trans (congrArg pt (re_place h4))
  obtain ⟨u₁, u₂, h12, hsub⟩ : ∃ u₁ u₂, u₁ < u₂ ∧ ∀ v ∈ Icc u₁ u₂, v ∈ Icc l 1 ∧ |v - u| < δ := by
    have hl := P.time.2
    rcases hu.2.eq_or_lt with e | e
    · refine ⟨max l (u - δ/2), u, max_lt (by rw [e]; exact hl) (by linarith), fun v hv => ?_⟩
      have a1 := (le_max_left _ _).trans hv.1
      have a2 := (le_max_right _ _).trans hv.1
      exact ⟨⟨a1, hv.2.trans hu.2⟩, by rw [abs_lt]; constructor <;> linarith [hv.2]⟩
    · refine ⟨u, min 1 (u + δ/2), lt_min e (by linarith), fun v hv => ?_⟩
      have a1 := hv.2.trans (min_le_left _ _)
      have a2 := hv.2.trans (min_le_right _ _)
      exact ⟨⟨hu.1.trans hv.1, a1⟩, by rw [abs_lt]; constructor <;> linarith [hv.1]⟩
  set f : ℝ → ℝ := fun v => (value (A.run v)).re with hf
  have hrng : ∀ v ∈ Icc u₁ u₂, f v ∈ Ico 0 η := fun v hv => P.real v (hsub v hv).1 _ (hreal v (hsub v hv).1 (hsub v hv).2)
  have m1 : u₁ ∈ Icc u₁ u₂ := ⟨le_rfl, h12.le⟩
  have m2 : u₂ ∈ Icc u₁ u₂ := ⟨h12.le, le_rfl⟩
  have hne : f u₁ ≠ f u₂ := fun e => by
    have h2 := (hreal u₁ (hsub _ m1).1 (hsub _ m1).2).trans ((congrArg (fun x : ℝ => pt (x : ℂ)) e).trans (hreal u₂ (hsub _ m2).1 (hsub _ m2).2).symm)
    exact h12.ne (hA ⟨P.time.1.le.trans (hsub _ m1).1.1, (hsub _ m1).1.2⟩ ⟨P.time.1.le.trans (hsub _ m2).1.1, (hsub _ m2).1.2⟩ h2)
  have hfc : ContinuousOn f (uIcc u₁ u₂) := by
    rw [uIcc_of_le h12.le]
    exact (Complex.continuous_re.comp_continuousOn (val_cont h P)).mono fun v hv => (hsub v hv).1
  have hiv := intermediate_value_uIcc hfc
  rw [uIcc_of_le h12.le] at hiv
  have k1 : 0 ≤ min (f u₁) (f u₂) := le_min (hrng _ m1).1 (hrng _ m2).1
  have k2 : max (f u₁) (f u₂) < η := max_lt (hrng _ m1).2 (hrng _ m2).2
  have k3 : min (f u₁) (f u₂) < max (f u₁) (f u₂) := min_lt_max.2 hne
  obtain ⟨ξ, hξ, hfree⟩ := hd ((min (f u₁) (f u₂) + max (f u₁) (f u₂)) / 2) (max (f u₁) (f u₂)) (by linarith) (by linarith) k2
  obtain ⟨v, hv, e⟩ := hiv (show ξ ∈ uIcc (f u₁) (f u₂) from ⟨by have := hξ.1; show min _ _ ≤ ξ; linarith, hξ.2.le⟩)
  obtain ⟨s, -, h5⟩ := P.seen v (hsub v hv).1
  have h6 := hreal v (hsub v hv).1 (hsub v hv).2
  refine hfree s ?_
  rw [← e]
  exact OnePoint.coe_injective (h5.symm.trans h6)

/-- **What lies beside the wall, in the disc.** -/
theorem pc_left {y : ℝ} {M : Set ℂ} (hη : η ∈ Ioo 0 ρ) (he : E r.W τ η = y) (S : Sd (r.rest τ) A ρ l c) (hM : Mp r τ η σ M) (hw : Whole r) {u : ℝ} (hu : u ∈ Icc l 1)
    (hud : gw r τ A u ∈ disc) : ∃ U : Set Sph, IsPreconnected U ∧ U ⊆ disc \ (r.arc (τ + σ)).trace ∧ Disjoint U (Gg r τ '' M) ∧ gw r τ A u ∈ closure U ∧
      ∃ θ ∈ Ioo (r.W 0) y, cpt θ ∈ closure U ∧ cpt θ ∉ (r.arc (τ + σ)).trace ∧ cpt θ ∉ closure (Gg r τ '' M) := by
  obtain ⟨hz, hze⟩ := place h P hu
  have him : 0 < (value (A.run u)).im := by
    refine hz.1.lt_of_ne fun h0 => ?_
    have h1 := N72_2Fin.mem_disc.1 hud
    have h2 : E r.W τ (value (A.run u)) = ((E r.W τ (value (A.run u))).re : ℂ) := by
      have e1 := re_place h0.symm
      rcases (hz.2.2 h0.symm).eq_or_lt with h3 | h3
      · rw [e1, ← h3, Complex.ofReal_zero, h.zero]; simp
      · have h4 := hz.2.1
        rw [e1, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h3] at h4
        obtain ⟨ξ, -, e2⟩ := R.real _ h3 h4
        rw [e1, e2]; simp
    rw [norm_exp_I, h2] at h1; simp at h1
  obtain ⟨L, L1, L2, L3, θ', hθ', L4, L5, L6⟩ := S u hu _ hze him
  have hcη := P.place
  obtain ⟨L7, L8⟩ := L6 M hM.con (fun z hz => ⟨(hM.up z hz).1, fun v hv e => by
    obtain ⟨s, hs, e1⟩ := P.seen v hv
    exact hM.miss z hz s hs.le (OnePoint.coe_injective (e1.symm.trans e))⟩) ⟨η, hcη.2, hM.adh⟩
  have hθρ : θ' < ρ := hθ'.2.trans (hcη.2.trans hη.2)
  have hθPl : (θ' : ℂ) ∈ Pl ρ := ⟨by simp, by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hθ'.1]; exact hθρ, fun _ => by simpa using hθ'.1.le⟩
  obtain ⟨ξ, hξ, eξ⟩ := R.real θ' hθ'.1 hθρ
  have hGξ : Gg r τ θ' = cpt ξ := by unfold Gg; rw [eξ, mul_comm]; rfl
  have hLim : L ⊆ {z | 0 ≤ z.im} := fun z hz => (L2 z hz).1.le
  have hoff : ∀ z ∈ Pl ρ, (∀ t, cv (r.rest τ) t ≠ z) → Gg r τ z ∉ (r.arc (τ + σ)).trace := fun z hz hf hc => by
    rw [hw.arc_trace] at hc
    obtain ⟨_, ⟨w, hw', rfl⟩, e⟩ := hc
    obtain ⟨s, -, -, e2⟩ := R.hit h rfl hz P.near hw'.2 (OnePoint.coe_injective e)
    exact hf s e2
  have hadh : ∀ z : ℂ, 0 ≤ z.im → z ∈ closure L → Gg r τ z ∈ closure (Gg r τ '' L) := fun z hz hzL =>
    ((gg_cont h.gen z hz).mono hLim).mem_closure_image hzL
  refine ⟨Gg r τ '' L, L1.image _ ((gg_cont h.gen).mono hLim), ?_, ?_, hadh _ hz.1 L3, ξ, ⟨h.lo.trans hξ.1, ?_⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨a1, a2, a3⟩ := L2 z hz
    exact ⟨gg_disc h.gen a1, hoff z ⟨a1.le, a2, fun h0 => absurd h0 a1.ne'⟩ a3⟩
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw', e⟩
    obtain ⟨n, hn⟩ := exp_shift (OnePoint.coe_injective e).symm h.gen
    obtain ⟨a1, a2, -⟩ := L2 z hz
    obtain ⟨b1, b2⟩ := hM.up w hw'
    have e1 : z = w + n := (em_bij h.gen).injOn a1 (show 0 < (w + n).im by simpa using b1) hn
    have e2 := small_int e1 (a2.trans R.lt) b2.le
    rw [e2, Int.cast_zero, add_zero] at e1
    exact Set.disjoint_left.1 L7 hz (e1 ▸ hw')
  · rcases lt_trichotomy ξ y with h1 | h1 | h1
    · exact h1
    · have h2 := h.uniq hξ hθPl.1 (w := η) (by simp) eξ (by rw [he, h1])
      exact absurd (Complex.ofReal_injective h2) (hθ'.2.trans hcη.2).ne
    · exact absurd (h.order he eξ h1) (hθ'.2.trans hcη.2).not_gt
  · rw [← hGξ]; exact hadh _ hθPl.1 L4
  · rw [← hGξ]; exact hoff _ hθPl L5
  · -- the closure of the pocket
    intro hcl
    have hMc : closure M ⊆ {z : ℂ | 0 ≤ z.im} ∩ Metric.closedBall 0 (1 / 4) :=
      closure_minimal (fun z hz => ⟨(hM.up z hz).1.le, by simpa using (hM.up z hz).2.le⟩) ((isClosed_le continuous_const Complex.continuous_im).inter Metric.isClosed_closedBall)
    have hcomp : IsCompact (closure M) := (isCompact_closedBall (0 : ℂ) (1 / 4)).of_isClosed_subset isClosed_closure fun z hz => (hMc hz).2
    have h1 := (hcomp.image_of_continuousOn ((gg_cont (τ := τ) h.gen).mono fun z hz => (hMc hz).1)).isClosed
    obtain ⟨z, hz, e⟩ := closure_minimal (image_mono subset_closure) h1 hcl
    rw [← hGξ] at e
    obtain ⟨n, hn⟩ := exp_shift (OnePoint.coe_injective e).symm h.gen
    have b1 : 0 ≤ z.im := (hMc hz).1
    have e1 := R.em_inj h hθPl (show 0 ≤ (z + n).im by simpa using b1) hn
    have e2 := small_int e1 (hθPl.2.1.trans R.lt) (by simpa using (hMc hz).2)
    rw [e2, Int.cast_zero, add_zero] at e1
    exact L8 (e1 ▸ hz)

end

end Abk

open Abk

/-- **`AbkBnk`.** -/
theorem abkBnk : AbkBnk := by
  intro r τ α g hw h _ ε hε
  obtain ⟨ρ, R⟩ := rg_of h hε
  refine ⟨ρ, R.pos, fun η y σ A l c M hη hy he hA hA0 P S hd hM => ?_⟩
  have hl := P.time
  have h1l : 0 < 1 - l := by linarith [hl.2]
  have hη' : gw r τ A 1 = cpt α ∧ pt (N72_3Fin.Lap.em r.W τ (value (A.run 1))) = realPt α := by
    have e : value (A.run 1) = 0 := by rw [show A.run 1 = realPt 0 from hA0]; exact Complex.ofReal_zero
    refine ⟨?_, by rw [e, h.zero]; rfl⟩
    unfold gw Gg; rw [e, h.zero, mul_comm]; rfl
  -- the clock of the piece
  set a : ℝ → ℝ := fun s => l + (1 - l) * s with ha
  have haff : MapsTo a (Icc 0 1) (Icc l 1) := fun s hs => ⟨by show l ≤ l + (1 - l) * s; nlinarith [hs.1], by show l + (1 - l) * s ≤ 1; nlinarith [hs.2]⟩
  have hsur : a '' Icc 0 1 = Icc l 1 := by
    refine Subset.antisymm haff.image_subset fun u hu => ⟨(u - l) / (1 - l), ⟨div_nonneg (by linarith [hu.1]) h1l.le, (div_le_one h1l).2 (by linarith [hu.2])⟩, ?_⟩
    show l + (1 - l) * ((u - l) / (1 - l)) = u
    rw [mul_div_cancel₀ _ h1l.ne']; ring
  have hcaf : ContinuousOn a (Icc 0 1) := by fun_prop
  have hiaf : Function.Injective a := fun s s' e => mul_left_cancel₀ h1l.ne' (add_left_cancel e)
  have hmaf : ∀ s s', a s ≤ a s' ↔ s ≤ s' := fun s s' => by show l + (1 - l) * s ≤ l + (1 - l) * s' ↔ _; rw [add_le_add_iff_left, mul_le_mul_iff_right₀ h1l]
  -- the piece in the angle coordinate
  set F : ℝ → Sph := fun u => pt (N72_3Fin.Lap.em r.W τ (value (A.run u))) with hF
  have hFc : ContinuousOn F (Icc l 1) := OnePoint.continuous_coe.comp_continuousOn ((N72_3Fin.Lap.em_cont h.gen).comp (val_cont h P) fun _ hu => (place h P hu).1.1)
  have hCF : ∀ u, ex (F u) = gw r τ A u := fun u => rfl
  have hGi := gw_inj R h P hA
  have hFi : InjOn F (Icc l 1) := fun u hu u' hu' e => hGi hu hu' (by rw [← hCF, e, hCF])
  have hexc : ∀ B : Set ℝ, ContinuousOn ex (F '' B) := fun B => by
    rintro _ ⟨u, -, rfl⟩
    refine ContinuousAt.continuousWithinAt ?_
    exact OnePoint.continuous_coe.continuousAt.comp (Complex.continuous_exp.continuousAt.comp (continuousAt_const.mul N59_2Fin.continuousAt_value))
  have hC : pc r τ A l = Curve.ofFun fun s => F (a s) := by
    refine (N47_2Fin.map_ofFun (F := fun s => A.run (a s)) (Φ := fun z => pt (N72_3Fin.Lap.em r.W τ (value z))) ((N17_2Window.continuous_run A).comp_continuousOn hcaf) ?_)
    rintro _ ⟨s, hs, rfl⟩
    have hu := haff hs
    refine OnePoint.continuous_coe.continuousAt.comp_continuousWithinAt (((N72_3Fin.Lap.em_cont h.gen) _ (place h P hu).1.1).comp ?_ ?_)
    · rw [(place h P hu).2]; exact N59_2Fin.continuousAt_value.continuousWithinAt
    · rintro _ ⟨s', hs', rfl⟩; exact (place h P (haff hs')).1.1
  have hFac := hFc.comp hcaf haff
  have hD : (pc r τ A l).map ex = Curve.ofFun fun s => gw r τ A (a s) := by
    rw [hC]; exact N47_2Fin.map_ofFun hFac ((hexc (a '' Icc 0 1)).mono (by rintro _ ⟨s, hs, rfl⟩; exact ⟨_, ⟨s, hs, rfl⟩, rfl⟩))
  obtain ⟨φ, hφ⟩ := N72_3Fin.Cfg.exists_par hFac (hFi.comp hiaf.injOn haff)
  obtain ⟨ψ, hψ⟩ := N72_3Fin.Cfg.exists_par ((gw_cont h P).comp hcaf haff) (hGi.comp hiaf.injOn haff)
  have hCt : (pc r τ A l).trace = F '' Icc l 1 := by
    rw [hC, ← hsur, image_image]; exact N72_3Fin.Cfg.par_trace hφ
  have hDt : ((pc r τ A l).map ex).trace = gw r τ A '' Icc l 1 := by
    rw [hD, ← hsur, image_image]; exact N72_3Fin.Cfg.par_trace hψ
  have ht : ∀ u ∈ Icc l 1, gw r τ A u ∈ (r.arc (τ + σ)).trace := fun u hu => (pc_back R h P hw hu hu le_rfl).1
  refine ⟨by rw [hC]; exact hφ.simple, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [hCt]
    rintro _ ⟨u, hu, rfl⟩
    have hz := (place h P hu).1
    exact ⟨_, ⟨Abk.em_im h.gen hz.1, (R.near _ hz.1 hz.2.1).trans_le (min_le_left _ _)⟩, rfl⟩
  · have h1 := hφ.run 1 ⟨zero_le_one, le_rfl⟩
    rw [hφ.one] at h1
    rw [hC]
    refine h1.trans ?_
    show F (a 1) = _
    rw [show a 1 = 1 by show l + (1 - l) * 1 = 1; ring]; exact hη'.2
  · rw [hDt]; rintro _ ⟨u, hu, rfl⟩; exact ht u hu
  · intro x hx x' hx'
    rw [hDt, ← hsur, image_image] at hx hx'
    obtain ⟨s, hs, rfl⟩ := hx
    obtain ⟨s', hs', rfl⟩ := hx'
    rw [hD]
    refine (N72_3Fin.Cfg.par_prec hψ hs hs').trans ⟨fun h1 => pc_back R h P hw (haff hs) (haff hs') ((hmaf _ _).2 h1), fun h1 => ?_⟩
    by_contra h2
    have h3 := pc_back R h P hw (haff hs') (haff hs) ((hmaf _ _).2 (not_le.1 h2).le)
    have h4 := h1.2.2.antisymm h3.2.2
    have h5 := (N17_2Step.firstTime_spec h1.1).2.symm.trans ((congrArg _ h4).trans (N17_2Step.firstTime_spec h1.2.1).2)
    exact h2 (hiaf (hGi (haff hs') (haff hs) h5)).ge
  · rw [hDt]
    rintro _ ⟨u, hu, rfl⟩ h1
    rw [hw.arc_trace] at h1
    obtain ⟨_, ⟨w, hw', rfl⟩, e⟩ := h1
    have h2 := (R.old h (place h P hu).1 hw'.2 (OnePoint.coe_injective e)).2
    unfold gw Gg; rw [h2, h.zero, mul_comm]; rfl
  · rw [hDt]
    rintro _ ⟨⟨u, hu, rfl⟩, h1⟩
    exact pc_left R h P hη he S hM hw hu h1
  · rw [hDt]
    rintro _ ⟨u, hu, rfl⟩
    exact pc_dense h P hA hd hu

end IGBlueprint.Lib.N72_7Fin

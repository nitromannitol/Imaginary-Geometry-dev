import IGBlueprint.Lib.N11_4TfhDsc
import IGBlueprint.Lib.N11_4TfhCut

/-! # Node 11.4, the third gate, room for a gate: the gate of a disc in a chart

`seen`: what a chart `Cht` says about its line. `gate_test`: a disc which keeps off `Wc` and whose inner half disc holds the interval over the core
gives a good gate. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric

namespace IGBlueprint.Lib.N11_4Tfh

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4FrG IGBlueprint.Lib.N11_4Tfa
open IGBlueprint.Lib.N10_7Fin (Zp)
open IGBlueprint.Lib.N11_4Rga (lsph lgate mem_cl im_cl)
open IGBlueprint.Lib.N11_4Avg (Dsc rgate inr clear_flip)

/-- The word without a weight. -/
def nul : Word := ⟨[], [(0, 0)]⟩

theorem nul_marks {x : ℝ} (h : x ∈ nul.marks) : x = 0 := by
  unfold Word.marks InteractingSLE.forceJumpSet at h
  rcases h with h | ⟨i, hi⟩ | ⟨i, hi⟩
  · exact h
  · exact i.elim0
  · have h1 : ∀ i : Fin nul.right.length, (nul.right.get i).1 = 0 := by
      show ∀ i : Fin 1, _
      intro i; fin_cases i; rfl
    exact hi.symm.trans (h1 i)

variable {J : Junction} {N : Set Sph} {Q : Side → Set Sph} {ε : ℝ} {g : Side → Curve} {f : SphereMap} {p q : Side → ℝ}

theorem dom_half (J : Junction) (N : Set Sph) (g : Side → Curve) : dom J N g ⊆ half := fun r hr => by
  by_contra h
  exact connectedComponentIn_subset _ _ hr (Or.inl (Or.inl h))

/-- The chart as a chord. -/
theorem cht_good (C : Cht J N ε g f p q) : (⟨nul, f⟩ : ChordData).good := by
  have h := C.normal.1
  have e : f '' half = dom J N g := h.1.2.2.1.image_eq
  refine ⟨N4_6.ready_one Side.right (by norm_num), ?_, ?_⟩
  · show Extended f half (f '' half)
    rw [e]; exact h
  · show f '' half ⊆ half
    rw [e]; exact dom_half J N g

theorem cht_zp (C : Cht J N ε g f p q) : Zp f := N11_4Rga.zp_of_good (cht_good C)

/-! ### The component of the far levels -/

theorem far_off (N : Set Sph) (ε : ℝ) (g : Side → Curve) : farPt J ∈ off J N ε g := by
  refine Or.inl fun h => ?_
  obtain ⟨z, e, -⟩ := cl_lev h
  rw [show J.e.turn (farPt J) = pole from N11_4Awg.turn_turn _ _] at e
  exact OnePoint.infty_ne_coe _ e

theorem wc_pole (C : Cht J N ε g f p q) : pole ∈ Wc J N ε g f :=
  mem_connectedComponentIn ⟨N17_2Chart.pole_mem, show f pole ∈ _ by rw [C.normal.2.2.2]; exact far_off N ε g⟩

theorem wc_half : Wc J N ε g f ⊆ closure half := fun _ h => (connectedComponentIn_subset _ _ h).1
theorem wc_off {u : Sph} (h : u ∈ Wc J N ε g f) : f u ∈ off J N ε g := (connectedComponentIn_subset _ _ h).2

theorem ray_conn (s y : ℝ) (hs : s = 1 ∨ s = -1) : IsPreconnected (insert pole ((fun x : ℝ => realPt (y + s * x)) '' Ici 0)) := by
  have hc : Continuous fun x : ℝ => realPt (y + s * x) := OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (by fun_prop))
  refine (isPreconnected_Ici.image _ hc.continuousOn).subset_closure (subset_insert _ _) (insert_subset ?_ subset_closure)
  refine mem_closure_of_tendsto (f := fun n : ℕ => realPt (y + s * n)) (b := atTop) ?_ (Eventually.of_forall fun n => ⟨n, mem_Ici.2 (Nat.cast_nonneg n), rfl⟩)
  refine OnePoint.tendsto_coe_infty.comp ?_
  rw [coclosedCompact_eq_cocompact, ← cobounded_eq_cocompact]
  refine tendsto_norm_atTop_iff_cobounded.1 (tendsto_atTop_mono (f := fun n : ℕ => (n : ℝ) + -|y|) (fun n => ?_)
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop))
  rw [norm_real, Real.norm_eq_abs]
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : |s * n| = n := by rcases hs with rfl | rfl <;> simp
  have := abs_sub_abs_le_abs_sub (s * n) (-y)
  rw [abs_neg, h1, sub_neg_eq_add, add_comm (s * _) y] at this
  linarith

/-- The outer points of the line lie in the component. -/
theorem outer_wc (C : Cht J N ε g f p q) {y : ℝ} (hy : y ≤ p .left ∨ p .right ≤ y) : realPt y ∈ Wc J N ε g f := by
  have key : ∀ s : ℝ, s = 1 ∨ s = -1 → (∀ x : ℝ, 0 ≤ x → y + s * x ≤ p .left ∨ p .right ≤ y + s * x) → realPt y ∈ Wc J N ε g f := fun s hs h => by
    refine (ray_conn s y hs).subset_connectedComponentIn (mem_insert _ _) ?_ (Or.inr ⟨0, self_mem_Ici, by simp⟩)
    rintro r (rfl | ⟨x, hx, rfl⟩)
    · exact connectedComponentIn_subset _ _ (wc_pole C)
    · exact ⟨N7_3Fin.realPt_mem _, C.outer _ (h x hx)⟩
  rcases hy with h | h
  · exact key (-1) (Or.inr rfl) fun x hx => Or.inl (by linarith)
  · exact key 1 (Or.inl rfl) fun x hx => Or.inr (by linarith)

theorem wc_zero (C : Cht J N ε g f p q) : pt 0 ∈ Wc J N ε g f := by
  rw [← N7_3Fin.realPt_zero]; exact outer_wc C (Or.inl C.order.1)

/-- Off the component one is below the level `11L`. -/
theorem low_cl (C : Cht J N ε g f p q) {u : Sph} (hu : u ∈ closure half) (h : u ∉ Wc J N ε g f) : f u ∈ closure (lev J 11) := by
  by_contra h1
  exact h (C.low u hu h1)

/-! ### The gate of a disc -/

theorem lsph_real {L : ℂ → ℂ} (h : Dsc L) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) : lsph L x = realPt (L x).re := by
  show pt (L x) = _
  rw [line_eq h hx]; rfl

/-- **The gate of a disc is good.** -/
theorem gate_test (hL : 0 < J.L) (hF : Fat J N Q) (hε : 0 < ε) (hg : Flk J N Q ε g) (C : Cht J N ε g f p q) {L : ℂ → ℂ} {ρ α δ H : ℝ} (D : Dsc L)
    (hρ : 0 < ρ) (hα : 0 < α) (hα1 : α ≤ 1) (hout : ρ * Real.exp (4 * Real.pi * α) < 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hoff : Disjoint (Wc J N ε g f) (lsph L '' ball 0 1))
    (hold : ∀ y ∈ Icc (q .left) (q .right), ∃ w : ℂ, 0 ≤ w.im ∧ ‖w‖ < inr ρ α ∧ lsph L w = realPt y) (hw : δ ≤ α)
    (hd : δ ≤ ‖deriv (localCoord f) (L (ρ * I))‖ * (‖deriv L (ρ * I)‖ * (ρ * Real.pi)) / ‖localCoord f (L (ρ * I))‖)
    (hl : |Real.log ‖localCoord f (L (ρ * I))‖| ≤ H) : N11_4Tfa.Test J N ε δ H g f (rgate L ρ α) (lf L ρ α) (rt L ρ α) := by
  have hin := fun t ht => rr_mem (t := t) hρ hα hout ht
  have m1 : ∀ t ∈ Icc (-4 : ℝ) 4, -rr ρ α t ∈ Ioo (-1 : ℝ) 1 := fun t ht => ⟨by linarith [(hin t ht).2.1], by linarith [(hin t ht).1]⟩
  have m2 : ∀ t ∈ Icc (-4 : ℝ) 4, rr ρ α t ∈ Ioo (-1 : ℝ) 1 := fun t ht => ⟨by linarith [(hin t ht).1], (hin t ht).2.1⟩
  have hρ1 : ρ < 1 := lt_of_le_of_lt (le_mul_of_one_le_right hρ.le (Real.one_le_exp (by positivity))) hout
  have o1 := C.order
  have mono := line_mono D
  have notW : ∀ x ∈ Ioo (-1 : ℝ) 1, p .left < (L x).re ∧ (L x).re < p .right := fun x hx => by
    have h1 : realPt (L x).re ∉ Wc J N ε g f := fun h => disjoint_left.1 hoff h ⟨x, real_ball hx, lsph_real D hx⟩
    exact ⟨not_le.1 fun h => h1 (outer_wc C (Or.inl h)), not_le.1 fun h => h1 (outer_wc C (Or.inr h))⟩
  have held : ∀ y ∈ Icc (q .left) (q .right), ∃ x : ℝ, |x| < inr ρ α ∧ x ∈ Ioo (-1 : ℝ) 1 ∧ (L x).re = y := fun y hy => by
    obtain ⟨w, h1, h2, h3⟩ := hold y hy
    have h4 : ‖w‖ < 1 := h2.trans ((N11_4Avg.inr_lt hρ hα).trans hρ1)
    have e : L w = (y : ℂ) := OnePoint.coe_injective h3
    have h5 : w.im = 0 := le_antisymm (not_lt.1 fun h => by
      have := (D.up w (mem_ball_zero_iff.2 h4)).2 h
      rw [e, ofReal_im] at this
      exact lt_irrefl _ this) h1
    have e1 : w = (w.re : ℂ) := Complex.ext rfl (by rw [h5, ofReal_im])
    rw [e1, norm_real, Real.norm_eq_abs] at h2 h4
    exact ⟨w.re, h2, abs_lt.1 h4, by rw [← e1, e, ofReal_re]⟩
  have hql : q .left ∈ Icc (q .left) (q .right) := ⟨le_rfl, o1.2.2.1.le⟩
  have hqr : q .right ∈ Icc (q .left) (q .right) := ⟨o1.2.2.1.le, le_rfl⟩
  have aL : ∀ t ∈ Icc (-4 : ℝ) 4, lf L ρ α t ∈ Icc (p .left) (q .left) := fun t ht => by
    obtain ⟨x, h1, h2, h3⟩ := held _ hql
    refine ⟨(notW _ (m1 t ht)).1.le, ?_⟩
    rw [← h3]
    exact (mono (m1 t ht) h2 (by linarith [(abs_lt.1 h1).1, (hin t ht).2.2])).le
  have bR : ∀ t ∈ Icc (-4 : ℝ) 4, rt L ρ α t ∈ Icc (q .right) (p .right) := fun t ht => by
    obtain ⟨x, h1, h2, h3⟩ := held _ hqr
    refine ⟨?_, (notW _ (m2 t ht)).2.le⟩
    rw [← h3]
    exact (mono h2 (m2 t ht) (by linarith [(abs_lt.1 h1).2, (hin t ht).2.2])).le
  have h4 : (4 : ℝ) ∈ Icc (-4 : ℝ) 4 := ⟨by norm_num, le_rfl⟩
  have h4' : (-4 : ℝ) ∈ Icc (-4 : ℝ) 4 := ⟨le_rfl, by norm_num⟩
  have fL : ∀ y ∈ Icc (p .left) (q .left), f (realPt y) ∈ front J (on J g .left) := C.frontL
  have fR : ∀ y ∈ Icc (q .right) (p .right), f (realPt y) ∈ front J (on J g .right) := C.frontR
  have clr : ∀ z ∈ full, rgate L ρ α z ∈ closure half ∧ rgate L ρ α z ∉ Wc J N ε g f := fun z hz => by
    obtain ⟨w, e, h1, h2⟩ := gate_mem (L := L) hρ hα hout hz
    rw [e]
    exact ⟨D.scl h2 h1, fun h => disjoint_left.1 hoff h ⟨w, mem_ball_zero_iff.2 h2, rfl⟩⟩
  have good := cht_good C
  have h0 : pt 0 ∉ lsph L '' ball 0 1 := disjoint_left.1 hoff (wc_zero C)
  have cw : clearW (rgate L ρ α) ⟨nul, f⟩ δ := by
    refine clear_flip (D.clear hρ hρ1 hα hα1 hout good h0 (fun w _ _ hw x e hx => h0 ⟨w, mem_ball_zero_iff.2 hw, ?_⟩) (by rwa [min_eq_left hδ1]) hd)
    show pt (L w) = _
    rw [e, nul_marks hx, ofReal_zero]
  obtain ⟨-, -, c3, -, a, ha, c5, c6⟩ := cw
  rw [min_eq_left hδ1] at ha
  refine ⟨fun y hy => ?_, fun t ht => fL _ (aL t ht), fun t ht => fR _ (bR t ht), fun y hy => ?_, fun z hz => (clr z hz).2,
    fun z hz => low_cl C (clr z hz).1 (clr z hz).2, ⟨a, ha, ?_, c6⟩, ?_⟩
  · rcases le_or_gt y (p .left) with h1 | h1
    · exact off_N hL hF hε (C.outer y (Or.inl h1))
    rcases le_or_gt (p .right) y with h2 | h2
    · exact off_N hL hF hε (C.outer y (Or.inr h2))
    rcases hy with hy | hy
    · exact (front_facts hL hF hg (fL y ⟨h1.le, hy.trans (aL _ h4').2⟩)).2.1
    · exact (front_facts hL hF hg (fR y ⟨(bR _ h4').1.trans hy, h2.le⟩)).2.1
  · rcases le_or_gt y (q .left) with h1 | h1
    · exact (front_facts hL hF hg (fL y ⟨(aL _ h4).1.trans hy.1, h1⟩)).2.2
    rcases le_or_gt (q .right) y with h2 | h2
    · exact (front_facts hL hF hg (fR y ⟨h2, hy.2.trans (bR _ h4).2⟩)).2.2
    · exact closure_mono (lev_mono hL (by norm_num)) (core_cl hL hF hg (C.inner y ⟨h1.le, h2.le⟩))
  · have e : EqOn (value ∘ (f ∘ rgate L ρ α) ∘ N11_4.stretch a) (localCoord f ∘ (value ∘ rgate L ρ α ∘ N11_4.stretch a)) (rectA a) := fun z hz => by
      show value (f (rgate L ρ α (N11_4.stretch a z))) = value (f (pt (value (rgate L ρ α (N11_4.stretch a z)))))
      have ha0 : 0 < a := hδ0.trans_le ha.1
      obtain ⟨v, -, ev⟩ := c3 (show N11_4.stretch a z ∈ rect from ⟨by
        show |z.re / a| < 4
        rw [abs_div, abs_of_pos ha0, div_lt_iff₀ ha0]; exact hz.1, hz.2⟩)
      rw [← ev]; rfl
    refine DifferentiableOn.congr ?_ e
    refine (cht_zp C).diff.comp c5 fun z hz => ?_
    have ha0 : 0 < a := hδ0.trans_le ha.1
    obtain ⟨v, hv, ev⟩ := c3 (show N11_4.stretch a z ∈ rect from ⟨by
      show |z.re / a| < 4
      rw [abs_div, abs_of_pos ha0, div_lt_iff₀ ha0]; exact hz.1, hz.2⟩)
    show value (rgate L ρ α (N11_4.stretch a z)) ∈ _
    rw [← ev]; exact hv
  · show |Real.log ‖value (f (rgate L ρ α rCenter))‖| ≤ H
    rw [N11_4Avg.rgate_center]; exact hl

end IGBlueprint.Lib.N11_4Tfh

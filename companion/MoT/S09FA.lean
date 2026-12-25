import LQGMetric.Papers.CONF.S3D112M2
import LQGMetric.Papers.CONF.S3D127A1
import MoT.S09H
import MoT.S08K4B
import MoT.AncBTest2
import MoT.S03S2A
import MoT.S09D2D

/-!
# Pieces 9f1 and 9f, part A: one fixed ray

* `Ray`: what is used of the ray; it holds almost surely (`ray_ae`).
* `field_shift`, `field_img`, `field_agree`, `field_exists`, `bead_same`: the field of a component of the slit plane; its bead does not depend on the chart.
* `img_eq`, `img_unique`, `img_disj`: the image of a chart, `S08K4.IsImg`, is one component, and different gaps have disjoint images.
* `img_low`, `img_compact`: a component closed by the inward time `T` keeps away from `0`, uniformly in the component; each component is relatively compact in the
  punctured plane.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open IGBlueprint.Lib.N29_7Fin (slit)
open InteractingSLE.WangWu (jordanIn)
open scoped NNReal ENNReal Real Classical

namespace MoT.S09F

open Anc Anc6 Anc7 Anc8 Sk09 S08C S08D S08K4 S09D2

variable {γ : ℝ} {a : PlaneRay}

/-- What is used of the ray: contacts and components (8d), the clock of the inward curve, and points visited once are dense in time. -/
structure Ray (a : PlaneRay) : Prop where
  geom : S09H.GapGeom a
  once : S13C0.OnceDense (inwardCurve a)
  clock : ∃ τ, S09H.Clock a τ

theorem ray_ae {k w : ℝ} (hk0 : 0 < k) (hk : k < 4) (hw : 0 < w) (hw' : w < k / 2) : ∀ᵐ a ∂wpLaw k (w - 2) 0, Ray a := by
  filter_upwards [S09H.ae_gapGeom hk0 hk hw hw', S09H.ae_clock hk0 hk hw] with a h1 h2 using ⟨h1, h2.1, h2.2⟩

/-! ## The field of a component -/

theorem mem_strip {z : ℂ} : z ∈ points quantumStrip ↔ 0 < z.im ∧ z.im < π := by
  have h : IsOpen stripArea := (isOpen_lt continuous_const Complex.continuous_im).inter
    (isOpen_lt Complex.continuous_im continuous_const)
  have : points quantumStrip = stripArea := h.interior_eq
  rw [this]; rfl

theorem conf_log : Conf Complex.log hWin quantumStrip where
  diff z hz := (Complex.differentiableAt_log (Or.inr (ne_of_gt hz))).differentiableWithinAt
  inj z hz w hw e := by
    have h0 : ∀ z ∈ points hWin, z ≠ 0 := fun z hz h => by
      have : 0 < z.im := hz
      simp [h] at this
    rw [← Complex.exp_log (h0 z hz), ← Complex.exp_log (h0 w hw), e]
  maps z hz := by
    have hz' : 0 < z.im := hz
    rw [mem_strip, Complex.log_im]
    exact ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.2 hz'.le) fun h => hz'.ne' ((Complex.arg_eq_zero_iff.1 h.symm).2),
      lt_of_le_of_ne (Complex.arg_le_pi z) fun h => hz'.ne' ((Complex.arg_eq_pi_iff.1 h).2)⟩

/-- The field of a component when a constant is added to the ambient field. -/
theorem field_shift {h : PlaneField} {g : SlitGap a} {f : HField} (H : g.IsField γ h f) (t : ℝ) : g.IsField γ (shift h t) (shift f t) := by
  obtain ⟨l, h1, h2, h3, s₀, u₀, s₁, u₁, h4, h5, h6, Ψ, x₁, x₂, h7, rfl⟩ := H
  refine ⟨l, h1, h2, h3, s₀, u₀, s₁, u₁, h4, h5, h6, Ψ, x₁, x₂, h7, ?_⟩
  have c1 : Conf (fun z => Complex.exp (Ψ z)) quantumStrip ⊤ := ⟨h7.diff.cexp, h7.inj, fun _ _ => trivial⟩
  unfold ofStrip
  rw [Anc8.chg_shift c1, Anc8.chg_shift conf_log]

theorem image_log : Complex.log '' points hWin = points quantumStrip := by
  refine Subset.antisymm (image_subset_iff.2 conf_log.maps) fun z hz => ?_
  rw [mem_strip] at hz
  refine ⟨Complex.exp z, ?_, Complex.log_exp (by linarith [hz.1, Real.pi_pos]) hz.2.le⟩
  show 0 < (Complex.exp z).im
  rw [Complex.exp_im]
  exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi hz.1 hz.2)

/-- The field of a component is the ambient field in a chart `F` from `ℍ` into the punctured plane; the image of `F` is the component. -/
theorem field_img {h : PlaneField} {g : SlitGap a} {f : HField} (H : g.IsField γ h f) :
    ∃ F, Conf F hWin deletedPlane ∧ f = chg γ hWin F h ∧ IsImg a g.1.1 g.1.2 (F '' points hWin) := by
  obtain ⟨l, h1, h2, h3, s₀, u₀, s₁, u₁, h4, h5, h6, Ψ, x₁, x₂, h7, rfl⟩ := H
  have c1 := conf_exp h7
  refine ⟨(fun z => Complex.exp (Ψ z)) ∘ Complex.log, c1.comp conf_log, ?_, l, h1, h2, h3, s₀, u₀, s₁, u₁, h4, h5, h6, Ψ, x₁, x₂, h7, ?_⟩
  · exact chg_comp γ (⟨c1.diff, c1.inj, fun _ _ => trivial⟩ : Conf _ quantumStrip ⊤) conf_log h
  · rw [image_comp, image_log]; rfl

/-- Ambient fields which agree on a window around the component give the same fields of the component. -/
theorem field_agree {h k : PlaneField} {W : Window} (e : restrictField W h = restrictField W k) {g : SlitGap a}
    (hW : ∀ R, IsImg a g.1.1 g.1.2 R → R ⊆ points W) {f : HField} (H : g.IsField γ h f) : g.IsField γ k f := by
  obtain ⟨l, h1, h2, h3, s₀, u₀, s₁, u₁, h4, h5, h6, Ψ, x₁, x₂, h7, rfl⟩ := H
  refine ⟨l, h1, h2, h3, s₀, u₀, s₁, u₁, h4, h5, h6, Ψ, x₁, x₂, h7, ?_⟩
  have hs := hW _ ⟨l, h1, h2, h3, s₀, u₀, s₁, u₁, h4, h5, h6, Ψ, x₁, x₂, h7, rfl⟩
  have c1 : Conf (fun z => Complex.exp (Ψ z)) quantumStrip W := ⟨h7.diff.cexp, h7.inj, fun z hz => hs ⟨z, hz, rfl⟩⟩
  rw [← S03S2.chg_rest γ c1 le_top h, e, S03S2.chg_rest γ c1 le_top k]

/-- The chosen field is a field of the component. -/
theorem field_exists (A : Ray a) (h : PlaneField) (g : SlitGap a) : g.IsField γ h (gapField γ h g) :=
  Classical.epsilon_spec (S09H.exists_field A.geom γ h g)

/-- **The bead of a component does not depend on the chart.** -/
theorem bead_same (A : Ray a) {h : PlaneField} {g : SlitGap a} {f f' : HField} (H : g.IsField γ h f) (H' : g.IsField γ h f') :
    Bead.of γ f = Bead.of γ f' := by
  obtain ⟨τ, c⟩ := A.clock
  have hl := A.geom.ln
  obtain ⟨x, hx, y, hy, m0, m1, P, p1, -, p3, rfl⟩ := S09H.gap_piece A.geom c g H
  obtain ⟨x', hx', y', hy', m0', m1', P', p1', -, p3', rfl⟩ := S09H.gap_piece A.geom c g H'
  obtain rfl := S08E2.pair_of_max hl hl.fine.cont hl.fine.exp hx hx' (m0.trans m0'.symm)
  obtain rfl := S08E2.pair_of_max hl hl.fine.cont hl.fine.exp hy hy' (m1.trans m1'.symm)
  exact S13C0.same_surface (S13C0.goodWalls_slit A.once) (V := ⊤) Subset.rfl p3 p3' (p1.trans p1'.symm) h

/-- The order of the gaps. -/
theorem ord_gap (a : PlaneRay) : Ord (SlitGap.before (a := a)) := by
  refine ⟨fun g => lt_irrefl _, fun g g' g'' h1 h2 => lt_trans h2 h1, fun g g' => ?_⟩
  obtain ⟨⟨x, y⟩, h⟩ := g
  obtain ⟨⟨x', y'⟩, h'⟩ := g'
  rcases lt_trichotomy y y' with hy | hy | hy
  · exact Or.inr (Or.inr hy)
  · refine Or.inr (Or.inl (Subtype.ext ?_))
    subst hy
    rcases lt_trichotomy x x' with hx | hx | hx
    · exact absurd h'.left (h.free x' ⟨hx, h'.lt⟩)
    · exact congrArg (·, y) hx
    · exact absurd h.left (h'.free x ⟨hx, h.lt⟩)
  · exact Or.inl hy

/-! ## The images -/

/-- The image of a chart, in terms of the lift of the library. -/
theorem img_eq (h : Lib.N37_4Fin.Ln a) {v₀ v₁ : ℝ} {R : Set ℂ} (H : IsImg a v₀ v₁ R) :
    ∃ x ∈ contactPairs a.tipLog, ∃ y ∈ contactPairs a.tipLog, max x.1 x.2 = v₀ ∧ max y.1 y.2 = v₁ ∧ TimeGap (repeatTimes a.η) v₀ v₁ ∧
      R = Inv.inv '' (Complex.exp '' jordanIn (wallLoop a.tipLog x y)) := by
  obtain ⟨l, hl, -, he, s₀, u₀, s₁, u₁, c, rfl, rfl, Ψ, x₁, x₂, ch, rfl⟩ := H
  have hc := h.fine.cont
  have hx := h.fine.exp
  obtain ⟨n, hn⟩ := S08E2.lift_diff h hc hx hl he
  have d := S08E2.consecutive_lift hn c
  have dh := S08E2.lensChart_lift hn ch
  refine ⟨_, d.first, _, d.second, max_comm _ _, max_comm _ _, ?_, ?_⟩
  · have := (S08E.gap_of_consecutive h hc hx d).2
    rwa [max_comm u₀, max_comm u₁] at this
  · rw [← S08E2.image_E h hc hx d dh, ← S08E2.image_exp]
    refine image_congr fun z _ => ?_
    rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem img_unique (h : Lib.N37_4Fin.Ln a) {v₀ v₁ : ℝ} {R R' : Set ℂ} (H : IsImg a v₀ v₁ R) (H' : IsImg a v₀ v₁ R') : R = R' := by
  obtain ⟨x, hx, y, hy, m0, m1, -, rfl⟩ := img_eq h H
  obtain ⟨x', hx', y', hy', m0', m1', -, rfl⟩ := img_eq h H'
  obtain rfl := S08E2.pair_of_max h h.fine.cont h.fine.exp hx hx' (m0.trans m0'.symm)
  obtain rfl := S08E2.pair_of_max h h.fine.cont h.fine.exp hy hy' (m1.trans m1'.symm)
  rfl

/-- **Different gaps have disjoint components.** -/
theorem img_disj (G : S09H.GapGeom a) {g g' : SlitGap a} (hg : g ≠ g') {R R' : Set ℂ} (H : IsImg a g.1.1 g.1.2 R) (H' : IsImg a g'.1.1 g'.1.2 R') :
    Disjoint R R' := by
  obtain ⟨x, hx, y, hy, m0, m1, t, rfl⟩ := img_eq G.ln H
  obtain ⟨x', hx', y', hy', m0', m1', t', rfl⟩ := img_eq G.ln H'
  rw [← m0, ← m1] at t
  rw [← m0', ← m1'] at t'
  have c := G.comp x hx y hy t
  have c' := G.comp x' hx' y' hy' t'
  refine (disjoint_image_iff inv_injective).2 (S08E2.comp_disjoint c c' fun e => hg ?_)
  have h2 := (G.all _ c).unique (y₁ := (x, y)) (y₂ := (x', y')) ⟨hx, hy, t, rfl⟩ ⟨hx', hy', t', e.symm⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
  exact Subtype.ext (Prod.ext (m0.symm.trans m0') (m1.symm.trans m1'))

/-- The ray is bounded up to each time. -/
theorem eta_bdd (h : Lib.N37_4Fin.Ln a) (T : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ t ≤ T, ‖a.η t‖ ≤ C := by
  have hn : ∀ t, ‖a.η t‖ = Real.exp (a.tipLog t).re := fun t => by rw [← h.fine.exp, Complex.norm_exp]
  obtain ⟨m, hm⟩ := eventually_atBot.1 (h.fine.line.lo.eventually (eventually_le_atBot 0))
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := m) (b := T)).exists_bound_of_continuousOn (Complex.continuous_exp.comp h.fine.cont).continuousOn
  refine ⟨max 1 C, lt_max_of_lt_left one_pos, fun t ht => ?_⟩
  rcases le_total t m with h1 | h1
  · refine le_max_of_le_left ?_
    rw [hn, Real.exp_le_one_iff]; exact hm t h1
  · refine le_max_of_le_right ?_
    rw [← h.fine.exp]; exact hC t ⟨h1, ht⟩

/-- **A component closed by the time `T` keeps away from `0`**, uniformly in the component. -/
theorem img_low (h : Lib.N37_4Fin.Ln a) {v₀ v₁ C : ℝ} {R : Set ℂ} (H : IsImg a v₀ v₁ R) (hC : ∀ t ≤ v₁, ‖a.η t‖ ≤ C) :
    ∀ z ∈ R, 1 ≤ C * ‖z‖ := by
  obtain ⟨x, hx, y, hy, m0, m1, t, rfl⟩ := img_eq h H
  rw [← m0, ← m1] at t
  obtain ⟨_, _, _, _, c⟩ := cell_of_gap h h.fine.cont h.fine.exp hx hy t
  have J := InteractingSLE.WangWu.JordanSides (c.jordan h.fine.line)
  rintro _ ⟨_, ⟨ζ, hζ, rfl⟩, rfl⟩
  have h1 : ‖Complex.exp ζ‖ ≤ C := by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le (f := Complex.exp) J.2.2.1 Complex.differentiable_exp.diffContOnCl ?_ (subset_closure hζ)
    rw [J.2.2.2.2.2.2.2.1]
    rintro _ (⟨s, hs, rfl⟩ | ⟨u, hu, rfl⟩)
    · rw [h.fine.exp]; exact hC s (hs.2.trans ((le_max_left _ _).trans m1.le))
    · show ‖Complex.exp (a.tipLog u + 2 * π * Complex.I)‖ ≤ C
      rw [Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, h.fine.exp]; exact hC u (hu.2.trans ((le_max_right _ _).trans m1.le))
  have h2 : 0 < ‖Complex.exp ζ‖ := norm_pos_iff.2 (Complex.exp_ne_zero _)
  rw [norm_inv, ← div_eq_mul_inv]
  exact (one_le_div h2).2 h1

/-- Each component lies in a ring about `0`. -/
theorem img_compact (h : Lib.N37_4Fin.Ln a) {v₀ v₁ : ℝ} {R : Set ℂ} (H : IsImg a v₀ v₁ R) :
    ∃ r M : ℝ, 0 < r ∧ ∀ z ∈ R, r ≤ ‖z‖ ∧ ‖z‖ ≤ M := by
  obtain ⟨C, hC0, hC⟩ := eta_bdd h v₁
  have h1 := img_low h H hC
  obtain ⟨x, hx, y, hy, m0, m1, t, rfl⟩ := img_eq h H
  rw [← m0, ← m1] at t
  obtain ⟨_, _, _, _, c⟩ := cell_of_gap h h.fine.cont h.fine.exp hx hy t
  obtain ⟨M, hM⟩ := (InteractingSLE.WangWu.JordanSides (c.jordan h.fine.line)).2.2.1.subset_closedBall (0 : ℂ)
  refine ⟨C⁻¹, Real.exp M, inv_pos.2 hC0, fun z hz => ⟨(inv_le_iff_one_le_mul₀' hC0).2 (h1 z hz), ?_⟩⟩
  obtain ⟨_, ⟨ζ, hζ, rfl⟩, rfl⟩ := hz
  rw [norm_inv, Complex.norm_exp, ← Real.exp_neg]
  refine Real.exp_le_exp.2 ?_
  have h2 := mem_closedBall_zero_iff.1 (hM hζ)
  linarith [neg_le_of_abs_le (Complex.abs_re_le_norm ζ)]

end MoT.S09F

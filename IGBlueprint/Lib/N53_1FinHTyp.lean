import IGBlueprint.Lib.N53_1FinHArg
import IGBlueprint.Lib.N40_4FinOrd

/-!
# Node 53.1, `HitStep`: the two sides of a line

`Gl`: what is used of a line and its translate: the lenses between them have the boundary value of a flow line. `typ`: a half disk with its flat side on
the line is above the line, in one lens, or it runs against the line.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_5Fin hiding exists_incident cell_of_incident
open IGBlueprint.Lib.N29_7Fin (LiftOK Walls exists_walls mem_clH H_sub)
open IGBlueprint.Lib.N40_4Fin (LineP isClosed_rg)
open IGBlueprint.Lib.N63_3Fin (Gm)

/-- A line `a` and its translate `c`, with the readings in the lenses between them. -/
structure Gl (p : Seed) (g : PlaneField) (θ : ℝ) (a c : Passage) : Prop where
  la : LineP a
  lc : LineP c
  pos : c.pos = deck 1 ∘ a.pos
  below : Below a.pos c.pos
  na : ∀ u v : ℝ, u < v → ¬ a.pos '' Icc u v ⊆ range c.pos
  nc : ∀ u v : ℝ, u < v → ¬ c.pos '' Icc u v ⊆ range a.pos
  bv : ∀ l : Lens, l.incident a c → l.calibrated a c → l.scaled → boundaryValue (l.field p 0 g) (Ioi 0) (-lam p.q - θ * p.σ)

variable {a c : Passage} {l : Lens} {F G : ℂ → ℂ} {δ y₀ R : ℝ}

theorem hd_conv (r : ℝ) : Convex ℝ (halfDisk r) := N62_8Fin.half_convex r

theorem hd_mid (hδ : 0 < δ) : ((δ / 2 : ℝ) : ℂ) * Complex.I ∈ halfDisk δ := by
  refine ⟨by show 0 < (((δ / 2 : ℝ) : ℂ) * Complex.I).im; simp [hδ], ?_⟩
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hδ)]; linarith

/-- A half disk in the gap of two lines is in one lens. -/
theorem in_lens (ha : ProperLine a.pos) (hc : ProperLine c.pos) (hac : Below a.pos c.pos) (hca : Below c.pos (deck 1 ∘ a.pos)) (hδ : 0 < δ)
    (hF : ContinuousOn F (halfDisk δ)) (hm : MapsTo F (halfDisk δ) (Gap a.pos c.pos)) : ∃ l : Lens, l.incident a c ∧ MapsTo F (halfDisk δ) (points l.dom) := by
  obtain ⟨l, h1, h2⟩ := N40_4Fin.exists_incident ha hc hac hca (hm (hd_mid hδ))
  refine ⟨l, h1, fun z hz => ?_⟩
  rw [h2]
  exact ((hd_conv δ).isPreconnected.image F hF).subset_connectedComponentIn (mem_image_of_mem F (hd_mid hδ))
    (by rintro _ ⟨w, hw, rfl⟩; exact hm hw) (mem_image_of_mem F hz)

theorem hd_real {x : ℝ} (h : |x| < δ) : (x : ℂ) ∈ Hd δ :=
  ⟨by rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact h, by simp⟩

theorem Seen.incr (S : Seen l F y₀ G R) : StrictMonoOn (fun x : ℝ => y₀ + (G x).re) (Ioo (-R) R) := by
  have h1 : ∀ x ∈ Ioo (-R) R, HasDerivAt (fun x : ℝ => y₀ + (G x).re) (deriv G x).re x := fun x hx => by
    have hx' : (x : ℂ) ∈ ball (0 : ℂ) R := (hd_real (abs_lt.2 hx)).1
    exact (((S.gm.diff.differentiableAt (isOpen_ball.mem_nhds hx')).hasDerivAt).real_of_complex).const_add _
  refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) (fun x hx => (h1 x hx).continuousAt.continuousWithinAt) fun x hx => ?_
  rw [interior_Ioo] at hx
  rw [(h1 x hx).deriv]; exact (S.gm.real x (abs_lt.2 hx)).2.2

theorem Seen.real_eq (S : Seen l F y₀ G R) {x : ℝ} (h : |x| < R) : (y₀ : ℂ) + G x = ((y₀ + (G x).re : ℝ) : ℂ) :=
  Complex.ext (by simp) (by simpa using (S.gm.real x h).1)

/-- The value on the line does not leave the half line. -/
theorem Seen.keep (S : Seen l F y₀ G R) : (0 < y₀ → ∀ x : ℝ, |x| < R → 0 < y₀ + (G x).re) ∧ (y₀ < 0 → ∀ x : ℝ, |x| < R → y₀ + (G x).re < 0) := by
  have hm := S.incr
  have h0 : (0 : ℝ) ∈ Ioo (-R) R := ⟨by linarith [S.gm.pos], S.gm.pos⟩
  have h00 : y₀ + (G ((0 : ℝ) : ℂ)).re = y₀ := by rw [Complex.ofReal_zero, S.gm.zero]; simp
  have hc : ContinuousOn (fun x : ℝ => y₀ + (G x).re) (Ioo (-R) R) := by
    refine continuousOn_const.add (Complex.continuous_re.comp_continuousOn ?_)
    exact S.gm.diff.continuousOn.comp Complex.continuous_ofReal.continuousOn fun x hx => (hd_real (abs_lt.2 hx)).1
  have hne : ∀ x ∈ Ioo (-R) R, y₀ + (G x).re ≠ 0 := fun x hx h => by
    have h1 := (S.dom x (hd_real (abs_lt.2 hx))).2
    rw [S.real_eq (abs_lt.2 hx), h] at h1
    exact h1 (by simp)
  have him : IsPreconnected ((fun x : ℝ => y₀ + (G x).re) '' Ioo (-R) R) := isPreconnected_Ioo.image _ hc
  constructor
  · intro h x hx
    by_contra h1
    have h2 := him.ordConnected.out (mem_image_of_mem _ (abs_lt.1 hx)) (mem_image_of_mem _ h0) (show (0 : ℝ) ∈ Icc _ _ from ⟨not_lt.1 h1, by rw [h00]; exact h.le⟩)
    obtain ⟨y, hy, e⟩ := h2
    exact hne y hy e
  · intro h x hx
    by_contra h1
    have h2 := him.ordConnected.out (mem_image_of_mem _ h0) (mem_image_of_mem _ (abs_lt.1 hx)) (show (0 : ℝ) ∈ Icc _ _ from ⟨by rw [h00]; exact h.le, not_lt.1 h1⟩)
    obtain ⟨y, hy, e⟩ := h2
    exact hne y hy e

/-- The half disk is above the line, in a lens. -/
structure Up (a c : Passage) (F : ℂ → ℂ) (l : Lens) (y₀ : ℝ) (G : ℂ → ℂ) (R : ℝ) : Prop where
  inc : l.incident a c
  seen : Seen l F y₀ G R
  pos : 0 < y₀

/-- **A half disk on a line is above it, in one lens, or it runs against the line.** -/
theorem typ (ha : LineP a) (hc : LineP c) (e : c.pos = deck 1 ∘ a.pos) (hac : Below a.pos c.pos) (hδ : 0 < δ) (hFc : ContinuousOn F (Hd δ))
    (hFd : DifferentiableOn ℂ F (halfDisk δ)) (hFi : InjOn F (halfDisk δ)) (hoff : ∀ z ∈ halfDisk δ, F z ∉ range a.pos)
    (hr : ∀ x : ℝ, |x| < δ → F x ∈ range a.pos) (h1 : F 0 ∉ range c.pos) (h2 : F 0 ∉ range (deck (-1) ∘ a.pos)) :
    ∃ δ' > 0, δ' ≤ δ ∧ ((∃ l y₀ G, l.calibrated a c ∧ l.scaled ∧ Up a c F l y₀ G δ' ∧ ∀ κ : ℝ → ℝ, (∀ x : ℝ, |x| < δ' → F x = a.pos (κ x)) → StrictMonoOn κ (Ioo (-δ') δ')) ∨
      ∀ κ : ℝ → ℝ, (∀ x : ℝ, |x| < δ' → F x = a.pos (κ x)) → StrictAntiOn κ (Ioo (-δ') δ')) := by
  set b : Passage := ⟨a.I, deck (-1) ∘ a.pos, a.arg, a.offset⟩ with hb
  have lb : ProperLine b.pos := N29_2.properLine_deck ha.line (-1)
  have eb : deck 1 ∘ b.pos = a.pos := by funext t; show deck 1 (deck (-1) (a.pos t)) = _; simp only [deck]; push_cast; ring
  have hba : Below b.pos a.pos := by
    have h3 : ∀ z, (deck (-1) z ∈ upSet (deck (-1) ∘ a.pos) ↔ z ∈ upSet a.pos) ∧ (deck (-1) z ∈ downSet (deck (-1) ∘ a.pos) ↔ z ∈ downSet a.pos) := fun z => by
      have := side_deck ha.line 0 (-1) z
      rwa [zero_add, deck_zero_comp] at this
    have h4 : ∀ z, (deck (-1) z ∈ upSet a.pos ↔ z ∈ upSet c.pos) ∧ (deck (-1) z ∈ downSet a.pos ↔ z ∈ downSet c.pos) := fun z => by
      have := side_deck ha.line 1 (-1) z
      rw [show (1 : ℤ) + -1 = 0 by norm_num, deck_zero_comp, ← e] at this; exact this
    have h5 : ∀ w, ∃ z, deck (-1) z = w := fun w => ⟨deck 1 w, by simp only [deck]; push_cast; ring⟩
    constructor
    · intro w hw
      obtain ⟨z, rfl⟩ := h5 w
      exact (h4 z).2.2 (hac.1 ((h3 z).2.1 hw))
    · intro w hw
      obtain ⟨z, rfl⟩ := h5 w
      exact (h3 z).1.2 (hac.2 ((h4 z).1.1 hw))
  have h0 : (0 : ℂ) ∈ Hd δ := ⟨mem_ball_self hδ, by simp⟩
  have h00 := hr 0 (by simpa using hδ)
  rw [Complex.ofReal_zero] at h00
  obtain ⟨t₀, ht₀⟩ := h00
  have hd : F 0 ∈ downSet c.pos := by
    by_contra h
    exact h1 (mem_range_of_notMem hc.line (by rw [← ht₀]; exact hac.down ha.line t₀) h)
  have hu : F 0 ∈ upSet b.pos := by
    by_contra h
    exact h2 (mem_range_of_notMem lb h (by rw [← ht₀]; exact hba.up ha.line t₀))
  have ho : IsOpen (downSet c.pos ∩ upSet b.pos) := hc.line.sides'.2.1.inter lb.sides'.1
  obtain ⟨δ₁, hδ₁, hδ₁δ, hnear⟩ : ∃ δ₁ > 0, δ₁ ≤ δ ∧ ∀ z ∈ Hd δ₁, F z ∈ downSet c.pos ∩ upSet b.pos := by
    obtain ⟨r, hr0, h3⟩ := Metric.mem_nhdsWithin_iff.1 ((hFc 0 h0) (ho.mem_nhds ⟨hd, hu⟩))
    exact ⟨min r δ, lt_min hr0 hδ, min_le_right _ _, fun z hz => h3 ⟨ball_subset_ball (min_le_left _ _) hz.1, ball_subset_ball (min_le_right _ _) hz.1, hz.2⟩⟩
  have hs : Hd δ₁ ⊆ Hd δ := fun z hz => ⟨ball_subset_ball hδ₁δ hz.1, hz.2⟩
  have hsh : halfDisk δ₁ ⊆ halfDisk δ := fun z hz => ⟨hz.1, ball_subset_ball hδ₁δ hz.2⟩
  have hFc' := hFc.mono hs
  have hFd' := hFd.mono hsh
  have hFi' := hFi.mono hsh
  have hoffc : ∀ z ∈ Hd δ₁, F z ∉ range c.pos := fun z hz ⟨t, h⟩ => (range_notMem_sides hc.line t).2 (h ▸ (hnear z hz).1)
  have hoffb : ∀ z ∈ Hd δ₁, F z ∉ range b.pos := fun z hz ⟨t, h⟩ => (range_notMem_sides lb t).1 (h ▸ (hnear z hz).2)
  have hdic : MapsTo F (halfDisk δ₁) (upSet a.pos) ∨ MapsTo F (halfDisk δ₁) (downSet a.pos) := by
    have h3 := ha.line.sides'
    have h4 : F '' halfDisk δ₁ ⊆ upSet a.pos ∪ downSet a.pos := by
      rintro _ ⟨z, hz, rfl⟩; rw [h3.2.2.2.1]; exact hoff z (hsh hz)
    have h5 := ((hd_conv δ₁).isPreconnected.image F hFd'.continuousOn).subset_or_subset h3.1 h3.2.1 h3.2.2.1 h4
    exact h5.imp (fun h z hz => h ⟨z, hz, rfl⟩) fun h z hz => h ⟨z, hz, rfl⟩
  have hr' : ∀ x : ℝ, |x| < δ₁ → F x ∈ range a.pos := fun x hx => hr x (hx.trans_le hδ₁δ)
  rcases hdic with hup | hdn
  · obtain ⟨l₀, hl₀, hm₀⟩ := in_lens ha.line hc.line hac (by rw [← e]; exact Below.refl _) hδ₁ hFd'.continuousOn fun z hz => ⟨hup hz, (hnear z (hd_sub hz)).1⟩
    obtain ⟨l, hl, hcal, hdom, hsc⟩ := N40_4Fin.exists_occupied ha hc hac hl₀
    obtain ⟨y₀, G, R, hR, S, hpos, -⟩ := lens_germ ha.line hc.line hac hl hδ₁ hFc' hFd' hFi' (hdom ▸ hm₀)
      fun x hx => ⟨Or.inl (hr' x hx), fun h => hoffc _ (hd_real hx) h.2⟩
    have hy : 0 < y₀ := hpos ⟨t₀, ht₀⟩
    refine ⟨R, S.gm.pos, hR.trans hδ₁δ, Or.inl ⟨l, y₀, G, hcal, hsc, ⟨hl, S, hy⟩, fun κ hκ => ?_⟩⟩
    obtain ⟨-, τ, σ, hW⟩ := exists_walls (l := l) ha.line hc.line hl.1 hl.2.2
    have h3 : ∀ x ∈ Ioo (-R) R, κ x = τ (y₀ + (G x).re) := fun x hx => by
      have hx' := abs_lt.2 hx
      have h4 := S.eq x (hd_real hx')
      rw [S.real_eq hx', hW.right _ (S.keep.1 hy x hx'), hκ x hx'] at h4
      exact (ha.line.inj h4).symm
    intro x hx x' hx' hlt
    rw [h3 x hx, h3 x' hx']
    exact hW.rm (S.keep.1 hy x (abs_lt.2 hx)) (S.keep.1 hy x' (abs_lt.2 hx')) (S.incr hx hx' hlt)
  · obtain ⟨l, hl, hm⟩ := in_lens (a := b) (c := a) lb ha.line hba (by rw [eb]; exact Below.refl _) hδ₁ hFd'.continuousOn fun z hz => ⟨(hnear z (hd_sub hz)).2, hdn hz⟩
    obtain ⟨y₀, G, R, hR, S, -, hneg⟩ := lens_germ lb ha.line hba hl hδ₁ hFc' hFd' hFi' hm
      fun x hx => ⟨Or.inr (hr' x hx), fun h => hoffb _ (hd_real hx) h.1⟩
    have hy : y₀ < 0 := hneg ⟨t₀, ht₀⟩
    refine ⟨R, S.gm.pos, hR.trans hδ₁δ, Or.inr fun κ hκ => ?_⟩
    obtain ⟨-, τ, σ, hW⟩ := exists_walls (l := l) lb ha.line hl.1 hl.2.2
    have h3 : ∀ x ∈ Ioo (-R) R, κ x = σ (y₀ + (G x).re) := fun x hx => by
      have hx' := abs_lt.2 hx
      have h4 := S.eq x (hd_real hx')
      rw [S.real_eq hx', hW.left _ (S.keep.2 hy x hx'), hκ x hx'] at h4
      exact (ha.line.inj h4).symm
    intro x hx x' hx' hlt
    rw [h3 x hx, h3 x' hx']
    exact hW.la (S.keep.2 hy x (abs_lt.2 hx)) (S.keep.2 hy x' (abs_lt.2 hx')) (S.incr hx hx' hlt)

end IGBlueprint.Lib.N53_1Fin

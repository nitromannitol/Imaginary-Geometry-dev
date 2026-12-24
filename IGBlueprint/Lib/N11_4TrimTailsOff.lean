import IGBlueprint.Lib.N11_4TrimFarSide
import IGBlueprint.Lib.N11_4TrimChoiceConn
import IGBlueprint.Lib.N11_4TrimOrder

/-!
# Node 11.4, redrawing: the far tail of a labelled flank stays off the wall ray of the other side

`TailsOffWall .redraw`, from `tw_farTailOwnSide`: the far tail starts on its own side of the end of
`tw_barrier`, so to reach the physical ray of the other side it would have to cross it.
-/

noncomputable section

open MeasureTheory Set Filter Topology Complex
open scoped NNReal ENNReal Real ComplexConjugate

namespace IGBlueprint.Lib.N11_4

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg

/-- A far tail is a part of its flank. -/
theorem tw_cut_sub {c : Curve} (hs : c.Simple) (e : End) (G Z : Set Sph) :
    ((c.cutTo e G).rev.through Z).trace ⊆ c.trace := by
  have ha : (e.outward c).Simple := by
    unfold End.outward
    split
    · exact hs
    · exact N14_1.simple_rev hs
  have atr : (e.outward c).trace = c.trace := by
    unfold End.outward
    split
    · rfl
    · exact N14_1.trace_rev_eq _
  set a := e.outward c with had
  have hb : a.rev.Simple := N14_1.simple_rev ha
  have τI : a.rev.firstTime G ∈ unitInterval := N15_3G1Cut.firstTime_mem _ _
  have e1 : (c.cutTo e G).rev = a.rev.part (a.rev.firstTime G) 1 := by
    have e0 : c.cutTo e G = (a.rev.part (a.rev.firstTime G) 1).rev := by
      show (a.rev.after (a.rev.through G)).rev = _
      rw [N14_1.after_through_simple hb G]
    rw [e0, rev_rev']
  refine (N4_1.trace_through_subset _ Z).trans ?_
  refine (image_mono (Icc_subset_Icc_right (N15_3G1Cut.firstTime_mem _ _).2)).trans ?_
  show (c.cutTo e G).rev.trace ⊆ c.trace
  rw [e1, N15_1.trace_part a.rev τI.1 τI.2 le_rfl, ← atr, ← N14_1.trace_rev_eq a]
  exact image_mono (Icc_subset_Icc_left τI.1)

/-- Seen from the end, which physical side lies where. -/
theorem tw_turn_ray (e : End) :
    e.turn '' (departSide e .left).physicalRay = realPt '' Iio 0 ∧
      e.turn '' (departSide e .right).physicalRay = realPt '' Ioi 0 := by
  have rl : Side.left.ray = Iio (0 : ℝ) := by
    ext v
    show 0 < (-1 : ℝ) * v ↔ v < 0
    constructor <;> intro h <;> linarith
  have rr : Side.right.ray = Ioi (0 : ℝ) := by
    ext v
    show 0 < (1 : ℝ) * v ↔ 0 < v
    rw [one_mul]
  have exr : ∀ v : ℝ, v ≠ 0 → exchange (realPt v) = realPt (-v⁻¹) := fun v hv => by
    show exchange (pt (v : ℂ)) = pt ((-v⁻¹ : ℝ) : ℂ)
    rw [exch_pt (ofReal_ne_zero.2 hv)]
    push_cast
    rfl
  have im1 : exchange '' (realPt '' Ioi (0 : ℝ)) = realPt '' Iio 0 := by
    ext p
    constructor
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      have hv' : (0 : ℝ) < v := hv
      exact ⟨-v⁻¹, neg_lt_zero.2 (inv_pos.2 hv'), (exr v hv'.ne').symm⟩
    · rintro ⟨v, hv, rfl⟩
      have hv' : v < (0 : ℝ) := hv
      have h0 : (0 : ℝ) < -v⁻¹ := neg_pos.2 (inv_lt_zero.2 hv')
      refine ⟨_, ⟨-v⁻¹, h0, rfl⟩, ?_⟩
      rw [exr _ h0.ne', inv_neg, inv_inv, neg_neg]
  have im2 : exchange '' (realPt '' Iio (0 : ℝ)) = realPt '' Ioi 0 := by
    rw [← im1, image_image]
    simp only [N3_2.exchange_exchange, image_id']
  cases e
  · rw [turn_bottom]
    refine ⟨?_, ?_⟩
    · show id '' (realPt '' Side.left.ray) = _
      rw [image_id, rl]
    · show id '' (realPt '' Side.right.ray) = _
      rw [image_id, rr]
  · rw [turn_top]
    refine ⟨?_, ?_⟩
    · show exchange '' (realPt '' Side.right.ray) = _
      rw [rr, im1]
    · show exchange '' (realPt '' Side.left.ray) = _
      rw [rl, im2]

/-- **`TailsOffWall` for the redrawing.** -/
theorem tw_tailsOffWall : Choice.TailsOffWall .redraw := by
  intro J₀ J₁ r₀ r₁ ρ N₀ B₀ phys W S x₀ hS _ _ _ t _ P hP
  have hJ : J₀.OK := hS.ends.ok₀
  obtain ⟨η, ηc, η0, ηim, ηr, ηinf, ηoff, htail⟩ := tw_farTailOwnSide J₀ J₁ x₀ r₀ r₁ ρ N₀ B₀ hJ
    hS.ends.other hS.base hS.simple hS.room₀.1 _ rfl
  obtain ⟨q, fin, qn, tr, o1, o2⟩ := htail t.opp P hP
  set r : ℝ := Real.exp (-(x₀.D₀ + ((max J₀.a J₀.b : ℕ) : ℝ) * J₀.L + 10 * J₀.L)) with hr
  have r0 : 0 < r := Real.exp_pos _
  set e := J₀.e with he
  set T := farTail J₀ .redraw (x₀.c t.opp) x₀.D₀ t.opp P with hT
  have sub : T.trace ⊆ (x₀.c t.opp).trace := tw_cut_sub (hS.simple t.opp).2 _ _ _
  rw [disjoint_left]
  intro p hp hray
  -- the far tail in the turned coordinates
  set g : ℝ → ℂ := fun u => value (e.turn (T.run u)) with hg
  have gpt : ∀ u ∈ unitInterval, e.turn (T.run u) = pt (g u) ∧ 0 ≤ (g u).im ∧ r ≤ ‖g u‖ := by
    intro u hu
    obtain ⟨z, ez, zi, zr⟩ := tr _ ⟨u, hu, rfl⟩
    have : g u = z := by simp only [hg, ez]; rfl
    rw [this]
    exact ⟨ez, zi, zr⟩
  have gc : ContinuousOn g unitInterval := by
    refine tw_value_cont.comp ((turn_cont e).comp_continuousOn (N1_2.continuousOn_run T)) fun u hu => ?_
    show e.turn (T.run u) ≠ pole
    rw [(gpt u hu).1]
    exact OnePoint.coe_ne_infty _
  have Jc : ContinuousOn (fun u => twJ r (g u)) unitInterval :=
    tw_J_cont.comp gc fun u hu => norm_pos_iff.1 (r0.trans_le (gpt u hu).2.2)
  have g1 : g 1 = q := by
    have k : e.turn (T.run 1) = pt q := fin
    exact OnePoint.coe_injective ((gpt 1 unitInterval.one_mem).1.symm.trans k)
  obtain ⟨up, upI, eup⟩ := hp
  -- the end of the barrier
  set δ : ℝ → ℂ := fun τ => twJ r (η (τ / (1 - τ))) with hδ
  have par : ∀ τ ∈ Ico (0 : ℝ) 1, 0 ≤ τ / (1 - τ) := fun τ hτ => div_nonneg hτ.1 (sub_pos.2 hτ.2).le
  have ηS : ∀ w, 0 ≤ w → r ≤ ‖η w‖ := by
    intro w hw
    rcases hw.eq_or_lt with h | h
    · rw [← h, η0]
    · exact (ηr w h).le
  have δc : ContinuousOn δ (Ico 0 1) := by
    have c : ContinuousOn (fun τ : ℝ => τ / (1 - τ)) (Ico 0 1) :=
      continuousOn_id.div (continuousOn_const.sub continuousOn_id) fun τ hτ => (sub_pos.2 hτ.2).ne'
    exact tw_J_cont.comp (ηc.comp c par) fun τ hτ => norm_pos_iff.1 (r0.trans_le (ηS _ (par τ hτ)))
  have δim : ∀ τ ∈ Ioo (0 : ℝ) 1, 0 < (δ τ).im := by
    intro τ hτ
    have w0 : 0 < τ / (1 - τ) := div_pos hτ.1 (sub_pos.2 hτ.2)
    show 0 < (twJ r (η _)).im
    rw [tw_J_im r0 (ηr _ w0).le]
    refine mul_pos (ηim _ w0.le) (div_pos (sub_pos.2 (pow_lt_pow_left₀ (ηr _ w0) r0.le two_ne_zero))
      (mul_pos r0 (pow_pos (r0.trans (ηr _ w0)) 2)))
  have δinf : Tendsto (fun τ => ‖δ τ‖) (𝓝[<] (1 : ℝ)) atTop := by
    have winf : Tendsto (fun τ : ℝ => τ / (1 - τ)) (𝓝[<] 1) atTop := by
      have inv : Tendsto (fun τ : ℝ => (1 - τ)⁻¹) (𝓝[<] 1) atTop := by
        refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
        · have c : Continuous fun τ : ℝ => 1 - τ := by fun_prop
          have k := c.tendsto 1
          rw [sub_self] at k
          exact k.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with τ hτ
          exact sub_pos.2 (show τ < 1 from hτ)
      refine tendsto_atTop_mono' _ ?_ (inv.atTop_mul_const (show (0 : ℝ) < 1 / 2 by norm_num))
      filter_upwards [Ioo_mem_nhdsLT (show (1 / 2 : ℝ) < 1 by norm_num)] with τ hτ
      rw [div_eq_inv_mul τ]
      exact mul_le_mul_of_nonneg_left hτ.1.le (inv_nonneg.2 (sub_pos.2 hτ.2).le)
    have k : Tendsto (fun τ : ℝ => ‖η (τ / (1 - τ))‖ / r - 1) (𝓝[<] 1) atTop :=
      tendsto_atTop_add_const_right _ (-1) ((ηinf.comp winf).atTop_div_const r0)
    refine tendsto_atTop_mono' _ ?_ k
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with τ hτ
    exact tw_J_large r0 (ηS _ (par τ ⟨hτ.1.le, hτ.2⟩))
  have δ0 : δ 0 = ((2 * Real.cos (arg (η 0)) : ℝ) : ℂ) := by
    simp only [hδ, zero_div]
    exact tw_J_circle r0 η0
  have meet : ∀ u ∈ unitInterval, ∀ τ ∈ Ico (0 : ℝ) 1, twJ r (g u) ≠ δ τ := by
    intro u hu τ hτ h
    have eq : g u = η (τ / (1 - τ)) :=
      tw_J_inj r0 (gpt u hu).2.2 (ηS _ (par τ hτ)) (gpt u hu).2.1 (ηim _ (par τ hτ)).le h
    refine ηoff _ (par τ hτ) t.opp (sub ?_)
    rw [← eq, ← (gpt u hu).1, tw_turn_turn]
    exact ⟨u, hu, rfl⟩
  -- the two ends of the path along the far tail
  have θim : 0 < (η 0).im := ηim 0 le_rfl
  have θ0 : 0 < arg (η 0) :=
    lt_of_le_of_ne (arg_nonneg_iff.2 θim.le) fun k => θim.ne' (arg_eq_zero_iff.1 k.symm).2
  have θπ : arg (η 0) < π := arg_lt_pi_iff.2 (Or.inr θim.ne')
  have c1 : Real.cos (arg (η 0)) < 1 := by
    have := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨θ0.le, θπ.le⟩ θ0
    rwa [Real.cos_zero] at this
  have c2 : -1 < Real.cos (arg (η 0)) := by
    have := Real.strictAntiOn_cos ⟨θ0.le, θπ.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ θπ
    rwa [Real.cos_pi] at this
  have qim : 0 ≤ q.im := g1 ▸ (gpt 1 unitInterval.one_mem).2.1
  have qI : arg q ∈ Icc 0 π := ⟨arg_nonneg_iff.2 qim, arg_le_pi q⟩
  have Jq : twJ r (g 1) = ((2 * Real.cos (arg q) : ℝ) : ℂ) := by
    rw [g1]
    exact tw_J_circle r0 qn
  have gup : ∀ v : ℝ, e.turn p = realPt v → g up = v ∧ r ≤ |v| := by
    intro v hv
    have k : e.turn (T.run up) = pt (v : ℂ) := by rw [eup]; exact hv
    have ev : g up = v := OnePoint.coe_injective ((gpt up upI).1.symm.trans k)
    refine ⟨ev, ?_⟩
    have := (gpt up upI).2.2
    rwa [ev, norm_real, Real.norm_eq_abs] at this
  have Jv : ∀ v : ℝ, g up = v → twJ r (g up) = ((v / r + r / v : ℝ) : ℂ) := by
    intro v ev
    rw [ev]
    unfold twJ
    push_cast
    rfl
  have big : ∀ v : ℝ, r ≤ v → 2 ≤ v / r + r / v := by
    intro v hv
    have v0 : 0 < v := r0.trans_le hv
    rw [div_add_div _ _ r0.ne' v0.ne', le_div_iff₀ (mul_pos r0 v0)]
    nlinarith [sq_nonneg (v - r)]
  have mI : ∀ s ∈ Icc (0 : ℝ) 1, ∀ a ∈ unitInterval, ∀ b ∈ unitInterval, a + s * (b - a) ∈ unitInterval := by
    intro s hs a ha b hb
    have := (convex_Icc (0 : ℝ) 1).add_smul_sub_mem ha hb hs
    rwa [smul_eq_mul] at this
  have path : ∀ a ∈ unitInterval, ∀ b ∈ unitInterval, ∀ x y : ℝ, twJ r (g a) = (x : ℂ) → twJ r (g b) = (y : ℂ) →
      x < 2 * Real.cos (arg (η 0)) → 2 * Real.cos (arg (η 0)) < y → False := by
    intro a ha b hb x y ex ey h1 h2
    have c : ContinuousOn (fun s => twJ r (g (a + s * (b - a)))) (Icc 0 1) :=
      Jc.comp (by fun_prop) fun s hs => mI s hs a ha b hb
    obtain ⟨s, hs, τ, hτ, h⟩ := half_cross_ray (γ := fun s => twJ r (g (a + s * (b - a)))) (δ := δ)
      (x := x) (y := y) (z := 2 * Real.cos (arg (η 0))) c δc
      (fun s hs => tw_J_im_nonneg r0 (gpt _ (mI s hs a ha b hb)).2.2 (gpt _ (mI s hs a ha b hb)).2.1) δim
      (by simpa using ex)
      (by
        have : a + 1 * (b - a) = b := by ring
        simpa only [this] using ey)
      δ0 δinf h1 h2
    exact meet _ (mI s hs a ha b hb) τ hτ h
  obtain ⟨hl, hrr⟩ := tw_turn_ray e
  have ne : realPt '' Ioi (0 : ℝ) ≠ realPt '' Iio 0 := by
    intro k
    have m : realPt 1 ∈ realPt '' Iio (0 : ℝ) := k ▸ ⟨1, (one_pos : (0 : ℝ) < 1), rfl⟩
    obtain ⟨v, hv, ev⟩ := m
    have : v = 1 := ofReal_injective (OnePoint.coe_injective ev)
    rw [this] at hv
    exact absurd (show (1 : ℝ) < 0 from hv) (by norm_num)
  have sides : (e.turn '' t.opp.physicalRay = realPt '' Iio 0 ∧ e.turn '' t.physicalRay = realPt '' Ioi 0) ∨
      (e.turn '' t.opp.physicalRay ≠ realPt '' Iio 0 ∧ e.turn '' t.physicalRay = realPt '' Iio 0) := by
    cases h0 : e <;> rw [h0] at hl hrr <;> cases t
    · exact Or.inr ⟨fun k => ne (hrr.symm.trans k), hl⟩
    · exact Or.inl ⟨hl, hrr⟩
    · exact Or.inl ⟨hl, hrr⟩
    · exact Or.inr ⟨fun k => ne (hrr.symm.trans k), hl⟩
  have m : e.turn p ∈ e.turn '' t.physicalRay := mem_image_of_mem _ hray
  rcases sides with ⟨s1, s2⟩ | ⟨s1, s2⟩
  · rw [s2] at m
    obtain ⟨v, hv, ev⟩ := m
    have v0 : (0 : ℝ) < v := hv
    obtain ⟨gv, rv⟩ := gup v ev.symm
    rw [abs_of_pos v0] at rv
    have lt := Real.strictAntiOn_cos ⟨θ0.le, θπ.le⟩ qI (o1 s1)
    refine path 1 unitInterval.one_mem up upI _ _ Jq (Jv v gv) (by linarith) ?_
    have := big v rv
    linarith
  · rw [s2] at m
    obtain ⟨v, hv, ev⟩ := m
    have v0 : v < (0 : ℝ) := hv
    obtain ⟨gv, rv⟩ := gup v ev.symm
    rw [abs_of_neg v0] at rv
    have lt := Real.strictAntiOn_cos qI ⟨θ0.le, θπ.le⟩ (o2 s1)
    refine path up upI 1 unitInterval.one_mem _ _ (Jv v gv) Jq ?_ (by linarith)
    have := big (-v) rv
    rw [neg_div, div_neg] at this
    linarith

end IGBlueprint.Lib.N11_4

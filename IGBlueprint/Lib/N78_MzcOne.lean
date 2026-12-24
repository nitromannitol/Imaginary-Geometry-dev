import IGBlueprint.Lib.N78_MzcShe
import IGBlueprint.Lib.N78_MzcLen
import IGBlueprint.Lib.N78_MzeWal

/-!
# Node 78.1, `cx_mass`, `HeldPart`: one run of the held line in the lens

`wall_mono`: a chart into the half plane increases along an interval where it is real. **`one_run`**: a carried run of the held line, off the joint, is a run along the seed line `A` on the sheet `n₀`, or a run on
the right wall, upwards, on the sheet `-c`, or a run on the left wall, downwards, on the sheet `1 - c`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N78_Mzc
open IGBlueprint IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N78_Mzd
open IGBlueprint.Lib.N29_5Fin (lt lt_strictMono)
open IGBlueprint.Lib.N29_7Fin (LiftOK Walls exists_walls)
open IGBlueprint.Lib.N78_Mxy (look)
open IGBlueprint.Lib.N77_2Fin (core_of_ordered proper_deck)

attribute [-instance] IGBlueprint.curveTopology

/-- What is used of the chart `F`. -/
structure Cht (F : SphereMap) : Prop where
  cont : ContinuousOn F (closure half)
  into : MapsTo F half half
  inj : InjOn F half
  diff : ∀ z ∈ H, DifferentiableAt ℂ (localCoord F) z

variable {F : SphereMap}

theorem Cht.half_pt (h : Cht F) {z : ℂ} (hz : z ∈ H) : F (pt z) = pt (localCoord F z) ∧ localCoord F z ∈ H := by
  obtain ⟨u, hu, e⟩ := h.into ⟨z, hz, rfl⟩
  have : localCoord F z = u := by show value (F (pt z)) = u; rw [← e]; rfl
  rw [this]; exact ⟨e.symm, hu⟩

/-- **The chart increases along a wall.** -/
theorem wall_mono (h : Cht F) {s s' : ℝ} (h1 : ∀ x ∈ Ioo s s', F (realPt x) = pt (localCoord F x) ∧ (localCoord F x).im = 0) :
    StrictMonoOn (fun x : ℝ => (localCoord F x).re) (Ioo s s') ∧ ContinuousOn (fun x : ℝ => (localCoord F x).re) (Ioo s s') := by
  have hl : ∀ x ∈ Ioo s s', Tendsto (localCoord F) (𝓝[H] (x : ℂ)) (𝓝 (localCoord F x)) := fun x hx => by
    have a1 : Tendsto pt (𝓝[H] (x : ℂ)) (𝓝[closure half] (realPt x)) :=
      tendsto_nhdsWithin_iff.2 ⟨(OnePoint.continuous_coe.tendsto _).mono_left nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun z hz => subset_closure ⟨z, hz, rfl⟩⟩
    have a2 := (h.cont (realPt x) (N9_8.realPt_mem_closure_half x)).tendsto.comp a1
    rw [(h1 x hx).1] at a2
    have a3 : ContinuousAt value (pt (localCoord F x)) := OnePoint.continuousAt_coe.2 continuousAt_id
    exact a3.tendsto.comp a2
  obtain ⟨m, m1, m2, m3⟩ := N78_Mva.real_map (s := s) (t := s') (μ := localCoord F) (fun z hz => (h.diff z hz).differentiableWithinAt) (fun z hz => (h.half_pt hz).2)
    (fun z hz w hw e => OnePoint.coe_injective (h.inj ⟨z, hz, rfl⟩ ⟨w, hw, rfl⟩ ((h.half_pt hz).1.trans ((congrArg pt e).trans (h.half_pt hw).1.symm))))
    fun x hx => by
      have := (Complex.continuous_im.tendsto _).comp (hl x hx)
      rwa [(h1 x hx).2] at this
  have key : ∀ x ∈ Ioo s s', (localCoord F x).re = m x := fun x hx => by
    have := N78_Mva.bot_real' x
    rw [tendsto_nhds_unique (hl x hx) ((m3 x hx).1.mono_right nhdsWithin_le_nhds), Complex.ofReal_re]
  exact ⟨fun x hx y hy hxy => by show (localCoord F x).re < (localCoord F y).re; rw [key x hx, key y hy]; exact m1 hx hy hxy, m2.congr key⟩

variable {e : Exp} {m : Curve × Curve} {i : Bool} {l : Lens} {a b : Passage} {P Q A T : Curve} {z : ℂ} {r : ℝ} {θ : ℝ} {ρ ζ : ℝ → ℝ} {n₀ c : ℤ}

theorem carry_deck {n : ℤ} {w w' : ℂ} (h : w = w' + (n : ℂ) * (fullTurn : ℂ) * Complex.I) : w = deck n w' := h.trans (deck_eq _ _)

theorem deck_inj {n n' : ℤ} {w : ℂ} (h : deck n w = deck n' w) : n = n' := N78_FlfFin.deck_inj_int h

/-- **One run.** -/
theorem one_run (h : Hld e m i l a b P Q A T z r) (t : Tms e m i l a P A θ ρ ζ n₀ c) (hF : Cht F) {n : ℤ} {up : Bool} {x : ℝ} (hC : Carried e m l F i n up x)
    (hne : look l (F (realPt x)) ≠ look l (A.run 1)) :
    (n = n₀ ∧ if up then FwdT (localCoord F) A x else BwdT (localCoord F) A x) ∨
    (WallAt (localCoord F) x ∧ 0 < (localCoord F x).re ∧ n = -c ∧ up = true) ∨
    (WallAt (localCoord F) x ∧ (localCoord F x).re < 0 ∧ n = 1 - c ∧ up = false) := by
  obtain ⟨s, s', hx, τ, hτ, hd, hr⟩ := hC
  have hcl : ∀ y : ℝ, realPt y ∈ closure half := fun y => N9_8.realPt_mem_closure_half y
  have hFc : ∀ y : ℝ, F (realPt y) ∈ closure half := fun y => by
    have h1 := hF.cont.image_closure ⟨_, hcl y, rfl⟩
    exact closure_mono hF.into.image_subset h1
  have hc : ContinuousAt τ x := hτ.continuousAt (Ioo_mem_nhds hx.1 hx.2)
  have near : ∀ p : ℝ → Prop, (∀ᶠ y in 𝓝 x, p y) → ∃ r r' : ℝ, x ∈ Ioo r r' ∧ Ioo r r' ⊆ Ioo s s' ∧ ∀ y ∈ Ioo r r', p y := fun p hp => by
    obtain ⟨r, r', h1, h2⟩ := mem_nhds_iff_exists_Ioo_subset.1 (inter_mem hp (Ioo_mem_nhds hx.1 hx.2))
    exact ⟨r, r', h1, fun y hy => (h2 hy).2, fun y hy => (h2 hy).1⟩
  have hθ : τ x ≠ θ := fun he => hne (by rw [← (hr x hx).2.2.2.2.1, he, ← t.joint])
  rcases lt_or_gt_of_ne hθ with h1 | h1
  · -- along the seed line
    left
    obtain ⟨q, q', q1, q2, q3⟩ := near _ (hc.eventually_lt_const h1)
    have hpt : ∀ y ∈ Ioo q q', pt (localCoord F y) = A.run (ρ (τ y)) := fun y hy => by
      obtain ⟨k1, k2, -, -, k5, -⟩ := hr y (q2 hy)
      obtain ⟨g1, g2, -⟩ := t.head (τ y) ⟨k1.1, q3 y hy⟩
      rw [← k2]
      exact (N78_Mze.look_inj h.ord h.inc (h.line.inner _ g1) (hFc y) (g2.trans k5)).symm
    have hmem : ∀ y ∈ Ioo q q', τ y ∈ Icc 0 θ := fun y hy => ⟨(hr y (q2 hy)).1.1, (q3 y hy).le⟩
    have hal : Along (localCoord F) A (fun y => ρ (τ y)) q q' :=
      ⟨t.cont.comp (hτ.mono q2) hmem, fun y hy => ⟨Ico_subset_Icc_self (t.head (τ y) ⟨(hmem y hy).1, q3 y hy⟩).1, hpt y hy⟩⟩
    constructor
    · obtain ⟨k1, k2, -, -, k5, k6⟩ := hr x hx
      obtain ⟨-, -, g3⟩ := t.head (τ x) ⟨k1.1, h1⟩
      rw [← hpt x q1, show value (pt (localCoord F x)) = localCoord F x from rfl, carry_deck k6] at g3
      exact deck_inj g3
    · cases up
      · exact ⟨q, q', q1, _, hal, fun y hy w hw hyw => t.mono (hmem w hw) (hmem y hy) ((show StrictAntiOn τ (Ioo s s') from hd) (q2 hy) (q2 hw) hyw)⟩
      · exact ⟨q, q', q1, _, hal, fun y hy w hw hyw => t.mono (hmem y hy) (hmem w hw) ((show StrictMonoOn τ (Ioo s s') from hd) (q2 hy) (q2 hw) hyw)⟩
  · -- on the held path
    right
    have hτ1 : ∀ y ∈ Ioo s s', θ < τ y → (localCoord F y).im = 0 := fun y hy hlt => by
      obtain ⟨k1, k2, k3, -, k5, -⟩ := hr y hy
      refine le_antisymm (not_lt.1 fun h0 => ?_) k3
      refine h.line.into (F (realPt y)) (by rw [k2]; exact ⟨_, h0, rfl⟩) ?_
      rw [← k5]; exact (t.tail _ ⟨hlt.le, k1.2⟩).2.1
    have hcF : ContinuousAt (fun y : ℝ => (localCoord F y).re) x := by
      have a0 : ContinuousAt (fun y : ℝ => F (realPt y)) x := (hF.cont.comp_continuous (OnePoint.continuous_coe.comp Complex.continuous_ofReal) hcl).continuousAt
      have a3 : ContinuousAt value (F (realPt x)) := by
        rw [(hr x hx).2.1]; exact OnePoint.continuousAt_coe.2 continuousAt_id
      exact Complex.continuous_re.continuousAt.comp (ContinuousAt.comp (g := value) a3 a0)
    have h0 := hτ1 x hx h1
    have hre : (localCoord F x).re ≠ 0 := fun hz => (hr x hx).2.2.2.1 (Complex.ext hz h0)
    have hW : WallAt (localCoord F) x := by
      filter_upwards [hc.eventually_const_lt h1, Ioo_mem_nhds hx.1 hx.2] with y y1 y2 using hτ1 y y2 y1
    obtain ⟨-, u₁, u₂, W⟩ := exists_walls (l := l) (a := a) (c := a.translate 1) (core_of_ordered h.ord).lf (proper_deck (core_of_ordered h.ord).lf 1) h.inc.1 h.inc.2.2
    have hlt : ContinuousOn lt (Ioo 0 1) := N29_5Fin.continuousOn_lt
    -- the equation on an interval where the sign of the chart is constant
    have eqn : ∀ y ∈ Ioo s s', θ < τ y → l.liftMap ((localCoord F y).re : ℂ) = deck (c + n) (a.pos (lt (ζ (τ y)))) := fun y hy hlt => by
      obtain ⟨k1, k2, k3, -, k5, k6⟩ := hr y hy
      have e1 : (((localCoord F y).re : ℝ) : ℂ) = localCoord F y := Complex.ext rfl (hτ1 y hy hlt).symm
      rw [e1, carry_deck k6, (t.tail _ ⟨hlt.le, k1.2⟩).2.2]
      simp only [deck]; push_cast; ring
    have dir : ∀ {q q' : ℝ}, Ioo q q' ⊆ Ioo s s' → (∀ y ∈ Ioo q q', θ < τ y) → ContinuousOn (fun y => lt (ζ (τ y))) (Ioo q q') ∧
        ∀ y ∈ Ioo q q', ∀ w ∈ Ioo q q', τ y ≤ τ w → lt (ζ (τ y)) ≤ lt (ζ (τ w)) := fun {q q'} q2 q3 => by
      have k0 : ∀ y ∈ Ioo q q', τ y ∈ Ico θ 1 := fun y hy => ⟨(q3 y hy).le, (hr y (q2 hy)).1.2⟩
      exact ⟨hlt.comp (t.tcont.comp (hτ.mono q2) fun y hy => Ico_subset_Icc_self (k0 y hy)) fun y hy => (t.tail _ (k0 y hy)).1, fun y hy w hw hyw =>
        lt_strictMono.monotoneOn (t.tail _ (k0 y hy)).1 (t.tail _ (k0 w hw)).1 (t.tmono (Ico_subset_Icc_self (k0 y hy)) (Ico_subset_Icc_self (k0 w hw)) hyw)⟩
    have lf := (core_of_ordered h.ord).lf
    have mid : ∀ {q q' : ℝ}, x ∈ Ioo q q' → ∃ y ∈ Ioo q q', x < y := fun {q q'} hq => by
      obtain ⟨y, y1, y2⟩ := exists_between hq.2
      exact ⟨y, ⟨hq.1.trans y1, y2⟩, y1⟩
    rcases lt_or_gt_of_ne hre with hs | hs
    · right
      obtain ⟨q, q', q1, q2, q3⟩ := near _ ((hc.eventually_const_lt h1).and (hcF.eventually_lt_const hs))
      obtain ⟨w1, w2⟩ := wall_mono hF fun y hy => ⟨(hr y (q2 hy)).2.1, hτ1 y (q2 hy) (q3 y hy).1⟩
      obtain ⟨d1, d2⟩ := dir q2 fun y hy => (q3 y hy).1
      have hanti : StrictAntiOn (fun y => u₂ (localCoord F (y : ℝ)).re) (Ioo q q') := fun y hy w hw hyw => W.la (q3 y hy).2 (q3 w hw).2 (w1 hy hw hyw)
      have he : ∀ y ∈ Ioo q q', a.pos (u₂ (localCoord F (y : ℝ)).re) = deck (c + n - 1) (a.pos (lt (ζ (τ y)))) := fun y hy => by
        have k1 := eqn y (q2 hy) (q3 y hy).1
        rw [W.left _ (q3 y hy).2] at k1
        have k2 : deck 1 (a.pos (u₂ (localCoord F (y : ℝ)).re)) = deck (c + n) (a.pos (lt (ζ (τ y)))) := k1
        simp only [deck] at k2 ⊢
        push_cast at k2 ⊢
        linear_combination k2
      have h0' := no_arc (core_of_ordered h.ord) (q1.1.trans q1.2) (W.lc.comp w2 fun y hy => (q3 y hy).2) d1 hanti.injOn he
      refine ⟨hW, hs, by omega, ?_⟩
      cases up
      · rfl
      · exfalso
        obtain ⟨y, hy, hxy⟩ := mid q1
        have k1 := d2 x q1 y hy ((show StrictMonoOn τ (Ioo s s') from hd) (q2 q1) (q2 hy) hxy).le
        have e1 := he x q1
        have e2 := he y hy
        rw [h0', N78_FlfFin.deck_zero] at e1 e2
        rw [← lf.inj e1, ← lf.inj e2] at k1
        exact absurd (hanti q1 hy hxy) (not_lt.2 k1)
    · left
      obtain ⟨q, q', q1, q2, q3⟩ := near _ ((hc.eventually_const_lt h1).and (hcF.eventually_const_lt hs))
      obtain ⟨w1, w2⟩ := wall_mono hF fun y hy => ⟨(hr y (q2 hy)).2.1, hτ1 y (q2 hy) (q3 y hy).1⟩
      obtain ⟨d1, d2⟩ := dir q2 fun y hy => (q3 y hy).1
      have hmono : StrictMonoOn (fun y => u₁ (localCoord F (y : ℝ)).re) (Ioo q q') := fun y hy w hw hyw => W.rm (q3 y hy).2 (q3 w hw).2 (w1 hy hw hyw)
      have he : ∀ y ∈ Ioo q q', a.pos (u₁ (localCoord F (y : ℝ)).re) = deck (c + n) (a.pos (lt (ζ (τ y)))) := fun y hy => by
        have k1 := eqn y (q2 hy) (q3 y hy).1
        rwa [W.right _ (q3 y hy).2] at k1
      have h0' := no_arc (core_of_ordered h.ord) (q1.1.trans q1.2) (W.rc.comp w2 fun y hy => (q3 y hy).2) d1 hmono.injOn he
      refine ⟨hW, hs, by omega, ?_⟩
      cases up
      · exfalso
        obtain ⟨y, hy, hxy⟩ := mid q1
        have k1 := d2 y hy x q1 ((show StrictAntiOn τ (Ioo s s') from hd) (q2 q1) (q2 hy) hxy).le
        have e1 := he x q1
        have e2 := he y hy
        rw [h0', N78_FlfFin.deck_zero] at e1 e2
        rw [← lf.inj e1, ← lf.inj e2] at k1
        exact absurd (hmono q1 hy hxy) (not_lt.2 k1)
      · rfl

end IGBlueprint.Lib.N78_Mzc

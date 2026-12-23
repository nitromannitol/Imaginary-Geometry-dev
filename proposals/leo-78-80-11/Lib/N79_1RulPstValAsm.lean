import IGBlueprint.Lib.N79_1RulPstValTip
import IGBlueprint.Lib.N79_1RulBay
import IGBlueprint.Lib.N79_1RulLocMea

/-!
# `ValueStep` from its parts

`site_value`: one field, one disk, one path: the mean off both lines is the mean of the chord. `valueStep_of`: the assembly.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1RulPstVal

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_4Fin IGBlueprint.Lib.N29_8Fin IGBlueprint.Lib.N79_1Rul
open IGBlueprint.Lib.N79_1RulMov IGBlueprint.Lib.N79_1RulPst
open IGBlueprint.Lib.N79_1Rul.Law (line)
open IGBlueprint.Lib.N79_1RulWst (runTo)
open IGBlueprint.Lib.N79_1Rul.Rai (Fit)
open IGBlueprint.Lib.N79_1Rul.Gro (zeta_inj)
open IGBlueprint.Lib.N79_1Rul.Egz (ringOf rest)

variable {p : PairParameters} {I : AnnularCut} {second : Bool}

/-- **One field, one disk, one path.** -/
theorem site_value (hO : PathOrder) (hPT : PathTurn) {A L C : Curve} {D : Chamber} {X : HalfPath} {t : ℝ≥0} {u : ℝ} {d : ℝ≥0 → ℝ} {σ : ℝ≥0 → ℝ}
    (Z : Site I A L C D X t u d σ) (hI : I.marked) (hDd : D ∈ I.disks A second) {T : ℂ → ℂ → ℝ} {a : ℂ → ℝ} (ha : Lift H (localCoord D.chart) a)
    (hT : Fits I A second D T a) (hWl : N79_1Rul.Walls I A second D a) {w : Word} (hw : w.ordered) {g : ℂ → ℝ}
    (hg : Harmonic (points (offTwo I A C)) g)
    (hgr : N26_2.logBound (rest p I g) (points (ringOf I (offTwo I A C))) (points (ringOf I (offTwo I A C)))ᶜ)
    (hturn : ∀ S, PathSec X t S → ∀ s ∈ Ioo 0 t, ∀ v ∈ Ioo 0 t, s < v →
      logSecants univ (I.extendedLine L).pos (σ s) (σ v) = T (X.η s) (X.η v) + S s v)
    (hmove : ∀ (e : Side) (r : ℝ) (f : ℂ → ℂ) (T : ℂ → ℂ → ℝ) (a : ℂ → ℝ), Shore L (clearTwo I A C) e u r f → Fit I L e r f T a →
      Tendsto (fun z => Rai.turned p I g (f z) - chi p.q * a z) (𝓝[H] (0 : ℂ)) (𝓝 (Rai.level p second e)))
    {F : Finset ℝ} (hfree : ∀ x : ℝ, x ∉ F → (∀ᶠ z in 𝓝[H] (x : ℂ), place I D z ∈ points (offTwo I A C)) →
      Tendsto (fun z => g (place I D z) + Rdg.add p I second D a z - w.mean p.q z) (𝓝[H] (x : ℂ)) (𝓝 0)) :
    ∀ z ∈ X.exterior t, g (place I D z) + Rdg.add p I second D a z = X.forceMean p.q w (bR p.q w) t (d t) 0 z := by
  have hv := Z.valid
  have hFc := Fi_conf hv t
  have hFm : MapsTo (Fi X t) H H := fun y hy => (hFc.2.mapsTo hy).1
  have hext : ∀ y ∈ H, Fi X t y ∈ X.exterior t := fun y hy => by rw [ext_eq hv]; exact hFc.2.mapsTo hy
  have hin : ∀ y ∈ H, place I D (Fi X t y) ∈ points (offTwo I A C) := fun y hy => Z.inside _ (hext y hy)
  obtain ⟨S, hS, hSΛ⟩ := hPT X t hv Z.inj
  obtain ⟨Λ, hΛ⟩ := (Fi_nearId hv t).exists_secArg
  set U : ℂ → ℝ := fun y => g (place I D (Fi X t y)) + Rdg.add p I second D a (Fi X t y) with hU
  have hUh : Harmonic H U := fun y hy => by
    have h1 : AnalyticAt ℂ (Fi X t) y := hFc.1.analyticAt (QuantumZipper.isOpen_H.mem_nhds hy)
    have h2 : DifferentiableOn ℂ (place I D) H := (N79_1PosSta.map_facts hI).1.comp Z.diff Z.strip
    have h3 : AnalyticAt ℂ (place I D) (Fi X t y) := h2.analyticAt (QuantumZipper.isOpen_H.mem_nhds (hFm hy))
    exact N4_1.harmonicAt_comp ((N4_1.harmonicAt_comp (hg _ (hin y hy)) h3).add (Rdg.add_harm hI hDd ha _ (hFm hy))) h1
  have hUs := seen_slow (p := p) hI hDd ha (zeta_inj hWl.1) hFc.1 hFc.2.injOn hFm hin hgr
  have key := chord_unique hv (q := p.q) hw (driven_mem hv Z.inj Z.driven t) hUh hUs F (fun x hx hxW => ?_) fun e x x' he hx hF => ?_
  · intro z hz
    rw [ext_eq hv] at hz
    obtain ⟨y, hy, rfl⟩ := hFc.2.surjOn hz
    exact key hy
  · -- on a bank of the moving line
    obtain ⟨e, he, hval⟩ : ∃ e : Side, x ∈ bankSet X t (d t) e ∧ (if x < d t then -lam p.q else lam p.q) = e.select (-lam p.q) (lam p.q) := by
      rcases lt_or_gt_of_ne hxW with h | h
      · exact ⟨.left, ⟨hx.1, h⟩, ite_eq_left h⟩
      · exact ⟨.right, ⟨h, hx.2⟩, ite_eq_right h.not_gt⟩
    have hop : IsOpen (bankSet X t (d t) e) := by cases e <;> exact isOpen_Ioo
    obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 hop x he
    have hr : 0 < ε / 2 := by linarith
    have hx' : ∀ v ∈ Icc (-(ε / 2)) (ε / 2), x + v ∈ bankSet X t (d t) e := fun v hv => hsub (by
      rw [mem_ball, Real.dist_eq, add_sub_cancel_left]
      exact (abs_le.2 hv).trans_lt (by linarith))
    obtain ⟨θ, h1, h2⟩ := bank_times hO hv Z.inj Z.driven Z.pos e
    have h3 := hmove e _ _ _ _ (Z.shore h1 h2 hr hx') (Z.fit h1 h2 hr hx' hT.1 hT.2.1 (hturn S hS) hΛ (hSΛ Λ hΛ))
    have h4 : Tendsto (fun y : ℂ => y - x) (𝓝[H] (x : ℂ)) (𝓝[H] (0 : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun y : ℂ => y - x) (𝓝 (x : ℂ)) (𝓝 ((x : ℂ) - x)) := (continuous_id.sub continuous_const).tendsto _
        rw [sub_self] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with y hy
        show 0 < (y - (x : ℂ)).im
        rw [Complex.sub_im, Complex.ofReal_im, sub_zero]; exact hy
    have h5 := (h3.comp h4).add_const (if second then p.d else 0)
    rw [hval]
    refine (h5.congr fun y => ?_).trans_eq ?_
    · show Rai.turned p I g (sideMap D X t x (y - x)) - chi p.q * (a (Fi X t (x + (y - x))) - N29_8Fin.al X t (x + (y - x))) + _ = _
      unfold sideMap
      rw [add_sub_cancel]
      show g (place I D (Fi X t y)) - _ - _ - _ + _ = g (place I D (Fi X t y)) + Rdg.add p I second D a (Fi X t y) + _
      unfold Rdg.add
      simp only
      ring
    · unfold Rai.level; rw [sub_add_cancel]
  · -- on the old wall
    obtain ⟨x₁, h1, h2, -⟩ := Fi_out hv he
    have h3 : x₁ = x' := Complex.ofReal_injective (h2.symm.trans hx)
    rw [h3] at h1
    obtain ⟨ρ, hρ, hdis⟩ := N29_4Fin.free hv h1
    have h4 : ∀ᶠ z in 𝓝[H] (x' : ℂ), place I D z ∈ points (offTwo I A C) := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds _ hρ)] with z hz hz'
      exact Z.inside _ (by rw [ext_eq hv]; exact ⟨hz, fun h => disjoint_left.1 hdis hz' h⟩)
    refine (hfree x' hF h4).comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · rw [← hx]; exact Fi_lim hv t x
    · filter_upwards [self_mem_nhdsWithin] with y hy using hFm hy

/-- What the parts give for one field `h`. -/
structure Good (p : PairParameters) (I : AnnularCut) (second : Bool) (n i : ℕ) (E : ℕ → Set (Curve × Curve)) (M : ℕ → Fld I.window → Fld I.window)
    (h : Fld I.window) : Prop where
  land : line p I second h ∈ Law.lands I second
  move : ∀ k, (line p I second h, stopAt p I second n i h) ∈ E k → line p I second h ∈ Law.lands I second →
    Reach p I second n h (mover p I second n h) → ∀ (e : Side) (r : ℝ) (f : ℂ → ℂ) (T : ℂ → ℂ → ℝ) (a : ℂ → ℝ),
      Shore (mover p I second n h) (clearTwo I (line p I second h) (stopAt p I second n i h)) e (stopPlace p I second n i h) r f →
      Fit I (mover p I second n h) e r f T a →
        Tendsto (fun w => Rai.turned p I (hvalue (M k h)) (f w) - chi p.q * a w) (𝓝[H] (0 : ℂ)) (𝓝 (Rai.level p second e))
  grow : ∀ k, (line p I second h, stopAt p I second n i h) ∈ E k → line p I second h ∈ Law.lands I second →
    Harmonic (points (offTwo I (line p I second h) (stopAt p I second n i h))) (hvalue (M k h)) ∧
      N26_2.logBound (rest p I (hvalue (M k h))) (points (ringOf I (offTwo I (line p I second h) (stopAt p I second n i h))))
        (points (ringOf I (offTwo I (line p I second h) (stopAt p I second n i h))))ᶜ
  turn : Reach p I second n h (mover p I second n h) → ∀ D, D ∈ complete I (line p I second h) second ∨ IsLast I (line p I second h) second D →
    stopAt p I second n i h ∈ Live I D n i → ∀ (T : ℂ → ℂ → ℝ) (a : ℂ → ℝ), Fits I (line p I second h) second D T a →
      N79_1Rul.Walls I (line p I second h) second D a → ∀ (X : HalfPath) (t : ℝ≥0), X.valid → Function.Injective X.η →
        onward D (stopAt p I second n i h) = (runTo X t).map D.chart → ∀ S, PathSec X t S →
          ∀ σ, Placed (mover p I second n h) D X t (stopPlace p I second n i h) σ → ∀ s ∈ Ioo 0 t, ∀ u ∈ Ioo 0 t, s < u →
            logSecants univ (I.extendedLine (mover p I second n h)).pos (σ s) (σ u) = T (X.η s) (X.η u) + S s u
  inside : Reach p I second n h (mover p I second n h) → ∀ D, D ∈ complete I (line p I second h) second ∨ IsLast I (line p I second h) second D →
    stopAt p I second n i h ∈ Live I D n i → ∀ (X : HalfPath) (t : ℝ≥0), X.valid → Function.Injective X.η →
      onward D (stopAt p I second n i h) = (runTo X t).map D.chart →
        0 < t ∧ (∃ σ, Placed (mover p I second n h) D X t (stopPlace p I second n i h) σ) ∧
          ∀ z ∈ X.exterior t, place I D z ∈ points (offTwo I (line p I second h) (stopAt p I second n i h))

theorem live_reach {n i : ℕ} {h : Fld I.window} {D : Chamber} (hl : stopAt p I second n i h ∈ Live I D n i) :
    Reach p I second n h (mover p I second n h) := by
  by_cases H : ∃ L, Reach p I second n h L
  · exact mover_reach H
  · unfold stopAt mover at hl
    rw [dite_eq_right H] at hl
    exact absurd hl (none_of_const _ _)

/-- **`ValueStep` from its parts.** -/
theorem valueStep_of (hM : MoveLevel) (hF : FreeWall) (hH : HeldTurn) (hD : DiskTurn) (hIn : InsideTwo) (hO : PathOrder) (hPT : PathTurn) :
    ValueStep := by
  intro p hp hL I hI hs hm second n i hn E M hE hPM K hK
  have hP := gaussStep p I hp hI
  have hfin : IsFiniteMeasure (onHeld p I second) := by unfold onHeld; infer_instance
  have hNe : Nonempty (Fld I.window) := ⟨0⟩
  have hrec : AEMeasurable (I.experiment p) (I.gaussian p) := (hL I hI hs).1.1
  have hlands : ∀ᵐ h ∂onHeld p I second, line p I second h ∈ Law.lands I second :=
    ae_restrict_mem₀ (((measurable_held second).comp_aemeasurable hrec).nullMeasurableSet_preimage (IGBlueprint.Lib.N79_1Rul.Loc.measurableSet_lands hI second))
  have toHeld : ∀ {T : Fld I.window → Prop}, (∀ᵐ h ∂I.gaussian p, T h) → ∀ᵐ h ∂onHeld p I second, T h := fun h => ae_restrict_of_ae h
  have hall : ∀ᵐ h ∂onHeld p I second, Good p I second n i E M h := by
    filter_upwards [hlands, toHeld (ae_all_iff.2 fun k => hM p hp hL I hI hs hm second n i hn (E k) (M k) (hE k) (hPM k)),
      toHeld (ae_all_iff.2 fun k => growTwo p hp hL I hI hs hm second n i (E k) (M k) (hPM k)), hD p hp hL I hI hs hm second n i hn,
      hIn p hp hL I hI hs hm second n i hn] with h a1 a2 a3 a4 a5
    exact ⟨a1, a2, a3, a4, a5⟩
  have hall' : ∀ᵐ A ∂(onHeld p I second).map (fun h => held second (I.experiment p h)), ∀ᵐ h ∂K A,
      line p I second h = A ∧ Good p I second n i E M h :=
    push (T := fun A => ∀ᵐ h ∂K A, line p I second h = A ∧ Good p I second n i E M h) hK.1
      (N8_1Fin.given_ae hK (p := fun z : Curve × Fld I.window => line p I second z.2 = z.1 ∧ Good p I second n i E M z.2)
        (hall.mono fun h a => ⟨rfl, a⟩))
  filter_upwards [hall', hH p hp hL I hI hs hm second K hK,
    ae_all_iff.2 fun k => hF p hp hL I hI hs hm second n i hn (E k) (M k) (hE k) (hPM k) K hK] with A a1 a2 a3 D hDA a w ha hrw hlw
  obtain ⟨⟨T, hT⟩, hW⟩ := a2 D hDA a w ha hrw hlw
  have hDd : D ∈ I.disks A second := hDA.elim (fun h => h.1) fun h => h.1
  have hDm : D.marked := hDd.2.1
  refine ⟨stopVal D, ?_⟩
  filter_upwards [a1, ae_all_iff.2 fun k => a3 k D hDA a w ha hrw hlw] with h b1 b2 hl X t hX hi e
  obtain ⟨rfl, G⟩ := b1
  have hR := live_reach hl
  obtain ⟨ht, ⟨σ, hσ⟩, hin⟩ := G.inside hR D hDA hl X t hX hi e
  obtain ⟨d, hd⟩ := ((n29_3 X hX).2.2.2.2.2.2.2 hi).2
  have hval : ∀ d : ℝ≥0 → ℝ, X.driven d → stopVal D (stopAt p I second n i h) = d t := fun d hd =>
    stopVal_eq hO hDm (fun X t hX hi e => (G.inside hR D hDA hl X t hX hi e).1) hX hi hd e
  refine ⟨by rw [hval d hd]; exact driven_mem hX hi hd t, hval, fun k hk => ?_⟩
  rw [hval d hd]
  obtain ⟨g1, g2⟩ := G.grow k hk G.land
  obtain ⟨F, hFr⟩ := b2 k hk
  have Z : Site I (line p I second h) (mover p I second n h) (stopAt p I second n i h) D X t (stopPlace p I second n i h) d σ :=
    ⟨hDm, hW.2.1, (disk_map hDd).2, (disk_map hDd).1, hX, hi, hd, ht, hR.1.1,
      fun s hs' => (N79_1Gwg.run_left hI.2.2.2.1 hR.1.2.2.2.1 hs').2, (first_mem _ _).2, hσ, hin⟩
  exact site_value hO hPT Z hI hDd ha hT hW hrw.1.1 g1 g2 (fun S hS => G.turn hR D hDA hl T a hT hW X t hX hi e S hS σ hσ)
    (G.move k hk G.land hR) hFr

end IGBlueprint.Lib.N79_1RulPstVal

import IGBlueprint.Lib.N72_7FinFplInv
import IGBlueprint.Lib.N72_7FinFtuStp
import IGBlueprint.Lib.N42_1FinInit

/-!
# Node 72.7, `LiftStep`: from fixed words to the states of the two programs

`Fl`: all almost sure facts on the two strands. `ae_fl`: fixed words, with the field of the new strand given. `core`: the states of the two programs, conditionally
on the log of the new one: there the words and the numbers `e`, `κ` are fixed. `liftStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_7Fin.Fpl

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin IGBlueprint.Lib.N72_7Fin.Fot.Tu

variable {k e κ θ m : ℝ} {w w' : Word}

/-- The facts on the two strands. -/
def Fl (e κ : ℝ) (v v' : Word) (a a' : Stage) : Prop :=
  (v.ordered ∧ N40_1Fin.Ok v a ∧ Fn v a) ∧ (v'.ordered ∧ N40_1Fin.Ok v' a' ∧ Fn v' a') ∧ a' ∈ N4_6Gen.Gen ∧ SubT e κ a a'

theorem null_fl {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] (P : Measure Ω) [SFinite P] {V V' : Ω → Word} {X X' : Ω → Stage} {E K : Ω → ℝ}
    (hV : Measurable V) (hV' : Measurable V') (hX : Measurable X) (hX' : Measurable X') (hE : Measurable E) (hK : Measurable K) :
    NullMeasurableSet {ω | Fl (E ω) (K ω) (V ω) (V' ω) (X ω) (X' ω)} P :=
  (null_fn P hV hX).inter ((null_fn P hV' hX').inter (null_subT P hX hX' hE hK))

/-- Fixed words, with the field of the new strand given. -/
theorem ae_fl (hk : flowing k) (he : 0 < e) (hκ : 0 < κ) (hw : w.ready) (hw' : w'.ready) (h : Hr k e κ w w') :
    ∀ᵐ g' ∂w'.field k, ∀ g, tf e κ k g = g' → Fl e κ w w' (sampleStage (k, w, g)) (sampleStage (k, w', g')) := by
  have hm := measurable_tf (k := k) he hκ
  have hi := measurable_ti (k := k) he hκ
  have hl := tf_law hk.1 he hκ hw.1 hw'.1 h
  have hl' : (w'.field k).map (ti e k hκ) = w.field k := by
    rw [← hl, Measure.map_map hi hm, show ti e k hκ ∘ tf e κ k = id from funext (ti_tf he hκ), Measure.map_id]
  have h4 := ae_fn hk hw'
  rw [← hl] at h4
  have h1 : ∀ᵐ g ∂w.field k, Fl e κ w w' (sampleStage (k, w, g)) (sampleStage (k, w', tf e κ k g)) := by
    filter_upwards [ae_sub hk he hκ hw hw' h, ae_fn hk hw, ae_of_ae_map hm.aemeasurable h4] with g g1 g2 g3
    exact ⟨g2, g3, gen_of_ok g3.2.1, (subT_iff g2.2.2.reg.gen).2 g1⟩
  rw [← hl'] at h1
  filter_upwards [ae_of_ae_map hi.aemeasurable h1] with g' h2 g hg
  rw [← hg, ti_tf he hκ] at h2
  rw [← hg]; exact h2

/-! ### The words of a turn -/

theorem hr_turn {c c' : SwitchState} (hk : 0 < k) (h : Lnk k θ m c c' e κ) (φ : ℝ) : Hr k e κ (c.turn k φ) (c'.turn k φ) := by
  obtain ⟨E, hE, h1⟩ := h.word
  have he := h.pe
  have hκ := h.pk
  refine ⟨E ∪ {0, -e / κ}, hE.union (by simp), fun x hx => ?_⟩
  have hx0 : x ≠ 0 := fun h => hx (Or.inr (Or.inl h))
  have hx1 : e + κ * x ≠ 0 := fun h => hx (Or.inr (Or.inr (by rw [mem_singleton_iff, eq_div_iff hκ.ne']; linarith)))
  have hm : mr e κ x ≠ 0 := div_ne_zero (mul_ne_zero he.ne' (mul_ne_zero hκ.ne' hx0)) hx1
  rw [turn_eq, turn_eq, turnW_heights hk _ _ hx0, turnW_heights hk _ _ hm, h1 x fun h => hx (Or.inl h), h.last]
  ring

theorem far_turn {c c' : SwitchState} (hk : 0 < k) (h : Lnk k θ m c c' e κ) :
    ∃ E : Set ℝ, E.Finite ∧ ∀ y ∉ E, e < y → (c.turn k θ).heights k y = lam k * (k - 3) := by
  obtain ⟨E, hE, h1⟩ := h.far
  refine ⟨E, hE, fun y hy hey => ?_⟩
  rw [turn_eq, turnW_heights hk _ _ (h.pe.trans hey).ne', h1 y hy hey]; ring

/-! ### The random states -/

/-- The strand of a turn, also for a state that is done. -/
def sg (k φ : ℝ) (c : Outward) : Stage := sampleStage (k, c.state.turn k φ, shift (gfld c) (φ * chi k))

theorem sg_eq {c : Outward} (h : c.state.done = false) (φ : ℝ) : sg k φ c = c.state.strand k φ := by
  unfold sg; rw [gfld_live h]; rfl

variable {P : Measure HField} {C C' : HField → Outward} {b b' : Steps} {U V : BoundaryPlan} {n : ℕ} {L : WordLog → WordLog} {p : WordLog → ℝ × ℝ} {W : WordLog → Word × ℝ}

theorem aem_sg (h : MO C P) (i : BoundaryTurn) : AEMeasurable (fun ω => sg k i.θ (C ω)) P :=
  sampler.1.comp_aemeasurable (aemeasurable_const.prodMk ((aem_turn h i).prodMk ((measurable_shift (i.θ * chi k)).comp_aemeasurable h.fld)))

theorem null_safe [StandardBorelSpace HField] [IsFiniteMeasure P] (h : MO C P) : NullMeasurableSet {ω | Safe m (C ω)} P := by
  have h1 : NullMeasurableSet {ω | (C ω).state.done = false} P := h.done.nullMeasurableSet_preimage (measurableSet_singleton false)
  have h2 : NullMeasurableSet {ω | ∀ t : ℝ≥0, realPt (m + t) ∉ (h.past.mk _ ω).trace} P := by
    refine null_forall P (p := fun ω t => realPt (m + t) ∉ (h.past.mk _ ω).trace) ?_
    have h3 : Measurable fun q : HField × ℝ≥0 => (realPt (m + q.2), h.past.mk _ q.1) :=
      (OnePoint.continuous_coe.measurable.comp (Complex.measurable_ofReal.comp ((measurable_coe_nnreal_real.comp measurable_snd).const_add m))).prodMk
        (h.past.measurable_mk.comp measurable_fst)
    exact (h3 N61_2Fin.measurable_mem_trace).compl
  refine h1.inter (h2.congr ?_)
  filter_upwards [h.past.ae_eq_mk] with ω h3
  refine propext ⟨fun h4 y hy h5 => ?_, fun h4 t h5 => ?_⟩
  · refine h4 (y - m).toNNReal ?_
    rw [Real.coe_toNNReal _ (sub_nonneg.2 hy), add_sub_cancel, ← h3]; exact h5
  · rw [← h3] at h5
    exact h4 _ (le_add_of_nonneg_right t.2) h5

/-- The event of `core` is null-measurable. -/
theorem null_core [StandardBorelSpace HField] [IsFiniteMeasure P] (h : MO C P) (h' : MO C' P) (hp : Measurable p) (i : BoundaryTurn) :
    NullMeasurableSet {ω | Safe m (C ω) → ((C' ω).state.turn k i.θ).ready →
      Fl (p (C ω).log).1 (p (C ω).log).2 ((C ω).state.turn k i.θ) ((C' ω).state.turn k i.θ) (sg k i.θ (C ω)) (sg k i.θ (C' ω))} P := by
  have a1 := aem_turn (k := k) h i
  have a2 := aem_turn (k := k) h' i
  have a3 := aem_sg (k := k) h i
  have a4 := aem_sg (k := k) h' i
  have a5 := hp.comp_aemeasurable h.log
  have h1 : NullMeasurableSet {ω | ((C' ω).state.turn k i.θ).ready} P := by
    refine ((measurableSet_ready a2.measurable_mk).nullMeasurableSet (μ := P)).congr ?_
    filter_upwards [a2.ae_eq_mk] with ω h2
    show (_ : Prop) = _
    rw [h2]
  have h3 : NullMeasurableSet {ω | Fl (p (C ω).log).1 (p (C ω).log).2 ((C ω).state.turn k i.θ) ((C' ω).state.turn k i.θ) (sg k i.θ (C ω)) (sg k i.θ (C' ω))} P := by
    refine (null_fl P a1.measurable_mk a2.measurable_mk a3.measurable_mk a4.measurable_mk (measurable_fst.comp a5.measurable_mk)
      (measurable_snd.comp a5.measurable_mk)).congr ?_
    filter_upwards [a1.ae_eq_mk, a2.ae_eq_mk, a3.ae_eq_mk, a4.ae_eq_mk, a5.ae_eq_mk] with ω b1 b2 b3 b4 b5
    show (_ : Prop) = _
    have b5 : p (C ω).log = _ := b5
    rw [b1, b2, b3, b4, b5]; rfl
  exact ((null_safe h).compl.union (h1.compl.union h3)).congr (Eventually.of_forall fun ω => propext (by
    show (¬ _ ∨ (¬ _ ∨ _)) ↔ (_ → _ → _)
    rw [← imp_iff_not_or, ← imp_iff_not_or]; rfl))

/-- **The strands of the random states.** -/
theorem core [StandardBorelSpace HField] [IsProbabilityMeasure P] (hk : flowing k) {Γ : Type} [MeasurableSpace Γ] [StandardBorelSpace Γ] {d : HField → Γ} {Φ : Γ → Skel}
    {γ : WordLog → Γ} (h' : Inv P k b' V C' n d Φ γ) (h : MO C P) (hst : ∀ᵐ ω ∂P, St k b U (C ω)) (hp : Measurable p)
    (hsim : ∀ᵐ ω ∂P, Safe m (C ω) → Sim k θ m L p W (C ω) (C' ω)) (i : BoundaryTurn) :
    ∀ᵐ ω ∂P, Safe m (C ω) → ((C' ω).state.turn k i.θ).ready →
      Fl (p (C ω).log).1 (p (C ω).log).2 ((C ω).state.turn k i.θ) ((C' ω).state.turn k i.θ) (sg k i.θ (C ω)) (sg k i.θ (C' ω)) := by
  have hst' : ∀ᵐ ω ∂P, St k b' V (C' ω) := by
    filter_upwards [h'.same, h'.sst] with ω a1 a2
    exact a1.symm.st (a2.st' ω)
  refine CondKernelAe.ae_of_ae_ae_condExpKernel (m := observed d) (null_core h h'.mo hp i).compl ?_
  filter_upwards [h'.fibers, CondKernelAe.ae_ae_condExpKernel (m := observed d) hsim, CondKernelAe.ae_ae_condExpKernel (m := observed d) hst,
    CondKernelAe.ae_ae_condExpKernel (m := observed d) hst'] with ω₀ ⟨_, a2, a3⟩ a4 a5 a6
  by_cases hvac : ∀ᵐ ω ∂fib P d ω₀, ¬ (Safe m (C ω) ∧ ((C' ω).state.turn k i.θ).ready)
  · filter_upwards [hvac] with ω h1 h2 h3
    exact absurd ⟨h2, h3⟩ h1
  have hfr : ∃ᶠ ω in ae (fib P d ω₀), Safe m (C ω) ∧ ((C' ω).state.turn k i.θ).ready := fun h => hvac h
  obtain ⟨ω₁, ⟨s1, s2⟩, b2, b4, b5, b6⟩ := (hfr.and_eventually (a2.and (a4.and (a5.and a6)))).exists
  have hs := b4 s1
  set S := Φ (d ω₀) with hS
  have hl := hs.lnk
  have hd : S.done = false := b2.done.symm.trans hl.live'
  have hrun := (turn_ready b5 b6 hl i.θ).2 ⟨hl.live', s2⟩
  have hv' : (C' ω₁).state.turn k i.θ = S.turn k i := by rw [turn_eq, b2.w, b2.l]; rfl
  have hfix := ae_fl hk hl.pe hl.pk hrun.2 s2 (hr_turn hk.1 hl i.θ)
  rw [hv'] at hfix s2
  have hlaw : (fib P d ω₀).map (S.src k i) = (S.turn k i).field k := by
    have h1 := congrArg (Measure.map Prod.snd) (strand_law hk a3 hd s2)
    rw [N37_3.coupled_snd hk.1 s2.1, Measure.map_map measurable_snd ((a3.sst.meas_strand hd i).prodMk (a3.sst.meas_src hd i))] at h1
    exact h1
  rw [← hlaw] at hfix
  filter_upwards [ae_of_ae_map (a3.sst.meas_src hd i).aemeasurable hfix, a2, a4] with ω c1 c2 c4 c5 c6
  have hs2 := c4 c5
  have hl2 := hs2.lnk
  have elog : (C ω).log = (C ω₁).log := by rw [← hs2.log, ← hs.log, c2.log, b2.log]; rfl
  have eW : ((C ω).state.w, (C ω).state.last) = ((C ω₁).state.w, (C ω₁).state.last) := by rw [← hs2.wrd, ← hs.wrd, elog]
  have eturn : (C ω).state.turn k i.θ = (C ω₁).state.turn k i.θ := by
    have e1 : (C ω).state.w = (C ω₁).state.w := congrArg Prod.fst eW
    have e2 : (C ω).state.last = (C ω₁).state.last := congrArg Prod.snd eW
    rw [turn_eq, turn_eq, e1, e2]
  have eturn' : (C' ω).state.turn k i.θ = S.turn k i := by rw [turn_eq, c2.w, c2.l]; rfl
  have efld : (C' ω).state.h = S.fld ω := c2.h hl2.live'
  have c3 := c1 (shift (C ω).state.h (i.θ * chi k)) (by
    rw [tf_shift hl.pe hl.pk, ← elog, ← hl2.field, efld]; rfl)
  unfold sg
  rw [gfld_live hl2.live, gfld_live hl2.live', eturn, eturn', elog, efld]
  exact c3

theorem mo_comp {Q : Measure HField} {c : HField → Outward} {R : HField → HField} (hR : Measurable R) (hQ : P.map R = Q) (h : MO c Q) : MO (fun ω => c (R ω)) P := by
  subst hQ
  exact ⟨h.log.comp_measurable hR, h.idx.comp_measurable hR, h.last.comp_measurable hR, h.done.comp_measurable hR, h.w.comp_measurable hR,
    h.past.comp_measurable hR, fun q hq => (h.chart q hq).comp_measurable hR, h.fld.comp_measurable hR⟩

/-- **`LiftStep`.** -/
theorem liftStep : LiftStep := by
  intro _ k θ m s b b' u v hk hb hb' hm _ hlaw hu ha hv hav _ n L p W _ hp _ hsim
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have := prob_law hk hb
  have := prob_law hk hb'
  have hT := N33_1FinBd.measurable_targetField (K := k) hm.ne'
  have hR := N33_1FinBd.measurable_targetField (K := k) (neg_ne_zero.2 hm.ne')
  have hRT : ∀ h : HField, targetField k (-m) (targetField k m h) = h := target_neg hm
  have hlaw' : b'.law.map (targetField k (-m)) = b.law := by
    rw [← hlaw, Measure.map_map hR hT, show targetField k (-m) ∘ targetField k m = id from funext hRT, Measure.map_id]
  have hTR : ∀ᵐ ω ∂b'.law, targetField k m (targetField k (-m) ω) = ω := by
    rw [← hlaw]
    refine (ae_map_iff hT.aemeasurable (measurableSet_eq_fun (hT.comp hR) measurable_id)).2 (Eventually.of_forall fun h => ?_)
    show targetField k m (targetField k (-m) (targetField k m h)) = targetField k m h
    rw [hRT]
  obtain ⟨Γ₁, _, _, d₁, Φ₁, γ₁, h1⟩ := inv_all hk hb hu ha n
  obtain ⟨Γ, _, _, d, Φ, γ, h'⟩ := inv_all hk hb' hv hav n
  have hst : ∀ᵐ h ∂b.law, St k b (Fot.up u θ s) (Outward.atStage k b (Fot.up u θ s) h n) := by
    filter_upwards [h1.same, h1.sst] with ω a1 a2
    exact a1.symm.st (a2.st' ω)
  have hst' : ∀ᵐ h ∂b'.law, St k b' (Fot.up v θ s) (Outward.atStage k b' (Fot.up v θ s) h n) := by
    filter_upwards [h'.same, h'.sst] with ω a1 a2
    exact a1.symm.st (a2.st' ω)
  have hall : ∀ i : {i // i ∈ Fot.up u θ s}, ∀ᵐ h ∂b.law, _ := fun i => by
    have h2 := core (C := fun ω => Outward.atStage k b (Fot.up u θ s) (targetField k (-m) ω) n) (b := b) (U := Fot.up u θ s) (m := m) (θ := θ) (L := L) (W := W)
      hk h' (mo_comp hR hlaw' h1.mo) (ae_of_ae_map hR.aemeasurable (by rw [hlaw']; exact hst)) hp (by
        filter_upwards [ae_of_ae_map hR.aemeasurable (by rw [hlaw']; exact hsim), hTR] with ω c1 c2 c3
        have c4 := c1 c3
        rwa [c2] at c4) i.1
    rw [← hlaw] at h2
    exact ae_of_ae_map hT.aemeasurable h2
  have : Countable {i // i ∈ Fot.up u θ s} := (List.finite_toSet (Fot.up u θ s)).to_subtype.to_countable
  have hst2 := ae_of_ae_map hT.aemeasurable (by rw [hlaw]; exact hst')
  filter_upwards [ae_all_iff.2 hall, hst, hst2, hsim] with h g1 g2 g3 g4
  intro c c' hs i hi hr
  have hsm := g4 hs
  have hl := hsm.lnk
  have hr' := (turn_ready g2 g3 hl i.θ).1 hr
  have g5 := g1 ⟨i, List.mem_of_getElem? hi⟩
  simp only [hRT] at g5
  obtain ⟨⟨o1, _, f1⟩, ⟨o2, _, f2⟩, -, sb⟩ := g5 hs hr'.2
  rw [sg_eq hl.live] at f1 sb
  rw [sg_eq hl.live'] at f2 sb
  have sb' := (subT_iff f1.reg.gen).1 sb
  refine ⟨cmp_of hk.1 hl.pe hl.pk o1 o2 (hr_turn hk.1 hl i.θ) f1 f2 sb', fun h0 => ?_⟩
  exact lst_of hk hl.pe hl.pk o1 o2 (hr_turn hk.1 hl i.θ) f1 f2 sb' (by rw [h0]; exact far_turn hk.1 hl)

end IGBlueprint.Lib.N72_7Fin.Fpl

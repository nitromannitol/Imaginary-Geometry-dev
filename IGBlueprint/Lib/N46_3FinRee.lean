import IGBlueprint.Lib.N46_3FinRed
import IGBlueprint.Lib.N34_5FinReaR

/-!
# Node 46.3: the earlier records, the marks and the record of the chain are read from the record of a visit
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N46_3Fin

open scoped IGBlueprint.Lib.N46_2Fin

open IGBlueprint IGBlueprint.Lib.N2_3
open IGBlueprint.Lib.N46_2Fin (Sight out outer Rec pinned)
open IGBlueprint.Lib.N34_5Fin (rec_ac rec_map rec_congr)
open IGBlueprint.Lib.N34_5Fin.Rea (rec_comp)
open IGBlueprint.Lib.N30_4Fin (Recovers.trans Recovers.pair)

variable {K : ℝ} {p : Seed} {z : ℕ → ℂ} {i j : ℕ}

/-- The word at a visit. -/
def wrd (K : ℝ) (p : Seed) (z : ℕ → ℂ) (j : ℕ) (g : WPField p.r) : CircleWord :=
  (chn K p g).word (p.exteriorSeed K) (tm K p z j g) (pin K p z j g)

/-- The two numbers of the word. -/
def two (K : ℝ) (p : Seed) (z : ℕ → ℂ) (j : ℕ) (g : WPField p.r) : ℝ × ℝ :=
  ((chn K p g).w (tm K p z j g) + pin K p z j g * fullTurn, (chn K p g).v (tm K p z j g) + pin K p z j g * fullTurn)

theorem wrd_two (g : WPField p.r) : wrd K p z j g = CircleWord.reciprocal (two K p z j g).1 (two K p z j g).2 (p.exteriorSeed K).ρ := rfl

theorem two_mk (g : WPField p.r) : two K p z j g = (Env.mk3 K p z j g (tm K p z j g)).2 := by
  unfold two Env.mk3; rw [min_self]

namespace Env

variable (E : Env K p z)
include E

theorem read_mk (i j : ℕ) : Recovers (nu K p z i j) (rcd K p z i) (mk3 K p z j) := by
  obtain ⟨G, m, h⟩ := E.mk3_joint j
  refine E.readF (a := id) (b := id) measurable_id measurable_id (fun _ => rfl) m ((nu_le i j).2.ae_le h) ?_
  intro g g' a1 a2 a3 a4 T ho t
  have e1 := (T.past a1.geo a2.geo).2 a3.act a4
  obtain ⟨-, h2, -, h4⟩ := T.early E.hr a1.geo a2.geo ho a3.act a4 a3.site
  have h5 := h4 (min (tm K p z j g) t) (min_le_left _ _)
  refine Prod.ext (OnePoint.coe_injective (h2 t)).symm ?_
  show (_, _) = (_, _)
  rw [e1]
  exact Prod.ext h5.1.symm h5.2.symm

theorem read_U (i j : ℕ) : Recovers (nu K p z i j) (rcd K p z i) fun g t => (chn K p g).U (min (tm K p z j g) t) := by
  obtain ⟨G, m, h⟩ := E.U_joint j
  refine E.readF measurable_wcode measurable_wdec wdec_wcode m ((nu_le i j).2.ae_le h) ?_
  intro g g' a1 a2 a3 a4 T ho t
  rw [(T.past a1.geo a2.geo).2 a3.act a4]
  exact (T.U _ ((min_le_left _ _).trans a4)).symm

theorem two_aem (j : ℕ) : AEMeasurable (two K p z j) ((sight K p z).law j) := by
  obtain ⟨G, m, h⟩ := E.mk3_joint j
  have ht := E.tm_aem j
  refine ((measurable_snd.comp m).comp_aemeasurable (aemeasurable_id.prodMk ht)).congr (h.mono fun g h1 => ?_)
  rw [two_mk, h1]; rfl

theorem read_two (i j : ℕ) : Recovers (nu K p z i j) (rcd K p z i) (two K p z j) := by
  refine E.read1 (a := id) (b := id) measurable_id measurable_id (fun _ => rfl) ((E.two_aem j).mono_ac (nu_le i j).2) ?_
  intro g g' a1 a2 a3 a4 T ho
  have e1 := (T.past a1.geo a2.geo).2 a3.act a4
  obtain ⟨-, -, -, h4⟩ := T.early E.hr a1.geo a2.geo ho a3.act a4 a3.site
  have h5 := h4 _ le_rfl
  unfold two
  rw [e1]
  exact Prod.ext h5.1.symm h5.2.symm

theorem read_wrd (i j : ℕ) : Recovers (nu K p z i j) (rcd K p z i) (wrd K p z j) :=
  rec_comp (f := fun x : ℝ × ℝ => CircleWord.reciprocal x.1 x.2 (p.exteriorSeed K).ρ) (E.read_two i j) (N34_5Fin.Rea.meas_recip (p.exteriorSeed K).ρ)

theorem read_diff (i j : ℕ) : Recovers (nu K p z i j) (rcd K p z i) fun g => pin K p z j g - pin K p z i g := by
  refine E.read1 (a := id) (b := id) measurable_id measurable_id (fun _ => rfl)
    ((measurable_of_countable fun q : ℤ × ℤ => q.1 - q.2).comp_aemeasurable
      (((E.pin_aem j).mono_ac (nu_le i j).2).prodMk ((E.pin_aem i).mono_ac (nu_le i j).1))) ?_
  intro g g' a1 a2 a3 a4 T ho
  exact (T.early E.hr a1.geo a2.geo ho a3.act a4 a3.site).1.symm

/-- A label is visited before the visit to `j`. -/
def bef (K : ℝ) (p : Seed) (z : ℕ → ℂ) (j l : ℕ) (g : WPField p.r) : Bool := decide (g ∈ act K p z l ∧ tm K p z l g ≤ tm K p z j g)

omit E in
theorem kept_bef (l : ℕ) (g : WPField p.r) (h : tm K p z j g ≤ tm K p z i g) :
    kept K p z j g l = if bef K p z j l g then kept K p z i g l else none := by
  unfold kept bef
  by_cases h1 : g ∈ act K p z l ∧ tm K p z l g ≤ tm K p z j g
  · have h2 : g ∈ act K p z l ∧ tm K p z l g ≤ tm K p z i g := ⟨h1.1, h1.2.trans h⟩
    simp only [h1, h2, and_self, decide_true, ite_true]
  · simp only [h1, decide_false, Bool.false_eq_true, ite_false]

theorem read_bef (i j l : ℕ) : Recovers (nu K p z i j) (rcd K p z i) (bef K p z j l) := by
  have h0 : Measurable fun q : Rec => q.2.2.1 l := (measurable_pi_apply l).comp (measurable_fst.comp (measurable_snd.comp measurable_snd))
  have h1 : Measurable fun q : Rec => (if q.2.2.1 l = none then false else true : Bool) :=
    Measurable.ite (h0 N34_5Fin.meas_none) measurable_const measurable_const
  have h2 : AEMeasurable (bef K p z j l) (nu K p z i j) := by
    refine (h1.comp_aemeasurable ((E.rcd_aem j).mono_ac (nu_le i j).2)).congr (ae_of_all _ fun g => ?_)
    show (if kept K p z j g l = none then false else true) = _
    unfold kept bef
    by_cases h : g ∈ act K p z l ∧ tm K p z l g ≤ tm K p z j g
    · rw [ite_eq_left h, ite_eq_right (Option.some_ne_none _), decide_eq_true h]
    · rw [ite_eq_right h, ite_eq_left rfl, decide_eq_false h]
  refine E.read1 (a := id) (b := id) measurable_id measurable_id (fun _ => rfl) h2 ?_
  intro g g' a1 a2 a3 a4 T ho
  have e1 := (T.past a1.geo a2.geo).2 a3.act a4
  have h3 := T.past (j := l) a1.geo a2.geo
  refine decide_eq_decide.2 ⟨fun ⟨b1, b2⟩ => ?_, fun ⟨b1, b2⟩ => ?_⟩
  · have b3 := b2.trans a4
    exact ⟨(h3.1.1 ⟨b1, b3⟩).1, by rw [h3.2 b1 b3, e1]; exact b2⟩
  · have b3 : tm K p z l g' ≤ tm K p z i g' := by rw [T.time]; rw [e1] at b2; exact b2.trans a4
    obtain ⟨c1, c2⟩ := h3.1.2 ⟨b1, b3⟩
    exact ⟨c1, by rw [← h3.2 c1 c2, ← e1]; exact b2⟩

/-- **The record of an earlier visit.** -/
theorem read_rcd (i j : ℕ) : Recovers (nu K p z i j) (rcd K p z i) (rcd K p z j) := by
  have r1 : Recovers (nu K p z i j) (rcd K p z i) (tm K p z j) := by
    refine E.read1 (a := id) (b := id) measurable_id measurable_id (fun _ => rfl) ((E.tm_aem j).mono_ac (nu_le i j).2) ?_
    intro g g' a1 a2 a3 a4 T ho
    exact ((T.past a1.geo a2.geo).2 a3.act a4).symm
  have r2 : Recovers (nu K p z i j) (rcd K p z i) fun g => (rcd K p z j g).2.1 :=
    rec_comp (f := fun (y : ℝ → ℂ × ℝ × ℝ) t => pt (y t).1) (E.read_mk i j)
      (measurable_pi_iff.2 fun t => (OnePoint.continuous_coe.measurable).comp (measurable_fst.comp (measurable_pi_apply t)))
  have r3 : Recovers (nu K p z i j) (rcd K p z i) fun g => kept K p z j g := by
    have h0 := (E.rcd_aem i).mono_ac (nu_le i j).1
    choose hm f hf hfe using fun l => E.read_bef i j l
    refine ⟨h0, fun q l => if f l q then q.2.2.1 l else none, measurable_pi_iff.2 fun l => ?_, ?_⟩
    · have h1 : Measurable fun q : Rec => q.2.2.1 l := (measurable_pi_apply l).comp (measurable_fst.comp (measurable_snd.comp measurable_snd))
      exact Measurable.ite (hf l (measurableSet_singleton true)) h1 measurable_const
    · filter_upwards [ae_all_iff.2 hfe, E.at2 i j] with g h1 h2
      funext l
      rw [kept_bef l g h2.2.2, h1 l]; rfl
  have r4 : Recovers (nu K p z i j) (rcd K p z i) fun g => (rcd K p z j g).2.2.2 := by
    refine E.read1 measurable_pcode measurable_pdec pdec_pcode
      ((measurable_snd.comp (measurable_snd.comp measurable_snd)).comp_aemeasurable ((E.rcd_aem j).mono_ac (nu_le i j).2)) ?_
    intro g g' a1 a2 a3 a4 T ho
    exact (T.early E.hr a1.geo a2.geo ho a3.act a4 a3.site).2.2.1.symm
  exact Recovers.pair r1 (Recovers.pair r2 (Recovers.pair r3 r4))

/-- **The record of the chain at a visit.** -/
theorem read_record (i : ℕ) : Recovers ((sight K p z).law i) (rcd K p z i) fun g => (chn K p g).record (tm K p z i g) := by
  have r1 : Recovers ((sight K p z).law i) (rcd K p z i) (tm K p z i) := rec_map (E.rcd_aem i) measurable_fst
  have r2 := nu_self (K := K) (p := p) (z := z) i ▸ E.read_mk i i
  have r3 := nu_self (K := K) (p := p) (z := z) i ▸ E.read_U i i
  have r4 := nu_self (K := K) (p := p) (z := z) i ▸ E.read_two i i
  have r5 := Recovers.pair r1 (Recovers.pair r2 (Recovers.pair r3 r4))
  have mf := N22_1Fin.measurable_fracTurn
  let F : ℝ × (ℝ → ℂ × ℝ × ℝ) × (ℝ → Window) × ℝ × ℝ → (ℝ → ℂ) × (ℝ → ℝ) × (ℝ → Window) × (ℝ → ℝ) × (ℝ → ℝ) := fun y =>
    (fun t => Complex.exp (y.2.1 t).1, fun t => min y.1 t, y.2.2.1, fun t => (y.2.1 t).2.1 - (y.2.2.2.1 - fracTurn y.2.2.2.1),
      fun t => (y.2.1 t).2.2 - (y.2.2.2.1 - fracTurn y.2.2.2.1))
  have hF : Measurable F := by
    have h1 : ∀ t, Measurable fun y : ℝ × (ℝ → ℂ × ℝ × ℝ) × (ℝ → Window) × ℝ × ℝ => y.2.1 t := fun t =>
      (measurable_pi_apply t).comp (measurable_fst.comp measurable_snd)
    have h2 : Measurable fun y : ℝ × (ℝ → ℂ × ℝ × ℝ) × (ℝ → Window) × ℝ × ℝ => y.2.2.2.1 := by fun_prop
    have h3 := h2.sub (mf.comp h2)
    refine (measurable_pi_iff.2 fun t => Complex.measurable_exp.comp (measurable_fst.comp (h1 t))).prodMk
      ((measurable_pi_iff.2 fun t => measurable_fst.min measurable_const).prodMk ((by fun_prop : Measurable fun y : ℝ × (ℝ → ℂ × ℝ × ℝ) × (ℝ → Window) × ℝ × ℝ => y.2.2.1).prodMk
      ((measurable_pi_iff.2 fun t => (measurable_fst.comp (measurable_snd.comp (h1 t))).sub h3).prodMk
        (measurable_pi_iff.2 fun t => (measurable_snd.comp (measurable_snd.comp (h1 t))).sub h3))))
  refine rec_congr (rec_comp r5 hF) (ae_of_all _ fun _ => rfl) ((E.at_ae i).mono fun g h => ?_)
  have e0 : fracTurn (two K p z i g).1 = fracTurn ((chn K p g).w (tm K p z i g)) := N34_5Fin.Rea.frac_turn _ _
  refine Prod.ext (funext fun t => ?_) (Prod.ext rfl (Prod.ext rfl (Prod.ext (funext fun t => ?_) (funext fun t => ?_))))
  · show Complex.exp (deck _ _) = eta K p g (min (tm K p z i g) t)
    rw [deck_exp, h.geo.eta_exp, min_comm]
  · show _ + _ - ((two K p z i g).1 - fracTurn (two K p z i g).1) = (chn K p g).w (min (tm K p z i g) t) -
      ((chn K p g).w (tm K p z i g) - fracTurn ((chn K p g).w (tm K p z i g)))
    rw [e0]; unfold two; ring
  · show _ + _ - ((two K p z i g).1 - fracTurn (two K p z i g).1) = (chn K p g).v (min (tm K p z i g) t) -
      ((chn K p g).w (tm K p z i g) - fracTurn ((chn K p g).w (tm K p z i g)))
    rw [e0]; unfold two; ring

end Env

end IGBlueprint.Lib.N46_3Fin

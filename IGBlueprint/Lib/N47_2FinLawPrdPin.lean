import IGBlueprint.Lib.N47_2FinLawPrdMea
import IGBlueprint.Lib.N47_2FinLawUnq

/-!
# Node 47.2, step `LawStep`: the pins of the codes form a Borel set

`meas_f`, `meas_tn`, `meas_th`, `meas_rn`: the parts of a random code at random points. `meas_pin`: the relation `Pin` is Borel.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology TopologicalSpace
open scoped Real

namespace IGBlueprint.Lib.N47_2FinLaw

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N47_2Fin

variable {Ω : Type} [MeasurableSpace Ω] {C : Ω → Cod} {W : Ω → Curve}

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

instance : LocallyCompactSpace Ch := isClosed_closure.locallyCompactSpace
instance : LocallyCompactSpace Ic := (isLocallyClosed_Ico (a := (0 : ℝ)) (b := 1)).locallyCompactSpace
instance : LocallyCompactSpace Dm := (isOpen_ne_fun (f := fun q : Ch × Ch => q.1) (g := fun q => q.2) continuous_fst continuous_snd).locallyCompactSpace

theorem meas_v (hC : Measurable C) : Measurable fun ω => (C ω).v := hC.snd.snd.fst

theorem meas_f (hC : Measurable C) {a : Ω → ℂ} (ha : Measurable a) : Measurable fun ω => (C ω).f (a ω) :=
  meas_eval (S := closure H) isClosed_closure.measurableSet measurable_id (hC.fst.snd) ha 0

theorem meas_th (hC : Measurable C) {a : Ω → ℝ} (ha : Measurable a) : Measurable fun ω => (C ω).th (a ω) := by
  have h1 := meas_eval (S := Ico (0 : ℝ) 1) measurableSet_Ico measurable_id (hC.snd.snd.snd.fst) ha 0
  refine (congrArg Measurable (funext fun ω => ?_)).mp h1
  unfold Cod.th
  split_ifs <;> rfl

theorem meas_tn (hC : Measurable C) {a b : Ω → ℂ} (ha : Measurable a) (hb : Measurable b) : Measurable fun ω => (C ω).tn (a ω) (b ω) := by
  have hS : MeasurableSet {q : ℂ × ℂ | (q.1 ∈ closure H ∧ q.2 ∈ closure H) ∧ q.1 ≠ q.2} :=
    ((isClosed_closure.measurableSet.preimage measurable_fst).inter (isClosed_closure.measurableSet.preimage measurable_snd)).inter
      (measurableSet_eq_fun measurable_fst measurable_snd).compl
  have hj : Measurable fun q : {q : ℂ × ℂ | (q.1 ∈ closure H ∧ q.2 ∈ closure H) ∧ q.1 ≠ q.2} =>
      (⟨(⟨q.1.1, q.2.1.1⟩, ⟨q.1.2, q.2.1.2⟩), fun e => q.2.2 (congrArg Subtype.val e)⟩ : Dm) :=
    ((measurable_subtype_coe.fst.subtype_mk).prodMk (measurable_subtype_coe.snd.subtype_mk)).subtype_mk
  have h1 := meas_eval (Y := ℝ) hS hj (hC.snd.fst.fst) (ha.prodMk hb) 0
  refine (congrArg Measurable (funext fun ω => ?_)).mp h1
  unfold Cod.tn
  by_cases h : (a ω ∈ closure H ∧ b ω ∈ closure H) ∧ a ω ≠ b ω
  · rw [dite_eq_left h, dite_eq_left (show (a ω, b ω) ∈ {q : ℂ × ℂ | (q.1 ∈ closure H ∧ q.2 ∈ closure H) ∧ q.1 ≠ q.2} from h)]
  · rw [dite_eq_right h, dite_eq_right (show ¬ (a ω, b ω) ∈ {q : ℂ × ℂ | (q.1 ∈ closure H ∧ q.2 ∈ closure H) ∧ q.1 ≠ q.2} from h)]

theorem meas_rn (hW : Measurable W) {a : Ω → ℝ} (ha : Measurable a) : Measurable fun ω => (W ω).run (a ω) := by
  have h1 : Measurable (Function.uncurry fun (r : ℝ) (c : Curve) => c.run r) :=
    measurable_uncurry_of_continuous_of_measurable (fun c => N17_2Window.continuous_run c) fun r => N1_1.measurable_run r
  exact h1.comp (ha.prodMk hW)

/-! ### The secants of the walk after the second time -/

/-- The time `ρ` of `[0, 1)` between `a` and `b`. -/
def sc (a b ρ : ℝ) : ℝ := a + (b - a) * ρ

theorem sc_cont (a b : ℝ) : Continuous (sc a b) := by unfold sc; fun_prop

theorem sc_mem {a b ρ : ℝ} (hab : a < b) (hρ : ρ ∈ Ico (0 : ℝ) 1) : sc a b ρ ∈ Ico a b := by
  unfold sc
  constructor <;> nlinarith [hρ.1, hρ.2, sub_pos.2 hab]

theorem sc_surj {a b r : ℝ} (hab : a < b) (hr : r ∈ Ico a b) : ∃ ρ ∈ Ico (0 : ℝ) 1, sc a b ρ = r := by
  have h := sub_pos.2 hab
  refine ⟨(r - a) / (b - a), ⟨div_nonneg (sub_nonneg.2 hr.1) h.le, (div_lt_one h).2 (by linarith [hr.2])⟩, ?_⟩
  unfold sc; field_simp; ring

variable {t t' : Ω → ℝ} {G : Set Ω}

theorem meas_sc (ht : Measurable t) (ht' : Measurable t') (ρ : ℝ) : Measurable fun ω => sc (t ω) (t' ω) ρ :=
  ht.add ((ht'.sub ht).mul_const ρ)

theorem run_sc_cont (c : Curve) (a b : ℝ) : Continuous fun ρ => c.run (sc a b ρ) := (N17_2Window.continuous_run c).comp (sc_cont a b)

theorem value_cont {p : Sph} (h : p ≠ pole) : ContinuousAt value p := by
  obtain ⟨z, rfl⟩ : ∃ z, pt z = p := ⟨_, pt_value h⟩
  exact (OnePoint.continuousAt_coe).2 continuousAt_id

theorem cis_ctn : Continuous cis := by unfold cis; fun_prop

/-- **The secants after the second time.** -/
theorem meas_secants (hG : MeasurableSet G) (hC : Measurable C) (hW : Measurable W) (ht : Measurable t) (ht' : Measurable t')
    (h1 : ∀ ω ∈ G, 0 ≤ t' ω ∧ t' ω < 1) (h2 : ∀ ω ∈ G, (W ω).run (t ω) ∈ half) :
    MeasurableSet {ω | ω ∈ G ∧ ∀ r ∈ Ico (t' ω) 1, ArgOf ((C ω).th r) (value ((W ω).run r) - value ((W ω).run (t ω)))} := by
  set P : Ω → ℝ → Sph := fun ω ρ => (W ω).run (sc (t' ω) 1 ρ) with hP
  set θ : Ω → ℝ → ℝ := fun ω ρ => (C ω).th (sc (t' ω) 1 ρ) with hθ
  set z₀ : Ω → ℂ := fun ω => value ((W ω).run (t ω)) with hz₀
  have mP : ∀ ρ, Measurable fun ω => P ω ρ := fun ρ => meas_rn hW (meas_sc ht' measurable_const ρ)
  have mθ : ∀ ρ, Measurable fun ω => θ ω ρ := fun ρ => meas_th hC (meas_sc ht' measurable_const ρ)
  have mz : Measurable z₀ := N1_1.measurable_value.comp (meas_rn hW ht)
  have cP : ∀ ω, Continuous (P ω) := fun ω => run_sc_cont _ _ _
  have cθ : ∀ ω ∈ G, ContinuousOn (θ ω) (Ico 0 1) := fun ω hω => (C ω).th_cont.comp (sc_cont _ _).continuousOn fun ρ hρ =>
    ⟨(h1 ω hω).1.trans (sc_mem (h1 ω hω).2 hρ).1, (sc_mem (h1 ω hω).2 hρ).2⟩
  have mpt : Measurable fun ω => (W ω).run (t ω) := meas_rn hW ht
  have c1 := meas_impl hG (δ := fun ω ρ => dist (P ω ρ) pole) (g := fun ω ρ => ‖(0 - z₀ ω) - (‖0 - z₀ ω‖ : ℂ) * cis (θ ω ρ)‖)
    (fun ρ => (mP ρ).dist measurable_const)
    (fun ρ => ((measurable_const.sub mz).sub ((Complex.measurable_ofReal.comp (measurable_const.sub mz).norm).mul (cis_ctn.measurable.comp (mθ ρ)))).norm)
    (fun ω _ => ((cP ω).dist continuous_const).continuousOn)
    (fun ω hω => (continuousOn_const.sub (continuousOn_const.mul (cis_ctn.comp_continuousOn (cθ ω hω)))).norm)
  have c2 := meas_open hG (g := fun ω ρ => dist (P ω ρ) ((W ω).run (t ω))) (fun ρ => (mP ρ).dist mpt)
    (fun ω _ => ((cP ω).dist continuous_const).continuousOn)
  have c3 := meas_pos hG (δ := fun ω ρ => dist (P ω ρ) pole)
    (g := fun ω ρ => ‖(value (P ω ρ) - z₀ ω) - (‖value (P ω ρ) - z₀ ω‖ : ℂ) * cis (θ ω ρ)‖)
    (fun ρ => (mP ρ).dist measurable_const)
    (fun ρ => by
      have hv : Measurable fun ω => value (P ω ρ) - z₀ ω := (N1_1.measurable_value.comp (mP ρ)).sub mz
      exact (hv.sub ((Complex.measurable_ofReal.comp hv.norm).mul (cis_ctn.measurable.comp (mθ ρ)))).norm)
    (fun ω _ => ((cP ω).dist continuous_const).continuousOn)
    (fun ω hω ρ hρ hd => by
      have hv : ContinuousWithinAt (fun ρ => value (P ω ρ) - z₀ ω) (Ico 0 1) ρ :=
        ((value_cont (dist_pos.1 hd)).comp (f := P ω) (cP ω).continuousAt).continuousWithinAt.sub continuousWithinAt_const
      exact (hv.sub ((Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt hv.norm).mul
        (cis_ctn.continuousAt.comp_continuousWithinAt (cθ ω hω ρ hρ)))).norm)
  refine ((c1.inter c2).inter c3).congr ?_
  ext ω
  constructor
  · rintro ⟨⟨⟨hω, a1⟩, -, a2⟩, -, a3⟩
    refine ⟨hω, fun r hr => ?_⟩
    obtain ⟨ρ, hρ, rfl⟩ := sc_surj (h1 ω hω).2 hr
    have b1 := a1 ρ hρ
    have b2 := a2 ρ hρ
    have b3 := a3 ρ hρ
    have hne : P ω ρ ≠ (W ω).run (t ω) := dist_pos.1 b2
    have hz : pt (z₀ ω) = (W ω).run (t ω) := pt_value fun e => N17_2Comp.pole_not_mem_half (e ▸ h2 ω hω)
    by_cases hp : P ω ρ = pole
    · have e0 : value (P ω ρ) = 0 := by rw [hp]; rfl
      have e1 := b1 (by rw [hp, dist_self])
      have e2 := sub_eq_zero.1 (norm_le_zero_iff.1 e1)
      show ArgOf (θ ω ρ) (value (P ω ρ) - z₀ ω)
      rw [e0]
      refine ⟨fun e => ?_, e2⟩
      have h3 := h2 ω hω
      rw [← hz, show z₀ ω = 0 by linear_combination -e] at h3
      exact N7_3Fin.realPt_not_half 0 (N7_3Fin.realPt_zero ▸ h3)
    · have e2 := sub_eq_zero.1 (norm_le_zero_iff.1 (b3 (dist_pos.2 hp)))
      exact ⟨fun e => hne (by rw [← hz, ← pt_value hp, sub_eq_zero.1 e]), e2⟩
  · rintro ⟨hω, a⟩
    have a' : ∀ ρ ∈ Ico (0 : ℝ) 1, ArgOf (θ ω ρ) (value (P ω ρ) - z₀ ω) := fun ρ hρ => a _ (sc_mem (h1 ω hω).2 hρ)
    refine ⟨⟨⟨hω, fun ρ hρ hd => ?_⟩, hω, fun ρ hρ => ?_⟩, hω, fun ρ hρ hd => ?_⟩
    · have e0 : value (P ω ρ) = 0 := by rw [dist_le_zero.1 hd]; rfl
      have h3 := (a' ρ hρ).2
      rw [e0] at h3
      exact (norm_eq_zero.2 (sub_eq_zero.2 h3)).le
    · refine dist_pos.2 fun e => (a' ρ hρ).1 ?_
      rw [e, sub_self]
    · exact (norm_eq_zero.2 (sub_eq_zero.2 (a' ρ hρ).2)).le

end IGBlueprint.Lib.N47_2FinLaw

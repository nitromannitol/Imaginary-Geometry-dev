import IGBlueprint.Lib.N72_3FinEas
import IGBlueprint.Lib.N66_3FinUsdMir
import IGBlueprint.Lib.N8_4FinStep
import IGBlueprint.Lib.N15_3Mirror

/-!
# Node 72.3: the reflection of the radial law

`Rfl a b`: the marks of `b` are those of `a`, reflected and in the opposite order. `mirN n`: the reflection of the path. `mir_rad`: the reflection takes the
law of a profile to the law of the reflected profile. (As `N66_3Fin.mir_law`, for each word.)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N21_1Pair (ordered_cut_iff cut_atGap_sum radial_adapted_coordinates adapted_radial_of_coordinates cotInt_reflect noCollisionTime_orient)

/-- Reflected marks in the opposite order. -/
structure Rfl (a b : CircleWord) : Prop where
  wa : a.w = 0
  wb : b.w = 0
  flat : ∀ z ∈ a.data, z.2.2 = 0
  eq : b.data = (a.data.map fun z => (2 * π - z.1, z.2.1, z.2.2)).reverse

/-- The reflection of the path with `n` marks. -/
def mirN (n : ℕ) (r : Radial) : Radial := ⟨fun t => -r.W t, fun i t => if i < n then 2 * π - r.V (n - 1 - i) t else r.V i t, r.life⟩

namespace Rfl

variable {a b : CircleWord} (h : Rfl a b) {r : Radial} {K μ : ℝ}
include h

theorem len : b.data.length = a.data.length := by rw [h.eq, List.length_reverse, List.length_map]

/-- The opposite mark. -/
def op (i : b.Idx) : a.Idx := ⟨a.data.length - 1 - i.val, by have := i.isLt; have := h.len; omega⟩
def po (i : a.Idx) : b.Idx := ⟨a.data.length - 1 - i.val, by have := i.isLt; have := h.len; omega⟩

theorem op_po (i : a.Idx) : h.op (h.po i) = i := Fin.ext (by have := i.isLt; show a.data.length - 1 - (a.data.length - 1 - i.val) = i.val; omega)
theorem po_op (i : b.Idx) : h.po (h.op i) = i := Fin.ext (by have := i.isLt; have := h.len; show a.data.length - 1 - (a.data.length - 1 - i.val) = i.val; omega)

def opE : a.Idx ≃ b.Idx := ⟨h.po, h.op, h.op_po, h.po_op⟩

theorem get (i : b.Idx) : b.data.get i = (2 * π - a.v (h.op i), a.ρ (h.op i), a.turns (h.op i)) := by
  have h1 : i.val < ((a.data.map fun z => (2 * π - z.1, z.2.1, z.2.2)).reverse).length := by rw [← h.eq]; exact i.isLt
  have h2 : b.data.get i = ((a.data.map fun z => (2 * π - z.1, z.2.1, z.2.2)).reverse)[i.val]'h1 := by
    rw [List.get_eq_getElem]; congr 1; exact h.eq
  rw [h2, List.getElem_reverse, List.getElem_map]
  simp only [List.length_map]
  rfl

theorem v_op (i : b.Idx) : b.v i = 2 * π - a.v (h.op i) := congrArg Prod.fst (h.get i)
theorem ρ_op (i : b.Idx) : b.ρ i = a.ρ (h.op i) := congrArg (fun z => z.2.1) (h.get i)
theorem off_a (i : a.Idx) : a.offset i = 0 := by
  have : a.turns i = 0 := h.flat _ (List.get_mem _ _)
  unfold CircleWord.offset; rw [this]; simp
theorem off_b (i : b.Idx) : b.offset i = 0 := by
  have : b.turns i = 0 := (congrArg (fun z => z.2.2) (h.get i)).trans (h.flat _ (List.get_mem _ _))
  unfold CircleWord.offset; rw [this]; simp

theorem mono {i j : b.Idx} (hij : i ≤ j) : h.op j ≤ h.op i := by
  show a.data.length - 1 - j.val ≤ a.data.length - 1 - i.val
  have : i.val ≤ j.val := hij
  omega

theorem gap_op (i : b.Idx) : b.gap i = 2 * π - a.gap (h.op i) := by
  unfold CircleWord.gap
  rw [h.off_a, h.off_b, h.v_op, h.wa, h.wb]; ring

theorem ordered (ha : a.ordered) : b.ordered := by
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · rw [h.gap_op, h.gap_op]; exact sub_le_sub_left (ha.1 (h.mono hij)) _
  · rw [h.gap_op]; exact ⟨by linarith [(ha.2 (h.op i)).2], by linarith [(ha.2 (h.op i)).1]⟩

theorem lt (i : b.Idx) : i.val < a.data.length := h.len ▸ i.isLt

theorem mV (i : b.Idx) (t : ℝ≥0) : (mirN a.data.length r).V i.val t = 2 * π - r.V (h.op i).val t := ite_eq_left (h.lt i)

theorem mgap (i : b.Idx) : (mirN a.data.length r).gap b i = fun t => 2 * π - r.gap a (h.op i) t := by
  funext t
  unfold Radial.gap
  rw [h.mV, h.off_a, h.off_b]
  show _ - -r.W t = _; ring

theorem mordered {t : ℝ≥0} (ho : (r.atCut a t).ordered) : ((mirN a.data.length r).atCut b t).ordered := by
  rw [ordered_cut_iff] at ho ⊢
  simp only [h.mgap]
  exact ⟨fun i j hij => sub_le_sub_left (ho.1 (h.mono hij)) _, fun i => ⟨by linarith [(ho.2 (h.op i)).2], by linarith [(ho.2 (h.op i)).1]⟩⟩

theorem matGap (t : ℝ≥0) (e : ℝ) : ((mirN a.data.length r).atCut b t).atGap e = (r.atCut a t).atGap (2 * π - e) := by
  rw [cut_atGap_sum, cut_atGap_sum, ← Equiv.sum_comp h.opE]
  refine Finset.sum_congr rfl fun i _ => ?_
  show (if (mirN a.data.length r).gap b (h.po i) t = e then b.ρ (h.po i) else 0) = _
  rw [h.mgap, h.ρ_op, h.op_po]
  have he : 2 * π - r.gap a i t = e ↔ r.gap a i t = 2 * π - e := by constructor <;> intro h <;> linarith
  simp only [he]

theorem mkilled (t : ℝ≥0) : ((mirN a.data.length r).atCut b t).killed ↔ (r.atCut a t).killed := by
  simp only [CircleWord.killed, h.matGap, sub_zero, sub_self, or_comm]

theorem mfrozen (hf : r.frozen a) : (mirN a.data.length r).frozen b := by
  refine ⟨hf.1.neg, fun n => ?_, fun n hn => ?_, fun t ht => ⟨?_, fun i => ?_⟩⟩
  · by_cases hn : n < a.data.length
    · have : (mirN a.data.length r).V n = fun t => 2 * π - r.V (a.data.length - 1 - n) t := by funext t; exact ite_eq_left hn
      rw [this]; exact continuous_const.sub (hf.2.1 _)
    · have : (mirN a.data.length r).V n = r.V n := by funext t; exact ite_eq_right hn
      rw [this]; exact hf.2.1 _
  · rw [h.len] at hn
    have : (mirN a.data.length r).V n = r.V n := by funext t; exact ite_eq_right (not_lt.2 hn)
    rw [this]; exact hf.2.2.1 n hn
  · show -r.W t = -r.W _
    rw [(hf.2.2.2 t ht).1]; rfl
  · show (if i < a.data.length then _ else _) = if i < a.data.length then _ else _
    rw [(hf.2.2.2 t ht).2, (hf.2.2.2 t ht).2]; rfl

/-- **The reflected path solves the reflected equation.** -/
theorem msolves {B : Angle} (hs : r.solves K μ a B) : (mirN a.data.length r).solves K (-μ) b (fun t => -B t) := by
  refine ⟨h.mfrozen hs.1, fun t ht => ?_⟩
  obtain ⟨ho, hk, hf, hw⟩ := hs.2 t ht
  refine ⟨h.mordered ho, (h.mkilled t).trans hk, fun i => ⟨?_, ?_⟩, ?_⟩
  · rw [h.mgap]; exact noCollisionTime_orient (hf (h.op i)).1 true
  · rw [h.mV, h.mgap, cotInt_reflect, (hf (h.op i)).2, h.v_op]; ring
  · have e : (∑ i : b.Idx, b.ρ i * cotInt ((mirN a.data.length r).gap b i) t) = -∑ i : a.Idx, a.ρ i * cotInt (r.gap a i) t := by
      rw [← Equiv.sum_comp h.opE, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      show b.ρ (h.po i) * cotInt ((mirN a.data.length r).gap b (h.po i)) t = _
      rw [h.mgap, h.ρ_op, h.op_po, cotInt_reflect]; ring
    rw [e]
    show -r.W t = _
    rw [hw, h.wa, h.wb]; ring

end Rfl

theorem mirN_mirN (n : ℕ) (r : Radial) : mirN n (mirN n r) = r := by
  obtain ⟨W, V, l⟩ := r
  unfold mirN
  congr 1
  · funext t; simp
  · funext i t
    by_cases hi : i < n
    · have h2 : n - 1 - i < n := by omega
      have h3 : n - 1 - (n - 1 - i) = i := by omega
      simp only [hi, h2, h3, ite_true]; ring
    · simp only [hi, ite_false]

theorem mirN_cont (n : ℕ) (r : Radial) : (Continuous (mirN n r).W ∧ ∀ i, Continuous ((mirN n r).V i)) ↔ Continuous r.W ∧ ∀ i, Continuous (r.V i) := by
  have key : ∀ r : Radial, (Continuous r.W ∧ ∀ i, Continuous (r.V i)) → Continuous (mirN n r).W ∧ ∀ i, Continuous ((mirN n r).V i) := fun r h => by
    refine ⟨h.1.neg, fun m => ?_⟩
    by_cases hn : m < n
    · have : (mirN n r).V m = fun t => 2 * π - r.V (n - 1 - m) t := by funext t; exact ite_eq_left hn
      rw [this]; exact continuous_const.sub (h.2 _)
    · have : (mirN n r).V m = r.V m := by funext t; exact ite_eq_right hn
      rw [this]; exact h.2 _
  exact ⟨fun h => by have := key _ h; rwa [mirN_mirN] at this, key r⟩

theorem measurable_mirN (n : ℕ) : Measurable (mirN n) := by
  have hobs := RadTransfer.measurable_obs
  have hm : Measurable fun r : Radial => ((mirN n r).W, (mirN n r).V, (mirN n r).life, decide (Continuous (mirN n r).W ∧ ∀ i, Continuous ((mirN n r).V i))) := by
    have e : (fun r : Radial => ((mirN n r).W, (mirN n r).V, (mirN n r).life, decide (Continuous (mirN n r).W ∧ ∀ i, Continuous ((mirN n r).V i)))) =
        (fun z : (ℝ≥0 → ℝ) × (ℕ → ℝ≥0 → ℝ) × ℝ≥0∞ × Bool =>
          ((fun s => -z.1 s, fun i s => if i < n then 2 * π - z.2.1 (n - 1 - i) s else z.2.1 i s, z.2.2.1, z.2.2.2) :
            (ℝ≥0 → ℝ) × (ℕ → ℝ≥0 → ℝ) × ℝ≥0∞ × Bool)) ∘
        (fun r : Radial => (r.W, r.V, r.life, decide (Continuous r.W ∧ ∀ i, Continuous (r.V i)))) := by
      funext r
      simp only [Function.comp_apply, Prod.mk.injEq]
      exact ⟨rfl, rfl, rfl, decide_eq_decide.2 (mirN_cont n r)⟩
    rw [e]
    refine Measurable.comp ?_ hobs
    refine (Measurable.of_eval fun s => by fun_prop).prodMk (Measurable.prodMk ?_ measurable_snd.snd)
    refine Measurable.of_eval fun i => Measurable.of_eval fun s => ?_
    have h (j : ℕ) : Measurable fun z : (ℝ≥0 → ℝ) × (ℕ → ℝ≥0 → ℝ) × ℝ≥0∞ × Bool => z.2.1 j s :=
      (measurable_pi_apply s).comp ((measurable_pi_apply j).comp measurable_snd.fst)
    by_cases hi : i < n
    · simp only [hi, ite_true]; exact measurable_const.sub (h _)
    · simp only [hi, ite_false]; exact h _
  intro S hS
  obtain ⟨T, hT, rfl⟩ := hS
  exact hm hT

theorem mirN_adapted (n : ℕ) {Ω : Type} {mΩ : MeasurableSpace Ω} {F : Filtration ℝ≥0 mΩ} {X : Ω → Radial}
    (hX : Adapted F (fun t ω => (X ω).past t)) : Adapted F (fun t ω => (mirN n (X ω)).past t) := by
  obtain ⟨hW, hV⟩ := radial_adapted_coordinates hX
  refine adapted_radial_of_coordinates (fun t => (hW t).neg) (fun m t => ?_) fun t => ?_
  · by_cases hn : m < n
    · have : (fun ω => (mirN n (X ω)).V m t) = fun ω => 2 * π - (X ω).V (n - 1 - m) t := by funext ω; exact ite_eq_left hn
      rw [this]; exact measurable_const.sub (hV _ t)
    · have : (fun ω => (mirN n (X ω)).V m t) = fun ω => (X ω).V m t := by funext ω; exact ite_eq_right hn
      rw [this]; exact hV _ t
  · exact (hX t).snd.snd

/-- **The reflection of the radial law.** -/
theorem Rfl.law {a b : CircleWord} (h : Rfl a b) {K : ℝ} (hK : 0 < K) (μ : ℝ) (ha : a.ordered) :
    (radial K μ a).map (mirN a.data.length) = radial K (-μ) b := by
  have hs : RadialLaw K μ a (radial K μ a) := N40_2Rep.radial_spec hK ha
  refine N21_1Pair.radialLaw_unique hK ?_ (N40_2Rep.radial_spec hK (h.ordered ha))
  obtain ⟨e, F, X, B, ⟨hP, hX, hB, hA, hsol⟩, hl⟩ := hs
  refine ⟨e, F, fun ω => mirN a.data.length (X ω), fun t ω => -B t ω,
    ⟨hP, (measurable_mirN _).comp hX, hB.neg, mirN_adapted _ hA, hsol.mono fun ω h' => h.msolves h'⟩, ?_, ?_⟩
  · exact (measurable_mirN _).comp_aemeasurable hl.1
  · rw [← hl.2, AEMeasurable.map_map_of_aemeasurable (measurable_mirN _).aemeasurable hl.1]; rfl

/-! ### The reflected profile -/

variable {p : ConeProfile}

theorem circ_rfl (p : ConeProfile) : Rfl p.circular (reflected p).circular := by
  refine ⟨rfl, rfl, fun z hz => ?_, ?_⟩
  · simp only [ConeProfile.circular, List.mem_append, List.mem_map, List.mem_singleton] at hz
    rcases hz with (⟨_, -, rfl⟩ | rfl) | ⟨_, -, rfl⟩ <;> rfl
  · have hc : (reflected p).c = p.c := rfl
    have h1 := N8_4Fin.total_swap p.word .left
    have h2 := N8_4Fin.total_swap p.word .right
    simp only [ConeProfile.circular, hc]
    rw [List.map_append, List.map_append, List.reverse_append, List.reverse_append, ← List.append_assoc]
    congr 1
    · congr 1
      · show (p.word.left.map fun z => (-z.1, z.2)).map _ = _
        rw [← List.map_reverse, ← List.map_reverse, List.reverse_reverse, List.map_map, List.map_map]
        refine List.map_congr_left fun z _ => ?_
        simp [fullTurn]
      · show [(fullTurn - p.closing, p.c - p.word.swap.total .left - p.word.swap.total .right, (0 : ℤ))] = _
        rw [h1, h2]
        simp only [List.map_cons, List.map_nil, List.reverse_singleton, Side.opp, fullTurn]
        congr 3; ring
    · show (p.word.right.map fun z => (-z.1, z.2)).reverse.map _ = _
      rw [← List.map_reverse, ← List.map_reverse, ← List.map_reverse, List.map_map, List.map_map]
      refine List.map_congr_left fun z _ => ?_
      simp [fullTurn, sub_eq_add_neg]

theorem mark_rfl (p : ConeProfile) : Rfl (markedWord p) (markedWord (reflected p)) := by
  obtain ⟨-, -, h1, h2⟩ := circ_rfl p
  refine ⟨rfl, rfl, fun z hz => ?_, ?_⟩
  · simp only [markedWord, List.mem_append, List.mem_singleton] at hz
    rcases hz with (rfl | hz) | rfl
    exacts [rfl, h1 z hz, rfl]
  · simp only [markedWord, h2, List.map_append, List.reverse_append, List.map_cons, List.map_nil, List.reverse_singleton, List.append_assoc]
    simp [fullTurn]

/-- The reflected profile is good. -/
theorem good_rfl (hp : p.good) : (reflected p).good := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hp
  refine ⟨h1, sub_pos.2 h3, sub_lt_self _ h2, N15_3.ordered_swap h4, fun s x hx => ?_, (circ_rfl p).ordered h6, fun s t ht => ?_⟩
  · have hx' : -x ∈ p.word.sites s.opp := by
      obtain ⟨b, hb⟩ := hx
      have e : p.word.swap.atSide s = (p.word.atSide s.opp).map fun z => (-z.1, z.2) := by cases s <;> rfl
      change (x, b) ∈ p.word.swap.atSide s at hb
      rw [e] at hb
      obtain ⟨z, hz, e2⟩ := List.mem_map.1 hb
      have e3 : -z.1 = x := congrArg Prod.fst e2
      exact ⟨z.2, by rw [← e3, neg_neg]; exact hz⟩
    obtain ⟨a1, a2, a3⟩ := h5 _ _ hx'
    refine ⟨by linarith, by linarith, ?_⟩
    show if s = .right then x < fullTurn - p.closing else fullTurn - p.closing < fullTurn + x
    cases s
    · simp only [Side.opp, ite_true] at a3
      simp only [reduceCtorEq, ite_false]; linarith
    · simp only [Side.opp, reduceCtorEq, ite_false] at a3
      simp only [ite_true]; linarith
  · show p.word.swap.cum s t ∈ Ioo (-2) (p.c + 2)
    rw [N5_4.cum_swap]; exact h7 _ t ht

theorem fit_rfl (hp : Fit p) : Fit (reflected p) := ⟨good_rfl hp.1, hp.2⟩

/-- **The reflection takes the law of the profile to that of the reflected profile.** -/
theorem mir_rad (hp : Fit p) : (rad p).map (mirN (markedWord p).data.length) = rad (reflected p) := by
  unfold rad
  rw [(mark_rfl p).law (hK0 hp) _ (marked_ordered hp.1)]
  show radial p.K (-(-p.b / √p.K)) _ = radial p.K (- -p.b / √p.K) _
  rw [neg_div, neg_div, neg_div]

end IGBlueprint.Lib.N72_3Fin

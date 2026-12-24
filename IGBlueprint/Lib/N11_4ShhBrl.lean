import IGBlueprint.Lib.N11_4SchCnd
import IGBlueprint.Lib.N11_4SqeBeg
import IGBlueprint.Lib.N11_4RfcLus

/-! # Node 11.4, the middle of a walk, `BackStep`: the walks are analytic

`thr_iff`: the first time at a moving point. `ana_cutS`: the clauses `Cut` are an analytic condition. `ana_stp`, `ana_hist`: so are the strokes and the walks
of the rule. `sel_ana`: an analytic relation which is single valued is a part of the graph of a Borel function. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Shh
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sch IGBlueprint.Lib.N11_4Rdd2
open IGBlueprint.Lib.N11_4Sdm (Env Ref see meas_see Rule wal rdg wnd core)

open IGBlueprint.Lib.N11_4Sdp (goodV resX resY meas_resX meas_resY)
open IGBlueprint.Lib.N11_4Sgs (meas_way)

local notation "I" => unitInterval

/-! ### Selection -/

theorem sel_ana {Z Y : Type} [MeasurableSpace Z] [MeasurableSpace Y] [StandardBorelSpace Z] [StandardBorelSpace Y] [Nonempty Y] {S : Set (Z × Y)}
    (hS : Ana S) (h : ∀ z y y', (z, y) ∈ S → (z, y') ∈ S → y = y') : ∃ f : Z → Y, Measurable f ∧ ∀ z y, (z, y) ∈ S → f z = y := by
  let V : Set Z := {z | ∃ y, (z, y) ∈ S}
  have hV : Ana V := hS.proj
  let o : V → Y := fun z => z.2.choose
  have mo : Measurable o := N11_4Rfc.meas_graph hV (R := {p : V × Y | (p.1.1, p.2) ∈ S})
    (hS.preimage ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd)) fun z y =>
      ⟨fun hy => h z.1 _ _ hy z.2.choose_spec, fun hy => by rw [hy]; exact z.2.choose_spec⟩
  obtain ⟨O, mO, hO⟩ : ∃ O : Z → Y, Measurable O ∧ o = O ∘ Subtype.val := Measurable.exists_eq_measurable_comp mo
  exact ⟨O, mO, fun z y hy => (congrFun hO ⟨z, y, hy⟩).symm.trans (h z _ _ (Exists.choose_spec (⟨y, hy⟩ : ∃ y, (z, y) ∈ S)) hy)⟩

/-- Countable unions. -/
theorem ana_iUnion {X : Type} [MeasurableSpace X] {S : ℕ → Set X} (h : ∀ n, Ana (S n)) : Ana {x | ∃ n, x ∈ S n} := by
  by_cases h0 : ∃ n, (S n).Nonempty
  swap
  · rw [show {x | ∃ n, x ∈ S n} = ∅ from eq_empty_of_forall_notMem fun x ⟨n, hx⟩ => h0 ⟨n, x, hx⟩]
    exact MeasurableSet.empty.ana
  obtain ⟨n₀, hn₀⟩ := h0
  let T : ℕ → Set X := fun n => if (S n).Nonempty then S n else S n₀
  have hT : ∀ n, Ana (T n) := fun n => by show Ana (ite _ _ _); split_ifs; exacts [h n, h n₀]
  have hne : ∀ n, (T n).Nonempty := fun n => by show (ite _ _ _ : Set X).Nonempty; split_ifs with h1; exacts [h1, hn₀]
  have e : {x | ∃ n, x ∈ S n} = {x | ∃ n, x ∈ T n} := by
    ext x
    constructor
    · rintro ⟨n, hx⟩
      exact ⟨n, by show x ∈ (ite _ _ _ : Set X); rw [ite_eq_left ⟨x, hx⟩]; exact hx⟩
    · rintro ⟨n, hx⟩
      change x ∈ (ite _ _ _ : Set X) at hx
      split_ifs at hx
      exacts [⟨n, hx⟩, ⟨n₀, hx⟩]
  rw [e]
  clear_value T
  choose Y i j M hM hS using hT
  have hy : ∀ n, Nonempty (Y n) := fun n => by
    obtain ⟨x, hx⟩ := hne n
    rw [hS n] at hx
    exact hx.nonempty
  refine ⟨ℕ × (∀ n, Y n), inferInstance, inferInstance, ⋃ n, {z : X × (ℕ × (∀ n, Y n)) | z.2.1 = n} ∩ {z | (z.1, z.2.2 n) ∈ M n},
    MeasurableSet.iUnion fun n => (measurable_snd.fst (measurableSet_singleton n)).inter
      ((measurable_fst.prodMk ((measurable_pi_apply n).comp measurable_snd.snd)) (hM n)), ?_⟩
  ext x
  constructor
  · rintro ⟨n, hx⟩
    rw [hS n] at hx
    obtain ⟨y, hy1⟩ := hx
    let v : ∀ n, Y n := Function.update (fun n => (hy n).some) n y
    have hv : v n = y := Function.update_self n y _
    exact ⟨(n, v), mem_iUnion.2 ⟨n, rfl, show (x, v n) ∈ M n by rw [hv]; exact hy1⟩⟩
  · rintro ⟨⟨k, y⟩, hz⟩
    obtain ⟨n, -, h2⟩ := mem_iUnion.1 hz
    exact ⟨n, by rw [hS n]; exact ⟨y n, h2⟩⟩

/-! ### The first time at a point -/

theorem thr_iff (c : Curve) (q : Sph) (t : ℝ) : (t ∈ I ∧ (c.run t = q ∨ t = 1) ∧ ∀ n : ℕ, 1 / ((n : ℝ) + 2) ≤ t → q ∉ (c.part 0 (t - 1 / ((n : ℝ) + 2))).trace) ↔
    c.firstTime {q} = t := by
  have hb : BddBelow (insert (1 : ℝ) {t ∈ I | c.run t ∈ ({q} : Set Sph)}) := ⟨0, by rintro x (rfl | hx); exacts [zero_le_one, hx.1.1]⟩
  have hn : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 2) := fun n => by positivity
  constructor
  · rintro ⟨ht, h1, h2⟩
    refine IsLeast.csInf_eq ⟨?_, ?_⟩
    · rcases h1 with h1 | h1
      · exact Or.inr ⟨ht, h1⟩
      · exact Or.inl h1
    · rintro s (rfl | ⟨hs, h3⟩)
      · exact ht.2
      · by_contra h4
        obtain ⟨n, hn1⟩ := exists_nat_one_div_lt (sub_pos.2 (not_le.1 h4))
        have h5 : 1 / ((n : ℝ) + 2) < t - s := lt_trans (one_div_lt_one_div_of_lt (by positivity) (by linarith)) hn1
        refine h2 n (by linarith [hs.1]) ?_
        rw [N15_1.trace_part _ le_rfl (by linarith [hs.1]) (by linarith [ht.2, hn n])]
        exact ⟨s, ⟨hs.1, by linarith⟩, h3⟩
  · rintro rfl
    have hI := N37_3.firstTime_mem c {q}
    refine ⟨hI, ?_, fun n h1 h2 => ?_⟩
    · by_cases h : ∃ s ∈ I, c.run s = q
      · obtain ⟨s, hs, h⟩ := h
        exact Or.inl (N47_4Fin.run_firstTime_mem isClosed_singleton hs h).1
      · right
        have : {t ∈ I | c.run t ∈ ({q} : Set Sph)} = ∅ := eq_empty_of_forall_notMem fun s hs => h ⟨s, hs.1, hs.2⟩
        show sInf (insert 1 _) = 1
        rw [this, insert_empty_eq]; exact csInf_singleton 1
    · rw [N15_1.trace_part _ le_rfl (by linarith) (by linarith [hI.2, hn n])] at h2
      obtain ⟨s, hs, h3⟩ := h2
      have := N37_3.firstTime_le (c := c) (A := {q}) ⟨hs.1, by linarith [hs.2, hI.2, hn n]⟩ h3
      linarith [hs.2, hn n]

end IGBlueprint.Lib.N11_4Shh

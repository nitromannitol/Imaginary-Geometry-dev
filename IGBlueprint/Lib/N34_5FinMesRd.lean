import IGBlueprint.S34ProjectionData
import IGBlueprint.Lib.N34_5FinPrjRec
import IGBlueprint.Lib.N21_2FinObs

/-!
# Node 34.5, `MeasStep`: a chain is a measurable function of its marks

`Rd`: a family of chains is known at a countable family of marks, with a dense set of times: the times, the levels, the domains and the
two lifts on the circle. `Rd.mble`: then the chains, with zero values off the intervals of definition, are jointly measurable.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N34_5FinMes
open IGBlueprint IGBlueprint.Lib.N34_5Fin IGBlueprint.Lib.N2_3

variable {Ω : Type} [MeasurableSpace Ω]

/-- The first index with a property. -/
theorem near_index {K : Type} [MeasurableSpace K] (c : ℕ → K → ℕ → Prop) (hc : ∀ n i, MeasurableSet {x | c n x i}) :
    ∃ i : ℕ → K → ℕ, (∀ n, Measurable (i n)) ∧ ∀ (n : ℕ) (x : K), (∃ j, c n x j) → c n x (i n x) := by
  have h1 (n : ℕ) (x : K) : ∃ j, c n x j ∨ ∀ j, ¬c n x j := by
    by_cases h : ∃ j, c n x j
    · obtain ⟨j, hj⟩ := h; exact ⟨j, Or.inl hj⟩
    · exact ⟨0, Or.inr fun j hj => h ⟨j, hj⟩⟩
  refine ⟨fun n x => Nat.find (h1 n x), fun n => measurable_find (h1 n) fun j => ?_, fun n x ⟨j, hj⟩ => ?_⟩
  · have : {x | c n x j ∨ ∀ j, ¬c n x j} = {x | c n x j} ∪ ⋂ j, {x | c n x j}ᶜ := by
      ext x; simp only [mem_union, mem_iInter, mem_compl_iff]; rfl
    exact this ▸ (hc n j).union (MeasurableSet.iInter fun j => (hc n j).compl)
  · exact (Nat.find_spec (h1 n x)).resolve_right fun h => h j hj

/-- **A continuous function is read from its values at the marks.** `a h i`: the mark `i` is present. -/
theorem exists_limit {a : Ω → ℕ → Prop} (ha : ∀ i, MeasurableSet {h | a h i}) {S : ℕ → Ω → ℝ} (hS : ∀ i, Measurable (S i))
    {X : Type} [MeasurableSpace X] [TopologicalSpace X] [PolishSpace X] [BorelSpace X] [Nonempty X] {V : ℕ → Ω → X} (hV : ∀ i, Measurable (V i))
    (s : ℝ) : ∃ Q : Ω → X, Measurable Q ∧ ∀ h (f : ℝ → X), ContinuousAt f s → (∀ i, a h i → f (S i h) = V i h) →
      (∀ U ∈ 𝓝 s, ∃ i, a h i ∧ S i h ∈ U) → Q h = f s := by
  obtain ⟨i, him, hi⟩ := near_index (fun n h i => a h i ∧ |S i h - s| < 1 / ((n : ℝ) + 1)) fun n i =>
    (ha i).inter (measurableSet_lt (continuous_abs.measurable.comp ((hS i).sub_const s)) measurable_const)
  have hm (n : ℕ) : Measurable fun h => V (i n h) h :=
    (measurable_from_prod_countable_left (f := fun p : Ω × ℕ => V p.2 p.1) hV).comp (measurable_id.prodMk (him n))
  refine ⟨fun h => limUnder atTop fun n => V (i n h) h, (StronglyMeasurable.limUnder fun n => (hm n).stronglyMeasurable).measurable,
    fun h f hf hv hd => ?_⟩
  have h1 : ∀ n : ℕ, a h (i n h) ∧ |S (i n h) h - s| < 1 / ((n : ℝ) + 1) := fun n => by
    obtain ⟨j, hj, hj'⟩ := hd (Metric.ball s (1 / ((n : ℝ) + 1))) (Metric.ball_mem_nhds _ (by positivity))
    exact hi n h ⟨j, hj, by rwa [Metric.mem_ball, Real.dist_eq] at hj'⟩
  have h2 : Tendsto (fun n => S (i n h) h) atTop (𝓝 s) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => (h1 n).2.le) tendsto_one_div_add_atTop_nhds_zero_nat
  exact ((hf.tendsto.comp h2).congr fun n => hv _ (h1 n).1).limUnder_eq

/-- **A family of chains with known marks.** -/
structure Rd (G : Set Ω) (u : ℂ) (Tu : Ω → ℝ) (T S : ℕ → Ω → ℝ) (W : ℕ → Ω → Window) (P : ℕ → Ω → ℂ) (Δ : ℕ → Ω → ℝ)
    (C : Ω → ℝ → ℂ) (x : Ω → Inward) : Prop where
  mG : MeasurableSet G
  mTu : Measurable Tu
  mT : ∀ i, Measurable (T i)
  mS : ∀ i, Measurable (S i)
  mW : ∀ i, Measurable (W i)
  mP : ∀ i, Measurable (P i)
  mΔ : ∀ i, Measurable (Δ i)
  mC : Measurable fun p : Ω × ℝ => C p.1 p.2
  int : ∀ h ∈ G, (x h).I = Iio (Tu h)
  tip : ∀ h ∈ G, ∀ t < Tu h, (x h).η t = C h t
  phys : ∀ h ∈ G, (x h).physical
  tdense : ∀ h ∈ G, Dense (range fun i => T i h)
  lev : ∀ h ∈ G, ∀ i, T i h < Tu h → (x h).A (T i h) = S i h
  dom : ∀ h ∈ G, ∀ i, T i h < Tu h → points ((x h).U (S i h)) = {z | z + u ∈ points (W i h)}
  contw : ∀ h ∈ G, Continuous (x h).w
  contv : ∀ h ∈ G, Continuous (x h).v
  base : ∀ h ∈ G, (x h).w 0 ∈ Ico 0 fullTurn
  cisw : ∀ h ∈ G, ∀ i, T i h < Tu h → cis ((x h).w (S i h)) = P i h
  gap : ∀ h ∈ G, ∀ i, T i h < Tu h → (x h).w (S i h) - (x h).v (S i h) = Δ i h

/-- The chain with zero values off the interval. -/
def nrm (x : Inward) : Inward := ⟨x.I, fun t => if t ∈ x.I then x.η t else 0, fun t => if t ∈ x.I then x.A t else 0, x.U, x.w, x.v⟩

/-- The empty chain. -/
def emp : Inward := ⟨∅, fun _ => 0, fun _ => 0, fun _ => ⊥, fun _ => 0, fun _ => 0⟩

/-- The chain on the event `G`. -/
def sel (G : Set Ω) (x : Ω → Inward) (h : Ω) : Inward := if h ∈ G then nrm (x h) else emp

namespace Rd
variable {G : Set Ω} {u : ℂ} {Tu : Ω → ℝ} {T S : ℕ → Ω → ℝ} {W : ℕ → Ω → Window} {P : ℕ → Ω → ℂ} {Δ : ℕ → Ω → ℝ}
  {C : Ω → ℝ → ℂ} {x : Ω → Inward} (D : Rd G u Tu T S W P Δ C x)
include D

theorem sel_I {h : Ω} {t : ℝ} : t ∈ (sel G x h).I ↔ h ∈ G ∧ t < Tu h := by
  unfold sel
  split_ifs with hh
  · show t ∈ (x h).I ↔ _
    rw [D.int h hh]; exact ⟨fun h1 => ⟨hh, h1⟩, fun h1 => h1.2⟩
  · exact ⟨fun h1 => h1.elim, fun h1 => absurd h1.1 hh⟩

theorem meas_I : MeasurableSet {p : Ω × ℝ | p.2 ∈ (sel G x p.1).I} := by
  have : {p : Ω × ℝ | p.2 ∈ (sel G x p.1).I} = {p | p.1 ∈ G} ∩ {p | p.2 < Tu p.1} := by
    ext p; exact D.sel_I
  rw [this]
  exact (measurable_fst D.mG).inter (measurableSet_lt measurable_snd (D.mTu.comp measurable_fst))

theorem meas_η : Measurable fun p : Ω × ℝ => (sel G x p.1).η p.2 := by
  have : (fun p : Ω × ℝ => (sel G x p.1).η p.2) = fun p => if p.2 ∈ (sel G x p.1).I then C p.1 p.2 else 0 := by
    funext p
    by_cases hp : p.2 ∈ (sel G x p.1).I
    · obtain ⟨h1, h2⟩ := D.sel_I.1 hp
      rw [ite_eq_left hp, ← D.tip _ h1 _ h2]
      unfold sel
      rw [ite_eq_left h1]
      exact ite_eq_left (by rw [D.int _ h1]; exact h2)
    · rw [ite_eq_right hp]
      unfold sel at hp ⊢
      split_ifs at hp ⊢ with h1
      · exact ite_eq_right hp
      · rfl
  rw [this]
  exact Measurable.ite D.meas_I D.mC measurable_const

theorem cont_A {h : Ω} (hh : h ∈ G) {t : ℝ} (ht : t < Tu h) : ContinuousAt (x h).A t := by
  have hI := (D.phys h hh).2.2.2.2.1
  rw [D.int h hh] at hI
  exact hI.continuousAt (Iio_mem_nhds ht)

theorem lt_A {h : Ω} (hh : h ∈ G) {t a : ℝ} (ht : t < Tu h) : a < (x h).A t ↔ ∃ i, T i h < t ∧ a < S i h := by
  have hm := (D.phys h hh).2.2.2.2.2.1
  rw [D.int h hh] at hm
  constructor
  · intro ha
    have h1 : ∀ᶠ r in 𝓝[<] t, a < (x h).A r ∧ r < t :=
      ((D.cont_A hh ht).eventually (lt_mem_nhds ha)).filter_mono nhdsWithin_le_nhds |>.and self_mem_nhdsWithin
    obtain ⟨l, hl, hs⟩ := (mem_nhdsLT_iff_exists_Ioo_subset).1 h1
    obtain ⟨_, h2, i, rfl⟩ := (D.tdense h hh).inter_open_nonempty (Ioo l t) isOpen_Ioo (nonempty_Ioo.2 hl)
    exact ⟨i, h2.2, D.lev h hh i (h2.2.trans ht) ▸ (hs h2).1⟩
  · rintro ⟨i, h1, h2⟩
    rw [← D.lev h hh i (h1.trans ht)] at h2
    exact h2.trans_le (hm (h1.trans ht) ht h1.le)

theorem meas_A : Measurable fun p : Ω × ℝ => (sel G x p.1).A p.2 := by
  refine measurable_of_Ioi fun a => ?_
  have h0 : ∀ p : Ω × ℝ, p.2 ∉ (sel G x p.1).I → (sel G x p.1).A p.2 = 0 := fun p hp => by
    unfold sel at hp ⊢
    split_ifs at hp ⊢ with h1
    · exact ite_eq_right hp
    · rfl
  have : (fun p : Ω × ℝ => (sel G x p.1).A p.2) ⁻¹' Ioi a = ({p : Ω × ℝ | p.2 ∈ (sel G x p.1).I} ∩
      ⋃ i, {p : Ω × ℝ | T i p.1 < p.2} ∩ {p | a < S i p.1}) ∪ ({p : Ω × ℝ | p.2 ∈ (sel G x p.1).I}ᶜ ∩ {_p | a < 0}) := by
    ext p
    by_cases hp : p.2 ∈ (sel G x p.1).I
    · obtain ⟨h1, h2⟩ := D.sel_I.1 hp
      have h3 : (sel G x p.1).A p.2 = (x p.1).A p.2 := by
        unfold sel; rw [ite_eq_left h1]; exact ite_eq_left (by rw [D.int _ h1]; exact h2)
      show a < (sel G x p.1).A p.2 ↔ _
      rw [h3, D.lt_A h1 h2]
      constructor
      · rintro ⟨i, hi⟩; exact Or.inl ⟨hp, mem_iUnion.2 ⟨i, hi⟩⟩
      · rintro (h4 | h4)
        · obtain ⟨i, hi⟩ := mem_iUnion.1 h4.2; exact ⟨i, hi⟩
        · exact absurd hp h4.1
    · show a < (sel G x p.1).A p.2 ↔ _
      rw [h0 p hp]
      exact ⟨fun h4 => Or.inr ⟨hp, h4⟩, fun h4 => h4.elim (fun h5 => absurd h5.1 hp) fun h5 => h5.2⟩
  rw [this]
  refine (D.meas_I.inter (MeasurableSet.iUnion fun i => ?_)).union (D.meas_I.compl.inter (MeasurableSet.const _))
  exact (measurableSet_lt ((D.mT i).comp measurable_fst) measurable_snd).inter
    (measurableSet_lt measurable_const ((D.mS i).comp measurable_fst))

/-- The levels of the marks are dense. -/
theorem ldense {h : Ω} (hh : h ∈ G) (s : ℝ) : ∀ V ∈ 𝓝 s, ∃ i, T i h < Tu h ∧ S i h ∈ V := by
  intro V hV
  obtain ⟨t, ht, rfl⟩ : s ∈ (x h).A '' (x h).I := by rw [(D.phys h hh).2.2.2.2.2.2.1]; trivial
  rw [D.int h hh] at ht
  have h1 : ∀ᶠ r in 𝓝 t, (x h).A r ∈ V ∧ r < Tu h := ((D.cont_A hh ht).eventually hV).and (Iio_mem_nhds ht)
  obtain ⟨O, hO, hOo, htO⟩ := mem_nhds_iff.1 h1
  obtain ⟨_, h2, i, rfl⟩ := (D.tdense h hh).inter_open_nonempty O hOo ⟨t, htO⟩
  exact ⟨i, (hO h2).2, D.lev h hh i (hO h2).2 ▸ (hO h2).1⟩

theorem meas_act (i : ℕ) : MeasurableSet {h | T i h < Tu h} := measurableSet_lt (D.mT i) D.mTu

/-- **The driver.** -/
theorem meas_w : Measurable fun p : Ω × ℝ => (sel G x p.1).w p.2 := by
  have hse : ∀ h ∈ G, (sel G x h).w = (x h).w := fun h hh => by unfold sel; rw [ite_eq_left hh]; rfl
  have hsn : ∀ h ∉ G, (sel G x h).w = fun _ => 0 := fun h hh => by unfold sel; rw [ite_eq_right hh]; rfl
  refine (measurable_uncurry_of_continuous_of_measurable (u := fun s h => (sel G x h).w s) (fun h => ?_) fun s => ?_).comp
    measurable_swap
  · by_cases hh : h ∈ G
    · rw [hse h hh]; exact D.contw h hh
    · rw [hsn h hh]; exact continuous_const
  choose Q hQ hQe using fun s => exists_limit (a := fun h i => T i h < Tu h) D.meas_act D.mS D.mP s
  have hc : ∀ h ∈ G, ∀ s, Q s h = cis ((x h).w s) := fun h hh s =>
    hQe s h (fun s => cis ((x h).w s)) (Continuous.continuousAt (by have := D.contw h hh; unfold cis; fun_prop)) (D.cisw h hh) (D.ldense hh s)
  let b (h : Ω) : ℝ := if (Q 0 h).arg < 0 then (Q 0 h).arg + fullTurn else (Q 0 h).arg
  have hb : Measurable b := Measurable.ite (measurableSet_lt (Complex.measurable_arg.comp (hQ 0)) measurable_const)
    ((Complex.measurable_arg.comp (hQ 0)).add_const _) (Complex.measurable_arg.comp (hQ 0))
  have hl : Measurable fun h => N21_2Fin.liftInc (fun s => Q s h) 0 s := (N21_2Fin.measurable_liftInc 0 s).comp (measurable_pi_iff.2 hQ)
  have he : (fun h => (sel G x h).w s) = fun h => if h ∈ G then b h + N21_2Fin.liftInc (fun s => Q s h) 0 s else 0 := by
    funext h
    by_cases hh : h ∈ G
    · rw [ite_eq_left hh, hse h hh, funext (hc h hh), N21_2Fin.liftInc_cis (D.contw h hh)]
      have h1 : b h = (x h).w 0 := by
        show (if (Q 0 h).arg < 0 then (Q 0 h).arg + fullTurn else (Q 0 h).arg) = _
        obtain ⟨h2, h3⟩ := D.base h hh
        have h3 : (x h).w 0 < 2 * π := h3
        rw [hc h hh]
        have hp := Real.pi_pos
        rcases le_or_gt ((x h).w 0) π with h4 | h4
        · have h5 : (cis ((x h).w 0)).arg = (x h).w 0 := by
            unfold cis; rw [Complex.arg_exp_mul_I, toIocMod_eq_self]; constructor <;> linarith
          rw [h5]; exact ite_eq_right (not_lt.2 h2)
        · have h5 : (cis ((x h).w 0)).arg = (x h).w 0 - 2 * π := by
            unfold cis; rw [Complex.arg_exp_mul_I, ← toIocMod_sub, toIocMod_eq_self]; constructor <;> linarith
          rw [h5, ite_eq_left (by linarith)]
          show (x h).w 0 - 2 * π + 2 * π = _
          ring
      rw [h1]; ring
    · rw [ite_eq_right hh, hsn h hh]
  show Measurable fun h => (sel G x h).w s
  rw [he]
  exact Measurable.ite D.mG (hb.add hl) measurable_const

/-- **The force point.** -/
theorem meas_v : Measurable fun p : Ω × ℝ => (sel G x p.1).v p.2 := by
  have hse : ∀ h ∈ G, sel G x h = nrm (x h) := fun h hh => by unfold sel; rw [ite_eq_left hh]
  have hsn : ∀ h ∉ G, sel G x h = emp := fun h hh => by unfold sel; rw [ite_eq_right hh]
  refine (measurable_uncurry_of_continuous_of_measurable (u := fun s h => (sel G x h).v s) (fun h => ?_) fun s => ?_).comp
    measurable_swap
  · by_cases hh : h ∈ G
    · rw [hse h hh]; exact D.contv h hh
    · rw [hsn h hh]; exact continuous_const
  obtain ⟨Q, hQ, hQe⟩ := exists_limit (a := fun h i => T i h < Tu h) D.meas_act D.mS D.mΔ s
  have he : (fun h => (sel G x h).v s) = fun h => if h ∈ G then (sel G x h).w s - Q h else 0 := by
    funext h
    by_cases hh : h ∈ G
    · rw [ite_eq_left hh, hse h hh, hQe h (fun s => (x h).w s - (x h).v s) ((D.contw h hh).sub (D.contv h hh)).continuousAt (D.gap h hh) (D.ldense hh s)]
      show (x h).v s = (x h).w s - ((x h).w s - (x h).v s)
      ring
    · rw [ite_eq_right hh, hsn h hh]; rfl
  show Measurable fun h => (sel G x h).v s
  rw [he]
  exact Measurable.ite D.mG ((D.meas_w.comp (measurable_id.prodMk measurable_const)).sub hQ) measurable_const

end Rd
end IGBlueprint.Lib.N34_5FinMes

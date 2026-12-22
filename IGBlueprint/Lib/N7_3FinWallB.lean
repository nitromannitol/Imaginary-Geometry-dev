import IGBlueprint.Lib.N7_3FinLists
import IGBlueprint.Lib.N7_3FinConn
import IGBlueprint.Lib.N42_1FinMRoot

/-!
# Node 7.3: the walls form a standard Borel space

The values of a wall, the word of a pass and the next mark are measurable. A relation with a Borel
graph which is single-valued is a Borel function.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N7_3Fin

open IGBlueprint

/-- **A single-valued relation with a Borel graph is a Borel function.** -/
theorem exists_of_graph {X Y : Type} [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y]
    [StandardBorelSpace Y] [Nonempty Y] {G : Set (X × Y)} (hG : MeasurableSet G)
    (hu : ∀ x y y', (x, y) ∈ G → (x, y') ∈ G → y = y') :
    ∃ g : X → Y, Measurable g ∧ ∀ x y, (x, y) ∈ G → y = g x := by
  let ψ : X → Y := fun x => if h : ∃ y, (x, y) ∈ G then h.choose else Classical.arbitrary Y
  have h1 : ∀ p ∈ G, p.2 = ψ p.1 := by
    rintro ⟨x, y⟩ hp
    have h : ∃ y, (x, y) ∈ G := ⟨y, hp⟩
    simp only [ψ, dite_eq_left h]
    exact hu x y _ hp h.choose_spec
  obtain ⟨g, hg, h2⟩ := AeFactor.exists_factor (π := (Prod.fst : X × Y → X)) measurable_fst
    measurable_snd hG h1
  exact ⟨g, hg, fun x y hp => h2 (x, y) hp⟩

/-- A function which is measurable on a measurable set extends to a measurable function. -/
theorem exists_ext_on {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] [Nonempty Y] {E : Set X}
    (hE : MeasurableSet E) {f : X → Y} (h : Measurable fun x : E => f x) :
    ∃ g : X → Y, Measurable g ∧ ∀ x ∈ E, g x = f x := by
  obtain ⟨g, hg, h1⟩ := (MeasurableEmbedding.subtype_coe hE).exists_measurable_extend h fun _ => ‹_›
  exact ⟨g, hg, fun x hx => congrFun h1 ⟨x, hx⟩⟩

/-! ### Walls -/

theorem measurable_wall {Ω : Type} [MeasurableSpace Ω] {b : Ω → ℝ} {l : Ω → Marks} (hb : Measurable b)
    (hl : Measurable l) : Measurable fun ω => (⟨b ω, l ω⟩ : Wall) := measurable_comap_iff.2 (hb.prodMk hl)

theorem measurable_wallPair : Measurable fun u : Wall => (u.bottom, u.steps) := comap_measurable _

theorem measurable_bottom : Measurable Wall.bottom := measurable_fst.comp measurable_wallPair

theorem measurable_steps : Measurable Wall.steps := measurable_snd.comp measurable_wallPair

instance : StandardBorelSpace Marks := by
  have h1 : MeasurableSet {w : Word | w.left = []} := by
    have h2 : {w : Word | w.left = []} = {w | w.left.length = 0} := by
      ext w; simp
    rw [h2]
    exact measurable_len measurable_left (measurableSet_singleton 0)
  have : StandardBorelSpace {w : Word | w.left = []} := h1.standardBorel
  exact N8_1Fin.standardBorel_equiv
    { toFun := fun l => (⟨⟨[], l⟩, rfl⟩ : {w : Word | w.left = []})
      invFun := fun w => w.1.right
      left_inv := fun l => rfl
      right_inv := fun w => by
        obtain ⟨⟨l, r⟩, h⟩ := w
        have h' : l = [] := h
        subst h'
        rfl
      measurable_toFun := (measurable_word measurable_const measurable_id).subtype_mk
      measurable_invFun := measurable_right.comp measurable_subtype_coe }

instance : StandardBorelSpace Wall :=
  N8_1Fin.standardBorel_equiv
    { toFun := fun u : Wall => (u.bottom, u.steps)
      invFun := fun p => ⟨p.1, p.2⟩
      left_inv := fun u => rfl
      right_inv := fun p => rfl
      measurable_toFun := measurable_wallPair
      measurable_invFun := measurable_wall measurable_fst measurable_snd }

/-- **The values of a wall are jointly measurable.** -/
theorem measurable_val : Measurable fun p : Wall × ℝ => p.1.val p.2 := by
  simp_rw [val_eq]
  refine (measurable_bottom.comp measurable_fst).add (measurable_sum (Ω := Wall × ℝ)
    (measurable_steps.comp measurable_fst) (f := fun q => if q.2.1 ≤ q.1.2 then q.2.2 else 0) ?_)
  exact Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop)) (by fun_prop) measurable_const

theorem measurableSet_valid : MeasurableSet {u : Wall | u.valid} := by
  simp_rw [valid_iff]
  refine MeasurableSet.inter ?_ ?_
  · exact measurableSet_pairwise measurable_steps (r := {p | p.1.1 < p.2.1})
      (measurableSet_lt (by fun_prop) (by fun_prop))
  · exact measurableSet_forall_mem measurable_steps (P := {p | 0 < p.2.1})
      (measurableSet_lt (by fun_prop) (by fun_prop))

theorem measurableSet_nz : MeasurableSet {u : Wall | ∀ i, u.diff i ≠ 0} := by
  simp_rw [diff_iff]
  exact measurableSet_forall_mem measurable_steps (P := {p | p.2.2 ≠ 0})
    (measurableSet_eq_fun (by fun_prop) (by fun_prop)).compl

theorem measurable_change {g : ℝ → ℝ} (hg : Measurable g) : Measurable fun u : Wall => u.change g := by
  refine measurable_wall (hg.comp measurable_bottom) ?_
  have hp : Measurable fun p : Wall × ℝ => p.1.prior p.2 := by
    simp_rw [prior_eq]
    refine (measurable_bottom.comp measurable_fst).add (measurable_sum (Ω := Wall × ℝ)
      (measurable_steps.comp measurable_fst) (f := fun q => if q.2.1 < q.1.2 then q.2.2 else 0) ?_)
    exact Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) (by fun_prop) measurable_const
  refine measurable_map measurable_steps
    (g := fun q => (q.2.1, g (q.1.val q.2.1) - g (q.1.prior q.2.1))) ?_
  have h1 : Measurable fun q : Wall × (ℝ × ℝ) => (q.1, q.2.1) := by fun_prop
  exact (measurable_fst.comp measurable_snd).prodMk
    ((hg.comp (measurable_val.comp h1)).sub (hg.comp (hp.comp h1)))

theorem measurable_passWord (k : ℝ) (s : Side) : Measurable (passWord k s) := by
  have h1 : Measurable fun u : Wall => (u.change (fun x => -2 + x)).marks s := by
    have h2 := measurable_change (g := fun x => -2 + x) (by fun_prop)
    refine measurable_cons ?_ (measurable_const.prodMk (measurable_bottom.comp h2))
    exact measurable_map (measurable_steps.comp h2) (g := fun q => (s.sign * q.2.1, q.2.2))
      (by fun_prop)
  cases s
  · exact measurable_word h1 measurable_const
  · exact measurable_word measurable_const h1

/-! ### The next mark -/

theorem measurable_nextMark (s : Side) : Measurable fun w : Word => nextMark w s := by
  refine measurable_const.mul (measurable_of_Iio fun c => ?_)
  have hA := fun (Q : Set (ℝ × ℝ)) (hQ : MeasurableSet Q) =>
    (measurableSet_forall_mem (measurable_atSide s) (P := {p | p.2 ∉ Q})
      (measurable_snd hQ.compl)).compl
  have hq1 : MeasurableSet {m : ℝ × ℝ | 0 < s.sign * m.1} :=
    measurableSet_lt measurable_const (measurable_fst.const_mul _)
  have hq2 : MeasurableSet {m : ℝ × ℝ | |m.1| < c} :=
    measurableSet_lt (continuous_abs.measurable.comp measurable_fst) measurable_const
  have h1 := hA {m | 0 < s.sign * m.1} hq1
  have h2 := hA {m | 0 < s.sign * m.1 ∧ |m.1| < c} (hq1.inter hq2)
  have e : (fun w : Word => sInf (abs '' (w.sites s ∩ s.ray))) ⁻¹' Iio c =
      {w : Word | ∀ m ∈ w.atSide s, (w, m) ∈ {p : Word × (ℝ × ℝ) | p.2 ∉ {m : ℝ × ℝ | 0 < s.sign * m.1 ∧ |m.1| < c}}}ᶜ ∪
        ({w : Word | ∀ m ∈ w.atSide s, (w, m) ∈ {p : Word × (ℝ × ℝ) | p.2 ∉ {m : ℝ × ℝ | 0 < s.sign * m.1}}} ∩
          {_w | 0 < c}) := by
    ext w
    simp only [mem_preimage, mem_Iio, mem_union, mem_compl_iff, mem_ofPred_eq, mem_inter_iff, not_forall,
      not_not, exists_prop]
    have hb : BddBelow (abs '' (w.sites s ∩ s.ray)) := ⟨0, by rintro _ ⟨x, -, rfl⟩; exact abs_nonneg x⟩
    by_cases hE : (w.sites s ∩ s.ray).Nonempty
    · constructor
      · intro h
        obtain ⟨_, ⟨x, ⟨⟨b, hx⟩, hr⟩, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt (hE.image _) h
        exact Or.inl ⟨(x, b), hx, hr, hlt⟩
      · rintro (⟨m, hm, hr, hlt⟩ | ⟨h, -⟩)
        · exact (csInf_le hb ⟨m.1, ⟨⟨m.2, hm⟩, hr⟩, rfl⟩).trans_lt hlt
        · obtain ⟨x, ⟨b, hx⟩, hr⟩ := hE
          exact absurd hr (h (x, b) hx)
    · have hE' := not_nonempty_iff_eq_empty.1 hE
      rw [hE', image_empty, Real.sInf_empty]
      constructor
      · intro h
        refine Or.inr ⟨fun m hm hr => ?_, h⟩
        exact hE ⟨m.1, ⟨m.2, hm⟩, hr⟩
      · rintro (⟨m, hm, hr, -⟩ | ⟨-, h⟩)
        · exact absurd ⟨m.1, ⟨m.2, hm⟩, hr⟩ hE
        · exact h
  rw [e]
  exact h2.union ((MeasurableSet.of_compl h1).inter (MeasurableSet.const _))

theorem measurableSet_noSites (s : Side) : MeasurableSet {w : Word | w.sites s ∩ s.ray = ∅} := by
  have h1 := measurableSet_forall_mem (measurable_atSide s) (P := {p | ¬ 0 < s.sign * p.2.1})
    (measurableSet_lt measurable_const
      ((measurable_fst.comp measurable_snd).const_mul _)).compl
  convert h1 using 1
  ext w
  constructor
  · intro h m hm hr
    have : m.1 ∈ w.sites s ∩ s.ray := ⟨⟨m.2, hm⟩, hr⟩
    rw [show w.sites s ∩ s.ray = ∅ from h] at this
    exact this
  · intro h
    refine eq_empty_iff_forall_notMem.2 ?_
    rintro x ⟨⟨b, hb⟩, hr⟩
    exact h (x, b) hb hr

end IGBlueprint.Lib.N7_3Fin

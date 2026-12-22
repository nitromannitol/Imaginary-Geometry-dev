import IGBlueprint.Lib.N62_8FinStHit
import IGBlueprint.Lib.N62_8FinStMea

/-!
# Node 62.8: the hitting facts of almost every stage of a ready word

`ae_seg`: the path does not visit a stretch of constant weight at least `avoid k`. `ae_mark_high`, `ae_mark_low`: it does not
visit the marks in a stretch of constant weight, above `-2` and up to `-2`. The first two use the runs of the word with two more
marks at the origin, which gives the same path.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N62_8Fin

open IGBlueprint IGBlueprint.Lib.N6_3 IGBlueprint.Lib.N62_4 IGBlueprint.Lib.N42_1Fin InteractingSLE

variable {k : ℝ} {w : Word} {s : Side} {c d : ℚ}

/-- The weight is constant on the stretch `(c, d)`, read at the rational points. -/
def Flat (w : Word) (s : Side) (c d : ℚ) : Prop :=
  0 < c ∧ c < d ∧ ∀ r : ℚ, c < r → r < d → w.cum s r = w.cum s ((c + d) / 2 : ℚ)

theorem flat_real (h : Flat w s c d) : ∀ z ∈ Ioo (c : ℝ) d, w.cum s z = w.cum s ((c + d) / 2 : ℚ) := by
  classical
  intro z hz
  set x : Fin (w.atSide s).length → ℝ := fun i => |((w.atSide s).get i).1| with hx
  set S : Finset ℝ := insert (d : ℝ) ((Finset.univ.filter fun i => z < x i).image x) with hS
  have hne : S.Nonempty := Finset.insert_nonempty _ _
  have hm : z < S.min' hne := (Finset.lt_min'_iff S hne).2 fun y hy => by
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact hz.2
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hy
      exact (Finset.mem_filter.1 hi).2
  obtain ⟨r, h1, h2⟩ := exists_rat_btwn hm
  have h3 : (r : ℝ) < d := h2.trans_le (Finset.min'_le S _ (Finset.mem_insert_self _ _))
  rw [← h.2.2 r (by exact_mod_cast hz.1.trans h1) (by exact_mod_cast h3)]
  show (∑ i, if x i ≤ z then ((w.atSide s).get i).2 else 0) = ∑ i, if x i ≤ (r : ℝ) then ((w.atSide s).get i).2 else 0
  refine Finset.sum_congr rfl fun i _ => if_congr ⟨fun h => h.trans h1.le, fun h => ?_⟩ rfl rfl
  by_contra hlt
  exact absurd (Finset.min'_le S _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem x
    (Finset.mem_filter.2 ⟨Finset.mem_univ i, not_le.1 hlt⟩)))) (not_le.2 (lt_of_le_of_lt h h2))

/-- The closed stretch from `c` to `d` of the ray of the side `s`. -/
def seg (s : Side) (c d : ℚ) : Set ℂ := (fun y : ℝ => ((s.sign * y : ℝ) : ℂ)) '' Icc (c : ℝ) d

theorem isCompact_seg : IsCompact (seg s c d) :=
  isCompact_Icc.image (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))

theorem seeded_zero_right : ∃ j, (seeded w).xR j = 0 := site_right.1 ⟨0, List.mem_cons_self⟩

theorem seeded_zero_left : ∃ j, (seeded w).xL j = 0 := site_left.1 ⟨0, List.mem_cons_self⟩

theorem side_right {x : ℝ} (hw : w.ordered) (hx : x ∈ w.sites .right) : |x| = x := by
  obtain ⟨j, rfl⟩ := site_right.1 hx
  exact abs_of_nonneg (hw.2.2.2 j)

theorem side_left {x : ℝ} (hw : w.ordered) (hx : x ∈ w.sites .left) : |x| = -x := by
  obtain ⟨j, rfl⟩ := site_left.1 hx
  exact abs_of_nonpos (hw.2.1 j)

theorem ae_seg (hk : flowing k) (hw : w.ready) (hf : Flat w s c d) (hq : avoid k ≤ w.cum s ((c + d) / 2 : ℚ))
    {c' d' : ℚ} (hc : c < c') (hd : d' < d) : ∀ᵐ a ∂stageLaw k w, ∀ t : ℝ≥0, a.η t ∉ seg s c' d' := by
  have hgen : ∀ᵐ a ∂stageLaw k w, a.generated := (ae_coreSet hk hw).mono fun a h => (core_facts h).2.1.gen
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hf.1
  have hcc : (c : ℝ) < c' := by exact_mod_cast hc
  have hdd : (d' : ℝ) < d := by exact_mod_cast hd
  have ho := ordered_more hw.1
  refine miss_of_seeded hk.1 hw.1 hgen isCompact_seg fun e X hR => ?_
  obtain ⟨hXm, ⟨F, B, hE⟩, hae⟩ := hR
  have := hE.1
  have hη : ∀ᵐ ω ∂e.law, IsGeneratingTrace (fun t => (X ω).W t) (X ω).life (X ω).η := hae.mono fun ω h => h.2.1
  cases s with
  | right =>
    filter_upwards [evo_miss (η := fun ω => (X ω).η) hk.1 ho hE.2 hη seeded_zero_right hc0
      (fun z hz => (upTo_cum ho z).trans ((cum_more w _ z).trans (flat_real hf z hz))) hq] with ω h
    rintro _ ⟨y, hy, rfl⟩ t ht
    simpa [Side.sign] using h y ⟨hcc.trans_le hy.1, hy.2.trans_lt hdd⟩ t ht
  | left =>
    filter_upwards [evo_missL (η := fun ω => (X ω).η) hk.1 ho hE.2 hη seeded_zero_left hc0
      (fun z hz => (upToL_cum ho z).trans ((cum_more w _ z).trans (flat_real hf z hz))) hq] with ω h
    rintro _ ⟨y, hy, rfl⟩ t ht
    simpa [Side.sign] using h (-y) (by simpa using ⟨hcc.trans_le hy.1, hy.2.trans_lt hdd⟩) t ht

theorem ae_mark_high (hk : flowing k) (hw : w.ready) (hf : Flat w s c d) (hq : -2 < w.cum s ((c + d) / 2 : ℚ))
    {x : ℝ} (hx : x ∈ w.sites s) (hxc : |x| ∈ Ioo (c : ℝ) d) :
    ∀ᵐ a ∂stageLaw k w, ∀ t : ℝ≥0, a.η t ≠ (x : ℂ) := by
  have hgen : ∀ᵐ a ∂stageLaw k w, a.generated := (ae_coreSet hk hw).mono fun a h => (core_facts h).2.1.gen
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hf.1
  have ho := ordered_more hw.1
  have hq' : k / 2 - 4 < w.cum s ((c + d) / 2 : ℚ) := by linarith [hk.2]
  refine miss_of_seeded hk.1 hw.1 hgen (F := {(x : ℂ)}) isCompact_singleton fun e X hR => ?_
  obtain ⟨hXm, ⟨F, B, hE⟩, hae⟩ := hR
  have := hE.1
  have hη : ∀ᵐ ω ∂e.law, IsGeneratingTrace (fun t => (X ω).W t) (X ω).life (X ω).η := hae.mono fun ω h => h.2.1
  cases s with
  | right =>
    obtain ⟨j, hj⟩ := (site_right (w := seeded w)).1 (by obtain ⟨b, hb⟩ := hx; exact ⟨b, List.mem_cons_of_mem _ hb⟩)
    filter_upwards [evo_mark (η := fun ω => (X ω).η) hk.1 ho hE.2 hη seeded_zero_right hc0
      (fun z hz => (upTo_cum ho z).trans ((cum_more w _ z).trans (flat_real hf z hz))) hq hq'] with ω h
    rintro _ rfl t ht
    rw [← hj]
    exact h j (by rw [hj, ← side_right hw.1 hx]; exact hxc) t ht
  | left =>
    obtain ⟨j, hj⟩ := (site_left (w := seeded w)).1 (by obtain ⟨b, hb⟩ := hx; exact ⟨b, List.mem_cons_of_mem _ hb⟩)
    filter_upwards [evo_markL (η := fun ω => (X ω).η) hk.1 ho hE.2 hη seeded_zero_left hc0
      (fun z hz => (upToL_cum ho z).trans ((cum_more w _ z).trans (flat_real hf z hz))) hq hq'] with ω h
    rintro _ rfl t ht
    rw [← hj]
    exact h j (by rw [hj, ← side_left hw.1 hx]; exact hxc) t ht

/-- The path stays off the zeros of `f` before the end, read at the rational times. -/
def Off (a : Stage) (f : ℂ → ℝ) : Prop :=
  ∀ T : ℚ, (((T : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) < a.life → ¬ Near a T f

theorem measurableSet_near {Ω : Type} [MeasurableSpace Ω] {X : Ω → Stage} (hX : Measurable X) (T : ℚ)
    {f : Ω → ℂ → ℝ} (hf : Measurable fun p : Ω × ℂ => f p.1 p.2) :
    MeasurableSet {ω | Near (X ω) T (f ω)} := by
  refine measurableSet_setOfPred.2 (Measurable.forall fun n => Measurable.exists fun r => ?_)
  refine Measurable.and (measurable_const) (measurableSet_setOfPred.1 (measurableSet_lt ?_ measurable_const))
  exact hf.comp (measurable_id.prodMk ((PathMeasurable.measurable_eta_at _).comp hX))

theorem measurableSet_off {Ω : Type} [MeasurableSpace Ω] {X : Ω → Stage} (hX : Measurable X)
    {f : Ω → ℂ → ℝ} (hf : Measurable fun p : Ω × ℂ => f p.1 p.2) :
    MeasurableSet {ω | Off (X ω) (f ω)} := by
  refine measurableSet_setOfPred.2 (Measurable.forall fun T => ?_)
  exact (measurableSet_setOfPred.1 (measurableSet_lt measurable_const (PathMeasurable.measurable_life.comp hX))).imp
    (measurableSet_setOfPred.1 (measurableSet_near hX T hf)).not

theorem ae_mark_low (hk : flowing k) (hw : w.ready) (hf : Flat w s c d) (hq : w.cum s ((c + d) / 2 : ℚ) ≤ -2)
    {x : ℝ} (hx : x ∈ w.sites s) (hxc : |x| ∈ Ioo (c : ℝ) d) :
    ∀ᵐ a ∂stageLaw k w, Off a fun z => dist z (x : ℂ) := by
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hf.1
  have hco := ae_coreSet hk hw
  obtain ⟨e, X, hR, hX, hmap⟩ := N2_6.isStageLaw_stageLaw hk.1 hw.1
  have hm : MeasurableSet {a : Stage | Off a fun z => dist z (x : ℂ)} :=
    measurableSet_off (X := id) measurable_id (f := fun _ z => dist z (x : ℂ)) (measurable_snd.dist measurable_const)
  rw [← hmap] at hco ⊢
  refine (ae_map_iff hX hm).2 ?_
  obtain ⟨hXm, ⟨F, B, hE⟩, hae⟩ := hR
  have := hE.1
  have hη : ∀ᵐ ω ∂e.law, IsGeneratingTrace (fun t => (X ω).W t) (X ω).life (X ω).η := hae.mono fun ω h => h.2.1
  have key : ∀ᵐ ω ∂e.law, ∀ t : ℝ≥0, (t : ℝ≥0∞) < (X ω).life → (X ω).η t ≠ (x : ℂ) := by
    cases s with
    | right =>
      obtain ⟨j, rfl⟩ := site_right.1 hx
      filter_upwards [evo_low (η := fun ω => (X ω).η) hw.1 hE.2 hη hc0
        (fun z hz => (upTo_cum hw.1 z).trans (flat_real hf z hz)) hq] with ω h
      exact h j (by rw [← side_right hw.1 hx]; exact hxc)
    | left =>
      obtain ⟨j, rfl⟩ := site_left.1 hx
      filter_upwards [evo_lowL (η := fun ω => (X ω).η) hw.1 hE.2 hη hc0
        (fun z hz => (upToL_cum hw.1 z).trans (flat_real hf z hz)) hq] with ω h
      exact h j (by rw [← side_left hw.1 hx]; exact hxc)
  filter_upwards [key, ae_of_ae_map hX hco] with ω h1 h2
  exact (off_iff (core_facts h2).2.1.cont (continuous_id.dist continuous_const) fun _ => dist_nonneg).2
    fun t ht h0 => h1 t ht (dist_eq_zero.1 h0)

end IGBlueprint.Lib.N62_8Fin

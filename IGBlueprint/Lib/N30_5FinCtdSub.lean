import IGBlueprint.Lib.N30_5FinMovRead
import IGBlueprint.Lib.N29_2Reindex

/-!
# Node 30.5, `ContainedOf`: the complete rays of a run as a family

`part r e`: the family of the complete rays with the labels `e l`. Its record is read from the record of the run on the
samples on which these labels are completed (`part_Z`), and its integers are read from those of the run (`part_J`). By
the law of the family every charged displacement gives one of the lattice of the family (`charged`), and so
interpolations of these rays with bounded energy (`bounded_of`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N30_5FinCtd

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N30_5Fin IGBlueprint.Lib.N30_5FinMov
  IGBlueprint.Lib.N30_2Rec IGBlueprint.Lib.N30_3FinCo

variable {n m k : ℕ} {Ω : Type} [MeasurableSpace Ω] {d : Survey n} {P : Measure Ω} {r : SurveyRun d m Ω} {x : Ω}
  {e : Fin k → Fin n}

/-- The family of the complete rays with the labels `e l`. -/
abbrev part (r : SurveyRun d m Ω) (e : Fin k → Fin n) : SurveyRun (sub d e) k Ω :=
  famRun (sub d e) r.h fun x l => r.γ x (e l)

/-- Some labels are again a sample. -/
theorem part_samples (h : d.samples P r.h r.γ) (he : Function.Injective e) :
    (sub d e).samples P (part r e).h (part r e).γ :=
  ⟨h.1, h.2.1, h.2.2.1.imp id fun ⟨h1, a, b, h2, h3, h4, h5⟩ => ⟨fun _ => h1 _, a, b, h2, h3, h4,
    (range_comp_subset_range e d.θ).trans h5⟩, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, fun i => h.2.2.2.2.2.2.1 (e i),
    IGBlueprint.Lib.N29_2.independentOver_precomp_map h.2.2.2.2.2.2.2 e he (fun _ => id) fun _ => measurable_id⟩

/-- The value at a position. -/
def val (y : Charges m) (s : ℕ) : ℤ := if h : s < m then y ⟨s, h⟩ else 0

theorem val_eq (y : Charges m) (j : Fin m) : val y j = y j := dite_eq_left j.2

/-- Displacements of the complete rays, from the displacements of the requests. -/
def red [NeZero k] (U : Window) (τ : Pat n m) (e : Fin k → Fin n) (y : Charges m) : Charges k := fun l =>
  val y (sel τ (e l)) - if U = ⊤ then val y (sel τ (e 0)) else 0

theorem red_add [NeZero k] (U : Window) (τ : Pat n m) (e : Fin k → Fin n) (y y' : Charges m) :
    red U τ e (y + y') = red U τ e y + red U τ e y' := by
  have h : ∀ s, val (y + y') s = val y s + val y' s := fun s => by unfold val; split_ifs <;> simp
  funext l
  simp only [red, Pi.add_apply, h]
  split_ifs <;> ring

omit [MeasurableSpace Ω] in
theorem of_ful {τ : Pat n m} (hx : ful r x = τ) {l : Fin n} (hτ : ∃ i, τ i = (l, true)) :
    ∃ j, (r.s x j).label = l ∧ (r.s x j).atCut = .full := by
  obtain ⟨i, hi⟩ := hτ
  subst hx
  unfold ful at hi
  rw [Prod.mk.injEq, decide_eq_true_eq] at hi
  exact ⟨i, hi⟩

omit [MeasurableSpace Ω] in
/-- The record of the family is read from the record of the run. -/
theorem part_Z [NeZero n] [NeZero k] {τ : Pat n m} (hx : ful r x = τ) (hτ : ∀ l, ∃ i, τ i = (e l, true)) :
    pick m e (r.Z x) = (part r e).Z x := by
  rw [pick_eq fun l => of_ful hx (hτ l)]
  exact (famZ_eq (r := part r e) (x := x)).symm

omit [MeasurableSpace Ω] in
/-- The integers of the family are read from those of the run. -/
theorem part_J [NeZero k] {τ : Pat n m} (hx : ful r x = τ) (hτ : ∀ l, ∃ i, τ i = (e l, true)) :
    red d.b.U τ e (r.J x) = (part r e).J x := by
  have h1 : ∀ l, val (r.J x) (sel τ (e l)) = fidx r x (e l) - r.origin x := fun l => by
    obtain ⟨j, h2, h3, h4⟩ := sel_spec (of_ful hx (hτ l))
    rw [← hx, h2, val_eq, show r.J x j = _ from ite_eq_left (active_full h4), ← h3]
    unfold fidx Request.index
    rw [h4]
  funext l
  have h5 : (part r e).J x l = fidx r x (e l) - (part r e).origin x := famJ_eq (r := part r e) (x := x) l
  unfold red
  rw [h5, h1, h1]
  by_cases hU : d.b.U = ⊤
  · have h6 : (part r e).origin x = fidx r x (e 0) :=
      origin_at (i := (0 : Fin k)) hU _ _ (by show RayCut.full ≠ .seed; simp) fun j hj => absurd hj (by simp)
    rw [ite_eq_left hU, h6]; ring
  · rw [ite_eq_right hU, show (part r e).origin x = 0 from ite_eq_right hU]
    have h7 : r.origin x = 0 := ite_eq_right hU
    rw [h7]; ring

/-- **Charged displacements of the run give charged displacements of the family.** -/
theorem charged [NeZero n] [NeZero k] (hF : FamilyLaw) (hs : d.samples P r.h r.γ) (ho : d.ordinary) (he : Function.Injective e)
    {P₁ : Measure Ω} (hP₁ : P₁ ≤ P) {K : Reports n → Measure (Charges m)} (hK : Given P₁ r.Z r.J K) (hKm : Measurable K)
    {τ : Pat n m} (hτ : ∀ l, ∃ i, τ i = (e l, true)) : ∀ᵐ x ∂P₁, ful r x = τ → ∀ a, K (r.Z x) {r.J x + a} ≠ 0 →
      red d.b.U τ e a ∈ (part r e).lattice x ((part r e).stages x) := by
  have h1 : (part r e).terminalLaw P := hF (sub d e) P (part r e).h (part r e).γ (part_samples hs he) ho
  have e1 : P.restrict (part r e).positive = P :=
    Measure.restrict_eq_self_of_ae_mem (ae_of_all _ fun x => ⟨0, by show RayCut.full ≠ .seed; simp⟩)
  unfold SurveyRun.terminalLaw at h1
  simp only [e1] at h1
  obtain ⟨L, hL, hLl⟩ := h1
  obtain ⟨L', hLm, -, hLe, hL'⟩ := exists_version hL
  have h2 := ae_pos hL' hLm
  have hp : ∀ y : Charges m, MeasurableSet {w : Reports n | fulZ m w = τ → L' (pick m e w) {red d.b.U τ e y} ≠ 0} := fun y => by
    have h3 : MeasurableSet {w : Reports n | fulZ m w = τ} := measurable_fulZ (measurableSet_singleton τ)
    have h4 : MeasurableSet {w : Reports n | L' (pick m e w) {red d.b.U τ e y} = 0} :=
      ((measurable_mass hLm _).comp (measurable_pick e)) (measurableSet_singleton 0)
    have h5 : {w : Reports n | fulZ m w = τ → L' (pick m e w) {red d.b.U τ e y} ≠ 0} =
        {w | fulZ m w = τ}ᶜ ∪ {w | L' (pick m e w) {red d.b.U τ e y} = 0}ᶜ := by
      ext w; simp only [mem_ofPred_eq, mem_union, mem_compl_iff]; tauto
    rw [h5]; exact h3.compl.union h4.compl
  have h3 := ae_mass hK hKm (p := fun w y => fulZ m w = τ → L' (pick m e w) {red d.b.U τ e y} ≠ 0) hp
    (ae_mono hP₁ (h2.mono fun x hx hh => by
      rw [fulZ_eq] at hh
      rw [part_Z hh hτ, part_J hh hτ]; exact hx))
  filter_upwards [h3, ae_mono hP₁ hLl, ae_mono hP₁ hLe] with x h4 h5 h6 hx a ha
  have h7 := h4 _ ha (by rw [fulZ_eq]; exact hx)
  rw [part_Z hx hτ, red_add, part_J hx hτ, h6] at h7
  exact (h5.2.1 _).1 (pos_iff_ne_zero.2 h7)

omit [MeasurableSpace Ω] in
/-- **Interpolations of the complete rays with bounded energy.** -/
theorem bounded_of [NeZero k] (H : Smp r x) {τ : Pat n m} (hx : ful r x = τ) (hτ : ∀ l, ∃ i, τ i = (e l, true))
    (hτ' : ∀ i, (τ i).2 = true → ∃ l, e l = (τ i).1) {a : Charges m} (ha : a ∈ r.free x)
    (h : red d.b.U τ e a ∈ (part r e).lattice x ((part r e).stages x)) :
    ∃ C : ℝ, ∀ j, ∃ g : LQGMetric.MarkovZB.zsSub (d.b.U : Set ℂ), energy (points d.b.U) g.1 ≤ C ∧
      ∀ i, (r.s x i).atCut = .full → ∀ y ∈ r.stages x j i, ∀ᶠ y' in 𝓝 y, g.1 y' = a i := by
  have Hp : Smp (part r e) x := ⟨fun l => H.rg (e l), fun _ => trivial, fun l => H.seeds (e l)⟩
  obtain ⟨-, h1, C, hC⟩ := h
  have hCj : ∀ j, plateCost d.b.U ((part r e).stages x j) (red d.b.U τ e a) ≤ C := fun j => hC ⟨j, rfl⟩
  refine ⟨C + 1 + 1, fun j => ?_⟩
  obtain ⟨q, ⟨g, hg, rfl⟩, hq⟩ := exists_lt_of_csInf_lt (s := {q | ∃ g, plateValues d.b.U ((part r e).stages x j)
    (red d.b.U τ e a) g ∧ q = energy (points d.b.U) g}) (let ⟨g, hg⟩ := h1 j; ⟨_, g, hg, rfl⟩) ((hCj j).trans_lt (lt_add_one C))
  set c : ℤ := if d.b.U = ⊤ then val a (sel τ (e 0)) else 0 with hc
  have h2 : ∃ g', plateValues d.b.U ((part r e).stages x j) (fun l => val a (sel τ (e l))) g' ∧
      energy (points d.b.U) g' ≤ C + 1 + 1 := by
    by_cases hU : d.b.U = ⊤
    · obtain ⟨g', h3, h4⟩ := plate_shift (a := fun l => val a (sel τ (e l))) hU (fun l => stage_cpt Hp j l) (c := c)
        (fun l _ => by show _ = val a (sel τ (e l)) - c + c; ring) hg one_pos
      exact ⟨g', h3, h4.trans (by linarith)⟩
    · have h3 : (fun l => val a (sel τ (e l))) = red d.b.U τ e a := by
        funext l; unfold red; rw [ite_eq_right hU, sub_zero]
      exact ⟨g, by rw [h3]; exact hg, by linarith⟩
  obtain ⟨g', h3, h4⟩ := h2
  refine ⟨pz h3, h4, fun i hi y hy => ?_⟩
  obtain ⟨l, hl⟩ := hτ' i (by rw [← hx]; exact decide_eq_true hi)
  have hl' : e l = (r.s x i).label := by rw [hl, ← hx]; rfl
  have h5 : y ∈ (part r e).stages x j l := by
    rw [stage_full hi] at hy
    rw [show (part r e).stages x j l = (Ray.geometry d.b.U (d.z (e l)) (r.γ x (e l)) j).finiteTrace from
      fam_stage (r := part r e) l j, hl']
    exact hy
  obtain ⟨j', h6, h7, h8⟩ := sel_spec (of_ful hx (hτ l))
  have h9 : val a (sel τ (e l)) = a i := by
    rw [← hx, h6, val_eq]
    exact ha.2.1 _ _ (same_label H (active_full h8) (active_full hi) (h7.trans hl'))
  have h10 := plate_near h3 h5
  rw [h9] at h10
  exact h10

end IGBlueprint.Lib.N30_5FinCtd

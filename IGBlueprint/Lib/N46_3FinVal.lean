import IGBlueprint.Lib.N46_3FinRee
import IGBlueprint.Lib.N34_5FinAsmO
import IGBlueprint.Lib.N34_5FinEdgBase

/-!
# Node 46.3: the observations of the survey

`Zc`: the observation at a visit. `Env.old`: the observation at an earlier visit. `Env.read_hst`: the history before a visit.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N46_3Fin

open scoped IGBlueprint.Lib.N46_2Fin

open IGBlueprint IGBlueprint.Lib.N2_3
open IGBlueprint.Lib.N46_2Fin (Sight out outer Rec pinned)
open IGBlueprint.Lib.N34_5Fin (rec_ac rec_map rec_congr meas_opt meas_some meas_none)
open IGBlueprint.Lib.N34_5Fin.Rea (rec_comp)
open IGBlueprint.Lib.N30_4Fin (Recovers.trans Recovers.pair)

section General

variable {Ω X Y A B : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace A] [MeasurableSpace B] {Q : Measure Ω}

/-- A variable on an event which is known. -/
theorem rec_if {F : Ω → X} {G : Ω → Y} {E : Set Ω} (hE : NullMeasurableSet E Q) (hF : AEMeasurable F Q) (h : Recovers (Q.restrict E) F G)
    {S : Set X} (hS : MeasurableSet S) (hES : ∀ᵐ x ∂Q, x ∈ E ↔ F x ∈ S) : Recovers Q F fun x => if x ∈ E then some (G x) else none := by
  obtain ⟨-, f, hf, hfe⟩ := h
  refine ⟨hF, fun y => if y ∈ S then some (f y) else none, Measurable.ite hS (meas_some.comp hf) measurable_const, ?_⟩
  filter_upwards [hES, (ae_restrict_iff'₀ hE).1 hfe] with x h1 h2
  by_cases h3 : x ∈ E
  · rw [ite_eq_left h3, ite_eq_left (h1.1 h3), h2 h3]
  · rw [ite_eq_right h3, ite_eq_right fun h => h3 (h1.2 h)]

/-- The value at the first index. -/
theorem meas_find {q : ℕ → A → Prop} (hq : ∀ n, MeasurableSet {a | q n a}) {f : ℕ → A → B} (hf : ∀ n, Measurable (f n)) (b : B) :
    Measurable fun a => if h : ∃ n, q n a then f (Nat.find h) a else b := by
  intro S hS
  have e : (fun a => if h : ∃ n, q n a then f (Nat.find h) a else b) ⁻¹' S =
      (⋃ n, ({a | q n a} ∩ ⋂ m : Fin n, {a | q m a}ᶜ) ∩ f n ⁻¹' S) ∪ ((⋂ n, {a | q n a}ᶜ) ∩ {_a | b ∈ S}) := by
    ext a
    by_cases h : ∃ n, q n a
    · have h1 : (if h : ∃ n, q n a then f (Nat.find h) a else b) = f (Nat.find h) a := dite_eq_left h
      constructor
      · intro h2
        rw [mem_preimage, h1] at h2
        exact Or.inl (mem_iUnion.2 ⟨Nat.find h, ⟨Nat.find_spec h, mem_iInter.2 fun m => Nat.find_min h m.2⟩, h2⟩)
      · rintro (h2 | h2)
        · obtain ⟨n, ⟨h3, h4⟩, h5⟩ := mem_iUnion.1 h2
          have h6 : Nat.find h = n := (Nat.find_eq_iff h).2 ⟨h3, fun m hm => mem_iInter.1 h4 ⟨m, hm⟩⟩
          rw [mem_preimage, h1, h6]; exact h5
        · obtain ⟨n, hn⟩ := h
          exact absurd hn (mem_iInter.1 h2.1 n)
    · have h1 : (if h : ∃ n, q n a then f (Nat.find h) a else b) = b := dite_eq_right h
      constructor
      · intro h2
        rw [mem_preimage, h1] at h2
        exact Or.inr ⟨mem_iInter.2 fun n hn => h ⟨n, hn⟩, h2⟩
      · rintro (h2 | h2)
        · obtain ⟨n, ⟨h3, h4⟩, h5⟩ := mem_iUnion.1 h2
          exact absurd ⟨n, h3⟩ h
        · rw [mem_preimage, h1]; exact h2.2
  rw [e]
  exact (MeasurableSet.iUnion fun n => ((hq n).inter (MeasurableSet.iInter fun m : Fin n => (hq (m : ℕ)).compl)).inter (hf n hS)).union
    ((MeasurableSet.iInter fun n => (hq n).compl).inter (MeasurableSet.const _))

end General

variable {K : ℝ} {p : Seed} {z : ℕ → ℂ} {i j : ℕ}

/-- The record depends on the time of the visit only. -/
theorem rcd_tm {g : WPField p.r} (e : tm K p z i g = tm K p z j g) : rcd K p z i g = rcd K p z j g := by
  have d : dom K p z i g = dom K p z j g := by unfold dom; rw [e]
  have n : pin K p z i g = pin K p z j g := by unfold pin; rw [d]
  have k : kept K p z i g = kept K p z j g := by unfold kept; rw [e]
  unfold rcd
  rw [e, d, n, k]

theorem hst_eq {g : WPField p.r} (h : g ∈ act K p z j) {t : ℝ} (ht : tm K p z j g = t) : hst K p z t g = some (rcd K p z j g) := by
  have H : ∃ i, g ∈ act K p z i ∧ tm K p z i g = t := ⟨j, h, ht⟩
  unfold hst
  rw [dite_eq_left H, rcd_tm (H.choose_spec.2.trans ht.symm)]

/-- The observation at a visit. -/
def Zc (K : ℝ) (p : Seed) (z : ℕ → ℂ) (j : ℕ) (g : WPField p.r) : ℝ × Option Rec × CircleWord :=
  (tm K p z j g, some (rcd K p z j g), wrd K p z j g)

theorem Z_eq {g : WPField p.r} (h : g ∈ act K p z j) : (srv K p z).Z j g = Zc K p z j g := by
  show (tm K p z j g, hst K p z (tm K p z j g) g, wrd K p z j g) = _
  rw [hst_eq h rfl]; rfl

/-- The record in the observation. -/
def dat (y : ℝ × Option Rec × CircleWord) : Rec := y.2.1.elim default id

theorem meas_dat : Measurable dat := by
  have h : Measurable fun o : Option Rec => o.elim (default : Rec) id := meas_opt measurable_id
  exact h.comp (measurable_fst.comp measurable_snd)

namespace Env

variable (E : Env K p z)
include E

theorem Z_ae (j : ℕ) : ∀ᵐ g ∂(sight K p z).law j, (srv K p z).Z j g = Zc K p z j g := (E.at_ae j).mono fun _ h => Z_eq h.act

theorem read_Zc (i j : ℕ) : Recovers (nu K p z i j) (rcd K p z i) (Zc K p z j) := by
  have h := E.read_rcd i j
  exact Recovers.pair (rec_comp (G := rcd K p z j) (f := fun q : Rec => q.1) h measurable_fst)
    (Recovers.pair (rec_comp (G := rcd K p z j) (f := some) h meas_some) (E.read_wrd i j))

theorem read_Zs (j : ℕ) : Recovers ((sight K p z).law j) (rcd K p z j) (Zc K p z j) := nu_self (K := K) (p := p) (z := z) j ▸ E.read_Zc j j

theorem read_back (j : ℕ) : Recovers ((sight K p z).law j) (Zc K p z j) (rcd K p z j) :=
  ⟨N34_5Fin.Recovers.meas (E.read_Zs j), dat, meas_dat, ae_of_all _ fun _ => rfl⟩

/-- **The observation at an earlier visit.** -/
theorem old (i j : ℕ) : Recovers ((sight K p z).law i) (rcd K p z i)
    fun g => if g ∈ Er K p z i j then some (Zc K p z j g, pin K p z j g - pin K p z i g) else none := by
  have h0 : Measurable fun q : Rec => q.2.2.1 j := (measurable_pi_apply j).comp (measurable_fst.comp (measurable_snd.comp measurable_snd))
  have e : ((sight K p z).law i).restrict (Er K p z i j) = nu K p z i j := Measure.restrict_restrict_of_subset fun _ h => h.1
  refine rec_if ((E.er_null i j).mono_ac Measure.restrict_le_self.absolutelyContinuous) (E.rcd_aem i) (e ▸ Recovers.pair (E.read_Zc i j) (E.read_diff i j))
    (h0 meas_none).compl ((E.at_ae i).mono fun g h => ?_)
  show g ∈ Er K p z i j ↔ kept K p z i g j ≠ none
  unfold kept
  by_cases h1 : g ∈ act K p z j ∧ tm K p z j g ≤ tm K p z i g
  · rw [ite_eq_left h1]; exact ⟨fun _ => Option.some_ne_none _, fun _ => ⟨h.act, h1⟩⟩
  · rw [ite_eq_right h1]; exact ⟨fun h2 => absurd h2.2 h1, fun h2 => absurd rfl h2⟩

/-- **The history before a visit.** -/
theorem read_hst (i : ℕ) (t : ℝ) : ∃ G : Rec → Option Rec, Measurable G ∧
    ∀ᵐ g ∂(sight K p z).law i, t ≤ tm K p z i g → G (rcd K p z i g) = hst K p z t g := by
  choose hm F hF hFe using fun j => E.old i j
  let q : ℕ → Rec → Prop := fun j y => F j y ∈ some '' {y : (ℝ × Option Rec × CircleWord) × ℤ | y.1.1 = t}
  have hq : ∀ j, MeasurableSet {y | q j y} := fun j =>
    hF j (MeasurableSpace.measurableSet_generateFrom (mem_insert_of_mem _
      ⟨_, (measurable_fst.comp measurable_fst) (measurableSet_singleton t), rfl⟩))
  let f : ℕ → Rec → Option Rec := fun j y => (F j y).elim none fun y => y.1.2.1
  have hf : ∀ j, Measurable (f j) := fun j => by
    have : Measurable fun o : Option ((ℝ × Option Rec × CircleWord) × ℤ) => o.elim (none : Option Rec) fun y => y.1.2.1 :=
      meas_opt (measurable_fst.comp (measurable_snd.comp measurable_fst))
    exact this.comp (hF j)
  refine ⟨_, meas_find hq hf none, ?_⟩
  filter_upwards [E.at_ae i, ae_all_iff.2 hFe] with g o h1 ht
  have key : ∀ j, q j (rcd K p z i g) ↔ g ∈ act K p z j ∧ tm K p z j g = t := fun j => by
    show F j (rcd K p z i g) ∈ _ ↔ _
    rw [h1 j]
    constructor
    · rintro ⟨y, hy, hy'⟩
      by_cases h5 : g ∈ Er K p z i j
      · rw [ite_eq_left h5] at hy'
        obtain rfl := Option.some_injective _ hy'
        exact ⟨h5.2.1, hy⟩
      · rw [ite_eq_right h5] at hy'
        exact absurd hy' (by simp)
    · rintro ⟨h2, h3⟩
      have h5 : g ∈ Er K p z i j := ⟨o.act, h2, h3 ▸ ht⟩
      rw [ite_eq_left h5]
      exact ⟨_, h3, rfl⟩
  by_cases H : ∃ j, q j (rcd K p z i g)
  · rw [dite_eq_left H]
    obtain ⟨h2, h3⟩ := (key _).1 (Nat.find_spec H)
    rw [hst_eq h2 h3]
    show (F _ (rcd K p z i g)).elim none _ = _
    rw [h1, ite_eq_left (show g ∈ Er K p z i (Nat.find H) from ⟨o.act, h2, h3 ▸ ht⟩)]; rfl
  · rw [dite_eq_right H]
    unfold hst
    rw [dite_eq_right fun ⟨j, hj⟩ => H ⟨j, (key j).2 hj⟩]

end Env

end IGBlueprint.Lib.N46_3Fin

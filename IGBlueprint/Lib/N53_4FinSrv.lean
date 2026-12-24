import IGBlueprint.Lib.N53_4FinRcd
import IGBlueprint.Lib.N46_3FinSrv

/-!
# Node 53.4: the observations of the survey

`Zc`: the observation at a visit. `Sur.law_eq`: the law at a visit is that of 53.1. `Sur.old`: the observation at an earlier visit.
`Sur.read_hst`: the history before a visit.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real NNReal Classical

namespace IGBlueprint.Lib.N53_4Fin

open scoped IGBlueprint.Lib.N46_2Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N34_5Fin (rec_ac rec_map rec_congr meas_none meas_opt meas_some)
open IGBlueprint.Lib.N34_5Fin.Rea (rec_comp)
open IGBlueprint.Lib.N30_4Fin (Recovers.trans Recovers.pair)
open IGBlueprint.Lib.N46_3Fin (dat meas_dat meas_find)

variable {K : ℝ} {G : HGraph} {p : Seed} {z : SeedList} {i j l : ℕ} {h : WPField p.r}

/-- The record depends on the time of the visit only. -/
theorem rc_time (e : (lowVisits K G p z).time h i = (lowVisits K G p z).time h j) : rc K G p z i h = rc K G p z j h := by
  have c : (lowVisits K G p z).past h i = (lowVisits K G p z).past h j := by unfold ConeVisits.past; rw [e]
  have t : (lowVisits K G p z).outside h i = (lowVisits K G p z).outside h j := by unfold ConeVisits.outside ConeVisits.target; rw [c]
  have k : (lowVisits K G p z).kept i h = (lowVisits K G p z).kept j h := by unfold ConeVisits.kept ConeVisits.prior; rw [e]
  unfold rc record'
  rw [c, t, k]

theorem Fil.rc_tm (H : Fil K G p z h) (hi : h ∈ (lowVisits K G p z).visited i) (hj : h ∈ (lowVisits K G p z).visited j)
    (e : tm K G p z i h = tm K G p z j h) : rc K G p z i h = rc K G p z j h :=
  rc_time (le_antisymm ((H.prior_iff hj hi).1 e.le).2 ((H.prior_iff hi hj).1 e.ge).2)

theorem Fil.hst_eq (H : Fil K G p z h) (hj : h ∈ (lowVisits K G p z).visited j) {t : ℝ} (ht : tm K G p z j h = t) :
    hst K G p z t h = some (rc K G p z j h) := by
  have X : ∃ i, h ∈ (lowVisits K G p z).visited i ∧ tm K G p z i h = t := ⟨j, hj, ht⟩
  unfold hst
  rw [dite_eq_left X]
  exact congrArg some (H.rc_tm X.choose_spec.1 hj (X.choose_spec.2.trans ht.symm))

/-- The word at a visit. -/
def wrd (K : ℝ) (G : HGraph) (p : Seed) (z : SeedList) (j : ℕ) (h : WPField p.r) : CircleWord :=
  CircleWord.reciprocal (two K G p z j h).2.1 (two K G p z j h).2.2 (p.exteriorSeed K).ρ

/-- The observation at a visit. -/
def Zc (K : ℝ) (G : HGraph) (p : Seed) (z : SeedList) (j : ℕ) (h : WPField p.r) : ℝ × Option Rec × CircleWord :=
  (tm K G p z j h, some (rc K G p z j h), wrd K G p z j h)

theorem Z_eq (A : At K G p z j h) : (srv K G p z).Z j h = Zc K G p z j h := by
  show (tm K G p z j h, hst K G p z (tm K G p z j h) h, wrd K G p z j h) = _
  rw [A.fil.hst_eq A.act rfl]; rfl

namespace Sur
variable (S : Sur K G p z) (V : ViewStep)
include S

theorem act_ae (j : ℕ) : (srv K G p z).active j =ᵐ[wpField p.r] (lowVisits K G p z).visited j :=
  S.fil.mono fun _ H => propext H.visit.1

/-- **The law at a visit.** -/
theorem law_eq (j : ℕ) : (srv K G p z).law (wpField p.r) j = Qi K G p z j := Measure.restrict_congr_set (S.act_ae j)

theorem Z_ae (j : ℕ) : ∀ᵐ h ∂Qi K G p z j, (srv K G p z).Z j h = Zc K G p z j h := (S.at_ae j).mono fun _ A => Z_eq A

include V in
theorem read_wrd (i j : ℕ) : Recovers (nu K G p z i j) (rc K G p z i) (wrd K G p z j) :=
  rec_comp (G := two K G p z j) (f := fun x : ℝ × ℝ × ℝ => CircleWord.reciprocal x.2.1 x.2.2 (p.exteriorSeed K).ρ) (S.read_two V i j)
    ((N34_5Fin.Rea.meas_recip (p.exteriorSeed K).ρ).comp measurable_snd)

include V in
theorem read_Zc (i j : ℕ) : Recovers (nu K G p z i j) (rc K G p z i) (Zc K G p z j) :=
  Recovers.pair (S.read_tm i j) (Recovers.pair (rec_comp (G := rc K G p z j) (f := some) (S.read_rec i j) meas_some) (S.read_wrd V i j))

include V in
theorem read_Zs (j : ℕ) : Recovers (Qi K G p z j) (rc K G p z j) (Zc K G p z j) := nu_self (K := K) (G := G) (p := p) (z := z) j ▸ S.read_Zc V j j

include V in
theorem read_back (j : ℕ) : Recovers (Qi K G p z j) (Zc K G p z j) (rc K G p z j) :=
  ⟨N34_5Fin.Recovers.meas (S.read_Zs V j), dat, meas_dat, ae_of_all _ fun _ => rfl⟩

include V in
/-- **The observation at an earlier visit.** -/
theorem old (i j : ℕ) : Recovers (Qi K G p z i) (rc K G p z i)
    fun h => if h ∈ Er K G p z i j then some (Zc K G p z j h, (lowVisits K G p z).pin h j - (lowVisits K G p z).pin h i) else none :=
  S.earlier (Recovers.pair (S.read_Zc V i j) (S.read_diff i j))

include V in
/-- **The history before a visit.** -/
theorem read_hst (i : ℕ) (t : ℝ) : ∃ F : Rec → Option Rec, Measurable F ∧
    ∀ᵐ h ∂Qi K G p z i, t ≤ tm K G p z i h → F (rc K G p z i h) = hst K G p z t h := by
  choose hm F hF hFe using fun j => S.old V i j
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
  filter_upwards [S.at_ae i, ae_all_iff.2 hFe] with g o h1 ht
  have key : ∀ j, q j (rc K G p z i g) ↔ g ∈ (lowVisits K G p z).visited j ∧ tm K G p z j g = t := fun j => by
    show F j (rc K G p z i g) ∈ _ ↔ _
    rw [h1 j]
    constructor
    · rintro ⟨y, hy, hy'⟩
      by_cases h5 : g ∈ Er K G p z i j
      · rw [ite_eq_left h5] at hy'
        obtain rfl := Option.some_injective _ hy'
        exact ⟨h5.2.1, hy⟩
      · rw [ite_eq_right h5] at hy'
        exact absurd hy' (by simp)
    · rintro ⟨h2, h3⟩
      have h5 : g ∈ Er K G p z i j := o.er h2 (h3 ▸ ht)
      rw [ite_eq_left h5]
      exact ⟨_, h3, rfl⟩
  by_cases H : ∃ j, q j (rc K G p z i g)
  · rw [dite_eq_left H]
    obtain ⟨h2, h3⟩ := (key _).1 (Nat.find_spec H)
    rw [o.fil.hst_eq h2 h3]
    show (F _ (rc K G p z i g)).elim none _ = _
    rw [h1, ite_eq_left (show g ∈ Er K G p z i (Nat.find H) from o.er h2 (h3 ▸ ht))]; rfl
  · rw [dite_eq_right H]
    unfold hst
    rw [dite_eq_right fun ⟨j, hj⟩ => H ⟨j, (key j).2 hj⟩]

end Sur

end IGBlueprint.Lib.N53_4Fin

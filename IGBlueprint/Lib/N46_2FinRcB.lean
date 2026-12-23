import IGBlueprint.Lib.N46_2FinRcA
import IGBlueprint.Lib.N46_2FinSiE
import IGBlueprint.Lib.N46_2FinCar

/-!
# Node 46.2: the record determines the exterior record (`RecordStep`)

The past is `mk` of its area and its path in area; the domain is read from the kept pair of the label itself; the change of the pin of an
earlier label is read from the field outside, at the pin of the domain of that label.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real ENNReal Classical

namespace IGBlueprint.Lib.N46_2Fin

open IGBlueprint IGBlueprint.Lib

theorem read_res {B : Window} (T : PlaneField) {φ : PlaneTest} (h : tsupport φ ⊆ points B) : (⟨B, restrictField B T⟩ : Patch).read φ = T φ := by
  show (if tsupport φ ⊆ points B then restrictField B T (asTest B φ) else 0) = _
  rw [ite_eq_left h, res_apply]
  congr 1
  let φ' : Test B := ⟨φ, φ.contDiff, φ.hasCompactSupport, h⟩
  have h1 := Classical.epsilon_spec (p := fun χ : Test B => ∀ w, χ w = φ w) ⟨φ', fun _ => rfl⟩
  exact N26_1Fin.test_ext fun w => (up_apply _ w).trans (h1 w)

theorem pinInt_shift {r : ℝ} (hr : 0 < r) {i : ℕ} (hi : 0 < (pinBasis i).2) (h : PlaneField) (k : ℤ) :
    pinInt r i (shift h (k * r)) = pinInt r i h - k := by
  have h1 := (pinInt_spec hr hi h (k + pinInt r i (shift h (k * r)))).1 (by
    have := (pinInt_spec hr hi (shift h (k * r)) _).2 rfl
    rw [N25_2Pin.shift_shift] at this
    have e : ((k + pinInt r i (shift h (k * r)) : ℤ) : ℝ) * r = k * r + pinInt r i (shift h (k * r)) * r := by
      push_cast; ring
    rw [e]; exact this)
  omega

theorem pin_supp {B : Window} (hB : (points B).Nonempty) : tsupport (pinTest (pinIx B)) ⊆ points B := by
  have e : ((pinTest (pinIx B) : PlaneTest) : ℂ → ℝ) = unitTest (disk (pinIx B)) := funext (pinTest_coe _)
  rw [e]
  exact (unitTest (disk (pinIx B))).tsupport_subset.trans (subset_closure.trans (good_pin hB).2.1.2)

theorem out_mono {U V : Window} (h : U ≤ V) : points (out V) ⊆ points (out U) := by
  show interior _ ⊆ interior _
  exact interior_mono (compl_subset_compl.2 h)

/-- The change of the pin of the label `j`, from the record. -/
def chg (R : Rdr) (r : ℝ) (j : ℕ) (q : Rec) : Option ℤ :=
  if q.2.2.1 j = none then none else
    some (-⌊q.2.2.2.read (pinTest (pinIx (out (R.read j ((q.2.2.1 j).getD default))))) / r⌋)

theorem meas_chg (R : Rdr) (r : ℝ) (j : ℕ) : Measurable (chg R r j) := by
  have h1 : Measurable fun q : Rec => q.2.2.1 j := (measurable_pi_apply j).comp (measurable_fst.comp (measurable_snd.comp measurable_snd))
  have h2 : Measurable fun q : Rec => pinIx (out (R.read j ((q.2.2.1 j).getD default))) :=
    measurable_pinIx.comp (measurable_out.comp ((R.mr j).comp ((measurable_get default).comp h1)))
  have h3 : Measurable fun q : Rec => q.2.2.2 := measurable_snd.comp (measurable_snd.comp measurable_snd)
  have h4 : Measurable fun q : Rec => q.2.2.2.read (pinTest (pinIx (out (R.read j ((q.2.2.1 j).getD default))))) :=
    meas_at (f := fun (k : ℕ) (q : Rec) => q.2.2.2.read (pinTest k)) (fun k => (N2_3.measurable_patch_read (pinTest k)).comp h3) h2
  exact Measurable.ite (h1 measurableSet_isNone) measurable_const (N21_3.measurable_some_comp (h4.div_const r).floor.neg)

theorem Hits.changes {Ω : Type} {p : Seed} {d : ConeVisits p Ω} {R : Rdr} {x : Ω} (H : Hits d R x) (hp : p.good) {i : ℕ}
    (hi : x ∈ d.visited i) (j : ℕ) : chg R p.r j (record' d i x) = d.changes i x j := by
  have hr := N21_2.seed_r_pos hp
  show (if d.kept i x j = none then none else some (-⌊(outer (d.h x) (d.outside x i)).read
    (pinTest (pinIx (out (R.read j ((d.kept i x j).getD default))))) / p.r⌋)) = _
  unfold ConeVisits.kept ConeVisits.changes
  by_cases hj : d.prior x j i
  · rw [ite_eq_left hj, ite_eq_left hj, ite_eq_right (Option.some_ne_none _), Option.getD_some, H.read j _ hj.1]
    have hs : (points (out (d.target x j))).Nonempty := by
      have := H.con.site j ((H.ev j).2 hj.1)
      rwa [H.dom hj.1] at this
    have hle : d.target x i ≤ d.target x j := by
      have := H.con.mono i j ((H.ev i).2 hi) ((H.pr hi j).2 hj)
      rwa [H.dom hj.1, H.dom hi] at this
    congr 1
    rw [show (outer (d.h x) (d.outside x i)).read (pinTest (pinIx (out (d.target x j)))) = _ from
      read_res _ ((pin_supp hs).trans (out_mono hle))]
    show pinInt p.r (pinIx (out (d.target x j))) (shift (d.h x).rep (exteriorIndex (d.h x) (d.outside x i) * p.r)) = _
    rw [pinInt_shift hr (good_pin hs).1, ← index_eq hr hs]
    rfl
  · rw [ite_eq_right hj, ite_eq_right hj, ite_eq_left rfl]

/-- **`RecordStep`.** -/
theorem recordStep : RecordStep := by
  intro Ω _ K p P d hK ha ht S hS hR i
  have hp : p.good := hK.2.2.1
  obtain ⟨R, hH⟩ := hits_of d ha ht
  obtain ⟨F, hF, hF'⟩ := exists_mk
  obtain ⟨h1, f, hf, h2⟩ := hS.dom i
  have hlaw : (d.event P i).map d.h = S.law i := by
    unfold ConeVisits.event Sight.law
    rw [← ha.2.1.2]
    exact law_carry ha.2.1.1 (by rw [ha.2.1.2]; exact hS.event i) (hR.mono fun x h => (h i).1)
  have hh : AEMeasurable d.h (d.event P i) := ha.2.1.1.restrict
  have hV : ∀ᵐ x ∂d.event P i, x ∈ d.visited i := by
    have hn : NullMeasurableSet (d.visited i) P := by
      have h3 : NullMeasurableSet (d.h ⁻¹' S.E i) P := null_pre ha.2.1.1 (by rw [ha.2.1.2]; exact hS.event i)
      exact h3.congr (hR.mono fun x h => propext (h i).1.symm)
    exact ae_restrict_mem₀ hn
  have hRQ : ∀ᵐ x ∂d.event P i, _ := ae_restrict_of_ae hR
  have hHQ : ∀ᵐ x ∂d.event P i, _ := ae_restrict_of_ae hH
  have h2' : ∀ᵐ x ∂d.event P i, f (S.Z i (d.h x)) = S.U i (d.h x) := ae_of_ae_map hh (by rw [hlaw]; exact h2)
  refine ⟨?_, fun q => (F (q.1, q.2.1), f q, fun j => chg R p.r j q, q.2.2.2), ?_, ?_⟩
  · refine ((hlaw.symm ▸ h1 : AEMeasurable (S.Z i) ((d.event P i).map d.h)).comp_aemeasurable hh).congr ?_
    filter_upwards [hV, hRQ] with x a b
    exact (((b i).2 a).2).symm
  · exact (hF.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk (hf.prodMk
      ((measurable_pi_iff.2 fun j => meas_chg R p.r j).prodMk (measurable_snd.comp (measurable_snd.comp measurable_snd))))
  · filter_upwards [hV, hRQ, hHQ, h2'] with x a b H e
    have hb := (b i).2 a
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    · exact mk_past hF' ha.2.2.2.2.1 H.fill (first_mem _ _) (lab_pos H.fill a)
    · show f (record' d i x) = d.target x i
      rw [hb.2, e, hb.1]
    · exact funext fun j => H.changes hp a j
    · rfl

end IGBlueprint.Lib.N46_2Fin

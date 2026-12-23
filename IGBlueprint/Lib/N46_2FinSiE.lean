import IGBlueprint.Lib.N46_2FinSiD
import IGBlueprint.Lib.N46_2FinCrB

/-!
# Node 46.2: the sight reads the sample (`SightStep`)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real ENNReal Classical

namespace IGBlueprint.Lib.N46_2Fin

open IGBlueprint IGBlueprint.Lib

variable {Ω : Type} {p : Seed} (d : ConeVisits p Ω)

theorem win_sub {A : Set ℂ} : points (win A) ⊆ A := interior_subset

theorem target_off (x : Ω) (i : ℕ) {w : ℂ} (hw : pt w ∈ (d.past x i).trace) : w ∉ points (d.target x i) := fun h =>
  connectedComponentIn_subset _ _ (win_sub h : w ∈ pt ⁻¹' zeroComponent (d.past x i).trace) hw

/-- The tests at a sample point. -/
structure Hits (R : Rdr) (x : Ω) : Prop where
  fill : (d.path x).cellFilling d.z
  hit : ∀ i n j, R.hit i j (d.test x i n j) = true ↔ x ∈ d.visited i ∧ j = d.chosen x i + n
  off : ∀ i n, x ∈ d.visited i → let a := regularArms p (d.liftField x n) (d.logarithm i (d.chosen x i+n))
    range a.1.pos ∪ range a.2.pos ⊆ (d.past x i).finiteTrace
  read : ∀ i n, x ∈ d.visited i → R.read i (d.success x i n) = d.target x i
  le : ∀ i n j, x ∈ d.visited i → x ∈ d.visited j → (R.le j i (d.success x j n,d.success x i n) = true ↔ d.time x j ≤ d.time x i)

theorem hits_of [MeasurableSpace Ω] {P : Measure Ω} (ha : d.admissible P) (ht : d.tested P) : ∃ R : Rdr, ∀ᵐ x ∂P, Hits d R x := by
  obtain ⟨hit, read, le, mh, mr, ml, -, h⟩ := ht
  refine ⟨⟨hit, read, le, mh, mr, ml⟩, ?_⟩
  filter_upwards [h, ha.2.2.2.2.2.2] with x h1 h2
  exact ⟨h2, fun i n => (h1 i n).1, fun i n hi => ((h1 i n).2 hi).1, fun i n hi => ((h1 i n).2 hi).2.1, fun i n j hi hj => ((h1 i n).2 hi).2.2 j hj⟩

namespace Hits

variable {d} {R : Rdr} {x : Ω} (H : Hits d R x)
include H

local notation "Y" => fam p d.z (d.h x)

theorem ev (i : ℕ) : Y ∈ R.ev i ↔ x ∈ d.visited i := by
  constructor
  · rintro ⟨m, hm⟩; exact ((H.hit i 0 (zz m)).1 hm).1
  · intro h
    refine ⟨zz.symm (d.chosen x i), (H.hit i 0 _).2 ⟨h, ?_⟩⟩
    rw [Equiv.apply_symm_apply, add_zero]

theorem ch {i : ℕ} (hi : x ∈ d.visited i) : R.ch i Y = d.chosen x i := by
  have h1 : (Y) ∈ R.ev i := (H.ev i).2 hi
  have h2 : R.ok i Y (sInf {m | R.ok i Y m}) := Nat.sInf_mem (s := {m | R.ok i Y m}) h1
  have h3 := ((H.hit i 0 _).1 h2).2
  rwa [add_zero] at h3

theorem su {i : ℕ} (hi : x ∈ d.visited i) (n : ℤ) : R.su i n Y = d.success x i n := by
  unfold Rdr.su; rw [H.ch hi]; rfl

theorem dom {i : ℕ} (hi : x ∈ d.visited i) : R.dom i Y = d.target x i := by
  unfold Rdr.dom; rw [H.su hi]; exact H.read i 0 hi

theorem pr {i : ℕ} (hi : x ∈ d.visited i) (j : ℕ) : R.pr i Y j ↔ d.prior x j i := by
  unfold Rdr.pr ConeVisits.prior
  rw [H.ev j]
  refine and_congr_right fun hj => ?_
  rw [H.su hi, H.su hj]; exact H.le i 0 j hi hj

theorem past_sub {i j : ℕ} (h : d.prior x j i) : (d.past x j).trace ⊆ (d.past x i).trace := by
  have h1 : (d.past x j).trace = pre (d.path x) (d.time x j) := pre_part _ (first_mem _ _)
  have h2 : (d.past x i).trace = pre (d.path x) (d.time x i) := pre_part _ (first_mem _ _)
  rw [h1, h2]; exact pre_mono _ h.2

theorem con : R.Con Y (pos p d.z (d.h x)) where
  one i n j := by
    refine (H.hit i n j).trans ?_
    rw [H.ev i]
    exact and_congr_right fun hi => by rw [H.ch hi]
  rd i n hi := by
    have h := (H.ev i).1 hi
    rw [H.su h, H.dom h]; exact H.read i n h
  lo i j n hi hj := by
    have h := (H.ev i).1 hi
    have h' := (H.ev j).1 hj
    rw [H.su h, H.su h', H.su h, H.su h', H.le i n j h h', H.le i 0 j h h']
  self i hi := by
    have h := (H.ev i).1 hi
    exact (H.pr h i).2 ⟨h, le_rfl⟩
  mono i j hi hj := by
    have h := (H.ev i).1 hi
    have h1 := (H.pr h j).1 hj
    rw [H.dom h, H.dom h1.1]
    show interior _ ⊆ interior _
    exact interior_mono (preimage_mono (connectedComponentIn_mono _ (compl_subset_compl.2 (H.past_sub h1))))
  trans i j k hi hj hk := by
    have h := (H.ev i).1 hi
    have h1 := (H.pr h j).1 hj
    have h2 := (H.pr h1.1 k).1 hk
    exact (H.pr h k).2 ⟨h2.1, h2.2.trans h1.2⟩
  site i hi := by
    have h := (H.ev i).1 hi
    rw [H.dom h]
    have h1 := first_mem (d.path x) (pt (d.z i))
    obtain ⟨w, hw⟩ := H.fill.2.2.2.2.2.2.2 0 (d.time x i) le_rfl (lab_pos H.fill h) h1.2
    refine ⟨w, ?_⟩
    show w ∈ interior (points (d.target x i))ᶜ
    refine interior_mono (fun v hv => ?_) hw
    exact target_off d x i hv
  off i j n q hi hj := by
    have h := (H.ev i).1 hi
    have h1 := (H.pr h j).1 hj
    have h2 := H.off j n h1.1
    rw [H.dom h, H.ch h1.1]
    exact ⟨target_off d x i (H.past_sub h1 (h2 (Or.inl ⟨_, rfl⟩))), target_off d x i (H.past_sub h1 (h2 (Or.inr ⟨_, rfl⟩)))⟩

/-- The record of the sight is the record of the sample. -/
theorem record (hz : DenseRange d.z) (h0 : ∀ i, d.z i ≠ 0) {i : ℕ} (hi : x ∈ d.visited i) :
    record' d i x = (sgt p d.z R).Z i (d.h x) := by
  obtain ⟨-, h2, h3⟩ := pastStep (d.path x) d.z hz h0 H.fill i hi
  have hpr : ∀ k, x ∈ d.visited k → R.pr k Y = fun j => d.z j ∈ (d.path x).finiteTrace ∧
      (d.path x).firstTime {pt (d.z j)} ≤ (d.path x).firstTime {pt (d.z k)} := fun k hk => funext fun j => propext (H.pr hk j)
  have harea : ∀ k, x ∈ d.visited k → sphericalArea (hull d.z fun j => d.z j ∈ (d.path x).finiteTrace ∧
      (d.path x).firstTime {pt (d.z j)} ≤ (d.path x).firstTime {pt (d.z k)}) = area d.z R Y k := fun k hk => by
    unfold area; rw [hpr k hk]
  refine Prod.ext (h2.trans (harea i hi)) (Prod.ext (h3.trans ?_) (Prod.ext ?_ ?_))
  · show _ = areaPath d.z (R.pr i Y) (area d.z R Y) i
    rw [hpr i hi]
    exact areaPath_congr (harea i hi) fun j hj => harea j hj.1
  · funext j
    show (if d.prior x j i then _ else _) = keep R (d.h x) Y i j
    unfold keep
    by_cases hj : d.prior x j i
    · rw [ite_eq_left hj, ite_eq_left ((H.pr hi j).2 hj), H.su hj.1, H.dom hj.1]; rfl
    · rw [ite_eq_right hj, ite_eq_right fun h => hj ((H.pr hi j).1 h)]
  · show outer _ _ = outer _ (out (R.dom i Y))
    rw [H.dom hi]; rfl

end Hits

/-- **`SightStep`.** -/
theorem sightStep : SightStep := by
  intro Ω _ K p P d hK ha ht
  obtain ⟨R, hR⟩ := hits_of d ha ht
  have hq : p.q < 4 := by
    rw [hK.2.1]; unfold dual; rw [div_lt_iff₀ (by linarith [hK.1])]; linarith [hK.1]
  have hp : p.good := hK.2.2.1
  refine ⟨sgt p d.z R, sgt_good hp hq (ae_con d.z R hp hq ha.2.1 (hR.mono fun x H => H.con)), ?_⟩
  filter_upwards [hR] with x H i
  exact ⟨(H.ev i).symm, fun hi => ⟨(H.dom hi).symm, H.record ha.2.2.2.2.1 ha.2.2.2.2.2.1 hi⟩⟩

end IGBlueprint.Lib.N46_2Fin

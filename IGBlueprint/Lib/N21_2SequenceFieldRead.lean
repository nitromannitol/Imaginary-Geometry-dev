import IGBlueprint.Lib.N21_2CutSequence
import IGBlueprint.Lib.N21_2PullRestrict
import IGBlueprint.Lib.N21_2WindowMarginal

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N21_2
open IGBlueprint IGBlueprint.Lib LQGMetric

def physicalAt (p : Seed) (s : ℝ) (V : Window) (x : PlaneRay×DiskField) : Fld V :=
  pullAdd V (x.1.jCoord s) (x.1.chartTerm p s) x.2

def sequenceField (p : Seed) (n : ℕ) (x : EntranceSequence) :=
  anchorField p.r (entranceAnchorAt n) (physicalAt p (-(n:ℝ)) (entranceWindow n) (sequenceCut n x))

theorem physicalAt_restrict {p : Seed} {s : ℝ} {V W : Window}
    (hWV : W≤V) {x : PlaneRay×DiskField} (he : x.1.generated)
    (hV : points V⊆x.1.exterior s) :
    restrictField W (physicalAt p s V x)=physicalAt p s W x :=
  exterior_pull_restrict he p s hWV hV x.2

theorem restrict_anchor_entrance_le (p : Seed) (hp : p.good) {n m : ℕ} (hnm : n ≤ m)
    (g : Fld (entranceWindow m)) :
    restrictField (entranceWindow n) (anchorField p.r (entranceAnchorAt m) g)=
      anchorField p.r (entranceAnchorAt n) (restrictField (entranceWindow n) g) := by
  have hE : asTest (entranceWindow m) (entranceAnchorAt n)=entranceAnchorAt m := by
    ext z
    rw [asTest_apply_of_le (entranceWindow_mono hnm)]
    unfold entranceAnchorAt
    rw [asTest_apply_of_le (entranceWindow_mono (Nat.zero_le n)),asTest_apply_of_le (entranceWindow_mono (Nat.zero_le m))]
  rw [← hE,anchorField_restrict (entranceWindow_mono hnm)]

/-- The actual disk-cut sequence gives a compatible sequence of
measurable physical field lifts on the deterministic exhaustion. -/
theorem exists_sequence_field_read (p : Seed) (hp : p.good)
    {P : Measure EntranceSequence} [IsProbabilityMeasure P]
    (hQ : ∀ n,(P.map (sequenceCut n)).map Prod.fst=p.rayLaw)
    (hTrans : ∀ᵐ x∂P,∀ n,(x (n+1)).1=(x n).1 ∧
        (x n).2=shift (((sequenceCut n x).1.inward (-((n+1:ℕ):ℝ))).rechart p.a p.σ p.b 1 (x (n+1)).2)
          (normalHeight p (((sequenceCut n x).1.inward (-((n+1:ℕ):ℝ))).W 1))) :
    ∃ F : EntranceSequence→∀ n,Fld (entranceWindow n),Measurable F ∧
      (∀ᵐ x∂P,∀ n,F x n=sequenceField p n x) ∧
      (∀ᵐ x∂P,∀ n,restrictField (entranceWindow n) (F x (n+1))=F x n) := by
  have hr := seed_r_pos hp
  have hm (n : ℕ) : AEMeasurable (sequenceField p n) P :=
    (measurable_anchorField p.r (entranceAnchorAt n)).comp_aemeasurable
      ((aemeasurable_exterior_pull hp (hQ n) (-(n:ℝ)) (entranceWindow n) (fun e he=>entranceWindow_subset_exterior he n)).comp_measurable (measurable_sequenceCut n))
  let f (n : ℕ) := (hm n).mk (sequenceField p n)
  let F (x : EntranceSequence) (n : ℕ) := f n x
  have hFm : Measurable F := Measurable.of_eval fun n=>(hm n).measurable_mk
  have hEq : ∀ᵐ x∂P,∀ n,F x n=sequenceField p n x := ae_all_iff.2 fun n=>(hm n).ae_eq_mk.symm
  have hPL := N21_3.rayLaw_planeLaw p hp
  have hg (n : ℕ) : ∀ᵐ x∂P,(sequenceCut n x).1.generated := by
    have h := ae_of_ae_map measurable_fst.aemeasurable ((hQ n).symm ▸ hPL.2.1)
    exact ae_of_ae_map (measurable_sequenceCut n).aemeasurable (h.mono fun _ h=>h.1)
  refine ⟨F,hFm,hEq,?_⟩
  filter_upwards [hEq,hTrans,ae_all_iff.2 hg] with x hx hT hgen
  intro n
  rw [hx,hx]
  unfold sequenceField
  rw [restrict_anchor_entrance_le p hp (Nat.le_succ n),
    physicalAt_restrict (entranceWindow_mono (Nat.le_succ n)) (hgen (n+1)) (entranceWindow_subset_exterior (hgen (n+1)) (n+1))]
  let e := (sequenceCut n x).1
  have he : (sequenceCut (n+1) x).1=e := congrArg decodePlane (hT n).1
  have hgen' : e.generated := hgen n
  let s : ℝ := -((n+1:ℕ):ℝ)
  have ht : s+((1:ℝ≥0):ℝ)=-(n:ℝ) := by dsimp [s];push_cast;ring
  have hV : points (entranceWindow n)⊆e.exterior (s+((1:ℝ≥0):ℝ)) := by rw [ht];exact entranceWindow_subset_exterior hgen' n
  have hPull := exterior_pull_step hgen' p s 1 (entranceWindow n) hV (x (n+1)).2
  rw [ht] at hPull
  obtain ⟨k,hk⟩ := normalTurn_int ((e.inward s).W 1)
  have hheight : normalHeight p ((e.inward s).W 1)=-(k:ℝ)*p.r := by
    unfold normalHeight;rw [hk];field_simp [Real.pi_ne_zero]
  change anchorField p.r (entranceAnchorAt n) (pullAdd (entranceWindow n)
      ((sequenceCut (n+1) x).1.jCoord s) ((sequenceCut (n+1) x).1.chartTerm p s) (x (n+1)).2)=
    anchorField p.r (entranceAnchorAt n) (pullAdd (entranceWindow n) (e.jCoord (-(n:ℝ))) (e.chartTerm p (-(n:ℝ))) (x n).2)
  rw [he,(hT n).2,hheight,exterior_pull_shift hgen' p (-(n:ℝ)) (entranceWindow n)
    (entranceWindow_subset_exterior hgen' n),hPull]
  apply anchorField_congr hr (mass_entranceAnchorAt n)
  exact ⟨-k,by simp⟩

end IGBlueprint.Lib.N21_2

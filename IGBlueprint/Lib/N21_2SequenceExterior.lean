import IGBlueprint.Lib.N21_2SequenceFieldRead

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N21_2
open IGBlueprint IGBlueprint.Lib LQGMetric

theorem plane_exterior_antitone (e : PlaneRay) : Antitone e.exterior := by
  intro s t hst z hz
  exact N21_3.unboundedComp_anti (N21_3.trace_mono e hst) hz

/-- The compatibility is valid on any physical window surviving
until the later cut, with any common unit-mass anchoring test. -/
theorem sequence_cut_anchor_eq (p : Seed) (hp : p.good) (x : EntranceSequence)
    (hgen : ∀ n,(sequenceCut n x).1.generated)
    (hT : ∀ n,(x (n+1)).1=(x n).1 ∧
        (x n).2=shift (((sequenceCut n x).1.inward (-((n+1:ℕ):ℝ))).rechart p.a p.σ p.b 1 (x (n+1)).2)
          (normalHeight p (((sequenceCut n x).1.inward (-((n+1:ℕ):ℝ))).W 1)))
    {V : Window} {φ : Test V} (hφ : mass φ=1) (n m : ℕ) (hnm : n ≤ m)
    (hV : points V⊆(sequenceCut n x).1.exterior (-(n:ℝ))) :
    anchorField p.r φ (physicalAt p (-(m:ℝ)) V (sequenceCut m x))=
    anchorField p.r φ (physicalAt p (-(n:ℝ)) V (sequenceCut n x)) := by
  have hr := seed_r_pos hp
  have he (k : ℕ) : (sequenceCut (k+1) x).1=(sequenceCut k x).1 := congrArg decodePlane (hT k).1
  have he' (k : ℕ) (hk : n ≤ k) : (sequenceCut k x).1=(sequenceCut n x).1 := by
    induction k,hk using Nat.le_induction with
    | base => rfl
    | succ k hk ih => exact (he k).trans ih
  induction m,hnm using Nat.le_induction with
  | base => rfl
  | succ m hnm ih =>
    rw [← ih]
    let e := (sequenceCut m x).1
    let s : ℝ := -((m+1:ℕ):ℝ)
    have ht : s+((1:ℝ≥0):ℝ)=-(m:ℝ) := by dsimp [s];push_cast;ring
    have hmV : points V⊆e.exterior (-(m:ℝ)) := by
      dsimp [e]
      rw [he' m hnm]
      apply hV.trans
      exact plane_exterior_antitone _ (by exact_mod_cast neg_le_neg (show (n:ℝ) ≤ m by exact_mod_cast hnm))
    have hVs : points V⊆e.exterior (s+((1:ℝ≥0):ℝ)) := ht.symm ▸ hmV
    have hPull := exterior_pull_step (hgen m) p s 1 V hVs (x (m+1)).2
    rw [ht] at hPull
    obtain ⟨k,hk⟩ := normalTurn_int ((e.inward s).W 1)
    have hheight : normalHeight p ((e.inward s).W 1)=-(k:ℝ)*p.r := by
      unfold normalHeight;rw [hk];field_simp [Real.pi_ne_zero]
    change anchorField p.r φ (pullAdd V ((sequenceCut (m+1) x).1.jCoord s)
      ((sequenceCut (m+1) x).1.chartTerm p s) (x (m+1)).2)=
      anchorField p.r φ (pullAdd V (e.jCoord (-(m:ℝ))) (e.chartTerm p (-(m:ℝ))) (x m).2)
    rw [he m,(hT m).2,hheight,exterior_pull_shift (hgen m) p (-(m:ℝ)) V hmV,hPull]
    apply anchorField_congr hr hφ
    exact ⟨-k,by simp⟩

end IGBlueprint.Lib.N21_2

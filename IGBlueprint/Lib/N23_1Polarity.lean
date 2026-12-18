import IGBlueprint.Lib.N23_1Chordal
import InteractingSLE.Spec.Supplement.G12Low

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N23_1
open IGBlueprint InteractingSLE

/-- The cumulative weight at any positive real point is the filtered sum
of all right marks up to that point; the analogous left formula uses the
absolute radius. -/
theorem cum_right_le {w : Word} (hw : w.ordered) {y : ℝ} (hy : 0 ≤ y) :
    w.cum .right |y| = ∑ i ∈ Finset.univ.filter (fun i => w.xR i ≤ y), w.ρR i := by
  rw [Finset.sum_filter,abs_of_nonneg hy]
  change (∑ i : Fin w.right.length, if |w.xR i| ≤ y then w.ρR i else 0) = _
  exact Finset.sum_congr rfl fun i _ => by rw [abs_of_nonneg (hw.2.2.2 i)]

theorem cum_left_ge {w : Word} (hw : w.ordered) {y : ℝ} (hy : y ≤ 0) :
    w.cum .left |y| = ∑ i ∈ Finset.univ.filter (fun i => y ≤ w.xL i), w.ρL i := by
  rw [Finset.sum_filter,abs_of_nonpos hy]
  change (∑ i : Fin w.left.length, if |w.xL i| ≤ -y then w.ρL i else 0) = _
  refine Finset.sum_congr rfl fun i _ => if_congr ?_ rfl rfl
  rw [abs_of_nonpos (hw.2.1 i),neg_le_neg_iff]

/-- Every predetermined nonseed real point is polar for a legal chordal
word with `0 < κ < 4`. The zero-weight seed marks are inserted by equality
of the actual chordal laws. The existing G12 theorem then applies even
at a specified active force point, with the correct cumulative threshold. -/
theorem ae_chordal_real_point_polar {k : ℝ} {w : Word} (hk : flowing k) (hw : w.legal)
    {y : ℝ} (hy : y ≠ 0) : ∀ᵐ c ∂chordal k w, y ∉ c.realTrace := by
  rw [← N6_3.chordal_more hk.1 hw.1]
  let u := N6_3.seeded w
  have hu : u.legal := N6_3.legal_more hw
  obtain ⟨e,X,⟨-,⟨F,B,hE⟩,hgen⟩,hXm,hlaw⟩ : IsStageLaw k u (stageLaw k u) :=
    Classical.epsilon_spec (StageLaw.exists_isStageLaw hk.1 hu.1)
  haveI : IsProbabilityMeasure e.law := hE.1
  have hη : ∀ᵐ ω ∂e.law, IsGeneratingTrace (fun t => (X ω).W t) (X ω).life (X ω).η :=
    hgen.mono fun _ h => h.2.1
  have hζ : ∀ᵐ ω ∂e.law, (X ω).life = ⊤ :=
    Theorem14.GW0.ae_lifetime_eq_top_of_neg_two_lt hu.1 (N6_3.leftAdm hu) (N6_3.rightAdm hu) hE.2
  have hcrit : crit k < -2 := by unfold crit; linarith [hk.2]
  have hsum : crit k < u.cum (if 0 < y then .right else .left) |y| :=
    hcrit.trans (hu.2 _ _ (abs_nonneg y))
  have hpol : ∀ᵐ ω ∂e.law, ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ (X ω).life → (X ω).η t ≠ (y : ℂ) := by
    by_cases hy' : 0 < y
    · have hsum' : crit k < u.cum .right |y| := by simpa only [if_pos hy'] using hsum
      rw [cum_right_le hu.1 hy'.le] at hsum'
      exact Supp7.G12Low.ae_trace_ne_right_of_exists hk.1 hk.2 hu.1 hE.2 hη hy'
        ⟨⟨0,Nat.zero_lt_succ _⟩,hy'⟩ hsum'
    · have hy'' : y < 0 := lt_of_le_of_ne (le_of_not_gt hy') hy
      have hsum' : crit k < u.cum .left |y| := by simpa only [if_neg hy'] using hsum
      rw [cum_left_ge hu.1 hy''.le] at hsum'
      exact Supp7.G12Low.ae_trace_ne_left_of_exists hk.1 hk.2 hu.1 hE.2 hη hy''
        ⟨⟨0,Nat.zero_lt_succ _⟩,hy''⟩ hsum'
  have hp : AEMeasurable Stage.path (e.law.map X) := by
    rw [hlaw]
    exact PathMeasurable.aemeasurable_path hk.1 hu.1
  have hch : chordal k u = e.law.map (Stage.path ∘ X) := by
    unfold chordal
    rw [← hlaw,AEMeasurable.map_map_of_aemeasurable hp hXm]
  change ∀ᵐ c ∂chordal k u, realPt y ∉ c.trace
  have hm : MeasurableSet {c : Curve | realPt y ∉ c.trace} := (N17_2Ends.isClosed_mem_trace (realPt y)).measurableSet.compl
  rw [hch,ae_map_iff (hp.comp_aemeasurable hXm) hm]
  filter_upwards [hζ,hgen,hpol] with ω hζ hG hpol
  intro hy'
  obtain ⟨t,ht⟩ := exists_tip_of_realTrace hG.2 hζ hy'
  exact hpol t (by rw [hζ]; exact le_top) ht

/-- The entire chordal clause of 23.1, with the target fixed before sampling. -/
theorem chordal_clause {p : Seed} (hp : p.good) (hq : p.q < 4) :
    ∀ s : Side, ∀ x ∈ insert (0 : ℝ) s.ray,
      let L := chordal p.q (.one s x p.ρ)
      (∀ᵐ c ∂L, c.Simple ∧ (avoid p.q ≤ p.ρ → c.realTrace = {0})) ∧
      ∀ y : ℝ, y ≠ 0 → ∀ᵐ c ∂L, y ∉ c.realTrace := by
  intro s x hx
  exact ⟨ae_chordal_one_simple_and_avoid hp hq s hx,fun y hy =>
    ae_chordal_real_point_polar ⟨hp.1,hq⟩ (legal_one_of_side hx hp.2) hy⟩

end IGBlueprint.Lib.N23_1

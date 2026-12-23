import IGBlueprint.Lib.N72_8FinWcaFld
import IGBlueprint.Lib.N72_6FinCrtDet
import IGBlueprint.Lib.N72_8FinLstBnk
import IGBlueprint.Lib.N14_1Meas

/-!
# Node 72.8, `CutPick`: the first point of the lap in a compact set

`exists_last`: for a closed set `K` of the plane and rational `b`, the largest `y ∈ [-1, b]` such that the point of the line at `y` lies over `K` is a measurable function of the
record of the past. The boundary values of the inverse map are limits of values in the open disc, which are measurable.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Ljp

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (T Good Rec)
open IGBlueprint.Lib.N72_4Fin (rcd)
open IGBlueprint.Lib.N21_1RestartMean (recW)
open Wca (lastW meas_last meas_inv)

/-- **Visits of a closed set, by rational points and inner radii.** -/
theorem hit_iff {φ : ℝ × ℝ → ℂ} (hφ : ContinuousOn φ (Icc 0 1 ×ˢ univ)) {K : Set ℂ} (hK : IsClosed K) (hne : K.Nonempty) {r : ℕ → ℝ}
    (hr : ∀ m, r m ∈ Icc (0 : ℝ) 1) (hr1 : Tendsto r atTop (𝓝 1)) {c b : ℝ} (hcb : c < b) :
    (∃ y ∈ Icc c b, φ (1, y) ∈ K) ↔ ∀ n : ℕ, ∃ m : ℕ, n ≤ m ∧ ∃ y : ℚ, (y : ℝ) ∈ Icc c b ∧ infDist (φ (r m, y)) K < 1 / ((n : ℝ) + 1) := by
  constructor
  · rintro ⟨y, hy, h⟩ n
    have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨δ, hδ, h1⟩ := Metric.continuousOn_iff.1 hφ (1, y) ⟨⟨zero_le_one, le_rfl⟩, mem_univ _⟩ _ hn
    obtain ⟨m, h2, h3⟩ := ((Metric.tendsto_nhds.1 hr1 δ hδ).and (eventually_ge_atTop n)).exists
    obtain ⟨q, hq, h4⟩ := N14_1.exists_rat_near hcb hy hδ
    refine ⟨m, h3, q, hq, (infDist_le_dist_of_mem h).trans_lt (h1 (r m, (q : ℝ)) ⟨hr m, mem_univ _⟩ ?_)⟩
    rw [Prod.dist_eq]; exact max_lt h2 (by rwa [Real.dist_eq])
  · intro h
    choose m hm y hy h1 using h
    obtain ⟨z, hz, θ, hθ, h2⟩ := (isCompact_Icc (a := c) (b := b)).tendsto_subseq hy
    refine ⟨z, hz, ?_⟩
    have hmt : Tendsto (fun n => r (m (θ n))) atTop (𝓝 1) := hr1.comp ((tendsto_atTop_mono hm tendsto_id).comp hθ.tendsto_atTop)
    have h3 : Tendsto (fun n => (r (m (θ n)), ((y (θ n) : ℚ) : ℝ))) atTop (𝓝[Icc 0 1 ×ˢ univ] (1, z)) :=
      tendsto_nhdsWithin_iff.2 ⟨hmt.prodMk_nhds h2, Eventually.of_forall fun n => ⟨hr _, mem_univ _⟩⟩
    have h4 := ((continuous_infDist_pt K).tendsto _).comp ((hφ (1, z) ⟨⟨zero_le_one, le_rfl⟩, mem_univ _⟩).tendsto.comp h3)
    have h5 : infDist (φ (1, z)) K ≤ 0 := by
      refine le_of_tendsto_of_tendsto h4 (tendsto_one_div_add_atTop_nhds_zero_nat.comp hθ.tendsto_atTop) (Eventually.of_forall fun n => (h1 (θ n)).le)
    exact (hK.mem_iff_infDist_zero hne).2 (le_antisymm h5 infDist_nonneg)

/-- Radii in the open disc. -/
def rr (m : ℕ) : ℝ := 1 - 1 / ((m : ℝ) + 1)

theorem rr_mem (m : ℕ) : rr m ∈ Ico (0 : ℝ) 1 := by
  have h1 : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
  have h2 : 1 / ((m : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) m]
  exact ⟨by unfold rr; linarith, by unfold rr; linarith⟩

theorem rr_lim : Tendsto rr atTop (𝓝 1) := by
  have := (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
  rwa [sub_zero] at this

theorem pt_ball {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (a : ℝ) : ‖(r : ℂ) * cis a‖ = r := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1]
  unfold cis; rw [Complex.norm_exp_ofReal_mul_I, mul_one]

/-- The values of the inverse map of the record. -/
def gv (ρ : Rec) (q : ℝ × ℝ) : ℂ := radialInv (recW ρ) ρ.1 (cis (lastW ρ) * ((q.1 : ℂ) * cis (fullTurn * q.2)))

theorem gv_meas (m : ℕ) (y : ℝ) : Measurable fun ρ => gv ρ (rr m, y) := by
  refine meas_inv ?_ fun ρ => ?_
  · have h1 : Continuous cis := by unfold cis; fun_prop
    exact (h1.measurable.comp meas_last).mul_const _
  · refine mem_ball_zero_iff.2 ?_
    have hm := rr_mem m
    rw [norm_mul, pt_ball ⟨hm.1, hm.2.le⟩]
    have : ‖cis (lastW ρ)‖ = 1 := by unfold cis; exact Complex.norm_exp_ofReal_mul_I _
    rw [this, one_mul]; exact hm.2

/-- `y` is seen after `c`. -/
def Hit (K : Set ℂ) (b : ℝ) (ρ : Rec) (c : ℝ) : Prop :=
  ∀ n : ℕ, ∃ m : ℕ, n ≤ m ∧ ∃ y : ℚ, (y : ℝ) ∈ Icc c b ∧ infDist (gv ρ (rr m, y)) K < 1 / ((n : ℝ) + 1)

theorem hit_meas (K : Set ℂ) (b c : ℝ) : MeasurableSet {ρ | Hit K b ρ c} := by
  have e : {ρ | Hit K b ρ c} = ⋂ n : ℕ, ⋃ m : ℕ, ⋃ _ : n ≤ m, ⋃ y : ℚ, ⋃ _ : (y : ℝ) ∈ Icc c b, {ρ | infDist (gv ρ (rr m, y)) K < 1 / ((n : ℝ) + 1)} := by
    ext ρ; simp only [Hit, mem_ofPred_eq, mem_iInter, mem_iUnion, exists_prop]
  rw [e]
  exact .iInter fun n => .iUnion fun m => .iUnion fun _ => .iUnion fun y => .iUnion fun _ =>
    measurableSet_lt ((continuous_infDist_pt K).measurable.comp (gv_meas m y)) measurable_const

/-- The last point of `[-1, b]` over `K`. -/
def lastP (K : Set ℂ) (b : ℝ) (ρ : Rec) : ℝ := ⨆ c : ℚ, if (c : ℝ) ∈ Ico (-1) b ∧ Hit K b ρ c then (c : ℝ) else -1

theorem lastP_meas (K : Set ℂ) (b : ℝ) : Measurable (lastP K b) :=
  Measurable.iSup fun c => Measurable.ite ((MeasurableSet.const _).inter (hit_meas K b c)) measurable_const measurable_const

variable {p : ConeProfile} {x : DiskPair} {d : IGBlueprint.ConeCollision}

/-- The boundary values are the points of the line, seen in the disc. -/
theorem gv_eq (hg : Good p x.1) (hd : d.record p x) (r y : ℝ) :
    pt (gv (rcd p x) (r, y)) = d.chart (pt ((r : ℂ) * cis (fullTurn * y))) := by
  obtain ⟨e1, -, e3⟩ := Wca.rcd_maps (p := p) hg.sound.cont
  rw [(N72_5Fin.rec_cut hd).2]
  show pt (radialInv _ _ _) = pt (radialInv x.1.W (T p x.1) (cis (x.1.W (T p x.1)) * ((r : ℂ) * cis (fullTurn * y))))
  rw [e1, e3]

theorem gv_cont (hg : Good p x.1) (hd : d.record p x) : ContinuousOn (gv (rcd p x)) (Icc 0 1 ×ˢ univ) := by
  have h5 : ContinuousOn d.chart (closure disc) := by obtain ⟨-, -, -, -, -, h5, -⟩ := hd.1; exact h5.2
  have h1 : Continuous fun q : ℝ × ℝ => pt ((q.1 : ℂ) * cis (fullTurn * q.2)) := OnePoint.continuous_coe.comp (by unfold cis; fun_prop)
  have h2 := h5.comp h1.continuousOn (s := Icc 0 1 ×ˢ univ) fun q hq => by
    rw [N77_2Fin.closure_disc_eq]
    exact ⟨_, mem_closedBall_zero_iff.2 (by rw [pt_ball hq.1]; exact hq.1.2), rfl⟩
  have h3 : ContinuousOn (fun q => pt (gv (rcd p x) q)) (Icc 0 1 ×ˢ univ) := h2.congr fun q hq => gv_eq hg hd q.1 q.2
  intro q hq
  exact OnePoint.isOpenEmbedding_coe.isInducing.continuousWithinAt_iff.2 (h3 q hq)

/-- **The last point over a closed set is a measurable function of the record.** -/
theorem lastP_eq (hg : Good p x.1) (hd : d.record p x) {K : Set ℂ} (hK : IsClosed K) {b ζ : ℝ} (hζ : ζ ∈ Ioo (-1) b)
    (h : IsGreatest {y : ℝ | y ∈ Icc (-1) b ∧ coneProjection (d.embed (realPt y)) ∈ pt '' K} ζ) : lastP K b (rcd p x) = ζ := by
  have hv : ∀ y : ℝ, coneProjection (d.embed (realPt y)) = pt (gv (rcd p x) (1, y)) := fun y => by
    rw [gv_eq hg hd, Complex.ofReal_one, one_mul]
    obtain ⟨-, -, -, -, -, -, -, -, -, -, h2, -, -, -, h3, -⟩ := hd.1
    have := h3 (N9_8.realPt_mem_closure_half y)
    rw [h2] at this
    refine this.trans ?_
    show d.chart (IGBlueprint.ConeCollision.raw (realPt y)) = _
    rw [N72_4Fin.raw_cpt]; rfl
  have hm : ∀ y : ℝ, coneProjection (d.embed (realPt y)) ∈ pt '' K ↔ gv (rcd p x) (1, y) ∈ K := fun y => by
    rw [hv]; exact OnePoint.coe_injective.mem_set_image
  have hne : K.Nonempty := ⟨_, (hm ζ).1 h.1.2⟩
  have key : ∀ c : ℝ, c < b → (Hit K b (rcd p x) c ↔ ∃ y ∈ Icc c b, gv (rcd p x) (1, y) ∈ K) := fun c hc =>
    (hit_iff (gv_cont hg hd) hK hne (fun m => ⟨(rr_mem m).1, (rr_mem m).2.le⟩) rr_lim hc).symm
  have hle : ∀ c : ℚ, (if (c : ℝ) ∈ Ico (-1) b ∧ Hit K b (rcd p x) c then (c : ℝ) else -1) ≤ ζ := fun c => by
    split_ifs with hc
    · obtain ⟨y, hy, h1⟩ := (key c hc.1.2).1 hc.2
      exact hy.1.trans (h.2 ⟨⟨hc.1.1.trans hy.1, hy.2⟩, (hm y).2 h1⟩)
    · exact hζ.1.le
  refine le_antisymm (ciSup_le hle) (le_of_forall_lt fun c hc => ?_)
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (max_lt hc hζ.1)
  have h1 : (q : ℝ) ∈ Ico (-1) b ∧ Hit K b (rcd p x) q := ⟨⟨(le_max_right _ _).trans hq1.le, hq2.trans hζ.2⟩,
    (key q (hq2.trans hζ.2)).2 ⟨ζ, ⟨hq2.le, hζ.2.le⟩, (hm ζ).1 h.1.2⟩⟩
  refine ((le_max_left _ _).trans_lt hq1).trans_le ?_
  have h2 := le_ciSup (f := fun c : ℚ => if (c : ℝ) ∈ Ico (-1) b ∧ Hit K b (rcd p x) c then (c : ℝ) else -1) ⟨ζ, by rintro _ ⟨c, rfl⟩; exact hle c⟩ q
  simp only [ite_eq_left h1] at h2
  exact h2

end IGBlueprint.Lib.N72_8Fin.Ljp

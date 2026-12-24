import IGBlueprint.Lib.N63_1FinArc
import IGBlueprint.Lib.N62_1FinRdg
import IGBlueprint.Lib.N28_3BoundaryCutoffs
import IGBlueprint.Lib.N62_8FinDetRdg
import IGBlueprint.Lib.N76_1FinAreaEnd

/-!
# Node 63.1: the boundary values on the fresh shores

`bv_ae`: a field with step data has the value of the data as its boundary value on an interval without jumps.
`read_ae`: the field in which the arc of the side `s` is a flow line has the native heights on the two fresh shores.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical ContDiff

namespace IGBlueprint.Lib.N63_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N19_1Cor (outS outS_valid)

/-- **The boundary values of a field with step data.** -/
theorem bv_ae {b : Steps} (hb : b.valid) : ∀ᵐ h ∂b.law, ∀ (I : Set ℝ) (v : ℝ), Disjoint I b.changes → (∀ t ∈ I, b.value t = v) →
    boundaryValue h I v := by
  have hP : IsProbabilityMeasure b.law := (N47_2Fin.gff_of_law hb).1
  have h1 := N25_6Fin.mean_spec hb
  have h2 : ContinuousOn b.mean (points hWin) := fun z hz => (h1.1 z hz).1.continuousAt.continuousWithinAt
  have hL : LocallyIntegrableOn b.mean (points hWin) := h2.locallyIntegrableOn hWin.isOpen.measurableSet
  have h3 := (N25_2.gff_iff hL).1 (N25_2.gff_gffLaw N7_1F.hWin_adm hL)
  obtain ⟨E, -, hE1, hE2⟩ := N28_3.exists_boundary_good_set
  have hrep : Represents (regular hWin b.mean) (points hWin) b.mean := fun φ hφ => N25_2.regular_apply hL φ
  have hM : HarmonicDist (regular hWin b.mean) (points hWin) := ⟨b.mean, h1.1, hrep⟩
  have hP' : IsProbabilityMeasure (gffLaw hWin b.mean) := h3.1
  filter_upwards [show ∀ᵐ h ∂b.law, h - regular hWin b.mean ∈ E from hE1 h3.2.2] with h hh I v hI hv
  have h5 := N62_1Fin.bv_of_lim (F := id) (g := fun _ => 0) (A := hWin) (h := h) (M := regular hWin b.mean) (v := v) (I := I) le_rfl
    differentiableOn_id (injOn_id _) (mapsTo_id _) continuousOn_const hM (fun t ht => ?_) ?_
  · rwa [N76_1Fin.pullAdd_id fun _ => rfl] at h5
  · have h6 := h1.2.2 t (disjoint_left.1 hI ht)
    rw [hv t ht] at h6
    refine h6.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    rw [add_zero]
    exact (N26_2.hvalue_eq hWin.isOpen subset_rfl h1.1 hrep hw).symm
  · rw [N76_1Fin.pullAdd_id fun _ => rfl]
    exact hE2 _ hh

variable {K : ℝ} {e : Side → ℝ}

theorem changes_cases {x : ℝ} (hx : x ∈ (outS K (wd K e)).changes) : x = 0 ∨ x = pos e .left ∨ x = pos e .right := by
  rcases Finset.mem_insert.1 hx with h | h
  · exact Or.inl h
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 h
    have hy' : y ∈ (wd K e).marks := by rw [← N7_1H.coe_marksF]; exact hy
    rw [marks_wd] at hy'
    rcases hy' with rfl | rfl | rfl
    · left; simp
    · right; right; rw [pos_eq]; rfl
    · right; left; rw [pos_eq]; rfl

theorem pos_nonneg (he : Dep e) (s : Side) : 0 ≤ s.sign * pos e s := by
  by_cases h : ft e s = pole
  · rw [pos_eq, (ft_pole s).1 h, inv_zero, neg_zero, mul_zero]
  · exact (pos_ray he h).le

theorem fr_mem (he : Dep e) {s : Side} {x : ℝ} (h : realPt x ∈ fr e s) : ft e s ≠ pole ∧ s.sign * pos e s < s.sign * x := by
  unfold fr at h
  split_ifs at h with hf
  · exact absurd h (notMem_empty _)
  · refine ⟨hf, ?_⟩
    unfold neS olS at h
    rw [ft_eq hf, new_facts (pos_ray he hf)] at h
    obtain ⟨z, hz, hzx⟩ := h
    rw [← N7_3Fin.realPt_inj hzx]; exact hz

/-- **The boundary values on the fresh shores.** -/
theorem read_ae (hK : narrow K) (he : Dep e) : ∀ᵐ h ∂(outS K (wd K e)).law, ∀ s s' : Side,
    boundaryValue (shift h (s.θ*chi (dual K))) (realPt ⁻¹' fr e s') (nativeHeight (dual K) (s.θ+π) s') := by
  filter_upwards [bv_ae (b := outS K (wd K e)) outS_valid] with h hh s s'
  obtain ⟨l, hl, e1, e2, e3, hc, hc'⟩ := consts' hK
  have h1 := hh (realPt ⁻¹' fr e s') (-(s'.sign * (InteractingSLE.sleLambda K * (crit K + 1)))) ?_ ?_
  · have h2 := N62_8Fin.bv_shift (c := s.θ * chi (dual K)) h1
    convert h2 using 1
    have e4 : (s.θ + π - π / 2) * chi (dual K) = s.θ * chi (dual K) + l * (crit K + 2) / 2 := by rw [← e3]; ring
    have e5 : period (dual K) = 2 * (l * (crit K + 2)) := by
      rw [show l * (crit K + 2) = 2 * (l * (crit K + 2) / 2) by ring, ← e3]; unfold period; ring
    unfold nativeHeight
    rw [e4, e5, e2, e1]
    cases s'
    · show -(l * (4 + crit K) / 2) + 2 * (l * (crit K + 2)) / 2 + _ = -((-1 : ℝ) * _) + _; ring
    · show l * (4 + crit K) / 2 - 2 * (l * (crit K + 2)) + _ = -((1 : ℝ) * _) + _; ring
  · refine disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨h2, h3⟩ := fr_mem he hx
    have h4 := pos_ray he h2
    have h5 : ∀ r : Side, x = pos e r → False := fun r hr => by
      have h6 := pos_nonneg he r
      rw [hr] at h3
      cases s' <;> cases r <;> simp only [Side.sign] at h3 h4 h6 <;> linarith
    rcases changes_cases hx' with h6 | h6 | h6
    · rw [h6, mul_zero] at h3; linarith
    · exact h5 _ h6
    · exact h5 _ h6
  · intro x hx
    obtain ⟨h2, h3⟩ := fr_mem he hx
    exact val_new hK he h2 h3

end IGBlueprint.Lib.N63_1Fin

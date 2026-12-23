import IGBlueprint.Lib.N63_1FinMeb
import IGBlueprint.Lib.N63_1FinRec
import IGBlueprint.Lib.N62_8FinRdCar
import IGBlueprint.Lib.N40_1FinPre

/-!
# Node 63.1: one Borel set of pairs of a word and a field with the heights of the word

`exists_reads`: the set. `read_of`: the boundary values on the fresh shores, from this set for the outward word.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N63_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N19_1Cor (outS outS_valid)
open IGBlueprint.Lib.N62_8Fin (Reads thin_eq_rescale sob_two mean_thin)
open IGBlueprint.Lib.N59_2Fin (thin_tsupport tn tn_pos sq_im asTest_thin)

variable {K : ℝ} {e : Side → ℝ}

/-- **One Borel set of pairs of a word and a field on which the field has the heights of the word.** -/
theorem exists_reads (k : ℝ) : ∃ S : Set (Word × HField), MeasurableSet S ∧ (∀ w : Word, w.ordered → ∀ᵐ g ∂w.field k, (w, g) ∈ S) ∧
    ∀ p ∈ S, Reads k p.1 p.2 := by
  obtain ⟨E, hE, hae, hgood⟩ := N28_3.exists_boundary_good_set
  have hloc := fun w => N37_3.locInt_mean k w
  have hr : Measurable fun w : Word => regular hWin (w.mean k) := by
    refine LQGMetric.measurable_distOn_iff.2 fun φ => ?_
    simp only [N25_2.regular_apply (hloc _)]
    exact N42_1Fin.measurable_mean_int k φ
  have hf : Measurable fun p : Word × HField => p.2 - regular hWin (p.1.mean k) := by
    refine LQGMetric.measurable_distOn_iff.2 fun φ => ?_
    exact ((LQGMetric.measurable_distOn_apply φ).comp measurable_snd).sub ((LQGMetric.measurable_distOn_apply φ).comp (hr.comp measurable_fst))
  refine ⟨{p | p.1.ordered} ∩ {p | p.2 - regular hWin (p.1.mean k) ∈ E},
    (N42_1Fin.measurableSet_ordered measurable_fst).inter (hf hE), fun w hw => ?_, fun p hp => ?_⟩
  · have hG : ∀ᵐ g ∂w.field k, g - regular hWin (w.mean k) ∈ E := by
      have : IsProbabilityMeasure (gffLaw hWin fun _ => (0 : ℝ)) :=
        N25_2.isProbabilityMeasure_gffLaw N37_3.hWin_adm ((locallyIntegrable_const _).locallyIntegrableOn _)
      unfold Word.field
      have hmeas : MeasurableSet {g : HField | g - regular hWin (w.mean k) ∈ E} :=
        (hf.comp (measurable_const.prodMk measurable_id) : Measurable fun g : HField => ((w, g) : Word × HField).2 - regular hWin (w.mean k)) hE
      rw [N37_3.gffLaw_eq_map_add (hloc w), ae_map_iff (N25_2.measurable_add_fld _).aemeasurable hmeas]
      have h2 := hae (N25_2.isZeroBoundaryGFF_gffLaw_zero N37_3.hWin_adm)
      filter_upwards [h2] with g hg
      simpa using hg
    filter_upwards [hG] with g hg
    exact ⟨hw, hg⟩
  · obtain ⟨hw, hp⟩ := hp
    intro s J q hO K hK hKH hKJ Φ hΦ ⟨c, hc⟩
    have hs : ∀ n, tsupport (thinTest (Φ n) n) ⊆ points hWin := fun n => by
      refine (thin_tsupport hK (hΦ n)).trans ?_
      rintro _ ⟨z, hz, rfl⟩
      show 0 < (N59_2Fin.sq (tn n) z).im
      rw [sq_im]; exact mul_pos (tn_pos n) (hKH hz)
    refine ⟨Eventually.of_forall hs, ?_⟩
    have h1 := hgood _ hp (fun n => Φ n) (fun n => (Φ n).contDiff) K hK hKH hΦ (ENNReal.ofReal c) ENNReal.ofReal_ne_top
      fun n => sob_two (Φ n).contDiff (Φ n).hasCompactSupport (hc n)
    have h2 := mean_thin hw (k := k) hO hK hKH hKJ hΦ hc
    have h3 := h1.add h2
    rw [add_zero] at h3
    refine h3.congr fun n => ?_
    have h4 := thin_eq_rescale (g := p.2 - regular hWin (p.1.mean k)) ((hΦ n).trans hKH) n
    have h5 : regular hWin (p.1.mean k) (asTest hWin (thinTest (Φ n) n)) = ∫ z, p.1.mean k z * thinTest (Φ n) n z := by
      rw [N25_2.regular_apply (hloc _)]
      congr 1; funext z; rw [asTest_thin (hs n)]
    refine (congrArg₂ (· + ·) h4 rfl).trans ?_
    rw [show (p.2 - regular hWin (p.1.mean k)) (asTest hWin (thinTest (Φ n) n)) =
      p.2 (asTest hWin (thinTest (Φ n) n)) - regular hWin (p.1.mean k) (asTest hWin (thinTest (Φ n) n)) from rfl, h5]
    ring

/-- No reading on the empty set. -/
theorem bv_empty (h : HField) (v : ℝ) : boundaryValue h ∅ v := by
  intro K _ _ hKJ Φ hΦ _
  have hK : K = ∅ := by rw [← Set.image_eq_empty (f := Complex.re)]; exact subset_empty_iff.1 hKJ
  have h0 : ∀ n, Φ n = 0 := fun n => by
    ext z
    have h1 : z ∉ tsupport (Φ n) := fun h => by have := hΦ n h; rw [hK] at this; exact this
    exact image_eq_zero_of_notMem_tsupport h1
  have h2 : ∀ n, thinTest (Φ n) n = 0 := fun n => by
    funext z; rw [h0 n]; show (2 : ℝ) ^ n * 0 = 0; ring
  have h3 : ∀ n, tsupport (thinTest (Φ n) n) ⊆ points hWin := fun n => by
    rw [h2 n]; simp [tsupport]
  refine ⟨Eventually.of_forall h3, tendsto_const_nhds.congr fun n => ?_⟩
  have h4 : asTest hWin (thinTest (Φ n) n) = 0 := by
    ext z; rw [asTest_thin (h3 n), h2 n]; rfl
  rw [h4, h0 n, map_zero]; simp

/-- **The boundary values on the fresh shores**, from the outward word. -/
theorem read_of (hK : narrow K) (he : Dep e) {h : HField} (hR : Reads (dual K) (out0 K e) h) (s s' : Side) :
    boundaryValue (shift h (s.θ*chi (dual K))) (realPt ⁻¹' fr e s') (nativeHeight (dual K) (s.θ+π) s') := by
  by_cases hs : ft e s' = pole
  · have : fr e s' = ∅ := by unfold fr; rw [ite_eq_left hs]
    rw [this]; exact bv_empty _ _
  have hk := (dual_flow hK).1
  have hJ : realPt ⁻¹' fr e s' = {x | s'.sign * pos e s' < s'.sign * x} := by
    ext x; exact (fr_iff he).trans (and_iff_right hs)
  have hp := pos_ray he hs
  have hss : s'.sign * s'.sign = 1 := N7_3Fin.sign_sq s'
  have hO : OpenReading (out0 K e) s' (realPt ⁻¹' fr e s') (-(InteractingSLE.sleLambda K * (crit K + 1)) / lam (dual K) - 1) := by
    rw [hJ]
    refine ⟨set_open _, ⟨⟨s'.sign * (s'.sign * pos e s' + 1), ?_⟩, (set_ord (s := s') _).isPreconnected⟩, fun x hx => hp.trans hx, fun x hx => ?_⟩
    · show _ < s'.sign * (s'.sign * _); rw [← mul_assoc, hss, one_mul]; linarith
    · have hx' : s'.sign * pos e s' < s'.sign * x := hx
      have hab : |x| = s'.sign * x := N42_1Fin.abs_ray (hp.trans hx')
      rw [hab]
      refine cum_of (F := ∅) (t' := s'.sign * x + 1) hk outS_valid finite_empty (hp.trans hx').le (lt_add_one _) fun y hy _ => ?_
      rw [zero_mul, add_zero, add_zero, val_new hK he hs (hx'.trans hy.1)]
      cases s' <;> simp only [Side.sign] <;> ring
  have h1 := hR s' _ _ hO
  have h2 := N62_8Fin.bv_shift (c := s.θ * chi (dual K)) h1
  convert h2 using 1
  obtain ⟨l, hl, e1, e2, e3, hc, hc'⟩ := consts' hK
  have hlk : lam (dual K) ≠ 0 := (N17_1Fin.lam_pos hk).ne'
  have e4 : (s.θ + π - π / 2) * chi (dual K) = s.θ * chi (dual K) + l * (crit K + 2) / 2 := by rw [← e3]; ring
  have e5 : period (dual K) = 2 * (l * (crit K + 2)) := by
    rw [show l * (crit K + 2) = 2 * (l * (crit K + 2) / 2) by ring, ← e3]; unfold period; ring
  rw [show s'.sign * lam (dual K) * (1 + (-(InteractingSLE.sleLambda K * (crit K + 1)) / lam (dual K) - 1)) =
    -(s'.sign * (InteractingSLE.sleLambda K * (crit K + 1))) by field_simp; ring]
  unfold nativeHeight
  rw [e4, e5, e2, e1]
  cases s'
  · show -(l * (4 + crit K) / 2) + 2 * (l * (crit K + 2)) / 2 + _ = -((-1 : ℝ) * _) + _; ring
  · show l * (4 + crit K) / 2 - 2 * (l * (crit K + 2)) + _ = -((1 : ℝ) * _) + _; ring

end IGBlueprint.Lib.N63_1Fin

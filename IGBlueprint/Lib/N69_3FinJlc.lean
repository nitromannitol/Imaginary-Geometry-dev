import IGBlueprint.Lib.N69_3FinJli
import IGBlueprint.Lib.N69_3FinJnu
import IGBlueprint.Lib.N69_3FinJwo
import IGBlueprint.Lib.N63_3FinCOrd

/-!
# Node 69.3, `JunctStep`: the joint of two walks

**`line_end`**: a walk to the pole on the side of the joints ends, in the outward half-plane, with a piece of the boundary line up to the landing point.
**`line_start`**: a walk in the next copy on this side begins with a piece of the boundary line from the landing point.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N69_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin (Geo)
open IGBlueprint.Lib.N69_2Fin (clsV gapV gap_ne imR fin Rm_real)
open IGBlueprint.Lib.N59_2Fin (hf)

variable {a : Arrival} {i : ℕ} {C : SphereMap} {f : ℂ → ℂ} {θ : ℂ → ℝ} {q W : Curve}

section Slit

variable (hz : N62_7Fin.Slit a.stem a.z a.x a.port a.seam)
include hz

/-- The slit chart beyond a port. -/
theorem hyd_out (s : Side) {v : ℝ} (hv : s.sign * a.port s < s.sign * v) :
    a.stem.hydroChart (realPt v) = realPt (hf a.stem v).re ∧ s.sign * a.x < s.sign * (hf a.stem v).re := by
  have hm : a.port .left < a.seam ∧ a.seam < a.port .right := hz.mid
  have hout : v ∉ Icc (a.port .left) (a.port .right) := fun h => by
    cases s
    · have hv : (-1:ℝ) * _ < (-1:ℝ) * _ := hv; linarith [h.1]
    · have hv : (1:ℝ) * _ < (1:ℝ) * _ := hv; linarith [h.2]
  obtain ⟨y, -, hy⟩ := (N62_7Fin.geomStep _ _ _ _ _ hz).2.1 v hout
  have hre : (hf a.stem v).re = y := by
    have h1 : (value (a.stem.hydroChart (realPt v))).re = (hf a.stem v).re := by rw [hz.f_real]; rfl
    rw [← h1, hy]; rfl
  rw [hre]
  refine ⟨hy, ?_⟩
  have e : (value (a.stem.hydroChart (realPt v))).re = y := by rw [hy]; rfl
  cases s
  · have hv : (-1:ℝ) * _ < (-1:ℝ) * _ := hv
    have h2 : y < a.x := e ▸ hz.outL.mapsTo (show v < a.port .left by linarith)
    show (-1:ℝ) * _ < (-1:ℝ) * _; linarith
  · have hv : (1:ℝ) * _ < (1:ℝ) * _ := hv
    have h2 : a.x < y := e ▸ hz.outR.mapsTo (show a.port .right < v by linarith)
    show (1:ℝ) * _ < (1:ℝ) * _; linarith

/-- The copy `i` far out on the side of the joints, in the outward half-plane. -/
theorem toO_far (hi : i ≠ a.index.natAbs) {t : ℝ} (ht : gp a i < t) : ∃ v : ℝ, toO a i (realPt ((jS a).sign * t)) = realPt (hf a.stem v).re ∧
    (jS a).opp.sign * a.port (jS a).opp < (jS a).opp.sign * v ∧ (jS a).sign * v = (jS a).sign * clsV a - gp a i ^ 2 / (t - gp a i) := by
  have h1 := im_end (a := a) hi ht.ne'
  have hG : 0 < gp a i := jS_gap hz.mid i
  have h2 : 0 < gp a i ^ 2 / (t - gp a i) := div_pos (by positivity) (sub_pos.2 ht)
  have h3 : (jS a).opp.sign * a.port (jS a).opp < (jS a).opp.sign * imR a i ((jS a).sign * t) := by
    rw [opp_sign, neg_mul, neg_mul, h1, ← jS_port]; linarith
  refine ⟨_, ?_, h3, h1⟩
  show a.stem.hydroChart (Rm a i _) = _
  rw [Rm_real (fin_end ht.ne')]
  exact (hyd_out hz _ h3).1

/-- **The end of a walk on the side of the joints.** -/
theorem line_end (hi : i ≠ a.index.natAbs) (hC : Geo C q) (hF : FarC C f θ)
    (hW : W = q.join ((alongRay (jS a)).map C)) (hWs : W.Simple) (hWc : W.trace ⊆ closure half) :
    ∃ r ∈ Ioo (0:ℝ) 1, ∃ v, (jS a).sign * v < (jS a).sign * a.x ∧ (W.map (toO a i)).part r 1 = linePiece v a.x := by
  set s := jS a with hsd
  have hs := sg_sq s
  obtain ⟨B, hB0, hB⟩ := trace_bdd hC
  have ha : |s.sign| = 1 := by cases s <;> simp [Side.sign]
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 (hF.real s (max B (gp a i)))
  set T₁ := max T₀ 1 with hT₁
  have hT1 : 0 < T₁ := lt_max_of_lt_right one_pos
  choose! y hy1 hy2 using fun T (hT : T₁ ≤ T) => hT₀ T ((le_max_left _ _).trans hT)
  have hyoff : ∀ T, T₁ ≤ T → realPt (y T) ∉ q.trace := fun T hT => hB _ (by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact ((le_max_left _ _).trans_lt (hy2 T hT)).trans_le ((le_abs_self _).trans_eq (by rw [abs_mul, ha, one_mul])))
  have hyg : ∀ T, T₁ ≤ T → gp a i < s.sign * y T := fun T hT => (le_max_right _ _).trans_lt (hy2 T hT)
  have hys : ∀ T, s.sign * (s.sign * y T) = y T := fun T => by rw [← mul_assoc, hs, one_mul]
  choose! v hv1 hv2 hv3 using fun T (hT : T₁ ≤ T) => toO_far hz hi (hyg T hT)
  have hΦ : ContinuousOn (toO a i ∘ C) (closure half) := (toO_cont hz (gap_ne hz.mid)).comp hC.cont hC.maps
  obtain ⟨t, ht, hτ⟩ := ray_tail (s := s) (x := a.x) (Φ := toO a i ∘ C) hΦ (by show toO a i (C pole) = _; rw [hC.inf, toO_pole hz hi]) hT1
    (Ξ := fun T => (hf a.stem (v T)).re) (fun T hT => by
      show toO a i (C (realPt (s.sign * T))) = _
      rw [hy1 T hT, ← hv1 T hT]; congr 2; exact (hys T).symm)
    (fun T T' hT hTT => by
      have hT' : T₁ ≤ T' := hT.trans hTT.le
      have h1 : s.sign * y T < s.sign * y T' := by
        have hray : s.sign * T ∈ s.ray := by show 0 < s.sign * (s.sign * T); rw [← mul_assoc, hs, one_mul]; exact hT1.trans_le hT
        obtain ⟨y', h5, -, h6⟩ := hC.mono s _ hray (s.sign * T') (by rw [← mul_assoc, ← mul_assoc, hs, one_mul, one_mul]; exact hTT) _ (hy1 T hT) (hyoff T hT)
        rwa [N7_3Fin.realPt_inj ((hy1 T' hT').symm.trans h5)]
      have h2 : s.sign * v T < s.sign * v T' := by
        rw [hv3 T hT, hv3 T' hT']
        have hG : 0 < gp a i := jS_gap hz.mid i
        have h3 : gp a i ^ 2 / (s.sign * y T' - gp a i) < gp a i ^ 2 / (s.sign * y T - gp a i) :=
          div_lt_div_of_pos_left (by positivity) (sub_pos.2 (hyg T hT)) (by linarith)
        linarith
      have h3 := N63_3Fin.out_mono hz s.opp (v := v T') (v' := v T) (hv2 T' hT') (by rw [opp_sign, neg_mul, neg_mul]; linarith)
      rw [opp_sign, neg_mul, neg_mul] at h3
      show s.sign * _ < s.sign * _
      linarith)
    (fun T hT => by
      have h3 := (hyd_out hz s.opp (hv2 T hT)).2
      rw [opp_sign, neg_mul, neg_mul] at h3
      show s.sign * _ < _
      linarith)
  obtain ⟨r, hr, e1⟩ := way_tail hz hi hC (N14_1.alongRay_start s) (N8_1Fin.along_sub s) (N14_1.alongRay_finish s) (N7_3Fin.alongRay_simple s) hW hWs hWc ht
  obtain ⟨v', h4, h5⟩ := hτ (1/2) ⟨by norm_num, by norm_num⟩
  obtain ⟨r', hr', h6, h7⟩ := tail_tail (c := W.map (toO a i)) hr (v := 1/2) ⟨by norm_num, by norm_num⟩
  exact ⟨r', ⟨h6 (by norm_num), hr'.2⟩, v', h4, by rw [← h7, e1, h5]⟩

/-- The copy `i+1` near its source, on the side of the joints. -/
theorem start_im (i : ℕ) : ∃ δ > 0, ∃ v : ℝ → ℝ, v 0 = a.port (jS a) ∧ (∀ T, 0 ≤ T → T ≤ δ → toO a (i+1) (realPt ((jS a).sign * T)) = a.stem.hydroChart (realPt (v T))) ∧
    ∀ T T', 0 ≤ T → T < T' → T' ≤ δ → (jS a).sign * v T < (jS a).sign * v T' := by
  have hW := width_pos hz.mid
  have hs := sg_sq (jS a)
  obtain ⟨δ, d0, d1⟩ := im_start hz i
  refine ⟨min (δ/2) (a.width/2), lt_min (half_pos d0) (half_pos hW), fun T => imR a (i+1) ((jS a).sign * T), ?_, fun T h0 h1 => ?_, fun T T' h0 h1 h2 => ?_⟩
  · obtain ⟨-, -, p, -, -, h3⟩ := d1 0 (by rw [abs_zero]; exact d0)
    rw [mul_zero] at h3
    show imR a (i+1) ((jS a).sign * 0) = _
    have h4 := congrArg (fun x => (jS a).sign * x) h3
    simp only [← mul_assoc, hs, one_mul, mul_zero] at h4
    rw [mul_zero]
    linarith
  · have h3 : T < δ := (h1.trans (min_le_left _ _)).trans_lt (half_lt_self d0)
    obtain ⟨h4, -⟩ := d1 T (by rw [abs_of_nonneg h0]; exact h3)
    show a.stem.hydroChart (Rm a (i+1) _) = _
    rw [Rm_real h4]
  · by_cases hl : i + 1 = a.index.natAbs
    · show (jS a).sign * imR a (i+1) _ < (jS a).sign * imR a (i+1) _
      unfold imR
      rw [ite_eq_left hl, ite_eq_left hl, mul_add, mul_add, ← mul_assoc, ← mul_assoc, hs]
      linarith
    · have hg : gp a (i+1) = a.width := by unfold gp; rw [jS_gap_succ, neg_neg]
      have h3 : T' ≤ a.width / 2 := h2.trans (min_le_right _ _)
      show (jS a).sign * imR a (i+1) _ < (jS a).sign * imR a (i+1) _
      rw [im_end hl (by rw [hg]; linarith), im_end hl (by rw [hg]; linarith), hg]
      have e : ∀ x : ℝ, a.width ^ 2 / (x - a.width) = -(a.width ^ 2 / (a.width - x)) := fun x => by rw [← neg_sub, div_neg]
      rw [e, e]
      have h4 : a.width ^ 2 / (a.width - T) < a.width ^ 2 / (a.width - T') := div_lt_div_of_pos_left (by positivity) (by linarith) (by linarith)
      linarith

/-- **The beginning of a walk on the side of the joints.** -/
theorem line_start (i : ℕ) (hWs : W.Simple) (hWc : W.trace ⊆ closure half) {p v : ℝ}
    (hp : p ∈ Ioc (0:ℝ) 1) (hv : v ∈ Ioc (0:ℝ) 1) (e : W.part 0 p = (alongRay (jS a)).part 0 v) :
    ∃ r ∈ Ioo (0:ℝ) 1, ∃ z, (jS a).sign * a.x < (jS a).sign * z ∧ (W.map (toO a (i+1))).part 0 r = linePiece a.x z := by
  set s := jS a with hsd
  have hs := sg_sq s
  obtain ⟨δ, d0, y, y0, y1, y2⟩ := start_im hz i
  have hx0 : a.stem.hydroChart (realPt (a.port s)) = realPt a.x := by
    have h2 : a.port s ∈ ({a.port .left, a.port .right} : Set ℝ) := by
      cases s
      exacts [mem_insert _ _, mem_insert_of_mem _ rfl]
    rw [← hz.tip] at h2; exact h2
  let Ξ : ℝ → ℝ := fun T => if T = 0 then a.x else (hf a.stem (y T)).re
  have hpos : ∀ T, 0 < T → T ≤ δ → s.sign * a.port s < s.sign * y T := fun T h1 h2 => by have := y2 0 T le_rfl h1 h2; rwa [y0] at this
  obtain ⟨t, ht, hτ⟩ := ray_head (s := s) (Φ := toO a (i+1)) (toO_cont hz (gap_ne hz.mid)) d0 (Ξ := Ξ) (fun T h1 h2 => by
      rw [y1 T h1 h2]
      show _ = realPt (if T = 0 then _ else _)
      split_ifs with h3
      · rw [h3, y0, hx0]
      · exact (hyd_out hz s (hpos T (h1.lt_of_ne (Ne.symm h3)) h2)).1)
    (fun T T' h1 h2 h3 => by
      show s.sign * (if T = 0 then _ else _) < s.sign * (if T' = 0 then _ else _)
      have h4 := hpos T' (h1.trans_lt h2) h3
      rw [ite_eq_right (h1.trans_lt h2).ne']
      split_ifs with h5
      · exact (hyd_out hz s h4).2
      · exact N63_3Fin.out_mono hz s (hpos T (h1.lt_of_ne (Ne.symm h5)) (h2.le.trans h3)) (y2 T T' h1 h2 h3))
  have hΞ : Ξ 0 = a.x := ite_eq_left rfl
  rw [hΞ] at hτ
  obtain ⟨⟨p', hp', s', hs', e2⟩, h2⟩ := way_head hz (Nat.succ_ne_zero i) (N14_1.alongRay_start s) (N8_1Fin.along_sub s) (N7_3Fin.alongRay_simple s) hWs hWc hp hv e
  obtain ⟨t', ht', e3⟩ := h2 t ht
  set D := (alongRay s).map (toO a (i+1)) with hD
  set m := min t' s' / 2 with hm
  have m0 : 0 < min t' s' := lt_min ht'.1 hs'.1
  have m1 : m < t' := (half_lt_self m0).trans_le (min_le_left _ _)
  have m2 : m < s' := (half_lt_self m0).trans_le (min_le_right _ _)
  have m3 : 0 < m := half_pos m0
  have hd : m / s' ∈ Ioo (0:ℝ) 1 := ⟨div_pos m3 hs'.1, (div_lt_one hs'.1).2 m2⟩
  have hd' : m / t' ∈ Ioo (0:ℝ) 1 := ⟨div_pos m3 ht'.1, (div_lt_one ht'.1).2 m1⟩
  obtain ⟨z, h3, h4⟩ := hτ _ hd'
  refine ⟨p' * (m / s'), ⟨mul_pos hp'.1 hd.1, by nlinarith [hp'.1, hp'.2, hd.1, hd.2]⟩, z, h3, ?_⟩
  rw [← h4, ← e3, N1_1.part_part D ⟨ht'.1.le, ht'.2⟩ ⟨hd'.1.le, hd'.2.le⟩, mul_div_cancel₀ _ ht'.1.ne',
    ← N1_1.part_part _ ⟨hp'.1.le, hp'.2⟩ ⟨hd.1.le, hd.2.le⟩, e2, N1_1.part_part D ⟨hs'.1.le, hs'.2⟩ ⟨hd.1.le, hd.2.le⟩, mul_div_cancel₀ _ hs'.1.ne']

end Slit

end IGBlueprint.Lib.N69_3Fin

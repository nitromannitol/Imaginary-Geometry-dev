import IGBlueprint.Lib.N15_8FinTail
import IGBlueprint.Lib.N15_8FinWord
import IGBlueprint.Lib.N15_5FinContact
import IGBlueprint.Lib.N7_2FinLife

/-!
# Node 15.8: the path in the pocket after its visit

`restart_far`: after the visit of `(-∞,-1]` by a chord of the word `far k ρ`, the rest is a chord of the
word `(k-4; 0, -k/2)`, the mark being the end of the right side of the first part.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N15_8Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.StrongMarkov IGBlueprint.Lib.N15_4Fin
open IGBlueprint.Lib.N4_6Zip InteractingSLE InteractingSLE.MartChar.RealFlow
open IGBlueprint.Lib.N5_3Fin (Good)

local notation "I" => unitInterval

variable {k ρ : ℝ}

/-- The word of the rest, with the mark at `a`. -/
def endw (k a : ℝ) : Word := ⟨[(0,k-4)],[(0,0),(a,-k/2)]⟩

theorem endw_ordered {a : ℝ} (ha : 0 ≤ a) : (endw k a).ordered := by
  refine ⟨fun i j _ => ?_, fun i => ?_, fun i j hij => ?_, fun i => ?_⟩
  · change Fin 1 at i j
    rw [Subsingleton.elim i j]
  · change Fin 1 at i
    fin_cases i
    exact le_rfl
  · change Fin 2 at i j
    change i ≤ j at hij
    fin_cases i <;> fin_cases j
    · exact le_rfl
    · exact ha
    · exact absurd hij (by decide)
    · exact le_rfl
  · change Fin 2 at i
    fin_cases i
    · exact le_rfl
    · exact ha

/-- The left coordinates of the marks swallowed at a first visit vanish. -/
theorem posL_zero {a : Stage} (ha : a ∈ GoodSt) {t : ℝ≥0} (ht : 0 < t) {x : ℝ} (hx : x < 0)
    (hxt : a.η t = (x : ℂ)) (hfirst : ∀ s < t, a.η s ≠ (x : ℂ)) {y : ℝ} (hy : x ≤ y) :
    N6_4Fin.posL a.toDrive.realDriver t y = 0 := by
  have hlt : (t : ℝ≥0∞) < a.life := by rw [ha.2.1]; exact ENNReal.coe_lt_top
  have ht' : (0 : ℝ) < t := NNReal.coe_pos.2 ht
  obtain ⟨r, V, γ, hr, hV, hV0, hγ, hVE, hγE⟩ :=
    exists_global_prefix ha.1 ha.2.2.1.1 ha.2.2.2 hlt
  have hγt : γ t = (x : ℂ) := by
    rw [hγE ⟨t.coe_nonneg, hr.le⟩, ← hxt]
    show a.η ((t : ℝ).toNNReal) = _
    rw [Real.toNNReal_coe]
  have hf : ∀ u ∈ Ico (0 : ℝ) t, γ u ≠ (x : ℂ) := by
    intro u hu he
    have hu' : u.toNNReal < t := by
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hu.1]; exact hu.2
    rw [hγE ⟨hu.1, hu.2.le.trans hr.le⟩] at he
    exact hfirst _ hu' he
  have hγLT : IsLoewnerTraceLT V r γ :=
    ⟨hγ.1, hγ.2.1.mono Ico_subset_Ici_self, fun u hu _ => hγ.2.2 u hu⟩
  have hη' := Theorem14.SB.Vo.isLoewnerTraceLT_reflect hγLT
  have hrefl : ∀ z : ℂ, LP.reflectC z = ((-x : ℝ) : ℂ) → z = (x : ℂ) := by
    intro z hz
    have h1 := congrArg Complex.re hz
    have h2 := congrArg Complex.im hz
    simp [LP.reflectC] at h1 h2
    exact Complex.ext (by simpa using h1) (by simpa using h2)
  have htip : LP.reflectC (γ t) = ((-x : ℝ) : ℂ) := by
    rw [hγt]; apply Complex.ext <;> simp [LP.reflectC]
  have h := (Theorem14.SB.Vr.rightImg_eq_iff_at_first_visit_pt hV.neg (by simp [hV0]) hη' ht' hr
    (show 0 < -x by linarith) htip (fun u hu he => hf u hu (hrefl _ he)) (-y)).2 (by linarith)
  unfold N6_4Fin.posL
  have h2 : V t = a.toDrive.realDriver t := hVE ⟨t.coe_nonneg, hr.le⟩
  have h3 : rightImg (fun s => -a.toDrive.realDriver s) (-y) t = rightImg (-V) (-y) t :=
    Sec7.Lemma71B.rightImg_congr (w := fun s => -a.toDrive.realDriver s) hV.neg t.coe_nonneg (fun u hu => by
      show -a.toDrive.realDriver u = -V u
      rw [hVE ⟨hu.1, hu.2.trans hr.le⟩]) (-y)
  have h4 : (-V) (t : ℝ) = -V t := rfl
  rw [h3, h, h4, h2]
  ring

/-- The first visit of the wall by a good stage. -/
theorem first_wall {a : Stage} (ha : a ∈ GoodSt) (hc0 : c0 ∉ (setStop wall).hits)
    (hp : a.path ∈ (setStop wall).live) :
    ∃ x ≤ -1, 0 < (hitE (setStop wall) a).toNNReal ∧
      a.η (hitE (setStop wall) a).toNNReal = ((x : ℝ) : ℂ) ∧
      ∀ s < (hitE (setStop wall) a).toNNReal, a.η s ≠ (x : ℂ) := by
  set S := setStop wall with hS
  have hSv : S.Valid := setStop_valid closed_wall
  have hfin := (hitE_lt_top hSv ha hp).ne
  have hpos : 0 < (hitE S a).toNNReal := ENNReal.toNNReal_pos (hitE_ne_zero hSv hc0 ha) hfin
  have h1 := finish_cut closed_wall hp.1
  rw [← hS, ← segment_hitE hSv ha hp, N6_4Fin.finish_segment ha hpos] at h1
  obtain ⟨x, hx, hxe⟩ : pt (a.η (hitE S a).toNNReal) ∈ realPt '' Iic (-1) := by
    rcases mem_wall.1 h1 with h | h
    · exact absurd h (OnePoint.coe_ne_infty _)
    · exact h
  have hxe' : a.η (hitE S a).toNNReal = (x : ℂ) := (OnePoint.coe_injective hxe).symm
  have hx' : x ≤ -1 := hx
  refine ⟨x, hx', hpos, hxe', fun s hs he => ?_⟩
  have hs0 : 0 < s := by
    refine pos_iff_ne_zero.2 fun h0 => ?_
    rw [h0, ha.1.1.1] at he
    have := Complex.ofReal_injective (show ((0 : ℝ) : ℂ) = (x : ℂ) by rw [Complex.ofReal_zero]; exact he)
    linarith
  have hh : a.segment s ∈ S.hits := by
    have e := N6_4Fin.finish_segment ha hs0
    refine ⟨1, ?_⟩
    have e1 : (a.segment s).rep 1 = (a.segment s).finish := (N17_2Chart.run_coe _ 1).symm
    rw [e1, e, he]
    exact mem_wall.2 (Or.inr ⟨x, hx, rfl⟩)
  have := (hitE_le_iff hSv ha s).2 hh
  rw [← ENNReal.coe_toNNReal hfin] at this
  exact absurd (ENNReal.coe_le_coe.1 this) (not_le.2 hs)

theorem c0_off : c0 ∉ (setStop wall).hits := by
  rintro ⟨t, ht⟩
  have h1 : c0.rep t ∈ c0.trace := N17_2Chart.rep_mem_trace c0 t
  rw [trace_c0, mem_singleton_iff] at h1
  rw [h1, mem_wall] at ht
  rcases ht with h | ⟨x, hx, h⟩
  · exact OnePoint.coe_ne_infty _ h
  · have := N9_8.realPt_injective (show realPt x = realPt 0 from h)
    linarith [show x ≤ -1 from hx]

theorem neg_far (hk : flowing k) (hk2 : 2 < k) (hρ0 : ρ ≤ 0) (hρ' : k - 4 - ρ ≤ 0) :
    -2 < ∑ i, min ((far k ρ).ρL i) 0 ∧ -2 < ∑ i, min ((far k ρ).ρR i) 0 := by
  constructor
  · show -2 < ∑ i : Fin 2, min (([(0,ρ),(-1,k-4-ρ)] : Marks).get i).2 0
    rw [Fin.sum_univ_two]
    show -2 < min ρ 0 + min (k-4-ρ) 0
    rw [min_eq_left hρ0, min_eq_left hρ']
    linarith
  · show -2 < ∑ i : Fin 1, min (([(0,-k/2)] : Marks).get i).2 0
    rw [Fin.sum_univ_one]
    show -2 < min (-k/2) 0
    have := hk.2
    rw [min_eq_left (by linarith [hk.1])]
    linarith

/-- **The rest of the path in the pocket after its visit.** -/
theorem restart_far (hk : flowing k) (hk2 : 2 < k) (hρ0 : ρ ≤ 0)
    (hρ' : k - 4 - ρ ≤ 0) (hl : (far k ρ).legal) :
    IGBlueprint.Conditional ((chordal k (far k ρ)).restrict (setStop wall).live) (setStop wall).cut
      (setStop wall).tail (fun c ν => ∃ U f a, IsComp (half \ c.trace) U ∧ ChordChart f U c.finish pole ∧
        CarriesMark f c 0 a ∧ HasLawOn (chordal k (endw k a)) (fun d => d.map f) ν) := by
  obtain ⟨hL, hR⟩ := neg_far hk hk2 hρ0 hρ'
  have hw := hl.1
  have hSv : (setStop wall).Valid := setStop_valid closed_wall
  have hgood := ae_goodSt hk.1 hw hL hR
  obtain ⟨K, hK, hR'⟩ := restart_live hk.1 hw hSv hgood c0_off
    (Λ := fun y => chordal k (segWord (far k ρ) y))
    (R := fun c f ν' => ∃ a, CarriesMark f c 0 a ∧ ν' = chordal k (endw k a))
    (by
      filter_upwards [hgood, ae_wordM hk.1 hw hL hR] with a ha hm hp
      have hpos : 0 < (hitE (setStop wall) a).toNNReal :=
        ENNReal.toNNReal_pos (hitE_ne_zero hSv c0_off ha) (hitE_lt_top hSv ha hp).ne
      show chordal k (a.reword (far k ρ) (hitE (setStop wall) a).toNNReal) =
        chordal k (segWord (far k ρ) ((setStop wall).cut a.path))
      rw [reword_eq_segWord (far k ρ) ha hm hpos, segment_hitE hSv ha hp])
    (by
      filter_upwards [hgood, ae_wordM hk.1 hw hL hR, N6_4Fin.ae_fine hk.1 hl,
        N7_2Fin.ae_facts ⟨hk.1, hk.2.le⟩ (N5_2.ready_of_legal hl)] with a ha hm hfi hfa hp
      obtain ⟨x, hx, hpos, hxt, hfirst⟩ := first_wall ha c0_off hp
      set t := (hitE (setStop wall) a).toNNReal with ht
      have hc := N14_2.carried ha hpos hw hfa.2.2.2.2.1 (0 : Fin 1)
      have hx0 : (far k ρ).xR (0 : Fin 1) = 0 := rfl
      rw [hx0] at hc
      refine ⟨_, (segment_hitE hSv ha hp) ▸ hc, ?_⟩
      show chordal k (segWord (far k ρ) ((setStop wall).cut a.path)) = _
      rw [← segment_hitE hSv ha hp, ← reword_eq_segWord (far k ρ) ha hm hpos]
      have hv : a.toDrive.right (far k ρ) (0 : Fin 1) t - a.W t =
          N6_4Fin.posR a.toDrive.realDriver t 0 := by
        rw [hfi.right (0 : Fin 1) t]
        unfold N6_4Fin.posR
        rw [N6_4Fin.realDriver_coe]
        rfl
      have hv0 := hc.1
      rw [hv] at hv0 ⊢
      refine N14_1.chordal_eq_of_cum hk.1 (N6_4Fin.reword_ordered hw hfi t) (endw_ordered hv0)
        fun s r hr => ?_
      have hx1 : x < 0 := by linarith
      have e1 := N6_4Fin.reword_left hfi t
      have e2 := N6_4Fin.reword_right hfi t
      have z0 := posL_zero ha hpos hx1 hxt hfirst (y := 0) (by linarith)
      have z1 := posL_zero ha hpos hx1 hxt hfirst (y := -1) hx
      rw [N14_1.cum_list', N14_1.cum_list']
      cases s
      · show (((a.reword (far k ρ) t).left).map _).sum = _
        rw [e1]
        show (if |N6_4Fin.posL a.toDrive.realDriver t 0| ≤ r then ρ else 0) +
          ((if |N6_4Fin.posL a.toDrive.realDriver t (-1)| ≤ r then k-4-ρ else 0) + 0) =
          (if |(0 : ℝ)| ≤ r then k - 4 else 0) + 0
        rw [z0, z1, abs_zero, ite_eq_left hr, ite_eq_left hr, ite_eq_left hr]
        ring
      · show (((a.reword (far k ρ) t).right).map _).sum = _
        rw [e2]
        show (if |N6_4Fin.posR a.toDrive.realDriver t 0| ≤ r then -k/2 else 0) + 0 =
          (if |(0 : ℝ)| ≤ r then 0 else 0) +
            ((if |N6_4Fin.posR a.toDrive.realDriver t 0| ≤ r then -k/2 else 0) + 0)
        simp)
  refine ⟨K, hK, hR'.mono fun c hc => ?_⟩
  obtain ⟨U, f, ν', h1, h2, ⟨a, h3, rfl⟩, h4⟩ := hc
  exact ⟨U, f, a, h1, h2, h3, h4⟩

end IGBlueprint.Lib.N15_8Fin

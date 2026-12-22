import IGBlueprint.Lib.N8_1_EndPointwise
import IGBlueprint.Lib.N8_1_GapZeroStable
import IGBlueprint.Lib.N8_1_EndUnsplit
import IGBlueprint.Lib.N8_1_EndMoving
import IGBlueprint.Lib.N8_4SideRel

/-! 8.4: the end marks of aligned fires, for `SideMoving` (copies of 8.1 lemmas). -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N8_1StageAlign
open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_2PassPrem
open InteractingSLE LQGMetric N42_1RecordOperations N8_2CodeCont
open InteractingSLE.MartChar.RealFlow

theorem side_GapZeroStable {k : ℝ} {s : Side} {w : Word} {v : ℕ → Word} {a : Stage} {b : ℕ → Stage}
    (hk : ordinary k) (hw : w.ordered) (hv : SideMoving s w v)
    (ha : FireOK k s w a) (ht : a.life ≠ ⊤) (hp : 0 < a.life)
    (hb : ∀ n, FireOK k s (v n) (b n)) {d : ℕ → ℝ≥0}
    (hd : Tendsto (fun n => (d n : ℝ)) atTop (𝓝 1))
    (hs : ∀ n, ScaledHit w (v n) a (b n) (d n)) (r : Side) (i : ℕ) (hi : i < (w.atSide r).length)
    (hz : gapAt a r (r.sign * position w r i) = 0) :
    ∀ᶠ n in atTop, gapAt (b n) r (r.sign * position (v n) r i) = 0 := by
  have _ := hi
  have hdil : ∀ n, gapAt a r (r.sign * position (v n) r i / d n) = 0 →
      gapAt (b n) r (r.sign * position (v n) r i) = 0 := fun n h => by
    rw [GapDilation ha (hb n) (hs n), h, mul_zero]
  have hpos : ∀ n, position w r i = 0 ↔ position (v n) r i = 0 := fun n => hv.2.1 n r i
  have hlim : Tendsto (fun n => position (v n) r i) atTop (𝓝 (position w r i)) := hv.2.2.1 r i
  have hx := sign_position_nonneg hw r i
  rcases hx.eq_or_lt with hx0 | hxpos
  · have h1 : position w r i = 0 := (mul_eq_zero.1 hx0.symm).resolve_left (sign_ne_zero' r)
    refine Eventually.of_forall fun n => hdil n ?_
    rw [(hpos n).1 h1, mul_zero, zero_div]
    rw [h1, mul_zero] at hz
    exact hz
  have h2 : r = s ∨ r = s.opp := by cases s <;> cases r <;> simp [Side.opp]
  rcases h2 with rfl | rfl
  swap
  · exfalso
    have hD := sideW_continuous ha.2.1 s.opp
    have hT : (0 : ℝ) ≤ a.life.toNNReal := a.life.toNNReal.coe_nonneg
    have hal := OppositeAlive ha ht hp hxpos
    have h3 := hal.lt_gImg hD (s := (a.life.toNNReal : ℝ)) ⟨hT, le_rfl⟩
    unfold gapAt at hz
    rw [rightImg_eq_gImg hD hT hal] at hz
    linarith
  obtain ⟨him, hiff⟩ := HitInterval ha ht hw hk hp
  have hXle := (hiff _).1 hz
  rcases hXle.lt_or_eq with hlt | heq
  · have h3 : Tendsto (fun n => r.sign * position (v n) r i / d n) atTop
        (𝓝 (r.sign * position w r i / 1)) := (hlim.const_mul _).div hd one_ne_zero
    rw [div_one] at h3
    filter_upwards [h3.eventually_lt_const hlt] with n hn
    exact hdil n ((hiff _).2 hn.le)
  · refine Eventually.of_forall fun n => hdil n ((hiff _).2 ?_)
    have hre : (a.η a.life.toNNReal).re = position w r i := by
      have h3 := congrArg (fun t => r.sign * t) heq
      have hss : r.sign * r.sign = 1 := by cases r <;> norm_num [Side.sign]
      simp only [← mul_assoc, hss, one_mul] at h3
      exact h3.symm
    have hfin : a.path.finish = realPt (position w r i) := by
      rw [(ZCodeTip ha ht).2.2.2]
      exact congrArg pt (Complex.ext (by simpa using hre) (by simpa using him))
    have hne : position w r i ≠ 0 := fun h => by rw [h, mul_zero] at hxpos; exact lt_irrefl _ hxpos
    have hlab := (hs n).label r i hne hfin
    have hdn : (0 : ℝ) < d n := NNReal.coe_pos.2 (hs n).pos
    have h4 : r.sign * position (v n) r i / d n = r.sign * position w r i := by
      rw [hlab]; field_simp
    rw [h4]
    exact heq.le

theorem side_EndPointwise {k : ℝ} {s : Side} {w : Word} {v : ℕ → Word} {a : Stage} {b : ℕ → Stage}
    (hk : ordinary k) (hw : w.ordered) (hv : SideMoving s w v)
    (ha : FireOK k s w a) (ht : a.life ≠ ⊤) (hp : 0 < a.life)
    (hb : ∀ n, FireOK k s (v n) (b n)) {d : ℕ → ℝ≥0}
    (hd : Tendsto (fun n => (d n : ℝ)) atTop (𝓝 1))
    (hs : ∀ n, ScaledHit w (v n) a (b n) (d n)) (r : Side) (i : ℕ) :
    let X := position (endWord a w) r i
    let Y := fun n => position (endWord (b n) (v n)) r i
    Tendsto Y atTop (𝓝 X) ∧ ∀ᶠ n in atTop, X = 0 ↔ Y n = 0 := by
  intro X Y
  have hbt : ∀ n, (b n).life ≠ ⊤ := fun n => by
    rw [(hs n).life]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top) ht
  rcases lt_or_ge i (w.atSide r).length with hi | hi
  swap
  · have hX : X = 0 := position_of_le (by rw [length_endWord]; exact hi)
    have hY : ∀ n, Y n = 0 := fun n =>
      position_of_le (by rw [length_endWord, side_length hv]; exact hi)
    refine ⟨?_, Eventually.of_forall fun n => by simp [hX, hY n]⟩
    rw [hX, show Y = fun _ => (0 : ℝ) from funext hY]
    exact tendsto_const_nhds
  have hX : X = r.sign * gapAt a r (r.sign * position w r i) := (EndCoordinates ha ht r).2 i hi
  have hY : ∀ n, Y n = r.sign * ((d n : ℝ) *
      gapAt a r (r.sign * position (v n) r i / d n)) := fun n => by
    have h1 := (EndCoordinates (hb n) (hbt n) r).2 i (by rw [side_length hv]; exact hi)
    rw [show Y n = position (endWord (b n) (v n)) r i from rfl, h1,
      GapDilation ha (hb n) (hs n)]
  have hlim : Tendsto (fun n => position (v n) r i) atTop (𝓝 (position w r i)) := hv.2.2.1 r i
  have hdne : ∀ n, (d n : ℝ) ≠ 0 := fun n => (NNReal.coe_pos.2 (hs n).pos).ne'
  have hsg := sign_ne_zero' r
  rcases (sign_position_nonneg hw r i).eq_or_lt with hx0 | hxpos
  · have h1 : position w r i = 0 := (mul_eq_zero.1 hx0.symm).resolve_left hsg
    have h2 : ∀ n, position (v n) r i = 0 := fun n => (hv.2.1 n r i).1 h1
    have hY' : ∀ n, Y n = (d n : ℝ) * X := fun n => by
      rw [hY n, hX, h1, h2 n, mul_zero, zero_div]; ring
    refine ⟨?_, Eventually.of_forall fun n => ?_⟩
    · have h3 := hd.mul_const X
      rw [one_mul] at h3
      exact h3.congr fun n => (hY' n).symm
    · rw [hY' n, mul_eq_zero, or_iff_right (hdne n)]
  by_cases hz : gapAt a r (r.sign * position w r i) = 0
  · have hX0 : X = 0 := by rw [hX, hz, mul_zero]
    have hev : ∀ᶠ n in atTop, Y n = 0 := by
      filter_upwards [side_GapZeroStable hk hw hv ha ht hp hb hd hs r i hi hz] with n hn
      have h1 := (EndCoordinates (hb n) (hbt n) r).2 i (by rw [side_length hv]; exact hi)
      rw [show Y n = position (endWord (b n) (v n)) r i from rfl, h1, hn, mul_zero]
    refine ⟨?_, ?_⟩
    · rw [hX0]
      exact tendsto_const_nhds.congr' (hev.mono fun n hn => hn.symm)
    · filter_upwards [hev] with n hn
      simp [hX0, hn]
  · have hal := GapAlive ha ht hw hk hp r hxpos hz
    have hc := (AliveGapLimit ha.2.1 r hxpos hal).1
    have h3 : Tendsto (fun n => r.sign * position (v n) r i / d n) atTop
        (𝓝 (r.sign * position w r i / 1)) := (hlim.const_mul _).div hd one_ne_zero
    rw [div_one] at h3
    have h4 := (hd.mul (hc.tendsto.comp h3)).const_mul r.sign
    rw [one_mul, ← hX] at h4
    have h5 : Tendsto Y atTop (𝓝 X) := h4.congr fun n => (hY n).symm
    have hX0 : X ≠ 0 := by rw [hX]; exact mul_ne_zero hsg hz
    refine ⟨h5, ?_⟩
    filter_upwards [h5.eventually_ne hX0] with n hn
    exact iff_of_false hX0 hn

theorem side_EndUnsplit {k : ℝ} {s : Side} {w : Word} {v : ℕ → Word} {a : Stage} {b : ℕ → Stage}
    (hk : ordinary k) (hw : w.ordered) (hv : SideMoving s w v)
    (ha : FireOK k s w a) (ht : a.life ≠ ⊤) (hp : 0 < a.life)
    (hb : ∀ n, FireOK k s (v n) (b n)) {d : ℕ → ℝ≥0}
    (hd : Tendsto (fun n => (d n : ℝ)) atTop (𝓝 1))
    (hs : ∀ n, ScaledHit w (v n) a (b n) (d n)) (r : Side) (hr : r = s) (i j : ℕ)
    (hi : position (endWord a w) r i ≠ 0)
    (hij : position (endWord a w) r i = position (endWord a w) r j) :
    ∀ n, position (endWord (b n) (v n)) r i = position (endWord (b n) (v n)) r j := by
  have _ := hd
  have hlt : ∀ m, position (endWord a w) r m ≠ 0 → m < (w.atSide r).length := fun m hm => by
    by_contra h
    exact hm (position_of_le (by rw [length_endWord]; exact not_lt.1 h))
  have hil := hlt i hi
  have hjl := hlt j (hij ▸ hi)
  have hXi := (EndCoordinates ha ht r).2 i hil
  have hXj := (EndCoordinates ha ht r).2 j hjl
  have hsg := sign_ne_zero' r
  have hg : gapAt a r (r.sign * position w r i) = gapAt a r (r.sign * position w r j) :=
    mul_left_cancel₀ hsg (by rw [← hXi, ← hXj]; exact hij)
  have hgi : gapAt a r (r.sign * position w r i) ≠ 0 := fun h => hi (by rw [hXi, h, mul_zero])
  have hxx : r.sign * position w r i = r.sign * position w r j := by
    rcases (sign_position_nonneg hw r i).eq_or_lt with hi0 | hipos
    · rcases (sign_position_nonneg hw r j).eq_or_lt with hj0 | hjpos
      · rw [← hi0, ← hj0]
      · have hal := GapAlive ha ht hw hk hp r hjpos (hg ▸ hgi)
        exact (AliveGapLimit ha.2.1 r hjpos hal).2 _ hg
    · have hal := GapAlive ha ht hw hk hp r hipos hgi
      exact ((AliveGapLimit ha.2.1 r hipos hal).2 _ hg.symm).symm
  have hww : position w r i = position w r j := mul_left_cancel₀ hsg hxx
  intro n
  have hvv : position (v n) r i = position (v n) r j := by
    by_cases h0 : position w r i = 0
    · exact (show position (v n) r i = 0 from (hv.2.1 n r i).1 h0).trans
        (show position (v n) r j = 0 from (hv.2.1 n r j).1 (show position w r j = 0 from hww.symm.trans h0)).symm
    · subst hr
      exact hv.2.2.2 i j h0 hww n
  have hbt : (b n).life ≠ ⊤ := by
    rw [(hs n).life]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top) ht
  rw [(EndCoordinates (hb n) hbt r).2 i (by rw [side_length hv]; exact hil),
    (EndCoordinates (hb n) hbt r).2 j (by rw [side_length hv]; exact hjl), hvv]

theorem side_EndMoving {k : ℝ} {s : Side} {w : Word} {v : ℕ → Word} {a : Stage} {b : ℕ → Stage}
    (hk : ordinary k) (hw : w.ordered) (hv : SideMoving s w v)
    (ha : FireOK k s w a) (ht : a.life ≠ ⊤) (hp : 0 < a.life)
    (hb : ∀ n, FireOK k s (v n) (b n)) {d : ℕ → ℝ≥0}
    (hd : Tendsto (fun n => (d n : ℝ)) atTop (𝓝 1))
    (hs : ∀ n, ScaledHit w (v n) a (b n) (d n)) :
    ∃ M : ℕ, SideMoving s (endWord a w) (fun n => endWord (b (n+M)) (v (n+M))) := by
  have hbt : ∀ n, (b n).life ≠ ⊤ := fun n => by
    rw [(hs n).life]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top) ht
  have hpt := side_EndPointwise hk hw hv ha ht hp hb hd hs
  have hside : ∀ r : Side, ∀ᶠ n in atTop, ∀ i : ℕ,
      position (endWord a w) r i = 0 ↔ position (endWord (b n) (v n)) r i = 0 := by
    intro r
    have h1 : ∀ᶠ n in atTop, ∀ i : Fin (w.atSide r).length,
        position (endWord a w) r i = 0 ↔ position (endWord (b n) (v n)) r i = 0 :=
      eventually_all.2 fun i => (hpt r i).2
    filter_upwards [h1] with n hn i
    rcases lt_or_ge i (w.atSide r).length with hi | hi
    · exact hn ⟨i, hi⟩
    · exact iff_of_true (position_of_le (by rw [length_endWord]; exact hi))
        (position_of_le (by rw [length_endWord, side_length hv]; exact hi))
  obtain ⟨M, hM⟩ := eventually_atTop.1 ((hside .left).and (hside .right))
  refine ⟨M, fun n r => ?_, fun n r i => ?_, fun r i => ?_, fun i j h0 hij n => ?_⟩
  · rw [(EndCoordinates (hb (n+M)) (hbt _) r).1, (EndCoordinates ha ht r).1]
    exact hv.1 (n+M) r
  · have h := hM (n+M) (Nat.le_add_left M n)
    cases r
    · exact h.1 i
    · exact h.2 i
  · exact (hpt r i).1.comp (tendsto_add_atTop_nat M)
  · exact side_EndUnsplit hk hw hv ha ht hp hb hd hs s rfl i j h0 hij (n+M)

end IGBlueprint.Lib.N8_1StageAlign

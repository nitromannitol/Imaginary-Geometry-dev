import IGBlueprint.Lib.N69_3FinJpb
import IGBlueprint.Lib.N63_6FinTpl
import IGBlueprint.Lib.N69_3FinJcu

/-!
# Node 69.3, `JunctStep`: the joint fits

**`fits_joint`**: the last strand of the copy `i` and the first strand of the copy `i+1`, seen from the side of the joints, fit the joint in the sense of 62.6.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N69_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin (Path)
open IGBlueprint.Lib.N69_2Fin (ofV cpyN)
open IGBlueprint.Lib.N62_6Fin (fitsJoint)
open IGBlueprint.Lib.N62_6Fin.QC (chF chF_sector chF_real chG chG_sector chI chI_sector)

theorem right_real (s : Side) (x : ℝ) : s.toRight (realPt x) = realPt (s.sign * x) := by
  cases s
  · show mirror (realPt x) = realPt (-1 * x); rw [N43_3Fin.mirror_realPt]; congr 1; ring
  · show realPt x = realPt (1 * x); rw [one_mul]

/-- What is used of a stage, seen from the side `s`. -/
structure Seen (s : Side) (A : HeldStage) (w : Word) (h : HField) : Prop where
  word : A.w = s.select w.swap w
  fld : A.h = sgF s h

theorem Seen.tot {s : Side} {A : HeldStage} {w : Word} {h : HField} (H : Seen s A w h) : A.w.total .right = w.total s ∧ A.w.total .left = w.total s.opp := by
  rw [H.word]
  cases s
  · exact ⟨total_swap w .right, total_swap w .left⟩
  · exact ⟨rfl, rfl⟩

theorem Seen.cum {s : Side} {A : HeldStage} {w : Word} {h : HField} (H : Seen s A w h) : A.w.cum .right 0 = w.cum s 0 ∧ A.w.cum .left 0 = w.cum s.opp 0 := by
  rw [H.word]
  cases s
  · exact ⟨N5_4.cum_swap w .right 0, N5_4.cum_swap w .left 0⟩
  · exact ⟨rfl, rfl⟩

variable {a : Arrival} {i : ℕ} {ψ : ℝ} {b : Steps} {u : BoundaryPlan} {n : ℕ}

/-- **The joint fits.** -/
theorem fits_joint (hz : N62_7Fin.Slit a.stem a.z a.x a.port a.seam) (hreg : a.regularHit) (hlaw : a.jumpLaw) (hθ : a.θ = Side.right.θ) (hi : i < a.index.natAbs)
    (hP : Path a.k b u (ofV a i)) (hd : (Outward.atStage a.k b u (ofV a i) n).state.done = false) {w₀ : Word} {A B : HeldStage} {v : ℕ → ℝ}
    (hA : Seen (jS a) A ((Outward.atStage a.k b u (ofV a i) n).state.turn a.k ψ) (shift (Outward.atStage a.k b u (ofV a i) n).state.h (ψ * chi a.k)))
    (hB : Seen (jS a) B w₀ (shift (ofV a (i+1)) (ψ * chi a.k))) (hv : ∀ q : ℚ, ∃ m, v m = q)
    (hpr : A.probes = fun m => prb (jS a) (v m) (chf (Outward.atStage a.k b u (ofV a i) n))) (hl : A.X.life = ⊤) (hb : 0 < jB a i ψ) (hg : -2 < jG a i ψ)
    (t1 : ((Outward.atStage a.k b u (ofV a i) n).state.turn a.k ψ).total (jS a) = jG a i ψ)
    (t2 : ((Outward.atStage a.k b u (ofV a i) n).state.turn a.k ψ).total (jS a).opp = jB a i ψ / lam a.k - 2)
    (c1 : w₀.cum (jS a) 0 = jG a i ψ) (c2 : w₀.cum (jS a).opp 0 = jB a i ψ / lam a.k) :
    ∃ r F, fitsJoint N43_3Fin.flip a (jS a) (jB a i ψ) r A B F (chQ a i) (mk (fun m => (jS a).sign * v m) i a) ∧
      ∀ p ∈ EndChart.base r, (jS a).toRight ((Outward.atStage a.k b u (ofV a i) n).state.chart ((jS a).toRight (F.f p))) = (chF (gp a i)).f p := by
  set s := jS a with hs
  have hs2 := sg_sq s
  have hG : 0 < gp a i := jS_gap hz.mid i
  have hW : 0 < a.width := width_pos hz.mid
  have hgeo := ((hP.st n).live hd).1.geo
  obtain ⟨B₀, hB0, hBt⟩ := trace_bdd hgeo
  obtain ⟨F, r₁, h1, h2⟩ := stage_chart hP hd s hG
  set m := min (min r₁ (gp a i)) (min a.width (gp a i ^ 2 / (B₀ + 1))) with hm
  have m0 : 0 < m := lt_min (lt_min h1 hG) (lt_min hW (by positivity))
  set r := m / 2 with hr
  have r0 : 0 < r := half_pos m0
  have rm : r < m := half_lt_self m0
  have r1 : r < r₁ := rm.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have r2 : r < gp a i := rm.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have r3 : r < a.width := rm.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have r4 : r < gp a i ^ 2 / (B₀ + 1) := rm.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨h3, h4, h5⟩ := h2 r r0 r1
  refine ⟨r, F, ⟨hreg, hlaw, hb, hg, ⟨hA.tot.1.trans t1, hA.tot.2.trans t2⟩, hl, hB.cum.1.trans c1, hB.cum.2.trans c2, h3, ?_, ?_, ?_, ?_⟩, h4⟩
  · unfold chQ; split_ifs
    exacts [chI_sector r0, chG_sector hW r0 r3]
  · rw [hA.fld, h5]; exact end_view hz.mid hθ hi.ne ψ
  · rw [hB.fld]; exact start_view hz.mid hθ ψ
  · intro x₀ hx₀
    set y₀ := gp a i + gp a i ^ 2 / x₀ with hy₀
    have hG2 : 0 < gp a i ^ 2 := by positivity
    have e0 : gp a i ^ 2 / (y₀ - gp a i) = x₀ := by
      rw [hy₀, add_sub_cancel_left, div_div_cancel₀ hG2.ne']
    have hyG : gp a i < y₀ := by rw [hy₀]; have := div_pos hG2 hx₀.1; linarith
    have hc : ContinuousAt (fun y => gp a i ^ 2 / (y - gp a i)) y₀ := continuousAt_const.div (by fun_prop) (sub_ne_zero.2 hyG.ne')
    refine mem_closure_iff_nhds.2 fun U hU => ?_
    have h6 : ∀ᶠ y in 𝓝 y₀, gp a i ^ 2 / (y - gp a i) ∈ U ∩ Ioo 0 r ∧ gp a i < y :=
      (hc.eventually (by show _ ∈ 𝓝 (gp a i ^ 2 / (y₀ - gp a i)); rw [e0]; exact inter_mem hU (Ioo_mem_nhds hx₀.1 hx₀.2))).and (lt_mem_nhds hyG)
    obtain ⟨O, hO, hO1, hO2⟩ := eventually_nhds_iff.1 h6
    obtain ⟨y, hy⟩ := Rat.denseRange_cast.exists_mem_open hO1 ⟨y₀, hO2⟩
    obtain ⟨⟨h7, h8⟩, h9⟩ := hO _ hy
    set x := gp a i ^ 2 / ((y:ℝ) - gp a i) with hx
    have hyx : (y:ℝ) = gp a i + gp a i ^ 2 / x := by rw [hx, div_div_cancel₀ hG2.ne']; ring
    have hyB : B₀ < y := by
      have : B₀ + 1 < gp a i ^ 2 / x := by
        rw [lt_div_iff₀ h8.1, mul_comm, ← lt_div_iff₀ (by linarith)]; exact h8.2.trans r4
      rw [hyx]; linarith
    have hE : (chF (gp a i)).f (realPt (-x)) = realPt y := by
      rw [chF_real hG (neg_ne_zero.2 h8.1.ne'), hyx]; congr 1; rw [div_neg]; ring
    obtain ⟨p, hp⟩ := hv y
    refine ⟨x, h7, ⟨h8, ?_⟩, ?_⟩
    · obtain ⟨⟨t, ht, h10⟩, -⟩ := h3.2.2.2.2.2.2.2.2 x h8
      rw [ite_eq_left rfl] at ht
      have ht : 0 < t := by have : 0 < (1:ℝ) * t := ht; linarith
      refine ⟨t, ⟨p, ?_⟩, h10⟩
      rw [hpr]
      show prb s (v p) _ = t
      rw [hp]
      have h11 := h4 (realPt (Side.left.sign * x)) (real_base r0 (by rw [show Side.left.sign = (-1:ℝ) from rfl, neg_one_mul, abs_neg, abs_of_pos h8.1]; exact h8.2))
      rw [← h10, show Side.left.sign * x = -x from neg_one_mul x, hE, right_real] at h11
      have h12 := congrArg s.toRight h11
      rw [right_right, right_real] at h12
      exact prb_eq hgeo hBt hyB (hB0.trans hyB) ht h12 fun z => ite_eq_left (N7_3Fin.realPt_mem z)
    · have h13 : a.place s (realPt (-a.width - x)) = toO a i (realPt (s.sign * y)) := by
        have h14 := end_place hz.mid hi.ne (realPt (-x))
        rw [show (chF (-((jS a).sign * N69_2Fin.gapV a i))).f (realPt (-x)) = realPt y from hE, right_real] at h14
        rw [← h14]
        congr 1
        show pt _ = pt _
        push_cast; ring_nf
      have h15 : ∃ z : ℝ, a.place s (realPt (-a.width - x)) = realPt z := by
        rw [N63_6Fin.place_line]
        have hout : a.port s + s.sign * (-a.width - x) ∉ Icc (a.port .left) (a.port .right) := by
          have hw : a.width = a.port .right - a.port .left := rfl
          clear_value s
          cases s
          · show ¬ (_ ≤ a.port .left + (-1:ℝ) * _ ∧ a.port .left + (-1:ℝ) * _ ≤ _)
            intro h; linarith [h.2, h8.1]
          · show ¬ (_ ≤ a.port .right + (1:ℝ) * _ ∧ a.port .right + (1:ℝ) * _ ≤ _)
            intro h; linarith [h.1, h8.1]
        obtain ⟨z, -, h⟩ := (N62_7Fin.geomStep _ _ _ _ _ hz).2.1 _ hout
        exact ⟨z, h⟩
      obtain ⟨z, hz'⟩ := h15
      refine ⟨z, ⟨p, ?_⟩, hz'.symm⟩
      show (value (toO a (cpyN a i) (realPt (s.sign * v p)))).re = z
      rw [show cpyN a i = i from min_eq_left hi.le, hp, ← h13, hz']; rfl

end IGBlueprint.Lib.N69_3Fin

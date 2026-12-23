import IGBlueprint.Lib.N79_1JrwDat
import IGBlueprint.Lib.N79_1StySpl
import IGBlueprint.Lib.N79_1TrwFin
import IGBlueprint.Lib.N79_1FedJrtEnd

/-!
# `JoinRootAt` of node 79.1, for either line

`joinRootAt_of`: from the followed line in the disk, `MissAt` and `WeightAt`. `joinRootAt_true : DiskRefAt true → JoinRootAt true`. The proof of `N79_1FedJrt.joinRoot_of`:
the half-plane field of the common space has the data of the edge plus the angle of the line, so there the line has the angle 0 and `N79_1FedJrt.half_join` applies as it stands.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal Classical

namespace IGBlueprint.Lib.N79_1Jrw

open IGBlueprint IGBlueprint.Lib IGBlueprint.QLines IGBlueprint.AnnularCut IGBlueprint.Lib.N79_1Fed IGBlueprint.Lib.N79_1FedTsd IGBlueprint.Lib.N79_1FedSnd
open IGBlueprint.Lib.N79_1FedPsd IGBlueprint.Lib.N79_1FedJrt IGBlueprint.Lib.N79_1Sty IGBlueprint.Lib.N79_1Trw
open IGBlueprint.Lib.N79_1Edge (rot halfD continuous_rot injective_rot rot_pt)
open IGBlueprint.Lib.N79_1PosSta (jumps height_const edgeSteps_spec edgeWord)
open IGBlueprint.Lib.N79_1RulOrd (Graph)
open IGBlueprint.Lib.N79_1Cross (ext)
open IGBlueprint.Lib.N79_1RulCal (Hold Edged)
open IGBlueprint.Lib.N79_1Clo (lineIn lineIn_spec InHalf ae_lineIn edgeLine_rot)
open IGBlueprint.Lib.N24_2Fin (pd measurable_pd)

attribute [local instance] N22_1Fin.fldStd
attribute [-instance] curveTopology

variable {s₀ : Bool} {p : PairParameters} {I : AnnularCut}

theorem edged_half {c ε y : ℝ} {f : Fld (halfDisc c ε)} (h : Edged p I s₀ c ε y f) : InHalf c ε y (lineIn p I s₀ c ε y f) := by
  obtain ⟨_, _, -, -, -, h⟩ := h; exact h

/-- The data of the edge plus a constant, less the constant. -/
theorem law_back (s₀ : Bool) (p : PairParameters) (I : AnnularCut) (c ε : ℝ) :
    (stepsAt s₀ p I c ε).law.map (fun g => shift g (-(pathAngle p s₀ * chi p.q))) = (I.edgeSteps p c ε).law := by
  rw [N63_3Fin.law_shift (stepsAt_valid s₀ p I c ε)]
  refine congrArg Steps.law ?_
  show (⟨_, _⟩ : Steps) = ⟨_, _⟩
  exact congrArg (fun f => (⟨f, (I.edgeSteps p c ε).changes⟩ : Steps)) (funext fun x => add_neg_cancel_right _ _)

/-- **One line of the half-plane field**, with the angle 0, and the line of the edge. -/
theorem ae_half (hp : p.good) {c ε y : ℚ} (hy : |(y:ℝ) - c| < ε) (hW : (edgeWord p I s₀ c ε y).ready) : ∀ᵐ g ∂(stepsAt s₀ p I c ε).law,
    Joined (stepsAt s₀ p I c ε) p.q (-(y:ℝ)) 0 g ∧ Ln (stepsAt s₀ p I c ε) p.q (-(y:ℝ)) 0 g ∧
      InHalf c ε y (lineIn p I s₀ c ε y (shift (restrictField (halfDisc c ε) g) (-(pathAngle p s₀ * chi p.q)))) ∧
      lineIn p I s₀ c ε y (shift (restrictField (halfDisc c ε) g) (-(pathAngle p s₀ * chi p.q))) = ((stepsAt s₀ p I c ε).line p.q (-(y:ℝ)) 0 g).through (halfD c ε)ᶜ := by
  have hb := (edgeSteps_spec p I (c : ℝ) ε).1
  have hb' := stepsAt_valid s₀ p I (c : ℝ) ε
  have hW' : ((stepsAt s₀ p I c ε).word p.q (-(y:ℝ)) 0).ready := by
    unfold stepsAt; rw [N79_1FedSnf.word_shift hb p.q (-(y:ℝ)) (θ' := pathAngle p s₀) (by rw [zero_mul, add_zero])]; exact hW
  have h1 := (ae_lineIn hp hy hW).and (lineIn_spec hp hy hW).2
  rw [← law_back s₀ p I c ε] at h1
  filter_upwards [half_join hp.1 hb' hW', ae_ln hp.1 hb' hW', ae_of_ae_map (N79_1FedSnf.meas_shift _).aemeasurable h1] with g g1 g2 ⟨g3, g4⟩
  have e : restrictField (halfDisc c ε) (shift g (-(pathAngle p s₀ * chi p.q))) = shift (restrictField (halfDisc c ε) g) (-(pathAngle p s₀ * chi p.q)) :=
    N29_12Fin.restrict_shift (N79_1Clo.halfDisc_le _ _) g _
  have e2 := N79_1FedSnf.line_shift hb p.q (-(y:ℝ)) (θ := pathAngle p s₀) rfl (shift g (-(pathAngle p s₀ * chi p.q)))
  rw [N25_2Pin.shift_shift, neg_add_cancel, N25_2Pin.shift_zero] at e2
  rw [e] at g3 g4
  exact ⟨g1, g2, g3, g4.trans (congrArg (fun L : Curve => L.through (halfD c ε)ᶜ) e2.symm)⟩

/-- **`JoinRootAt`**, from the followed line in a disk. -/
theorem joinRootAt_of (hD : DiskRefAt s₀) (hM : MissAt s₀) (hWt : WeightAt s₀) : JoinRootAt s₀ := by
  intro p I hp hI hs ht x hx L hL c ε P hP
  have hb := stepsAt_valid s₀ p I (c : ℝ) ε
  have hc := cset_aeS (s₀ := s₀) hp hI hs ht hL
  have fst_ae : ∀ {Q : DiskPair → Prop}, (∀ᵐ w ∂L (refWordAt p I s₀), Q w) → ∀ᵐ ω ∂P, Q (pd ω.1) := fun {Q} h => by
    have h1 := ae_code hc h
    rw [← hP.fst] at h1
    exact ae_of_ae_map measurable_fst.aemeasurable h1
  have k1 : ∀ᵐ ω ∂P, ∀ y : ℚ, |(y:ℝ) - c| < ε → (edgeWord p I s₀ c ε y).ready →
      Joined (stepsAt s₀ p I c ε) p.q (-(y:ℝ)) 0 ω.2 ∧ Ln (stepsAt s₀ p I c ε) p.q (-(y:ℝ)) 0 ω.2 ∧
        InHalf c ε y (lineIn p I s₀ c ε y (shift (restrictField (halfDisc c ε) ω.2) (-(pathAngle p s₀ * chi p.q)))) ∧
        lineIn p I s₀ c ε y (shift (restrictField (halfDisc c ε) ω.2) (-(pathAngle p s₀ * chi p.q))) =
          ((stepsAt s₀ p I c ε).line p.q (-(y:ℝ)) 0 ω.2).through (halfD c ε)ᶜ := by
    refine ae_all_iff.2 fun y => ?_
    by_cases hW : |(y:ℝ) - c| < ε ∧ (edgeWord p I s₀ c ε y).ready
    · filter_upwards [ae_of_ae_map measurable_snd.aemeasurable (hP.snd.ae_le (ae_half hp hW.1 hW.2))] with ω h _ _ using h
    · exact .of_forall fun _ a1 a2 => absurd ⟨a1, a2⟩ hW
  filter_upwards [k1, hP.same, fst_ae (ae_linesAt hp hI hs ht hx hL), fst_ae (sided_refS s₀ hD p I hp hI hs ht x hx L hL),
    fst_ae (turnAt_ref s₀ hD p I hp hI hs ht x hx L hL), fst_ae (hM p I hp hI hs ht x hx L hL),
    fst_ae (hWt p I hp hI hs ht x hx L hL), fst_ae (edged_allS hp hI hs ht hx hL s₀)] with ω w0 ws w1 w2 w3 w4 w5 w6
  intro A hA h hh y₀ a t τ hR q hq
  have H := w1 h hh
  have hE₀ := w6 h hh
  have gr := line_graphS hx.1 hA
  have hO := hR.ok
  have h0r : (0:ℝ) < ε := by exact_mod_cast hO.pos
  have ht0 : 0 < t := hR.pos.trans hR.lt
  have it : t ∈ Icc (0:ℝ) 1 := ⟨ht0.le, hR.lt1.le⟩
  have w3' := w3 A hA h hh t ⟨ht0, hR.lt1⟩ hR.past
  have hg : hgtA A t = q := by unfold hgtA; rw [hq]; simp
  have hj : q ∉ jumps I := hg ▸ (w4 A hA h hh).1 t ⟨ht0, hR.lt1⟩ hR.base
  have hd := data_atS hp hx gr hA.1 H (edged_half (hE₀ c ε y₀ hO.pos hO.small hO.lt hO.near (.inr ⟨y₀, rfl⟩) hO.ready)) hR w3' (w4 A hA h hh).1 (w5 A hA h hh c ε hO.pos hO.small hO.lt)
  rw [hg] at hd
  have rA : A.run t = pt ((q:ℂ) * Complex.I) := by rw [← hq, ← Graph.ext_mid it]; exact (gr.pt_ext it).symm
  have hqc : |q - c| < ε := by
    obtain ⟨w, hw, e⟩ := hR.near
    have h1 : w = (q:ℂ) * Complex.I := OnePoint.coe_injective (e.trans rA)
    rw [mem_ball_iff_norm, h1, ← sub_mul, norm_mul, Complex.norm_I, mul_one] at hw
    have h2 : (q:ℂ) - ((c:ℝ):ℂ) = ((q - c : ℝ):ℂ) := by push_cast; ring
    rwa [h2, Complex.norm_real, Real.norm_eq_abs] at hw
  have hG := good_edgeS h0r hqc hj hd
  -- the line of the edge in the half-plane
  obtain ⟨J, l0, lin, lth⟩ := w0 y₀ hO.near hO.ready
  have hF : I.edgeField p h c ε = shift (restrictField (halfDisc c ε) ω.2) (-(pathAngle p s₀ * chi p.q)) := by
    rw [ws]; unfold readAt; rw [N79_1FedSnf.shift_neg]; exact edge_is_read hp hI hs ht (by unfold mid; constructor <;> linarith [hx.1, hx.2]) hO.small hO.lt hh
  have eE : I.edgeLine p s₀ c ε y₀ h = (((stepsAt s₀ p I c ε).line p.q (-(y₀:ℝ)) 0 ω.2).through (halfD c ε)ᶜ).map rot := by
    rw [edgeLine_rot (hF ▸ lin), hF, lth]
  rw [lth] at lin
  set L₀ := (stepsAt s₀ p I c ε).line p.q (-(y₀:ℝ)) 0 ω.2 with hL₀
  set T := L₀.firstTime (halfD c ε)ᶜ with hTd
  have hTI := N37_3.firstTime_mem L₀ (halfD c ε)ᶜ
  have hT0 : 0 < T := (N79Edges.of_through_simple lin.simple).1
  have hrq : ∀ {s : ℝ}, rot (L₀.run s) = A.run t → L₀.run s = realPt (-q) := fun {s} e => by
    refine injective_rot (e.trans (rA.trans ?_))
    show _ = pt (-Complex.I * ((-q : ℝ):ℂ))
    congr 1; push_cast; ring
  obtain ⟨u, hu, hu1, hu2⟩ := edge_clock lin.simple eE ⟨hR.time.1.le, hR.time.2⟩
  have hLq := hrq (hu1.symm.trans hR.at_time)
  have hτ1 : τ < 1 := by
    refine lt_of_le_of_ne hR.time.2 fun e => ?_
    -- the end of the line of the edge
    have h1 : (L₀.through (halfD c ε)ᶜ).run 1 = realPt (-q) := by
      obtain ⟨φ, g1, g2⟩ := N62_7Fin.map_clock lin.simple (F := rot) continuous_rot.continuousOn
      rw [← eE] at g2
      have g3 := g2 1 ⟨zero_le_one, le_rfl⟩
      rw [g1.one, show (I.edgeLine p s₀ c ε y₀ h).run 1 = A.run t from e ▸ hR.at_time, rA] at g3
      refine injective_rot (g3.symm.trans ?_)
      show _ = pt (-Complex.I * ((-q : ℝ):ℂ))
      congr 1; push_cast; ring
    have hm : realPt (-q) ∈ halfD c ε := ⟨((-q : ℝ):ℂ), ⟨by simp, by
      rw [show ((-q : ℝ):ℂ) + ((c:ℝ):ℂ) = ((-(q - c) : ℝ):ℂ) by push_cast; ring, Complex.norm_real, Real.norm_eq_abs, abs_neg]; exact hqc⟩, rfl⟩
    have h3 := exit_end l0.half (h1 ▸ hm)
    have h4 : L₀.run 1 = realPt (-q) := by
      rw [← h1]; exact ((N1_1.part_run L₀ hTI ⟨zero_le_one, le_rfl⟩).trans (by rw [mul_one, h3])).symm
    rcases l0.last with h5 | ⟨z, h5, h6⟩
    · exact OnePoint.infty_ne_coe _ (h5.symm.trans h4)
    · have : z = -q := Complex.ofReal_injective (OnePoint.coe_injective (h5.symm.trans h4))
      exact h6 (this ▸ hG)
  have hτ : τ ∈ Ioo (0:ℝ) 1 := ⟨hR.time.1, hτ1⟩
  have huI := hu2 hτ
  have hu₀ : T * u ∈ Ioo 0 T := ⟨mul_pos hT0 huI.1, by nlinarith [huI.2]⟩
  -- the side of the root of the edge
  have eA : ext A t = (q:ℂ) * Complex.I := by rw [Graph.ext_mid it, hq]
  obtain ⟨v, hv, hvs⟩ := (w4 A hA h hh).2 a t hR.pos.le hR.lt hR.lt1.le
  have hvI : v ∈ Ioo (0:ℝ) 1 := ⟨hR.pos.trans hv.1, hv.2.trans hR.lt1⟩
  have hvs' : ext A v ∈ I.openStrip := by
    obtain ⟨z, hz, e⟩ := hvs
    rw [Graph.ext_mid ⟨hvI.1.le, hvI.2.le⟩, ← e]; exact hz
  obtain ⟨s1, s2⟩ := edge_sideS hp hI h0r hO.small gr hA.1 (hE₀ c ε y₀ hO.pos hO.small hO.lt hO.near (.inr ⟨y₀, rfl⟩) hO.ready) hR.pos hR.lt hR.lt1 hR.sub hτ hR.at_time (by rw [eA]; simp)
    ⟨v, hv, hvs', w3' v ⟨hvI.1, hv.2⟩ hvs, w2 A hA h hh v hvI hvs⟩
  rw [show (ext A t).im = q by rw [eA]; simp] at s1 s2
  -- the lines from near roots
  obtain ⟨δ₁, hδ₁, hJ⟩ := J (T * u) ⟨hu₀.1, hu₀.2.trans_le hTI.2⟩ (-q) hLq hG
  obtain ⟨δ₂, hδ₂, hG₂⟩ := N79_1Cov.good_near hG
  refine ⟨hτ1, min δ₁ δ₂, lt_min hδ₁ hδ₂, fun y hy => ⟨?_, fun hTo => ?_⟩⟩
  · obtain ⟨C₁, c1, c2⟩ := hG₂ (-(y:ℝ)) (by rw [show -(y:ℝ) - -q = -(y - q) by ring, abs_neg]; exact hy.trans_le (min_le_right _ _))
    exact ready_near hp.1.1 hb c1 c2
  · have hcast : (((-y : ℚ)) : ℝ) = -(y:ℝ) := by push_cast; ring
    obtain ⟨hLs, σ, hσ, hN⟩ := hJ (-y) (by rw [hcast, show -(y:ℝ) - -q = -(y - q) by ring, abs_neg]; exact hy.trans_le (min_le_left _ _)) (by
      rw [hcast, show (-(y:ℝ) - -q) * (-q - -(y₀:ℝ)) = (q - y) * (y₀ - q) by ring]
      rcases hTo with ⟨g1, g2⟩ | ⟨g1, g2⟩
      · exact mul_neg_of_pos_of_neg (by linarith) (by linarith [s1 g1])
      · exact mul_neg_of_neg_of_pos (by linarith) (by linarith [s2 g1]))
    rw [hcast] at hLs hN
    refine follow ⟨hR.pos.le, hR.lt, hR.lt1.le⟩ (fun v hv => ?_) l0.simple hLs hTI.2 ?_ ⟨hu₀.1.le, hu₀.2⟩ hσ (hR.at_time.symm.trans hu1) hN
    · obtain ⟨p₀, hp₀, q₀, hq₀, e⟩ := hR.sub
      refine N67_1Fin.part_sub hp₀.1 hq₀.1 hq₀.2 ?_
      rw [e, N15_1.trace_part _ hR.pos.le hR.lt.le hR.lt1.le]
      exact ⟨v, hv, rfl⟩
    · rw [eE, N62_6Fin.trace_map' continuous_rot.continuousOn]
      congr 1
      exact N15_1.trace_part _ le_rfl hTI.1 hTI.2

/-- **`JoinRootAt true`**, from the followed line for the words of the cuts; this is what `fore_followed` gives. -/
theorem joinRootAt_true (hD : DiskRefAt true) : JoinRootAt true := joinRootAt_of hD missAt_proved (weightAt_ref hD)

/-- The same from `DiskFollowAt true`. -/
theorem joinRootAt_true_disk (hD : DiskFollowAt true) : JoinRootAt true := joinRootAt_true (disk_ref true hD)

end IGBlueprint.Lib.N79_1Jrw

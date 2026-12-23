import IGBlueprint.Lib.N79_1FedJrtDat
import IGBlueprint.Lib.N79_1FedTaiEnd

/-!
# `JoinRoot` of node 79.1

`joinRoot_of : DiskFollowStep → JoinRoot`. The line of the edge is a quarter turn of a line of the half-plane field, stopped at its exit from the half disc. `half_join` gives the
lines from near roots; `data_at` the data at the contact; `edge_side` the side of the root of the edge line (here `DiskFollowStep` is used).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal Classical

namespace IGBlueprint.Lib.N79_1FedJrt

open IGBlueprint IGBlueprint.Lib IGBlueprint.QLines IGBlueprint.AnnularCut IGBlueprint.Lib.N79_1Fed IGBlueprint.Lib.N79_1FedTsd
open IGBlueprint.Lib.N79_1FedPsd IGBlueprint.Lib.N79_1FedRtd
open IGBlueprint.Lib.N79_1Edge (rot halfD continuous_rot injective_rot rot_pt)
open IGBlueprint.Lib.N79_1PosSta (jumps height_const edgeSteps_spec)
open IGBlueprint.Lib.N79_1RulOrd (Graph)
open IGBlueprint.Lib.N79_1Cross (ext)
open IGBlueprint.Lib.N79_1RulCal (Hold)
open IGBlueprint.Lib.N79_1Clo (lineIn lineIn_spec InHalf ae_lineIn edgeLine_rot)
open IGBlueprint.Lib.N24_2Fin (pd measurable_pd)

attribute [local instance] N22_1Fin.fldStd
attribute [-instance] curveTopology

/-- A neighbourhood before the quarter turn. -/
theorem rot_near {q : Sph} {P : Sph → Prop} (h : ∀ᶠ z in 𝓝 q, P z) : ∀ᶠ z in 𝓝 (rot q), ∀ z', rot z' = z → P z' := by
  have h1 : IsClosedEmbedding rot := continuous_rot.isClosedEmbedding injective_rot
  rw [h1.toIsInducing.nhds_eq_comap, eventually_comap] at h
  exact h

/-- The line of the edge in the clock of the line `L` of the half-plane. -/
theorem edge_clock {E L : Curve} {S : Set Sph} (hs : (L.through S).Simple) (e : E = (L.through S).map rot) {τ : ℝ} (hτ : τ ∈ Icc (0:ℝ) 1) :
    ∃ u ∈ Icc (0:ℝ) 1, E.run τ = rot (L.run (L.firstTime S * u)) ∧ (τ ∈ Ioo (0:ℝ) 1 → u ∈ Ioo (0:ℝ) 1) := by
  obtain ⟨φ, h1, h2⟩ := N62_7Fin.map_clock hs (F := rot) continuous_rot.continuousOn
  rw [← e] at h2
  obtain ⟨u, hu, rfl⟩ := h1.surj hτ
  exact ⟨u, hu, (h2 u hu).trans (congrArg rot (N1_1.part_run L (N37_3.firstTime_mem L S) hu)), fun h => time_in h1 hu rfl h⟩

/-- **From the half-plane to the edge.** `L₀` is the line of the edge in the half-plane, up to its time `T`; `L` is a second line, near the contact the same line. -/
theorem follow {A E L₀ L : Curve} {a t T u₀ σ : ℝ} (ht : 0 ≤ a ∧ a < t ∧ t ≤ 1) (hAE : ∀ v ∈ Icc a t, A.run v ∈ E.trace) (hL₀ : L₀.Simple) (hL : L.Simple)
    (hT : T ≤ 1) (hE : E.trace = rot '' (L₀.run '' Icc 0 T)) (hu₀ : u₀ ∈ Ico 0 T) (hσ : σ ∈ Ioo (0:ℝ) 1) (hAt : A.run t = rot (L₀.run u₀)) (hN : Near L₀ L u₀ σ) :
    ∃ τ' ∈ Ioo (0:ℝ) 1, A.run t = rot (L.run τ') ∧ (∃ u, 0 ≤ u ∧ u < t ∧ ∀ v ∈ Icc u t, A.run v ∈ rot '' L.trace) ∧ ∃ O ∈ 𝓝 (A.run t), rot '' L.trace ∩ O ⊆ E.trace := by
  have hu₀I : u₀ ∈ Icc (0:ℝ) 1 := ⟨hu₀.1, hu₀.2.le.trans hT⟩
  have h1 := rot_near (local_time hL₀ hu₀I hN.fwd)
  have h2 := local_time hL (Ioo_subset_Icc_self hσ) hN.bwd
  rw [← hN.eq] at h2
  have h3 := rot_near (h2.and (local_time hL₀ hu₀I (P := fun s => s < T) (Iio_mem_nhds hu₀.2)))
  rw [← hAt] at h1 h3
  obtain ⟨η, hη, hηV⟩ := Metric.eventually_nhds_iff.1 ((N62_6Fin.run_c A).continuousAt.eventually h1)
  refine ⟨σ, hσ, hAt.trans (congrArg rot hN.eq), ⟨max a (t - η / 2), ht.1.trans (le_max_left _ _), max_lt ht.2.1 (by linarith), fun v hv => ?_⟩, _, h3, ?_⟩
  · have hvE := hAE v ⟨(le_max_left _ _).trans hv.1, hv.2⟩
    rw [hE] at hvE
    obtain ⟨_, ⟨s, hs, rfl⟩, e⟩ := hvE
    obtain ⟨s', -, h4, h5⟩ := hηV (y := v) (by
      rw [Real.dist_eq, abs_lt]; have := (le_max_right a (t - η/2)).trans hv.1; constructor <;> linarith [hv.2]) _ e ⟨s, ⟨hs.1, hs.2.trans hT⟩, rfl⟩
    exact ⟨_, h5 ▸ h4, e⟩
  · rintro _ ⟨⟨q, hq, rfl⟩, hO⟩
    obtain ⟨g1, g2⟩ := hO q rfl
    obtain ⟨s, -, g3, g4⟩ := g1 hq
    obtain ⟨s', g5, g6, g7⟩ := g2 (g4 ▸ g3)
    rw [hE]
    exact ⟨q, ⟨s', ⟨g5.1, g6.le⟩, g7⟩, rfl⟩

/-- **`JoinRoot`**, from the followed line in a disk. -/
theorem joinRoot_of (hD : DiskFollowStep) : JoinRoot := by
  intro p I hp hI hs ht x hx L hL c ε P hP
  have hb := (edgeSteps_spec p I (c : ℝ) ε).1
  have hc := cset_ae hp hI hs ht hL
  have fst_ae : ∀ {Q : DiskPair → Prop}, (∀ᵐ w ∂L (refWord p I), Q w) → ∀ᵐ ω ∂P, Q (pd ω.1) := fun {Q} h => by
    have h1 := ae_code hc h
    rw [← hP.fst] at h1
    exact ae_of_ae_map measurable_fst.aemeasurable h1
  have hθ : pathAngle p false = 0 := by simp [pathAngle]
  -- the lines of the half-plane field
  have k1 : ∀ᵐ ω ∂P, ∀ y : ℚ, |(y:ℝ) - c| < ε → ((I.edgeSteps p c ε).word p.q (-(y:ℝ)) 0).ready →
      Joined (I.edgeSteps p c ε) p.q (-(y:ℝ)) 0 ω.2 ∧ Ln (I.edgeSteps p c ε) p.q (-(y:ℝ)) 0 ω.2 ∧ InHalf c ε y (lineIn p I false c ε y (restrictField (halfDisc c ε) ω.2)) ∧
        lineIn p I false c ε y (restrictField (halfDisc c ε) ω.2) = ((I.edgeSteps p c ε).line p.q (-(y:ℝ)) 0 ω.2).through (halfD c ε)ᶜ := by
    refine ae_all_iff.2 fun y => ?_
    by_cases hW : |(y:ℝ) - c| < ε ∧ ((I.edgeSteps p c ε).word p.q (-(y:ℝ)) 0).ready
    · have h1 : ∀ᵐ g ∂(I.edgeSteps p c ε).law, Joined (I.edgeSteps p c ε) p.q (-(y:ℝ)) 0 g ∧ Ln (I.edgeSteps p c ε) p.q (-(y:ℝ)) 0 g ∧
          InHalf c ε y (lineIn p I false c ε y (restrictField (halfDisc c ε) g)) ∧
          lineIn p I false c ε y (restrictField (halfDisc c ε) g) = ((I.edgeSteps p c ε).line p.q (-(y:ℝ)) 0 g).through (halfD c ε)ᶜ := by
        have h2 := (lineIn_spec (j := false) hp hW.1 (by unfold N79_1PosSta.edgeWord; rw [hθ]; exact hW.2)).2
        rw [hθ] at h2
        filter_upwards [half_join hp.1 hb hW.2, ae_ln hp.1 hb hW.2, ae_lineIn (j := false) hp hW.1 (by unfold N79_1PosSta.edgeWord; rw [hθ]; exact hW.2), h2]
          with g g1 g2 g3 g4 using ⟨g1, g2, g3, g4⟩
      filter_upwards [ae_of_ae_map measurable_snd.aemeasurable (hP.snd.ae_le h1)] with ω h _ _ using h
    · exact .of_forall fun _ a1 a2 => absurd ⟨a1, a2⟩ hW
  filter_upwards [k1, hP.same, fst_ae (refs_lines ⟨hp, hI, hs, ht, hx, hL⟩), fst_ae (sided_ref hD p I hp hI hs ht x hx L hL),
    fst_ae (turnStep_of hD transportStep p I hp hI hs ht x hx L hL), fst_ae (N79_1FedMis.missStep p I hp hI hs ht x hx L hL),
    fst_ae (N79_1FedWgt.weightHold_of (tailStep_of hD) p I hp hI hs ht x hx L hL)] with ω w0 ws w1 w2 w3 w4 w5
  intro A hA h hh y₀ a t τ hR q hq
  have H := w1 h hh
  have gr := line_graph hx.1 hA
  have hO := hR.ok
  have h0r : (0:ℝ) < ε := by exact_mod_cast hO.pos
  have ht0 : 0 < t := hR.pos.trans hR.lt
  have it : t ∈ Icc (0:ℝ) 1 := ⟨ht0.le, hR.lt1.le⟩
  have w3' := w3 A hA h hh t ⟨ht0, hR.lt1⟩ hR.past
  have hg : hgtA A t = q := by unfold hgtA; rw [hq]; simp
  have hj : q ∉ jumps I := hg ▸ (w4 A hA h hh).1 t ⟨ht0, hR.lt1⟩ hR.base
  have hd := data_at hp hx gr hA.1 H hR w3' (w4 A hA h hh).1 (w5 A hA h hh c ε hO.pos hO.small hO.lt)
  rw [hg] at hd
  have rA : A.run t = pt ((q:ℂ) * Complex.I) := by rw [← hq, ← Graph.ext_mid it]; exact (gr.pt_ext it).symm
  have hqc : |q - c| < ε := by
    obtain ⟨w, hw, e⟩ := hR.near
    have h1 : w = (q:ℂ) * Complex.I := OnePoint.coe_injective (e.trans rA)
    rw [mem_ball_iff_norm, h1, ← sub_mul, norm_mul, Complex.norm_I, mul_one] at hw
    have h2 : (q:ℂ) - ((c:ℝ):ℂ) = ((q - c : ℝ):ℂ) := by push_cast; ring
    rwa [h2, Complex.norm_real, Real.norm_eq_abs] at hw
  have hG := good_edge h0r hqc hj hd
  -- the line of the edge in the half-plane
  obtain ⟨J, l0, lin, lth⟩ := w0 y₀ hO.near hO.ready
  have hF : I.edgeField p h c ε = restrictField (halfDisc c ε) ω.2 := by
    rw [ws]; exact edge_is_read hp hI hs ht (by unfold mid; constructor <;> linarith [hx.1, hx.2]) hO.small hO.lt hh
  have eE : I.edgeLine p false c ε y₀ h = (((I.edgeSteps p c ε).line p.q (-(y₀:ℝ)) 0 ω.2).through (halfD c ε)ᶜ).map rot := by
    rw [edgeLine_rot (hF ▸ lin), hF, lth]
  rw [lth] at lin
  set L₀ := (I.edgeSteps p c ε).line p.q (-(y₀:ℝ)) 0 ω.2 with hL₀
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
      rw [g1.one, show (I.edgeLine p false c ε y₀ h).run 1 = A.run t from e ▸ hR.at_time, rA] at g3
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
  obtain ⟨s1, s2⟩ := edge_side hp hI h0r hO.small gr hA.1 (H.edged _ _ _ hO) hR.pos hR.lt hR.lt1 hR.sub hτ hR.at_time (by rw [eA]; simp)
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

/-- `RootDoor` without the part `JoinRoot`. -/
theorem rootDoor_of_copy (hD : DiskFollowStep) (g2 : CopyRoot) (g3 : LiftOrder) (g4 : SideDoor) : RootDoor := rootDoor_of_four (joinRoot_of hD) g2 g3 g4

end IGBlueprint.Lib.N79_1FedJrt

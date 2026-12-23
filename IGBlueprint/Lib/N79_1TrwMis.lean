import IGBlueprint.Lib.N79_1TrwBas
import IGBlueprint.Lib.N79_1TrwRet
import IGBlueprint.Lib.N79_1FedMis
import IGBlueprint.Lib.N79_1FedSndWin

/-!
# Second line of node 79.1: `MissAt`

`edge_missS`: a line of the edge of either angle does not visit a jump of the edge data. `launch_force`: the path of the second line does not return to its start in the disk
(`tip_ne_start`). `missAt_of : FreshAt true → MissAt true`, the argument of `N79_1FedMis.missStep`: a visit of a jump lies over a first visit; this is a fresh contact, so the
path is there on a line of the edge, or it is the start.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Trw

open IGBlueprint IGBlueprint.QLines IGBlueprint.AnnularCut IGBlueprint.Lib.N79_1Fed IGBlueprint.Lib.N79_1FedSnd IGBlueprint.Lib.N79_1FedMis
open IGBlueprint.Lib.N79_1PosSta (jumps edgeWord edgeSteps_spec ae_graph)
open IGBlueprint.Lib.N79_1Edge (rot)
open IGBlueprint.Lib.N79_1F (forceWord ae_forceWord)
open IGBlueprint.Lib.N79_1RulMrk (cut cut_facts ae_field ae_point rot_time)
open IGBlueprint.Lib.N79_1RulOrd (Graph)
open IGBlueprint.Lib.N23_1 (radialCoverTip)
open IGBlueprint.Lib.N23_1Fin (AllGen)

variable {p : PairParameters} {I : AnnularCut} {x : ℝ} {R : Radial} {A : Curve} {L : CircleWord → Measure DiskPair} {s : Bool}

/-- What is used of a radial path. -/
structure Rg (r : Radial) : Prop where
  gen : AllGen r.W
  cont : Continuous (radialCoverTip r.W)
  exp : ∀ t : ℝ≥0, Complex.exp (Complex.I * radialCoverTip r.W t) = radialTip r.W t

theorem version_at (hp : p.good) {r₁ : ℝ} {c ε y : ℚ} (h : OkAt s p I r₁ c ε y) :
    I.EdgeVersion p s c ε y (Classical.epsilon (I.EdgeVersion p s c ε y)) :=
  Classical.epsilon_spec (HalfDiscLine.exists_stopped_line_reader hp.1 (edgeSteps_spec p I c ε).1 (-(y : ℝ)) (pathAngle p s)
    c ε h.ready (by rw [show -(y : ℝ) + c = -(y - c) by ring, abs_neg]; exact h.near))

/-- The function of the edge line gives such a curve, for almost every half-plane field. -/
theorem clean_aeS (hp : p.good) {c ε y : ℚ} {r₁ : ℝ} (hO : OkAt s p I r₁ c ε y) : ∀ᵐ g ∂(I.edgeSteps p c ε).law,
    Clean I c ε y (Classical.epsilon (I.EdgeVersion p s c ε y) (restrictField (halfDisc c ε) g)) := by
  obtain ⟨hv, -⟩ := edgeSteps_spec p I c ε
  have hW : (edgeWord p I s c ε y).ready := hO.ready
  have hx : |-(y : ℝ) + c| < ε := by rw [show -(y : ℝ) + c = -(y - c) by ring, abs_neg]; exact hO.near
  have hord : ordinary p.q := ⟨hp.1.1, hp.1.2.le⟩
  have hL : ∀ᵐ L ∂chordal p.q (edgeWord p I s c ε y), ∀ z ∈ (fun y : ℝ => -y) '' jumps I, z ≠ -(y : ℝ) → realPt (z - -(y : ℝ)) ∈ L.trace →
      L.finish = realPt (z - -(y : ℝ)) := by
    refine (ae_ball_iff ((jumps_countable I).image _)).2 fun z _ => ?_
    by_cases hz : z = -(y : ℝ)
    · exact Eventually.of_forall fun L h => absurd hz h
    · exact (ae_point hord hW (sub_ne_zero.2 hz)).mono fun L h _ => h
  have hlaw := N79Transfer.field_law hp.1.1 hv (-(y : ℝ)) (pathAngle p s) hW
  have h1 := ae_of_ae_map hlaw.1.1 (hlaw.1.2 ▸ ae_field hp.1.1 hW.1 hL)
  have h2 := ae_of_ae_map hlaw.1.1 (hlaw.1.2 ▸ ae_graph hp.1 hW)
  filter_upwards [(version_at hp hO).2, h1, h2] with g e1 e2 e3
  obtain ⟨g1, g2, g3, g4⟩ := cut_facts hx e3.1 e3.2.1 e3.2.2 e2
  have e4 : Classical.epsilon (I.EdgeVersion p s c ε y) (restrictField (halfDisc c ε) g) =
      cut c ε (-y) (graphPath p.q (edgeWord p I s c ε y) (N79Transfer.shift p.q (-y) (pathAngle p s) g)) := by
    rw [e1, hlaw.2 g]; rfl
  rw [e4]
  exact ⟨g3, g1, g2, g4⟩

/-- **A line of the edge visits no jump** at a time in `(0,1)`. -/
theorem edge_missS (hp : p.good) (hI : I.marked) (hs : I.separated) (ht : TipRead I) (hx : x ∈ Ioo 0 I.modulus)
    (hL : IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L) (s : Bool) :
    ∀ᵐ z ∂L (refWordAt p I s), ∀ c ε y : ℚ, OkAt s p I (mid I x) c ε y → ∀ h : Fld I.window,
      restrictField (collar I (mid I x)) h = toCollar p I (mid I x) z.2 →
        (I.edgeLine p s c ε y h).Simple ∧ ∀ τ ∈ Ioo (0:ℝ) 1, ∀ w ∈ jumps I, (I.edgeLine p s c ε y h).run τ ≠ pt ((w : ℂ) * Complex.I) := by
  refine ae_all_iff.2 fun c => ae_all_iff.2 fun ε => ae_all_iff.2 fun y => ?_
  by_cases hO : OkAt s p I (mid I x) c ε y
  swap
  · exact Eventually.of_forall fun z h => absurd h hO
  filter_upwards [edge_transferS (s := s) (P := fun g => Clean I c ε y (Classical.epsilon (I.EdgeVersion p s c ε y) g)) hp hI hs ht hx hL hO.pos hO.small hO.lt
    (clean_aeS hp hO)] with z hz _ h hh
  obtain ⟨g1, g2, g3, g4⟩ := hz h hh
  have e : I.edgeLine p s c ε y h = (Classical.epsilon (I.EdgeVersion p s c ε y) (I.edgeField p h c ε)).map rot :=
    N79_1Edge.map_eq_rot fun t ht => N79_1Edge.ne_infty_of_mem (g1 ⟨t, ht, rfl⟩)
  rw [e]
  refine ⟨N79_1Edge.rot_simple g2, fun τ hτ w hw ew => ?_⟩
  obtain ⟨u, hu, eu⟩ := IGBlueprint.Lib.N79_1RulMrk.rot_time g2 hτ
  have huI : u ∈ unitInterval := ⟨hu.1.le, hu.2.le⟩
  have hturn : rot (realPt (-w)) = pt ((w : ℂ) * Complex.I) := by
    show rot (pt _) = _
    rw [N79_1Edge.rot_pt]; congr 1; push_cast; ring
  have e1 := N79_1Edge.injective_rot (eu.symm.trans (ew.trans hturn.symm))
  have hzt : realPt (-w) ∈ (Classical.epsilon (I.EdgeVersion p s c ε y) (I.edgeField p h c ε)).trace := ⟨u, huI, e1⟩
  have hzy : -w ≠ -(y : ℝ) := fun e' => hu.1.ne (g2 ⟨le_rfl, zero_le_one⟩ huI (g3.trans ((congrArg realPt e'.symm).trans e1.symm)))
  exact hu.2.ne (g2 huI ⟨zero_le_one, le_rfl⟩ (e1.trans (g4 _ ⟨w, hw, rfl⟩ hzy hzt).symm))

/-- **No return of the second line to its start** in the disk. -/
theorem launch_force (hp : p.good) (hI : I.marked) (hs : I.separated) (ht : TipRead I)
    (hL : IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L) :
    ∀ᵐ y ∂L (refWordAt p I true), Rg y.1 ∧ ∀ t : ℝ≥0, 0 < t → radialTip y.1.W t ≠ cis (y.1.W 0) := by
  have h1 := (ref_force_mem hI ht).2 hs
  have hg : (refRay I).w I.time - refForce I ∈ Icc 0 (2 * π) := ⟨by linarith [h1.2], by linarith [h1.1]⟩
  obtain ⟨hr, hl⟩ := weights_gt p hp
  refine ae_of_ae_map (f := Prod.fst) (p := fun r : Radial => Rg r ∧ ∀ t : ℝ≥0, 0 < t → radialTip r.W t ≠ cis (r.W 0)) measurable_fst.aemeasurable ?_
  rw [(hL.2 _ (refWordAt_ordered p I hp hI hs ht true)).1.1, zero_div]
  have h2 : ∀ᵐ r ∂radial p.q 0 (forceWord ((refRay I).w I.time) (refForce I) p.right p.left), Rg r ∧
      ∀ t : ℝ≥0, 0 < t → radialTip r.W t ≠ cis (r.W 0) := by
    filter_upwards [ae_forceWord hp.1 hr hl hg, tip_ne_start hp.1 hr hl hg] with r k1 k2
    refine ⟨⟨k1.1, k1.2.1, k1.2.2.2.1⟩, ?_⟩
    rw [k1.2.2.2.2.2]; exact k2
  exact h2

/-- **A return over the start** is a return to the start in the disk. -/
theorem no_returnS (hI : I.marked) (ht : TipRead I) (hR : Rg R) (hl : ∀ t : ℝ≥0, 0 < t → radialTip R.W t ≠ cis (R.W 0)) (hA : RefLineAt I x R s A)
    {t : ℝ} (htt : t ∈ Ioo (0:ℝ) 1) (hb : A.run t ∈ I.base) {k : ℤ} (he : hgtA A t = strt I s + k * (2 * π)) : False := by
  obtain ⟨α, -, -, hper, -, -, -, ⟨-, -, -, -, hα⟩, -⟩ := ref_data hI ht
  have hgen := hR.gen
  obtain ⟨τ, Pt, hP⟩ := RefLineAt.path hA
  obtain ⟨φ, hφ⟩ := hP.clock
  have hmt : t ∈ unitInterval := ⟨htt.1.le, htt.2.le⟩
  have h1 := hφ ⟨t, hmt⟩
  set v : ℝ≥0 := (φ ⟨t, hmt⟩ : ℝ).toNNReal * τ with hv
  have hvτ : v ≤ τ := (hP.mul_le (φ ⟨t, hmt⟩).2).2
  have h0 := hφ ⟨0, ⟨le_rfl, zero_le_one⟩⟩
  rw [IGBlueprint.Lib.N46_1.iso_zero, Real.toNNReal_zero, zero_mul] at h0
  have hst : A.run 0 = pt ((strt I s : ℂ) * Complex.I) := hA.2.1
  have hP0 : Pt 0 = (strt I s : ℂ) * Complex.I := OnePoint.coe_injective (h0.symm.trans hst)
  have hvre : (Pt v).re = 0 := base_re (I := I) (h1 ▸ hb)
  have hvim : (Pt v).im = strt I s + k * (2 * π) := by rw [← he]; unfold hgtA; rw [h1]; rfl
  have hv0 : 0 < v := by
    rw [pos_iff_ne_zero]; intro e
    rw [e, ← h0] at h1
    exact htt.1.ne' (hA.1 hmt ⟨le_rfl, zero_le_one⟩ h1)
  have a0 := edge_val hgen hR.cont hR.exp hα hP zero_le (by rw [hP0]; simp)
  have a1 := edge_val hgen hR.cont hR.exp hα hP hvτ hvre
  rw [hvim, alpha_turn hper] at a1
  have a0' : radialCoverTip R.W 0 = (α (strt I s) : ℂ) := by rw [a0, hP0]; simp
  have hz := N23_1.radialCoverTip_zero hgen.cont (hgen.gen0 0)
  have hw : α (strt I s) = R.W 0 := by exact_mod_cast a0'.symm.trans hz
  refine hl v hv0 ?_
  rw [← hR.exp, a1, hw]
  unfold cis
  rw [show Complex.I * ((R.W 0 - k * (2 * π) : ℝ) : ℂ) = (R.W 0 : ℂ) * Complex.I + ((-k : ℤ) : ℂ) * (2 * π * Complex.I) by push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- **The path is in the open strip at a dense set of times.** -/
theorem dense_stripS (hR : Rg R) (hA : RefLineAt I x R s A) {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) : ∃ s' ∈ Ioo u v, A.run s' ∈ I.strip := by
  obtain ⟨τ, Pt, hP⟩ := RefLineAt.path hA
  obtain ⟨φ, hφ⟩ := hP.clock
  have hm : (u + v) / 2 ∈ unitInterval := ⟨by linarith, by linarith⟩
  set m : ℝ≥0 := (φ ⟨(u + v) / 2, hm⟩ : ℝ).toNNReal * τ with hmd
  have hτ : (0:ℝ) < τ := by exact_mod_cast hP.pos
  -- the clock from the radial time to the time of the line
  set g : ℝ≥0 → ℝ := fun w => (φ.symm (projIcc 0 1 zero_le_one ((w : ℝ) / τ)) : ℝ) with hg
  have hgc : Continuous g := continuous_subtype_val.comp (φ.symm.continuous.comp (continuous_projIcc.comp (NNReal.continuous_coe.div_const _)))
  have hgm : g m = (u + v) / 2 := by
    have e1 : (m : ℝ) / τ = φ ⟨(u + v) / 2, hm⟩ := by
      rw [hmd, NNReal.coe_mul, Real.coe_toNNReal _ (φ _).2.1, mul_div_cancel_right₀ _ hτ.ne']
    show ((φ.symm (projIcc 0 1 zero_le_one ((m : ℝ) / τ)) : unitInterval) : ℝ) = _
    rw [e1, projIcc_val, φ.symm_apply_apply]
  have hN : g ⁻¹' Ioo u v ∈ 𝓝 m := hgc.continuousAt.preimage_mem_nhds (by rw [hgm]; exact Ioo_mem_nhds (by linarith) (by linarith))
  obtain ⟨w, hw, hwτ, hw1⟩ := mem_closure_iff_nhds.1 (dense_in hR.gen hP.pos (hP.mul_le (φ ⟨(u + v) / 2, hm⟩).2)) _ hN
  refine ⟨g w, hw, ?_⟩
  have hwI : (w : ℝ) / τ ∈ Icc (0:ℝ) 1 := ⟨by positivity, (div_le_one hτ).2 (by exact_mod_cast hwτ.2)⟩
  have h2 := hφ (φ.symm (projIcc 0 1 zero_le_one ((w : ℝ) / τ)))
  have e0 : ((projIcc 0 1 zero_le_one ((w : ℝ) / τ) : unitInterval) : ℝ) = (w : ℝ) / τ := by rw [projIcc_of_mem _ hwI]
  rw [φ.apply_symm_apply, e0] at h2
  have e2 : ((w : ℝ) / τ).toNNReal * τ = w := by
    rw [Real.toNNReal_div (by positivity), Real.toNNReal_coe, Real.toNNReal_coe, div_mul_cancel₀ _ hP.pos.ne']
  have h3 : A.run (g w) = pt (Pt w) := h2.trans (congrArg (fun q => pt (Pt q)) e2)
  rw [h3]
  exact ⟨_, (hP.ins w hwτ.2 (hP.bd w hwτ.2 hw1)).1, rfl⟩

/-- **`MissAt true`**, from the clause at the fresh contacts. -/
theorem missAt_of (hF : FreshAt true) : MissAt true := by
  intro p I hp hI hs ht x hx L hL
  have hmid : 0 < mid I x := by unfold mid; linarith [hx.1, hx.2]
  filter_upwards [hF _ hmid p I hp hI hs ht x hx L hL, edge_missS hp hI hs ht hx hL true, launch_force hp hI hs ht hL]
    with y k1 k2 k3 A hA h hh
  obtain ⟨hR, k3⟩ := k3
  refine ⟨fun t htt hb hj => ?_, fun u v hu huv hv => dense_stripS hR hA hu huv hv⟩
  have g := line_graphS hx.1 hA
  set f := N79_1Cross.ext A with hf
  have hfc : Continuous f := g.proper.cont
  have hev : ∀ {s : ℝ}, s ∈ Icc (0:ℝ) 1 → f s = value (A.run s) := fun h1 => Graph.ext_mid h1
  -- the first visit over the same point
  set S : Set ℝ := Icc 0 t ∩ {s | Complex.exp (f s) = Complex.exp (f t)} with hS
  have hSc : IsCompact S := isCompact_Icc.inter_right (isClosed_eq (Complex.continuous_exp.comp hfc) continuous_const)
  obtain ⟨s, ⟨hs1, hs2⟩, hmin⟩ := hSc.exists_isLeast ⟨t, ⟨htt.1.le, le_rfl⟩, rfl⟩
  have hsI : s ∈ Icc (0:ℝ) 1 := ⟨hs1.1, hs1.2.trans htt.2.le⟩
  have htI : t ∈ Icc (0:ℝ) 1 := ⟨htt.1.le, htt.2.le⟩
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 hs2
  have hre : (f t).re = 0 := by rw [hev htI]; obtain ⟨w, h1, h2⟩ := hb; rw [← h2]; exact h1
  have hsre : (f s).re = 0 := by rw [hk]; simp [hre]
  have hsb : A.run s ∈ I.base := by rw [← g.pt_ext hsI]; exact ⟨_, hsre, rfl⟩
  have hsim : hgtA A s = hgtA A t + k * (2 * π) := by
    have h1 : (f s).im = (f t).im + k * (2 * π) := by rw [hk]; simp
    rw [hev hsI, hev htI] at h1; exact h1
  rcases hs1.1.eq_or_lt with h0 | h0
  · -- over the start
    have hd : hgtA A s = I.force := by
      unfold hgtA; rw [← h0, show A.run 0 = pt ((I.force : ℂ) * Complex.I) from hA.2.1]; simp [value]
    exact no_returnS (s := true) hI ht hR k3 hA htt hb (k := -k) (by show _ = I.force + _; push_cast; linarith)
  · have hs1' : s < 1 := hs1.2.trans_lt htt.2
    have hfr : Fresh A s := by
      intro t' ht' n e
      have hI' : t' ∈ Icc (0:ℝ) 1 := ⟨ht'.1, (ht'.2.trans hs1').le⟩
      have e1 : f t' = f s + (n * (2 * π) : ℝ) * Complex.I := by rw [hev hI', e, ← hev hsI]; rfl
      refine absurd (hmin ⟨⟨ht'.1, ht'.2.le.trans hs1.2⟩, ?_⟩) (not_le.2 ht'.2)
      show Complex.exp (f t') = _
      rw [e1, ← hs2, show ((n * (2 * π) : ℝ) : ℂ) * Complex.I = n * (2 * π * Complex.I) by push_cast; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    obtain ⟨c, ε, w, a, b, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := k1 A hA h hh s ⟨h0, hs1'⟩ hsb hfr
    rcases a5 with ⟨h, -⟩ | ⟨h1, h2, w', rfl⟩
    · exact h0.ne' h
    have hO : OkAt true p I (mid I x) c ε w' := ⟨a1, a2, a3, a4, a6⟩
    obtain ⟨e1, e2⟩ := k2 c ε w' hO h hh
    obtain ⟨σ, hσ, e3, -⟩ := N79_1Pos.time_in hA.1 e1 h1.le h2 a7 a8.le a9
    refine e2 σ hσ (hgtA A s) (by rw [hsim]; exact jumps_turn hj k) ?_
    rw [e3, ← g.pt_ext hsI]
    refine congrArg pt (Complex.ext (by rw [hsre]; simp) ?_)
    show (f s).im = _
    rw [hev hsI]; simp [hgtA]

end IGBlueprint.Lib.N79_1Trw

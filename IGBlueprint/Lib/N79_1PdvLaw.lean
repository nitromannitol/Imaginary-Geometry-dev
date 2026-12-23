import IGBlueprint.Lib.N79_1PdvMrk
import IGBlueprint.Lib.N79_1FedPdl

/-!
# Second line of node 79.1: `DoorLawT`, the law of the field in the door

`door_equivG`: `N79_1FedPdl.door_equiv` for any word. `edge_constT`: one constant on the flat side. The kernel with the constant `refC p` is moved to the constant `refC p + p.d`
(`N79_1FedSnf.ae_shift`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Pdv

open IGBlueprint IGBlueprint.QLines IGBlueprint.Lib.N79_1Fed IGBlueprint.Lib.N79_1FedPsd IGBlueprint.Lib.N79_1FedPtd IGBlueprint.Lib.N79_1FedPtc
open IGBlueprint.Lib.N79_1FedSnd IGBlueprint.Lib.N79_1FedSnf IGBlueprint.Lib.N79_1Sty
open IGBlueprint.AnnularCut (halfDisc pathAngle)
open IGBlueprint.Lib.N79_1Edge (rot injective_rot)
open IGBlueprint.Lib.N79_1FedCon (disc_le)
open IGBlueprint.Lib.N24_2Fin (pc pd pd_pc cod Rm Rm_eq Gp)
open IGBlueprint.Lib.N23_1 (radialCoverTip radialCoverInv)
open IGBlueprint.Lib.N23_1Fin (AllGen)

attribute [local instance] N22_1Fin.fldStd

open IGBlueprint.Lib.N79_1Fed.Taf (vals)
open IGBlueprint.Lib.N79_1FedPdl
open IGBlueprint.Lib.N79_1PosSta (halfDisc_eq mem_half)
open IGBlueprint.Lib.N79_1Edge (halfBall)

variable {c ε q : ℝ} {f : ℂ → ℂ} {a : ℂ → ℝ}

/-- **The disk field and the field with one constant in the door.** -/
theorem door_equivG (W : CircleWord) {val C : ℝ} (h : Into c ε f a) (ho : ∀ t : ℝ, |t - -c| < 2 * ε → ContinuousAt (W.harmonic q C) (cis (f t).re))
    (hc : ∀ t : ℝ, |t - -c| < 2 * ε → edgeV W q C (f t).re = val) :
    Equivalent ((gffLaw dWin (W.harmonic q C)).map (discRead q (W.strength q) c ε f a))
      ((N79_1FedPsd.flat val).law.map (restrictField (halfDisc c ε))) := by
  have hε := into_pos h
  set st := W.strength q with hst
  obtain ⟨hM, ⟨B₁, hB₁⟩, hl⟩ := N25_6Fin.mean_spec (flat_valid val)
  obtain ⟨B₀, hB₀⟩ := mean_bound W q C
  obtain ⟨d1, d2, d3⟩ := read_maps h (r := 3 / 2 * ε) (by linarith)
  have hb : points (halfBall (-c) (3 / 2 * ε)) ⊆ ball ((-c : ℝ) : ℂ) (2 * ε) := fun z hz =>
    mem_ball_iff_norm.2 ((mem_half.1 hz).1.trans (by linarith))
  have hin : ∀ t : ℝ, |t - -c| < 3 / 2 * ε → |t - -c| < 2 * ε := fun t ht => ht.trans (by linarith)
  have hfc : ∀ t : ℝ, |t - -c| < 2 * ε → ContinuousAt f t := fun t ht => (into_cont h).continuousAt (isOpen_ball.mem_nhds (real_ball ht))
  have hexp : ∀ t : ℝ, |t - -c| < 2 * ε → Complex.exp (Complex.I * f t) = cis (f t).re := fun t ht => by
    unfold cis; rw [mul_comm]; conv_lhs => rw [into_real h ht]
  have hec : ∀ t : ℝ, |t - -c| < 2 * ε → Tendsto (fun ζ => Complex.exp (Complex.I * f ζ)) (𝓝 (t : ℂ)) (𝓝 (cis (f t).re)) := fun t ht => by
    rw [← hexp t ht]
    exact ((continuousAt_const.mul (hfc t ht)).cexp).tendsto
  rw [discRead_eq, halfDisc_eq]
  refine N79_1Edge.equivalent_halfBall (x := -c) (ρ := 3 / 2 * ε) (ε := ε) (σ := 1) (U := dWin) (m := W.harmonic q C) (M := (N79_1FedPsd.flat val).mean)
    (a := N79_1FedPdl.turnA q st f a) (f := fun ζ => Complex.exp (Complex.I * f ζ)) (F := ∅) hε (by linarith) finite_empty N40_2Rep.greenian_dWin ?_ d1 d2 d3 ?_ hM ?_ ?_ ?_
  · rw [N21_1Pair.points_diskWin]; exact N21_1.harmonic_harmonic W q C
  · have hfd := h.good.cht.diff
    have h1 : InnerProductSpace.HarmonicOnNhd (fun z => (f z).re) (points (halfBall (-c) (3 / 2 * ε))) := fun z hz =>
      (hfd.analyticAt (isOpen_ball.mem_nhds (hb hz))).harmonicAt_re
    have h2 : InnerProductSpace.HarmonicOnNhd a (points (halfBall (-c) (3 / 2 * ε))) := fun z hz =>
      N4_1.harmonicOnNhd_lift isOpen_ball hfd ⟨h.cont, h.arg⟩ z (hb hz)
    have h3 : InnerProductSpace.HarmonicOnNhd (fun _ : ℂ => π / 2) (points (halfBall (-c) (3 / 2 * ε))) := fun z _ => InnerProductSpace.harmonicAt_const _
    exact ((h1.const_smul (c := st)).sub (((h1.add h3).add h2).const_smul (c := chi q))).neg
  · intro t ht K hK hKc
    have hn : cis (f t).re ∉ K := fun hk => by
      have h1 := hK hk
      rw [N21_1Pair.points_diskWin] at h1
      have h2 : ‖cis (f t).re‖ < 1 := mem_ball_zero_iff.1 h1
      rw [N79_2.norm_cis'] at h2; exact lt_irrefl _ h2
    exact nhdsWithin_le_nhds ((hec t (hin t ht)).eventually (hKc.isClosed.isOpen_compl.mem_nhds hn))
  · obtain ⟨B₂, hB₂⟩ := (isCompact_closedBall ((-c : ℝ) : ℂ) (3 / 2 * ε)).exists_bound_of_continuousOn
      ((turnA_cont q st h).mono (closedBall_subset_ball (by linarith)))
    refine ⟨B₀ + B₂ + B₁, fun z hz => ?_⟩
    have h1 := hB₂ z (mem_closedBall_iff_norm.2 (mem_half.1 hz).1.le)
    rw [one_mul]
    exact (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add (hB₀ _) h1)) (hB₁ z (mem_half.1 hz).2))
  · intro t ht _
    have ht' := hin t ht
    have k1 : Tendsto (fun ζ => W.harmonic q C (Complex.exp (Complex.I * f ζ))) (𝓝[H] (t : ℂ)) (𝓝 (W.harmonic q C (cis (f t).re))) :=
      ((ho t ht').tendsto.comp (hec t ht')).mono_left nhdsWithin_le_nhds
    have k2 : Tendsto (N79_1FedPdl.turnA q st f a) (𝓝[H] (t : ℂ)) (𝓝 (N79_1FedPdl.turnA q st f a t)) :=
      ((turnA_cont q st h).continuousAt (isOpen_ball.mem_nhds (real_ball ht'))).tendsto.mono_left nhdsWithin_le_nhds
    have k3 := (k1.sub (k2.const_mul 1)).sub (hl t (by simp [N79_1FedPsd.flat]))
    have e : W.harmonic q C (cis (f t).re) - 1 * N79_1FedPdl.turnA q st f a t - (N79_1FedPsd.flat val).value t = 0 := by
      have h1 := hc t ht'
      have h2 : a t = 0 := h.zero t ht'
      unfold edgeV at h1
      show _ - _ - val = 0
      unfold N79_1FedPdl.turnA
      rw [h2, ← h1]; ring
    rwa [e] at k3

variable {p : PairParameters} {w v₀ v₁ v₂ : ℝ} {k : ℤ}

/-- **One constant on the flat side.** -/
theorem edge_constT (hp : p.good) (hord : v₂ ≤ w ∧ w ≤ v₀ ∧ v₀ ≤ v₁ ∧ v₁ ≤ v₂ + 2 * π) (h : Into c ε f a) (ho : OnPast k c ε w v₀ v₂ f) :
    ∃ val ∈ Vals p.q p.ρ, ∀ t : ℝ, |t - -c| < 2 * ε → edgeV (cutW p w v₀ v₁ v₂) p.q (refC p + p.d) (f t).re = val := by
  have ho' : ∀ t : ℝ, |t - -c| < 2 * ε → _ := fun t ht => ho t (by rwa [sub_neg_eq_add] at ht)
  set S : Set ℝ := ball (-c) (2 * ε) with hS
  have hmem : ∀ t : ℝ, t ∈ S ↔ |t - -c| < 2 * ε := fun t => by rw [hS, mem_ball, Real.dist_eq]
  have hval : ∀ t ∈ S, edgeV (cutW p w v₀ v₁ v₂) p.q (refC p + p.d) (f t).re ∈ Vals p.q p.ρ := fun t ht =>
    edge_valT hp hord (ho' t ((hmem t).1 ht)).1 (ho' t ((hmem t).1 ht)).2
  have hcont : ContinuousOn (fun t : ℝ => edgeV (cutW p w v₀ v₁ v₂) p.q (refC p + p.d) (f t).re) S := by
    have h1 : ContinuousOn (fun t : ℝ => (f t).re) S :=
      Complex.continuous_re.comp_continuousOn ((into_cont h).comp Complex.continuous_ofReal.continuousOn fun t ht => real_ball ((hmem t).1 ht))
    have hcis : Continuous cis := by unfold cis; fun_prop
    unfold edgeV
    refine ContinuousOn.add (fun t ht => ?_) (by fun_prop)
    exact ContinuousAt.comp_continuousWithinAt (f := fun t : ℝ => cis (f t).re) (mean_contT hord (ho' t ((hmem t).1 ht)).1 (ho' t ((hmem t).1 ht)).2 _ _)
      ((hcis.comp_continuousOn h1) t ht)
  have h0 : -c ∈ S := mem_ball_self h.good.cht.pos
  exact ⟨_, hval _ h0, fun t ht => const_of_countable (F := fun t : ℝ => edgeV (cutW p w v₀ v₁ v₂) p.q (refC p + p.d) (f t).re)
    (convex_ball (-c) (2 * ε)).isPreconnected (vals_countable p.q p.ρ) hcont hval ((hmem t).2 ht) h0⟩

/-- **`DoorLawT`.** -/
theorem doorLawT : DoorLawT := by
  intro p hp L hL w v₀ v₁ v₂ hleg k c ε f a h ho
  have hord := cutW_order hleg.1
  obtain ⟨val, hval, hc⟩ := edge_constT hp hord h ho
  refine ⟨val, hval, fun Q hQ => ?_⟩
  have := HalfDiscLine.prob_steps (N79_1FedPdl.flat_valid val)
  have s1 : StandardBorelSpace (Fld (halfDisc c ε)) := LQGMetric.standardBorelSpace_distOn _
  have s2 : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have k1 := N79_1Image.ae_map_of_standard (N79Transfer.measurable_restrict (N79_1FedCon.disc_le c ε)).aemeasurable hQ
  have k2 := ae_of_ae_map (discRead_meas p.q _ h).aemeasurable ((door_equivG (cutW p w v₀ v₁ v₂) (C := refC p + p.d) h (fun t ht => by
    rw [sub_neg_eq_add] at ht; exact mean_contT hord (ho t ht).1 (ho t ht).2 _ _) hc).1.ae_le k1)
  rw [cutW_strength] at k2
  have k3 := ae_shift (P := fun x => Q (discRead p.q (stT p) c ε f a x.2)) hp.1.1 hL hleg fun L' hL' => by
    have hlaw : (L' (cutW p w v₀ v₁ v₂)).map Prod.snd = gffLaw dWin ((cutW p w v₀ v₁ v₂).harmonic p.q (refC p + p.d)) := (hL'.2 _ hleg.1).1.2
    rw [← hlaw] at k2
    exact ae_of_ae_map measurable_snd.aemeasurable k2
  exact k3.mono fun x hx => by
    show Q (readT p c ε f a x.2)
    rw [readT_eq hp h]; exact hx

end IGBlueprint.Lib.N79_1Pdv

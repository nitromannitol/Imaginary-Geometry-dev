import IGBlueprint.Lib.N79_1FedPdlVal
import IGBlueprint.Lib.N79_1FedRepFld
import IGBlueprint.Lib.N79_1FedConLaw

/-!
# `DoorLaw` of node 79.1

The disk field, read in a half disc by a chart `f` into the cover whose flat side meets no mark, has the same null sets as the half-plane field with one
constant (`door_equiv`, from `N79_1Edge.equivalent_halfBall`). The constant is the mean on the edge (`edge_const`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N79_1FedPdl

open IGBlueprint IGBlueprint.QLines IGBlueprint.Lib.N79_1Fed IGBlueprint.Lib.N79_1FedPtd
open IGBlueprint.AnnularCut (halfDisc)
open IGBlueprint.Lib.N79_1PosSta (halfDisc_eq mem_half)
open IGBlueprint.Lib.N79_1Edge (halfBall)

variable {c ε q ρ w v : ℝ} {f : ℂ → ℂ} {a : ℂ → ℝ}

theorem real_ball {t r : ℝ} (ht : |t - -c| < r) : (t : ℂ) ∈ ball ((-c : ℝ) : ℂ) r := by
  rwa [mem_ball_iff_norm, ← Complex.ofReal_sub, Complex.norm_real]

theorem into_pos (h : Into c ε f a) : 0 < ε := by have := h.good.cht.pos; linarith

theorem into_cont (h : Into c ε f a) : ContinuousOn f (ball ((-c : ℝ) : ℂ) (2 * ε)) := h.good.cht.diff.continuousOn

/-- On the flat side the chart is real. -/
theorem into_real (h : Into c ε f a) {t : ℝ} (ht : |t - -c| < 2 * ε) : f t = ((f t).re : ℂ) :=
  Complex.ext rfl (by rw [Complex.ofReal_im]; exact h.good.cht.real t ht)

/-- **One constant on the flat side.** -/
theorem edge_const (hq : 0 < q) (hg : v + 2 * π - w ∈ Icc 0 (2 * π)) (h : Into c ε f a) (ho : OffMarks c ε w v f) :
    ∃ val ∈ Vals q ρ, ∀ t : ℝ, |t - -c| < 2 * ε → edgeV (CircleWord.reciprocal w v ρ) q (π * chi q / 2 - ρ * lam q / 2) (f t).re = val := by
  have hoff : ∀ t : ℝ, |t - -c| < 2 * ε → (∀ j : ℤ, (f t).re ≠ w + j * (2 * π)) ∧ ∀ j : ℤ, (f t).re ≠ v + j * (2 * π) := fun t ht => by
    have ht' : |t + c| < 2 * ε := by rwa [sub_neg_eq_add] at ht
    refine ⟨fun j e => (ho t ht' j).1 ?_, fun j e => (ho t ht' j).2 ?_⟩ <;> rw [← e, ← into_real h ht]
  set S : Set ℝ := ball (-c) (2 * ε) with hS
  have hmem : ∀ t : ℝ, t ∈ S ↔ |t - -c| < 2 * ε := fun t => by rw [hS, mem_ball, Real.dist_eq]
  have hval : ∀ t ∈ S, edgeV (CircleWord.reciprocal w v ρ) q (π * chi q / 2 - ρ * lam q / 2) (f t).re ∈ Vals q ρ := fun t ht =>
    edge_val hq hg (hoff t ((hmem t).1 ht)).1 (hoff t ((hmem t).1 ht)).2
  have hcont : ContinuousOn (fun t : ℝ => edgeV (CircleWord.reciprocal w v ρ) q (π * chi q / 2 - ρ * lam q / 2) (f t).re) S := by
    have h1 : ContinuousOn (fun t : ℝ => (f t).re) S :=
      Complex.continuous_re.comp_continuousOn ((into_cont h).comp Complex.continuous_ofReal.continuousOn fun t ht => real_ball ((hmem t).1 ht))
    have hcis : Continuous cis := by unfold cis; fun_prop
    unfold edgeV
    refine ContinuousOn.add (fun t ht => ?_) (by fun_prop)
    exact ContinuousAt.comp_continuousWithinAt (f := fun t : ℝ => cis (f t).re) (mean_cont (hoff t ((hmem t).1 ht)).1 (hoff t ((hmem t).1 ht)).2)
      ((hcis.comp_continuousOn h1) t ht)
  have h0 : -c ∈ S := mem_ball_self h.good.cht.pos
  exact ⟨_, hval _ h0, fun t ht =>
    const_of_countable (F := fun t : ℝ => edgeV (CircleWord.reciprocal w v ρ) q (π * chi q / 2 - ρ * lam q / 2) (f t).re)
      (convex_ball (-c) (2 * ε)).isPreconnected (vals_countable q ρ) hcont hval ((hmem t).2 ht) h0⟩

/-- The reading by the exponential is a map of the half disc into the disk. -/
theorem read_maps (h : Into c ε f a) {r : ℝ} (hr : r ≤ 2 * ε) :
    DifferentiableOn ℂ (fun ζ => Complex.exp (Complex.I * f ζ)) (points (halfBall (-c) r)) ∧
      InjOn (fun ζ => Complex.exp (Complex.I * f ζ)) (points (halfBall (-c) r)) ∧
      MapsTo (fun ζ => Complex.exp (Complex.I * f ζ)) (points (halfBall (-c) r)) (points dWin) := by
  have hb : points (halfBall (-c) r) ⊆ ball ((-c : ℝ) : ℂ) (2 * ε) := fun z hz => mem_ball_iff_norm.2 ((mem_half.1 hz).1.trans_le hr)
  refine ⟨((h.good.cht.diff.mono hb).const_mul Complex.I).cexp, h.one.mono fun z hz => ?_, fun z hz => ?_⟩
  · rw [halfDisc_eq]; exact mem_half.2 ⟨(mem_half.1 hz).1.trans_le hr, (mem_half.1 hz).2⟩
  · rw [N21_1Pair.points_diskWin]
    show _ ∈ ball (0 : ℂ) 1
    have h1 := h.good.cht.up z (hb hz) (mem_half.1 hz).2
    rw [mem_ball_zero_iff, Complex.norm_exp, Complex.I_mul_re, Real.exp_lt_one_iff]
    linarith

/-- The turning, with the sign of `coordField`. -/
def turnA (q st : ℝ) (f : ℂ → ℂ) (a : ℂ → ℝ) (ζ : ℂ) : ℝ := -(st * (f ζ).re - chi q * ((f ζ).re + π / 2 + a ζ))

theorem discRead_eq (q st c ε : ℝ) (f : ℂ → ℂ) (a : ℂ → ℝ) :
    discRead q st c ε f a = coordField (halfDisc c ε) (fun ζ => Complex.exp (Complex.I * f ζ)) (turnA q st f a) 1 := by
  funext φ
  unfold discRead coordField
  congr 1
  funext ζ
  unfold turnA; ring

theorem turnA_cont (q st : ℝ) (h : Into c ε f a) : ContinuousOn (turnA q st f a) (ball ((-c : ℝ) : ℂ) (2 * ε)) := by
  have h1 : ContinuousOn (fun z => (f z).re) (ball ((-c : ℝ) : ℂ) (2 * ε)) := Complex.continuous_re.comp_continuousOn (into_cont h)
  have h2 := h.cont
  unfold turnA; fun_prop

theorem discRead_meas (q st : ℝ) (h : Into c ε f a) : Measurable (discRead q st c ε f a) := by
  have hε := into_pos h
  obtain ⟨d1, d2, d3⟩ := read_maps h (r := ε) (by linarith)
  rw [← halfDisc_eq] at d1 d2 d3
  refine N25_6Fin.measurable_pull d1 d2 d3 ?_
  refine ((turnA_cont q st h).neg.mono fun z hz => ?_).congr fun z _ => by unfold turnA; simp
  rw [halfDisc_eq] at hz
  exact mem_ball_iff_norm.2 ((mem_half.1 hz).1.trans (by linarith))

theorem flat_valid (val : ℝ) : (N79_1FedPsd.flat val).valid := fun _ _ => Eventually.of_forall fun _ => rfl

/-- **The disk field and the field with one constant in the door.** -/
theorem door_equiv {val C : ℝ} (h : Into c ε f a) (ho : OffMarks c ε w v f)
    (hc : ∀ t : ℝ, |t - -c| < 2 * ε → edgeV (CircleWord.reciprocal w v ρ) q C (f t).re = val) :
    Equivalent ((gffLaw dWin ((CircleWord.reciprocal w v ρ).harmonic q C)).map (discRead q ((CircleWord.reciprocal w v ρ).strength q) c ε f a))
      ((N79_1FedPsd.flat val).law.map (restrictField (halfDisc c ε))) := by
  have hε := into_pos h
  set W := CircleWord.reciprocal w v ρ with hW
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
    (a := turnA q st f a) (f := fun ζ => Complex.exp (Complex.I * f ζ)) (F := ∅) hε (by linarith) finite_empty N40_2Rep.greenian_dWin ?_ d1 d2 d3 ?_ hM ?_ ?_ ?_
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
    have hoff : (∀ j : ℤ, (f t).re ≠ w + j * (2 * π)) ∧ ∀ j : ℤ, (f t).re ≠ v + j * (2 * π) := by
      have ht2 : |t + c| < 2 * ε := by rwa [sub_neg_eq_add] at ht'
      refine ⟨fun j e => (ho t ht2 j).1 ?_, fun j e => (ho t ht2 j).2 ?_⟩ <;> rw [← e, ← into_real h ht']
    have k1 : Tendsto (fun ζ => W.harmonic q C (Complex.exp (Complex.I * f ζ))) (𝓝[H] (t : ℂ)) (𝓝 (W.harmonic q C (cis (f t).re))) :=
      ((mean_cont hoff.1 hoff.2).tendsto.comp (hec t ht')).mono_left nhdsWithin_le_nhds
    have k2 : Tendsto (turnA q st f a) (𝓝[H] (t : ℂ)) (𝓝 (turnA q st f a t)) :=
      ((turnA_cont q st h).continuousAt (isOpen_ball.mem_nhds (real_ball ht'))).tendsto.mono_left nhdsWithin_le_nhds
    have k3 := (k1.sub (k2.const_mul 1)).sub (hl t (by simp [N79_1FedPsd.flat]))
    have e : W.harmonic q C (cis (f t).re) - 1 * turnA q st f a t - (N79_1FedPsd.flat val).value t = 0 := by
      have h1 := hc t ht'
      have h2 : a t = 0 := h.zero t ht'
      unfold edgeV at h1
      show _ - _ - val = 0
      unfold turnA
      rw [h2, ← h1]; ring
    rwa [e] at k3

/-- **`DoorLaw`.** -/
theorem doorLaw : DoorLaw := by
  intro p hp L hL w v hleg hg c ε f a h ho
  have hq : 0 < p.q := hp.1.1
  obtain ⟨val, hval, hc⟩ := edge_const (ρ := p.ρ) hq hg h ho
  refine ⟨val, hval, fun Q hQ => ?_⟩
  have hlaw : (L (CircleWord.reciprocal w v p.ρ)).map Prod.snd = gffLaw dWin ((CircleWord.reciprocal w v p.ρ).harmonic p.q (refC p)) :=
    (hL.2 _ hleg.1).1.2
  have := HalfDiscLine.prob_steps (flat_valid val)
  have s1 : StandardBorelSpace (Fld (halfDisc c ε)) := LQGMetric.standardBorelSpace_distOn _
  have s2 : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have k1 := N79_1Image.ae_map_of_standard (N79Transfer.measurable_restrict (N79_1FedCon.disc_le c ε)).aemeasurable hQ
  have k2 := ae_of_ae_map (discRead_meas p.q _ h).aemeasurable ((door_equiv (C := refC p) h ho hc).1.ae_le k1)
  rw [← hlaw] at k2
  exact ae_of_ae_map measurable_snd.aemeasurable k2

end IGBlueprint.Lib.N79_1FedPdl

import IGBlueprint.Lib.N52_1FinHeiB
import IGBlueprint.Lib.N27_5FinIn

/-!
# Node 52.1: the height of a contact of two ordered lines

`heights`: step 4, `Heights k` (for every `k`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N52_1Fin

open IGBlueprint
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_5Fin (Below)

variable {a b : Passage}

theorem line_proper (h : a.line) : ProperLine a.pos := ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

theorem line_path (h : a.line) (he : a.arg = logSecants a.I a.pos) : N28_2Fin.IsPath (a.project 0) :=
  ⟨by show a.I.OrdConnected; rw [h.1]; exact ordConnected_univ,
    fun s _ => N29_1.project_localArc_of_logSecants h.1 (line_proper h) he 0 s⟩

/-- Near its straight point the secants of a straight passage have one branch. -/
theorem straight_angle {A : Passage} {s : ℝ} {F : Flattening} (hF : F.straight A s) (hA : A.localArc s) {m : ℤ}
    (hm : ∀ᶠ u in 𝓝[>] s, F.angle A s u = fullTurn * m) : ∀ᶠ r in 𝓝[<] s, F.angle A r s = fullTurn * m := by
  obtain ⟨hL, -, N, hN, hmono, hreal⟩ := hF
  obtain ⟨d, hd, -, hc, hi, hsec⟩ := hA
  obtain ⟨δ', hδ', hsub'⟩ := Metric.mem_nhds_iff.1 hN
  set δ := min d δ' with hδd
  have hδ : 0 < δ := lt_min hd hδ'
  set J := Ioo (s - δ) (s + δ) with hJ
  have hJN : J ⊆ N := fun y hy => hsub' (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hy.1, hy.2, min_le_right d δ'])
  have hJI : J ⊆ Icc (s - d) (s + d) := fun y hy =>
    ⟨by linarith [hy.1, min_le_left d δ'], by linarith [hy.2, min_le_left d δ']⟩
  set T : Set (ℝ × ℝ) := (J ×ˢ J) ∩ {p | p.1 < p.2} with hT
  have hTc : Convex ℝ T := by
    refine ((convex_Ioo _ _).prod (convex_Ioo _ _)).inter ?_
    have h0 : {p : ℝ × ℝ | p.1 < p.2} = {p | p.1 - p.2 < 0} := by
      ext p; exact (sub_neg (a := p.1) (b := p.2)).symm
    rw [h0]
    exact convex_halfSpace_lt (𝕜 := ℝ) (E := ℝ × ℝ) (f := fun p => p.1 - p.2)
      ((LinearMap.fst ℝ ℝ ℝ - LinearMap.snd ℝ ℝ ℝ).isLinear) 0
  have hTs : T ⊆ secantDomain (Icc (s - d) (s + d)) := fun p hp => ⟨hJI hp.1.1, hJI hp.1.2, hp.2⟩
  have hne : ∀ p ∈ T, A.pos p.1 ≠ A.pos p.2 := fun p hp h => (show p.1 < p.2 from hp.2).ne (hi (hJI hp.1.1) (hJI hp.1.2) h)
  have hpc : ContinuousOn (fun p : ℝ × ℝ => (A.pos p.1, A.pos p.2)) T :=
    (hc.comp continuousOn_fst fun p hp => hJI hp.1.1).prodMk (hc.comp continuousOn_snd fun p hp => hJI hp.1.2)
  have h1 : ContinuousOn (fun p : ℝ × ℝ => F.angle A p.1 p.2) T :=
    (hsec.1.mono hTs).add (hL.1.comp hpc fun p hp => ⟨mem_univ _, mem_univ _, hne p hp⟩)
  have g1 : ∀ p ∈ T, ArgOf (F.angle A p.1 p.2) (F.F (A.pos p.2) - F.F (A.pos p.1)) := fun p hp => by
    have h2 := N27_3Fin.argOf_mul (hsec.2 p (hTs hp)) (hL.2 _ (mem_univ _) _ (mem_univ _) (hne p hp)).1
    rwa [mul_div_cancel₀ _ (sub_ne_zero.2 (hne p hp).symm)] at h2
  have g2 : ∀ p ∈ T, ArgOf 0 (F.F (A.pos p.2) - F.F (A.pos p.1)) := fun p hp => by
    have h2 : 0 < (F.F (A.pos p.2)).re - (F.F (A.pos p.1)).re := sub_pos.2 (hmono (hJN hp.1.1) (hJN hp.1.2) hp.2)
    have h3 : F.F (A.pos p.2) - F.F (A.pos p.1) = (((F.F (A.pos p.2)).re - (F.F (A.pos p.1)).re : ℝ) : ℂ) :=
      Complex.ext (by simp) (by simp [hreal _ (hJN hp.1.1), hreal _ (hJN hp.1.2)])
    rw [h3]
    exact N27_3Fin.argOf_of_pos h2
  obtain ⟨j, hj⟩ := N29_7Fin.arg_const hTc.isPreconnected h1 (continuousOn_const (c := (0 : ℝ))) g1 g2
  have hsJ : s ∈ J := ⟨by linarith, by linarith⟩
  obtain ⟨u, hu, hu'⟩ := (hm.and (Ioo_mem_nhdsGT (show s < s + δ by linarith))).exists
  have h2 := hj (s, u) ⟨⟨hsJ, by linarith [hu'.1], hu'.2⟩, hu'.1⟩
  filter_upwards [Ioo_mem_nhdsLT (show s - δ < s by linarith)] with r hr
  have h3 := hj (r, s) ⟨⟨⟨hr.1, by linarith [hr.2]⟩, hsJ⟩, hr.2⟩
  exact (h3.trans h2.symm).trans hu

/-- A common incoming piece of matched heights gives equal offsets. -/
theorem offset_of_matched {k : ℝ} (la : a.line) (lb : b.line) (ea : a.arg = logSecants a.I a.pos)
    (eb : b.arg = logSecants b.I b.pos) (hB : Below a.pos b.pos) {s t : ℝ} (hst : a.pos s = b.pos t)
    (h : (a.project 0).matchedIn (b.project 0) k s t) : a.offset = b.offset := by
  obtain ⟨u, hu, v, hv, hus, hvt, hpc, hag⟩ := h
  have ha := line_proper la
  have hb := line_proper lb
  obtain ⟨u', hu', ρ, hρ, hF⟩ := N27_5Fin.fol_in (line_path la ea) (line_path lb eb)
    (show s ∈ a.I by rw [la.1]; trivial) (show t ∈ b.I by rw [lb.1]; trivial) ⟨u, hu, v, hv, hus, hvt, hpc⟩
  have hev := hag s ⟨hus.le, le_rfl⟩ t ⟨hvt.le, le_rfl⟩ (by
    show Complex.exp (a.pos s) + 0 = Complex.exp (b.pos t) + 0; rw [hst])
  have hle : 𝓝[<] s ≤ 𝓝[Icc u' s] s := by
    rw [← nhdsWithin_Ico_eq_nhdsLT hu']; exact nhdsWithin_mono _ Ico_subset_Icc_self
  have hρt : Tendsto ρ (𝓝[<] s) (𝓝 t) := by
    have := (hF.cont s ⟨hu'.le, le_rfl⟩).mono_left hle
    rwa [hρ] at this
  have hid : Tendsto (fun r : ℝ => r) (𝓝[<] s) (𝓝 s) := tendsto_id.mono_left nhdsWithin_le_nhds
  have htt : Tendsto (fun r => ((r, ρ r), (s, t))) (𝓝[<] s) (𝓝 ((s, t), (s, t))) :=
    (hid.prodMk_nhds hρt).prodMk_nhds tendsto_const_nhds
  have ball_a : ∀ᶠ r in 𝓝[<] s, a.pos r ∈ ball (a.pos s) 1 :=
    ((ha.cont.tendsto s).comp hid).eventually (ball_mem_nhds _ one_pos)
  have ball_b : ∀ᶠ r in 𝓝[<] s, b.pos (ρ r) ∈ ball (a.pos s) 1 :=
    ((hb.cont.tendsto t).comp hρt).eventually (by rw [hst]; exact ball_mem_nhds _ one_pos)
  obtain ⟨r, ⟨⟨h1, h2⟩, h3⟩, h4, h5⟩ := (((htt.eventually hev).and ball_a).and ball_b).and
    ((show ∀ᶠ r in 𝓝[<] s, r ∈ Ioo (max u' u) s from Ioo_mem_nhdsLT (max_lt hu' hus)).and
      (hρt.eventually (lt_mem_nhds hvt))) |>.exists
  have hru' : r ∈ Icc u' s := ⟨(le_max_left _ _).trans h4.1.le, h4.2.le⟩
  have hru : u ≤ r := (le_max_right _ _).trans h4.1.le
  have hrt : ρ r < t := by rw [← hρ]; exact hF.mono hru' ⟨hu'.le, le_rfl⟩ h4.2
  have hE : (b.project 0).pos (ρ r) = (a.project 0).pos r := hF.pos r hru'
  have hE' : a.pos r = b.pos (ρ r) := N29_1.exp_injOn_ball _ h2 h3 (add_right_cancel hE.symm)
  have h6 := h1 ⟨hru, h4.2.le⟩ ⟨h5.le, hrt.le⟩ ⟨hus.le, le_rfl⟩ ⟨hvt.le, le_rfl⟩ h4.2 hrt hE.symm (by
    show Complex.exp (a.pos s) + 0 = Complex.exp (b.pos t) + 0; rw [hst])
  have h7 := args_eq ha hb hB hst hE' h4.2 hrt
  change a.offset + chi k * (a.arg r s + expTurn (a.pos r) (a.pos s)) =
    b.offset + chi k * (b.arg (ρ r) t + expTurn (b.pos (ρ r)) (b.pos t)) at h6
  rw [ea, eb, la.1, lb.1, h7, hE', hst] at h6
  linarith

/-- **Step 4.** -/
theorem heights (k : ℝ) : Heights k := by
  intro a b la lb ea eb hB s t hst
  have ha := line_proper la
  have hb := line_proper lb
  refine ⟨offset_of_matched la lb ea eb hB hst, ?_⟩
  rintro e d ⟨⟨lA, lB, -⟩, F, hF, hfrom, m, n, ⟨hm, hn⟩, hd⟩
  have hbt : Tendsto b.pos (𝓝[<] t) (𝓝 (a.pos s)) := by rw [hst]; exact (hb.cont.tendsto t).mono_left nhdsWithin_le_nhds
  cases e with
  | right =>
    exfalso
    obtain ⟨W, hW, hside⟩ := N29_1.oriented_projected_sides ha hF
    obtain ⟨u, h1, h2⟩ := (hfrom.2.and_eventually (hbt.eventually hW)).exists
    refine hB.up hb u ((hside _ h2).2.1 ?_)
    have h3 : 0 < -(1 : ℝ) * (F.F (Complex.exp (b.pos u) + 0)).im := h1
    linarith
  | left =>
    refine ⟨rfl, ?_⟩
    obtain ⟨r, h1, h2⟩ := ((chart_args ha hb hB hst hF).and (straight_angle hF lA hm)).exists
    obtain ⟨u, h3, h4⟩ := (h1.and hn).exists
    change (b.arg u t + expTurn (b.pos u) (b.pos t)) + F.L (Complex.exp (b.pos u) + 0) (Complex.exp (b.pos t) + 0) =
      Flattening.halfArg .left (-F.F (Complex.exp (b.pos u) + 0)) + fullTurn * n at h4
    change (a.arg r s + expTurn (a.pos r) (a.pos s)) + F.L (Complex.exp (a.pos r) + 0) (Complex.exp (a.pos s) + 0) =
      fullTurn * m at h2
    rw [ea, la.1, add_zero, add_zero] at h2
    rw [eb, lb.1, add_zero, add_zero] at h4
    have h5 : fullTurn * (n : ℝ) = fullTurn * m := by linarith
    have h6 : (n : ℝ) = m := mul_left_cancel₀ N27_3Fin.ft_pos.ne' h5
    have h7 : n = m := by exact_mod_cast h6
    rw [hd, h7, sub_self, Int.cast_zero, zero_mul, add_zero]
    rfl

end IGBlueprint.Lib.N52_1Fin

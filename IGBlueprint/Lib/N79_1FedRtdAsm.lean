import IGBlueprint.Lib.N79_1FedRtdPst
import IGBlueprint.Lib.N79_1FedPsdDet
import IGBlueprint.Lib.N79_1FedPsdCpl
import IGBlueprint.Lib.N79_1FedSrpAsm
import IGBlueprint.Lib.N79_1RulStyBas

/-!
# `RootDoor` of node 79.1 from three parts

`meets_of_host`: the root of `HostStep`, the rational time of `past_eq` and the chart of `SideDoor` give `Meets`. `rootDoor_of : HostStep → LiftOrder → SideDoor → RootDoor`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1FedRtd

open IGBlueprint IGBlueprint.QLines IGBlueprint.Lib.N79_1Fed IGBlueprint.Lib.N79_1FedPsd
open IGBlueprint.AnnularCut (halfDisc)
open IGBlueprint.Lib.N79_1Edge (rot continuous_rot injective_rot rot_pt)
open IGBlueprint.Lib.N79_1Cross (ext)
open IGBlueprint.Lib.N29_1 (upSet downSet ProperLine)
open IGBlueprint.Lib.N79_1RulBas (lowAngle Fits Along near_sides back)
open IGBlueprint.Lib.N79_1RulOrd (Graph)
open IGBlueprint.Lib.N24_2Fin (pd measurable_pd)
open InteractingSLE (seedRayClosure)
open InteractingSLE.Supp9B (leftSide rightSide compl_seedRayClosure_eq)

attribute [local instance] N22_1Fin.fldStd
attribute [-instance] curveTopology

/-- The copy of a point, `k` turns above. -/
theorem lift_eq (k : ℤ) (w : ℂ) : N79_1FedPsd.lift k (Complex.I * w) = pt (w + (k * (2 * π) : ℝ) * Complex.I) := by
  unfold N79_1FedPsd.lift
  congr 1
  linear_combination -w * Complex.I_mul_I

theorem rot_spot {A : Curve} {u : ℝ} (h : A.run u = pt (value (A.run u))) : rot (pt (spot A u)) = A.run u := by
  rw [rot_pt]
  refine Eq.trans (congrArg pt ?_) h.symm
  unfold spot
  linear_combination -(value (A.run u)) * Complex.I_mul_I

theorem lift_inj {k : ℤ} {ζ ζ' : ℂ} (h : N79_1FedPsd.lift k ζ = N79_1FedPsd.lift k ζ') : ζ = ζ' := by
  have h1 := OnePoint.coe_injective h
  exact mul_left_cancel₀ (neg_ne_zero.2 Complex.I_ne_zero) (add_right_cancel h1)

/-- A point of the closed half-plane near the contact, not on the other side of the copy, is on the closed side `S`. -/
theorem side_of {f : ℝ → ℂ} {γ : ℝ≥0 → ℂ} {u₀ x z₀ : ℝ} {ν : ℝ → ℝ≥0} {S : Set ℂ} {k : ℤ} (hf : ProperLine f) (h : Along f γ u₀ 0 ν) (hγ : γ 0 = (x : ℂ))
    (hz : Complex.I * f u₀ = z₀) (hS : (k < 0 ∧ S = rightSide γ) ∨ (0 < k ∧ S = leftSide γ)) (hne : z₀ ≠ x) :
    ∀ᶠ w in 𝓝 (f u₀), 0 ≤ (Complex.I * w).im → ((k < 0 → w ∉ upSet f) ∧ (0 < k → w ∉ downSet f)) → Complex.I * w ∈ S ∨ Complex.I * w ∈ range γ := by
  obtain ⟨F, -, hl, hr, W, hW, hs⟩ := near_sides hf h
  have hc : Tendsto (fun w : ℂ => (Complex.I * w).re) (𝓝 (f u₀)) (𝓝 z₀) := by
    have h1 : Continuous fun w : ℂ => (Complex.I * w).re := by fun_prop
    have h2 := h1.tendsto (f u₀)
    rwa [hz, Complex.ofReal_re] at h2
  filter_upwards [hW, hc.eventually_ne hne] with w hw hwx him hk
  have hb : back 0 w = Complex.I * w := by unfold back; simp
  have h1 := hs w hw
  rw [hb] at h1
  by_cases hseed : Complex.I * w ∈ seedRayClosure γ
  · rcases hseed with h2 | ⟨h2, -⟩
    · exact .inr h2
    · rw [hγ, Complex.ofReal_re] at h2; exact absurd h2 hwx
  have h2 : Complex.I * w ∈ leftSide γ ∪ rightSide γ := by rw [← compl_seedRayClosure_eq h.proper h.real]; exact hseed
  left
  rcases hS with ⟨hk0, rfl⟩ | ⟨hk0, rfl⟩
  · exact h2.resolve_left fun h3 => hk.1 hk0 (h1.1.1 (hl _ h3))
  · exact h2.resolve_right fun h3 => hk.2 hk0 (h1.2.1 (hr _ h3))

variable {p : PairParameters} {I : AnnularCut} {x : ℝ} {c ε : ℚ} {ω : Cod × HField} {A E : Curve} {t : ℝ} {y : ℚ} {k : ℤ} {z₀ : ℝ}

/-- **A host gives a meeting in a door.** -/
theorem meets_of_host (g4 : SideDoor) (hp : p.good) (hI : I.marked) (ht : TipRead I) (hx : 0 < x) (hA : N23_1Fin.AllGen (pd ω.1).1.W) (hr : RefLine I x (pd ω.1).1 A)
    (ht1 : t < 1) (hc : A.run t ∈ N79_1Fed.disc c ε)
    (hM : ((I.edgeSteps p c ε).line p.q (-(y : ℝ)) (lowAngle p false k) ω.2).Simple ∧
      ((I.edgeSteps p c ε).line p.q (-(y : ℝ)) (lowAngle p false k) ω.2).trace ⊆ closure half)
    (hL : ((I.edgeSteps p c ε).line p.q (-(y : ℝ)) 0 ω.2).trace ⊆ closure half)
    (H : Host p I c ε ω.2 A E t y k z₀)
    (hlift : ∀ t' ∈ Ioo 0 t, A.run t' = pt (value (A.run t) + (k * (2 * π) : ℝ) * Complex.I) →
      (k < 0 → ∀ᶠ u in 𝓝[>] t, value (A.run u) ∉ upSet (deck (-k) ∘ ext A)) ∧ (0 < k → ∀ᶠ u in 𝓝[>] t, value (A.run u) ∉ downSet (deck (-k) ∘ ext A))) :
    ∃ i : Idx, i.Ok p I c ε ∧ ∃ (d : Door) (τ' : ℝ), Meets p I x c ε i ω A d t τ' ∧ ∃ O ∈ 𝓝 (A.run t), rot '' (i.lin p I c ε ω.2).trace ∩ O ⊆ E.trace := by
  obtain ⟨t', ht', e1, γ, a, τM, S, ν, ha1, hfit, hτM, hMτ, hout, hS, hal, hLS, hcop⟩ := H.back
  obtain ⟨τ, hτ, e2, hbef, O, hO, hOE⟩ := H.line
  have gr := line_graph hx hr
  have ht0 : 0 < t := ht'.1.trans ht'.2
  have it : t ∈ Icc (0:ℝ) 1 := ⟨ht0.le, ht1.le⟩
  have it' : t' ∈ Icc (0:ℝ) 1 := ⟨ht'.1.le, (ht'.2.trans ht1).le⟩
  have hpt : ∀ u ∈ Icc (0:ℝ) 1, A.run u = pt (value (A.run u)) := fun u hu => line_pt hr hu
  have hz0 : z₀ ≠ -(y : ℝ) := by rcases hout with ⟨h, -⟩ | ⟨h, -⟩ <;> [exact h.ne; exact h.ne']
  -- the past
  obtain ⟨s, σ, hσ, hσt, hP⟩ := past_eq hI ht hA hr ht'.1.le ht'.2 ht1.le
  have hk0 : k ≠ 0 := by rcases hS with ⟨h, -⟩ | ⟨h, -⟩ <;> [exact h.ne; exact h.ne']
  have e1' : A.run t' = pt (value (A.run t) + (k * (2 * π) : ℝ) * Complex.I) := by rw [e1, ← H.spot_eq]; exact lift_eq _ _
  -- the copy is near the contact only near the time `t'`
  have hcl : Continuous fun ζ : ℂ => N79_1FedPsd.lift k ζ := OnePoint.continuous_coe.comp (by fun_prop)
  have hwall : ∀ᶠ ζ in 𝓝 (z₀ : ℂ), pt ζ ∈ ((I.edgeSteps p c ε).line p.q (-(y : ℝ)) (lowAngle p false k) ω.2).trace ↔ N79_1FedPsd.lift k ζ ∈ A.run '' Icc 0 σ := by
    have hC : IsClosed (A.run '' Icc σ t) := (isCompact_Icc.image (N17_2Window.continuous_run A)).isClosed
    have hn : N79_1FedPsd.lift k z₀ ∉ A.run '' Icc σ t := by
      rintro ⟨u, hu, e⟩
      rw [← e1] at e
      have := hr.1 ⟨(ht'.1.trans hσ).le.trans hu.1, hu.2.trans ht1.le⟩ it' e
      linarith [hu.1]
    filter_upwards [H.wall, (hC.isOpen_compl.preimage hcl).mem_nhds hn] with ζ h1 h2
    rw [h1]
    constructor
    · rintro ⟨u, hu, e⟩
      exact ⟨u, ⟨hu.1, le_of_not_gt fun h => h2 ⟨u, ⟨h.le, hu.2⟩, e⟩⟩, e⟩
    · rintro ⟨u, hu, e⟩
      exact ⟨u, ⟨hu.1, hu.2.trans hσt.le⟩, e⟩
  -- the ball
  obtain ⟨r₁, hr₁, hW⟩ := Metric.eventually_nhds_iff.1 (hwall.and (hcop σ hσt))
  have hzc : |z₀ + c| < ε := by
    obtain ⟨w, hw, e⟩ := hc
    have h1 : value (A.run t) = w := by rw [← e]; rfl
    have h2 : w = -Complex.I * z₀ := by
      have := H.spot_eq; unfold spot at this; rw [h1] at this
      rw [← this]; linear_combination w * Complex.I_mul_I
    rw [mem_ball_iff_norm, h2, show -Complex.I * (z₀ : ℂ) - (c : ℝ) * Complex.I = -Complex.I * ((z₀ + c : ℝ) : ℂ) by push_cast; ring, norm_mul, norm_neg,
      Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs] at hw
    exact hw
  set η := min (r₁ / 4) ((ε - |z₀ + c|) / 4) with hη
  have hη0 : 0 < η := lt_min (by linarith) (by linarith)
  obtain ⟨ρ, hρ1, hρ2⟩ := exists_rat_btwn (show η < 2 * η by linarith)
  obtain ⟨o, ho1, ho2⟩ := exists_rat_btwn (show z₀ - η < z₀ by linarith)
  have hoz : |z₀ - o| < η := by rw [abs_lt]; constructor <;> linarith
  have hη1 := min_le_left (r₁ / 4) ((ε - |z₀ + c|) / 4)
  have hη2 := min_le_right (r₁ / 4) ((ε - |z₀ + c|) / 4)
  rw [← hη] at hη1 hη2
  have hball : ∀ ζ ∈ closedBall (((o : ℝ)) : ℂ) (ρ : ℝ), dist ζ (z₀ : ℂ) < r₁ := fun ζ hζ => by
    have h1 := dist_triangle ζ ((o : ℝ) : ℂ) z₀
    have h2 : dist ((o : ℝ) : ℂ) (z₀ : ℂ) = |z₀ - o| := by rw [dist_comm, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have h3 := mem_closedBall.1 hζ
    linarith
  -- the door
  obtain ⟨d, don, dsm, dS, ⟨x₁, hx₁, ex₁⟩, dn⟩ := g4 _ γ _ a τM z₀ S hM.1 hM.2 ha1 hfit hτM hMτ hout o ρ r₁ (hoz.trans hρ1) hr₁
  obtain ⟨W, hWn, hWd⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 dn
  set i : Idx := ⟨y, k, s, k, o, ρ⟩ with hi
  have hturn : lowAngle p false k ≠ 0 := by
    have hr0 : 0 < p.r := hp.2.1.trans hp.2.2
    have hχ : 0 < chi p.q := N43_1Fin.chi_pos hp.1
    unfold lowAngle
    show (0:ℝ) + -(k * p.r) / chi p.q ≠ 0
    rw [zero_add]
    exact div_ne_zero (neg_ne_zero.2 (mul_ne_zero (by exact_mod_cast hk0) hr0.ne')) hχ.ne'
  have hAt : A.run t = rot (pt (d.Θ x₁)) := by rw [ex₁, ← H.spot_eq]; exact (rot_spot (hpt t it)).symm
  have hLt : (i.lin p I c ε ω.2).run τ = pt (d.Θ x₁) := injective_rot (e2.symm.trans hAt)
  have hcA : Tendsto (fun u => value (A.run u)) (𝓝 t) (𝓝 (value (A.run t))) := (value_cont hpt).continuousAt (Icc_mem_nhds ht0 ht1)
  have hcs : Tendsto (spot A) (𝓝 t) (𝓝 (z₀ : ℂ)) := by
    have := hcA.const_mul Complex.I
    rwa [show Complex.I * value (A.run t) = (z₀ : ℂ) from H.spot_eq] at this
  have him : ∀ u ∈ Icc (0:ℝ) 1, 0 ≤ (spot A u).im := fun u hu => by
    have h1 : 0 ≤ (ext A u).re := gr.re_nonneg hu.1
    rw [Graph.ext_mid hu] at h1
    show 0 ≤ (Complex.I * value (A.run u)).im
    simpa using h1
  have hev01 : ∀ᶠ u in 𝓝 t, u ∈ Icc (0:ℝ) 1 := Icc_mem_nhds ht0 ht1
  -- the path is in the closed side
  have hpath : ∀ᶠ u in 𝓝 t, spot A u ∈ S ∨ spot A u ∈ range γ := by
    obtain ⟨u₀, hu0, hut, hon⟩ := hbef
    have hle : ∀ᶠ u in 𝓝 t, u ≤ t → spot A u ∈ S ∨ spot A u ∈ range γ := by
      filter_upwards [hcs.eventually hLS, Ioi_mem_nhds hut, hev01] with u h1 h2 h3 h4
      refine h1 ?_
      obtain ⟨w, hw, e⟩ := hon u ⟨(show u₀ < u from h2).le, h4⟩
      have h5 : pt (spot A u) = w := injective_rot ((rot_spot (hpt u h3)).trans e.symm)
      rw [h5]; exact hw
    have hgt : ∀ᶠ u in 𝓝 t, t < u → spot A u ∈ S ∨ spot A u ∈ range γ := by
      obtain ⟨l1, l2⟩ := hlift t' ht' e1'
      have hft : (deck (-k) ∘ ext A) t' = value (A.run t) := by
        show deck (-k) (ext A t') = _
        rw [Graph.ext_mid it', e1', N79_1Cross.value_pt, N79_1RulOrd.deck_eq]
        unfold fullTurn; push_cast; ring
      have h1 := side_of (N79_1RulBas.lift_line gr (-k)).1 hal hfit.2.1 (by rw [hft]; exact H.spot_eq) hS hz0
      rw [hft] at h1
      have h2 : ∀ᶠ u in 𝓝[>] t, (k < 0 → value (A.run u) ∉ upSet (deck (-k) ∘ ext A)) ∧ (0 < k → value (A.run u) ∉ downSet (deck (-k) ∘ ext A)) := by
        rcases lt_or_gt_of_ne hk0 with h | h
        · exact (l1 h).mono fun u hu => ⟨fun _ => hu, fun h' => absurd h (not_lt.2 h'.le)⟩
        · exact (l2 h).mono fun u hu => ⟨fun h' => absurd h (not_lt.2 h'.le), fun _ => hu⟩
      have h3 := eventually_nhdsWithin_iff.1 h2
      filter_upwards [h3, hcA.eventually h1, hev01] with u q1 q2 q3 q4
      exact q2 (him u q3) (q1 q4)
    filter_upwards [hle, hgt] with u h1 h2
    rcases le_or_gt u t with h | h
    · exact h1 h
    · exact h2 h
  refine ⟨i, ⟨H.near, H.ready, H.ready', hturn, ?_, ?_⟩, d, τ, ⟨hr, ?_, don, ?_, ⟨ht0, ht1⟩, hτ, ?_, ⟨⟨x₁, hx₁, hAt⟩, ?_⟩, ⟨⟨x₁, hx₁, hLt⟩, ?_⟩, e2, hbef⟩, O, hO, hOE⟩
  · exact_mod_cast hη0.trans hρ1
  · show |(o : ℝ) + c| + ρ < ε
    have h1 : |(o : ℝ) + c| ≤ |z₀ + c| + |z₀ - o| := by
      have := abs_sub_abs_le_abs_sub ((o : ℝ) + c) (z₀ + c)
      rw [show (o : ℝ) + c - (z₀ + c) = -(z₀ - o) by ring, abs_neg] at this
      linarith
    linarith
  · -- the wall
    ext ζ
    constructor
    · rintro ⟨h1, h2⟩
      rw [hP] at h2
      exact ⟨h1, (hW (hball ζ h1)).1.2 h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by rw [hP]; exact (hW (hball ζ h1)).1.1 h2⟩
  · -- free
    intro ζ hζ h0 j hj
    rw [hP] at hj
    exact (hW (show dist (d.Θ ζ) z₀ < r₁ by rw [dist_eq_norm]; exact dsm ζ hζ)).2 j hj (dS ζ hζ h0)
  · -- new
    rw [hP]
    rintro ⟨u, hu, e⟩
    have := hr.1 ⟨hu.1, hu.2.trans (hσt.trans ht1).le⟩ it e
    linarith [hu.2]
  · -- the path is in the door
    filter_upwards [hpath, hcs.eventually_mem hWn, hev01] with u h1 h2 h3
    obtain ⟨ζ, hζ, e⟩ := hWd ⟨h2, him u h3, h1⟩
    exact ⟨ζ, hζ, by show rot (pt (d.Θ ζ)) = _; rw [e]; exact rot_spot (hpt u h3)⟩
  · -- the line is in the door
    have hLz : (i.lin p I c ε ω.2).run τ = pt (z₀ : ℂ) := by rw [hLt, ex₁]
    have hc2 := N17_2Window.continuous_run (i.lin p I c ε ω.2)
    have h1 : ∀ᶠ v in 𝓝 τ, (i.lin p I c ε ω.2).run v ∈ range pt := by
      refine hc2.continuousAt.eventually_mem ?_
      rw [hLz]
      exact OnePoint.isOpenEmbedding_coe.isOpen_range.mem_nhds ⟨_, rfl⟩
    filter_upwards [h1, near_of emb_id hLz hWn, near_of emb_id hLz hLS, Icc_mem_nhds hτ.1 hτ.2] with v ⟨w, hw⟩ h2 h3 h4
    have hm : pt w ∈ (i.lin p I c ε ω.2).trace := ⟨v, h4, hw.symm⟩
    have h5 : 0 ≤ w.im := by
      obtain ⟨w', e, h6⟩ := N79_1Clo.half_mem (hL hm) (OnePoint.coe_ne_infty w)
      rw [OnePoint.coe_injective e]; exact h6
    obtain ⟨ζ, hζ, e⟩ := hWd ⟨h2 w hw.symm, h5, h3 w hw.symm hm⟩
    exact ⟨ζ, hζ, by show id (pt (d.Θ ζ)) = _; rw [e]; exact hw⟩

/-- **`RootDoor` from three parts.** -/
theorem rootDoor_of (g1 : HostStep) (g2 : LiftOrder) (g4 : SideDoor) : RootDoor := by
  intro p I hp hI hs ht x hx L hL c ε P hP
  have hb := (N79_1PosSta.edgeSteps_spec p I (c : ℝ) ε).1
  have hc := cset_ae hp hI hs ht hL
  have fst_ae : ∀ {Q : DiskPair → Prop}, (∀ᵐ w ∂L (refWord p I), Q w) → ∀ᵐ ω ∂P, Q (pd ω.1) := fun {Q} h => by
    have h1 := ae_code hc h
    rw [← hP.fst] at h1
    exact ae_of_ae_map measurable_fst.aemeasurable h1
  have k2 : ∀ᵐ ω ∂P, ∀ (y : ℚ) (θ : ℚ ⊕ ℤ), ((I.edgeSteps p c ε).word p.q (-(y : ℝ)) (θ.elim (fun _ => 0) (lowAngle p false))).ready →
      ((I.edgeSteps p c ε).line p.q (-(y : ℝ)) (θ.elim (fun _ => 0) (lowAngle p false)) ω.2).Simple ∧
        ((I.edgeSteps p c ε).line p.q (-(y : ℝ)) (θ.elim (fun _ => 0) (lowAngle p false)) ω.2).trace ⊆ closure half := by
    refine ae_all_iff.2 fun y => ae_all_iff.2 fun θ => ?_
    by_cases hW : ((I.edgeSteps p c ε).word p.q (-(y : ℝ)) (θ.elim (fun _ => 0) (lowAngle p false))).ready
    · filter_upwards [ae_of_ae_map measurable_snd.aemeasurable (hP.snd.ae_le (N79_1Clo.line_geom hp.1 hb hW))] with ω h _
      exact ⟨h.1, h.2.2⟩
    · exact .of_forall fun _ h => absurd h hW
  filter_upwards [g1 p I hp hI hs ht x hx L hL c ε P hP, fst_ae (g2 p I hp hI hs ht x hx L hL), fst_ae (ae_rn hp hI hs ht hL), k2] with ω w1 w2 w3 w4
  intro A hA h hh y a t τ hR
  obtain ⟨hτ, y', k, z₀, H⟩ := w1 A hA h hh y a t τ hR
  refine ⟨hτ, meets_of_host g4 hp hI ht hx.1 w3.run.gen hA hR.lt1 hR.near (w4 y' (.inr k) H.ready') (w4 y' (.inl 0) H.ready).2 H fun t' ht' e => ?_⟩
  exact w2 A hA h hh t t' k ht'.1 ht'.2 hR.lt1 hR.base e

end IGBlueprint.Lib.N79_1FedRtd

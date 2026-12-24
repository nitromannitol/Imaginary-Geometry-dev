import IGBlueprint.Lib.N72_8FinSlrCar
import IGBlueprint.Lib.N72_8FinRidMee
import IGBlueprint.Lib.N72_8FinLnrFol

/-!
# Node 72.8, `RideRun`: the partner of the ride at an inner tip

`lead_near`: the partner of a sample without marks near the root, whose field agrees with that of the sample in the chart `cq r`, has the same path in this chart. `tip_go`: a ride has, just
before its time, a restart with a partner, and the partner follows the curve on both sides of the time, through the chart of the past.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_8Fin.Slr

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_8Fin (Sample Carrier Rigid later)
open IGBlueprint.Lib.N43_1Fin (Rst tr)
open IGBlueprint.Lib.N27_4Fin (zipMap zip_eq)
open IGBlueprint.Lib.N72_7Fin.Abf (mu mu_real)
open IGBlueprint.Lib.N72_8Fin.Lnr (cq ct cq_sym ct_diff cq_deriv ct_real cq_low cq_mu cq_norm inv_mono)
open Rid (zip_near rest_small mark_real cum_none opening_none rst_clock exists_ae tr_cont)
open Goi (Ride)
open QuantumZipper (Hbar)

/-- **The partner leads the path.** -/
theorem lead_near {k r : ℝ} {S : Set Sample} (hS : Rigid k S) (hr : 0 < r) {R C : Curve} {g G : HField} {w : Word} (hw : ∀ s, ∀ y ∈ w.sites s, r ≤ |y|)
    (m1 : (w0, (R, g)) ∈ S) (m2 : (w, (C, G)) ∈ S)
    (hg : restrictField (hCap (1/4)) g = coordField (hCap (1/4)) (cq r) (fun z => (ct r z).im) (chi k) G) {c : ℝ}
    (hs : ∀ u ∈ Icc 0 c, ∃ z : ℂ, C.run u = pt z ∧ ‖z‖ < r / 16) :
    ∃ χ : ℝ → ℝ, ContinuousOn χ (Icc 0 c) ∧ StrictMonoOn χ (Icc 0 c) ∧ MapsTo χ (Icc 0 c) (Ico 0 1) ∧
      ∀ u ∈ Icc 0 c, ∃ z : ℂ, 0 ≤ z.im ∧ ‖z‖ < 1/4 ∧ R.run (χ u) = pt z ∧ C.run u = pt (r * mu z) := by
  have hq := cq_sym hr
  have hb : ball (0 : ℂ) (1/4) ⊆ ball 0 (1/2) := ball_subset_ball (by norm_num)
  have ho : N62_4.openingWord w0 = N62_4.openingWord w := by
    unfold N62_4.openingWord
    have h1 : ∀ s, (0 : ℝ) ∉ w.sites s := fun s h => by have := hw s 0 h; rw [abs_zero] at this; linarith
    rw [cum_w0, cum_w0, cum_none (h1 _), cum_none (h1 _)]
  obtain ⟨t, ht, σ, s0, sc, sm, smap, srun, ζ, e1, e2⟩ := hS _ _ _ _ _ _ m1 m2 ho (cq r) (ct r) (1/4) (by norm_num) (hq.diff.mono hb) (hq.inj.mono hb) hq.zero
    (fun z hz => hq.up z (hb hz.2) hz.1) (ct_diff.mono hb) (fun z hz => (cq_deriv (hb hz) hr).symm)
    (fun x hx => ⟨hq.real x (hx.trans (by norm_num)), ct_real (hx.trans (by norm_num))⟩) (fun s y hy _ => sites_w0 hy) (fun s y hy u hu e => by
      exfalso
      have h1 := (Complex.abs_re_le_norm (cq r u)).trans_lt (cq_norm hr (by rw [Complex.norm_real]; exact hu.trans (by norm_num)))
      have h2 := hw s y hy
      rw [e] at h2; linarith) hg
    (1/8) ⟨by norm_num, by norm_num⟩
  have ht0 : (0 : ℝ) ≤ t := ht.1.le
  have hc : c < σ t := by
    by_contra hn
    obtain ⟨z, -, z2, z3, z4⟩ := srun t ⟨ht0, le_rfl⟩
    obtain ⟨w, w1, w2⟩ := hs (σ t) ⟨(smap ⟨ht0, le_rfl⟩).1, not_lt.1 hn⟩
    have q1 : cq r z = w := OnePoint.coe_injective (z4.symm.trans w1)
    have q2 : z = ζ := OnePoint.coe_injective (z3.symm.trans e1)
    have q3 := cq_low hr (z := z) (z2.trans (by norm_num))
    rw [q1] at q3; rw [← q2] at e2
    nlinarith
  obtain ⟨χ, x1, x2, x3⟩ := inv_mono ht0 sc sm
  rw [s0] at x1 x2 x3
  have sub : Icc 0 c ⊆ Icc 0 (σ t) := Icc_subset_Icc le_rfl hc.le
  refine ⟨χ, x1.mono sub, x2.mono sub, fun u hu => ⟨(x3 u (sub hu)).1.1, (x3 u (sub hu)).1.2.trans_lt ht.2⟩, fun u hu => ?_⟩
  obtain ⟨z, z1, z2, z3, z4⟩ := srun _ (x3 u (sub hu)).1
  rw [(x3 u (sub hu)).2, cq_mu z1 (z2.trans (by norm_num))] at z4
  exact ⟨z, z1, z2, z3, z4⟩

variable {C S : Set Sample} {k θ : ℝ} {W : Window} {g : Fld W} {A : Curve} {t : ℝ} {v : Word} {X : Stage} {h : HField} {φ : ℂ → ℂ} {a : ℂ → ℝ} {s₀ ρ ε : ℝ} {κ : ℝ → ℝ}

/-- **The partner of a ride.** `P r G` is what is known of a partner `G` with the walk `Y G` and the field `F G`. -/
theorem tip_go (hR : Rigid k S) (hCS : C ⊆ S) {Y : HField → Curve} {F : HField → HField} {E : Set HField}
    (hC : ∀ r₀ > 0, ∃ r ∈ Ioc 0 r₀, ∀ q ∈ C, (∀ s, ∀ y ∈ q.1.sites s, r₀ ≤ |y|) → ∃ G ∈ E, (w0, (Y G, F G)) ∈ S ∧
      restrictField (hCap (1/4)) (F G) = coordField (hCap (1/4)) (cq r) (fun z => (ct r z).im) (chi k) q.2.2)
    (r : Ride C k θ g A t v X h φ a s₀ ρ ε κ) {δ : ℝ} (hδ : 0 < δ) (hδρ : δ ≤ ρ) :
    ∃ r₁ > 0, ∃ s : ℝ≥0, 0 < s ∧ (s : ℝ≥0∞) < X.life ∧ (∀ z ∈ Hbar, ‖z‖ ≤ r₁ → zipMap X s z ∈ ball (X.η s₀.toNNReal) δ) ∧ ∃ G ∈ E,
      restrictField (hCap (1/4)) (F G) = coordField (hCap (1/4)) (cq r₁) (fun z => (ct r₁ z).im) (chi k) (X.active k h s) ∧
      ∃ l ∈ Ioo (0 : ℝ) t, ∃ m ∈ Ioo t 1, ∃ ψ : ℝ → ℝ, ContinuousOn ψ (Icc l m) ∧ StrictMonoOn ψ (Icc l m) ∧ MapsTo ψ (Icc l m) (Ioo 0 1) ∧
        ∀ o ∈ Icc l m, ∃ z ∈ H, ‖z‖ < 1/4 ∧ (Y G).run (ψ o) = pt z ∧ A.run o = pt (φ (zipMap X s (r₁ * mu z))) := by
  have hε := r.eps
  have hlow := r.low
  have h00 : 0 < s₀ := hε.trans hlow
  have hlife : ENNReal.ofReal s₀ < X.life := (ENNReal.ofReal_le_ofReal (by linarith)).trans_lt r.high
  have hup : ∀ q ∈ Icc (s₀ - ε) (s₀ + ε), tr X q ∈ H := fun q hq => r.up (r.run q hq).1
  -- the uniform half disc
  obtain ⟨s', hs', R', -⟩ := exists_ae r.good (c := s₀ - ε) (d := s₀) (by linarith) le_rfl (by linarith)
  have h0s' : 0 < s' := by linarith [hs'.1]
  have hc' : ((s'.toNNReal : ℝ≥0) : ℝ) = s' := Real.coe_toNNReal s' h0s'.le
  obtain ⟨r₀, hr₀, d₁, hd₁, hz⟩ := zip_near r.reg R' (s₁ := s₀) (by rw [hc']; exact hs'.2) hlife (fun q hq => hup q (by rw [hc'] at hq; constructor <;> linarith [hq.1, hq.2, hs'.1])) hδ
  obtain ⟨r₁, hr₁, hG⟩ := hC (r₀ / 2) (half_pos hr₀)
  have r10 := hr₁.1
  obtain ⟨d₂, hd₂, hsm⟩ := rest_small r.reg hlife (show 0 < r₁ / 16 by positivity)
  obtain ⟨s, hs, R, hsC⟩ := exists_ae r.good (c := max (s₀ - ε) (max (s₀ - d₁) (s₀ - d₂))) (d := s₀) (max_lt (by linarith) (max_lt (by linarith) (by linarith))) (le_max_left _ _) (by linarith)
  have b0 : s₀ - ε < s := (le_max_left _ _).trans_lt hs.1
  have b1 : s₀ - d₁ < s := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hs.1
  have b2 : s₀ - d₂ < s := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hs.1
  have h0s : 0 < s := by linarith
  have hcs : ((s.toNNReal : ℝ≥0) : ℝ) = s := Real.coe_toNNReal s h0s.le
  have hzs := hz s ⟨b1, hs.2⟩
  set Z := later X v s.toNNReal with hZ
  have hsites : ∀ e, ∀ y ∈ (X.reword v s.toNNReal).sites e, r₀ ≤ |y| := fun e y hy => by
    by_contra hn
    have h1 := mark_real r.reg R.pos R.lt hy
    have h2 : 0 < (zipMap X s.toNNReal y).im := r.up (ball_subset_ball hδρ (hzs y (N59_1Fin.real_mem y) (by rw [Complex.norm_real, Real.norm_eq_abs]; exact not_le.1 hn)))
    exact h2.ne' h1
  obtain ⟨G, hGE, m1, hf⟩ := hG _ hsC fun e y hy => by linarith [hsites e y hy]
  have m2 := hCS hsC
  rw [N4_6Lifted.liftedFuture_eq R.ga R.gb R.Wa R.Wb R.a0 R.b0 R.pos R.lt R.life R.shift] at m2
  -- the clock of the rest
  obtain ⟨τ, D, hτ⟩ := rst_clock r.reg R
  set T := (s₀ - s).toNNReal with hT
  have hcT : (T : ℝ) = s₀ - s := Real.coe_toNNReal _ (by linarith [hs.2])
  have hT0 : 0 < T := NNReal.coe_pos.1 (by rw [hcT]; linarith [hs.2])
  have hsum : ∀ u : ℝ≥0, s.toNNReal + u = (s + u).toNNReal := fun u => by rw [Real.toNNReal_add h0s.le u.coe_nonneg, Real.toNNReal_coe]
  have hTl : (T : ℝ≥0∞) < Z.life := by
    rw [R.life]; refine lt_tsub_iff_right.2 ?_
    rw [add_comm, ← ENNReal.coe_add, hsum, hcT, add_sub_cancel]; exact hlife
  obtain ⟨u₀, hu₀, eT⟩ := D.surj T hTl
  have u00 : 0 < u₀ := lt_of_le_of_ne hu₀.1 fun e => by rw [← e, D.zero] at eT; exact hT0.ne eT
  have hsmall : ∀ u : ℝ≥0, s + u ≤ s₀ → ‖Z.η u‖ < r₁ / 16 := hsm s ⟨b2, hs.2⟩ h0s Z R fun q hq => hup q ⟨by linarith [hq.1], by linarith [hq.2]⟩
  have hηc : Continuous Z.η := N2_5.continuous_eta_of_generated R.gb
  have τc : ContinuousAt τ u₀ := (D.cont u₀ hu₀).continuousAt (Ico_mem_nhds u00 hu₀.2)
  have ev : ∀ᶠ u in 𝓝 u₀, ‖Z.η (τ u)‖ < r₁ / 16 ∧ (τ u : ℝ) < s₀ + ε - s := by
    refine ((hηc.continuousAt.comp τc).norm.eventually (gt_mem_nhds ?_)).and ((NNReal.continuous_coe.continuousAt.comp τc).eventually (gt_mem_nhds ?_))
    · show ‖Z.η (τ u₀)‖ < _
      rw [eT]; exact hsmall T (by rw [hcT]; linarith)
    · show (τ u₀ : ℝ) < _
      rw [eT, hcT]; linarith
  obtain ⟨c, hc0, hc1, hcI⟩ : ∃ c, u₀ < c ∧ c < 1 ∧ ∀ u ∈ Icc u₀ c, ‖Z.η (τ u)‖ < r₁ / 16 ∧ (τ u : ℝ) < s₀ + ε - s := by
    obtain ⟨η, hη, h1⟩ := Metric.eventually_nhds_iff_ball.1 ev
    refine ⟨min (u₀ + η / 2) ((u₀ + 1) / 2), lt_min (by linarith) (by linarith [hu₀.2]), (min_le_right _ _).trans_lt (by linarith [hu₀.2]), fun u hu => h1 u ?_⟩
    rw [Real.ball_eq_Ioo]; constructor <;> linarith [hu.1, hu.2, min_le_left (u₀ + η / 2) ((u₀ + 1) / 2)]
  have c0 : 0 < c := u00.trans hc0
  have sub : Icc 0 c ⊆ Ico (0 : ℝ) 1 := fun u hu => ⟨hu.1, hu.2.trans_lt hc1⟩
  have hall : ∀ u ∈ Icc 0 c, ‖Z.η (τ u)‖ < r₁ / 16 ∧ (τ u : ℝ) < s₀ + ε - s := fun u hu => by
    rcases le_total u₀ u with h1 | h1
    · exact hcI u ⟨h1, hu.2⟩
    · have h2 : (τ u : ℝ) ≤ s₀ - s := by rw [← hcT, ← eT]; exact NNReal.coe_le_coe.2 (D.mono.monotoneOn (sub hu) hu₀ h1)
      exact ⟨hsmall _ (by linarith), by linarith⟩
  obtain ⟨χ, x1, x2, x3, x4⟩ := lead_near hR r10 (fun e y hy => by linarith [hr₁.2, hsites e y hy]) m1 m2 hf fun u hu => ⟨_, hτ u (sub hu), (hall u hu).1⟩
  -- the clock of the curve
  set σ : ℝ → ℝ := fun u => κ (s + τ u) with hσ
  have m3 : MapsTo (fun u => s + (τ u : ℝ)) (Icc 0 c) (Icc (s₀ - ε) (s₀ + ε)) := fun u hu => ⟨by linarith [(τ u).coe_nonneg], by linarith [(hall u hu).2]⟩
  have σc : ContinuousOn σ (Icc 0 c) := r.cont.comp (continuousOn_const.add (NNReal.continuous_coe.comp_continuousOn (D.cont.mono sub))) m3
  have σm : StrictMonoOn σ (Icc 0 c) := fun u hu u' hu' huu => r.mono (m3 hu) (m3 hu') (by
    have := NNReal.coe_lt_coe.2 (D.mono (sub hu) (sub hu') huu); show s + _ < s + _; linarith)
  obtain ⟨ω, w1, w2, w3⟩ := inv_mono c0.le σc σm
  have hu0 : u₀ ∈ Icc 0 c := ⟨u00.le, hc0.le⟩
  have hσ0 : σ u₀ = t := by show κ (s + τ u₀) = t; rw [eT, hcT, add_sub_cancel, r.at_]
  have mb : u₀ / 2 ∈ Icc 0 c := ⟨by linarith, by linarith⟩
  have mc : c ∈ Icc 0 c := ⟨c0.le, le_rfl⟩
  have m0 : (0 : ℝ) ∈ Icc 0 c := ⟨le_rfl, c0.le⟩
  have hsub : Icc (σ (u₀ / 2)) (σ c) ⊆ Icc (σ 0) (σ c) := Icc_subset_Icc (σm.monotoneOn m0 mb mb.1) le_rfl
  refine ⟨r₁, r10, s.toNNReal, R.pos, R.lt, fun z hz h1 => hzs z hz (by linarith [hr₁.2]), G, hGE, hf, σ (u₀ / 2), ⟨(r.mem (m3 mb)).1, by rw [← hσ0]; exact σm mb hu0 (by linarith)⟩, σ c,
    ⟨by rw [← hσ0]; exact σm hu0 mc hc0, (r.mem (m3 mc)).2⟩, fun o => χ (ω o), x1.comp (w1.mono hsub) fun o ho => (w3 o (hsub ho)).1,
    fun o ho o' ho' hoo => x2 (w3 o (hsub ho)).1 (w3 o' (hsub ho')).1 (w2 (hsub ho) (hsub ho') hoo), fun o ho => ?_, fun o ho => ?_⟩
  · obtain ⟨h1, h2⟩ := w3 o (hsub ho)
    refine ⟨?_, (x3 h1).2⟩
    have h3 : 0 < ω o := by
      by_contra hn
      have h4 : ω o = 0 := le_antisymm (not_lt.1 hn) h1.1
      have h5 := σm m0 mb (by linarith)
      rw [← h4, h2] at h5; exact absurd ho.1 (not_le.2 h5)
    exact (x3 m0).1.trans_lt (x2 m0 h1 h3)
  · obtain ⟨h1, h2⟩ := w3 o (hsub ho)
    obtain ⟨z, z1, z2, z3, z4⟩ := x4 _ h1
    set u := ω o with hu
    have h3 : 0 < u := by
      by_contra hn
      have h4 : u = 0 := le_antisymm (not_lt.1 hn) h1.1
      have h5 := σm m0 mb (by linarith)
      rw [← h4, h2] at h5; exact absurd ho.1 (not_le.2 h5)
    have h4 : 0 < τ u := by rw [← D.zero]; exact D.mono ⟨le_rfl, zero_lt_one⟩ (sub h1) h3
    have h5 : Z.η (τ u) = r₁ * mu z := OnePoint.coe_injective ((hτ u (sub h1)).symm.trans z4)
    have h6 : ((s.toNNReal + τ u : ℝ≥0) : ℝ≥0∞) < X.life := by
      rw [hsum]; exact (ENNReal.ofReal_le_ofReal (m3 h1).2).trans_lt r.high
    obtain ⟨h7, h8⟩ := R.future h4 h6 (by rw [hsum]; exact hup _ (m3 h1))
    have hzH : z ∈ H := by
      refine lt_of_le_of_ne z1 fun e => ?_
      have e4 : z = (z.re : ℝ) := Complex.ext (by simp) (by simp [← e])
      have e5 : (mu z).im = 0 := by
        rw [e4]; exact (mu_real ((Complex.abs_re_le_norm z).trans_lt (z2.trans (by norm_num)))).1
      have e6 : 0 < (Z.η (τ u)).im := h7
      rw [h5, Complex.im_ofReal_mul, e5, mul_zero] at e6; exact lt_irrefl _ e6
    refine ⟨z, hzH, z2, z3, ?_⟩
    rw [← h2, ← h5, zip_eq r.reg R.lt.le h7]
    show A.run (κ (s + τ u)) = _
    rw [(r.run _ (m3 h1)).2]
    have h9 : X.unzip s.toNNReal (Z.η (τ u)) = X.η (s + τ u).toNNReal := by rw [← hsum]; exact h8
    rw [h9]

end IGBlueprint.Lib.N72_8Fin.Slr

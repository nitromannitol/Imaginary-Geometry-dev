import IGBlueprint.Lib.N53_1FinWUnb

/-!
# Node 53.1, landing of the arms: the flow paths of almost every field

`ae_rcv`: a flow path of almost every conic field obeys the rules `Rcv`. `ae_unb`: it leaves every compact set of the logarithmic plane.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
  IGBlueprint.Lib.N29_12Fin IGBlueprint.Lib.N29_13Fin
open IGBlueprint.Lib.N28_2FinPer (outer)
open IGBlueprint.Lib.N31_2Fin (dy Sub Exit)

variable {p : Seed} {hk : flowing p.q} {hG : PlaneGraph (sd p.q)} {F : WPField (sd p.q).r → PlaneRay}
  {Φ : WPField p.r → PlaneRay} {S : ℝ → PlaneField → Ray}

/-- **The rules hold.** -/
theorem ae_rcv (hk : flowing p.q) (hG : PlaneGraph (sd p.q)) (φ : ℝ) (w : ℂ) (hp : p.good)
    (hF : PlaneVersion (sd p.q) F) (hS : ∀ α, Smp p Φ α (S α)) :
    ∀ᵐ H ∂plaw p, ∀ (u₀ : ℂ) (z : ℝ → ℂ), Run hk hG F φ w H u₀ z → Rcv z := by
  filter_upwards [ae_fam frozen27_5 hp hk hG hS φ,
    ae_lift hk hp (fits_conic hp) (ae_gd frozen27_3 frozen27_5 N28_2Proof.n28_2 hk hG hF φ w)] with H h1 h2 u₀ z hz
  refine ⟨hz.cont, fun s => (hz.fl s).locArc, fun x hx => ?_, fun s t hst => (hz.fl s).cr (hz.fl t) hst, fun a b hab he hi hout => ?_,
    fun a b hab he hi hy => no_merge h1 h2 hz.cont hz.fl hab he hi hy⟩
  · exact hz.nolim _ (Complex.exp_ne_zero x) ((Complex.continuous_exp.tendsto x).comp hx)
  · exact no_loop h1 h2 hz.cont hz.fl hab he hi hout

/-- A last arc of the path in another last arc gives a common incoming arc. -/
theorem sub_co {z : ℝ → ℂ} (hz : Continuous z) (hla : ∀ s, LocArc z s) {q q' : ℝ} (h : Sub z q z q') :
    z q = z q' ∧ Co (neg z) (neg z) (-q) (-q') := by
  have he : z q = z q' := by
    by_contra hne
    obtain ⟨ε, hε, h1⟩ := Metric.isOpen_iff.1 isOpen_compl_singleton (z q') (show z q' ∈ ({z q}ᶜ : Set ℂ) from fun h => hne h.symm)
    obtain ⟨δ, hδ, h2⟩ := Metric.continuousAt_iff.1 (hz.continuousAt (x := q')) ε hε
    obtain ⟨a, ha, h3⟩ := h (q' - δ / 2) (by linarith)
    obtain ⟨r, hr, h4⟩ := h3 ⟨q, ⟨ha.le, le_rfl⟩, rfl⟩
    exact h1 (h2 (x := r) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2])) h4
  refine ⟨he, ?_⟩
  obtain ⟨d, hd, -, hi⟩ := hla q
  obtain ⟨d', hd', -, hi'⟩ := hla q'
  obtain ⟨a, ha, h3⟩ := h (q' - d') (by linarith)
  have hm : max a (q - d) < q := max_lt ha (by linarith)
  have m1 : q ∈ Icc (max a (q - d)) q := ⟨hm.le, le_rfl⟩
  obtain ⟨σ, h4, h5⟩ := arc_in hm hz.continuousOn (hi.mono (Icc_subset_Icc (le_max_right _ _) (by linarith))) hz.continuousOn
    (hi'.mono (Icc_subset_Icc (le_refl (q' - d')) (by linarith : q' ≤ q' + d')))
    ((image_mono (Icc_subset_Icc (le_max_left _ _) le_rfl)).trans h3)
  have hends : ∀ r ∈ Icc (max a (q - d)) q, z (σ r) = z r → r = q → σ r = q' := fun r hr h6 h7 => by
    refine hi' ⟨(h4 hr).1, by linarith [(h4 hr).2]⟩ ⟨by linarith, by linarith⟩ ?_
    rw [h6, h7]; exact he
  rcases h5 with h5 | h5
  · have h6 : σ q = q' := hends q m1 (h5.pos q m1) rfl
    exact ⟨-(max a (q - d)), by linarith, _, by simp [h6], fol_neg h5⟩
  · exfalso
    have h7 : z (σ q) = z q := by
      have : z (- -σ q) = z q := h5.pos q m1
      rwa [neg_neg] at this
    have h6 : σ q = q' := hends q m1 h7 rfl
    have m0 : max a (q - d) ∈ Icc (max a (q - d)) q := ⟨le_rfl, hm.le⟩
    have h8 : -σ (max a (q - d)) < -σ q := h5.mono m0 m1 hm
    linarith [(h4 m0).2]

/-- **Every flow path is unbounded.** -/
theorem ae_unb (hk : flowing p.q) (hG : PlaneGraph (sd p.q)) (φ : ℝ) (w : ℂ) (hp : p.good)
    (hF : PlaneVersion (sd p.q) F) (hS : ∀ α, Smp p Φ α (S α)) :
    ∀ᵐ H ∂plaw p, ∀ (u₀ : ℂ) (z : ℝ → ℂ), Run hk hG F φ w H u₀ z → ∀ (τ : ℝ) (K : Set ℂ), IsCompact K → ∃ t ≥ τ, z t ∉ K := by
  filter_upwards [ae_rcv hk hG φ w hp hF hS, ae_lift hk hp (fits_conic hp)
      (ae_gn N27_1Final.n27_1 frozen27_3 frozen27_5 N28_2Proof.n28_2 hk hG hF φ w)] with H hR hH u₀ z hz τ K hK
  have R := hR u₀ z hz
  by_contra hcon
  push Not at hcon
  obtain ⟨c, -, hc⟩ := hK (f := map z atTop) (le_principal_iff.2 (eventually_atTop.2 ⟨τ, hcon⟩))
  obtain ⟨L, s, hL, hs, hsL, hoc, hcs⟩ := exists_lab c
  obtain ⟨g, hg, hf⟩ := hH L hL
  obtain ⟨J, hJf, hJs, hJ⟩ := hg.nets (ratC L.q) s hs
  have hnear : ∀ᶠ x in 𝓝 c, On L x ∧ Complex.exp x ∈ ball (ratC L.q) s :=
    (on_nhds hL hoc).and (Complex.continuous_exp.continuousAt (isOpen_ball.mem_nhds hcs))
  have hfreq : ∃ᶠ t in atTop, On L (z t) ∧ ex z t ∈ ball (ratC L.q) s := mapClusterPt_iff_frequently.1 hc _ hnear
  have hE : ∀ i, ∃ e, i ∈ J → Exit (ln F φ i g) (ball (ratC L.q) (3 * s)) e := fun i => by
    by_cases hi : i ∈ J
    · obtain ⟨e, he⟩ := exists_exit (hg.ridge i (hJs hi).1) (ball_subset_ball (show 2 * s ≤ 3 * s by linarith) (hJs hi).2)
      exact ⟨e, fun _ => he⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose E hE using hE
  let P : ℝ → ℂ → Prop := fun N i => ∃ q > N, Sub z q (fun r => L.sh.log (ln F φ i g r)) (E i) ∧
      Sub (fun r => L.sh.log (ln F φ i g r)) (E i) z q
  have hP : ∀ N, ∃ i ∈ J, P N i := fun N => by
    obtain ⟨t, ht, h1, h2⟩ := frequently_atTop.1 hfreq N
    obtain ⟨i, hi, q, hq, h3⟩ := pass hz hL hg hf hs hsL hJ hE h1 h2
    exact ⟨i, hi, q, lt_of_le_of_lt ht hq, h3⟩
  obtain ⟨i, -, hi⟩ : ∃ i ∈ J, ∀ N, P N i := by
    by_contra hno
    push Not at hno
    choose! N hN using hno
    obtain ⟨M, hM⟩ := (hJf.image N).bddAbove
    obtain ⟨i, hi, q, h1, h2⟩ := hP M
    exact hN i hi ⟨q, (hM (mem_image_of_mem N hi)).trans_lt h1, h2⟩
  obtain ⟨q, hq, h0, h1⟩ := hi τ
  obtain ⟨q', hq', h2, h3⟩ := hi q
  obtain ⟨he, hco⟩ := sub_co R.cont R.larc (h0.trans h3)
  exact R.no_rec hq' he (Co.exp (x := neg z) (y := neg z) hco)

end IGBlueprint.Lib.N53_1Fin

import IGBlueprint.Lib.N66_1FinRCov
import IGBlueprint.Lib.N66_1FinRFrsB
import IGBlueprint.Lib.N59_2FinIncoming
import IGBlueprint.Lib.N62_8FinDetLft
import IGBlueprint.Lib.N57_2FinCev

/-!
# Node 66.1, `ReadStep`: a bank of the cover rides on a passage of the outward plane

`carries_ex`: two passages which are images of each other have the same secants up to one number of turns. `ride_cbk`: if the image of the
passage `p` of the cover follows near a time a passage with heights and side charts, then `p` has heights in the cover, for one number of turns, and
side charts, at all near times.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N66_1Fin

open IGBlueprint IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N62_8Fin
open IGBlueprint.Lib.N28_2Fin (IsPath Fol)
open IGBlueprint.Lib.N28_4Fin (Germ)

variable {k : ℝ} {u : ℂ} {h : HField} {p : Passage} {t : ℝ}

/-- **The turn of a conformal map near a point.** -/
theorem pair_ball {f : ℂ → ℂ} {z₀ : ℂ} {r : ℝ} (hr : 0 < r) (hd : DifferentiableOn ℂ f (ball z₀ r)) (hi : InjOn f (ball z₀ r)) :
    ∃ L a, PairLift (ball z₀ (r / 2)) f L ∧ Lift (ball z₀ (r / 2)) f a ∧ ∀ z ∈ ball z₀ (r / 2), Tendsto (L z) (𝓝[≠] z) (𝓝 (a z)) := by
  have hs : closure (ball z₀ (r / 2)) ⊆ ball z₀ r := closure_ball_subset_closedBall.trans (closedBall_subset_ball (by linarith))
  obtain ⟨L, hL⟩ := N27_2.lift_convex isOpen_ball (convex_ball _ _) (mem_ball_self (half_pos hr)) (hd.continuousOn.mono hs) (hi.mono hs)
    (hd.mono (subset_closure.trans hs))
  have hL' := pairLift_mono hL subset_closure
  obtain ⟨a, h1, h2⟩ := N27_6Fin.diag_lift isOpen_ball (hd.mono (subset_closure.trans hs)) (hi.mono (subset_closure.trans hs)) hL'
  exact ⟨L, a, hL', h1, h2⟩

/-- The same with a given derivative lift. -/
theorem pair_ball' {f : ℂ → ℂ} {b : ℂ → ℝ} {z₀ : ℂ} {r : ℝ} (hr : 0 < r) (hd : DifferentiableOn ℂ f (ball z₀ r)) (hi : InjOn f (ball z₀ r))
    (hb : Lift (ball z₀ r) f b) : ∃ L, PairLift (ball z₀ (r / 2)) f L ∧ ∀ z ∈ ball z₀ (r / 2), Tendsto (L z) (𝓝[≠] z) (𝓝 (b z)) := by
  obtain ⟨L, a, h1, h2, h3⟩ := pair_ball hr hd hi
  have hs : ball z₀ (r / 2) ⊆ ball z₀ r := ball_subset_ball (by linarith)
  obtain ⟨j, hj⟩ := N29_7Fin.arg_const (convex_ball z₀ (r / 2)).isPreconnected h2.1 (hb.1.mono hs) h2.2 fun z hz => hb.2 z (hs hz)
  refine ⟨_, N29_7Fin.pairLift_sub h1 j, fun z hz => ?_⟩
  have := (h3 z hz).sub_const ((j : ℝ) * (2 * π))
  rwa [show a z - j * (2 * π) = b z by rw [hj z hz]; ring] at this

/-- **Two passages which are images of each other.** -/
theorem carries_ex {V : Set ℂ} {ψ : ℂ → ℂ} {T : ℂ → ℂ → ℝ} (hT : PairLift V ψ T) {a p : Passage} {I J : Set ℝ} (hI : Convex ℝ I) (ia : I ⊆ a.I)
    {κ : ℝ → ℝ} (ip : MapsTo κ I p.I) (iJ : MapsTo κ I J) (hm : StrictMonoOn κ I) (hc : ContinuousOn κ I)
    (hp : ∀ r ∈ I, p.pos (κ r) ∈ V ∧ ψ (p.pos (κ r)) = a.pos r) (pc : ContinuousOn p.pos J) (pi : InjOn p.pos J) (sa : liftedSecants I a.pos a.arg)
    (sp : liftedSecants J p.pos p.arg) :
    ∃ n : ℤ, Carries k 0 V ψ T a (reoff p (a.offset + n * (2 * π * chi k))) I κ := by
  have hS : IsPreconnected (secantDomain I) := (N28_2Fin.convex_secant hI).isPreconnected
  have hm' : ∀ q ∈ secantDomain I, (κ q.1, κ q.2) ∈ secantDomain J := fun q hq => ⟨iJ hq.1, iJ hq.2.1, hm hq.1 hq.2.1 hq.2.2⟩
  have hne : ∀ q ∈ secantDomain I, p.pos (κ q.1) ≠ p.pos (κ q.2) := fun q hq e => (hm hq.1 hq.2.1 hq.2.2).ne (pi (iJ hq.1) (iJ hq.2.1) e)
  have c1 : ContinuousOn (fun q : ℝ × ℝ => κ q.1) (secantDomain I) := hc.comp continuousOn_fst fun q hq => hq.1
  have c2 : ContinuousOn (fun q : ℝ × ℝ => κ q.2) (secantDomain I) := hc.comp continuousOn_snd fun q hq => hq.2.1
  have key : ∀ q ∈ secantDomain I, ArgOf (p.arg (κ q.1) (κ q.2) + T (p.pos (κ q.1)) (p.pos (κ q.2))) (a.pos q.2 - a.pos q.1) := fun q hq => by
    have h1 := sp.2 _ (hm' q hq)
    have h2 := (hT.2 _ (hp _ hq.1).1 _ (hp _ hq.2.1).1 (hne q hq)).1
    rw [(hp _ hq.1).2, (hp _ hq.2.1).2] at h2
    have h3 := argOf_mul h1 h2
    rwa [mul_div_cancel₀ _ (sub_ne_zero.2 (hne q hq).symm)] at h3
  obtain ⟨n, hn⟩ := N29_7Fin.arg_const (x := fun q : ℝ × ℝ => p.arg (κ q.1) (κ q.2) + T (p.pos (κ q.1)) (p.pos (κ q.2)))
    (y := fun q : ℝ × ℝ => a.arg q.1 q.2) (z := fun q : ℝ × ℝ => a.pos q.2 - a.pos q.1) hS
    ((sp.1.comp (f := fun q : ℝ × ℝ => (κ q.1, κ q.2)) (c1.prodMk c2) hm').add
      (hT.1.comp (f := fun q : ℝ × ℝ => (p.pos (κ q.1), p.pos (κ q.2))) ((pc.comp c1 fun q hq => iJ hq.1).prodMk (pc.comp c2 fun q hq => iJ hq.2.1))
        fun q hq => ⟨(hp _ hq.1).1, (hp _ hq.2.1).1, hne q hq⟩)) sa.1 key fun q hq => sa.2 q hq
  refine ⟨-n, ia, ip, hm, hc, hp, fun r hr w hw hrw => ?_⟩
  have h1 := hn (r, w) ⟨hr, hw, hrw⟩
  show a.offset + 0 + chi k * a.arg r w = a.offset + ((-n : ℤ) : ℝ) * (2 * π * chi k) + chi k * (p.arg (κ r) (κ w) + T (p.pos (κ r)) (p.pos (κ w)))
  dsimp only at h1
  rw [h1]; push_cast; ring

theorem Sided.reoff {O : Set ℂ} {a : Passage} {s : ℝ} (o : ℝ) (hs : Sided O a s) : Sided O (reoff a o) s := by
  obtain ⟨σ, r, Φ, L, α, ρ, S, hΦ⟩ := hs
  exact ⟨σ, r, Φ, L, α, ρ, reoff_chart S o, hΦ⟩

/-- The cover is conformal near each point of the half-plane. -/
theorem cov_ball (hu : u ∈ H) {z₀ : ℂ} (hz : z₀ ∈ H) : ∃ r > 0, ball z₀ r ⊆ H ∧ InjOn (cov u) (ball z₀ r) ∧ DifferentiableOn ℂ (cov u) (ball z₀ r) ∧
    Lift (ball z₀ r) (cov u) coverArgument ∧ MapsTo (cov u) (ball z₀ r) H := by
  have hL := N59_2Fin.lift_cover hu
  have hdH : DifferentiableOn ℂ (cov u) H := fun z hz => by
    refine DifferentiableAt.differentiableWithinAt ?_
    by_contra hn
    exact (hL.2 z hz).1 (deriv_zero_of_not_differentiableAt hn)
  have hz0 : z₀ ≠ 0 := by rintro rfl; exact lt_irrefl (0 : ℝ) hz
  obtain ⟨O, hO, hi⟩ := N59_2Fin.loc_inj hu (show pt z₀ ≠ pt 0 from fun e => hz0 (OnePoint.coe_injective e))
  have h1 : (fun z : ℂ => pt z) ⁻¹' O ∩ H ∈ 𝓝 z₀ := inter_mem (OnePoint.continuous_coe.continuousAt hO) ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz)
  obtain ⟨r, hr, h2⟩ := Metric.mem_nhds_iff.1 h1
  have hs : ball z₀ r ⊆ H := fun z hz => (h2 hz).2
  have hpt : ∀ z ∈ H, coverOut u (pt z) = pt (cov u z) ∧ cov u z ∈ H := fun z hz => by
    obtain ⟨w, hw, e⟩ := N57_2Fin.out_half hu (show pt z ∈ half from ⟨z, hz, rfl⟩)
    have : cov u z = w := by show value (coverOut u (pt z)) = w; rw [← e]; rfl
    rw [this]; exact ⟨e.symm, hw⟩
  refine ⟨r, hr, hs, fun z hz w hw e => ?_, hdH.mono hs, ⟨hL.1.mono hs, fun z hz => hL.2 z (hs hz)⟩, fun z hz => (hpt z (hs hz)).2⟩
  refine OnePoint.coe_injective (hi (h2 hz).1 (h2 hw).1 ?_)
  show coverOut u (pt z) = coverOut u (pt w)
  rw [(hpt z (hs hz)).1, (hpt w (hs hw)).1, e]

/-- **A bank on a ride.** -/
theorem ride_cbk (hu : u ∈ H) (hp : IsPath p) (ht : t ∈ p.I) (htH : p.pos t ∈ H) {l : Passage} (hl : IsPath l) {τ : ℝ} (hτ : τ ∈ l.I)
    (G : Germ (fun r => cov u (p.pos r)) l.pos t τ) (S : Seat k h l τ) :
    ∃ n : ℤ, ∀ᶠ r in 𝓝 t, Cbk k u h (reoff p (l.offset + n * (2 * π * chi k))) r ∧ Sided H p r := by
  obtain ⟨R, hR, bH, bi, bd, bL, bm⟩ := cov_ball hu htH
  obtain ⟨T, hT, hTd⟩ := pair_ball' hR bd bi bL
  set V := ball (p.pos t) (R / 2) with hV
  have hVB : V ⊆ ball (p.pos t) R := ball_subset_ball (by linarith)
  obtain ⟨ε, hε, σ, hσt, F⟩ := G
  obtain ⟨d, hd, d1, d2, d3, d4⟩ := hp.arc t ht
  obtain ⟨d', hd', e1, e2, e3, e4⟩ := hl.arc τ hτ
  have htε : t ∈ Icc (t - ε) (t + ε) := ⟨by linarith, by linarith⟩
  have hσc : ContinuousAt σ t := F.cont.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  have hpc : ContinuousAt p.pos t := d2.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  -- a small interval of times
  have h0 : ∀ᶠ r in 𝓝 t, (p.pos r ∈ V ∧ r ∈ Icc (t - d) (t + d)) ∧ r ∈ Icc (t - ε) (t + ε) ∧ σ r ∈ Icc (τ - d') (τ + d') ∧ Banked k h l (σ r) ∧
      Sided H l (σ r) := by
    have h1 : ∀ᶠ r in 𝓝 t, Banked k h l (σ r) ∧ Sided H l (σ r) := hσc.eventually (by rw [hσt]; exact S)
    have h2 : ∀ᶠ r in 𝓝 t, σ r ∈ Icc (τ - d') (τ + d') := hσc.eventually (by rw [hσt]; exact Icc_mem_nhds (by linarith) (by linarith))
    filter_upwards [h1, h2, hpc.eventually (ball_mem_nhds _ (half_pos hR)), Icc_mem_nhds (show t - d < t by linarith) (show t < t + d by linarith),
      Icc_mem_nhds (show t - ε < t by linarith) (show t < t + ε by linarith)] with r a1 a2 a3 a4 a5 using ⟨⟨a3, a4⟩, a5, a2, a1.1, a1.2⟩
  obtain ⟨η, hη, hη'⟩ := Metric.eventually_nhds_iff.1 h0
  set J := Icc (t - η / 2) (t + η / 2) with hJ
  have hJ' : ∀ r ∈ J, (p.pos r ∈ V ∧ r ∈ Icc (t - d) (t + d)) ∧ r ∈ Icc (t - ε) (t + ε) ∧ σ r ∈ Icc (τ - d') (τ + d') ∧ Banked k h l (σ r) ∧
      Sided H l (σ r) := fun r hr => hη' (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2])
  have hle : t - η / 2 ≤ t + η / 2 := by linarith
  have σc : ContinuousOn σ J := F.cont.mono fun r hr => (hJ' r hr).2.1
  have σm : StrictMonoOn σ J := F.mono.mono fun r hr => (hJ' r hr).2.1
  have hI : σ '' J = Icc (σ (t - η / 2)) (σ (t + η / 2)) := by
    refine Subset.antisymm ?_ (intermediate_value_Icc hle σc)
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨σm.monotoneOn (left_mem_Icc.2 hle) hx hx.1, σm.monotoneOn hx (right_mem_Icc.2 hle) hx.2⟩
  set κ := Function.invFunOn σ J with hκ
  have k1 : ∀ y ∈ σ '' J, κ y ∈ J ∧ σ (κ y) = y := fun y hy => ⟨Function.invFunOn_mem hy, Function.invFunOn_eq hy⟩
  have k2 : ∀ r ∈ J, κ (σ r) = r := fun r hr => σm.injOn (k1 _ ⟨r, hr, rfl⟩).1 hr (k1 _ ⟨r, hr, rfl⟩).2
  have k3 : StrictMonoOn κ (σ '' J) := fun y hy y' hy' h => (σm.lt_iff_lt (k1 y hy).1 (k1 y' hy').1).1 (by rwa [(k1 y hy).2, (k1 y' hy').2])
  have hpos : ∀ r ∈ J, cov u (p.pos r) = l.pos (σ r) := fun r hr => (F.pos r (hJ' r hr).2.1).symm
  have pV : ∀ y ∈ σ '' J, p.pos (κ y) ∈ V ∧ cov u (p.pos (κ y)) = l.pos y := fun y hy =>
    ⟨(hJ' _ (k1 y hy).1).1.1, by rw [hpos _ (k1 y hy).1, (k1 y hy).2]⟩
  have hl' : ∀ y ∈ σ '' J, y ∈ Icc (τ - d') (τ + d') := by rintro _ ⟨r, hr, rfl⟩; exact (hJ' r hr).2.2.1
  have mono_sec : ∀ {A B : Set ℝ} {f : ℝ → ℂ} {a : ℝ → ℝ → ℝ}, A ⊆ B → liftedSecants B f a → liftedSecants A f a := fun hAB hs =>
    ⟨hs.1.mono fun q hq => ⟨hAB hq.1, hAB hq.2.1, hq.2.2⟩, fun q hq => hs.2 q ⟨hAB hq.1, hAB hq.2.1, hq.2.2⟩⟩
  obtain ⟨n, C⟩ := carries_ex (k := k) (pairLift_mono hT subset_rfl) (hI ▸ convex_Icc _ _ : Convex ℝ (σ '' J)) (fun y hy => e1 (hl' y hy)) (κ := κ) (p := p)
    (J := Icc (t - d) (t + d)) (fun y hy => d1 (hJ' _ (k1 y hy).1).1.2) (fun y hy => (hJ' _ (k1 y hy).1).1.2) k3 (cont_inv isCompact_Icc σc σm.injOn) pV d2 d3
    (mono_sec hl' e4) d4
  refine ⟨n, ?_⟩
  filter_upwards [Ioo_mem_nhds (show t - η / 2 < t by linarith) (show t < t + η / 2 by linarith)] with r hr
  have hrJ : r ∈ J := Ioo_subset_Icc_self hr
  have hIr : σ '' J ∈ 𝓝 (σ r) := by
    rw [hI]; exact Icc_mem_nhds (σm (left_mem_Icc.2 hle) hrJ hr.1) (σm hrJ (right_mem_Icc.2 hle) hr.2)
  have e0 : coordField hWin id (fun _ => 0) (chi k) h = h := by rw [coord_id le_rfl]; exact N21_2.restrictField_self h
  refine ⟨cbk_of (F := id) (ϑ := fun _ => 0) isOpen_ball differentiableOn_id (injOn_id _) (mapsTo_id _) continuousOn_const (bd.mono hVB) (bi.mono hVB)
    (bm.mono_left hVB) hT hTd (bL.1.mono hVB) (fun _ _ => rfl) (fun _ _ => add_zero _) C hIr (k2 r hrJ) (by rw [e0]; exact (hJ' r hrJ).2.2.2.1), ?_⟩
  -- the side charts: the inverse of the cover
  have hrV := (hJ' r hrJ).1.1
  have hVo : IsOpen (cov u '' ball (p.pos t) R) := N24_3Fin.isOpen_image isOpen_ball bd bi
  obtain ⟨δ, hδ, hδV⟩ := Metric.isOpen_iff.1 hVo _ (mem_image_of_mem _ (hVB hrV))
  set g := Function.invFunOn (cov u) (ball (p.pos t) R) with hg
  have g1 : ∀ w ∈ cov u '' ball (p.pos t) R, g w ∈ ball (p.pos t) R ∧ cov u (g w) = w := fun w hw => ⟨Function.invFunOn_mem hw, Function.invFunOn_eq hw⟩
  have g2 : DifferentiableOn ℂ g (cov u '' ball (p.pos t) R) := N11_1FinGeo.inv_diff isOpen_ball bd bi
  have g3 : InjOn g (cov u '' ball (p.pos t) R) := fun w hw w' hw' e => by rw [← (g1 w hw).2, ← (g1 w' hw').2, e]
  obtain ⟨L, a, m1, -, m3⟩ := pair_ball hδ (g2.mono hδV) (g3.mono hδV)
  have hsub : ball (cov u (p.pos r)) (δ / 2) ⊆ cov u '' ball (p.pos t) R := (ball_subset_ball (by linarith)).trans hδV
  have hN : ∀ᶠ y in 𝓝 r, y ∈ J ∧ cov u (p.pos y) ∈ ball (cov u (p.pos r)) (δ / 2) := by
    have c1 : ContinuousAt p.pos r := by
      obtain ⟨dr, hdr, -, c, -⟩ := hp.arc r (d1 (hJ' r hrJ).1.2)
      exact c.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
    have c2 : ContinuousAt (cov u) (p.pos r) := (bd.differentiableAt (isOpen_ball.mem_nhds (hVB hrV))).continuousAt
    filter_upwards [Icc_mem_nhds hr.1 hr.2, (ContinuousAt.comp (g := cov u) c2 c1).eventually (ball_mem_nhds _ (half_pos hδ))] with y a1 a2 using ⟨a1, a2⟩
  have h4 : chi 4 = 0 := by
    unfold chi QuantumZipper.chiC
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  refine sided_carry (k := 4) (V := ball (cov u (p.pos r)) (δ / 2)) (f := g) (T := L) (β := a) (v := l) (c := l.offset - p.offset)
    (I := {y | y ∈ J ∧ cov u (p.pos y) ∈ ball (cov u (p.pos r)) (δ / 2)}) (t := σ) isOpen_ball (g2.mono hsub) (g3.mono hsub)
    (fun w hw => bH (g1 w (hsub hw)).1) m1 m3 ⟨fun y hy => d1 (hJ' y hy.1).1.2, fun y hy => e1 (hJ' y hy.1).2.2.1, σm.mono fun y hy => hy.1,
      σc.mono fun y hy => hy.1, fun y hy => ⟨by rw [← hpos y hy.1]; exact hy.2, ?_⟩, fun y hy w hw hyw => by rw [h4]; ring⟩ hN rfl (hJ' r hrJ).2.2.2.2
  rw [← hpos y hy.1]
  have hyB := hVB (hJ' y hy.1).1.1
  exact bi (g1 _ ⟨_, hyB, rfl⟩).1 hyB (g1 _ ⟨_, hyB, rfl⟩).2

end IGBlueprint.Lib.N66_1Fin

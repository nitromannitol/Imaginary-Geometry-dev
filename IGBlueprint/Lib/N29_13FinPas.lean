import IGBlueprint.Lib.N29_13FinNet
import IGBlueprint.Lib.N29_13FinCtc
import IGBlueprint.Lib.N31_2FinEnd

/-!
# Node 29.13: a passage of the path through a small disc

`follow_dy`: a flow path which has merged with an ordinary ray `x` of the good field of a label follows its logarithm up to the exit.
`pass`: after a time in the small disc the path leaves the larger disc with a last arc of one of finitely many rays.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N29_13Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
  IGBlueprint.Lib.N29_12Fin
open IGBlueprint.Lib.N31_2Fin (dy Nets Sub Exit exit_of_mat exit_of_joined)

variable {p : Seed} {hk : flowing p.q} {hG : PlaneGraph (sd p.q)} {F : WPField (sd p.q).r → PlaneRay}
  {φ : ℝ} {w u₀ : ℂ} {H : PlaneField} {z : ℝ → ℂ} {L : Lab} {g : PlaneField}

theorem sub_map (f : ℂ → ℂ) {x y : ℝ → ℂ} {q e : ℝ} (h : Sub x q y e) :
    Sub (fun r => f (x r)) q (fun r => f (y r)) e := fun v hv => by
  obtain ⟨r, hr, h1⟩ := h v hv
  refine ⟨r, hr, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨u', hu', h2⟩ := h1 ⟨u, hu, rfl⟩
  exact ⟨u', hu', congrArg f h2⟩

theorem sub_of_fol {x y : ℝ → ℂ} {s e : ℝ} {σ : ℝ → ℝ} (hse : s < e) (h : Fol x y s e σ) :
    Sub x e y (σ e) ∧ Sub y (σ e) x e := by
  constructor
  · intro v hv
    have hc : ContinuousWithinAt σ (Icc s e) e := h.cont e ⟨hse.le, le_rfl⟩
    obtain ⟨η, hη, h1⟩ := Metric.mem_nhdsWithin_iff.1 (hc (Ioi_mem_nhds hv))
    refine ⟨max s (e - η / 2), max_lt hse (by linarith), ?_⟩
    rintro _ ⟨r, hr, rfl⟩
    have h2 := (le_max_right _ _).trans hr.1
    have hrI : r ∈ Icc s e := ⟨(le_max_left _ _).trans hr.1, hr.2⟩
    have h3 : v < σ r := h1 ⟨by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hr.2], hrI⟩
    exact ⟨σ r, ⟨h3.le, (h.maps hrI).2⟩, h.pos r hrI⟩
  · intro v hv
    let v' := max s v
    have hv' : v' ∈ Icc s e := ⟨le_max_left _ _, (max_lt hse hv).le⟩
    refine ⟨σ v', h.mono hv' ⟨hse.le, le_rfl⟩ (max_lt hse hv), ?_⟩
    rintro _ ⟨r, hr, rfl⟩
    obtain ⟨u, hu, -, h2⟩ := Fol.img (h.mono' hv'.1 le_rfl) hv'.2 hr
    exact ⟨u, ⟨(le_max_right _ _).trans hu.1, hu.2⟩, h2.symm⟩

/-- **Following a dyadic ray up to the exit.** -/
theorem follow_dy (hz : Run hk hG F φ w H u₀ z) (hL : L.ok ⊤) (hg : Gn hk hG F φ w g) (hf : Fits p.q p H L g)
    {a : ℂ} (ha : a ∈ dy) {s t e : ℝ} (hin : ∀ r ∈ Icc s e, ln F φ a g r ∈ points L.win)
    (h0 : L.sh.log (ln F φ a g s) = z t) (hco : Co (ln F φ a g) (ex z) s t) :
    ∃ σ, σ s = t ∧ Fol (fun r => L.sh.log (ln F φ a g r)) z s e σ := by
  have hov := hL.over
  have hR := hg.ridge a ha
  set x := ln F φ a g with hx
  have hXe : ∀ r, x r ∈ points L.win → Complex.exp (L.sh.log (x r)) = x r := fun r hr => by
    rw [hov.2 _ hr]; exact sub_zero _
  have hXc : ∀ r, x r ∈ points L.win → ContinuousAt (fun r => L.sh.log (x r)) r := fun r hr =>
    ((hov.1.differentiableAt (L.win.isOpen.mem_nhds hr)).continuousAt).comp (f := x) hR.cont.continuousAt
  have hXe' : ∀ r, x r ∈ points L.win → ∀ᶠ q in 𝓝 r, Complex.exp (L.sh.log (x q)) = x q := fun r hr => by
    filter_upwards [hR.cont.continuousAt (L.win.isOpen.mem_nhds hr)] with q hq using hXe q hq
  by_cases hse : s ≤ e
  swap
  · exact ⟨fun r => r + (t - s), by ring, by rw [Icc_eq_empty hse]; exact continuousOn_empty _,
      by rw [Icc_eq_empty hse]; exact fun _ h => absurd h (notMem_empty _), fun r hr => absurd (hr.1.trans hr.2) hse⟩
  have hs := hin s ⟨le_rfl, hse⟩
  have hnl : ∀ r ∈ Icc s e, ¬Tendsto z atTop (𝓝 (L.sh.log (x r))) := fun r hr hT => by
    refine hz.nolim (x r) (fun h => hL.notMem ?_) ?_
    · rw [← Lab.points_win, ← h]; exact hin r hr
    · have := (Complex.continuous_exp.tendsto _).comp hT
      rwa [hXe r (hin r hr)] at this
  refine follow (fun r hr => (hXc r (hin r hr)).continuousWithinAt) hz.cont
    (fun b _ => locArc_log (Eventually.of_forall fun _ => hz.cont.continuousAt) (hz.fl b).locArc) hnl
    (fun r hr b _ hrb hc => ?_) ?_
  · have hrI : r ∈ Icc s e := Ioo_subset_Icc_self hr
    have hw := hin r hrI
    have e1 : Complex.exp (z b) = x r := by rw [← hrb]; exact hXe r hw
    obtain ⟨j, v, v', -, -, h3, -⟩ := (hz.fl b).chart hL hg.gd hf (by rw [e1]; exact hw) (by rw [e1]; exact hrb) one_pos
    have h4 := hg.rule a ha j r v (by rw [h3.pos]; exact e1.symm)
    have h5 : CR (fun q => Complex.exp (L.sh.log (x q))) (fun q => Complex.exp (z q)) r b :=
      CR.germ (germ_of_eq ((hXe' r hw).mono fun q hq => hq.symm)) h3 h4
    exact Co.log (hXc r hw) hz.cont.continuousAt hrb (h5.keep (Co.exp (x := neg _) (y := neg z) hc))
  · refine Co.log (hXc s hs) hz.cont.continuousAt h0 (Co.trans ?_ hco)
    exact (germ_of_eq ((hXe' s hs).mono fun q hq => hq.symm)).co

/-- **One passage.** -/
theorem pass (hz : Run hk hG F φ w H u₀ z) (hL : L.ok ⊤) (hg : Gn hk hG F φ w g) (hf : Fits p.q p H L g)
    {s : ℝ} (hs : 0 < s) (hsL : closedBall (ratC L.q) (3 * s) ⊆ points L.win) {J : Set ℂ}
    (hJ : ∀ a ∈ dy ∩ ball (ratC L.q) s, ∃ j ∈ J, N31_1Fin.Joined (ln F φ a g) (ln F φ j g) (ball (ratC L.q) (2 * s)))
    {E : ℂ → ℝ} (hE : ∀ j ∈ J, Exit (ln F φ j g) (ball (ratC L.q) (3 * s)) (E j)) {t : ℝ} (ht : On L (z t))
    (hts : ex z t ∈ ball (ratC L.q) s) :
    ∃ j ∈ J, ∃ q > t, Sub z q (fun r => L.sh.log (ln F φ j g r)) (E j) ∧
      Sub (fun r => L.sh.log (ln F φ j g r)) (E j) z q := by
  set o := ratC L.q
  obtain ⟨ε, hε, hεs⟩ := Metric.isOpen_iff.1 isOpen_ball _ hts
  have hcl : closedBall (ex z t) (ε / 2) ⊆ ball o s := (closedBall_subset_ball (by linarith)).trans hεs
  obtain ⟨i, v, v', hv, -, hgm, hpast⟩ := (hz.fl t).chart hL hg.gd hf ht.1 ht.2 (half_pos hε)
  obtain ⟨η, hη, σ, hσt, hσ, hsm⟩ := germ_small hgm (on_near hL hz.cont.continuousAt ht) (Iio_mem_nhds hv)
  have m0 : t ∈ Icc (t - η) (t + η) := ⟨by linarith, by linarith⟩
  have m1 : t + η ∈ Icc (t - η) (t + η) := ⟨by linarith, le_rfl⟩
  have hvb : v < σ (t + η) := by rw [← hσt]; exact hσ.mono m0 m1 (by linarith)
  obtain ⟨r, v₂, e1, e2, e3, hfr⟩ := N31_2Fin.exists_fr (hg.nice i) (rs i) hvb
  have hr' : r ≤ v' := (e2.trans (e3.trans (hsm _ m1).2)).le
  obtain ⟨a, ha, s₁, hs₁, t₁, h5, h6⟩ := hg.short i r ((r + v₂) / 2) v₂ (by linarith) (by linarith) hfr _
    (isOpen_ball.mem_nhds (hpast r hr'))
  -- the time on the path
  obtain ⟨t₂, ht₂, h7, h8⟩ := Fol.img (hσ.mono' (s' := t) (by linarith) le_rfl) (by linarith) (q := s₁)
    ⟨by rw [hσt]; linarith [hs₁.1], by linarith [hs₁.2]⟩
  have htt : t < t₂ := lt_of_le_of_ne ht₂.1 fun h => by
    rw [← h, hσt] at h7; linarith [hs₁.1]
  have htt' : t₂ < t + η := lt_of_le_of_ne ht₂.2 fun h => by
    rw [h] at h7; linarith [hs₁.2]
  have hon : On L (z t₂) := (hsm t₂ ⟨by linarith, ht₂.2⟩).1
  have hgm2 : Germ (ex z) (ln F φ (rs i) g) t₂ s₁ := h7 ▸ germ_of_fol hσ ⟨by linarith, htt'⟩
  have hco : Co (ex z) (ln F φ a g) t₂ t₁ := hgm2.co.trans h6
  have hat : ln F φ a g t₁ = Complex.exp (z t₂) := by
    obtain ⟨T, hT, ς, h9, hς⟩ := id hco
    exact h9 ▸ hς.pos t₂ ⟨le_rfl, le_of_lt hT⟩
  -- the exit of the dyadic ray
  have hR := hg.ridge a ha
  have has : a ∈ ball o s := hcl <| isClosed_closedBall.mem_of_tendsto hR.bot <|
    (eventually_le_atBot t₁).mono fun q hq => ball_subset_closedBall (h5 q hq)
  obtain ⟨j, hj, s', t', hm, c1, c2⟩ := hJ a ⟨ha, has⟩
  have h23 : ball o (2 * s) ⊆ ball o (3 * s) := ball_subset_ball (by linarith)
  obtain ⟨e, -, c4, c5, c6, c7⟩ := exit_of_mat hm (hE j hj) ((hE j hj).lt fun q hq => h23 (c2 q hq))
  have hex : Exit (ln F φ a g) (ball o (3 * s)) e :=
    ⟨fun q hq => (le_total q s').elim (fun h => h23 (c1 q h)) fun h => c4 q h hq, c5⟩
  have hte : t₁ < e := hex.lt fun q hq => ball_subset_ball (by linarith) (hcl (ball_subset_closedBall (h5 q hq)))
  have hin : ∀ q ∈ Icc t₁ e, ln F φ a g q ∈ points L.win := fun q hq => hsL (by
    have h9 : ln F φ a g '' closure (Iio e) ⊆ closure (ball o (3 * s)) :=
      (image_closure_subset_closure_image hR.cont).trans (closure_mono (image_subset_iff.2 hex.1))
    exact closure_ball_subset_closedBall (h9 ⟨q, by rw [closure_Iio]; exact hq.2, rfl⟩))
  obtain ⟨τ, hτ, hfol⟩ := follow_dy hz hL hg hf ha hin (by rw [hat]; exact hon.2) hco.symm
  obtain ⟨b1, b2⟩ := sub_of_fol hte hfol
  have hq : t₂ < τ e := by rw [← hτ]; exact hfol.mono ⟨le_rfl, hte.le⟩ ⟨hte.le, le_rfl⟩ hte
  exact ⟨j, hj, τ e, htt.trans hq, b2.trans (sub_map _ c6), (sub_map _ c7).trans b1⟩

/-- **A label with a small disc in it.** -/
theorem exists_lab (c : ℂ) : ∃ (L : Lab) (s : ℝ), L.ok ⊤ ∧ 0 < s ∧ closedBall (ratC L.q) (3 * s) ⊆ points L.win ∧
    On L c ∧ Complex.exp c ∈ ball (ratC L.q) s := by
  set x := Complex.exp c
  have hx : 0 < ‖x‖ := norm_pos_iff.2 (Complex.exp_ne_zero c)
  obtain ⟨ρ, h1, h2⟩ := exists_rat_btwn (show (0 : ℝ) < ‖x‖ / 8 by linarith)
  obtain ⟨n, hn⟩ := rs_dense.exists_dist_lt x h1
  obtain ⟨q, hq⟩ : ∃ q, ratC q = rs n := ⟨_, rfl⟩
  rw [← hq] at hn
  have hok : ∀ N : ℤ, (⟨q, 4 * ρ, N⟩ : Lab).ok ⊤ := fun N => by
    refine ⟨by show (0 : ℝ) < ((4 * ρ : ℚ) : ℝ); push_cast; linarith, fun y hy => ⟨trivial, fun h0 => ?_⟩⟩
    have h0 : y = 0 := h0
    have h3 : dist y (ratC q) ≤ ((4 * ρ : ℚ) : ℝ) := hy
    rw [h0, dist_comm, dist_zero_right] at h3
    push_cast at h3
    have h4 : ‖x‖ ≤ ‖ratC q‖ + dist x (ratC q) := by
      rw [dist_eq_norm]; exact norm_le_insert' _ _
    linarith
  have hw : ∀ N : ℤ, points (⟨q, 4 * ρ, N⟩ : Lab).win = ball (ratC q) ((4 * ρ : ℚ) : ℝ) := fun N => Lab.points_win _
  have hmem : ∀ N : ℤ, x ∈ points (⟨q, 4 * ρ, N⟩ : Lab).win := fun N => by
    rw [hw]; exact mem_ball.2 (hn.trans (by push_cast; linarith))
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 (((hok 0).over.2 x (hmem 0)).trans (sub_zero x))
  refine ⟨⟨q, 4 * ρ, -m⟩, ρ, hok _, h1, ?_, ⟨hmem _, ?_⟩, hn⟩
  · rw [hw]; exact closedBall_subset_ball (by push_cast; linarith)
  · have e : (⟨q, 4 * ρ, -m⟩ : Lab).sh.log x = (⟨q, 4 * ρ, 0⟩ : Lab).sh.log x - m * (2 * π * Complex.I) := by
      show Complex.log (ratC q - 0) + Complex.log ((x - 0) / (ratC q - 0)) + fullTurn * (-m : ℤ) * Complex.I =
        Complex.log (ratC q - 0) + Complex.log ((x - 0) / (ratC q - 0)) + fullTurn * (0 : ℤ) * Complex.I - _
      unfold fullTurn; push_cast; ring
    show _ = c
    rw [e, hm]; ring

theorem on_nhds (hL : L.ok ⊤) {c : ℂ} (h : On L c) : ∀ᶠ x in 𝓝 c, On L x := by
  have o := hL.over
  have hc : ContinuousAt Complex.exp c := Complex.continuous_exp.continuousAt
  have hlc : ContinuousAt (fun x => L.sh.log (Complex.exp x)) c :=
    (o.1.continuousOn.continuousAt (L.win.isOpen.mem_nhds h.1)).comp (f := Complex.exp) hc
  have hb : ball c 1 ∈ 𝓝 (L.sh.log (Complex.exp c)) := by rw [h.2]; exact ball_mem_nhds _ one_pos
  filter_upwards [hc.eventually (L.win.isOpen.mem_nhds h.1), ball_mem_nhds c one_pos, hlc.eventually hb] with x h1 h2 h3
  refine ⟨h1, N29_1.exp_injOn_ball c h3 h2 ?_⟩
  rw [o.2 _ h1]; exact sub_zero _

theorem exists_exit {x : ℝ → ℂ} {a o : ℂ} {R : ℝ} (hx : Ridge x a) (ha : a ∈ ball o R) : ∃ e, Exit x (ball o R) e := by
  let S : Set ℝ := {r | x r ∉ ball o R}
  have h1 : S.Nonempty := (hx.top.eventually (Bornology.isBounded_def.1 (isBounded_ball (x := o) (r := R)))).exists
  obtain ⟨T, hT⟩ := eventually_atBot.1 (hx.bot.eventually (isOpen_ball.mem_nhds ha))
  have h2 : BddBelow S := ⟨T, fun r hr => not_lt.1 fun h => hr (hT r h.le)⟩
  have h3 : IsClosed S := isOpen_ball.isClosed_compl.preimage hx.cont
  exact ⟨sInf S, fun r hr => not_not.1 fun h => absurd (csInf_le h2 h) (not_le.2 hr), h3.csInf_mem h1 h2⟩

/-- **The step `UnbStep`.** -/
theorem unbStep (hk : flowing p.q) (hG : PlaneGraph (sd p.q)) (φ : ℝ) (w : ℂ) (hp : p.good)
    (hF : PlaneVersion (sd p.q) F) : UnbStep p hk hG F φ w := by
  have hgn : ∀ᵐ H ∂plaw p, ∀ j : ℤ, ∀ L : Lab, L.ok ⊤ →
      ∃ g, Gn hk hG F (φ + j * p.r / p.σ) w g ∧ Fits p.q p H L g :=
    ae_all_iff.2 fun j => ae_lift hk hp (fits_conic hp)
      (ae_gn N27_1Final.n27_1 frozen27_3 frozen27_5 N28_2Proof.n28_2 hk hG hF _ w)
  filter_upwards [hgn] with H hH j u₀ z hz τ hinj K hK
  by_contra hcon
  push Not at hcon
  -- a cluster point
  obtain ⟨c, -, hc⟩ := hK (f := map z atTop) (le_principal_iff.2 (eventually_atTop.2 ⟨τ, hcon⟩))
  obtain ⟨L, s, hL, hs, hsL, hoc, hcs⟩ := exists_lab c
  obtain ⟨g, hg, hf⟩ := hH j L hL
  obtain ⟨J, hJf, hJs, hJ⟩ := hg.nets (ratC L.q) s hs
  have hnear : ∀ᶠ x in 𝓝 c, On L x ∧ Complex.exp x ∈ ball (ratC L.q) s :=
    (on_nhds hL hoc).and (Complex.continuous_exp.continuousAt (isOpen_ball.mem_nhds hcs))
  have hfreq : ∃ᶠ t in atTop, On L (z t) ∧ ex z t ∈ ball (ratC L.q) s := mapClusterPt_iff_frequently.1 hc _ hnear
  have hE : ∀ i, ∃ e, i ∈ J → Exit (ln F (φ + j * p.r / p.σ) i g) (ball (ratC L.q) (3 * s)) e := fun i => by
    by_cases hi : i ∈ J
    · obtain ⟨e, he⟩ := exists_exit (hg.ridge i (hJs hi).1) (ball_subset_ball (show 2 * s ≤ 3 * s by linarith) (hJs hi).2)
      exact ⟨e, fun _ => he⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose E hE using hE
  let P : ℝ → ℂ → Prop := fun N i => ∃ q > N, Sub z q (fun r => L.sh.log (ln F (φ + j * p.r / p.σ) i g r)) (E i) ∧
      Sub (fun r => L.sh.log (ln F (φ + j * p.r / p.σ) i g r)) (E i) z q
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
  obtain ⟨q, hq, -, h1⟩ := hi τ
  obtain ⟨q', hq', h2, -⟩ := hi q
  obtain ⟨r, hr, hsub⟩ := (h2.trans h1) τ hq
  obtain ⟨u, hu, hue⟩ := hsub ⟨q', ⟨hr.le, le_rfl⟩, rfl⟩
  have h3 := hinj (mem_Ici.2 hu.1) (mem_Ici.2 (hq.le.trans hq'.le)) hue
  linarith [hu.2, show q < q' from hq']

end IGBlueprint.Lib.N29_13Fin

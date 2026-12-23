import IGBlueprint.Lib.N79_1FedTaiGo
import IGBlueprint.Lib.N79_1FedTaiRot
import IGBlueprint.Lib.N79_1FedTaiSml
import IGBlueprint.Lib.N79_1FedTaiTrk
import IGBlueprint.Lib.N79_1FedTaiBnk
import IGBlueprint.Lib.N79_1FedStyTsp

/-!
# `follows_edge` of node 79.1: `TailStep`

`Tidy`: the almost sure facts about the rays of a half-plane field from the rational points. `rides_at`: near each inner time the path of the reference line,
in the coordinate `ζ = i w`, runs along such a ray. `along_of`: then it runs along one ray up to the contact. `tailStep_of`: `TailStep`, from
`DiskFollowStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N79_1Fed

open IGBlueprint IGBlueprint.QLines IGBlueprint.AnnularCut
open IGBlueprint.Lib.N28_2Fin (Fine Co neg Fol LocArc)
open IGBlueprint.Lib.N28_4Fin (Germ)
open IGBlueprint.Lib.N43_1Fin (Trk)
open IGBlueprint.Lib.N43_2Fin (Xr Lv)
open IGBlueprint.Lib.N79_1RulCal (Hold)
open IGBlueprint.Lib.N79_1RulOrd (Graph)

variable {p : PairParameters} {b : Steps} {G : HField}

/-- The almost sure facts about the rays of a half-plane field from the rational points. -/
structure Tidy (p : PairParameters) (b : Steps) (G : HField) : Prop where
  fine : ∀ z ∈ H, ratPoint z → Fine (around hWin z) (halfRay p.q 0 b z G)
  esc : ∀ z ∈ H, ratPoint z → ∀ K ⊆ H, IsCompact K → ∃ a ∈ Lv p.q 0 b z G, ∀ t ∈ Lv p.q 0 b z G, a < t → Xr p.q 0 b z G t ∉ K
  keep : ∀ z ∈ H, ratPoint z → ∀ w ∈ H, ratPoint w → ∀ s ∈ Lv p.q 0 b w G, ∀ t ∈ Lv p.q 0 b z G, Xr p.q 0 b w G s = Xr p.q 0 b z G t →
    Co (neg (Xr p.q 0 b w G)) (neg (Xr p.q 0 b z G)) (-s) (-t) → Co (Xr p.q 0 b w G) (Xr p.q 0 b z G) s t
  rot : ∀ (c₁ z : ℂ) (δ η ε₁ : ℚ), ratPoint c₁ → ratPoint z → z ∈ ball c₁ (δ : ℝ) → δ < η → η < ε₁ →
    ball c₁ (ε₁ : ℝ) ⊆ {w : ℂ | 0 < w.re} →
    ∃ c : Curve, N43_1Fin.Reads hWin (Complex.I * z) (halfRay p.q 0 b (Complex.I * z) G) (win (ball (Complex.I * c₁) δ)) c ∧
      rayIn p c₁ z δ η ε₁ G = c.map (atInfinity fun u => -Complex.I * u)

theorem ae_ratPoint {μ : Measure HField} {P : ℂ → HField → Prop} (h : ∀ z ∈ H, ∀ᵐ G ∂μ, P z G) : ∀ᵐ G ∂μ, ∀ z ∈ H, ratPoint z → P z G := by
  have h1 : ∀ᵐ G ∂μ, ∀ x : ℚ × ℚ, ((x.1 : ℂ) + (x.2 : ℂ) * Complex.I) ∈ H → P ((x.1 : ℂ) + (x.2 : ℂ) * Complex.I) G := by
    refine ae_all_iff.2 fun x => ?_
    by_cases hx : ((x.1 : ℂ) + (x.2 : ℂ) * Complex.I) ∈ H
    · exact (h _ hx).mono fun G hG _ => hG
    · exact ae_of_all _ fun G h => absurd h hx
  filter_upwards [h1] with G hG z hz hzr
  obtain ⟨x, y, rfl⟩ := hzr
  exact hG (x, y) hz

theorem ae_tidy (hq : flowing p.q) (hb : b.valid) : ∀ᵐ G ∂b.law, Tidy p b G := by
  filter_upwards [ae_ratPoint fun z hz => N43_2Fin.ae_fine_half (θ := 0) hq hb hz,
    ae_ratPoint fun z hz => N43_2Fin.ae_escape (θ := 0) N31_2Fin.n31_2 hq hb hz,
    ae_ratPoint fun z hz => ae_ratPoint fun w hw => N59_1Fin.half_keep hq hb 0 hz hw, ae_rot hq hb] with G h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

/-- **The path runs along one ray up to the end**, if it runs along some ray near each time. -/
theorem along_of (hT : Tidy p b G) {X : ℝ → ℂ} {a t : ℝ} (hat : a < t) (hl : ∀ r ∈ Ioo a t, LocArc X r) (hH : ∀ r ∈ Ioo a t, X r ∈ H)
    (hr : ∀ r ∈ Ioo a t, ∃ z ∈ H, ratPoint z ∧ ∃ τ ∈ Lv p.q 0 b z G, Germ X (Xr p.q 0 b z G) r τ) :
    ∃ z ∈ H, ratPoint z ∧ ∃ u ∈ Ioo a t, ∃ f : ℝ → ℝ, StrictMonoOn f (Ico u t) ∧ ContinuousOn f (Ico u t) ∧
      ∀ r ∈ Ico u t, f r ∈ Lv p.q 0 b z G ∧ Xr p.q 0 b z G (f r) = X r := by
  obtain ⟨r₀, hr₀⟩ := exists_between hat
  obtain ⟨z, hz, hzr, τ₀, hτ₀, hg⟩ := hr r₀ hr₀
  have hf := hT.fine z hz hzr
  refine ⟨z, hz, hzr, r₀, hr₀, run_on hr₀ (fun s hs s' hs' => N28_2Fin.low_alive hs hs') (N43_2Fin.isOpen_alive hf) hl
    (N43_2Fin.locArc_of_fine hf) (fun r r' h1 h2 => ?_) (fun r hr' s hs e hc => ?_) hg hτ₀⟩
  · have hsub : Icc r r' ⊆ Ioo a t := fun s hs => ⟨h1.trans_le hs.1, hs.2.trans_lt h2⟩
    exact hT.esc z hz hzr _ (by rintro _ ⟨s, hs, rfl⟩; exact hH s (hsub hs))
      (isCompact_Icc.image_of_continuousOn fun s hs => (hl s (hsub hs)).contAt.continuousWithinAt)
  · obtain ⟨w, hw, hwr, τ, hτ, g⟩ := hr r hr'
    exact g.co.trans (hT.keep z hz hzr w hw hwr τ hτ s hs (g.pos.trans e) (g.co_neg.symm.trans hc))

/-- The curve of a track moves with a map. -/
theorem trk_map {β : ℝ → ℂ} {z : ℂ} {T : ℝ} (h : Trk β z T) {f : ℂ → ℂ} (hf : Continuous f) :
    ∃ h' : Trk (fun t => f (β t)) (f z) T, h.crv.map (atInfinity f) = h'.crv := by
  have h' : Trk (fun t => f (β t)) (f z) T := ⟨hf.comp_continuousOn h.cont, (hf.tendsto z).comp h.bot⟩
  refine ⟨h', ?_⟩
  have e : ∀ {β : ℝ → ℂ} {z : ℂ} (h : Trk β z T), h.crv = Curve.ofFun fun x => pt (N30_1PrefixParts.prefixParam β z T x) := fun h => by
    rw [N1_2.ofFun_eq_ofRaw (q := h.raw) fun _ => rfl]; rfl
  rw [e h, e h', N79_1.map_ofFun_pt (N30_1PrefixParts.continuousOn_prefixParam h.cont h.bot) (mapsTo_univ _ _) hf.continuousOn]
  refine congrArg Curve.ofFun (funext fun x => congrArg pt ?_)
  unfold N30_1PrefixParts.prefixParam
  split <;> rfl

/-- **A piece of a turned ray runs along the ray.** -/
theorem germ_turn {A : Curve} (hA : A.Simple) {z : ℂ} (hf : Fine (around hWin z) (halfRay p.q 0 b z G)) {W : Window} {c : Curve}
    (hc : N43_1Fin.Reads hWin z (halfRay p.q 0 b z G) W c) {a' b' r : ℝ} (ha : 0 ≤ a') (hb : b' ≤ 1) (hr : r ∈ Ioo a' b')
    (h : (A.part a' b').subarc (c.map (atInfinity fun u => -Complex.I * u))) :
    ∃ τ ∈ Lv p.q 0 b z G, Germ (fun x => Complex.I * value (A.run x)) (Xr p.q 0 b z G) r τ := by
  obtain ⟨T, hT, -, -, hβ, rfl⟩ := hc
  obtain ⟨hy, e⟩ := trk_map hβ (f := fun u => -Complex.I * u) (by fun_prop)
  rw [e] at h
  obtain ⟨τ, hτ, g⟩ := germ_track hA hy (fun τ hτ => by
    filter_upwards [N61_4Fin.ray_moves hf (N28_2Fin.low_alive hT hτ.le)] with s hs e1
    exact hs (mul_left_cancel₀ (neg_ne_zero.2 Complex.I_ne_zero) e1)) ha hb hr h
  refine ⟨τ, N28_2Fin.low_alive hT hτ, ?_⟩
  have g1 : Germ (fun x => Complex.I * value (A.run x))
      (fun r => Complex.I * (-Complex.I * (N25_6Fin.posAt (around hWin z) (halfRay p.q 0 b z G) r + z))) r τ := by
    obtain ⟨ε, hε, σ, h0, hF⟩ := g
    exact ⟨ε, hε, σ, h0, hF.cont, hF.mono, fun s hs => congrArg (fun v => Complex.I * v) (hF.pos s hs)⟩
  have e2 : (fun r => Complex.I * (-Complex.I * (N25_6Fin.posAt (around hWin z) (halfRay p.q 0 b z G) r + z))) = Xr p.q 0 b z G := funext fun r => by
    rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]; rfl
  rw [e2] at g1
  exact g1

/-- **`TailStep`**, from the ray statement in the disk. -/
theorem tailStep_of (hD : DiskFollowStep) : TailStep := by
  intro T hT p I hp hI hs ht x hx L hL
  have hq : flowing p.q := hp.1
  -- a half-plane field in the prescribed set, with the almost sure facts
  have h1 : ∀ᵐ y ∂L (refWord p I), ∀ c ε : ℚ, 0 < ε → 2 * (ε : ℝ) < min π I.modulus → (ε : ℝ) < mid I x → ∀ h : Fld I.window,
      restrictField (collar I (mid I x)) h = toCollar p I (mid I x) y.2 →
        ∃ G ∈ T p I c ε, Tidy p (I.edgeSteps p c ε) G ∧ restrictField (halfDisc c ε) G = I.edgeField p h c ε := by
    refine ae_all_iff.2 fun c => ae_all_iff.2 fun ε => ?_
    by_cases hc : 0 < ε ∧ 2 * (ε : ℝ) < min π I.modulus ∧ (ε : ℝ) < mid I x
    · obtain ⟨c1, c2, c3⟩ := hc
      have h2 := edge_transfer_ref hp hI hs ht hx hL (c := c) c1 c2 c3
        (P := fun φ => ∃ G ∈ T p I c ε, Tidy p (I.edgeSteps p c ε) G ∧ restrictField (halfDisc c ε) G = φ) (by
          filter_upwards [hT p I c ε hp c1, ae_tidy hq (N79_1PosSta.edgeSteps_spec p I c ε).1] with G g1 g2
          exact ⟨G, g1, g2, rfl⟩)
      exact h2.mono fun y hy _ _ _ => hy
    · exact ae_of_all _ fun y a1 a2 a3 => absurd ⟨a1, a2, a3⟩ hc
  filter_upwards [h1, follows_small_of hD transportStep p I hp hI hs ht x hx L hL] with y y1 y2 A hA h hh c ε e0 e1 e2 a t ha hat ht1 _ hin hdisc hold
  obtain ⟨G, hGT, hG, he⟩ := y1 c ε e0 e1 e2 h hh
  refine ⟨G, hGT, he, ?_⟩
  have g := line_graph hx.1 hA
  have hAs : A.Simple := hA.1
  have hε : (0:ℝ) < ε := by exact_mod_cast e0
  have hc : Continuous (N79_1Cross.ext A) := g.proper.cont
  have m01 : ∀ r ∈ Ico a t, r ∈ Ioo (0:ℝ) 1 := fun r hr => ⟨ha.trans_le hr.1, hr.2.trans ht1⟩
  have hev : ∀ r ∈ Ico a t, N79_1Cross.ext A r = value (A.run r) := fun r hr => Graph.ext_mid (Ioo_subset_Icc_self (m01 r hr))
  -- the points before the contact are in the half disc
  have hhalf : ∀ r ∈ Ico a t, A.run r = pt (N79_1Cross.ext A r) ∧ N79_1Cross.ext A r ∈ stripHalf c ε := fun r hr => by
    obtain ⟨w, h2, h3⟩ := hin r hr
    obtain ⟨w', h4, h5⟩ := hdisc r ⟨hr.1, hr.2.le⟩
    obtain rfl : w = w' := OnePoint.coe_injective (h3.trans h5.symm)
    have h6 : N79_1Cross.ext A r = w := by rw [hev r hr, ← h3]; rfl
    exact ⟨by rw [h6, ← h3], by rw [h6]; exact ⟨(show w.re ∈ Ioo 0 I.modulus from h2).1, mem_ball_iff_norm.1 h4⟩⟩
  have hsub : Ioo a t ⊆ Ico a t := Ioo_subset_Ico_self
  have hrides : ∀ r ∈ Ioo a t, ∃ z ∈ H, ratPoint z ∧ ∃ τ ∈ Lv p.q 0 (I.edgeSteps p c ε) z G,
      Germ (fun x => Complex.I * N79_1Cross.ext A x) (Xr p.q 0 (I.edgeSteps p c ε) z G) r τ := fun r hr => by
    obtain ⟨h2, h3⟩ := hhalf r (hsub hr)
    obtain ⟨c₁, z, δ, η, ε₁, a', b', q1, q2, q3, q4, -, q5, -, q6, q7, q8, q9, q10, q11⟩ :=
      y2 A hA h hh r (m01 r (hsub hr)) (hin r (hsub hr)) (stripHalf c ε) (isOpen_stripHalf _ _) ⟨_, h3, h2.symm⟩
    have hηε : (η : ℝ) < ε₁ := by exact_mod_cast q4
    have hδη : (δ : ℝ) < η := by exact_mod_cast q3
    have hb1 : ball c₁ (η : ℝ) ⊆ stripHalf c ε := (ball_subset_ball hηε.le).trans (ball_subset_closedBall.trans q6)
    have hb2 : ball c₁ (ε₁ : ℝ) ⊆ {w : ℂ | 0 < w.re} := fun v hv => (q6 (ball_subset_closedBall hv)).1
    obtain ⟨c', k1, k2⟩ := hG.rot c₁ z δ η ε₁ q1 q2 q5 q3 q4 hb2
    rw [← rayIn_edge hI hε e1 hb1 h, ← he, rayIn_restrict hb1, k2] at q11
    have hzH : Complex.I * z ∈ H := by
      show 0 < (Complex.I * z).im
      have : 0 < z.re := hb2 (ball_subset_ball (hδη.trans hηε).le q5)
      simpa using this
    have hzr : ratPoint (Complex.I * z) := by
      obtain ⟨u, v, rfl⟩ := q2
      exact ⟨-v, u, by push_cast; linear_combination (v : ℂ) * Complex.I_mul_I⟩
    obtain ⟨τ, hτ, g1⟩ := germ_turn hAs (hG.fine _ hzH hzr) k1 q7.le q10.le ⟨q8, q9⟩ q11
    refine ⟨_, hzH, hzr, τ, hτ, Germ.trans (N43_2Fin.germ_of_eq ?_) g1⟩
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with s hs
    show Complex.I * _ = Complex.I * _
    rw [hev s (hsub hs)]
  have hinj : Function.Injective fun r => Complex.I * N79_1Cross.ext A r := fun r r' e => g.proper.inj (mul_left_cancel₀ Complex.I_ne_zero e)
  obtain ⟨z, hz, hzr, u, hu, f, f1, f2, f3⟩ := along_of hG (X := fun x => Complex.I * N79_1Cross.ext A x) hat
    (fun r _ => ⟨1, one_pos, (continuous_const.mul hc).continuousOn, hinj.injOn⟩)
    (fun r hr => N79_1Clo.halfDisc_le c ε (maps_half (hhalf r (hsub hr)).2)) hrides
  exact ⟨z, hz, hzr, u, hsub hu, ⟨f, f1, f2, fun r hr => ⟨(f3 r hr).1, (f3 r hr).2.symm⟩⟩,
    fun r hr => hold_banked hI e1 he hc (hold r ⟨hu.1.le.trans hr.1.le, hr.2⟩) (hhalf r ⟨hu.1.le.trans hr.1.le, hr.2⟩).2⟩

end IGBlueprint.Lib.N79_1Fed

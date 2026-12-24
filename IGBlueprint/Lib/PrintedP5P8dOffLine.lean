import IGBlueprint.Lib.PrintedP5LineDefs
import IGBlueprint.Lib.N30_2FinOne
import IGBlueprint.Lib.N27_3K1
import IGBlueprint.Lib.N4_1CorrA

/-!
# The values on a line pass to a larger set of lines

Bank vanishing for a half disc which is only embedded on its closure, and the statement about the
flow line values which follows from it.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Function
open scoped NNReal ENNReal Real ComplexConjugate

namespace IGBlueprint.PrintedIV

open IGBlueprint.Lib.N30_2Fin
open InteractingSLE
open SupercriticalConformalCovariance (IsConformalBijection)
open IGBlueprint.Lib.N25_5Fin (oddAcross_mono)

/-- The diameter of a half disc lies in its closure. -/
lemma real_mem_closure_halfDisk {r x : ℝ} (hx : x ∈ Ioo (-r) r) :
    (x:ℂ) ∈ closure (halfDisk r) := by
  have h : (x:ℂ) ∈ closure H := by
    change (x:ℂ) ∈ closure {z : ℂ | 0 < z.im}
    rw [Complex.closure_setOf_lt_im]; simp
  have := mem_closure_iff_nhdsWithin_neBot.1 h
  exact mem_closure_iff_nhdsWithin_neBot.2
    (this.mono (nhdsWithin_le_iff.2 (halfDisk_mem_nhdsWithin hx)))

/-- A holomorphic injective map of an open convex set is open. -/
private lemma isOpen_image_of_inj {f : ℂ → ℂ} {S T : Set ℂ} (hd : DifferentiableOn ℂ f S)
    (hS : IsOpen S) (hi : InjOn f S) (hT : IsOpen T) (hTS : T ⊆ S) (hTc : IsPreconnected T) :
    IsOpen (f '' T) := by
  have han : AnalyticOnNhd ℂ f T := (hd.mono hTS).analyticOnNhd hT
  rcases han.is_constant_or_isOpen hTc with ⟨w, hw⟩ | h
  · rcases T.eq_empty_or_nonempty with h | ⟨z, hz⟩
    · simp [h]
    · have : T = {z} := Set.Subsingleton.eq_singleton_of_mem
        (fun a ha b hb => hi (hTS ha) (hTS hb) (by rw [hw a ha, hw b hb])) hz
      rw [this] at hT
      exact (not_isOpen_singleton z hT).elim
  · exact h T subset_rfl hT

/-- **The access lemma for an embedded half disc.** A function which is odd across every
admissible chart tends to zero from the inside of a half disc whose diameter lies on the wall. -/
private lemma tendsto_of_charts_half {O K B : Set ℂ} (hOo : IsOpen O) (hKO : K ⊆ O)
    (hK : IsClosed K) {Gs : ℕ → ℕ → ℂ → ℂ} (hGs : CellMaps K Gs) {f : ℂ → ℂ} {R : ℝ}
    (hfc : ContinuousOn f (closure (halfDisk R))) (hfi : InjOn f (closure (halfDisk R)))
    (hfd : DifferentiableOn ℂ f (halfDisk R)) (hfB : MapsTo f (halfDisk R) B)
    (hbank : ∀ y ∈ Ioo (-R) R, f y ∈ K) (hB : Disjoint B K) {g : ℂ → ℝ}
    (hg : ∀ j : ChartIdx, j.ok O K Gs → MapsTo (j.map Gs) (halfDisk j.radius) B →
      ∀ u ∈ Ioo 0 (j.radius : ℝ), oddAcross u (g ∘ j.map Gs))
    {t : ℝ} (ht : t ∈ Ioo (-R) R) : Tendsto (fun z => g (f z)) (𝓝[H] (t : ℂ)) (𝓝 0) := by
  set p := f t with hp
  have hcl : ∀ y ∈ Ioo (-R) R, (y : ℂ) ∈ closure (halfDisk R) := fun y hy =>
    real_mem_closure_halfDisk hy
  have hpK : p ∈ K := hbank t ht
  have hR : 0 < R := by linarith [ht.1, ht.2]
  obtain ⟨t', ht', hne⟩ : ∃ t' ∈ Ioo (-R) R, t' ≠ t := by
    obtain ⟨t', h1, h2⟩ := exists_between ht.2
    exact ⟨t', ⟨ht.1.trans h1, h2⟩, h1.ne'⟩
  have hpO : p ∈ ({f t'}ᶜ : Set ℂ) ∩ O := by
    refine ⟨fun h => hne ?_, hKO hpK⟩
    exact_mod_cast (hfi (hcl t ht) (hcl t' ht') h).symm
  obtain ⟨k, hpk, hk⟩ := exists_ratDisc (isOpen_compl_singleton.inter hOo) hpO
  obtain ⟨k', hpk', hk'⟩ := exists_ratDisc isOpen_ball hpk
  have hKout : ¬ K ⊆ closedBall (ratDiscCenter k) (ratDiscRadius k) := fun h =>
    (hk (h (hbank t' ht'))).1 rfl
  -- the small half disc at `t`
  have hnear : ∀ᶠ z in 𝓝[closure (halfDisk R)] (t : ℂ), f z ∈ ball (ratDiscCenter k') (ratDiscRadius k') :=
    (hfc t (hcl t ht)).eventually (isOpen_ball.mem_nhds hpk')
  obtain ⟨η₁, hη₁, hη₁b⟩ := Metric.mem_nhdsWithin_iff.1 hnear
  set η₀ := R - |t| with hη₀
  have hη₀0 : 0 < η₀ := by rw [hη₀]; linarith [abs_lt.2 ht]
  set η := min η₁ η₀ with hη
  have hη0 : 0 < η := lt_min hη₁ hη₀0
  have hadd : ∀ w ∈ halfDisk η, (t : ℂ) + w ∈ halfDisk R ∩ ball (t : ℂ) η := by
    intro w hw
    obtain ⟨hw1, hw2⟩ := mem_halfDisk.1 hw
    refine ⟨mem_halfDisk.2 ⟨by simpa using hw1, ?_⟩, ?_⟩
    · have h1 : ‖(t : ℂ) + w‖ ≤ |t| + ‖w‖ := by
        refine (norm_add_le _ _).trans (le_of_eq ?_)
        rw [Complex.norm_real, Real.norm_eq_abs]
      have h2 : ‖w‖ < R - |t| := hw2.trans_le (min_le_right _ _)
      linarith
    · rwa [mem_ball, dist_eq_norm, add_sub_cancel_left]
  set T := halfDisk R ∩ ball (t : ℂ) η with hT
  set J := f '' T with hJ
  have hJk' : J ⊆ ball (ratDiscCenter k') (ratDiscRadius k') := by
    rintro _ ⟨z, hz, rfl⟩
    exact hη₁b ⟨ball_subset_ball (min_le_left _ _) hz.2, subset_closure hz.1⟩
  have hJB : J ⊆ B := by
    rintro _ ⟨z, hz, rfl⟩
    exact hfB hz.1
  have hTconv : Convex ℝ T :=
    Convex.inter ((convex_halfSpace_im_gt 0).inter (convex_ball _ _)) (convex_ball _ _)
  have hTo : IsOpen T := (isOpen_halfDisk R).inter isOpen_ball
  have hJo : IsOpen J :=
    isOpen_image_of_inj hfd (isOpen_halfDisk R) (hfi.mono subset_closure) hTo inter_subset_left
      hTconv.isPreconnected
  have hJne : J.Nonempty := by
    obtain ⟨w, hw⟩ := halfDisk_nonempty hη0
    exact ⟨_, _, hadd w hw, rfl⟩
  obtain ⟨x₁, hx₁⟩ := hJne
  obtain ⟨c, hcx, hc⟩ := exists_ratDisc hJo hx₁
  have hcJ : ratDiscCenter c ∈ J := hc (mem_closedBall_self (ratDisc_radius_pos hcx).le)
  have hJW : J ⊆ ball (ratDiscCenter k) (ratDiscRadius k) \ K := fun z hz =>
    ⟨hk' (ball_subset_closedBall (hJk' hz)), fun h => Set.disjoint_left.1 hB (hJB hz) h⟩
  have hcW := hJW hcJ
  set V := cell (ratDiscCenter k) (ratDiscRadius k) (ratDiscCenter c) K with hV
  have hJc : IsPreconnected J :=
    hTconv.isPreconnected.image f (hfc.mono (inter_subset_left.trans subset_closure))
  have hJV : J ⊆ V := hJc.subset_connectedComponentIn hcJ hJW
  have hG := hGs k c hcW hKout
  set G := Gs k c with hGdef
  have hVo : IsOpen V := isOpen_cell hK
  have hinv := InteractingSLE.isConformalBijection_invFunOn isOpen_ball hG
  -- the half disc read in the disc of the cell
  set Θ : ℂ → ℂ := fun w => invFunOn G (ball 0 1) (f ((t : ℂ) + w)) with hΘ
  have hfV : ∀ w ∈ halfDisk η, f ((t : ℂ) + w) ∈ V := fun w hw => hJV ⟨_, hadd w hw, rfl⟩
  have hΘd : DifferentiableOn ℂ Θ (halfDisk η) := by
    refine hinv.1.comp ?_ hfV
    exact hfd.comp ((differentiableOn_const _).add differentiableOn_id) fun w hw => (hadd w hw).1
  have hΘm : MapsTo Θ (halfDisk η) (ball 0 1) := fun w hw => invFunOn_mem (hG.2.surjOn (hfV w hw))
  have hΘ1 : ∀ x ∈ Ioo (-η) η, Tendsto (fun w => ‖Θ w‖) (𝓝[H] (x : ℂ)) (𝓝 1) := by
    intro x hx
    have hxt : t + x ∈ Ioo (-R) R := by
      have h1 : |x| < R - |t| := (abs_lt.2 hx).trans_le (min_le_right _ _)
      have h2 := abs_add_le t x
      exact abs_lt.1 (by linarith)
    have hev : ∀ᶠ w in 𝓝[H] (x : ℂ), w ∈ halfDisk η :=
      halfDisk_mem_nhdsWithin (r := η) hx
    have hft : Tendsto (fun w => f ((t : ℂ) + w)) (𝓝[H] (x : ℂ)) (𝓝 (f ((t + x : ℝ) : ℂ))) := by
      refine (hfc _ (hcl _ hxt)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · have : Tendsto (fun w : ℂ => (t : ℂ) + w) (𝓝 (x : ℂ)) (𝓝 ((t + x : ℝ) : ℂ)) := by
          rw [Complex.ofReal_add]
          exact (continuous_const.add continuous_id).tendsto _
        exact this.mono_left nhdsWithin_le_nhds
      · exact hev.mono fun w hw => subset_closure (hadd w hw).1
    have hnotV : f ((t + x : ℝ) : ℂ) ∉ V := fun h => (cell_subset _ _ _ _ h).2 (hbank _ hxt)
    refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => hev.mono fun w hw => ?_⟩
    swap
    · have := hΘm hw
      rw [mem_ball, dist_zero_right] at this
      exact this.trans ha
    -- the preimage of a smaller closed disc is a compact part of the cell
    set r' := max a 0 with hr'
    have hr'1 : r' < 1 := max_lt ha zero_lt_one
    have hsub : closedBall (0 : ℂ) r' ⊆ ball 0 1 := closedBall_subset_ball hr'1
    have hL : IsCompact (G '' closedBall 0 r') :=
      (isCompact_closedBall _ _).image_of_continuousOn (hG.1.continuousOn.mono hsub)
    have hLV : G '' closedBall 0 r' ⊆ V := by
      rintro _ ⟨y, hy, rfl⟩
      exact hG.2.mapsTo (hsub hy)
    have hout : ∀ᶠ w in 𝓝[H] (x : ℂ), f ((t : ℂ) + w) ∉ G '' closedBall 0 r' :=
      hft.eventually (hL.isClosed.isOpen_compl.mem_nhds fun h => hnotV (hLV h))
    filter_upwards [hout, hev] with w hw hwη
    refine (le_max_left a 0).trans_lt (not_le.1 fun hle => hw ?_)
    exact ⟨Θ w, by rwa [mem_closedBall, dist_zero_right], invFunOn_eq (hG.2.surjOn (hfV w hwη))⟩
  obtain ⟨ω, hω, hTω, hcov⟩ := boundary_value hη0 hΘd hΘm hΘ1
  obtain ⟨δ, hδ, hsub⟩ := hcov η hη0
  have hGJ : G '' (ball ω δ ∩ ball 0 1) ⊆ J := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨w, ⟨hw, -⟩, rfl⟩ := hsub hy
    rw [hΘ]
    simp only
    rw [invFunOn_eq (hG.2.surjOn (hfV w hw))]
    exact ⟨_, hadd w hw, rfl⟩
  obtain ⟨a, ρ, w₀, hw₀, haω, hmaps⟩ := exists_discChart hω hδ
  let j : ChartIdx := ⟨k, k', c, a, ρ⟩
  have hjJ : MapsTo (j.map Gs) (halfDisk j.radius) J := fun v hv => hGJ ⟨_, hmaps hv, rfl⟩
  have hρ : (0:ℝ) < ρ := (abs_nonneg _).trans_lt hw₀
  have hj : j.ok O K Gs := ⟨by exact_mod_cast hρ,
    fun v hv => (hk (ball_subset_closedBall (hk' hv))).2, hk', hcW, hKout, fun v hv =>
      ball_subset_closedBall (hJk' (hjJ hv))⟩
  obtain ⟨u, hu1, hu2⟩ := exists_between hw₀
  obtain ⟨U, hUh, hUg, hUo⟩ := hg j hj (hjJ.mono_right hJB) u ⟨(abs_nonneg _).trans_lt hu1, hu2⟩
  have hw₀u : (w₀:ℂ) ∈ ball (0:ℂ) u := by
    rw [mem_ball, dist_zero_right, Complex.norm_real]; exact hu1
  have hU0 : U w₀ = 0 := by
    have := hUo w₀ hw₀u
    rw [show star (w₀:ℂ) = w₀ from Complex.conj_ofReal w₀] at this
    linarith
  have hUc : ContinuousAt U w₀ := (hUh w₀ hw₀u).1.continuousAt
  -- the inverse chart
  have hden : 1 + cay w₀ ≠ 0 := cay_ne (by simp)
  have hωcis : ω * cis (-a) = cay w₀ := by
    rw [← haω, discChart, mul_right_comm, cis, cis, ← Complex.exp_add]; simp
  have hinvc : ContinuousAt (fun y => cayInv (y * cis (-a))) ω := by
    have h1 : ContinuousAt cayInv (ω * cis (-a)) := by
      rw [hωcis]; unfold cayInv
      exact (continuousAt_const.mul (continuousAt_const.sub continuousAt_id)).div
        (continuousAt_const.add continuousAt_id) hden
    exact ContinuousAt.comp (f := fun y : ℂ => y * cis (-a)) h1 (by fun_prop)
  have hinv0 : cayInv (ω * cis (-a)) = w₀ := by rw [hωcis, cayInv_cay (by simp)]
  have hTw : Tendsto (fun w => cayInv (Θ w * cis (-a))) (𝓝[H] 0) (𝓝 (w₀:ℂ)) := by
    have := hinvc.tendsto.comp hTω
    rwa [hinv0] at this
  have h0 : Tendsto (fun w => g (f ((t : ℂ) + w))) (𝓝[H] 0) (𝓝 0) := by
    have h1 : Tendsto (fun w => U (cayInv (Θ w * cis (-a)))) (𝓝[H] 0) (𝓝 0) := by
      have := hUc.tendsto.comp hTw
      rwa [hU0] at this
    have h00 : ((0 : ℝ) : ℂ) = 0 := Complex.ofReal_zero
    have hev : ∀ᶠ w in 𝓝[H] (0 : ℂ), w ∈ halfDisk η := by
      have := halfDisk_mem_nhdsWithin (r := η) (x := 0) ⟨by linarith, hη0⟩
      rwa [h00] at this
    refine h1.congr' ?_
    filter_upwards [hev, hTw.eventually (isOpen_ball.mem_nhds hw₀u)] with w hw hwu
    have hyn : ‖Θ w * cis (-a)‖ < 1 := by
      rw [norm_mul, norm_cis, mul_one]; simpa using hΘm hw
    rw [hUg ⟨cayInv_im hyn, hwu⟩]
    change g (G (cis a * cay (cayInv (Θ w * cis (-a))))) = _
    rw [cay_cayInv (one_add_ne hyn), mul_left_comm, show cis a * cis (-a) = 1 by
      rw [cis, cis, ← Complex.exp_add]; simp, mul_one]
    change g (G (invFunOn G (ball 0 1) (f ((t : ℂ) + w)))) = _
    rw [invFunOn_eq (hG.2.surjOn (hfV w hw))]
  have hshift : Tendsto (fun z : ℂ => z - t) (𝓝[H] (t : ℂ)) (𝓝[H] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun z hz => ?_⟩
    · have : Tendsto (fun z : ℂ => z - t) (𝓝 (t : ℂ)) (𝓝 ((t : ℂ) - t)) :=
        (continuous_id.sub continuous_const).tendsto _
      rw [sub_self] at this
      exact this.mono_left nhdsWithin_le_nhds
    · change 0 < (z - t).im
      simpa using (show 0 < z.im from hz)
  refine (h0.comp hshift).congr fun z => ?_
  simp [Function.comp]

/-- **Odd reflection on every smaller half disc**, for a harmonic function which vanishes on the
whole diameter and is read from a function continuous on the closed half disc. -/
private lemma oddAcross_of_tendsto {r : ℝ} (hr : 0 < r) {v : ℂ → ℝ} (hv : Harmonic (halfDisk r) v)
    (h0 : ∀ x ∈ Ioo (-r) r, Tendsto v (𝓝[H] (x : ℂ)) (𝓝 0)) :
    ∀ ρ ∈ Ioo 0 r, oddAcross ρ v := by
  intro ρ hρ
  obtain ⟨σ, hρσ, hσr⟩ := exists_between hρ.2
  have hσ : 0 < σ := hρ.1.trans hρσ
  refine oddAcross_mono hρσ.le ?_
  -- the function continued by zero is continuous on the closed smaller half disc
  have hvH : halfDisk σ ⊆ halfDisk r := halfDisk_mono hσr.le
  set w : ℂ → ℝ := fun z => if 0 < z.im then v z else 0 with hw
  have hS : IsCompact (closedBall (0 : ℂ) σ ∩ {z : ℂ | 0 ≤ z.im}) :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Complex.continuous_im)
  have hbd : ∀ x ∈ closedBall (0 : ℂ) σ ∩ {z : ℂ | 0 ≤ z.im},
      ∃ C : ℝ, ∀ᶠ z in 𝓝[halfDisk σ] x, |v z| ≤ C := by
    rintro x ⟨hx1, hx2⟩
    rw [mem_closedBall, dist_zero_right] at hx1
    rcases (show 0 ≤ x.im from hx2).lt_or_eq with him | him
    · have hx : x ∈ halfDisk r := mem_halfDisk.2 ⟨him, hx1.trans_lt hσr⟩
      refine ⟨|v x| + 1, nhdsWithin_le_nhds ?_⟩
      have := (hv x hx).1.continuousAt.abs
      exact (this.eventually_lt_const (lt_add_one _)).mono fun z hz => hz.le
    · have hxre : (x.re : ℂ) = x := Complex.ext rfl him
      have hxr : x.re ∈ Ioo (-r) r :=
        abs_lt.1 ((Complex.abs_re_le_norm x).trans_lt (hx1.trans_lt hσr))
      refine ⟨1, ?_⟩
      have h1 := (h0 x.re hxr).eventually (Metric.ball_mem_nhds 0 one_pos)
      rw [hxre] at h1
      refine (h1.filter_mono (nhdsWithin_mono x inter_subset_left)).mono fun z hz => ?_
      rw [Real.dist_eq, sub_zero] at hz
      exact hz.le
  have hbound : ∃ C : ℝ, ∀ z ∈ halfDisk σ, |v z| ≤ C := by
    have hloc : ∀ x ∈ closedBall (0 : ℂ) σ ∩ {z : ℂ | 0 ≤ z.im},
        ∃ s ∈ 𝓝[closedBall (0 : ℂ) σ ∩ {z : ℂ | 0 ≤ z.im}] x,
          BddAbove ((fun z => |v z|) '' (s ∩ halfDisk σ)) := by
      intro x hx
      obtain ⟨C, hC⟩ := hbd x hx
      obtain ⟨s, hs, hsC⟩ := (eventually_nhdsWithin_iff.1 hC).exists_mem
      refine ⟨s, nhdsWithin_le_nhds hs, C, ?_⟩
      rintro _ ⟨z, ⟨hz1, hz2⟩, rfl⟩
      exact hsC z hz1 hz2
    have hbdd : BddAbove ((fun z => |v z|) '' ((closedBall (0 : ℂ) σ ∩ {z : ℂ | 0 ≤ z.im}) ∩ halfDisk σ)) := by
      refine hS.induction_on (p := fun s => BddAbove ((fun z => |v z|) '' (s ∩ halfDisk σ)))
        (by simp) (fun s t hst ht => ht.mono (image_mono (inter_subset_inter_left _ hst)))
        (fun s t hs ht => ?_) hloc
      rw [union_inter_distrib_right, image_union]
      exact hs.union ht
    obtain ⟨C, hC⟩ := hbdd
    refine ⟨C, fun z hz => hC ⟨z, ⟨⟨?_, ?_⟩, hz⟩, rfl⟩⟩
    · exact ball_subset_closedBall hz.2
    · exact (show 0 < z.im from hz.1).le
  obtain ⟨C, hC⟩ := hbound
  have hcb : chartBound v σ := by
    intro u hu
    refine ⟨|C| + 1, by positivity, fun z hz => ?_⟩
    have h1 := hC z (halfDisk_mono hu.2.le hz)
    have h2 : 0 ≤ max 0 (-Real.log z.im) := le_max_left _ _
    have h3 : |v z| ≤ |C| + 1 := h1.trans ((le_abs_self C).trans (by linarith))
    exact h3.trans (le_mul_of_one_le_right (by positivity) (by linarith))
  exact (n26_2.2 σ hσ v (hv.mono hvH) hcb 0 ⟨by linarith, hσ⟩ fun x hx _ =>
    h0 x ⟨by linarith [hx.1], hx.2.trans hσr⟩).2

section Prob

variable {Ω : Type} {G₁ G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- **Bank vanishing for embedded half discs**: across every half disc whose closure is embedded,
which lies in the domain left by the union and has its diameter on the first wall, the difference of
the two means is odd. -/
theorem bank_oddAcross_half [IsProbabilityMeasure P] (hg : G₁ ≤ G) (ha : G ≤ mΩ)
    {b : Background} {h M₁ M : Ω → Fld b.U} {A B : Ω → Window}
    (hh : AEMeasurable h P)
    (hs : ∀ᵐ x ∂P, B x ≤ A x ∧ A x ≤ b.U)
    (hm₁ : letI := mΩ; SplitMean b P G₁ h A M₁) (hm : letI := mΩ; SplitMean b P G h B M)
    {K : Ω → Set ℂ} (hKcl : ∀ x, IsClosed (K x)) (hKc : ∀ x, IsPreconnected (K x))
    (hKm : ∀ (a : ℂ) (t : ℝ), MeasurableSet[G₁] {x | Disjoint (closedBall a t) (K x)})
    (hKA : ∀ᵐ x ∂P, b.wall (A x) = K x) :
    ∀ᵐ x ∂P, ∀ (f : ℂ → ℂ) (R : ℝ), 0 < R → ContinuousOn f (closure (halfDisk R)) →
      InjOn f (closure (halfDisk R)) → DifferentiableOn ℂ f (halfDisk R) →
      MapsTo f (halfDisk R) (points (B x)) → (∀ y ∈ Ioo (-R) R, f y ∈ K x) →
      ∀ ρ ∈ Ioo 0 R, oddAcross ρ (fun z => hvalue (M x) (f z) - hvalue (M₁ x) (f z)) := by
  have hex : ∀ k c : ℕ, ∃ F : Ω → ℂ → ℂ, (∀ z ∈ ball (0 : ℂ) 1, Measurable[G₁] fun x => F x z) ∧
      ∀ x ∈ cellOK (ratDiscCenter k) (ratDiscRadius k) (ratDiscCenter c) K,
        IsConformalBijection (F x) (ball 0 1)
          (cell (ratDiscCenter k) (ratDiscRadius k) (ratDiscCenter c) (K x)) := by
    intro k c
    obtain ⟨F, h1, h2⟩ := @exists_cell_map Ω G₁ K hKcl hKc hKm (ratDiscCenter k) (ratDiscRadius k)
      (ratDiscCenter c)
    exact ⟨F, h1, fun x hx => (h2 x hx).1⟩
  choose Fm hFm hFb using hex
  let Gs : Ω → ℕ → ℕ → ℂ → ℂ := fun x k c => Fm k c x
  have hGs : ∀ x, CellMaps (K x) (Gs x) := fun x k c h1 h2 => hFb k c x ⟨h1, h2⟩
  have hone : ∀ j : ChartIdx, ∀ᵐ x ∂P, j.ok (points b.U) (K x) (Gs x) →
      MapsTo (cutChart (Gs x) j) (halfDisk j.radius) (points (B x)) →
        ∀ u ∈ Ioo 0 (j.radius : ℝ), oddAcross u (hvalue (M x - M₁ x) ∘ cutChart (Gs x) j) := by
    intro j
    refine one_chart h25_5 hg ha hh hs hm₁ hm (@measurable_cutChart Ω G₁ Gs hFm j)
      (@measurableSet_ok Ω G₁ (points b.U) K Gs hKcl hKm hFm hGs j) ?_
    filter_upwards [hKA, hs] with x hxK hxs hx
    have hAeq : points (A x) = points b.U \ K x := by
      rw [← hxK, Background.wall, Set.sdiff_sdiff_right_self]
      exact (inter_eq_self_of_subset_right hxs.2).symm
    obtain ⟨h1, h2, h3, h4, h5⟩ := bankChart_of_ok (hKcl x) hAeq (hGs x) hx
    have hfeq := cutChart_eqOn (Gs x) j
    refine ⟨h1, h2.congr hfeq, h3.congr hfeq.symm, h4.congr hfeq.symm, fun t ht L hL hLc => ?_⟩
    filter_upwards [h5 t ht L hL hLc, self_mem_nhdsWithin] with w hw hwr
    rwa [hfeq hwr]
  filter_upwards [ae_all_iff.2 hone, hKA, hs, hm₁.2.2.2.1, hm.2.2.2.1] with x hx hxK hxs hH₁ hH
    f R hR hfc hfi hfd hfB hbank
  have hBA : points (B x) ⊆ points (A x) := hxs.1
  have hBU : points (B x) ⊆ points b.U := hBA.trans hxs.2
  have hBo : IsOpen (points (B x)) := (B x).isOpen
  have hKO : K x ⊆ points b.U := by rw [← hxK]; exact sdiff_subset
  have hBK : Disjoint (points (B x)) (K x) := by
    rw [← hxK, Set.disjoint_left]
    exact fun z hz hzK => hzK.2 (hBA hz)
  -- the two means are harmonic where the union leaves the domain
  obtain ⟨g₁, hg₁, hr₁⟩ := hH₁
  obtain ⟨g₂, hg₂, hr₂⟩ := hH
  have hg₁' : Harmonic (points (B x)) g₁ := fun z hz => hg₁ z (hBA hz)
  have hr₁' : Represents (M₁ x) (points (B x)) g₁ := fun φ hφ => hr₁ φ (hφ.trans hBA)
  have hsub : ∀ z ∈ points (B x), hvalue (M x - M₁ x) z = g₂ z - g₁ z := fun z hz =>
    IGBlueprint.Lib.N27_3K1.hvalue_sub hBo hBU hg₂ hg₁' hr₂ hr₁' hz
  have hzero : ∀ t ∈ Ioo (-R) R,
      Tendsto (fun z => hvalue (M x - M₁ x) (f z)) (𝓝[H] (t : ℂ)) (𝓝 0) := by
    intro t ht
    refine tendsto_of_charts_half b.U.isOpen hKO (hKcl x) (hGs x) hfc hfi hfd hfB hbank hBK
      (fun j hj hjB u hu => ?_) ht
    refine oddAcross_congr (fun w hw => ?_) (hx j hj (hjB.congr (cutChart_eqOn _ j).symm) u hu)
    change hvalue _ (cutChart (Gs x) j w) = hvalue _ (j.map (Gs x) w)
    rw [cutChart_eqOn _ j (halfDisk_mono hu.2.le hw)]
  have hharm : Harmonic (halfDisk R) (fun z => g₂ (f z) - g₁ (f z)) := by
    intro z hz
    have hfa : AnalyticAt ℂ f z := hfd.analyticAt ((isOpen_halfDisk R).mem_nhds hz)
    have h2 := IGBlueprint.Lib.N4_1.harmonicAt_comp (hg₂ _ (hfB hz)) hfa
    have h1 := IGBlueprint.Lib.N4_1.harmonicAt_comp (hg₁' _ (hfB hz)) hfa
    exact h2.sub h1
  have hodd : ∀ ρ ∈ Ioo 0 R, oddAcross ρ (fun z => g₂ (f z) - g₁ (f z)) := by
    refine oddAcross_of_tendsto hR hharm fun t ht => ?_
    refine (hzero t ht).congr' ?_
    filter_upwards [halfDisk_mem_nhdsWithin (r := R) ht] with z hz
    exact hsub _ (hfB hz)
  intro ρ hρ
  refine oddAcross_congr (fun z hz => ?_) (hodd ρ hρ)
  have hzB := hfB (halfDisk_mono hρ.2.le hz)
  rw [IGBlueprint.Lib.N26_2.hvalue_eq hBo hBU hg₂ hr₂ hzB,
    IGBlueprint.Lib.N26_2.hvalue_eq hBo hBU hg₁' hr₁' hzB]

end Prob

end IGBlueprint.PrintedIV

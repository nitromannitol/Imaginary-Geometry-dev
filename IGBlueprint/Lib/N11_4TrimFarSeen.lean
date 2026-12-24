import IGBlueprint.Lib.N11_4TrimFarSideParts
import IGBlueprint.Lib.N11_4TrimRegionMarks

/-!
# Node 11.4: the common stretch of the far side is seen through the chart of the capped part

At a point `r` of the common stretch the alternative chord and the chord have the same point, and it is a boundary value of the chart `c` of the
capped part at one time `s.sign * t`, on the side `s` for both charts.  The point of the alternative chord gives `t`; a crosscut of the
half-plane which the closed cap does not cross gives the side of `t`; the two gates give the side of the time of the chord.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N11_4

open MeasureTheory Set Filter Topology Complex Metric
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg

private theorem seen_low_disc (c : ℝ) : {p : Sph | low c p} = pt '' Metric.ball (0 : ℂ) (Real.exp c) := by
  ext p
  induction p using OnePoint.rec with
  | infty =>
    constructor
    · rintro (h0 | ⟨h1, -⟩)
      · exact absurd h0 (OnePoint.infty_ne_coe 0)
      · exact absurd rfl h1
    · rintro ⟨w, -, e⟩
      exact absurd e (OnePoint.coe_ne_infty w)
  | coe z =>
    have : pt z ∈ pt '' Metric.ball (0 : ℂ) (Real.exp c) ↔ ‖z‖ < Real.exp c := by
      constructor
      · rintro ⟨w, hw, e⟩
        obtain rfl := OnePoint.coe_injective e
        exact mem_ball_zero_iff.1 hw
      · exact fun h => ⟨z, mem_ball_zero_iff.2 h, rfl⟩
    rw [show ((z : Sph)) = pt z from rfl, this]
    constructor
    · rintro (h0 | ⟨-, h1⟩)
      · rw [OnePoint.coe_injective h0, norm_zero]
        exact Real.exp_pos c
      · by_cases hz : z = 0
        · rw [hz, norm_zero]
          exact Real.exp_pos c
        exact (Real.log_lt_iff_lt_exp (norm_pos_iff.2 hz)).1 h1
    · intro h1
      by_cases hz : z = 0
      · exact Or.inl (congrArg pt hz)
      exact Or.inr ⟨OnePoint.coe_ne_infty z, (Real.log_lt_iff_lt_exp (norm_pos_iff.2 hz)).2 h1⟩

/-- The half-neighbourhood of an end is connected. -/
theorem isPreconnected_end_near (e : End) (d : ℝ) : IsPreconnected (e.near d) := by
  have h : ∀ p : Sph, e.turn (e.turn p) = p := fun p => by
    cases e
    · rfl
    · exact N3_2.exchange_exchange p
  have c : Continuous e.turn := by
    cases e
    · exact continuous_id
    · exact N17_2Rev.continuous_exchange
  have eq : e.near d = e.turn '' (pt '' Metric.ball (0 : ℂ) (Real.exp (-d))) := by
    rw [← seen_low_disc]
    apply Subset.antisymm
    · intro p hp
      exact ⟨e.turn p, hp, h p⟩
    · rintro _ ⟨q, hq, rfl⟩
      show low (-d) (e.turn (e.turn q))
      rw [h]; exact hq
  rw [eq]
  exact ((convex_ball _ _).isPreconnected.image _ OnePoint.continuous_coe.continuousOn).image _ c.continuousOn

/-! ### Boundary values of a chart -/

theorem seen_nebot (t : ℝ) : (𝓝[half] (realPt t)).NeBot :=
  mem_closure_iff_nhdsWithin_neBot.1 (N7_3Fin.realPt_mem t)

theorem nhdsWithin_half (z : ℂ) : 𝓝[half] (pt z) = map pt (𝓝[H] z) :=
  OnePoint.nhdsWithin_coe_image H z

theorem realPt_notMem_half (t : ℝ) : realPt t ∉ half := by
  rintro ⟨w, hw, e⟩
  have e' : w = (t : ℂ) := OnePoint.coe_injective e
  have h : 0 < w.im := hw
  rw [e', Complex.ofReal_im] at h
  exact lt_irrefl _ h

theorem tendsto_north : Tendsto (fun y : ℝ => pt (y * I)) atTop (𝓝[half] pole) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, (eventually_gt_atTop 0).mono fun y hy => ⟨_, show 0 < ((y : ℂ) * I).im by simpa using hy, rfl⟩⟩
  have h1 : Tendsto (fun y : ℝ => (y : ℂ) * I) atTop (coclosedCompact ℂ) := by
    rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    refine tendsto_abs_atTop_atTop.congr fun y => ?_
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  exact OnePoint.tendsto_coe_infty.comp h1

/-- A chart sends no point of the boundary of the half-plane into its region. -/
theorem out_of_region {f : SphereMap} {V : Region} (hf : Extended f half V) (hV : V ⊆ half) {u : Sph} (hu : u ∈ closure half)
    (hu' : u ∉ half) : f u ∉ V := by
  intro h
  obtain ⟨v, hv, e⟩ := hf.1.2.2.1.surjOn h
  have ne : v ≠ u := fun k => hu' (k ▸ hv)
  obtain ⟨Nv, Nu, ov, ou, vv, uu, d⟩ := t2_separation ne
  have o := isOpen_image_uniform hf hV (U := Nv ∩ half) inter_subset_right (ov.inter isOpen_half')
  have mem : f u ∈ f '' (Nv ∩ half) := ⟨v, ⟨vv, hv⟩, e⟩
  have c1 : Tendsto f (𝓝[half] u) (𝓝 (f u)) := (hf.2 u hu).mono_left (nhdsWithin_mono _ subset_closure)
  have : (𝓝[half] u).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hu
  obtain ⟨p, ⟨p1, p2⟩, p3⟩ := (((c1.eventually (o.mem_nhds mem)).and (mem_nhdsWithin_of_mem_nhds (ou.mem_nhds uu))).and
    (eventually_mem_nhdsWithin (a := u) (s := half))).exists
  obtain ⟨p', ⟨hp', hp'h⟩, e'⟩ := p1
  have : p' = p := hf.1.2.2.1.injOn hp'h p3 e'
  exact disjoint_left.1 d (this ▸ hp') p2

/-- The change of chart from `c` to `b` up to the line, when the boundary values of `c` avoid the image of the far point. -/
theorem chart_bmap {c b : SphereMap} {U V : Region} (hc : Extended c half V) (hb : Extended b half U) (hU : U ⊆ half)
    (VU : V ⊆ U) (hpole : ∀ x : ℝ, c (realPt x) ≠ b pole) :
    ∃ F : ℂ → ℂ, ContinuousOn F {z : ℂ | 0 ≤ z.im} ∧ InjOn F H ∧ MapsTo F H H ∧
      (∀ z : ℂ, 0 ≤ z.im → 0 ≤ (F z).im ∧ b (pt (F z)) = c (pt z)) ∧
      ∀ t : ℝ, Tendsto (InverseOn b half ∘ c) (𝓝[half] (realPt t)) (𝓝 (pt (F t))) := by
  have hV : V ⊆ half := VU.trans hU
  have hcm : MapsTo c half V := hc.1.2.2.1.mapsTo
  obtain ⟨φ, φc, φe, φh, φS, -⟩ := chart_change hb hU hc.2
    (fun z hz => hc.1.2.2.2.2 z hz.1 fun k => by
      obtain ⟨w, -, hw⟩ := hV (hcm hz.1)
      exact OnePoint.coe_ne_infty w (hw.trans k))
    (S := closure half) subset_rfl (fun q _ => eventually_mem_nhdsWithin.mono fun z hz => VU (hcm hz))
  have hsub : half ⊆ half ∩ c ⁻¹' U := fun p hp => ⟨hp, VU (hcm hp)⟩
  have dom : closure half ∪ (half ∩ c ⁻¹' U) = closure half := union_eq_left.2 (inter_subset_left.trans subset_closure)
  rw [dom] at φc φe
  have inH : ∀ z ∈ H, pt z ∈ half := fun z hz => ⟨z, hz, rfl⟩
  have cl : ∀ z : ℂ, 0 ≤ z.im → pt z ∈ closure half := fun z hz => N2_9.pt_mem_closure_half hz
  have val : ∀ z : ℂ, 0 ≤ z.im → pt (value (φ (pt z))) = φ (pt z) ∧ 0 ≤ (value (φ (pt z))).im := by
    intro z hz
    have ne : φ (pt z) ≠ pole := by
      rcases hz.lt_or_eq with h | h
      · intro k
        obtain ⟨w, -, hw⟩ := φh (hsub (inH z h))
        exact OnePoint.coe_ne_infty w (hw.trans k)
      · intro k
        have e : pt z = realPt z.re := by
          show pt z = pt ((z.re : ℝ) : ℂ)
          rw [← ofReal_of_im h.symm]
        have h1 := φe (cl z hz)
        rw [Function.comp_apply, k, e] at h1
        exact hpole _ h1.symm
    have mem := φS (cl z hz)
    revert ne mem
    induction φ (pt z) using OnePoint.rec with
    | infty => intro ne _; exact absurd rfl ne
    | coe w =>
      intro _ mem
      refine ⟨rfl, ?_⟩
      have : w ∈ closure H := by
        rw [OnePoint.isOpenEmbedding_coe.isInducing.closure_eq_preimage_closure_image]
        exact mem
      have e : closure H = {z : ℂ | 0 ≤ z.im} := Complex.closure_setOfPred_lt_im 0
      rw [e] at this
      exact this
  refine ⟨fun z => value (φ (pt z)), fun z hz => ?_, fun z hz w hw e => ?_, fun z hz => ?_, fun z hz => ?_, fun t => ?_⟩
  · have h2 : ContinuousWithinAt (fun z : ℂ => φ (pt z)) {z : ℂ | 0 ≤ z.im} z :=
      (φc _ (cl z hz)).comp OnePoint.continuous_coe.continuousWithinAt fun w hw => cl w hw
    have h3 : ContinuousAt value (φ (pt z)) := by
      rw [← (val z hz).1]; exact N1_1.continuousAt_value _
    exact ContinuousAt.comp_continuousWithinAt (f := fun z : ℂ => φ (pt z)) h3 h2
  · have hz' : (0:ℝ) ≤ z.im := le_of_lt hz
    have hw' : (0:ℝ) ≤ w.im := le_of_lt hw
    have e' : φ (pt z) = φ (pt w) := by rw [← (val z hz').1, ← (val w hw').1]; exact congrArg pt e
    have : c (pt z) = c (pt w) := by
      have h1 := φe (cl z hz')
      have h2 := φe (cl w hw')
      rw [Function.comp_apply] at h1 h2
      rw [← h1, ← h2, e']
    exact OnePoint.coe_injective (hc.1.2.2.1.injOn (inH z hz) (inH w hw) this)
  · obtain ⟨w, hw, e⟩ := φh (hsub (inH z hz))
    show value (φ (pt z)) ∈ H
    rw [← e]; exact hw
  · refine ⟨(val z hz).2, ?_⟩
    rw [(val z hz).1]
    exact φe (cl z hz)
  · have ev : InverseOn b half ∘ c =ᶠ[𝓝[half] (realPt t)] φ := by
      refine eventually_mem_nhdsWithin.mono fun p hp => ?_
      show InverseOn b half (c p) = φ p
      have eq : b (φ p) = c p := φe (subset_closure hp)
      have mh : φ p ∈ half := φh (hsub hp)
      rw [← eq]
      have sp := Classical.epsilon_spec (p := fun q => q ∈ half ∧ b q = b (φ p)) ⟨φ p, mh, rfl⟩
      exact hb.1.2.2.1.injOn sp.1 mh sp.2
    have h1 : Tendsto φ (𝓝[half] (realPt t)) (𝓝 (φ (realPt t))) :=
      (φc _ (N7_3Fin.realPt_mem t)).mono_left (nhdsWithin_mono _ subset_closure)
    have e : pt (value (φ (pt (t : ℂ)))) = φ (realPt t) := (val (t : ℂ) (by simp)).1
    show Tendsto _ _ (𝓝 (pt (value (φ (pt (t : ℂ))))))
    rw [e]
    exact h1.congr' ev.symm

/-! ### Crosscuts -/

/-- A part of the half-plane off a crosscut which touches the line between the ends of the crosscut is bounded, and it reaches the line only
between those ends. -/
theorem cross_bounded {γ : ℝ → ℂ} (hγ : CrossArc γ) {M : Set ℂ} (hM : IsPreconnected M) (hMs : M ⊆ H \ γ '' Icc 0 1) {x0 : ℝ}
    (hx : x0 ∈ uIoo (γ 0).re (γ 1).re) (hxM : (x0 : ℂ) ∈ closure M) :
    ∃ W : Set ℂ, IsOpen W ∧ M ⊆ W ∧ W ⊆ H \ γ '' Icc 0 1 ∧ Bornology.IsBounded W ∧
      (∀ y : ℝ, (y : ℂ) ∈ closure W → (y : ℂ) ∉ γ '' Icc 0 1 → y ∈ uIcc (γ 0).re (γ 1).re) ∧
      ∀ P : Set ℂ, IsPreconnected P → P ⊆ H \ γ '' Icc 0 1 → (P ∩ W).Nonempty → P ⊆ W := by
  set A := γ '' Icc (0 : ℝ) 1 with hA
  have Ac : IsCompact A := isCompact_Icc.image_of_continuousOn hγ.cont
  have Ho : IsOpen H := N1_1.isOpen_H
  have Oo : IsOpen (H \ A) := Ho.sdiff Ac.isClosed
  obtain ⟨m0, hm0⟩ : M.Nonempty := closure_nonempty_iff.1 ⟨_, hxM⟩
  set W := connectedComponentIn (H \ A) m0 with hW
  have Wo : IsOpen W := Oo.connectedComponentIn
  have MW : M ⊆ W := hM.subset_connectedComponentIn hm0 hMs
  have WO : W ⊆ H \ A := connectedComponentIn_subset _ _
  -- the far region
  obtain ⟨R0, R00, hR0⟩ := Ac.isBounded.exists_pos_norm_lt
  set Far : Set ℂ := {w : ℂ | 0 ≤ w.im ∧ R0 < ‖w‖} with hFar
  set S : Set ℂ := {w : ℂ | 0 ≤ w.im} \ A with hS
  have FarS : Far ⊆ S := fun w hw => ⟨hw.1, fun k => (hw.2.trans (hR0 w k)).false⟩
  have Fpc : IsPathConnected Far := by
    have e : Far = (fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * I)) '' (Ioi R0 ×ˢ Icc 0 Real.pi) := by
      apply Subset.antisymm
      · intro w hw
        refine ⟨(‖w‖, Complex.arg w), ⟨hw.2, Complex.arg_nonneg_iff.2 hw.1, Complex.arg_le_pi w⟩, ?_⟩
        exact Complex.norm_mul_exp_arg_mul_I w
      · rintro _ ⟨⟨r, θ⟩, ⟨hr, hθ⟩, rfl⟩
        have r0 : 0 < r := R00.trans hr
        refine ⟨?_, ?_⟩
        · show 0 ≤ ((r : ℂ) * Complex.exp ((θ : ℂ) * I)).im
          rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
          exact mul_nonneg r0.le (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)
        · show R0 < ‖(r : ℂ) * Complex.exp ((θ : ℂ) * I)‖
          rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg r0.le]
          exact hr
    rw [e]
    have : IsPathConnected (Ioi R0 ×ˢ Icc (0 : ℝ) Real.pi) :=
      ((convex_Ioi R0).prod (convex_Icc 0 Real.pi)).isPathConnected ⟨(R0 + 1, 0), by simp [Real.pi_pos.le]⟩
    exact this.image (by fun_prop)
  set R := R0 + 1 with hR
  have top : (R : ℂ) * I ∈ Far := by
    refine ⟨by simp [hR]; linarith, ?_⟩
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  have htop : ∀ t ∈ Icc (0 : ℝ) 1, (γ t).im < R := fun t ht =>
    ((Complex.im_le_norm _).trans_lt (hR0 _ (mem_image_of_mem γ ht))).trans (by linarith)
  have nofar : ∀ w ∈ Far, ¬ JoinedIn S (x0 : ℂ) w := fun w hw hj =>
    not_joined_far hγ hx htop (hj.trans ((Fpc.joinedIn w hw _ top).mono FarS))
  -- `x0` is off the arc
  have x0A : (x0 : ℂ) ∉ A := by
    rintro ⟨t, ht, e⟩
    have im0 : (γ t).im = 0 := by rw [e, Complex.ofReal_im]
    have ht' : t = 0 ∨ t = 1 := by
      rcases ht.1.lt_or_eq with h0 | h0
      · rcases ht.2.lt_or_eq with h1 | h1
        · exact absurd (hγ.inner t ⟨h0, h1⟩) (by rw [im0]; exact lt_irrefl _)
        · exact Or.inr h1
      · exact Or.inl h0.symm
    have re : (γ t).re = x0 := by rw [e, Complex.ofReal_re]
    have h1 : min (γ 0).re (γ 1).re < x0 := hx.1
    have h2 : x0 < max (γ 0).re (γ 1).re := hx.2
    rcases ht' with rfl | rfl <;> rw [re] at h1 h2 <;> rcases min_choice x0 (γ 1).re with m | m <;>
      rcases min_choice (γ 0).re x0 with m' | m' <;> rcases max_choice x0 (γ 1).re with n | n <;>
      rcases max_choice (γ 0).re x0 with n' | n' <;>
      first
        | (rw [m] at h1; linarith [min_le_left x0 (γ 1).re, min_le_right x0 (γ 1).re, le_max_left x0 (γ 1).re, le_max_right x0 (γ 1).re])
        | (rw [n'] at h2; linarith [min_le_left (γ 0).re x0, le_max_right (γ 0).re x0])
  -- half discs
  have halfdisc : ∀ y : ℝ, (y : ℂ) ∉ A → ∃ δ > 0, ball (y : ℂ) δ ∩ {w : ℂ | 0 ≤ w.im} ⊆ S ∧ ball (y : ℂ) δ ∩ H ⊆ H \ A ∧
      ∀ m ∈ ball (y : ℂ) δ ∩ H, JoinedIn S (y : ℂ) m := by
    intro y hy
    obtain ⟨δ, δ0, hδ⟩ := Metric.isOpen_iff.1 Ac.isClosed.isOpen_compl _ hy
    have s1 : ball (y : ℂ) δ ∩ {w : ℂ | 0 ≤ w.im} ⊆ S := fun w hw => ⟨hw.2, hδ hw.1⟩
    refine ⟨δ, δ0, s1, fun w hw => ⟨hw.2, hδ hw.1⟩, fun m hm => ?_⟩
    have cv : Convex ℝ (ball (y : ℂ) δ ∩ {w : ℂ | 0 ≤ w.im}) := (convex_ball _ _).inter (convex_halfSpace_im_ge 0)
    have y0 : (y : ℂ) ∈ ball (y : ℂ) δ ∩ {w : ℂ | 0 ≤ w.im} := ⟨mem_ball_self δ0, by simp⟩
    exact ((cv.isPathConnected ⟨_, y0⟩).joinedIn _ y0 m ⟨hm.1, le_of_lt (show 0 < m.im from hm.2)⟩).mono s1
  have WS : W ⊆ S := fun w hw => ⟨le_of_lt (show 0 < w.im from (WO hw).1), (WO hw).2⟩
  have toW : ∀ w ∈ W, JoinedIn S (x0 : ℂ) w := by
    obtain ⟨δ, δ0, -, s2, s3⟩ := halfdisc x0 x0A
    obtain ⟨m, mM, md⟩ := Metric.mem_closure_iff.1 hxM δ δ0
    have mB : m ∈ ball (x0 : ℂ) δ ∩ H := ⟨by rw [mem_ball, dist_comm]; exact md, (hMs mM).1⟩
    have Wpc : IsPathConnected W :=
      (Wo.isConnected_iff_isPathConnected).1 ⟨⟨m0, MW hm0⟩, isPreconnected_connectedComponentIn⟩
    exact fun w hw => (s3 m mB).trans ((Wpc.joinedIn m (MW mM) w hw).mono WS)
  have Wb : Bornology.IsBounded W := by
    refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := R0)).subset fun w hw => ?_
    rw [mem_closedBall_zero_iff]
    by_contra h
    exact nofar w ⟨le_of_lt (show 0 < w.im from (WO hw).1), not_le.1 h⟩ (toW w hw)
  refine ⟨W, Wo, MW, WO, Wb, fun y hy hyA => ?_, fun P hP sub ⟨q, qP, qW⟩ => ?_⟩
  swap
  · rw [hW, connectedComponentIn_eq (hW ▸ qW)]
    exact hP.subset_connectedComponentIn qP sub
  by_contra hyu
  obtain ⟨δ, δ0, s1, s2, s3⟩ := halfdisc y hyA
  obtain ⟨m, mW, md⟩ := Metric.mem_closure_iff.1 hy δ δ0
  have mB : m ∈ ball (y : ℂ) δ ∩ H := ⟨by rw [mem_ball, dist_comm]; exact md, (WO mW).1⟩
  have x0y : JoinedIn S (x0 : ℂ) (y : ℂ) := (toW m mW).trans (s3 m mB).symm
  -- along the line, away from the ends
  have line : ∀ I' : Set ℝ, Convex ℝ I' → (∀ t ∈ I', t ∉ uIcc (γ 0).re (γ 1).re) → y ∈ I' → ∀ z ∈ I', R0 < |z| → False := by
    intro I' cv out yI z zI hz
    have sub : (fun t : ℝ => (t : ℂ)) '' I' ⊆ S := by
      rintro _ ⟨t, ht, rfl⟩
      refine ⟨by simp, ?_⟩
      rintro ⟨u, hu, e⟩
      have im0 : (γ u).im = 0 := by rw [e, Complex.ofReal_im]
      have ht' : u = 0 ∨ u = 1 := by
        rcases hu.1.lt_or_eq with h0 | h0
        · rcases hu.2.lt_or_eq with h1 | h1
          · exact absurd (hγ.inner u ⟨h0, h1⟩) (by rw [im0]; exact lt_irrefl _)
          · exact Or.inr h1
        · exact Or.inl h0.symm
      have re : (γ u).re = t := by rw [e, Complex.ofReal_re]
      refine out t ht (re ▸ ?_)
      rcases ht' with rfl | rfl
      · exact left_mem_uIcc
      · exact right_mem_uIcc
    have pc : IsPathConnected ((fun t : ℝ => (t : ℂ)) '' I') :=
      (cv.isPathConnected ⟨y, yI⟩).image Complex.continuous_ofReal
    have far : (z : ℂ) ∈ Far := ⟨by simp, by rwa [Complex.norm_real, Real.norm_eq_abs]⟩
    exact nofar _ far (x0y.trans ((pc.joinedIn _ (mem_image_of_mem _ yI) _ (mem_image_of_mem _ zI)).mono sub))
  rw [uIcc, mem_Icc, not_and_or, not_le, not_le] at hyu
  rcases hyu with h | h
  · refine line (Iio (min (γ 0).re (γ 1).re)) (convex_Iio _) (fun t ht k => (not_le.2 ht) k.1) h
      (min y (-(R0 + 1))) (lt_of_le_of_lt (min_le_left _ _) h) ?_
    have h1 : min y (-(R0 + 1)) ≤ -(R0 + 1) := min_le_right _ _
    rw [abs_of_neg (by linarith)]; linarith
  · refine line (Ioi (max (γ 0).re (γ 1).re)) (convex_Ioi _) (fun t ht k => (not_le.2 ht) k.2) h
      (max y (R0 + 1)) (lt_of_lt_of_le h (le_max_left _ _)) ?_
    have h1 : R0 + 1 ≤ max y (R0 + 1) := le_max_right _ _
    rw [abs_of_pos (by linarith)]; linarith

/-- A connected set with the image of the far point which meets neither the crosscut nor the line between its ends does not meet what is under
the crosscut. -/
theorem cross_cap {a : SphereMap} {V : Region} (ha : Extended a half V) (hV : V ⊆ half) {γ : ℝ → ℂ} (hγ : CrossArc γ)
    {K : Set Sph} (hK : IsPreconnected K) (hpole : a pole ∈ K) (hγK : ∀ t ∈ Icc (0 : ℝ) 1, a (pt (γ t)) ∉ K)
    (hreal : ∀ y ∈ uIcc (γ 0).re (γ 1).re, a (realPt y) ∉ K) {M : Set ℂ} (hM : IsPreconnected M) (hMs : M ⊆ H \ γ '' Icc 0 1)
    {x0 : ℝ} (hx : x0 ∈ uIoo (γ 0).re (γ 1).re) (hxM : (x0 : ℂ) ∈ closure M) :
    ∀ q ∈ closure ((fun w => a (pt w)) '' M), q ∉ K := by
  obtain ⟨W, Wo, MW, WO, Wb, Wy, Wmax⟩ := cross_bounded hγ hM hMs hx hxM
  set g : ℂ → Sph := fun w => a (pt w) with hg
  have clW : closure W ⊆ {z : ℂ | 0 ≤ z.im} := closure_minimal (fun w hw => le_of_lt (show 0 < w.im from (WO hw).1))
    (isClosed_le continuous_const Complex.continuous_im)
  have gc : ContinuousOn g (closure W) :=
    ha.2.comp OnePoint.continuous_coe.continuousOn fun w hw => N2_9.pt_mem_closure_half (clW hw)
  have cpt : IsCompact (g '' closure W) := Wb.isCompact_closure.image_of_continuousOn gc
  have Wh : pt '' W ⊆ half := image_mono fun w hw => (WO hw).1
  have op : IsOpen (g '' W) := by
    have e : g '' W = a '' (pt '' W) := (image_image a pt W).symm
    rw [e]
    exact isOpen_image_uniform ha hV Wh (OnePoint.isOpenMap_coe _ Wo)
  have claim : ∀ w ∈ closure W, g w ∈ K → w ∈ W := by
    intro w hw hk
    have wA : w ∉ γ '' Icc (0 : ℝ) 1 := by
      rintro ⟨t, ht, rfl⟩
      exact hγK t ht hk
    rcases (show 0 ≤ w.im from clW hw).lt_or_eq with h | h
    · have Oo : IsOpen (H \ γ '' Icc (0 : ℝ) 1) :=
        N1_1.isOpen_H.sdiff (isCompact_Icc.image_of_continuousOn hγ.cont).isClosed
      obtain ⟨δ, δ0, hδ⟩ := Metric.isOpen_iff.1 Oo w ⟨h, wA⟩
      obtain ⟨m, mW, md⟩ := Metric.mem_closure_iff.1 hw δ δ0
      have mB : m ∈ ball w δ := by rw [mem_ball, dist_comm]; exact md
      exact Wmax _ (convex_ball _ _).isPreconnected hδ ⟨m, mB, mW⟩ (mem_ball_self δ0)
    · have e : w = (w.re : ℂ) := ofReal_of_im h.symm
      have := Wy w.re (e ▸ hw) (e ▸ wA)
      refine absurd ?_ (hreal _ this)
      have : g w = a (realPt w.re) := by
        show a (pt w) = a (pt (w.re : ℂ))
        rw [← e]
      exact this ▸ hk
  intro q hq hqK
  have q1 : q ∈ g '' closure W :=
    closure_minimal (image_mono (MW.trans subset_closure)) cpt.isClosed hq
  have mem : ∀ z ∈ closure W, g z ∈ K → g z ∈ g '' W := fun z hz hk => mem_image_of_mem g (claim z hz hk)
  have cover : K ⊆ g '' W ∪ (g '' closure W)ᶜ := by
    intro k hk
    by_cases h : k ∈ g '' closure W
    · obtain ⟨z, hz, rfl⟩ := h
      exact Or.inl (mem z hz hk)
    · exact Or.inr h
  have KW : K ⊆ g '' W := by
    refine hK.subset_left_of_subset_union op cpt.isClosed.isOpen_compl
      (disjoint_compl_right_iff_subset.2 (image_mono subset_closure)) cover ?_
    obtain ⟨z, hz, rfl⟩ := q1
    exact ⟨g z, hqK, mem z hz hqK⟩
  obtain ⟨w, hw, e⟩ := KW hpole
  exact out_of_region ha hV N4_5.pole_mem_closure_half (fun k => by
    obtain ⟨u, -, hu⟩ := k
    exact OnePoint.coe_ne_infty u hu) (e ▸ ha.1.2.2.1.mapsTo (Wh (mem_image_of_mem pt hw)))

/-! ### Semicircles -/

/-- The upper semicircle with the diameter `[p, q]`, from the larger end. -/
def semiArc (p q t : ℝ) : ℂ := ((p + q) / 2 : ℝ) + ((|p - q| / 2 : ℝ) : ℂ) * Complex.exp (((Real.pi * t : ℝ) : ℂ) * I)

theorem semiArc_im (p q t : ℝ) : (semiArc p q t).im = |p - q| / 2 * Real.sin (Real.pi * t) := by
  rw [semiArc, Complex.add_im, Complex.ofReal_im, zero_add, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

theorem semiArc_norm (p q t : ℝ) : ‖semiArc p q t - (((p + q) / 2 : ℝ) : ℂ)‖ = |p - q| / 2 := by
  rw [semiArc, add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]

theorem semiArc_zero (p q : ℝ) : semiArc p q 0 = (max p q : ℝ) := by
  rw [semiArc, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one, ← Complex.ofReal_add]
  congr 1
  rcases le_total p q with h | h
  · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.2 h)]; ring
  · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.2 h)]; ring

theorem semiArc_one (p q : ℝ) : semiArc p q 1 = (min p q : ℝ) := by
  rw [semiArc, mul_one, Complex.exp_pi_mul_I, mul_neg_one, ← sub_eq_add_neg, ← Complex.ofReal_sub]
  congr 1
  rcases le_total p q with h | h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.2 h)]; ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.2 h)]; ring

/-- The image of a semicircle by a change of chart which is real at its two ends is a crosscut. -/
theorem cross_semi {F : ℂ → ℂ} (Fc : ContinuousOn F {z : ℂ | 0 ≤ z.im}) (Fm : MapsTo F H H)
    (Fim : ∀ z : ℂ, 0 ≤ z.im → 0 ≤ (F z).im) {p q : ℝ} (hpq : p ≠ q) (hp : (F p).im = 0) (hq : (F q).im = 0) :
    CrossArc (F ∘ semiArc p q) ∧ uIcc ((F ∘ semiArc p q) 0).re ((F ∘ semiArc p q) 1).re = uIcc (F p).re (F q).re ∧
      uIoo ((F ∘ semiArc p q) 0).re ((F ∘ semiArc p q) 1).re = uIoo (F p).re (F q).re := by
  have r0 : 0 < |p - q| / 2 := by
    have : 0 < |p - q| := abs_pos.2 (sub_ne_zero.2 hpq)
    positivity
  have up : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ (semiArc p q t).im := fun t ht => by
    rw [semiArc_im]
    exact mul_nonneg r0.le (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le ht.1)
      (by nlinarith [Real.pi_pos, ht.2]))
  have inner : ∀ t ∈ Ioo (0 : ℝ) 1, semiArc p q t ∈ H := fun t ht => by
    show 0 < (semiArc p q t).im
    rw [semiArc_im]
    exact mul_pos r0 (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ht.1) (by nlinarith [Real.pi_pos, ht.2]))
  have maxr : (F (semiArc p q 0)).im = 0 := by
    rw [semiArc_zero]
    rcases max_choice p q with h | h <;> rw [h] <;> assumption
  have minr : (F (semiArc p q 1)).im = 0 := by
    rw [semiArc_one]
    rcases min_choice p q with h | h <;> rw [h] <;> assumption
  refine ⟨⟨?_, fun t ht => Fim _ (up t ht), fun t ht => Fm (inner t ht), maxr, minr⟩, ?_, ?_⟩
  · refine Fc.comp (Continuous.continuousOn ?_) up
    unfold semiArc
    fun_prop
  · rw [Function.comp_apply, Function.comp_apply, semiArc_zero, semiArc_one]
    rcases le_total p q with h | h
    · rw [max_eq_right h, min_eq_left h, uIcc_comm]
    · rw [max_eq_left h, min_eq_right h]
  · rw [Function.comp_apply, Function.comp_apply, semiArc_zero, semiArc_one]
    rcases le_total p q with h | h
    · rw [max_eq_right h, min_eq_left h, uIoo_comm]
    · rw [max_eq_left h, min_eq_right h]

/-- A point of the diameter is in the closure of the half disc. -/
theorem mem_closure_halfDisc {m u ρ : ℝ} (ρ0 : 0 < ρ) (hu : |u - m| ≤ ρ) : (u : ℂ) ∈ closure (H ∩ ball (m : ℂ) ρ) := by
  have lim : Tendsto (fun η : ℝ => ((1 - η : ℝ) : ℂ) * (u : ℂ) + (η : ℂ) * ((m : ℂ) + (ρ / 2 : ℝ) * I)) (𝓝[>] 0) (𝓝 (u : ℂ)) := by
    have c : Continuous fun η : ℝ => ((1 - η : ℝ) : ℂ) * (u : ℂ) + (η : ℂ) * ((m : ℂ) + (ρ / 2 : ℝ) * I) := by fun_prop
    have := (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa using this
  refine mem_closure_of_tendsto lim ?_
  have lt1 : ∀ᶠ η : ℝ in 𝓝[>] 0, η < 1 := nhdsWithin_le_nhds (Iio_mem_nhds one_pos)
  filter_upwards [lt1, self_mem_nhdsWithin] with η h1 h0
  have h0' : 0 < η := h0
  refine ⟨?_, ?_⟩
  · show 0 < (((1 - η : ℝ) : ℂ) * (u : ℂ) + (η : ℂ) * ((m : ℂ) + (ρ / 2 : ℝ) * I)).im
    have e : (((1 - η : ℝ) : ℂ) * (u : ℂ) + (η : ℂ) * ((m : ℂ) + (ρ / 2 : ℝ) * I)).im = η * (ρ / 2) := by
      simp [Complex.mul_im, Complex.add_im]
    rw [e]
    exact mul_pos h0' (half_pos ρ0)
  · rw [mem_ball, dist_eq_norm]
    have e : ((1 - η : ℝ) : ℂ) * (u : ℂ) + (η : ℂ) * ((m : ℂ) + (ρ / 2 : ℝ) * I) - (m : ℂ) =
        (((1 - η) * (u - m) : ℝ) : ℂ) + ((η * (ρ / 2) : ℝ) : ℂ) * I := by
      push_cast; ring
    rw [e]
    refine lt_of_le_of_lt (norm_add_le _ _) ?_
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
      abs_of_pos (show 0 < 1 - η by linarith), abs_of_pos (mul_pos h0' (half_pos ρ0))]
    nlinarith [mul_le_mul_of_nonneg_left hu (show 0 ≤ 1 - η by linarith), mul_pos h0' ρ0]

/-! ### The common stretch seen through `c` -/

variable {J₀ J₁ : Junction} {κ : Shape} {r₀ r₁ : Side → ℝ} {ρ : Side → Sph → ℝ} {N₀ : ℕ} {B₀ : ℝ}
  {phys : (ℝ × ℝ) × Key × Key → Fin 2 → ℂ → Sph} {W : (ℝ × ℝ) × Key → Fin 2 → ℂ → Sph} {x₀ x : MidChord} {R : MidRec → Curve}
  {Φ : MidRec → SphereMap} {s : Side} {c : SphereMap} {V : Region} {rc rg : ℝ} {F : Finset ℝ}

/-- Up to the end of the near stretch the side of the alternative chord is off the closed cap of the far end. -/
theorem near_off_cap (E : MidChord.Ends J₀ J₁) (hκ₀ : J₀.allows κ) (hroom : J₀.LabelRoom κ)
    (h : TrimAltSetup J₀ J₁ κ r₀ r₁ ρ N₀ B₀ phys W x₀ R Φ) (ok : x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀) (hs : HalfFlanks x)
    (arc : CompletionArc J₀ J₁ κ R x) (near : NearSideAt J₀ J₁ κ phys Φ x s rc rg F) :
    ∀ y, 0 ≤ y → y ≤ rg →
      midF J₁ κ Φ (trim J₀ J₁ κ x) (realPt (s.sign * y)) ∉ closure (J₁.e.near (x.D₁ - 9 / 2 * J₁.L)) := by
  intro y y0 yg hcap
  obtain ⟨rc0, rcg, -, hcross, -, hnw, -, -⟩ := near
  obtain ⟨rc', rc'0, -, hcross', hafter⟩ := near_cross E hκ₀ hroom h ok hs arc s
  have le : rc ≤ rc' := by
    by_contra k
    rw [not_le] at k
    obtain ⟨r, hr, rF⟩ := ((Ioo_infinite k).sdiff F.finite_toSet).nonempty
    exact hafter r hr.1 (hcross r (rc'0.le.trans hr.1.le) hr.2 rF).1
  have mem : midF J₁ κ Φ (trim J₀ J₁ κ x) (realPt (s.sign * y)) ∈ nearWin J₀ κ (trim J₀ J₁ κ x) := by
    rcases lt_or_ge y rc with k | k
    · exact (hcross' y y0 (k.trans_le le)).2.1
    · exact hnw y k yg
  have hL := E.ok₁.pos
  have h5 : midF J₁ κ Φ (trim J₀ J₁ κ x) (realPt (s.sign * y)) ∈ J₁.e.near (x.D₁ - 5 * J₁.L) :=
    closure_near_subset J₁.e (by linarith) hcap
  have off := box_off_le E.ok₁ κ
  have ap := ok.apart
  have sc := E.scale
  unfold MidChord.height₀ MidChord.height₁ at ap
  unfold nearWin at mem
  refine near_disjoint (e := J₀.e) (e' := J₁.e) ?_ E.other mem h5
  have e1 : (trim J₀ J₁ κ x).1.1 = x.D₀ := rfl
  rw [e1]
  linarith

theorem seen_core (E : MidChord.Ends J₀ J₁) (hκ₀ : J₀.allows κ) (hroom : J₀.LabelRoom κ)
    (h : TrimAltSetup J₀ J₁ κ r₀ r₁ ρ N₀ B₀ phys W x₀ R Φ) (ok : x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀) (hs : HalfFlanks x)
    (first : FirstChartAt J₀ J₁ κ phys Φ x s c V) {r : ℝ} (r0 : 0 < r)
    (hlow : ∀ y, 0 ≤ y → y ≤ r →
      midF J₁ κ Φ (trim J₀ J₁ κ x) (realPt (s.sign * y)) ∉ closure (J₁.e.near (x.D₁ - 9 / 2 * J₁.L)))
    (hcl : midF J₁ κ Φ (trim J₀ J₁ κ x) (realPt (s.sign * r)) ∈ closure (capPart J₀ J₁ κ phys x))
    (hev : ∀ᶠ w in 𝓝[half] (realPt (s.sign * r)), midF J₁ κ Φ (trim J₀ J₁ κ x) w ∈ capPart J₀ J₁ κ phys x)
    (hoff : ∀ i, midF J₁ κ Φ (trim J₀ J₁ κ x) (realPt (s.sign * r)) ∉ phys (x.key J₀ J₁ κ) i '' transverse) :
    ∃ t w : ℝ, 0 < t ∧ 0 < w ∧ Seen c (midF J₁ κ Φ (trim J₀ J₁ κ x)) (s.sign * t) (s.sign * r) ∧
      Seen c x.d.f (s.sign * t) (s.sign * w) := by
  have σσ : s.sign * s.sign = 1 := by cases s <;> simp [Side.sign]
  have σa : |s.sign| = 1 := by cases s <;> simp [Side.sign]
  have σ0 : s.sign ≠ 0 := by cases s <;> simp [Side.sign]
  obtain ⟨hc, cpole, ha, Vh, capV, a0, d0, -⟩ := first
  set σ := s.sign with hσ
  set a := midF J₁ κ Φ (trim J₀ J₁ κ x) with haa
  set C := capPart J₀ J₁ κ phys x with hC
  set K : Set Sph := closure (J₁.e.near (x.D₁ - 9 / 2 * J₁.L)) with hK
  set T₀ : Set Sph := ⋃ i, phys (x.key J₀ J₁ κ) i '' transverse with hT₀
  have Ch : C ⊆ half := capV.trans Vh
  have dgood := ok.good
  have hd : Extended x.d.f half x.d.region := dgood.2.1
  have dh : x.d.region ⊆ half := dgood.2.2
  have Cd : C ⊆ x.d.region := (connectedComponentIn_subset _ _).trans sdiff_subset
  have Coff : ∀ q ∈ C, q ∉ T₀ ∪ K := fun q hq => (connectedComponentIn_subset _ _ hq).2
  have gates := h.gates x ok hs
  have tsub : transverse ⊆ withRails := fun z hz => hz.1
  have T₀c : IsClosed T₀ :=
    (isCompact_iUnion fun i => transverse_compact.image_of_continuousOn ((gates.clear i).cont.mono tsub)).isClosed
  -- the cap
  have nearo : IsOpen (J₁.e.near (x.D₁ - 9 / 2 * J₁.L)) := by
    have := (isOpen_nearFam J₁.e 0).preimage (Continuous.prodMk (continuous_const (y := x.D₁ - 9 / 2 * J₁.L)) (continuous_id (X := Sph)))
    simpa using this
  have Kpre : IsPreconnected K := (isPreconnected_end_near _ _).closure
  set G : Sph := J₁.e.turn (pt 0) with hG
  have Gn : G ∈ J₁.e.near (x.D₁ - 9 / 2 * J₁.L) := Or.inl (turn_turn_zero J₁.e)
  have hn := h.normal x ok hs
  have apole : a pole = G :=
    (farAlt_start_goal (J₀ := J₀) (J₁ := J₁) (κ := κ) (ρ := ρ) (q₀ := r₀) (r₁ := r₁) (N := 0) (R := R (trim J₀ J₁ κ x)) (Φ := Φ) ok hn).2
  have dpole : x.d.f pole = G := ok.goal
  have aK : a pole ∈ K := apole ▸ subset_closure Gn
  have Gnot : G ∉ closure C := by
    intro k
    obtain ⟨q, q1, q2⟩ := mem_closure_iff.1 k _ nearo Gn
    exact Coff q q2 (Or.inr (subset_closure q1))
  have cbd : ∀ t : ℝ, c (realPt t) ∈ closure C := fun t =>
    ((hc.2 _ (N7_3Fin.realPt_mem t)).mono subset_closure).mem_closure (N7_3Fin.realPt_mem t) hc.1.2.2.1.mapsTo
  have cne : ∀ t : ℝ, c (realPt t) ≠ G := fun t e => Gnot (e ▸ cbd t)
  -- the two changes of chart
  obtain ⟨Fa, Fac, Fai, Fam, Faeq, Falim⟩ := chart_bmap hc ha Vh capV (fun t => apole ▸ cne t)
  obtain ⟨Fd, Fdc, Fdi, Fdm, Fdeq, Fdlim⟩ := chart_bmap hc hd dh Cd (fun t => dpole ▸ cne t)
  have uniq : ∀ {b : SphereMap} {F : ℂ → ℂ},
      (∀ t : ℝ, Tendsto (InverseOn b half ∘ c) (𝓝[half] (realPt t)) (𝓝 (pt (F t)))) →
      ∀ t y : ℝ, Seen c b t y → F t = y := by
    intro b F hF t y hy
    have := seen_nebot t
    exact OnePoint.coe_injective (tendsto_nhds_unique (hF t) hy)
  have Fa0 : Fa 0 = 0 := by simpa using uniq Falim 0 0 a0
  have Fd0 : Fd 0 = 0 := by simpa using uniq Fdlim 0 0 d0
  have realim : ∀ t : ℝ, (0 : ℝ) ≤ ((t : ℂ)).im := fun t => by simp
  have c0a : c (realPt 0) = a (realPt 0) := by
    have := (Faeq ((0 : ℝ) : ℂ) (realim 0)).2
    rw [Complex.ofReal_zero, Fa0] at this
    simpa [realPt] using this.symm
  have c0d : c (realPt 0) = x.d.f (realPt 0) := by
    have := (Fdeq ((0 : ℝ) : ℂ) (realim 0)).2
    rw [Complex.ofReal_zero, Fd0] at this
    simpa [realPt] using this.symm
  have c0K : c (realPt 0) ∉ K := by
    rw [c0a]
    have := hlow 0 le_rfl r0.le
    rwa [mul_zero] at this
  have c0T : c (realPt 0) ∉ T₀ := by
    intro mem
    obtain ⟨i, z, hz, e⟩ := mem_iUnion.1 mem
    by_cases hr : z ∈ rect
    · have h1 := (gates.clear i).maps hr
      rw [e, c0d] at h1
      exact out_of_region hd dh (N7_3Fin.realPt_mem 0) (realPt_notMem_half 0) h1
    · exact ((gates.clear i).off z ⟨tsub hz, hr⟩).2.2 0 (mem_insert _ _) (e.trans c0d)
  have c0 : c (realPt 0) ∉ T₀ ∪ K := fun k => k.elim c0T c0K
  -- near the tip the boundary values of `c` are off the two regions
  have cc : Continuous fun t : ℝ => c (realPt t) :=
    hc.2.comp_continuous (OnePoint.continuous_coe.comp Complex.continuous_ofReal) N7_3Fin.realPt_mem
  obtain ⟨ε, ε0, hε⟩ := Metric.isOpen_iff.1 ((T₀c.union isClosed_closure).isOpen_compl.preimage cc) 0 c0
  have near0 : ∀ t : ℝ, |t| < ε → c (realPt t) ∉ T₀ ∪ K := fun t ht => hε (by simpa using ht)
  have grow : ∀ (Ω : Set Sph), IsOpen Ω → (∀ M, IsPreconnected M → M ⊆ Ω \ (T₀ ∪ K) → (M ∩ C).Nonempty → M ⊆ C) →
      ∀ q : Sph, q ∈ closure C → q ∉ T₀ ∪ K → q ∈ Ω → q ∈ C := by
    intro Ω Ωo g q q1 q2 q3
    have hloc : LocallyConnectedSpace Sph := inferInstance
    have o : IsOpen (connectedComponentIn (Ω \ (T₀ ∪ K)) q) := (Ωo.sdiff (T₀c.union isClosed_closure)).connectedComponentIn
    have qm : q ∈ connectedComponentIn (Ω \ (T₀ ∪ K)) q := mem_connectedComponentIn ⟨q3, q2⟩
    exact g _ isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _) (mem_closure_iff.1 q1 _ o qm) qm
  have Cne : C.Nonempty := by
    have := (mem_closure_iff_nhdsWithin_neBot.1 (N7_3Fin.realPt_mem (0 : ℝ)))
    exact ⟨_, hc.1.2.2.1.mapsTo (eventually_mem_nhdsWithin (a := realPt 0) (s := half)).exists.choose_spec⟩
  obtain ⟨aE, -, -, -, -, capgrow⟩ := cap_facts E hκ₀ hroom h ok hs Cne
  have VE : V = (farAlt J₀ J₁ κ ρ r₀ r₁ 0 Φ (trim J₀ J₁ κ x)).region :=
    ha.1.2.2.1.image_eq.symm.trans aE.1.2.2.1.image_eq
  have growV : ∀ M, IsPreconnected M → M ⊆ V \ (T₀ ∪ K) → (M ∩ C).Nonempty → M ⊆ C := fun M hM sub ne =>
    capgrow M hM (VE ▸ sub.trans sdiff_subset) (fun q hq => (sub hq).2) ne
  have growd : ∀ M, IsPreconnected M → M ⊆ x.d.region \ (T₀ ∪ K) → (M ∩ C).Nonempty → M ⊆ C := by
    intro M hM sub ⟨q, qM, qC⟩
    have e : C = connectedComponentIn (x.d.region \ (T₀ ∪ K)) (basePt J₀ J₁ κ phys x) := rfl
    rw [e, connectedComponentIn_eq (e ▸ qC)]
    exact hM.subset_connectedComponentIn qM sub
  have cout : ∀ t : ℝ, c (realPt t) ∉ C := fun t =>
    out_of_region hc Ch (N7_3Fin.realPt_mem t) (realPt_notMem_half t)
  have Vo : IsOpen V := ha.1.2.1.1
  have outV : ∀ t : ℝ, |t| < ε → c (realPt t) ∉ V := fun t ht k =>
    cout t (grow V Vo growV _ (cbd t) (near0 t ht) k)
  have outd : ∀ t : ℝ, |t| < ε → c (realPt t) ∉ x.d.region := fun t ht k =>
    cout t (grow _ hd.1.2.1.1 growd _ (cbd t) (near0 t ht) k)
  -- so near the tip both changes of chart are real and increasing
  have mono : ∀ {b : SphereMap} {U : Region} {F : ℂ → ℂ}, Extended b half U → U ⊆ half → F 0 = 0 →
      (∀ t : ℝ, c (realPt t) ≠ b pole) → (∀ t : ℝ, |t| < ε → c (realPt t) ∉ U) → C ⊆ U →
      (∀ t : ℝ, Tendsto (InverseOn b half ∘ c) (𝓝[half] (realPt t)) (𝓝 (pt (F t)))) →
      ∀ q : ℝ, |q| < ε → (F q).im = 0 ∧ (0 < σ * q → 0 < σ * (F q).re) ∧ (σ * q < 0 → σ * (F q).re < 0) := by
    intro b U F hb hU F0 bne out CU lim q hq
    obtain ⟨ψ, ψm, hψ⟩ := bdry_line hc Ch hb hU bne (α := -ε) (β := ε) fun t ht =>
      ⟨eventually_mem_nhdsWithin.mono fun z hz => CU (hc.1.2.2.1.mapsTo hz), out t (abs_lt.2 ⟨ht.1, ht.2⟩)⟩
    have eqψ : ∀ t ∈ Ioo (-ε) ε, F t = (ψ t : ℂ) := fun t ht => uniq lim t _ (hψ t ht).2
    have z0 : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨neg_lt_zero.2 ε0, ε0⟩
    have qm : q ∈ Ioo (-ε) ε := abs_lt.1 hq
    have ψ0 : ψ 0 = 0 := by
      have := eqψ 0 z0
      rw [Complex.ofReal_zero, F0] at this
      exact_mod_cast this.symm
    have Fq := eqψ q qm
    have pos : 0 < q → 0 < ψ q := fun k => ψ0 ▸ ψm z0 qm k
    have neg : q < 0 → ψ q < 0 := fun k => ψ0 ▸ ψm qm z0 k
    refine ⟨by rw [Fq, Complex.ofReal_im], ?_, ?_⟩ <;> rw [Fq, Complex.ofReal_re] <;> intro k <;>
      rcases (abs_eq (zero_le_one' ℝ)).1 σa with e | e <;> rw [e] at k ⊢
    · have := pos (by linarith); linarith
    · have := neg (by linarith); linarith
    · have := neg (by linarith); linarith
    · have := pos (by linarith); linarith
  have monoa := mono ha Vh Fa0 (fun t => apole ▸ cne t) outV capV Falim
  have monod := mono hd dh Fd0 (fun t => dpole ▸ cne t) outd Cd Fdlim
  -- the time of the point
  set p : Sph := a (realPt (σ * r)) with hp
  have pK : p ∉ K := hlow r r0.le le_rfl
  have pV : p ∉ V := out_of_region ha Vh (N7_3Fin.realPt_mem _) (realPt_notMem_half _)
  obtain ⟨τ, cτ, Faτ⟩ : ∃ τ : ℝ, c (realPt τ) = p ∧ Fa τ = ((σ * r : ℝ) : ℂ) := by
    set q0 := realPt (σ * r) with hq0
    obtain ⟨φ, φc, φe, φh, φS, -⟩ := chart_change hc Ch ha.2
      (fun z hz => ha.1.2.2.2.2 z hz.1 fun k => by
        obtain ⟨w, -, hw⟩ := Ch hz.2
        exact OnePoint.coe_ne_infty w (hw.trans k))
      (S := {q0}) (singleton_subset_iff.2 (N7_3Fin.realPt_mem _)) (fun q hq => by rw [mem_singleton_iff.1 hq]; exact hev)
    have q0S : q0 ∈ ({q0} : Set Sph) ∪ (half ∩ a ⁻¹' C) := Or.inl rfl
    have e0 : c (φ q0) = p := φe q0S
    have m0 : φ q0 ∈ closure half := φS rfl
    have nh : φ q0 ∉ half := fun k => pV (e0 ▸ capV (hc.1.2.2.1.mapsTo k))
    have npole : φ q0 ≠ pole := fun k => pK (by rw [← e0, k]; exact cpole)
    obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, φ q0 = realPt τ := by
      rcases N11_4F.boundary_cases m0 nh with k | k | ⟨s', y, -, k⟩
      · exact ⟨0, by rw [k]; rfl⟩
      · exact absurd k npole
      · exact ⟨_, k⟩
    refine ⟨τ, hτ ▸ e0, ?_⟩
    have nb : (𝓝[half] q0).NeBot := seen_nebot _
    have ev : ∀ᶠ q in 𝓝[half] q0, q ∈ half ∧ a q ∈ C := eventually_mem_nhdsWithin.and hev
    have t1 : Tendsto φ (𝓝[half] q0) (𝓝 (pt (τ : ℂ))) := by
      have c1 := φc q0 q0S
      rw [ContinuousWithinAt, hτ] at c1
      have le : 𝓝[half] q0 ≤ 𝓝[({q0} : Set Sph) ∪ (half ∩ a ⁻¹' C)] q0 :=
        le_inf nhdsWithin_le_nhds (le_principal_iff.2 (ev.mono fun q hq => Or.inr hq))
      exact c1.mono_left le
    have t2 : Tendsto (fun q => value (φ q)) (𝓝[half] q0) (𝓝[{z : ℂ | 0 ≤ z.im}] (τ : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨(N1_1.continuousAt_value _).tendsto.comp t1, ev.mono fun q hq => ?_⟩
      obtain ⟨w, hw, e⟩ := φh hq
      show 0 ≤ (value (φ q)).im
      rw [← e]
      exact le_of_lt (show 0 < w.im from hw)
    have t3 : Tendsto (fun q => Fa (value (φ q))) (𝓝[half] q0) (𝓝 (Fa τ)) := (Fac (τ : ℂ) (realim τ)).tendsto.comp t2
    have t4 : Tendsto value (𝓝[half] q0) (𝓝 ((σ * r : ℝ) : ℂ)) :=
      (N1_1.continuousAt_value _).tendsto.mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique (t3.congr' (ev.mono fun q hq => ?_)) t4
    obtain ⟨z, hz, ez⟩ := φh hq
    obtain ⟨v, hv, ev'⟩ := hq.1
    have e1 : value (φ q) = z := by rw [← ez]; rfl
    have e2 : value q = v := by rw [← ev']; rfl
    have zH : (0 : ℝ) ≤ z.im := le_of_lt hz
    have e3 : a (pt (Fa z)) = a q := by
      rw [(Faeq z zH).2]
      have : c (φ q) = a q := φe (Or.inr hq)
      rw [← this, ← ez]
    have e4 : pt (Fa z) = q := ha.1.2.2.1.injOn ⟨_, Fam hz, rfl⟩ hq.1 e3
    rw [e1, e2]
    exact OnePoint.coe_injective (e4.trans ev'.symm)
  have στ0 : σ * r ≠ 0 := mul_ne_zero σ0 r0.ne'
  have τ0 : τ ≠ 0 := by
    intro k
    rw [k, Complex.ofReal_zero, Fa0] at Faτ
    exact στ0 (by exact_mod_cast Faτ.symm)
  have σσr : σ * (σ * r) = r := by rw [← mul_assoc, σσ, one_mul]
  have cτK : c (pt (τ : ℂ)) ∉ K := by
    show c (realPt τ) ∉ K
    rw [cτ]; exact pK
  have imτ : (Fa τ).im = 0 := by rw [Faτ, Complex.ofReal_im]
  -- the values of `c` on an arc from a semicircle
  have carc : ∀ p' q' : ℝ, c (pt (p' : ℂ)) ∉ K → c (pt (q' : ℂ)) ∉ K →
      ∀ t ∈ Icc (0 : ℝ) 1, p' ≠ q' → a (pt ((Fa ∘ semiArc p' q') t)) ∉ K := by
    intro p' q' h1 h2 t ht ne
    have up : 0 ≤ (semiArc p' q' t).im := by
      rw [semiArc_im]
      exact mul_nonneg (by positivity) (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le ht.1)
        (by nlinarith [Real.pi_pos, ht.2]))
    rw [Function.comp_apply, (Faeq _ up).2]
    rcases ht.1.lt_or_eq with t0 | t0
    · rcases ht.2.lt_or_eq with t1 | t1
      · have inH : semiArc p' q' t ∈ H := by
          show 0 < (semiArc p' q' t).im
          rw [semiArc_im]
          exact mul_pos (half_pos (abs_pos.2 (sub_ne_zero.2 ne)))
            (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos t0) (by nlinarith [Real.pi_pos]))
        exact fun k => Coff _ (hc.1.2.2.1.mapsTo ⟨_, inH, rfl⟩) (Or.inr k)
      · rw [t1, semiArc_one]
        rcases min_choice p' q' with m | m <;> rw [m] <;> assumption
    · rw [← t0, semiArc_zero]
      rcases max_choice p' q' with m | m <;> rw [m] <;> assumption
  have lowreal : ∀ y : ℝ, 0 ≤ σ * y → σ * y ≤ r → a (realPt y) ∉ K := by
    intro y y0 yr
    have := hlow (σ * y) y0 yr
    rwa [← mul_assoc, σσ, one_mul] at this
  -- the side of the time
  have στ : 0 < σ * τ := by
    rcases lt_trichotomy (σ * τ) 0 with neg | k | pos
    swap
    · exact absurd (mul_eq_zero.1 k) (not_or.2 ⟨σ0, τ0⟩)
    swap
    · exact pos
    exfalso
    set x1 : ℝ := -(σ * (ε / 2)) with hx1
    have x1ε : |x1| < ε := by
      rw [hx1, abs_neg, abs_mul, σa, one_mul, abs_of_pos (half_pos ε0)]; exact half_lt_self ε0
    have σx1 : σ * x1 < 0 := by
      rw [hx1, mul_neg, ← mul_assoc, σσ, one_mul]; linarith
    obtain ⟨i1, -, neg1⟩ := monoa x1 x1ε
    set y1 := (Fa x1).re with hy1
    have σy1 : σ * y1 < 0 := neg1 σx1
    have eF1 : Fa x1 = (y1 : ℂ) := ofReal_of_im i1
    have ne : τ ≠ x1 := by
      intro k
      have : y1 = σ * r := by rw [hy1, ← k, Faτ, Complex.ofReal_re]
      rw [this, σσr] at σy1
      linarith
    obtain ⟨arcγ, Icc_eq, Ioo_eq⟩ := cross_semi Fac Fam (fun z hz => (Faeq z hz).1) ne imτ i1
    set M : Set ℂ := Fa '' ((fun y : ℝ => (y : ℂ) * I) '' Ioi 0) with hM
    have iH : (fun y : ℝ => (y : ℂ) * I) '' Ioi 0 ⊆ H := by
      rintro _ ⟨y, hy, rfl⟩
      show 0 < ((y : ℂ) * I).im
      simpa using hy
    have Hup : H ⊆ {z : ℂ | 0 ≤ z.im} := fun z hz => le_of_lt (show 0 < z.im from hz)
    have Mpre : IsPreconnected M :=
      (isPreconnected_Ioi.image _ (by fun_prop : Continuous fun y : ℝ => (y : ℂ) * I).continuousOn).image _
        (Fac.mono (iH.trans Hup))
    have Msub : M ⊆ H \ (Fa ∘ semiArc τ x1) '' Icc 0 1 := by
      rintro _ ⟨z, hz, rfl⟩
      refine ⟨Fam (iH hz), ?_⟩
      rintro ⟨t, ht, e⟩
      have imz : 0 < (Fa z).im := Fam (iH hz)
      rcases ht.1.lt_or_eq with t0 | t0
      · rcases ht.2.lt_or_eq with t1 | t1
        · have inH : semiArc τ x1 t ∈ H := by
            show 0 < (semiArc τ x1 t).im
            rw [semiArc_im]
            exact mul_pos (half_pos (abs_pos.2 (sub_ne_zero.2 ne)))
              (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos t0) (by nlinarith [Real.pi_pos]))
          have eq := Fai inH (iH hz) e
          have n1 := semiArc_norm τ x1 t
          obtain ⟨y, -, rfl⟩ := hz
          rw [eq] at n1
          have re : ((y : ℂ) * I - (((τ + x1) / 2 : ℝ) : ℂ)).re = -((τ + x1) / 2) := by simp
          have le := Complex.abs_re_le_norm ((y : ℂ) * I - (((τ + x1) / 2 : ℝ) : ℂ))
          rw [re, n1, abs_neg] at le
          -- both ends are on the same side of the tip
          have key : ∀ u v : ℝ, u < 0 → v < 0 → ¬ |(u + v) / 2| ≤ |u - v| / 2 := by
            intro u v hu hv k
            rw [abs_of_neg (by linarith : (u + v) / 2 < 0)] at k
            have : |u - v| < -(u + v) := abs_lt.2 ⟨by linarith, by linarith⟩
            linarith
          rcases (abs_eq (zero_le_one' ℝ)).1 σa with s1 | s1
          · rw [s1, one_mul] at neg σx1
            exact key τ x1 neg σx1 le
          · rw [s1, neg_one_mul] at neg σx1
            refine key (-τ) (-x1) neg σx1 ?_
            have e1 : (-τ + -x1) / 2 = -((τ + x1) / 2) := by ring
            have e2 : -τ - -x1 = -(τ - x1) := by ring
            rw [e1, e2, abs_neg, abs_neg]
            exact le
        · have : (Fa (semiArc τ x1 t)).im = 0 := by rw [t1]; exact arcγ.end₁
          rw [Function.comp_apply] at e
          rw [e] at this
          linarith
      · have : (Fa (semiArc τ x1 t)).im = 0 := by rw [← t0]; exact arcγ.end₀
        rw [Function.comp_apply] at e
        rw [e] at this
        linarith
    have x0I : (0 : ℝ) ∈ uIoo (Fa τ).re y1 := by
      rw [Faτ, Complex.ofReal_re]
      rcases (abs_eq (zero_le_one' ℝ)).1 σa with s1 | s1
      · rw [s1, one_mul] at σy1 ⊢
        rw [uIoo_of_ge (by linarith)]
        exact ⟨σy1, r0⟩
      · rw [s1] at σy1 ⊢
        rw [uIoo_of_le (by linarith)]
        exact ⟨by linarith, by linarith⟩
    have x0M : ((0 : ℝ) : ℂ) ∈ closure M := by
      have cw : ContinuousWithinAt Fa ((fun y : ℝ => (y : ℂ) * I) '' Ioi 0) 0 :=
        (Fac 0 (by simp)).mono (iH.trans Hup)
      have mem : (0 : ℂ) ∈ closure ((fun y : ℝ => (y : ℂ) * I) '' Ioi 0) := by
        have lim : Tendsto (fun y : ℝ => (y : ℂ) * I) (𝓝[>] 0) (𝓝 0) := by
          have k : Continuous fun y : ℝ => (y : ℂ) * I := by fun_prop
          have := (k.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
          simpa using this
        exact mem_closure_of_tendsto lim (eventually_mem_nhdsWithin.mono fun y hy => mem_image_of_mem _ hy)
      have := cw.mem_closure_image mem
      rwa [Fa0] at this
    have hreal : ∀ y ∈ uIcc (Fa τ).re y1, a (realPt y) ∉ K := by
      intro y hy
      rw [Faτ, Complex.ofReal_re] at hy
      rcases le_or_gt 0 (σ * y) with k | k
      · refine lowreal y k ?_
        rcases (abs_eq (zero_le_one' ℝ)).1 σa with s1 | s1
        · rw [s1, one_mul] at σy1 hy k ⊢
          rw [uIcc_of_ge (by linarith)] at hy
          exact hy.2
        · rw [s1] at σy1 hy k ⊢
          rw [uIcc_of_le (by linarith)] at hy
          have := hy.1
          linarith
      · have mem : y ∈ uIcc (Fa x1).re (Fa (0 : ℝ)).re := by
          rw [← hy1, Complex.ofReal_zero, Fa0, Complex.zero_re]
          rcases (abs_eq (zero_le_one' ℝ)).1 σa with s1 | s1
          · rw [s1, one_mul] at σy1 hy k
            rw [uIcc_of_ge (by linarith)] at hy
            rw [uIcc_of_le σy1.le]
            exact ⟨hy.1, k.le⟩
          · rw [s1] at σy1 hy k
            rw [uIcc_of_le (by linarith)] at hy
            rw [uIcc_of_ge (by linarith)]
            have := hy.2
            exact ⟨by linarith, by linarith⟩
        have cont : ContinuousOn (fun u : ℝ => (Fa u).re) (uIcc x1 0) :=
          Complex.continuous_re.comp_continuousOn (Fac.comp Complex.continuous_ofReal.continuousOn fun u _ => realim u)
        obtain ⟨u, hu, e⟩ := intermediate_value_uIcc cont mem
        have uε : |u| < ε := by
          have h2 : |u| ≤ |x1| := by
            rcases le_total x1 0 with k | k
            · rw [uIcc_of_le k] at hu
              rw [abs_of_nonpos hu.2, abs_of_nonpos k]; linarith [hu.1]
            · rw [uIcc_of_ge k] at hu
              rw [abs_of_nonneg hu.1, abs_of_nonneg k]; exact hu.2
          exact h2.trans_lt x1ε
        have eF : Fa u = (y : ℂ) := by rw [ofReal_of_im (monoa u uε).1]; exact congrArg _ e
        have e2 : a (realPt y) = c (realPt u) := by
          have := (Faeq _ (realim u)).2
          rwa [eF] at this
        rw [e2]
        exact fun k => near0 u uε (Or.inr k)
    have cx1 : c (pt (x1 : ℂ)) ∉ K := fun k => near0 x1 x1ε (Or.inr k)
    have off := cross_cap ha Vh arcγ Kpre aK (fun t ht => carc τ x1 cτK cx1 t ht ne) (Icc_eq ▸ hreal) Mpre Msub
      (Ioo_eq ▸ x0I) x0M
    refine off (c pole) ?_ cpole
    have lim : Tendsto (fun y : ℝ => c (pt (y * I))) atTop (𝓝 (c pole)) :=
      (hc.2 pole N4_5.pole_mem_closure_half).tendsto.comp (tendsto_nhdsWithin_mono_right subset_closure tendsto_north)
    refine mem_closure_of_tendsto lim ((eventually_gt_atTop 0).mono fun y hy => ?_)
    refine ⟨Fa ((y : ℂ) * I), mem_image_of_mem _ (mem_image_of_mem _ hy), ?_⟩
    exact (Faeq _ (by simpa using hy.le)).2
  -- the closed cap is off the boundary values of `c` up to the time of the point
  have cu : ∀ u ∈ uIcc 0 τ, c (realPt u) ∉ K := by
    have hcont : ContinuousAt (fun t : ℝ => (Fa t).re) 0 := by
      have k : Continuous fun t : ℝ => Fa t :=
        Fac.comp_continuous Complex.continuous_ofReal realim
      exact (Complex.continuous_re.comp k).continuousAt
    obtain ⟨δ0, δ00, hδ0⟩ := Metric.continuousAt_iff.1 hcont r r0
    set δ := min (min δ0 ε) |τ| / 2 with hδ
    have τp : 0 < |τ| := abs_pos.2 τ0
    have δp : 0 < δ := half_pos (lt_min (lt_min δ00 ε0) τp)
    have δ1 : δ < δ0 := lt_of_lt_of_le (half_lt_self (lt_min (lt_min δ00 ε0) τp)) ((min_le_left _ _).trans (min_le_left _ _))
    have δ2 : δ < ε := lt_of_lt_of_le (half_lt_self (lt_min (lt_min δ00 ε0) τp)) ((min_le_left _ _).trans (min_le_right _ _))
    have δ3 : δ < |τ| := lt_of_lt_of_le (half_lt_self (lt_min (lt_min δ00 ε0) τp)) (min_le_right _ _)
    set x1 : ℝ := σ * δ with hx1
    have ax1 : |x1| = δ := by rw [hx1, abs_mul, σa, one_mul, abs_of_pos δp]
    have x1ε : |x1| < ε := ax1 ▸ δ2
    have σx1 : 0 < σ * x1 := by rw [hx1, ← mul_assoc, σσ, one_mul]; exact δp
    obtain ⟨i1, pos1, -⟩ := monoa x1 x1ε
    set x0 := (Fa x1).re with hx0
    have σx0 : 0 < σ * x0 := pos1 σx1
    have x0r : |x0| < r := by
      have := hδ0 (show dist x1 0 < δ0 by rw [Real.dist_eq, sub_zero, ax1]; exact δ1)
      rwa [Real.dist_eq, Complex.ofReal_zero, Fa0, Complex.zero_re, sub_zero] at this
    have im0 : (Fa (0 : ℝ)).im = 0 := by rw [Complex.ofReal_zero, Fa0]; rfl
    obtain ⟨arcγ, Icc_eq, Ioo_eq⟩ := cross_semi Fac Fam (fun z hz => (Faeq z hz).1) τ0 imτ im0
    set m : ℝ := (τ + 0) / 2 with hm
    set ρ' : ℝ := |τ - 0| / 2 with hρ'
    have ρ0 : 0 < ρ' := by rw [hρ', sub_zero]; exact half_pos τp
    set D : Set ℂ := H ∩ ball (m : ℂ) ρ' with hD
    have Hup : H ⊆ {z : ℂ | 0 ≤ z.im} := fun z hz => le_of_lt (show 0 < z.im from hz)
    have Dcv : Convex ℝ D := (convex_halfSpace_im_gt 0).inter (convex_ball _ _)
    set M : Set ℂ := Fa '' D with hM
    have Mpre : IsPreconnected M := Dcv.isPreconnected.image _ (Fac.mono (inter_subset_left.trans Hup))
    have Msub : M ⊆ H \ (Fa ∘ semiArc τ 0) '' Icc 0 1 := by
      rintro _ ⟨z, hz, rfl⟩
      refine ⟨Fam hz.1, ?_⟩
      rintro ⟨t, ht, e⟩
      have imz : 0 < (Fa z).im := Fam hz.1
      rcases ht.1.lt_or_eq with t0 | t0
      · rcases ht.2.lt_or_eq with t1 | t1
        · have inH : semiArc τ 0 t ∈ H := by
            show 0 < (semiArc τ 0 t).im
            rw [semiArc_im]
            exact mul_pos (half_pos (abs_pos.2 (sub_ne_zero.2 τ0)))
              (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos t0) (by nlinarith [Real.pi_pos]))
          have eq := Fai inH hz.1 e
          have n1 := semiArc_norm τ 0 t
          rw [eq] at n1
          have := hz.2
          rw [mem_ball, dist_eq_norm, n1] at this
          exact lt_irrefl _ this
        · have : (Fa (semiArc τ 0 t)).im = 0 := by rw [t1]; exact arcγ.end₁
          rw [Function.comp_apply] at e
          rw [e] at this
          linarith
      · have : (Fa (semiArc τ 0 t)).im = 0 := by rw [← t0]; exact arcγ.end₀
        rw [Function.comp_apply] at e
        rw [e] at this
        linarith
    have diam : ∀ u ∈ uIcc 0 τ, |u - m| ≤ ρ' := by
      intro u hu
      rw [hm, hρ', add_zero, sub_zero]
      rcases le_total 0 τ with k | k
      · rw [uIcc_of_le k] at hu
        rw [abs_of_nonneg k, abs_le]
        exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
      · rw [uIcc_of_ge k] at hu
        rw [abs_of_nonpos k, abs_le]
        exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have x1I : x1 ∈ uIcc 0 τ := by
      rcases (abs_eq (zero_le_one' ℝ)).1 σa with s1 | s1
      · rw [s1, one_mul] at στ
        rw [abs_of_pos στ] at δ3
        rw [hx1, s1, one_mul, uIcc_of_le στ.le]
        exact ⟨δp.le, δ3.le⟩
      · rw [s1, neg_one_mul] at στ
        have τn : τ < 0 := by linarith
        rw [abs_of_neg τn] at δ3
        rw [hx1, s1, neg_one_mul, uIcc_of_ge τn.le]
        exact ⟨by linarith, by linarith⟩
    have x0I : x0 ∈ uIoo (Fa τ).re (Fa (0 : ℝ)).re := by
      rw [Faτ, Complex.ofReal_re, Complex.ofReal_zero, Fa0, Complex.zero_re]
      rcases (abs_eq (zero_le_one' ℝ)).1 σa with s1 | s1
      · rw [s1, one_mul] at σx0 ⊢
        rw [uIoo_of_ge r0.le]
        exact ⟨σx0, (le_abs_self _).trans_lt x0r⟩
      · rw [s1] at σx0 ⊢
        rw [uIoo_of_le (by linarith)]
        have := (neg_le_abs x0).trans_lt x0r
        exact ⟨by linarith, by linarith⟩
    have clD : ∀ u ∈ uIcc 0 τ, Fa u ∈ closure M := fun u hu => by
      have cw : ContinuousWithinAt Fa D (u : ℂ) := (Fac _ (realim u)).mono (inter_subset_left.trans Hup)
      exact cw.mem_closure_image (mem_closure_halfDisc ρ0 (diam u hu))
    have x0M : ((x0 : ℝ) : ℂ) ∈ closure M := by
      rw [← ofReal_of_im i1]; exact clD x1 x1I
    have hreal : ∀ y ∈ uIcc (Fa τ).re (Fa (0 : ℝ)).re, a (realPt y) ∉ K := by
      intro y hy
      rw [Faτ, Complex.ofReal_re, Complex.ofReal_zero, Fa0, Complex.zero_re] at hy
      refine lowreal y ?_ ?_ <;> rcases (abs_eq (zero_le_one' ℝ)).1 σa with s1 | s1 <;> rw [s1] at hy ⊢
      · rw [one_mul] at hy ⊢
        rw [uIcc_of_ge r0.le] at hy; exact hy.1
      · rw [neg_one_mul] at hy ⊢
        rw [uIcc_of_le (by linarith)] at hy; linarith [hy.2]
      · rw [one_mul] at hy ⊢
        rw [uIcc_of_ge r0.le] at hy; exact hy.2
      · rw [neg_one_mul] at hy ⊢
        rw [uIcc_of_le (by linarith)] at hy; linarith [hy.1]
    have c00 : c (pt ((0 : ℝ) : ℂ)) ∉ K := c0K
    have off := cross_cap ha Vh arcγ Kpre aK (fun t ht => carc τ 0 cτK c00 t ht τ0) (Icc_eq ▸ hreal) Mpre Msub
      (Ioo_eq ▸ x0I) x0M
    intro u hu
    have e : c (realPt u) = a (pt (Fa u)) := (Faeq _ (realim u)).2.symm
    rw [e]
    refine off _ ?_
    have cw : ContinuousWithinAt (fun w => a (pt w)) M (Fa u) := by
      have k : ContinuousOn (fun w => a (pt w)) {z : ℂ | 0 ≤ z.im} :=
        ha.2.comp OnePoint.continuous_coe.continuousOn fun w hw => N2_9.pt_mem_closure_half hw
      refine (k _ (Faeq _ (realim u)).1).mono ?_
      rintro _ ⟨z, hz, rfl⟩
      exact (Faeq z (Hup hz.1)).1
    exact cw.mem_closure_image (clD u hu)
  -- the time of the chord
  have dτ : x.d.f (pt (Fd τ)) = p := by rw [(Fdeq _ (realim τ)).2]; exact cτ
  have imd : (Fd τ).im = 0 := by
    rcases (Fdeq _ (realim τ)).1.lt_or_eq with k | k
    swap
    · exact k.symm
    exfalso
    have pd : p ∈ x.d.region := dτ ▸ hd.1.2.2.1.mapsTo ⟨_, k, rfl⟩
    have pT : p ∉ T₀ ∪ K := fun m => m.elim (fun m => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 m
      exact hoff i hi) pK
    exact pV (capV (grow _ hd.1.2.1.1 growd p hcl pT pd))
  -- the chart of the chord can be read backwards from the capped part near the tip
  have pre : ∀ᶠ z in 𝓝[half] (realPt 0), x.d.f z ∈ C := by
    have dc : ContinuousOn (fun w => x.d.f (pt w)) {z : ℂ | 0 ≤ z.im} :=
      hd.2.comp OnePoint.continuous_coe.continuousOn fun w hw => N2_9.pt_mem_closure_half hw
    have d0m : x.d.f (pt 0) ∈ (T₀ ∪ K)ᶜ := by
      show x.d.f (realPt 0) ∉ T₀ ∪ K
      rw [← c0d]; exact c0
    have ev := (dc 0 (by simp)).preimage_mem_nhdsWithin ((T₀c.union isClosed_closure).isOpen_compl.mem_nhds d0m)
    obtain ⟨δ, δ0, hδ⟩ := Metric.mem_nhdsWithin_iff.1 ev
    set D : Set ℂ := H ∩ ball 0 δ with hD
    have Dcv : Convex ℝ D := (convex_halfSpace_im_gt 0).inter (convex_ball _ _)
    have Dh : pt '' D ⊆ half := image_mono inter_subset_left
    have Msub : x.d.f '' (pt '' D) ⊆ x.d.region \ (T₀ ∪ K) := by
      rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      exact ⟨hd.1.2.2.1.mapsTo (Dh (mem_image_of_mem pt hw)), hδ ⟨hw.2, le_of_lt (show 0 < w.im from hw.1)⟩⟩
    have Mpre : IsPreconnected (x.d.f '' (pt '' D)) :=
      (Dcv.isPreconnected.image _ OnePoint.continuous_coe.continuousOn).image _ (hd.1.2.2.2.1.mono Dh)
    have meet : (x.d.f '' (pt '' D) ∩ C).Nonempty := by
      have lim : Tendsto (fun η : ℝ => Fd ((η : ℂ) * I)) (𝓝[>] 0) (𝓝 0) := by
        have k : Tendsto (fun η : ℝ => (η : ℂ) * I) (𝓝[>] 0) (𝓝[{z : ℂ | 0 ≤ z.im}] 0) := by
          refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun η hη => ?_⟩
          · have k : Continuous fun y : ℝ => (y : ℂ) * I := by fun_prop
            have := (k.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
            simpa using this
          · show 0 ≤ ((η : ℂ) * I).im
            simpa using le_of_lt (show 0 < η from hη)
        have := (Fdc 0 (by simp)).tendsto.comp k
        rwa [Fd0] at this
      obtain ⟨η, h1, h2⟩ := ((lim.eventually (ball_mem_nhds 0 δ0)).and
        (eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
      have iH : (η : ℂ) * I ∈ H := by
        show 0 < ((η : ℂ) * I).im
        simpa using (show 0 < η from h2)
      refine ⟨x.d.f (pt (Fd ((η : ℂ) * I))), mem_image_of_mem _ (mem_image_of_mem _ ⟨Fdm iH, h1⟩), ?_⟩
      rw [(Fdeq _ (le_of_lt iH)).2]
      exact hc.1.2.2.1.mapsTo ⟨_, iH, rfl⟩
    have sub := growd _ Mpre Msub meet
    have ev2 : ∀ᶠ w in 𝓝[H] (0 : ℂ), x.d.f (pt w) ∈ C := by
      filter_upwards [eventually_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) δ0)] with w h1 h2
      exact sub (mem_image_of_mem _ (mem_image_of_mem _ ⟨h1, h2⟩))
    show ∀ᶠ z in 𝓝[half] (pt ((0 : ℝ) : ℂ)), x.d.f z ∈ C
    rw [Complex.ofReal_zero, nhdsWithin_half, eventually_map]
    exact ev2
  have Fdne : ∀ u : ℝ, u ≠ 0 → Fd u ≠ 0 := by
    intro u u0 hu
    obtain ⟨e, ec, ee, eh, -, -⟩ := chart_change hc Ch hd.2
      (fun z hz => hd.1.2.2.2.2 z hz.1 fun k => by
        obtain ⟨w, -, hw⟩ := Ch hz.2
        exact OnePoint.coe_ne_infty w (hw.trans k))
      (S := {realPt 0}) (singleton_subset_iff.2 (N7_3Fin.realPt_mem _)) (fun q hq => by rw [mem_singleton_iff.1 hq]; exact pre)
    have key : ∀ t : ℝ, Fd t = 0 → e (realPt 0) = realPt t := by
      intro t ht
      have S0 : realPt 0 ∈ ({realPt 0} : Set Sph) ∪ (half ∩ x.d.f ⁻¹' C) := Or.inl rfl
      have l1 : Tendsto (fun z : ℂ => pt (Fd z)) (𝓝[H] (t : ℂ)) (𝓝 (realPt 0)) := by
        have k : Tendsto Fd (𝓝[H] (t : ℂ)) (𝓝 (Fd t)) :=
          (Fdc _ (realim t)).tendsto.mono_left (nhdsWithin_mono _ fun z hz => le_of_lt (show 0 < z.im from hz))
        rw [ht] at k
        have k2 := (OnePoint.continuous_coe.tendsto (0 : ℂ)).comp k
        have e0 : realPt 0 = ((0 : ℂ) : Sph) := by
          show pt ((0 : ℝ) : ℂ) = pt 0
          rw [Complex.ofReal_zero]
        rw [e0]
        exact k2
      have evH : ∀ᶠ z in 𝓝[H] (t : ℂ), pt (Fd z) ∈ half ∧ x.d.f (pt (Fd z)) ∈ C := by
        refine eventually_mem_nhdsWithin.mono fun z hz => ⟨⟨_, Fdm hz, rfl⟩, ?_⟩
        rw [(Fdeq z (le_of_lt hz)).2]
        exact hc.1.2.2.1.mapsTo ⟨_, hz, rfl⟩
      have l2 : Tendsto (fun z : ℂ => e (pt (Fd z))) (𝓝[H] (t : ℂ)) (𝓝 (e (realPt 0))) :=
        (ec _ S0).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨l1, evH.mono fun z hz => Or.inr hz⟩)
      have l3 : Tendsto (fun z : ℂ => pt z) (𝓝[H] (t : ℂ)) (𝓝 (realPt t)) :=
        (OnePoint.continuous_coe.tendsto _).mono_left nhdsWithin_le_nhds
      have nb : (𝓝[H] (t : ℂ)).NeBot := by
        refine mem_closure_iff_nhdsWithin_neBot.1 ?_
        have e : closure H = {z : ℂ | 0 ≤ z.im} := Complex.closure_setOfPred_lt_im 0
        rw [e]; exact realim t
      refine tendsto_nhds_unique (l2.congr' ?_) l3
      filter_upwards [evH, eventually_mem_nhdsWithin] with z h1 h2
      have m1 : e (pt (Fd z)) ∈ half := eh h1
      have m2 : c (e (pt (Fd z))) = c (pt z) := by
        have k : c (e (pt (Fd z))) = x.d.f (pt (Fd z)) := ee (Or.inr h1)
        rw [k, (Fdeq z (le_of_lt h2)).2]
      exact hc.1.2.2.1.injOn m1 ⟨_, h2, rfl⟩ m2
    have e1 := key u hu
    have e2 := key 0 (by rw [Complex.ofReal_zero]; exact Fd0)
    exact u0 (by exact_mod_cast OnePoint.coe_injective (e1.symm.trans e2))
  -- the gates pulled back to the half-plane
  have rectsub : rect ⊆ withRails := fun z hz => ⟨hz.1, Ioo_subset_Icc_self hz.2⟩
  have hg : ∀ i, ∃ g : Gate, Rails g x.d ∧ EqOn (x.d.f ∘ g) (phys (x.key J₀ J₁ κ) i) withRails := fun i =>
    exists_rails dgood (gates.clear i).cont (gates.clear i).inj (gates.clear i).maps (gates.clear i).off
  choose g hrails hpic using hg
  have mkw : ∀ t ∈ Icc (0 : ℝ) 1, (⟨0, t⟩ : ℂ) ∈ withRails := fun t ht => ⟨by norm_num, ht⟩
  have mkt : ∀ t ∈ Icc (0 : ℝ) 1, (⟨0, t⟩ : ℂ) ∈ transverse := fun t ht => ⟨mkw t ht, rfl⟩
  have mkr : ∀ t ∈ Ioo (0 : ℝ) 1, (⟨0, t⟩ : ℂ) ∈ rect := fun t ht => ⟨by norm_num, ht⟩
  have mkn : ∀ t : ℝ, t = 0 ∨ t = 1 → (⟨0, t⟩ : ℂ) ∉ rect := by
    rintro t (rfl | rfl) ⟨-, hm⟩
    · exact lt_irrefl _ hm.1
    · exact lt_irrefl _ hm.2
  have gfin : ∀ i, ∀ z ∈ withRails, g i z = pt (value (g i z)) ∧ 0 ≤ (value (g i z)).im := by
    intro i z hz
    by_cases hr : z ∈ rect
    · obtain ⟨v, hv, e⟩ := (hrails i).maps hr
      rw [← e]
      exact ⟨rfl, le_of_lt hv⟩
    · obtain ⟨s', u, -, e, -⟩ := (hrails i).rails z ⟨hz, hr⟩
      rw [e]
      exact ⟨rfl, le_of_eq (Complex.ofReal_im u).symm⟩
  set δ : Fin 2 → ℝ → ℂ := fun i t => value (g i ⟨0, t⟩) with hδ
  have dδ : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, x.d.f (pt (δ i t)) = phys (x.key J₀ J₁ κ) i ⟨0, t⟩ := by
    intro i t ht
    rw [hδ]
    show x.d.f (pt (value (g i ⟨0, t⟩))) = _
    rw [← (gfin i _ (mkw t ht)).1]
    exact hpic i (mkw t ht)
  have δin : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, δ i t ∈ H := by
    intro i t ht
    obtain ⟨v, hv, e⟩ := (hrails i).maps (mkr t ht)
    show value (g i ⟨0, t⟩) ∈ H
    rw [← e]; exact hv
  have δend : ∀ i, ∀ t : ℝ, t = 0 ∨ t = 1 → (δ i t).im = 0 := by
    intro i t ht
    have m : t ∈ Icc (0 : ℝ) 1 := by rcases ht with rfl | rfl <;> simp
    obtain ⟨s', u, -, e, -⟩ := (hrails i).rails _ ⟨mkw t m, mkn t ht⟩
    show (value (g i ⟨0, t⟩)).im = 0
    rw [e]
    exact Complex.ofReal_im u
  have mkc : Continuous fun t : ℝ => (⟨0, t⟩ : ℂ) := by
    have e : (fun t : ℝ => (⟨0, t⟩ : ℂ)) = fun t : ℝ => (t : ℂ) * I := by
      funext t; exact Complex.ext (by simp) (by simp)
    rw [e]; fun_prop
  have δcross : ∀ i, CrossArc (δ i) := by
    intro i
    refine ⟨fun t ht => ?_, fun t ht => (gfin i _ (mkw t ht)).2, δin i, δend i 0 (Or.inl rfl), δend i 1 (Or.inr rfl)⟩
    have h1 : ContinuousWithinAt (fun t : ℝ => g i ⟨0, t⟩) (Icc 0 1) t :=
      ((hrails i).cont _ (mkw t ht)).comp mkc.continuousWithinAt fun u hu => mkw u hu
    have h2 : ContinuousAt value (g i ⟨0, t⟩) := by
      rw [(gfin i _ (mkw t ht)).1]; exact N1_1.continuousAt_value _
    exact ContinuousAt.comp_continuousWithinAt (f := fun t : ℝ => g i ⟨0, t⟩) h2 h1
  have δne : ∀ i, ∀ t : ℝ, t = 0 ∨ t = 1 → (δ i t).re ≠ 0 := by
    intro i t ht k
    have m : t ∈ Icc (0 : ℝ) 1 := by rcases ht with rfl | rfl <;> simp
    have e0 : δ i t = 0 := Complex.ext k (δend i t ht)
    have h1 := dδ i t m
    rw [e0] at h1
    refine ((gates.clear i).off _ ⟨mkw t m, mkn t ht⟩).2.2 0 (mem_insert _ _) ?_
    rw [← h1]
    show x.d.f (pt 0) = x.d.f (pt ((0 : ℝ) : ℂ))
    rw [Complex.ofReal_zero]
  -- the two ends of a gate are on the same side of the tip
  have same : ∀ i, (0 : ℝ) ∉ uIoo (δ i 0).re (δ i 1).re := by
    intro i hz
    set Ω1 := connectedComponentIn (x.d.region \ T₀) (basePt J₀ J₁ κ phys x) with hΩ1
    have Ω1d : Ω1 ⊆ x.d.region := (connectedComponentIn_subset _ _).trans sdiff_subset
    set Md : Set ℂ := value '' (half ∩ x.d.f ⁻¹' Ω1) with hMd
    have Mdpre : IsPreconnected Md := by
      refine (preconnected_chart_preimage hd dh isPreconnected_connectedComponentIn Ω1d).image _ ?_
      rintro q ⟨⟨w, -, rfl⟩, -⟩
      exact (N1_1.continuousAt_value _).continuousWithinAt
    have memMd : ∀ w ∈ H, x.d.f (pt w) ∈ Ω1 → w ∈ Md := fun w hw h1 => ⟨pt w, ⟨⟨w, hw, rfl⟩, h1⟩, rfl⟩
    have Mdsub : Md ⊆ H \ δ i '' Icc 0 1 := by
      rintro _ ⟨q, ⟨⟨w, hw, rfl⟩, hq⟩, rfl⟩
      change w ∈ H \ δ i '' Icc 0 1
      refine ⟨hw, ?_⟩
      rintro ⟨t, ht, e⟩
      have imw : 0 < w.im := hw
      rcases ht.1.lt_or_eq with t0 | t0
      · rcases ht.2.lt_or_eq with t1 | t1
        · have h1 := dδ i t ht
          rw [e] at h1
          have h2 := (connectedComponentIn_subset _ _ hq).2
          rw [h1] at h2
          exact h2 (mem_iUnion.2 ⟨i, mem_image_of_mem _ (mkt t ht)⟩)
        · have := δend i t (Or.inr t1)
          rw [e] at this
          linarith
      · have := δend i t (Or.inl t0.symm)
        rw [e] at this
        linarith
    have x0M : ((0 : ℝ) : ℂ) ∈ closure Md := by
      have ev : ∀ᶠ w in 𝓝[half] (pt 0), x.d.f w ∈ Ω1 := by
        refine gates.near₀.mono fun w hw => ?_
        refine connectedComponentIn_mono _ (sdiff_subset_sdiff_right ?_) hw
        exact subset_union_left
      rw [nhdsWithin_half, eventually_map] at ev
      have nb : (𝓝[H] (0 : ℂ)).NeBot := by
        refine mem_closure_iff_nhdsWithin_neBot.1 ?_
        have e : closure H = {z : ℂ | 0 ≤ z.im} := Complex.closure_setOfPred_lt_im 0
        rw [e]; simp
      have lim : Tendsto (fun w : ℂ => w) (𝓝[H] (0 : ℂ)) (𝓝 0) := nhdsWithin_le_nhds
      rw [Complex.ofReal_zero]
      refine mem_closure_of_tendsto lim ?_
      filter_upwards [ev, eventually_mem_nhdsWithin] with w h1 h2
      exact memMd w h2 h1
    obtain ⟨Wd, -, MW, -, Wb, -, -⟩ := cross_bounded (δcross i) Mdpre Mdsub hz x0M
    obtain ⟨B, hB⟩ := Wb.exists_norm_le
    have far : ∀ᶠ y : ℝ in atTop, x.d.f (pt (y * I)) ∈ Ω1 := tendsto_north.eventually gates.far₀
    obtain ⟨y, h1, h2⟩ := (far.and (eventually_gt_atTop (max B 0))).exists
    have y0 : 0 < y := (le_max_right _ _).trans_lt h2
    have yH : (y : ℂ) * I ∈ H := by
      show 0 < ((y : ℂ) * I).im
      simpa using y0
    have := hB _ (MW (memMd _ yH h1))
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg y0.le] at this
    exact absurd ((le_max_left _ _).trans_lt h2) (not_lt.2 this)
  have samesign : ∀ i, (0 < σ * (δ i 0).re ∧ 0 < σ * (δ i 1).re) ∨ (σ * (δ i 0).re < 0 ∧ σ * (δ i 1).re < 0) := by
    intro i
    have n0 := δne i 0 (Or.inl rfl)
    have n1 := δne i 1 (Or.inr rfl)
    have key : (0 < (δ i 0).re ∧ 0 < (δ i 1).re) ∨ ((δ i 0).re < 0 ∧ (δ i 1).re < 0) := by
      rcases n0.lt_or_gt with h0 | h0 <;> rcases n1.lt_or_gt with h1 | h1
      · exact Or.inr ⟨h0, h1⟩
      · exact absurd (show (0 : ℝ) ∈ uIoo (δ i 0).re (δ i 1).re by
          rw [uIoo_of_le (h0.trans h1).le]; exact ⟨h0, h1⟩) (same i)
      · exact absurd (show (0 : ℝ) ∈ uIoo (δ i 0).re (δ i 1).re by
          rw [uIoo_of_ge (h1.trans h0).le]; exact ⟨h1, h0⟩) (same i)
      · exact Or.inl ⟨h0, h1⟩
    rcases (abs_eq (zero_le_one' ℝ)).1 σa with e | e <;> rw [e]
    · simpa only [one_mul] using key
    · rcases key with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · exact Or.inr ⟨by linarith, by linarith⟩
      · exact Or.inl ⟨by linarith, by linarith⟩
  -- the two sides
  set P : Set ℂ := {z : ℂ | z.im = 0 ∧ 0 ≤ σ * z.re} ∪ ⋃ i ∈ {i : Fin 2 | 0 < σ * (δ i 0).re}, δ i '' Icc 0 1 with hP
  set Q : Set ℂ := {z : ℂ | z.im = 0 ∧ σ * z.re ≤ 0} ∪ ⋃ i ∈ {i : Fin 2 | σ * (δ i 0).re < 0}, δ i '' Icc 0 1 with hQ
  have δcl : ∀ i, IsClosed (δ i '' Icc 0 1) := fun i => (isCompact_Icc.image_of_continuousOn (δcross i).cont).isClosed
  have imc : IsClosed {z : ℂ | z.im = 0} := isClosed_eq Complex.continuous_im continuous_const
  have rec' : Continuous fun z : ℂ => σ * z.re := continuous_const.mul Complex.continuous_re
  have Pc : IsClosed P :=
    (imc.inter (isClosed_le continuous_const rec')).union ((Set.toFinite _).isClosed_biUnion fun i _ => δcl i)
  have Qc : IsClosed Q :=
    (imc.inter (isClosed_le rec' continuous_const)).union ((Set.toFinite _).isClosed_biUnion fun i _ => δcl i)
  -- a point of an arc on the line is an end of it
  have onarc : ∀ i, ∀ z ∈ δ i '' Icc (0 : ℝ) 1, z.im = 0 → z = δ i 0 ∨ z = δ i 1 := by
    rintro i _ ⟨t, ht, rfl⟩ k
    rcases ht.1.lt_or_eq with t0 | t0
    · rcases ht.2.lt_or_eq with t1 | t1
      · exact absurd ((δcross i).inner t ⟨t0, t1⟩) (by rw [k]; exact lt_irrefl _)
      · exact Or.inr (by rw [t1])
    · exact Or.inl (by rw [← t0])
  have PQ : ∀ z ∈ P, z ∈ Q → z = 0 := by
    intro z zP zQ
    have posz : ∀ i, 0 < σ * (δ i 0).re → z ∈ δ i '' Icc (0 : ℝ) 1 → z.im = 0 → 0 < σ * z.re := by
      intro i hi hz k
      have both : 0 < σ * (δ i 0).re ∧ 0 < σ * (δ i 1).re :=
        (samesign i).resolve_right fun m => absurd m.1 (not_lt.2 hi.le)
      rcases onarc i z hz k with e | e <;> rw [e]
      · exact both.1
      · exact both.2
    have negz : ∀ i, σ * (δ i 0).re < 0 → z ∈ δ i '' Icc (0 : ℝ) 1 → z.im = 0 → σ * z.re < 0 := by
      intro i hi hz k
      have both : σ * (δ i 0).re < 0 ∧ σ * (δ i 1).re < 0 :=
        (samesign i).resolve_left fun m => absurd m.1 (not_lt.2 hi.le)
      rcases onarc i z hz k with e | e <;> rw [e]
      · exact both.1
      · exact both.2
    rcases zP with ⟨k1, k2⟩ | zP <;> rcases zQ with ⟨m1, m2⟩ | zQ
    · have : σ * z.re = 0 := le_antisymm m2 k2
      exact Complex.ext ((mul_eq_zero.1 this).resolve_left σ0) k1
    · obtain ⟨j, hj, hz⟩ := mem_iUnion₂.1 zQ
      exact absurd (negz j hj hz k1) (not_lt.2 k2)
    · obtain ⟨i, hi, hz⟩ := mem_iUnion₂.1 zP
      exact absurd (posz i hi hz m1) (not_lt.2 m2)
    · obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.1 zP
      obtain ⟨j, hj, hzj⟩ := mem_iUnion₂.1 zQ
      have ij : i ≠ j := by
        rintro rfl
        exact lt_asymm (show 0 < σ * (δ i 0).re from hi) hj
      exfalso
      by_cases k : z.im = 0
      · exact lt_asymm (posz i hi hzi k) (negz j hj hzj k)
      have zint : ∀ l, z ∈ δ l '' Icc (0 : ℝ) 1 → ∃ t ∈ Ioo (0 : ℝ) 1, δ l t = z := by
        rintro l ⟨t, ht, e⟩
        rcases ht.1.lt_or_eq with t0 | t0
        · rcases ht.2.lt_or_eq with t1 | t1
          · exact ⟨t, ⟨t0, t1⟩, e⟩
          · exact absurd (e ▸ δend l t (Or.inr t1)) k
        · exact absurd (e ▸ δend l t (Or.inl t0.symm)) k
      obtain ⟨t, ht, e1⟩ := zint i hzi
      obtain ⟨u, hu, e2⟩ := zint j hzj
      have h1 := dδ i t (Ioo_subset_Icc_self ht)
      have h2 := dδ j u (Ioo_subset_Icc_self hu)
      rw [e1] at h1
      rw [e2, h1] at h2
      have dis : Disjoint (phys (x.key J₀ J₁ κ) i '' withRails) (phys (x.key J₀ J₁ κ) j '' withRails) := by
        have d01 := gates.disj
        fin_cases i <;> fin_cases j
        · exact absurd rfl ij
        · exact d01
        · exact d01.symm
        · exact absurd rfl ij
      exact disjoint_left.1 dis (mem_image_of_mem _ (mkw t (Ioo_subset_Icc_self ht)))
        (h2 ▸ mem_image_of_mem _ (mkw u (Ioo_subset_Icc_self hu)))
  -- the values along the segment
  have inPQ : ∀ u ∈ uIcc 0 τ, Fd u ∈ P ∪ Q := by
    intro u uI
    rcases (Fdeq _ (realim u)).1.lt_or_eq with k | k
    swap
    · rcases le_total 0 (σ * (Fd u).re) with m | m
      · exact Or.inl (Or.inl ⟨k.symm, m⟩)
      · exact Or.inr (Or.inl ⟨k.symm, m⟩)
    have du : x.d.f (pt (Fd u)) = c (realPt u) := (Fdeq _ (realim u)).2
    have qd : c (realPt u) ∈ x.d.region := du ▸ hd.1.2.2.1.mapsTo ⟨_, k, rfl⟩
    have qT : c (realPt u) ∈ T₀ := by
      by_contra m
      exact cout u (grow _ hd.1.2.1.1 growd _ (cbd u) (fun n => n.elim m (cu u uI)) qd)
    obtain ⟨i, z, hz, e⟩ := mem_iUnion.1 qT
    have zr : z ∈ rect := by
      by_contra m
      exact ((gates.clear i).off z ⟨tsub hz, m⟩).1 (e ▸ qd)
    have ez : z = ⟨0, z.im⟩ := Complex.ext hz.2 rfl
    have zI : z.im ∈ Ioo (0 : ℝ) 1 := zr.2
    have h1 := dδ i z.im (Ioo_subset_Icc_self zI)
    rw [← ez, e, ← du] at h1
    have h2 : pt (δ i z.im) = pt (Fd u) := hd.1.2.2.1.injOn ⟨_, δin i _ zI, rfl⟩ ⟨_, k, rfl⟩ h1
    have h3 : δ i z.im = Fd u := OnePoint.coe_injective h2
    have mem : Fd u ∈ δ i '' Icc (0 : ℝ) 1 := h3 ▸ mem_image_of_mem _ (Ioo_subset_Icc_self zI)
    rcases samesign i with m | m
    · exact Or.inl (Or.inr (mem_iUnion₂.2 ⟨i, m.1, mem⟩))
    · exact Or.inr (Or.inr (mem_iUnion₂.2 ⟨i, m.1, mem⟩))
  set S : Set ℂ := (fun l : ℝ => Fd ((l * τ : ℝ) : ℂ)) '' Ioc 0 1 with hS
  have Spre : IsPreconnected S := by
    refine isPreconnected_Ioc.image _ ?_
    exact Fdc.comp (Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)).continuousOn
      fun u _ => realim _
  have Sne : ∀ z ∈ S, z ≠ 0 := by
    rintro _ ⟨l, hl, rfl⟩
    exact Fdne _ (mul_ne_zero hl.1.ne' τ0)
  have seg : ∀ l ∈ Ioc (0 : ℝ) 1, l * τ ∈ uIcc 0 τ := by
    intro l hl
    rcases le_total 0 τ with k | k
    · rw [uIcc_of_le k]
      exact ⟨mul_nonneg hl.1.le k, mul_le_of_le_one_left k hl.2⟩
    · rw [uIcc_of_ge k]
      exact ⟨by nlinarith [hl.2], mul_nonpos_of_nonneg_of_nonpos hl.1.le k⟩
  have τmem : Fd τ ∈ S := ⟨1, ⟨one_pos, le_rfl⟩, by simp only [one_mul]⟩
  have SP : (S ∩ P).Nonempty := by
    set δ' := min ε |τ| / 2 with hδ'
    have τp : 0 < |τ| := abs_pos.2 τ0
    have δp : 0 < δ' := half_pos (lt_min ε0 τp)
    have δ2 : δ' < ε := lt_of_lt_of_le (half_lt_self (lt_min ε0 τp)) (min_le_left _ _)
    have δ3 : δ' < |τ| := lt_of_lt_of_le (half_lt_self (lt_min ε0 τp)) (min_le_right _ _)
    have ax : |σ * δ'| < ε := by rw [abs_mul, σa, one_mul, abs_of_pos δp]; exact δ2
    have σx : 0 < σ * (σ * δ') := by rw [← mul_assoc, σσ, one_mul]; exact δp
    obtain ⟨i1, pos1, -⟩ := monod _ ax
    have στa : σ * τ = |τ| := by
      have : |σ * τ| = |τ| := by rw [abs_mul, σa, one_mul]
      rw [← this, abs_of_pos στ]
    have τe : τ = σ * |τ| := by rw [← στa, ← mul_assoc, σσ, one_mul]
    have l1 : δ' / |τ| * τ = σ * δ' := by
      conv_lhs => arg 2; rw [τe]
      field_simp
    have lm : δ' / |τ| ∈ Ioc (0 : ℝ) 1 := ⟨div_pos δp τp, (div_le_one τp).2 δ3.le⟩
    refine ⟨Fd ((σ * δ' : ℝ) : ℂ), ⟨_, lm, ?_⟩, Or.inl ⟨i1, (pos1 σx).le⟩⟩
    show Fd ((δ' / |τ| * τ : ℝ) : ℂ) = _
    rw [l1]
  have SnQ : ¬ (S ∩ Q).Nonempty := by
    intro SQ
    have cover : S ⊆ P ∪ Q := by
      rintro _ ⟨l, hl, rfl⟩
      exact inPQ _ (seg l hl)
    obtain ⟨z, zS, zP, zQ⟩ := isPreconnected_closed_iff.1 Spre P Q Pc Qc cover SP SQ
    exact Sne z zS (PQ z zP zQ)
  have wpos : 0 < σ * (Fd τ).re := by
    have nQ : Fd τ ∉ Q := fun k => SnQ ⟨_, τmem, k⟩
    by_contra k
    exact nQ (Or.inl ⟨imd, not_lt.1 k⟩)
  refine ⟨σ * τ, σ * (Fd τ).re, στ, wpos, ?_, ?_⟩
  · have e : σ * (σ * τ) = τ := by rw [← mul_assoc, σσ, one_mul]
    rw [e]
    have := Falim τ
    rwa [Faτ] at this
  · have e : σ * (σ * τ) = τ := by rw [← mul_assoc, σσ, one_mul]
    have e' : σ * (σ * (Fd τ).re) = (Fd τ).re := by rw [← mul_assoc, σσ, one_mul]
    rw [e, e']
    have := Fdlim τ
    rwa [ofReal_of_im imd] at this

/-- The common stretch of the far side is seen through `c` on the side `s` by both charts. -/
theorem farSeen : FarSeenStep := by
  intro J₀ J₁ κ r₀ r₁ ρ N₀ B₀ phys W x₀ x R Φ s c V rc rg F E hκ₀ hroom h ok hs arc first G near
  refine ⟨∅, fun r h1 h2 _ => ?_⟩
  obtain ⟨-, hcl, hev⟩ := far_stretch E hκ₀ hroom h ok hs G r h1 h2
  have r0 : 0 < r := G.pos.trans h1
  refine seen_core E hκ₀ hroom h ok hs first r0 (fun y y0 yr => ?_) hcl hev (fun i => ?_)
  · rcases le_or_gt y rg with k | k
    · exact near_off_cap E hκ₀ hroom h ok hs arc near y y0 k
    · exact (far_stretch E hκ₀ hroom h ok hs G y k (yr.trans_lt h2)).1
  · exact G.offGate r h1 (far_stretch E hκ₀ hroom h ok hs G r h1 h2).1 hcl i

theorem farSeenStep : FarSeenStep := farSeen

end IGBlueprint.Lib.N11_4

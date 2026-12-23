import IGBlueprint.Lib.N79_1PosOpnPts
import IGBlueprint.Lib.N79_1PosStaLaw
import IGBlueprint.Lib.N79_1Edge

/-!
# Step 1a of 79.1, `ShortStep`: curves

`apart_map`: two simple curves which do not branch still do not after an injective map and stops. `cap_through`: a curve in the closed half-plane
leaves the half disc when it first meets the half circle.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N79_1PosSho

open IGBlueprint IGBlueprint.Lib.N79_1Nest
open IGBlueprint.Lib.N79_1Pos (ApartRays capOut part_time)
open IGBlueprint.Lib.N79_1PosSta (place Arc)

/-! ### Curves which do not branch -/

theorem map_image {C : Curve} {F : SphereMap} {φ : unitInterval → unitInterval} (hm : StrictMono φ) (hs : Function.Surjective φ)
    (hr : ∀ u : unitInterval, (C.map F).run (φ u) = F (C.run u)) (a b : unitInterval) :
    (C.map F).run '' Icc (φ a : ℝ) (φ b) = F '' (C.run '' Icc (a : ℝ) b) := by
  apply Subset.antisymm
  · rintro _ ⟨t, ht, rfl⟩
    have htI : t ∈ unitInterval := ⟨(φ a).2.1.trans ht.1, ht.2.trans (φ b).2.2⟩
    obtain ⟨u, hu⟩ := hs ⟨t, htI⟩
    have hut : ((φ u : unitInterval) : ℝ) = t := congrArg Subtype.val hu
    have h1 : a ≤ u := hm.le_iff_le.1 (show φ a ≤ φ u by rw [hu]; exact ht.1)
    have h2 : u ≤ b := hm.le_iff_le.1 (show φ u ≤ φ b by rw [hu]; exact ht.2)
    exact ⟨C.run u, ⟨u, ⟨h1, h2⟩, rfl⟩, by rw [← hut, hr]⟩
  · rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    have htI : t ∈ unitInterval := ⟨a.2.1.trans ht.1, ht.2.trans b.2.2⟩
    exact ⟨φ ⟨t, htI⟩, ⟨hm.monotone (show a ≤ ⟨t, htI⟩ from ht.1),
      hm.monotone (show (⟨t, htI⟩ : unitInterval) ≤ b from ht.2)⟩, hr ⟨t, htI⟩⟩

theorem noBranch_map {C D : Curve} {F : SphereMap} {E : Set Sph} (hE : IsCompact E) (hF : ContinuousOn F E) (hi : InjOn F E)
    (hCE : C.trace ⊆ E) (hDE : D.trace ⊆ E) (hC : C.Simple) (hD : D.Simple) (h : NoBranch C D) :
    NoBranch (C.map F) (D.map F) ∧ (C.map F).Simple ∧ (D.map F).Simple := by
  obtain ⟨φ, hm, -, hs, -, h1, hr, -⟩ := N6_4.exists_map_clock hE hCE hF hi (N6_4.not_subsingleton_of_simple hC)
  obtain ⟨ψ, hm', -, hs', -, h1', hr', -⟩ := N6_4.exists_map_clock hE hDE hF hi (N6_4.not_subsingleton_of_simple hD)
  have hsim : ∀ {C : Curve} {φ : unitInterval → unitInterval}, C.trace ⊆ E → C.Simple → Function.Surjective φ →
      (∀ u : unitInterval, (C.map F).run (φ u) = F (C.run u)) → (C.map F).Simple := by
    intro C φ hCE hC hs hr x hx y hy hxy
    obtain ⟨u, hu⟩ := hs ⟨x, hx⟩
    obtain ⟨v, hv⟩ := hs ⟨y, hy⟩
    have hux : ((φ u : unitInterval) : ℝ) = x := congrArg Subtype.val hu
    have hvy : ((φ v : unitInterval) : ℝ) = y := congrArg Subtype.val hv
    rw [← hux, ← hvy, hr, hr] at hxy
    have huv : u = v := Subtype.ext (hC u.2 v.2 (hi (hCE ⟨u, u.2, rfl⟩) (hCE ⟨v, v.2, rfl⟩) hxy))
    rw [← hux, ← hvy, huv]
  refine ⟨?_, hsim hCE hC hs hr, hsim hDE hD hs' hr'⟩
  intro p0 p q0 q hp0 hpp hp1 hq0 hqq hq1 himg hst
  obtain ⟨a0, ha0⟩ := hs ⟨p0, hp0, (hpp.trans hp1).le⟩
  obtain ⟨a, ha⟩ := hs ⟨p, hp0.trans hpp.le, hp1.le⟩
  obtain ⟨b0, hb0⟩ := hs' ⟨q0, hq0, (hqq.trans hq1).le⟩
  obtain ⟨b, hb⟩ := hs' ⟨q, hq0.trans hqq.le, hq1.le⟩
  have e0 : ((φ a0 : unitInterval) : ℝ) = p0 := congrArg Subtype.val ha0
  have e : ((φ a : unitInterval) : ℝ) = p := congrArg Subtype.val ha
  have f0 : ((ψ b0 : unitInterval) : ℝ) = q0 := congrArg Subtype.val hb0
  have f : ((ψ b : unitInterval) : ℝ) = q := congrArg Subtype.val hb
  have haa : a0 < a := hm.lt_iff_lt.1 (show ((φ a0 : unitInterval) : ℝ) < φ a by rw [e0, e]; exact hpp)
  have hbb : b0 < b := hm'.lt_iff_lt.1 (show ((ψ b0 : unitInterval) : ℝ) < ψ b by rw [f0, f]; exact hqq)
  have ha1 : a < 1 := hm.lt_iff_lt.1 (show φ a < φ 1 by
    rw [h1]; show ((φ a : unitInterval) : ℝ) < 1; rw [e]; exact hp1)
  have hb1 : b < 1 := hm'.lt_iff_lt.1 (show ψ b < ψ 1 by
    rw [h1']; show ((ψ b : unitInterval) : ℝ) < 1; rw [f]; exact hq1)
  rw [← e0, ← e, ← f0, ← f, map_image hm hs hr, map_image hm' hs' hr'] at himg
  rw [← e0, ← f0, hr, hr'] at hst
  have subC : ∀ x y : unitInterval, C.run '' Icc (x : ℝ) y ⊆ E := fun x y => by
    rintro _ ⟨t, ht, rfl⟩; exact hCE ⟨t, ⟨x.2.1.trans ht.1, ht.2.trans y.2.2⟩, rfl⟩
  have subD : ∀ x y : unitInterval, D.run '' Icc (x : ℝ) y ⊆ E := fun x y => by
    rintro _ ⟨t, ht, rfl⟩; exact hDE ⟨t, ⟨x.2.1.trans ht.1, ht.2.trans y.2.2⟩, rfl⟩
  obtain ⟨u, hu, v, hv, huv⟩ := h a0 a b0 b a0.2.1 haa ha1 b0.2.1 hbb hb1
    ((hi.image_eq_image_iff (subC _ _) (subD _ _)).1 himg) (hi (hCE ⟨a0, a0.2, rfl⟩) (hDE ⟨b0, b0.2, rfl⟩) hst)
  have huI : u ∈ unitInterval := ⟨a.2.1.trans hu.1.le, hu.2⟩
  have hvI : v ∈ unitInterval := ⟨b.2.1.trans hv.1.le, hv.2⟩
  refine ⟨φ ⟨u, huI⟩, ⟨?_, (φ _).2.2⟩, ψ ⟨v, hvI⟩, ⟨?_, (ψ _).2.2⟩, ?_⟩
  · rw [← e]; exact hm (show a < ⟨u, huI⟩ from hu.1)
  · rw [← f]; exact hm' (show b < ⟨v, hvI⟩ from hv.1)
  · rw [← e, ← f, map_image hm hs hr, map_image hm' hs' hr']
    exact congrArg (F '' ·) huv

/-- Pieces of curves which do not branch do not branch. -/
theorem noBranch_part {C D : Curve} (hC : C.Simple) (hD : D.Simple) (h : NoBranch C D) {a b a' b' : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hb : b ≤ 1) (ha' : 0 ≤ a') (hab' : a' < b') (hb' : b' ≤ 1) : NoBranch (C.part a b) (D.part a' b') := by
  obtain ⟨k, k0, k1, kc, km, kr, ki⟩ := part_time hC ha hab hb
  obtain ⟨l, l0, l1, lc, lm, lr, li⟩ := part_time hD ha' hab' hb'
  have kim := kc.image_Icc_of_monotoneOn hab.le km.monotoneOn
  have lim := lc.image_Icc_of_monotoneOn hab'.le lm.monotoneOn
  rw [k0, k1] at kim
  rw [l0, l1] at lim
  intro p0 p q0 q hp0 hpp hp1 hq0 hqq hq1 himg hst
  obtain ⟨x0, hx0, rfl⟩ : p0 ∈ k '' Icc a b := by rw [kim]; exact ⟨hp0, (hpp.trans hp1).le⟩
  obtain ⟨x, hx, rfl⟩ : p ∈ k '' Icc a b := by rw [kim]; exact ⟨hp0.trans hpp.le, hp1.le⟩
  obtain ⟨y0, hy0, rfl⟩ : q0 ∈ l '' Icc a' b' := by rw [lim]; exact ⟨hq0, (hqq.trans hq1).le⟩
  obtain ⟨y, hy, rfl⟩ : q ∈ l '' Icc a' b' := by rw [lim]; exact ⟨hq0.trans hqq.le, hq1.le⟩
  have hxx : x0 < x := (km.lt_iff_lt hx0 hx).1 hpp
  have hyy : y0 < y := (lm.lt_iff_lt hy0 hy).1 hqq
  have hxb : x < b := (km.lt_iff_lt hx ⟨hab.le, le_rfl⟩).1 (by rw [k1]; exact hp1)
  have hyb : y < b' := (lm.lt_iff_lt hy ⟨hab'.le, le_rfl⟩).1 (by rw [l1]; exact hq1)
  rw [ki x0 hx0 x hx hxx.le, li y0 hy0 y hy hyy.le] at himg
  rw [kr x0 hx0, lr y0 hy0] at hst
  have x00 : 0 ≤ x0 := ha.trans hx0.1
  have y00 : 0 ≤ y0 := ha'.trans hy0.1
  obtain ⟨u, hu, v, hv, huv⟩ := h x0 x y0 y x00 hxx (hxb.trans_le hb) y00 hyy (hyb.trans_le hb') himg hst
  -- cut the longer arc
  have hend := finish_eq hC hD x00 hxx.le (hxb.trans_le hb).le y00 hyy.le (hyb.trans_le hb').le himg hst
  obtain ⟨g, g0, g1, gc, gm, gmap, gr, gi⟩ := arc_change hC hD (x00.trans hxx.le) hu.1.le hu.2 (y00.trans hyy.le) hv.1.le hv.2 huv hend
  have mx : x ∈ Icc x u := ⟨le_rfl, hu.1.le⟩
  obtain ⟨z, hz, hz'⟩ : ∃ z ∈ Ioo x (min u b), g z < b' := by
    have h1 : ∀ᶠ z in 𝓝[Icc x u] x, g z < b' := (gc x mx).eventually (gt_mem_nhds (by rw [g0]; exact hyb))
    have h2 : ∀ᶠ z in 𝓝[>] x, g z < b' := by
      rw [← nhdsWithin_Ioc_eq_nhdsGT hu.1]
      exact h1.filter_mono (nhdsWithin_mono _ Ioc_subset_Icc_self)
    obtain ⟨z, h3, h4⟩ := (h2.and (Ioo_mem_nhdsGT (lt_min hu.1 hxb))).exists
    exact ⟨z, h4, h3⟩
  have mz : z ∈ Icc x u := ⟨hz.1.le, (hz.2.trans_le (min_le_left _ _)).le⟩
  have zb : z < b := hz.2.trans_le (min_le_right _ _)
  have hzab : z ∈ Icc a b := ⟨hx.1.trans hz.1.le, zb.le⟩
  have hyg : y < g z := g0 ▸ gm mx mz hz.1
  have hgab : g z ∈ Icc a' b' := ⟨hy.1.trans hyg.le, hz'.le⟩
  refine ⟨k z, ⟨km hx hzab hz.1, ?_⟩, l (g z), ⟨lm hy hgab hyg, ?_⟩, ?_⟩
  · rw [← k1]; exact km.monotoneOn hzab ⟨hab.le, le_rfl⟩ hzab.2
  · rw [← l1]; exact lm.monotoneOn hgab ⟨hab'.le, le_rfl⟩ hgab.2
  · rw [ki x hx z hzab hz.1.le, li y hy _ hgab hyg.le, gi z mz]

theorem apart_through {C D : Curve} (hC : C.Simple) (hD : D.Simple) (h : NoBranch C D) (K M : Set Sph) :
    ApartRays (C.through K) (D.through M) := by
  intro u v u' v' hu huv hv hu' huv' hv' hs hs'
  have hT := N15_3G1Cut.firstTime_mem C K
  have hS := N15_3G1Cut.firstTime_mem D M
  have key : ∀ {C : Curve} {σ u v : ℝ}, σ ∈ Icc (0:ℝ) 1 → 0 ≤ u → u < v → v ≤ 1 → ((C.part 0 σ).part u v).Simple →
      (C.part 0 σ).part u v = C.part (σ * u) (σ * v) ∧ 0 ≤ σ * u ∧ σ * u < σ * v ∧ σ * v ≤ 1 := by
    intro C σ u v hσ hu huv hv hs
    have e := N50_2Fin.TailE.part_part C hσ (a := u) (b := v) ⟨hu, huv.le.trans hv⟩ ⟨hu.trans huv.le, hv⟩
    have hpos : 0 < σ := by
      refine lt_of_le_of_ne hσ.1 fun h0 => ?_
      rw [e, ← h0, zero_mul, zero_mul] at hs
      have h1 := hs (x₁ := 0) ⟨le_rfl, zero_le_one⟩ (x₂ := 1) ⟨zero_le_one, le_rfl⟩ (by
        rw [N48_3Fin.part_run C ⟨le_rfl, zero_le_one⟩ ⟨le_rfl, zero_le_one⟩, N48_3Fin.part_run C ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩]
        simp)
      exact zero_ne_one h1
    exact ⟨e, mul_nonneg hσ.1 hu, mul_lt_mul_of_pos_left huv hpos, (mul_le_mul hσ.2 hv (hu.trans huv.le) zero_le_one).trans_eq (one_mul 1)⟩
  obtain ⟨e, a1, a2, a3⟩ := key hT hu huv hv hs
  obtain ⟨e', b1, b2, b3⟩ := key hS hu' huv' hv' hs'
  show NoBranch ((C.part 0 _).part u v) ((D.part 0 _).part u' v')
  rw [e, e']
  exact noBranch_part hC hD h a1 a2 a3 b1 b2 b3

/-- **Images of curves which do not branch.** -/
theorem apart_map {C D : Curve} {F : SphereMap} {E : Set Sph} (hE : IsCompact E) (hF : ContinuousOn F E) (hi : InjOn F E)
    (hCE : C.trace ⊆ E) (hDE : D.trace ⊆ E) (hC : C.Simple) (hD : D.Simple) (h : NoBranch C D) (K M : Set Sph) :
    ApartRays ((C.map F).through K) ((D.map F).through M) := by
  obtain ⟨h1, h2, h3⟩ := noBranch_map hE hF hi hCE hDE hC hD h
  exact apart_through h2 h3 h1 K M

/-! ### The half disc and the half circle -/

theorem mem_arc {z : ℂ} (h0 : 0 ≤ z.im) : pt z ∈ Arc ↔ ‖z‖ = 1 := by
  show pt z ∈ (N6_3Nest.arc 1).trace ↔ _
  rw [N6_3Nest.arc_trace]
  constructor
  · rintro ⟨u, e⟩
    have e' : N6_3Nest.arcF 1 u = z := OnePoint.coe_injective e
    rw [← e']; exact N6_3Nest.norm_arcF zero_le_one _
  · intro h
    have h1 := Complex.arg_nonneg_iff.2 h0
    have h2 := Complex.arg_le_pi z
    have hpi := Real.pi_pos
    refine ⟨⟨1 - z.arg / π, by rw [sub_nonneg, div_le_one hpi]; exact h2, by have := div_nonneg h1 hpi.le; linarith⟩, ?_⟩
    refine congrArg pt ?_
    show ((1 : ℝ) : ℂ) * Complex.exp (((π * (1 - (1 - z.arg / π)) : ℝ) : ℂ) * Complex.I) = z
    rw [show π * (1 - (1 - z.arg / π)) = z.arg by field_simp; ring]
    conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I z, h]

theorem mem_place_arc {r y : ℝ} (hr : 0 < r) {w : ℂ} (h0 : 0 ≤ w.re) : pt w ∈ place r y '' Arc ↔ ‖w - y * Complex.I‖ = r := by
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  set z : ℂ := Complex.I * (w - y * Complex.I) / r with hz
  have hw : place r y (pt z) = pt w := by
    show pt (-Complex.I * r * z + y * Complex.I) = pt w
    congr 1
    rw [hz, mul_assoc, mul_div_cancel₀ _ hrc, ← mul_assoc, neg_mul, Complex.I_mul_I]; ring
  have hn : ‖z‖ = ‖w - y * Complex.I‖ / r := by
    rw [hz, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
  have him : 0 ≤ z.im := by
    rw [hz, Complex.div_ofReal_im, Complex.I_mul_im]
    refine div_nonneg ?_ hr.le
    simpa using h0
  rw [← hw, (N79_1PosSta.aff_inj (N79_1PosSta.scale_ne hr) _).mem_set_image, mem_arc him, hn, div_eq_one_iff_eq hr.ne']

/-- The first exit from the half disc is the first time on the half circle. -/
theorem cap_through {C : Curve} {r y : ℝ} (hr : 0 < r) (h0 : C.run 0 = pt (y * Complex.I))
    (h : (C.through (place r y '' Arc)).trace ⊆ pt '' {w : ℂ | 0 ≤ w.re}) :
    C.through (capOut y r) = C.through (place r y '' Arc) := by
  set K := place r y '' Arc with hK
  have hKc : IsClosed K := N79_1PosSta.closed_image (N79_1PosSta.aff_cont (N79_1PosSta.scale_ne hr) _)
  have hT := N15_3G1Cut.firstTime_mem C K
  set τ := C.firstTime K with hτ
  have hre : ∀ t ∈ Icc 0 τ, ∃ w : ℂ, 0 ≤ w.re ∧ C.run t = pt w := fun t ht => by
    obtain ⟨w, hw, e⟩ := h (by rw [N6_3Fin.trace_through]; exact ⟨t, ht, rfl⟩)
    exact ⟨w, hw, e.symm⟩
  have hnot : ∀ t ∈ Ico 0 τ, C.run t ∉ K := fun t ht hk =>
    absurd (N15_3G1Cut.firstTime_le ⟨ht.1, ht.2.le.trans hT.2⟩ hk) (not_le.2 ht.2)
  -- the distance from the centre
  set d : ℝ → ℝ := fun t => ‖value (C.run t) - y * Complex.I‖ with hd
  have hdc : ContinuousOn d (Icc 0 τ) := fun t ht => by
    obtain ⟨w, -, e⟩ := hre t ht
    have h1 : ContinuousAt value (C.run t) := N4_5.continuousAt_value (by rw [e]; exact OnePoint.coe_ne_infty _)
    exact ((h1.comp (N17_2Window.continuous_run C).continuousAt).sub continuousAt_const).norm.continuousWithinAt
  have hd0 : d 0 = 0 := by simp only [hd, h0]; show ‖(y * Complex.I : ℂ) - y * Complex.I‖ = 0; simp
  have hlt : ∀ t ∈ Ico 0 τ, d t < r := fun t ht => by
    by_contra hn
    obtain ⟨s, hs, e⟩ := intermediate_value_Icc ht.1 (hdc.mono (Icc_subset_Icc_right ht.2.le))
      (show r ∈ Icc (d 0) (d t) from ⟨by rw [hd0]; exact hr.le, not_lt.1 hn⟩)
    have hs' : s ∈ Ico 0 τ := ⟨hs.1, hs.2.trans_lt ht.2⟩
    obtain ⟨w, hw, e1⟩ := hre s ⟨hs'.1, hs'.2.le⟩
    refine hnot s hs' ?_
    rw [e1]
    refine (mem_place_arc hr hw).2 ?_
    rw [← e]; simp only [hd, e1]; rfl
  have hin : ∀ t ∈ Icc 0 τ, d t < r → C.run t ∉ capOut y r := fun t ht hlt h' => by
    obtain ⟨w, hw, e1⟩ := hre t ht
    have h1 : ‖value (C.run t) - y * Complex.I‖ < r := hlt
    rw [e1] at h1
    exact h' ⟨w, ⟨hw, h1⟩, e1.symm⟩
  have hσ := N15_3G1Cut.firstTime_mem C (capOut y r)
  have hle : τ ≤ C.firstTime (capOut y r) := by
    refine le_csInf (insert_nonempty _ _) ?_
    rintro t (rfl | ⟨ht, ht'⟩)
    · exact hT.2
    · by_contra hn
      have : t ∈ Ico 0 τ := ⟨ht.1, not_le.1 hn⟩
      exact hin t ⟨ht.1, this.2.le⟩ (hlt t this) ht'
  have he : C.firstTime (capOut y r) = τ := by
    refine le_antisymm ?_ hle
    by_cases hk : C.run τ ∈ K
    · refine N15_3G1Cut.firstTime_le hT ?_
      obtain ⟨w, hw, e1⟩ := hre τ ⟨hT.1, le_rfl⟩
      rw [e1] at hk ⊢
      rintro ⟨w', ⟨-, h2⟩, e2⟩
      rw [OnePoint.coe_injective e2, (mem_place_arc hr hw).1 hk] at h2
      exact lt_irrefl _ h2
    · have h1 : τ = 1 := by
        by_contra hne
        have hd : Disjoint C.trace K := by
          by_contra hd
          exact hk (N4_6ClosedHit.first_hits hKc hd)
        exact hne (N2_9.firstTime_eq_one fun u hu => disjoint_left.1 hd (N17_2Chart.rep_mem_trace C u) hu)
      rw [h1]; exact hσ.2
  show C.part 0 _ = C.part 0 _
  rw [he]

end IGBlueprint.Lib.N79_1PosSho

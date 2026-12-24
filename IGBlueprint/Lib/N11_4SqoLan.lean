import IGBlueprint.Lib.N11_4SqoGat

/-! # Node 11.4, `FitStep`: the gate lies in the domain

`in_mid`: a rectangle off the banks from the middle to the wall or the path lies in the domain. `in_wall`: the same from a visible point of the wall, if nothing is known of
the middle: a connected set from the path to the goal which the rectangle does not meet keeps it off the middle. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Sqo
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Scw
open IGBlueprint.Lib.N11_4Sqq (Sit hat)
open IGBlueprint.Lib.N7_3Fin (realPt_mem realPt_zero)

/-- The outside of the half plane without a point of the closed half plane is connected. -/
theorem low_conn {q : Sph} (hq : q ∈ closure half) : IsPreconnected (halfᶜ \ {q}) := by
  have T : Tendsto pt (Bornology.cobounded ℂ) (𝓝 pole) := by
    have := OnePoint.tendsto_coe_infty (X := ℂ)
    rwa [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact] at this
  set L : Set Sph := pt '' {z : ℂ | z.im < 0} with hL
  have Lo_ : IsOpen L := OnePoint.isOpenMap_coe _ (isOpen_lt Complex.continuous_im continuous_const)
  have Lh : Disjoint L half := disjoint_left.2 (by
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, e⟩
    have : w = z := OnePoint.coe_injective e
    exact lt_asymm (show z.im < 0 from hz) (this ▸ hw))
  have Lq : q ∉ L := fun h => by
    obtain ⟨p, h1, h2⟩ := mem_closure_iff.1 hq L Lo_ h
    exact disjoint_left.1 Lh h1 h2
  refine ((convex_halfSpace_im_lt 0).isPreconnected.image pt OnePoint.continuous_coe.continuousOn).subset_closure (fun p hp => ⟨fun h => disjoint_left.1 Lh hp h, fun h => Lq (h ▸ hp)⟩) ?_
  rintro p ⟨hp, -⟩
  induction p using OnePoint.rec with
  | infty =>
    refine mem_closure_of_tendsto (f := fun r : ℝ => pt (⟨0, r⟩ : ℂ)) (b := atBot) (T.comp ?_) ((eventually_lt_atBot 0).mono fun r hr => ⟨_, hr, rfl⟩)
    refine tendsto_norm_atTop_iff_cobounded.1 (tendsto_abs_atBot_atTop.congr fun r => ?_)
    rw [show (⟨0, r⟩ : ℂ) = (r : ℂ) * Complex.I from Complex.ext (by simp) (by simp), norm_mul, Complex.norm_I, mul_one, Complex.norm_real]; rfl
  | coe z =>
    have hz : z.im ≤ 0 := not_lt.1 fun h => hp ⟨z, h, rfl⟩
    refine image_closure_subset_closure_image OnePoint.continuous_coe ⟨z, ?_, rfl⟩
    rw [Complex.closure_setOfPred_im_lt]; exact hz

/-- The rail with `im = 1` for `b = true`. -/
def rl (b : Bool) (x : ℝ) : ℂ := ⟨x, if b then 1 else 0⟩

theorem rl_long (b : Bool) {x : ℝ} (hx : x ∈ Icc (-4 : ℝ) 4) : rl b x ∈ long := ⟨abs_le.2 hx, by cases b <;> simp [rl]⟩
theorem rl_inj {b : Bool} {x y : ℝ} (h : rl b x = rl b y) : x = y := congrArg Complex.re h

/-- The segment in the rectangle. -/
def sg (A B : ℂ) (s : ℝ) : ℂ := (1 - s : ℝ) * A + (s : ℝ) * B

theorem sg_cont (A B : ℂ) : Continuous (sg A B) := by unfold sg; fun_prop
theorem sg_zero (A B : ℂ) : sg A B 0 = A := by simp [sg]
theorem sg_one (A B : ℂ) : sg A B 1 = B := by simp [sg]
theorem sg_re (A B : ℂ) (s : ℝ) : (sg A B s).re = (1 - s) * A.re + s * B.re := by simp [sg]
theorem sg_im (A B : ℂ) (s : ℝ) : (sg A B s).im = (1 - s) * A.im + s * B.im := by simp [sg]

theorem long_conv : Convex ℝ long := by
  have : long = (Complex.reLm ⁻¹' Icc (-4) 4) ∩ (Complex.imLm ⁻¹' Icc 0 1) := by
    ext z; exact ⟨fun h => ⟨abs_le.1 h.1, h.2⟩, fun h => ⟨abs_le.2 h.1, h.2⟩⟩
  rw [this]; exact ((convex_Icc _ _).linear_preimage _).inter ((convex_Icc _ _).linear_preimage _)

theorem sg_long {A B : ℂ} (hA : A ∈ long) (hB : B ∈ long) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : sg A B s ∈ long := by
  have := long_conv hA hB (sub_nonneg.2 hs.2) hs.1 (by ring)
  simpa [sg] using this

theorem long_cl : long ⊆ closure N11_4Scw.inner := fun p hp => by
  have h2 : ContinuousWithinAt (fun s : ℝ => (p.re : ℂ) + (s : ℂ) * Complex.I) (Ioo 0 1) p.im := by fun_prop
  have h3 : p.im ∈ closure (Ioo (0 : ℝ) 1) := by rw [closure_Ioo (by norm_num)]; exact hp.2
  have h4 := h2.mem_closure (t := N11_4Scw.inner) h3 fun s hs => ⟨⟨by simpa using hp.1, by simpa using hs.1.le, by simpa using hs.2.le⟩, by simpa using hs⟩
  simpa [Complex.re_add_im] using h4

variable {t : Side} {φ : SphereMap} {V R : Region} {W X P : Set Sph} {g : ℂ → Sph}

theorem im_cl (gc : ContinuousOn g long) {p : ℂ} (hp : p ∈ long) : g p ∈ closure (g '' N11_4Scw.inner) :=
  ((gc p hp).mono fun _ h => h.1).mem_closure_image (long_cl hp)

theorem im_conn (gc : ContinuousOn g long) : IsPreconnected (g '' N11_4Scw.inner) := N11_4Scw.inner_conn.image g (gc.mono fun _ h => h.1)

theorem cl_img (S : Sit t φ V W X P R) : closure V ⊆ φ '' closure half := by
  rw [← S.image_half]
  exact closure_minimal (image_mono subset_closure) (isClosed_closure.isCompact.image_of_continuousOn S.cont).isClosed

/-- **From the middle.** -/
theorem in_mid (S : Sit t φ V W X P R) (hX : ∀ r : ℝ, t.sign * r < 0 → φ (realPt r) ∈ half) (hap : ∀ r : ℝ, t.sign * r < 0 → φ (realPt r) ∉ W ∪ P)
    (hends : pole = φ pole ∨ pole = φ (pt 0)) (he0 : φ (pt 0) ∉ half) (he1 : φ pole ∉ half) (gc : ContinuousOn g long) (gi : InjOn g long)
    (ins : ∀ p ∈ N11_4Scw.inner, g p ∈ half \ (W ∪ X ∪ P)) (gg : ∀ p ∈ long, g p ≠ φ pole) (hWP : W ∪ P ⊆ φ '' closure half) (b : Bool)
    (r1 : ∀ x ∈ Icc (-4 : ℝ) 4, ∃ r : ℝ, t.sign * r < 0 ∧ g (rl b x) = φ (realPt r)) (r2 : ∀ x ∈ Icc (-4 : ℝ) 4, g (rl (!b) x) ∈ W ∪ P) :
    ∀ p ∈ N11_4Scw.inner, g p ∈ R := by
  have hVo : IsOpen V := S.chart.1.2.1.1
  have cn := im_conn gc
  have m0 : (0 : ℝ) ∈ Icc (-4 : ℝ) 4 := by norm_num
  obtain ⟨r, hr, er⟩ := r1 0 m0
  -- it meets the lane
  have meet : (g '' N11_4Scw.inner ∩ V).Nonempty := by
    by_contra hno
    have hno : ∀ p ∈ N11_4Scw.inner, g p ∉ V := fun p hp k => hno ⟨_, ⟨p, hp, rfl⟩, k⟩
    have hnl : ∀ p ∈ long, g p ∉ V := fun p hp k => by
      obtain ⟨_, h1, p', hp', rfl⟩ := mem_closure_iff.1 (im_cl gc hp) V hVo k
      exact hno p' hp' h1
    have q2 : ∀ x ∈ Icc (-4 : ℝ) 4, ∃ r' : ℝ, 0 ≤ t.sign * r' ∧ g (rl (!b) x) = φ (realPt r') := fun x hx => by
      obtain ⟨u, hu, eu⟩ := hWP (r2 x hx)
      have hu' : u ∉ half := fun k => hnl _ (rl_long _ hx) (eu ▸ S.chart.1.2.2.1.mapsTo k)
      rcases N11_4Sqq.two_cases hu hu' with rfl | ⟨r', rfl⟩
      · exact absurd eu.symm (gg _ (rl_long _ hx))
      · exact ⟨r', not_lt.1 fun k => hap r' k (eu ▸ r2 x hx), eu.symm⟩
    obtain ⟨x, hx, r', hr', er'⟩ : ∃ x ∈ Icc (-4 : ℝ) 4, ∃ r' : ℝ, 0 < t.sign * r' ∧ g (rl (!b) x) = φ (realPt r') := by
      have m1 : (1 : ℝ) ∈ Icc (-4 : ℝ) 4 := by norm_num
      obtain ⟨a, ha, ea⟩ := q2 0 m0
      obtain ⟨c, hc, ec⟩ := q2 1 m1
      rcases ha.eq_or_lt with h | h
      · rcases hc.eq_or_lt with h' | h'
        · exfalso
          have : a = c := by rcases side_cases t 1 with e | e <;> rw [mul_one] at e <;> rw [e] at h h' <;> linarith
          exact zero_ne_one (rl_inj (gi (rl_long (!b) m0) (rl_long (!b) m1) (by rw [ea, ec, this])))
        · exact ⟨1, m1, c, h', ec⟩
      · exact ⟨0, m0, a, h, ea⟩
    have lA := rl_long b m0
    have lB := rl_long (!b) hx
    have hsl : ∀ s ∈ Icc (0 : ℝ) 1, sg (rl b 0) (rl (!b) x) s ∈ long := fun s hs => sg_long lA lB hs
    have im_ : ∀ s : ℝ, (sg (rl b 0) (rl (!b) x) s).im = if b then 1 - s else s := fun s => by rw [sg_im]; cases b <;> simp [rl]
    have hsi : ∀ s ∈ Ioo (0 : ℝ) 1, sg (rl b 0) (rl (!b) x) s ∈ N11_4Scw.inner := fun s hs => ⟨hsl s (Ioo_subset_Icc_self hs), by
      rw [im_]; cases b
      · simpa using hs
      · exact ⟨by simpa using hs.2, by simpa using hs.1⟩⟩
    have q2cl : g (rl (!b) x) ∈ closure half := closure_mono (by rintro _ ⟨p, hp, rfl⟩; exact (ins p hp).1) (im_cl gc lB)
    have q2ne : ∀ u ∈ closure half, u ≠ realPt r' → φ u ≠ g (rl (!b) x) := fun u hu hne k => hne (S.inj hu (realPt_mem r') (k.trans er'))
    have r'0 : realPt r' ≠ pt 0 := fun k => by
      rw [← realPt_zero] at k; rw [real_inj k, mul_zero] at hr'; exact lt_irrefl _ hr'
    have n0 : φ (pt 0) ≠ g (rl (!b) x) := q2ne _ (realPt_zero ▸ realPt_mem 0) r'0.symm
    have n1 : φ pole ≠ g (rl (!b) x) := q2ne _ pole_cl (real_fin r').symm
    have gfin : ∀ s ∈ Icc (0 : ℝ) 1, g (sg (rl b 0) (rl (!b) x) s) ≠ pole := fun s hs => by
      rcases hs.1.eq_or_lt with h | h
      · rw [← h, sg_zero, er]; exact N11_4Tfr.half_fin (hX r hr)
      · rcases hs.2.eq_or_lt with h' | h'
        · rw [h', sg_one]
          rcases hends with k | k <;> rw [k]
          exacts [n1.symm, n0.symm]
        · exact N11_4Tfr.half_fin (ins _ (hsi s ⟨h, h'⟩)).1
    have pv : ∀ s ∈ Icc (0 : ℝ) 1, pt (value (g (sg (rl b 0) (rl (!b) x) s))) = g (sg (rl b 0) (rl (!b) x) s) := fun s hs => N17_2Chart.pt_value (gfin s hs)
    have si : InjOn (sg (rl b 0) (rl (!b) x)) (Icc 0 1) := fun s _ s' _ e => by
      have := congrArg Complex.im e
      rw [im_, im_] at this
      cases b <;> simpa using this
    refine IGBlueprint.R11w.Rrd.crosscut' S.chart (fun k => pole_not (S.sub k)) (a := r) (b := 0) (c := r') ?_ (τ := fun s => value (g (sg (rl b 0) (rl (!b) x) s)))
      (value_cont.comp (gc.comp (sg_cont _ _).continuousOn hsl) gfin)
      (fun s hs s' hs' e => si hs hs' (gi (hsl s hs) (hsl s' hs') (by rw [← pv s hs, ← pv s' hs']; exact congrArg pt e)))
      (by rw [pv 0 ⟨le_rfl, zero_le_one⟩, sg_zero, er]) (by rw [pv 1 ⟨zero_le_one, le_rfl⟩, sg_one, er']) (fun s hs => by rw [pv s hs]; exact hnl _ (hsl s hs))
      (low_conn q2cl) (disjoint_left.2 fun p hp k => hp.1 (S.sub k)) (fun s hs => ?_) (by rw [realPt_zero]; exact ⟨he0, n0⟩) ⟨he1, n1⟩
    · rcases side_cases t 1 with e | e <;> rw [mul_one] at e <;> rw [e] at hr hr'
      · exact Or.inl ⟨by linarith, by linarith⟩
      · exact Or.inr ⟨by linarith, by linarith⟩
    · rw [pv s hs]
      rcases hs.1.eq_or_lt with h | h
      · rw [← h, sg_zero, er]; exact fun k => k.1 (hX r hr)
      · rcases hs.2.eq_or_lt with h' | h'
        · rw [h', sg_one]; exact fun k => k.2 rfl
        · exact fun k => k.1 (ins _ (hsi s ⟨h, h'⟩)).1
  have inV : g '' N11_4Scw.inner ⊆ V := N11_4Ssn.comp_max S.comp cn (by rintro _ ⟨p, hp, rfl⟩; exact ⟨(ins p hp).1, fun k => (ins p hp).2 (Or.inl k)⟩) meet
  -- next to the middle lies the domain
  set K : Set Sph := half ∩ φ ⁻¹' (g '' N11_4Scw.inner) with hK
  have eK : φ '' K = g '' N11_4Scw.inner := by rw [hK, image_inter_preimage, S.image_half]; exact inter_eq_right.2 inV
  have rK : realPt r ∈ closure K := S.cl_of inter_subset_left (realPt_mem r) (by rw [eK, ← er]; exact im_cl gc (rl_long b m0))
  have eR : φ '' (half ∩ φ ⁻¹' R) = R := by rw [image_inter_preimage, S.image_half]; exact inter_eq_right.2 S.rsub
  have pR : pole ∈ closure (half ∩ φ ⁻¹' R) := S.cl_of inter_subset_left pole_cl (by rw [eR]; exact S.goal)
  obtain ⟨q, hq⟩ : (half ∩ φ ⁻¹' R).Nonempty := closure_nonempty_iff.1 ⟨_, pR⟩
  have cR : IsPreconnected (half ∩ φ ⁻¹' R) := N11_4Tfr.ret_conn S.chart S.sub (N11_4Ssn.comp_conn S.region) S.rsub
  have sub1 : half ∩ φ ⁻¹' R ⊆ half \ hat φ P := fun p hp => ⟨hp.1, fun k => (R_off S hp.2).2 (Or.inr k.2)⟩
  have near := adj S.hat_closed S.bk_conn (fun p hp => (S.bk_sub hp).1) (disjoint_left.2 fun p hp => (S.bk_sub hp).2) (e := pole) (Or.inl rfl)
    (closure_mono (cR.subset_connectedComponentIn hq sub1) pR) (e' := realPt r) (Or.inr ⟨r, hr, rfl⟩)
  obtain ⟨O, hO, hO'⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 near
  obtain ⟨u, hu, huK⟩ := mem_closure_iff_nhds.1 rK O hO
  have huC := hO' ⟨hu, huK.1⟩
  have csub := connectedComponentIn_subset (half \ hat φ P) q
  have hR : φ '' connectedComponentIn (half \ hat φ P) q ⊆ R := by
    refine N11_4Ssn.comp_max S.region (isPreconnected_connectedComponentIn.image φ (S.cont.mono fun p hp => subset_closure (csub hp).1)) ?_
      ⟨φ q, ⟨q, mem_connectedComponentIn (sub1 hq), rfl⟩, hq.2⟩
    rintro _ ⟨p, hp, rfl⟩
    have h1 : φ p ∈ V := S.chart.1.2.2.1.mapsTo (csub hp).1
    refine ⟨S.sub h1, fun k => k.elim (N11_4Ssn.comp_sub S.comp h1).2 fun k => (csub hp).2 ⟨subset_closure (csub hp).1, k⟩⟩
  exact fun p hp => N11_4Ssn.comp_max S.region cn (by rintro _ ⟨p, hp, rfl⟩; exact ins p hp) ⟨φ u, huK.2, hR ⟨u, huC, rfl⟩⟩ ⟨p, hp, rfl⟩

/-- **From a visible point of the wall.** -/
theorem in_wall (S : Sit t φ V W X P R) {Δ : Set Sph} (Dc : IsPreconnected Δ) (Ds : Δ ⊆ closure V) (Dg : φ pole ∈ Δ) (DP : (P ∩ Δ).Nonempty)
    (gc : ContinuousOn g long) (ins : ∀ p ∈ N11_4Scw.inner, g p ∈ half \ (W ∪ P)) (gD : ∀ p ∈ long, g p ∉ Δ) (hXc : IsClosed X)
    (hXi : ∀ p ∈ X, p ∈ half → ∃ r : ℝ, t.sign * r < 0 ∧ p = φ (realPt r)) {w : ℂ} (hw : w ∈ long) {r₀ : ℝ} (hr₀ : 0 < t.sign * r₀) (e₀ : g w = φ (realPt r₀))
    (wP : g w ∉ P) (wX : g w ∉ X) (near : R ∈ 𝓝[half] (g w)) : ∀ p ∈ N11_4Scw.inner, g p ∈ R := by
  have cn := im_conn gc
  have gh : ∀ p ∈ N11_4Scw.inner, g p ∈ half := fun p hp => (ins p hp).1
  -- small pieces of the rectangle at `w` go into the domain
  have small : ∀ᶠ p in 𝓝[N11_4Scw.inner] w, g p ∈ R := by
    have h1 : Tendsto g (𝓝[N11_4Scw.inner] w) (𝓝[half] (g w)) :=
      tendsto_nhdsWithin_iff.2 ⟨((gc w hw).mono fun _ h => h.1), by filter_upwards [self_mem_nhdsWithin] with p hp using gh p hp⟩
    exact h1.eventually near
  have : (𝓝[N11_4Scw.inner] w).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (long_cl hw)
  by_cases hno : ∀ p ∈ N11_4Scw.inner, g p ∉ X
  · obtain ⟨p, hp, hp'⟩ := (small.and self_mem_nhdsWithin).exists
    have := N11_4Ssn.comp_max S.region cn (by
      rintro _ ⟨p, hp, rfl⟩
      exact ⟨gh p hp, fun k => k.elim (fun k => k.elim (fun k => (ins p hp).2 (Or.inl k)) (hno p hp)) fun k => (ins p hp).2 (Or.inr k)⟩) ⟨_, ⟨p, hp', rfl⟩, hp⟩
    exact fun p hp => this ⟨p, hp, rfl⟩
  exfalso
  push Not at hno
  obtain ⟨e, he, heX⟩ := hno
  have hsl : ∀ s ∈ Icc (0 : ℝ) 1, sg w e s ∈ long := fun s hs => sg_long hw he.1 hs
  have hsi : ∀ s ∈ Ioc (0 : ℝ) 1, sg w e s ∈ N11_4Scw.inner := fun s hs => ⟨hsl s (Ioc_subset_Icc_self hs), by
    have a1 := hw.2.1; have a2 := hw.2.2; have a3 := he.2.1; have a4 := he.2.2
    have b1 := mul_nonneg (sub_nonneg.2 hs.2) a1
    have b2 := mul_pos hs.1 a3
    have b3 := mul_le_mul_of_nonneg_left a2 (sub_nonneg.2 hs.2)
    have b4 := mul_lt_mul_of_pos_left a4 hs.1
    rw [sg_im]; constructor <;> linarith⟩
  have pc : ContinuousOn (fun s => g (sg w e s)) (Icc 0 1) := gc.comp (sg_cont _ _).continuousOn hsl
  set T : Set ℝ := Icc 0 1 ∩ (fun s => g (sg w e s)) ⁻¹' X with hT
  have Tc : IsCompact T := isCompact_Icc.of_isClosed_subset (pc.preimage_isClosed_of_isClosed isClosed_Icc hXc) inter_subset_left
  obtain ⟨m, hm, hmin⟩ := Tc.exists_isLeast ⟨1, ⟨zero_le_one, le_rfl⟩, by show g (sg w e 1) ∈ X; rw [sg_one]; exact heX⟩
  have m0 : 0 < m := lt_of_le_of_ne hm.1.1 fun h => wX (by have := hm.2; rw [← h] at this; simpa [sg_zero] using this)
  have mI : ∀ s ∈ Ioo 0 m, s ∈ Ioc (0 : ℝ) 1 := fun s hs => ⟨hs.1, hs.2.le.trans hm.1.2⟩
  have inR : ∀ s ∈ Ioo 0 m, g (sg w e s) ∈ R := by
    have c1 : IsPreconnected ((fun s => g (sg w e s)) '' Ioo 0 m) := isPreconnected_Ioo.image _ (pc.mono fun s hs => Ioc_subset_Icc_self (mI s hs))
    have h1 : Tendsto (sg w e) (𝓝[>] 0) (𝓝[N11_4Scw.inner] w) := tendsto_nhdsWithin_iff.2
      ⟨((sg_cont w e).tendsto' 0 w (sg_zero _ _)).mono_left nhdsWithin_le_nhds, by filter_upwards [Ioo_mem_nhdsGT m0] with s hs using hsi s (mI s hs)⟩
    obtain ⟨s, hs, hs'⟩ := ((h1.eventually small).and (Ioo_mem_nhdsGT m0)).exists
    have := N11_4Ssn.comp_max S.region c1 (by
      rintro _ ⟨s, hs, rfl⟩
      have h2 := ins _ (hsi s (mI s hs))
      exact ⟨h2.1, fun k => k.elim (fun k => k.elim (fun k => h2.2 (Or.inl k)) fun k => absurd (hmin ⟨Ioc_subset_Icc_self (mI s hs), k⟩) (not_le.2 hs.2)) fun k => h2.2 (Or.inr k)⟩)
      ⟨_, ⟨s, hs', rfl⟩, hs⟩
    exact fun s hs => this ⟨s, hs, rfl⟩
  obtain ⟨r, hr, er⟩ := hXi _ hm.2 (gh _ (hsi m ⟨m0, hm.1.2⟩))
  -- the two connected sets
  set B : Set Sph := (fun s => g (sg w e s)) '' Icc 0 m with hB
  have mIc : Icc 0 m ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl hm.1.2
  have Bcl : IsClosed B := (isCompact_Icc.image_of_continuousOn (pc.mono mIc)).isClosed
  have BR : B ⊆ closure R := by
    rintro _ ⟨s, hs, rfl⟩
    refine closure_mono (show (fun s => g (sg w e s)) '' Ioo 0 m ⊆ R by rintro _ ⟨s, hs, rfl⟩; exact inR s hs) ?_
    exact ((pc s (mIc hs)).mono fun s hs => mIc (Ioo_subset_Icc_self hs)).mem_closure_image (by rw [closure_Ioo m0.ne]; exact hs)
  have Bo : ∀ p ∈ B, p ∉ P ∧ p ∉ Δ := by
    rintro _ ⟨s, hs, rfl⟩
    refine ⟨?_, gD _ (hsl s (mIc hs))⟩
    rcases hs.1.eq_or_lt with h | h
    · show g (sg w e s) ∉ P; rw [← h, sg_zero]; exact wP
    · exact fun k => (ins _ (hsi s ⟨h, (mIc hs).2⟩)).2 (Or.inr k)
  have cV := cl_img S
  have Kc : IsPreconnected (P ∪ Δ) := by
    obtain ⟨p, hp, hp'⟩ := DP
    exact S.conn.union p hp hp' Dc
  have d : Disjoint (closure half ∩ φ ⁻¹' (P ∪ Δ)) (closure half ∩ φ ⁻¹' B) := disjoint_left.2 fun p h1 h2 => h1.2.elim (Bo _ h2.2).1 (Bo _ h2.2).2
  have j1 := S.cont.preimage_isClosed_of_isClosed isClosed_closure Bcl
  have j2 := pre_conn S.cont S.inj (isPreconnected_Icc.image _ (pc.mono mIc)) ((BR.trans (closure_mono S.rsub)).trans cV)
  have j3 := pre_conn S.cont S.inj Kc (union_subset S.img (Ds.trans cV))
  have p0 : realPt r₀ ∈ closure half ∩ φ ⁻¹' B := ⟨realPt_mem r₀, 0, ⟨le_rfl, m0.le⟩, by show g (sg w e 0) = _; rw [sg_zero, e₀]⟩
  have p1 : realPt r ∈ closure half ∩ φ ⁻¹' B := ⟨realPt_mem r, m, ⟨m0.le, le_rfl⟩, er⟩
  have k0 : realPt 0 ∈ closure half ∩ φ ⁻¹' (P ∪ Δ) := ⟨realPt_mem 0, Or.inl (by rw [realPt_zero]; exact S.zero)⟩
  have k1 : pole ∈ closure half ∩ φ ⁻¹' (P ∪ Δ) := ⟨pole_cl, Or.inr Dg⟩
  rcases side_cases t 1 with e | e <;> rw [mul_one] at e <;> rw [e] at hr hr₀
  · exact unlink j1 j2 inter_subset_left j3 inter_subset_left d (by linarith) (by linarith) p1 p0 k0 k1
  · exact unlink j1 j2 inter_subset_left j3 inter_subset_left d (by linarith) (by linarith) p0 p1 k0 k1

end IGBlueprint.Lib.N11_4Sqo

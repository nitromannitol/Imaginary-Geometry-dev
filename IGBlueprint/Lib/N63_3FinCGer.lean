import IGBlueprint.Lib.N63_3FinCCap
import IGBlueprint.Lib.N63_3FinBCpy

/-!
# Node 63.3: the cap at a landing and the chart of the first copy

**`cap_germ`**: a cap at the landing of a curve and a chart of the whole complement of the curve differ by a real germ. `Gm.comp`, `gm_mob`: real germs, composed, and
the Möbius germ `w*z/(w + r*z)`. `nmap_mob`: the chart of an early copy is the chart of the last copy, composed with such a germ.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N63_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (Slit width_pos)
open IGBlueprint.Lib.N59_2Fin (hf)

variable {M : SphereMap} {F : SphereMap} {Z : ℝ → ℂ} {x₀ t' : ℝ} {c : Side} {R : RecordCap} {T : ℂ → ℂ}

/-- **The cap and a chart of the complement.** -/
theorem cap_germ (I : N63_1Fin.Inc M) {Q : ℝ → Sph} (W : Whole M Q 1 c x₀) (hQ : ∀ r ∈ Icc (0 : ℝ) 1, Q r = pt (Z r)) (hZE : ∀ r ∈ Icc (0 : ℝ) 1, ∀ z ∈ H, localCoord M z ≠ Z r)
    (C : Cpd Z x₀ c F t' R T) : ∃ G : ℂ → ℂ, ∃ e, e ≤ 1 ∧ Gm G e ∧ ∀ z ∈ ball (0 : ℂ) e, 0 ≤ z.im → M (pt (G z)) = pt (T z) := by
  have hz0 : ((0 : ℝ) : ℂ) = 0 := Complex.ofReal_zero
  set f := localCoord M with hf
  set E := f '' H with hE
  set g := Function.invFunOn f H with hg
  have hinj : InjOn f H := lc_inj I
  have hgf : ∀ z ∈ H, g (f z) = z := fun z hz => hinj.leftInvOn_invFunOn hz
  have hgE : ∀ v ∈ E, g v ∈ H ∧ f (g v) = v := fun v hv => ⟨Function.invFunOn_mem hv, Function.invFunOn_eq hv⟩
  have Fl : N62_8Fin.Flap E f g := ⟨lc_cont (inc_cts I) W.fin, I.diff, fun z hz => ⟨z, hz, rfl⟩,
    SmallGammaGeodesics.CC.differentiableOn_leftInv N29_7Fin.H_open I.diff hinj hgf, fun v hv => (hgE v hv).1, hgf, fun v hv => (hgE v hv).2, W.bdd⟩
  have hbr : ∀ z ∈ ball (((0 : ℝ) : ℂ)) 1, ‖z‖ < 1 := fun z hz => by rwa [hz0, mem_ball_zero_iff] at hz
  have hcl : ∀ z ∈ ball (((0 : ℝ) : ℂ)) 1, 0 ≤ z.im → z ∈ closure (halfDisk 2) := fun z hz h0 =>
    N62_8Fin.base_sub_closure ⟨h0, (hbr z hz).trans (by norm_num)⟩
  have hhd : ∀ z ∈ ball (((0 : ℝ) : ℂ)) 1 ∩ H, z ∈ halfDisk 2 := fun z hz => ⟨hz.2, by rw [mem_ball_zero_iff]; exact (hbr z hz.1).trans (by norm_num)⟩
  have hreal : ∀ w : ℂ, w.im = 0 → w ∉ E := fun w hw => by
    rintro ⟨z, hz, e⟩
    have h1 : 0 < (f z).im := (inc_pt I hz).2
    rw [e, hw] at h1; exact lt_irrefl _ h1
  have hline : ∀ y : ℝ, |y| < 1 → T (y : ℝ) ∉ E := fun y hy => by
    have hab : |y| ≤ 2 := by linarith
    rcases lt_trichotomy (c.sign * y) 0 with h | h | h
    · obtain ⟨r, hr, e⟩ := C.arc y (show 0 < c.opp.sign * y by rw [N63_1Fin.sign_opp]; linarith) hab
      rintro ⟨z, hz, e'⟩
      exact hZE r hr z hz (e'.trans e)
    · have h3 : y = 0 := by cases c <;> simpa [Side.sign] using h
      rw [h3, hz0, C.foot]; exact hreal _ (by simp)
    · exact hreal _ (C.wall y h hab).1
  have hlc : ContinuousOn T (ball ((0 : ℝ) : ℂ) 1 ∩ {z : ℂ | 0 ≤ z.im}) := C.cont.mono fun z hz => hcl z hz.1 hz.2
  have hsb : ball ((0 : ℝ) : ℂ) 1 ∩ H ⊆ ball ((0 : ℝ) : ℂ) 1 ∩ {z : ℂ | 0 ≤ z.im} := fun z hz => ⟨hz.1, show 0 ≤ z.im from le_of_lt hz.2⟩
  have hmE : MapsTo T (ball ((0 : ℝ) : ℂ) 1 ∩ H) E := by
    have hcv : IsPreconnected (ball ((0 : ℝ) : ℂ) 1 ∩ H) := ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected
    refine mapsTo_iff_image_subset.2 (W.all _ ?_ (hcv.image _ (hlc.mono hsb)) ?_ ?_)
    · rintro _ ⟨z, hz, rfl⟩; exact C.up (hhd z hz)
    · rintro _ ⟨z, hz, rfl⟩ u hu e
      rw [hQ u hu] at e
      exact C.off z (hhd z hz) u hu (OnePoint.coe_injective e)
    · have hy : c.sign * (1 / 2) ∈ c.ray := by show 0 < c.sign * (c.sign * (1 / 2)); rw [sg_sq]; norm_num
      have hya : |c.sign * (1 / 2)| = 1 / 2 := by cases c <;> norm_num [Side.sign, abs_of_pos]
      obtain ⟨h1, h2⟩ := C.wall _ hy (by rw [hya]; norm_num)
      refine ⟨_, h2, ?_⟩
      have h3 : T ((c.sign * (1 / 2) : ℝ) : ℂ) = (((T ((c.sign * (1 / 2) : ℝ) : ℂ)).re : ℝ) : ℂ) := Complex.ext (by simp) (by rw [h1]; simp)
      rw [← h3]
      have hxm : ((c.sign * (1 / 2) : ℝ) : ℂ) ∈ ball ((0 : ℝ) : ℂ) 1 := by
        rw [hz0, mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, hya]; norm_num
      have hx0 : (0 : ℝ) ≤ ((c.sign * (1 / 2) : ℝ) : ℂ).im := by simp
      exact ((hlc _ ⟨hxm, hx0⟩).mono hsb).mem_closure_image (isOpen_ball.inter_closure ⟨hxm, N59_2Fin.mem_closure_uh hx0⟩)
  obtain ⟨G, δ, hδ, hδr, hRH, hup, hl, hfG, hre⟩ := Fl.collar (ψ := T) (p := 0) one_pos hlc (C.diff.mono hhd) hmE
    ((C.inj.mono subset_closure).mono hhd) (fun y hy => hline y (by have := hbr _ hy; rwa [Complex.norm_real, Real.norm_eq_abs] at this))
  -- the value at the root
  have hGr : ∀ x : ℝ, |x| < δ → G x = (((G x).re : ℝ) : ℂ) := fun x hx =>
    Complex.ext (by simp) (by simp [hRH.real x (by rw [hz0, mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact hx)])
  have hrel : ∀ x : ℝ, |x| < δ → localCoord M (((G x).re : ℝ) : ℂ) = T x := fun x hx => by
    rw [← hGr x hx]
    exact hfG x (by rw [hz0, mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact hx) (by simp)
  have hval : ∀ y v : ℝ, localCoord M (y : ℂ) = v → M (realPt y) = realPt v := fun y v e => by
    exact (N4_5.pt_value' (W.fin (y : ℂ) (by simp))).symm.trans (congrArg pt e)
  have hG0 : G 0 = 0 := by
    have h3 := hGr 0 (by simpa using hδ)
    have h4 := hrel 0 (by simpa using hδ)
    rw [hz0] at h3
    rw [hz0, C.foot] at h4
    have hcg : ContinuousAt G 0 := by
      have := hRH.diff.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hδ))
      rwa [hz0] at this
    have h5 : Tendsto (fun x : ℝ => c.sign * (G ((c.sign * x : ℝ) : ℂ)).re) (𝓝[>] (0 : ℝ)) (𝓝 (c.sign * (G 0).re)) := by
      have h6 : Tendsto (fun x : ℝ => ((c.sign * x : ℝ) : ℂ)) (𝓝 (0 : ℝ)) (𝓝 0) := by
        have : Continuous fun x : ℝ => ((c.sign * x : ℝ) : ℂ) := by fun_prop
        have h7 := this.tendsto 0
        simpa using h7
      exact ((Complex.continuous_re.tendsto _).comp (hcg.tendsto.comp (h6.mono_left nhdsWithin_le_nhds))).const_mul _
    have h6 : 0 ≤ c.sign * (G 0).re := by
      refine ge_of_tendsto h5 ?_
      filter_upwards [Ioo_mem_nhdsGT hδ] with x hx
      have hxa : |c.sign * x| = x := by
        rw [show |c.sign * x| = |x| by cases c <;> simp [Side.sign], abs_of_pos hx.1]
      have h9 := hrel _ (show |c.sign * x| < δ by rw [hxa]; exact hx.2)
      obtain ⟨g1, g2⟩ := C.wall (c.sign * x) (by show 0 < c.sign * (c.sign * x); rw [sg_sq]; exact hx.1) (by rw [hxa]; linarith [hx.2])
      have g3 : T ((c.sign * x : ℝ) : ℂ) = (((T ((c.sign * x : ℝ) : ℂ)).re : ℝ) : ℂ) := Complex.ext (by simp) (by rw [g1]; simp)
      exact (W.side _ _ (hval _ _ (h9.trans g3)) g2).le
    rw [h3, W.base _ (hval _ _ h4) h6, hz0]
  obtain ⟨Ψ, r', ρ', hr', hrδ, hgm⟩ := N59_2Fin.exists_germ hδ hRH hl hre
  have hsub := ball_subset_ball (x := (0 : ℂ)) hrδ
  have hm : ∀ z ∈ ball (0 : ℂ) δ, z ∈ ball (((0 : ℝ) : ℂ)) δ := fun z hz => by rwa [hz0]
  refine ⟨G, r', hrδ.trans hδr, ⟨hr', by have := hRH.diff.mono (ball_subset_ball hrδ); rwa [hz0] at this, by have := hgm.injG; rwa [hz0] at this, hG0,
    fun z hz => ?_, fun x hx => ?_, fun z hz => hl z (hm z (hsub hz))⟩, fun z hz h0 => ?_⟩
  rotate_left 2
  · have h3 := hm z (hsub hz)
    have h4 : 0 ≤ (G z).im := by
      rcases h0.eq_or_lt with h5 | h5
      · have h6 := hRH.real z.re (by rw [hz0, mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact (Complex.abs_re_le_norm z).trans_lt (mem_ball_zero_iff.1 (hsub hz)))
        rw [show ((z.re : ℝ) : ℂ) = z from Complex.ext (by simp) (by simp [← h5])] at h6; exact h6.ge
      · rw [hup z h3 h5]
        exact le_of_lt (show 0 < (g (T z)).im from (hgE _ (hmE ⟨ball_subset_ball hδr h3, h5⟩)).1)
    rw [← hfG z h3 h0]; exact (N4_5.pt_value' (W.fin (G z) h4)).symm
  · have h3 := hm z (hsub hz.2)
    rw [hup z h3 hz.1]
    exact (hgE _ (hmE ⟨ball_subset_ball hδr h3, hz.1⟩)).1
  · have h3 : (x : ℂ) ∈ ball (((0 : ℝ) : ℂ)) δ := hm _ (hsub (by rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact hx))
    exact ⟨hRH.real x h3, hRH.deriv.real x h3, hre _ h3⟩

/-! ### Germs -/

/-- The composition of two germs. -/
theorem Gm.comp {G N : ℂ → ℂ} {e e' : ℝ} (h : Gm G e) (h' : Gm N e') : ∃ r ≤ e, Gm (N ∘ G) r ∧ ∀ z ∈ ball (0 : ℂ) r, G z ∈ ball (0 : ℂ) e' := by
  have h1 := (h.diff.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self h.pos))).tendsto
  rw [h.zero] at h1
  obtain ⟨r₀, hr₀, h2⟩ := Metric.eventually_nhds_iff_ball.1 (h1.eventually (ball_mem_nhds 0 h'.pos))
  have H := h.mono (lt_min hr₀ h.pos) (min_le_right r₀ e)
  have hm : MapsTo G (ball 0 (min r₀ e)) (ball 0 e') := fun z hz => h2 z (ball_subset_ball (min_le_left _ _) hz)
  refine ⟨min r₀ e, min_le_right _ _, ⟨H.pos, h'.diff.comp H.diff hm, h'.inj.comp H.inj hm, by simp [h.zero, h'.zero],
    fun z hz => h'.up ⟨H.up hz, hm hz.2⟩, fun x hx => ?_, fun z hz h0 => h'.low _ (hm hz) (H.low z hz h0)⟩, hm⟩
  have hxb : (x : ℂ) ∈ ball (0 : ℂ) (min r₀ e) := by rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact hx
  obtain ⟨a1, a2, a3⟩ := H.real x hx
  have e1 : G x = (((G x).re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [a1])
  have hy : |(G x).re| < e' := by
    have := hm hxb
    rw [e1, mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs] at this; exact this
  obtain ⟨b1, b2, b3⟩ := h'.real _ hy
  rw [← e1] at b1 b2 b3
  have e2 : deriv (N ∘ G) x = deriv N (G x) * deriv G x :=
    deriv_comp _ (h'.diff.differentiableAt (isOpen_ball.mem_nhds (hm hxb))) (H.diff.differentiableAt (isOpen_ball.mem_nhds hxb))
  rw [e2, Complex.mul_im, Complex.mul_re, a2, b2]
  exact ⟨b1, by ring, by simpa using mul_pos b3 a3⟩

/-- The real Möbius germ. -/
theorem gm_mob {w r : ℝ} (hw : 0 < w) (hr : |r| = 1) : Gm (fun z => w * z / (w + r * z)) w := by
  have hd : ∀ z ∈ ball (0 : ℂ) w, (w : ℂ) + r * z ≠ 0 := fun z hz e => by
    have h1 : ‖(r : ℂ) * z‖ = w := by rw [show (r : ℂ) * z = -(w : ℂ) by linear_combination e, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hw]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hr, one_mul] at h1
    rw [mem_ball_zero_iff, h1] at hz; exact lt_irrefl _ hz
  have hrb : ∀ x : ℝ, |x| < w → (x : ℂ) ∈ ball (0 : ℂ) w := fun x hx => by rwa [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
  have him : ∀ z ∈ ball (0 : ℂ) w, ((w : ℂ) * z / (w + r * z)).im = w ^ 2 * z.im / Complex.normSq (w + r * z) := fun z _ => by
    rw [Complex.div_im]
    simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im]
    ring
  have hns : ∀ z ∈ ball (0 : ℂ) w, 0 < Complex.normSq ((w : ℂ) + r * z) := fun z hz => Complex.normSq_pos.2 (hd z hz)
  have hder : ∀ z ∈ ball (0 : ℂ) w, HasDerivAt (fun z : ℂ => (w : ℂ) * z / (w + r * z)) ((w : ℂ) ^ 2 / (w + r * z) ^ 2) z := fun z hz => by
    have h1 : HasDerivAt (fun z : ℂ => (w : ℂ) * z) w z := by simpa using (hasDerivAt_id z).const_mul (w : ℂ)
    have h2 : HasDerivAt (fun z : ℂ => (w : ℂ) + r * z) r z := by simpa using ((hasDerivAt_id z).const_mul (r : ℂ)).const_add (w : ℂ)
    refine (h1.div h2 (hd z hz)).congr_deriv ?_
    congr 1; ring
  refine ⟨hw, fun z hz => (hder z hz).differentiableAt.differentiableWithinAt, fun z hz v hv e => ?_, by simp, fun z hz => ?_, fun x hx => ⟨?_, ?_⟩, fun z hz h0 => ?_⟩
  · have e : (w : ℂ) * z / (w + r * z) = w * v / (w + r * v) := e
    rw [div_eq_div_iff (hd z hz) (hd v hv)] at e
    have h3 : (w : ℂ) ^ 2 * (z - v) = 0 := by linear_combination e
    have h4 : (w : ℂ) ^ 2 ≠ 0 := pow_ne_zero _ (by exact_mod_cast hw.ne')
    exact sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left h4)
  · show 0 < ((w : ℂ) * z / (w + r * z)).im
    rw [him z hz.2]
    exact div_pos (mul_pos (by positivity) hz.1) (hns z hz.2)
  · show ((w : ℂ) * x / (w + r * x)).im = 0
    rw [him x (hrb x hx)]; simp
  · rw [(hder x (hrb x hx)).deriv]
    have h5 : (w : ℝ) + r * x ≠ 0 := fun e => hd x (hrb x hx) (by exact_mod_cast congrArg (fun q : ℝ => (q : ℂ)) e)
    have h6 : (w : ℂ) ^ 2 / (w + r * x) ^ 2 = ((w ^ 2 / (w + r * x) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [h6]
    exact ⟨Complex.ofReal_im _, by rw [Complex.ofReal_re]; positivity⟩
  · show ((w : ℂ) * z / (w + r * z)).im < 0
    rw [him z hz]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) h0) (hns z hz)

/-- **The chart of an early copy** near its start. -/
theorem nmap_mob {a : Arrival} (S : Slit a.stem a.z a.x a.port a.seam) (j : ℕ) :
    ∃ N : ℂ → ℂ, Gm N a.width ∧ ∀ z ∈ ball (0 : ℂ) a.width, nmap a a.turns (pt z) = nmap a j (pt (N z)) := by
  have hw := width_pos S
  by_cases hj : j < a.turns
  · refine ⟨_, gm_mob hw (r := a.chosen.sign) (by cases a.chosen <;> simp [Side.sign]), fun z hz => ?_⟩
    have hs : (a.chosen.sign : ℂ) * a.chosen.sign = 1 := by exact_mod_cast sgn_mul a.chosen
    have hs0 : (a.chosen.sign : ℂ) ≠ 0 := fun h => by rw [h, mul_zero] at hs; exact zero_ne_one hs
    have hw0 : (a.width : ℂ) ≠ 0 := by exact_mod_cast hw.ne'
    have hd : (a.width : ℂ) + a.chosen.sign * z ≠ 0 := fun e => by
      have h1 := hz
      have h2 : z = -((a.chosen.sign * a.width : ℝ) : ℂ) := by push_cast; linear_combination a.chosen.sign * e - z * hs
      rw [mem_ball_zero_iff, h2, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hw,
        show |a.chosen.sign| = 1 by cases a.chosen <;> simp [Side.sign], one_mul] at h1
      exact lt_irrefl _ h1
    set v : ℂ := (a.width : ℂ) * z / (a.width + a.chosen.sign * z) with hv
    have h3 : ((a.chosen.sign * a.width : ℝ) : ℂ) - v = a.chosen.sign * a.width ^ 2 / (a.width + a.chosen.sign * z) := by
      rw [hv]; push_cast; rw [eq_div_iff hd, sub_mul, div_mul_cancel₀ _ hd]; linear_combination (a.width * z) * hs
    have h4 : ((a.chosen.sign * a.width : ℝ) : ℂ) - v ≠ 0 := by rw [h3]; exact div_ne_zero (mul_ne_zero hs0 (pow_ne_zero _ hw0)) hd
    have h5 : N63_6Fin.tm (a.chosen.sign * a.width) v = z := by
      show ((a.chosen.sign * a.width : ℝ) : ℂ) * v / (((a.chosen.sign * a.width : ℝ) : ℂ) - v) = z
      rw [div_eq_iff h4, h3, hv]; push_cast; field_simp
    have e1 : nmap a a.turns (pt z) = a.stem.hydroChart (translate (a.port a.chosen : ℂ) (pt z)) := by unfold nmap; rw [ite_eq_right (lt_irrefl _)]; rfl
    have e2 : nmap a j (pt v) = a.stem.hydroChart (translate (a.port a.chosen : ℂ) (targetMap (-(a.chosen.sign * a.width)) (pt v))) := by
      unfold nmap; rw [ite_eq_left hj]; rfl
    rw [N63_6Fin.target_tm (sub_ne_zero.1 h4).symm, h5, ← e1] at e2
    exact e2.symm
  · refine ⟨id, ⟨hw, differentiableOn_id, injOn_id _, rfl, fun z hz => hz.1, fun x _ => by simp, fun z _ h => h⟩, fun z _ => ?_⟩
    unfold nmap; rw [ite_eq_right (lt_irrefl _), ite_eq_right hj]; rfl

/-- The points of a copy lie off the stem. -/
theorem nmap_off {a : Arrival} (S : Slit a.stem a.z a.x a.port a.seam) {z : ℂ} (hz : z ∈ H) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    localCoord (nmap a a.turns) z ≠ value (a.stem.run r) := fun e => by
  have h0 : z + (a.port a.chosen : ℂ) ∈ H := by show 0 < (z + (a.port a.chosen : ℂ)).im; simpa using (show 0 < z.im from hz)
  have h1 := S.bij.mapsTo h0
  obtain ⟨o, ho⟩ : ∃ o, N59_2Fin.ext a.stem = connectedComponentIn (H \ a.stem.finiteTrace) o := by
    have hT := N59_2Fin.isCompact_slit S.trace_sub
    obtain ⟨R, hR⟩ := hT.isBounded.subset_ball (0 : ℂ)
    have h1 := InteractingSLE.H_diff_fillH (A := a.stem.finiteTrace) (R := max R 1) (by positivity)
      (by rw [hT.isClosed.closure_eq]; exact hR.trans (ball_subset_ball (le_max_left _ _)))
    rw [hT.isClosed.closure_eq] at h1
    exact ⟨_, h1⟩
  rw [ho] at h1
  refine (connectedComponentIn_subset _ _ h1).2 ⟨r, hr, ?_⟩
  obtain ⟨w, -, hw⟩ := S.run_pt hr
  have h2 : nmap a a.turns (pt z) = pt (hf a.stem (z + (a.port a.chosen : ℂ))) := nmap_end S (le_of_lt hz)
  have h3 : hf a.stem (z + (a.port a.chosen : ℂ)) = value (a.stem.run r) := by rw [← e]; show _ = value (nmap a a.turns (pt z)); rw [h2]; rfl
  show a.stem.run r = pt (hf a.stem (z + (a.port a.chosen : ℂ)))
  rw [h3, hw]; rfl

/-- **The cap and the first copy.** -/
theorem cap_cpy {a : Arrival} (S : Slit a.stem a.z a.x a.port a.seam) (C : Cpd (fun r => value (a.stem.run r)) a.x a.chosen F t' R T) :
    ∃ G : ℂ → ℂ, ∃ e, e ≤ 1 ∧ Gm G e ∧ ∀ z ∈ ball (0 : ℂ) e, 0 ≤ z.im → nmap a 0 (pt (G z)) = pt (T z) := by
  obtain ⟨G, e, he, hG, h1⟩ := cap_germ (Q := zr a) (cpy_inc S a.turns) (cpy_whole S rfl) (fun r hr => by
    obtain ⟨w, -, hw⟩ := S.run_pt hr
    unfold zr; rw [ite_eq_left hr.2, hw]; rfl) (fun r hr z hz => nmap_off S hz hr) C
  obtain ⟨N, hN, h2⟩ := nmap_mob S 0
  obtain ⟨r, hr, H, h3⟩ := hG.comp hN
  exact ⟨N ∘ G, r, hr.trans he, H, fun z hz h0 => (h2 _ (h3 z hz)).symm.trans (h1 z (ball_subset_ball hr hz) h0)⟩

end IGBlueprint.Lib.N63_3Fin

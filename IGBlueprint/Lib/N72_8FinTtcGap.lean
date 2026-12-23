import IGBlueprint.Lib.N72_8FinTtcFld
import IGBlueprint.Lib.N72_8FinTtcSlt
import IGBlueprint.Lib.N72_4FinVieZer
import IGBlueprint.Lib.N72_5FinTpl
import IGBlueprint.Lib.N36_2FinReaHlf

/-!
# Node 72.8, `TurnCone`: the gap

`core_lift`: the lift which belongs to `core_fld`. `cap_fld`: the field of the stage on the cap is `h - gp` in the chart `Γ`. `bv_real`: a boundary value goes through a chart which is real on the
line, if its argument has the limit `0`. `gap_eq`: the two readings behind the root give `gp = lam (2 + q)`; `gap_pos`: so `0 < gp < 2 lam`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Ttc

open IGBlueprint IGBlueprint.Lib
open InteractingSLE.R16 (IsRealBoundaryConformal)
open QuantumZipper.CA (schwarzReflect)
open IGBlueprint.Lib.N53_3Fin.Rd (HB hb HB_pts HB_le hb_mono)

variable {D : Dat}

namespace Dat.Ok

/-- **The lift** which belongs to `core_fld`. -/
theorem core_lift (h : D.Ok) {S : Set ℂ} (hS : IsOpen S) {Ψ Q : ℂ → ℂ} {c : ℂ → ℝ} {m : ℤ} (d1 : DifferentiableOn ℂ Ψ S) (m1 : MapsTo Ψ S H) (hc : Lift S Ψ c)
    (d2 : DifferentiableOn ℂ Q S) (m2 : MapsTo Q S H) (e : ∀ z ∈ S, D.f (D.Z (pt (Ψ z))) = coverShift m (pt (Q z))) (N : ℤ) :
    Lift S Q fun z => c z + (D.α (Ψ z) + D.a (localCoord D.Z (Ψ z))) + pa (localCoord D.f (localCoord D.Z (Ψ z))) - pa (Q z) + 2 * π * N := by
  obtain ⟨fp, Fd, Fm, -⟩ := N72_6Fin.Car.chart_facts h.chart h.sub
  obtain ⟨zp, Zd, Zm, -⟩ := h.Z_facts
  have oH := QuantumZipper.isOpen_H
  have l1 := N14_1.lift_comp_on hS oH Zd d1 m1 h.rest.lift hc
  have dE : DifferentiableOn ℂ (localCoord D.Z ∘ Ψ) S := Zd.comp d1 m1
  have mE : MapsTo (localCoord D.Z ∘ Ψ) S H := Zm.comp m1
  have l2 := N14_1.lift_comp_on hS oH Fd dE mE h.lift l1
  have l3 := transfer hS (Fd.comp dE mE) d2 (Fm.comp mE) m2 (fun z hz => by
    have h1 := cone_shift m (pt (Q z))
    rw [← e z hz, zp _ (m1 hz), fp _ (Zm (m1 hz))] at h1
    exact congrArg value h1) l2
  have l4 := Goi.lift_turn l3 N
  refine ⟨l4.1.congr fun z _ => ?_, fun z hz => ?_⟩
  · simp only [Function.comp_apply]; ring
  · have h1 := l4.2 z hz
    simp only [Function.comp_apply] at h1
    convert h1 using 1; ring

end Dat.Ok

/-- **A boundary value through a chart which is real on the line.** -/
theorem bv_real {k b y δ : ℝ} {Θ : ℂ → ℂ} {θ : ℂ → ℝ} {F : HField} {J : Set ℝ} (hδ : 0 < δ) (hR : IsRealBoundaryConformal Θ y δ) (hl : Lift (H ∩ ball (y : ℂ) δ) Θ θ)
    (h0 : Tendsto θ (𝓝[H] (y : ℂ)) (𝓝 0)) (hJ : IsOpen J) (hF : boundaryValue F J b) (hy : (Θ y).re ∈ J) :
    ∃ ε > 0, ε ≤ δ ∧ boundaryValue (coordField (HB y ε) Θ θ (chi k) F) (Ioo (y - ε) (y + ε)) b := by
  have hy0 : (y : ℂ) ∈ ball (y : ℂ) δ := mem_ball_self hδ
  set K := schwarzReflect Θ with hK
  obtain ⟨n, δ', hδ', hsub, h1, h2⟩ := N67_1Fin.lift_const (G := K) (μ := θ) (isOpen_ball (x := (y : ℂ)) (ε := δ)) hR.differentiableOn_schwarzReflect
    (fun w hw => ⟨(hR.im_schwarzReflect hw).2.1 (Complex.ofReal_im w), Complex.lt_def.2 ⟨(hR.deriv_schwarzReflect_pos hw).2, (hR.deriv_schwarzReflect_pos hw).1.symm⟩⟩)
    ⟨hl.1.mono fun z hz => ⟨hz.2, hz.1⟩, fun z hz => by rw [hK, ref_deriv hz.2]; exact hl.2 z ⟨hz.2, hz.1⟩⟩ hy0
  have := N59_1Fin.neBot_real y
  have hn : (n : ℝ) * (2 * π) = 0 := tendsto_nhds_unique (h2 y (mem_ball_self hδ')) h0
  have hdp := (hR.deriv_schwarzReflect_pos hy0).2
  obtain ⟨r, hr, hrδ, hpos⟩ : ∃ r > 0, r ≤ δ' ∧ ∀ z ∈ ball (y : ℂ) r, 0 < (deriv K z).re := by
    have h3 : ContinuousAt (fun z => (deriv K z).re) y := Complex.continuous_re.continuousAt.comp
      ((hR.differentiableOn_schwarzReflect.deriv isOpen_ball).continuousOn.continuousAt (isOpen_ball.mem_nhds hy0))
    obtain ⟨r, hr, h4⟩ := Metric.eventually_nhds_iff_ball.1 (h3.eventually (lt_mem_nhds hdp))
    exact ⟨min r δ', lt_min hr hδ', min_le_right _ _, fun z hz => h4 z (ball_subset_ball (min_le_left _ _) hz)⟩
  have hs : ball (y : ℂ) r ⊆ ball (y : ℂ) δ := (ball_subset_ball hrδ).trans hsub
  have hRr : N59_2Fin.RH K y r := ⟨hR.differentiableOn_schwarzReflect.mono hs, fun t ht => (hR.im_schwarzReflect (hs ht)).2.1 (Complex.ofReal_im t)⟩
  have ha := N59_2Fin.continuousOn_arg_deriv hRr hpos
  have hKy : K y = ((Θ y).re : ℝ) := by
    rw [hK, ref_up (Complex.ofReal_im y).ge]
    exact Complex.ext rfl (by rw [hR.2.2.1 y hy0 (Complex.ofReal_im y)]; simp)
  have hg := (N72_4Fin.Mg.rd_id hJ hF hy).germ (x := y) (κ := K) (R := r) (γ := fun z => -chi k * Complex.arg (deriv K z)) (c := 0) hr hRr
    (fun z hz => (hR.im_schwarzReflect (hs hz.1)).1 hz.2) (fun z hz h0 => (hR.im_schwarzReflect (hs hz)).2.2 h0) hdp hKy
    (continuousOn_const.mul (ha.mono inter_subset_left)) fun t ht => by rw [N59_2Fin.arg_deriv_real hRr hpos t ht, mul_zero]
  have hg2 := hg.congr (f' := Θ) (g' := fun z => -chi k * θ z) hr (fun z hz => (ref_up (le_of_lt hz.2)).symm) fun z hz => by
    show -chi k * θ z = 0 + _
    rw [h1 z ⟨ball_subset_ball hrδ hz.1, hz.2⟩, hn, zero_add, add_zero]
  rw [add_zero] at hg2
  obtain ⟨e, he, -, -, -, -, a5⟩ := hg2.small hδ
  exact ⟨e, he.1, he.2, a5⟩

variable {r₁ : ℝ} {m : ℤ} {Γ : ℂ → ℂ} {n : ℝ → ℝ} {a : ℂ → ℝ}

namespace Geo

theorem cap_pts (r : ℝ) : points (hCap r) = halfDisk r := (N26_2.isOpen_halfDisk r).interior_eq

theorem cap_sub (g : Geo D r₁ m Γ n) (h : D.Ok) : hCap r₁ ≤ D.R.cap := by
  show points (hCap r₁) ⊆ points D.R.cap
  rw [cap_pts, h.cap_eq]
  exact fun z hz => ⟨hz.1, ball_subset_ball g.lt.le hz.2⟩

/-- **The field of the stage on the cap.** -/
theorem cap_fld (g : Geo D r₁ m Γ n) (h : D.Ok) (ha : Lift (halfDisk r₁) Γ a) :
    ∃ N : ℤ, restrictField (hCap r₁) D.g = coordField (hCap r₁) Γ a (chi (dual D.p.K)) (shift D.h (-gapOf D.p D.s m N)) ∧
      ∀ z ∈ halfDisk r₁, D.R.arg z = a z + (D.α (Γ z) + D.a (localCoord D.Z (Γ z))) + pa (localCoord D.f (localCoord D.Z (Γ z))) - pa (localCoord D.R.F z) + 2 * π * N := by
  have ho := N26_2.isOpen_halfDisk r₁
  have hs : halfDisk r₁ ⊆ points D.R.cap := by rw [← cap_pts]; exact g.cap_sub h
  have hin : ∀ z ∈ points D.R.cap, D.R.F (pt z) = pt (localCoord D.R.F z) ∧ localCoord D.R.F z ∈ points D.W := fun z hz => by
    obtain ⟨u, hu, e⟩ := h.st.into ⟨z, hz, rfl⟩
    have e1 : localCoord D.R.F z = u := by show value (D.R.F (pt z)) = u; rw [← e]; rfl
    rw [e1]; exact ⟨e.symm, hu⟩
  have iF : InjOn (localCoord D.R.F) (points D.R.cap) := fun z hz z' hz' e =>
    OnePoint.coe_injective (h.st.inj (subset_closure ⟨z, hz, rfl⟩) (subset_closure ⟨z', hz', rfl⟩) (((hin z hz).1.trans (by rw [e])).trans (hin z' hz').1.symm))
  have hr : ∀ z ∈ halfDisk r₁, 0 ≤ z.im ∧ ‖z‖ < r₁ := fun z hz => ⟨le_of_lt hz.1, mem_ball_zero_iff.1 hz.2⟩
  have ek : ∀ z ∈ halfDisk r₁, D.f (D.Z (pt (Γ z))) = coverShift m (pt (localCoord D.R.F z)) := fun z hz => by
    rw [← (hin z (hs hz)).1]; exact g.key z (hr z hz).1 (hr z hz).2
  have mF : MapsTo (localCoord D.R.F) (halfDisk r₁) H := fun z hz => h.st.up (hin z (hs hz)).2
  have l1 := h.core_lift ho g.diff g.maps ha (h.st.diff.mono hs) mF ek 0
  have hpre : IsPreconnected (halfDisk r₁) := ((convex_halfSpace_im_gt 0).inter (convex_ball _ _)).isPreconnected
  have hr0 := g.rad
  have hz₀ : (((r₁ / 2 : ℝ) : ℂ) * Complex.I) ∈ halfDisk r₁ := by
    refine ⟨?_, ?_⟩
    · show 0 < (((r₁ / 2 : ℝ) : ℂ) * Complex.I).im
      rw [Complex.mul_I_im, Complex.ofReal_re]; positivity
    · rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith
  have lR : Lift (halfDisk r₁) (localCoord D.R.F) D.R.arg := ⟨h.st.lift.1.mono hs, fun z hz => h.st.lift.2 z (hs hz)⟩
  have hlift := fun z (hz : z ∈ halfDisk r₁) => And.intro (lR.2 z hz) (l1.2 z hz)
  obtain ⟨N, hN⟩ := N4_1Gap.argOf_turns (hlift _ hz₀).1 (hlift _ hz₀).2
  have key : ∀ z ∈ halfDisk r₁, D.R.arg z = a z + (D.α (Γ z) + D.a (localCoord D.Z (Γ z))) + pa (localCoord D.f (localCoord D.Z (Γ z))) - pa (localCoord D.R.F z) + 2 * π * N :=
    fun z hz => by
      have h4 := N4_1Gap.lifts_sub_const hpre lR.1 l1.1 hlift hz hz₀
      rw [hN] at h4
      simp only [Int.cast_zero, mul_zero, add_zero] at h4
      linarith
  refine ⟨N, ?_, key⟩
  have hcp := cap_pts r₁
  have c1 := h.core_fld (V' := hCap r₁) (W' := D.W) (Ψ := Γ) (Q := localCoord D.R.F) (c := a) (m := m) (N := N) (by rw [hcp]; exact g.diff) (by rw [hcp]; exact g.injh)
    (by rw [hcp]; exact g.maps) (by rw [hcp]; exact ha.1) (by rw [hcp]; exact fun z hz => (g.off z hz).1) (by rw [hcp]; exact h.st.diff.mono hs) (by rw [hcp]; exact iF.mono hs)
    (by rw [hcp]; exact fun z hz => (hin z (hs hz)).2) h.st.up h.st.proj (by rw [hcp]; exact ek)
  rw [c1]
  have hle := g.cap_sub h
  have hle2 : D.R.cap ≤ hWin := fun z hz => (interior_subset hz).1
  have e1 : restrictField D.R.cap D.g = coordField D.R.cap (localCoord D.R.F) D.R.arg (chi (dual D.p.K)) (shift (Goi.plane D.p D.x D.W) (D.s.θ * chi (dual D.p.K))) := h.st.fld
  have hb2 : ContinuousOn (fun z => -chi (dual D.p.K) * D.R.arg z) (points D.R.cap) := continuousOn_const.mul h.st.lift.1
  have e2 := congrArg (restrictField (hCap r₁)) e1
  unfold coordField at e2 ⊢
  rw [N21_2.restrictField_pullAdd hle h.st.diff iF (fun z hz => (hin z hz).2) hb2] at e2
  rw [N36_2Fin.restrict_two hle hle2] at e2
  rw [e2]
  refine N14_1.pullAdd_congrOn (fun z _ => rfl) (fun z hz => ?_) _
  rw [hcp] at hz
  dsimp only
  rw [key z hz]

/-- **The two readings behind the root.** -/
theorem gap_eq (g : Geo D r₁ m Γ n) (h : D.Ok) (ha : Lift (halfDisk r₁) Γ a) (h0 : ∀ x ∈ Ioo 0 r₁, Tendsto a (𝓝[H] (x : ℂ)) (𝓝 0)) {gp : ℝ}
    (hf : restrictField (hCap r₁) D.g = coordField (hCap r₁) Γ a (chi (dual D.p.K)) (shift D.h (-gp))) : gp = lam (dual D.p.K) * (2 + D.q) := by
  -- the reading of the rest of the strand near its root
  have hc0 : D.w₁.cum .right 0 = 0 := by
    have h1 : [((0 : ℝ), D.w₁.cum .right 0)] = [(0, 0)] := congrArg Word.right h.rest.opening
    simpa using h1
  obtain ⟨ε, hε, hb'⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 (N72_5Fin.cum_start_near D.w₁ .right)
  have hε0 : (0 : ℝ) < ε := hε
  have o1 : OpenReading D.w₁ .right (Ioo 0 ε) 0 := ⟨isOpen_Ioo, isConnected_Ioo hε0, fun y hy => by show 0 < (1 : ℝ) * y; rw [one_mul]; exact hy.1, fun y hy => by
    rw [abs_of_pos hy.1, ← hc0]; exact hb' hy⟩
  have b1 := N62_8Fin.bv_shift (c := -gp) (h.nice₁.reads .right _ _ o1)
  -- a point behind the root which goes to this interval
  obtain ⟨x, hx, hxε⟩ : ∃ x ∈ Ioo 0 r₁, (Γ x).re < ε := by
    have c1 : ContinuousWithinAt (fun x : ℝ => (Γ x).re) (Ioo (-r₁) r₁) 0 := (Complex.continuous_re.comp_continuousOn g.creal) 0 ⟨by linarith [g.rad], g.rad⟩
    have c2 := c1.continuousAt (Ioo_mem_nhds (by linarith [g.rad]) g.rad)
    have c3 : ∀ᶠ x : ℝ in 𝓝[>] 0, (Γ x).re < ε := (c2.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds (by simpa [g.zero h] using hε0))
    obtain ⟨x, h1, h2⟩ := (c3.and (Ioo_mem_nhdsGT g.rad)).exists
    exact ⟨x, h2, h1⟩
  obtain ⟨δ, hδ, s1, s2, hR⟩ := g.rbc h hx
  obtain ⟨e, he, heδ, b2⟩ := bv_real (k := dual D.p.K) hδ hR ⟨ha.1.mono s1, fun z hz => ha.2 z (s1 hz)⟩ (h0 x hx) isOpen_Ioo b1 ⟨g.pos h hx, hxε⟩
  -- the reading of the stage
  have s3 : hb x e ⊆ halfDisk r₁ := fun z hz => s1 ⟨hz.2, ball_subset_ball heδ hz.1⟩
  have hle : HB x e ≤ hCap r₁ := by
    show points (HB x e) ⊆ points (hCap r₁)
    rw [HB_pts, cap_pts]; exact s3
  have hle2 : hCap r₁ ≤ hWin := by show points (hCap r₁) ⊆ H; rw [cap_pts]; exact inter_subset_left
  have b3 := h.nice.reads .right _ _ (by have := h.st.back; rw [h.sl] at this; exact this)
  have s4 : Ioo (x - e) (x + e) ⊆ D.R.base ∩ Side.right.ray := fun y hy => by
    have h1 : y ∈ Ioo 0 r₁ := s2 ⟨by linarith [hy.1], by linarith [hy.2]⟩
    refine ⟨by rw [h.base_eq]; exact ⟨by linarith [h1.1, h.st.rad], h1.2.trans g.lt⟩, by show 0 < (1 : ℝ) * y; rw [one_mul]; exact h1.1⟩
  have b4 := N62_8Fin.bv_restrict (hle.trans hle2) (HB_pts x e) b3 s4 fun t ht => ht
  have e1 := congrArg (restrictField (HB x e)) hf
  rw [N36_2Fin.restrict_two hle hle2] at e1
  have hcp := cap_pts r₁
  unfold coordField at e1 b2
  rw [N21_2.restrictField_pullAdd (U := hWin) hle (by rw [hcp]; exact g.diff) (by rw [hcp]; exact g.injh) (by rw [hcp]; exact g.maps) (by rw [hcp]; exact continuousOn_const.mul ha.1)] at e1
  rw [e1] at b4
  have h5 := N59_2Fin.boundaryValue_unique isOpen_Ioo ⟨x, by constructor <;> linarith⟩ b2 b4
  simp only [Side.sign] at h5
  linarith

theorem gap_pos (h : D.Ok) {gp : ℝ} (e : gp = lam (dual D.p.K) * (2 + D.q)) : 0 < gp ∧ gp < 2 * lam (dual D.p.K) := by
  have hl : 0 < lam (dual D.p.K) := N7_4Fin.lam_pos (N47_2Fin.dual_flowing h.fit.1.1).1
  have h1 := h.st.low
  have h2 : D.q < 0 := by
    have h3 := (N42_1Fin.ready_iff.1 h.nice.ready).2 .right
    have h4 := h.st.back
    rw [h.sl] at h4
    have h5 : ∀ᶠ x : ℝ in 𝓝[>] 0, x ∈ D.R.base ∩ Side.right.ray := by
      filter_upwards [Ioo_mem_nhdsGT h.st.rad] with x hx
      exact ⟨by rw [h.base_eq]; exact ⟨by linarith [hx.1, h.st.rad], hx.2⟩, by show 0 < (1 : ℝ) * x; rw [one_mul]; exact hx.1⟩
    obtain ⟨x, k1, k2, k3⟩ := (h5.and ((N72_5Fin.cum_start_near D.w .right).and self_mem_nhdsWithin)).exists
    have k4 := h4.2.2.2 x k1
    rw [abs_of_pos k3] at k4
    have k5 : D.w.cum .right x = -2 - D.q := k4
    rw [← k2, k5] at h3
    linarith
  rw [e]; constructor <;> nlinarith

end Geo

end IGBlueprint.Lib.N72_8Fin.Ttc

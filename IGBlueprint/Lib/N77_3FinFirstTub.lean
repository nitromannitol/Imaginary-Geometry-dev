import IGBlueprint.Lib.N77_3FinFirstTwo
import IGBlueprint.Lib.N77_3FinFirstGam
import IGBlueprint.Lib.N14_1PocketUnique
import IGBlueprint.Lib.N5_3FinGap
import IGBlueprint.Lib.N6_6Rec

/-!
# Node 77.3, first clause: a chord stays near a middle path

`exists_tube`: a neighborhood of a middle path contains the image of an embedding of the half-plane with a gap on each
side. `live_tube`: a chord of a legal word with total weights zero stays in the neighborhood with positive probability.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical Real

namespace IGBlueprint.Lib.N77_3Fin.Sup

open IGBlueprint
open IGBlueprint.Lib.N9_3Fin (Shield map_facts' simple_map' ray_not_middle trace_split pockets_meet between_exists)
open IGBlueprint.Lib.N9_4Fin (Btw middle_opp opp_opp')
open IGBlueprint.Lib.N7_3Fin (Emb closed_cases sign_sq mem_opp realPt_not_half realPt_mem realPt_inj Side1)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

variable {a : Curve} {s : Side} {ε : ℝ}

theorem cf_sq (hε : 0 < ε) (hε1 : ε < 1) {t : ℝ} (h : cf ε t ≠ 1) : 0 < 1 - cf ε t ^ 2 := by
  have h1 := cf_low ε t
  have h2 : cf ε t < 1 := lt_of_le_of_ne (cf_up hε1 t) h
  nlinarith

/-- The path is not on the other ray. -/
theorem gam_off (hε : 0 < ε) (hε1 : ε < 1) (t : unitInterval) : gam s ε t ∉ s.opp.physicalRay := by
  rintro ⟨x, hx, e⟩
  have hx' : s.sign * x < 0 := by
    have h1 : 0 < s.opp.sign * x := hx
    rw [N7_3Fin.sign_opp] at h1; linarith
  unfold gam at e
  split_ifs at e with ht
  · exact OnePoint.coe_ne_infty _ e
  have e1 : (x : ℂ) = gp s ε t := OnePoint.coe_injective e
  have ht1 := lt_of_le_of_ne t.2.2 ht
  have hr : 0 ≤ (t : ℝ) / (1 - t) := div_nonneg t.2.1 (by linarith)
  have e2 := congrArg Complex.re e1
  have e3 := congrArg Complex.im e1
  rw [gp, Complex.re_ofReal_mul, Complex.ofReal_re] at e2
  rw [gp, Complex.im_ofReal_mul, Complex.ofReal_im] at e3
  simp only [dir] at e2 e3
  rcases mul_eq_zero.1 e3.symm with h | h
  · rw [h, zero_mul] at e2
    rw [e2, mul_zero] at hx'; exact lt_irrefl _ hx'
  · have h1 : cf ε t = 1 := by
      by_contra h2
      exact (Real.sqrt_pos.2 (cf_sq hε hε1 h2)).ne' h
    rw [h1, mul_one] at e2
    rw [e2] at hx'
    have h3 := sign_sq s
    have : s.sign * ((t : ℝ) / (1 - t) * s.sign) = (t : ℝ) / (1 - t) := by linear_combination (t : ℝ) / (1 - t) * h3
    linarith

/-- Near the ends the path is real. -/
theorem gam_real (hε : 0 < ε) (hε1 : ε < 1) {t : unitInterval} (h0 : t ≠ 0) (h1 : t ≠ 1)
    (h : (t : ℝ) ≤ ε / 2 ∨ 1 - ε / 2 ≤ t) : gam s ε t ∈ s.physicalRay := by
  have a0 : (t : ℝ) ≠ 0 := fun e => h0 (Subtype.ext e)
  have a1 : (t : ℝ) ≠ 1 := fun e => h1 (Subtype.ext e)
  have b0 : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm a0)
  have b1 : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 a1
  refine ⟨(t : ℝ) / (1 - t) * s.sign, ?_, ?_⟩
  · show 0 < s.sign * ((t : ℝ) / (1 - t) * s.sign)
    have h3 := sign_sq s
    have : s.sign * ((t : ℝ) / (1 - t) * s.sign) = (t : ℝ) / (1 - t) := by linear_combination (t : ℝ) / (1 - t) * h3
    rw [this]; exact div_pos b0 (by linarith)
  · unfold gam
    rw [ite_eq_right a1]
    refine congrArg pt (Complex.ext ?_ ?_)
    · rw [gp, Complex.re_ofReal_mul, Complex.ofReal_re]
      simp only [dir]
      rw [cf_end hε hε1 h, mul_one]
    · rw [gp, Complex.im_ofReal_mul, Complex.ofReal_im]
      simp only [dir]
      rw [cf_end hε hε1 h]; simp

/-- The middle of the path is in the open half-plane. -/
theorem gam_half (hε : 0 < ε) (hε1 : ε < 1 / 2) : gam s ε ⟨1 / 2, by norm_num, by norm_num⟩ ∈ half := by
  unfold gam
  rw [ite_eq_right (by norm_num)]
  refine ⟨_, ?_, rfl⟩
  show 0 < (gp s ε (1 / 2)).im
  rw [gp, Complex.im_ofReal_mul]
  have h1 : cf ε (1 / 2) ≠ 1 := by
    rw [cf_mid hε (by linarith) (by linarith)]; linarith
  exact mul_pos (by norm_num) (Real.sqrt_pos.2 (cf_sq hε (by linarith) h1))

/-- Every point off a middle path is on one of its two sides. -/
theorem two_sides (ha : Middle a) {p : Sph} (hp : p ∈ half) (hpa : p ∉ a.trace) :
    ∃ s : Side, p ∈ (incident a s.sign).chart '' half := by
  have hg : N5_3Fin.Good a := ⟨ha.2.1, ha.1⟩
  obtain ⟨q, hq, h1⟩ := N5_3Fin.exists_pocket_at hg ⟨hp, hpa⟩
  have h := middle_opp ha q.side
  refine ⟨q.side, ?_⟩
  rw [h.image, ← N14_1.pocket_dom_unique (s := q.side) ⟨ha.2.1, ha.1.1, ha.1.2.1, ha.1.2.2, N6_6Rec.rec_of_simple ha.2.1 ha.1.1 ha.1.2.1 ha.1.2.2⟩ ?_ hq h.chord rfl
    (by rw [h.side, opp_opp'])]
  · exact h1
  · exact disjoint_left.2 fun x hx hx' => ray_not_middle ha q.side ⟨x, hx', rfl⟩ hx

/-- The path along the side `s` of a middle path. -/
theorem side_shield (ha : Middle a) (s : Side) (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ L : Curve, Shield s a L ∧ L.trace = (incident a s.sign).chart '' range (gam s ε) := by
  have h := middle_opp ha s
  have hE := h.emb
  set c := Curve.ofRaw (rg s hε hε1) with hc
  have ht : c.trace = range (gam s ε) := N4_1.trace_ofRaw _
  have hsub : c.trace ⊆ closure half := by rw [ht]; rintro _ ⟨t, rfl⟩; exact gam_mem t
  obtain ⟨m1, m2, m3⟩ := map_facts' half_compact hsub hE.cont
  have m0 : c.start = pt 0 := (N4_3Rep.start_ofRaw _).trans gam_zero
  have m0' : c.finish = pole := (N4_3Rep.finish_ofRaw _).trans gam_one
  refine ⟨c.map (incident a s.sign).chart, ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩, by rw [m3, ht]⟩
  · rw [m1, m0]; exact h.ends.1
  · rw [m2, m0']; exact h.ends.2
  · rw [m3]; exact (image_mono hsub).trans (image_subset_iff.2 hE.maps)
  · exact simple_map' half_compact (N4_5B.simple_ofRaw (gam_inj hε hε1)) hsub hE.cont hE.inj
  · rw [m3, ← N9_3Fin.S1.bank_opp h]
    refine disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, e⟩
    have e1 := hE.inj (by obtain ⟨x, -, rfl⟩ := hq; exact realPt_mem x) (hsub hp) e
    rw [e1] at hq
    rw [ht] at hp
    obtain ⟨t, rfl⟩ := hp
    exact gam_off hε hε1 t hq
  · rw [m3, N9_3Fin.S1.closure_dom h]; exact image_mono hsub

theorem tendsto_real (s : Side) : Tendsto (fun x : ℝ => realPt (s.sign * x)) atTop (𝓝 pole) := by
  refine OnePoint.tendsto_coe_infty.comp ?_
  rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
  refine tendsto_abs_atTop_atTop.congr fun x => ?_
  rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
  cases s <;> simp [Side.sign]

/-- An embedding is real on a ray off a compact part of it, if the image of the ray is real near its ends. -/
theorem exists_gap {f : SphereMap} (hf : Emb f) (f0 : f (pt 0) = pt 0) {K : Set Sph} (hK : IsClosed K)
    (h0 : pt 0 ∉ K) (h1 : pole ∉ K) (s : Side) :
    ∃ α β : ℝ, 0 < α ∧ α < β ∧ ∀ x : ℝ, 0 < x → x ∉ Icc α β → f (realPt (s.sign * x)) ∉ K := by
  have hc : Continuous fun x : ℝ => f (realPt (s.sign * x)) := by
    refine hf.cont.comp_continuous ?_ fun x => realPt_mem _
    exact OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))
  have a1 : ∀ᶠ x in 𝓝 (0 : ℝ), f (realPt (s.sign * x)) ∉ K := by
    refine hc.continuousAt.eventually (hK.isOpen_compl.mem_nhds ?_)
    show f (realPt (s.sign * 0)) ∉ K
    rw [mul_zero, N7_3Fin.realPt_zero, f0]; exact h0
  obtain ⟨η, hη, a2⟩ := Metric.eventually_nhds_iff.1 a1
  have a3 : ∀ᶠ x in atTop, f (realPt (s.sign * x)) ∉ K := by
    have h2 : Tendsto (fun x : ℝ => f (realPt (s.sign * x))) atTop (𝓝 (f pole)) :=
      (hf.cont _ N17_2Chart.pole_mem).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨tendsto_real s, .of_forall fun x => realPt_mem _⟩)
    exact h2.eventually (hK.isOpen_compl.mem_nhds (by rw [hf.inf]; exact h1))
  obtain ⟨M, hM⟩ := eventually_atTop.1 a3
  refine ⟨η / 2, max M η, by linarith, lt_of_lt_of_le (by linarith) (le_max_right _ _), fun x hx hn => ?_⟩
  by_cases h2 : η / 2 ≤ x
  · exact hM x ((le_max_left _ _).trans (not_le.1 fun h3 => hn ⟨h2, h3⟩).le)
  · refine a2 ?_
    rw [Real.dist_eq, sub_zero, abs_of_pos hx]; linarith

/-- **A neighborhood of a middle path contains a tube.** -/
theorem exists_tube (ha : Middle a) {V : Set Sph} (hV : IsOpen V) (haV : a.trace ⊆ V) :
    ∃ (h : SphereMap) (α β : Side → ℝ), Emb h ∧ h (pt 0) = pt 0 ∧ (∀ s, 0 < α s) ∧ (∀ s, α s < β s) ∧
      (∀ s : Side, ∀ x : ℝ, 0 < x → x ∉ Icc (α s) (β s) → ∃ t, h (realPt (s.sign * x)) = realPt t) ∧
      (∀ s : Side, ∃ x : ℝ, 0 < x ∧ h (realPt (s.sign * x)) ∈ half) ∧ h '' closure half ⊆ V ∧
      a.openTrace ⊆ h '' half := by
  have hφ := fun s => middle_opp ha s
  have ha0 : pt 0 ∈ a.trace := ha.1.1 ▸ N7_3Fin.start_mem a
  have ha1 : pole ∈ a.trace := ha.1.2.1 ▸ N7_3Fin.finish_mem a
  choose ε hε hε2 hN using fun s : Side => near_side (s := s) (hφ s).emb.cont hV
    (by rw [(hφ s).ends.1]; exact haV ha0) (by rw [(hφ s).ends.2]; exact haV ha1)
    (fun x hx => haV ((hφ s).right (by rw [N7_3Fin.sign_opp]; linarith)))
  have hε1 : ∀ s, ε s < 1 := fun s => by linarith [hε2 s]
  choose L hL hLt using fun s => side_shield ha s (hε s) (hε1 s)
  obtain ⟨f, hf, f0, fl, fr⟩ := between_exists (s := .left) ha (hL .left) (hL .right)
  have fb : ∀ s, bank f s = (L s).openTrace := by
    intro s; cases s
    · exact fl
    · exact fr
  have hrim := Btw.rim (L := L .left) (R := L .right) ⟨hf, f0, fl, fr⟩ (hL _).chord (hL _).chord
  have hrim' : ∀ p ∈ closure half, p ∉ half → ∃ s, f p ∈ (L s).trace := fun p h1 h2 => by
    have h3 : f p ∈ f '' (closure half \ half) := ⟨p, ⟨h1, h2⟩, rfl⟩
    rw [hrim] at h3
    exact h3.elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩
  have ho : IsOpen (f '' half) := (hf.strip f0).1.1.1.2.1.1
  have hcl : closure (f '' half) ⊆ f '' closure half := closure_minimal (image_mono subset_closure)
    (half_compact.image_of_continuousOn hf.cont).isClosed
  have hin : ∀ p ∈ half, f p ∈ V := by
    intro p hp
    by_cases hpa : f p ∈ a.trace
    · exact haV hpa
    obtain ⟨s, q, hq, e⟩ := two_sides ha (hf.up hp) hpa
    by_cases hqE : q ∈ Ez s (ε s)
    · rw [← e]; exact hN s q hqE
    exfalso
    obtain ⟨S, S1, S2, S3, ⟨y, hy, S4⟩, S5, S6, S7⟩ := beyond (hε s) (hε1 s) hq hqE
    have hE := (hφ s).emb
    have key : (incident a s.sign).chart '' S ⊆ f '' half := by
      refine (S1.image _ (hE.cont.mono S3)).subset_of_closure_inter_subset ho
        ⟨_, mem_image_of_mem _ S2, p, hp, e.symm⟩ ?_
      rintro _ ⟨hx, ⟨q', hq', rfl⟩⟩
      obtain ⟨y', hy', e'⟩ := hcl hx
      by_cases h1 : y' ∈ half
      · exact ⟨y', h1, e'⟩
      exfalso
      obtain ⟨s', h2⟩ := hrim' y' hy' h1
      rw [e'] at h2
      by_cases hs : s' = s
      · subst hs
        rw [hLt] at h2
        obtain ⟨_, ⟨t, rfl⟩, h3⟩ := h2
        exact S7 t (hE.inj (gam_mem t) (S3 hq') h3 ▸ hq')
      · have hs' : s' = s.opp := by cases s <;> cases s' <;> simp_all [Side.opp]
        subst hs'
        have h4 := pockets_meet ha s (by rw [N9_3Fin.S1.closure_dom (hφ s)]; exact ⟨q', S3 hq', rfl⟩)
          ((hL s.opp).sub h2)
        rcases trace_split a h4 with h5 | h5 | h5
        · exact disjoint_left.1 (hL s.opp).disj h2 h5
        · rw [ha.1.1, ← (hφ s).ends.1] at h5
          exact S5 (hE.inj (S3 hq') N17_2Chart.pt_zero_mem h5 ▸ hq')
        · rw [ha.1.2.1, ← (hφ s).ends.2] at h5
          exact S6 (hE.inj (S3 hq') N17_2Chart.pole_mem h5 ▸ hq')
    obtain ⟨z, hz, ez⟩ := key ⟨_, S4, rfl⟩
    have hb := (hφ s).base
    rw [Pocket.base, bank, (hφ s).side, opp_opp'] at hb
    obtain ⟨u, -, hu⟩ : (incident a s.sign).chart (realPt y) ∈ s.physicalRay := hb ▸ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact realPt_not_half u (by rw [hu, ← ez]; exact hf.up hz)
  -- the gaps
  have hgap : ∀ s : Side, ∃ α β : ℝ, 0 < α ∧ α < β ∧
      ∀ x : ℝ, 0 < x → x ∉ Icc α β → ∃ t, f (realPt (s.sign * x)) = realPt t := by
    intro s
    have hE := (hφ s).emb
    set K := (incident a s.sign).chart '' (gam s (ε s) '' {t | ε s / 2 ≤ (t : ℝ) ∧ (t : ℝ) ≤ 1 - ε s / 2}) with hK
    have hKc : IsClosed K := by
      refine (IsCompact.image_of_continuousOn ?_ (hE.cont.mono ?_)).isClosed
      · refine (IsClosed.isCompact ?_).image (gam_cont s (hε s) (hε1 s))
        exact (isClosed_le continuous_const continuous_subtype_val).inter
          (isClosed_le continuous_subtype_val continuous_const)
      · rintro _ ⟨t, -, rfl⟩; exact gam_mem t
    have k0 : pt 0 ∉ K := by
      rintro ⟨_, ⟨t, ht, rfl⟩, h⟩
      rw [← (hφ s).ends.1] at h
      have h1 := hE.inj (gam_mem t) N17_2Chart.pt_zero_mem h
      rw [← gam_zero (s := s) (ε := ε s)] at h1
      rw [gam_inj (hε s) (hε1 s) h1] at ht
      have := ht.1; have := hε s
      simp only [Icc.coe_zero] at *; linarith
    have k1 : pole ∉ K := by
      rintro ⟨_, ⟨t, ht, rfl⟩, h⟩
      rw [← (hφ s).ends.2] at h
      have h1 := hE.inj (gam_mem t) N17_2Chart.pole_mem h
      rw [← gam_one (s := s) (ε := ε s)] at h1
      rw [gam_inj (hε s) (hε1 s) h1] at ht
      have := ht.2; have := hε s
      simp only [Icc.coe_one] at *; linarith
    obtain ⟨α, β, h1, h2, h3⟩ := exists_gap hf f0 hKc k0 k1 s
    refine ⟨α, β, h1, h2, fun x hx hn => ?_⟩
    have h4 := h3 x hx hn
    have h5 : f (realPt (s.sign * x)) ∈ (L s).openTrace := by
      rw [← fb s]
      refine ⟨_, ⟨s.sign * x, ?_, rfl⟩, rfl⟩
      show 0 < s.sign * (s.sign * x)
      rw [← mul_assoc, sign_sq, one_mul]; exact hx
    have h6 : f (realPt (s.sign * x)) ∈ (L s).trace := image_mono Ioo_subset_Icc_self h5
    rw [hLt] at h6
    obtain ⟨_, ⟨t, rfl⟩, h7⟩ := h6
    by_cases t0 : t = 0
    · refine ⟨0, ?_⟩
      rw [← h7, t0, gam_zero, (hφ s).ends.1, N7_3Fin.realPt_zero]
    by_cases t1 : t = 1
    · rw [t1, gam_one, (hφ s).ends.2, ← hf.inf] at h7
      exact absurd (hf.inj N17_2Chart.pole_mem (realPt_mem _) h7).symm (OnePoint.coe_ne_infty _)
    have h8 : (t : ℝ) ≤ ε s / 2 ∨ 1 - ε s / 2 ≤ t := by
      by_contra h9
      push Not at h9
      exact h4 ⟨_, ⟨t, ⟨h9.1.le, h9.2.le⟩, rfl⟩, h7⟩
    have h9 := gam_real (s := s) (hε s) (hε1 s) t0 t1 h8
    have hb := (hφ s).base
    rw [Pocket.base, bank, (hφ s).side, opp_opp'] at hb
    obtain ⟨u, -, hu⟩ : (incident a s.sign).chart (gam s (ε s) t) ∈ s.physicalRay := hb ▸ ⟨_, h9, rfl⟩
    exact ⟨u, by rw [← h7, ← hu]⟩
  choose α β hα hαβ hreal using hgap
  refine ⟨f, α, β, hf, f0, hα, hαβ, hreal, fun s => ?_, ?_,
    N9_4Fin.mid_sub ha (hL .left) (hL .right) ⟨hf, f0, fl, fr⟩⟩
  · have h1 := gam_half (s := s) (hε s) (hε2 s)
    set t : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    have h2 : (incident a s.sign).chart (gam s (ε s) t) ∈ half := (hφ s).emb.up h1
    have h3 : (incident a s.sign).chart (gam s (ε s) t) ∈ (L s).trace := by
      rw [hLt]; exact ⟨_, ⟨t, rfl⟩, rfl⟩
    rcases trace_split _ h3 with h4 | h4 | h4
    · rw [← fb s] at h4
      obtain ⟨_, ⟨x, hx, rfl⟩, h5⟩ := h4
      refine ⟨s.sign * x, hx, ?_⟩
      rw [← mul_assoc, sign_sq, one_mul, h5]; exact h2
    · rw [h4, (hL s).chord.1, ← N7_3Fin.realPt_zero] at h2; exact (realPt_not_half _ h2).elim
    · rw [h4, (hL s).chord.2.1] at h2; exact (N17_2Comp.pole_not_mem_half h2).elim
  · rintro _ ⟨p, hp, rfl⟩
    by_cases h1 : p ∈ half
    · exact hin p h1
    obtain ⟨s, h2⟩ := hrim' p hp h1
    rw [hLt] at h2
    obtain ⟨_, ⟨t, rfl⟩, h3⟩ := h2
    rw [← h3]; exact hN s _ (gam_sub (hε s) (hε1 s) t)

/-- **The image of a chord near a middle path.** -/
theorem live_embed {k : ℝ} (hk : ordinary k) {v : Word} (hv : v.legal) (ht : ∀ s, v.total s = 0) (ha : Middle a)
    {V : Set Sph} (hV : IsOpen V) (haV : a.trace ⊆ V) : ∃ (h : SphereMap) (w : Word), Emb h ∧ h (pt 0) = pt 0 ∧
      h '' closure half ⊆ V ∧ a.openTrace ⊆ h '' half ∧ w.legal ∧
      (chordal k w).map (fun c => c.map h) ≪ chordal k v ∧
      ((∀ s, v.cum s 0 = 0) → ∀ s, ∀ m ∈ w.atSide s, m.2 = 0) := by
  set M : Set Sph := (fun x => realPt x) '' ({x | x ∈ v.marks} \ {0}) with hM
  have hfin : ({x : ℝ | x ∈ v.marks}).Finite := by
    refine (((v.left.map Prod.fst ++ v.right.map Prod.fst).toFinset.finite_toSet).insert (0 : ℝ)).subset ?_
    intro x hx
    rcases (N7_1H.mem_marks v x).1 hx with h | ⟨m, hm, h⟩ | ⟨m, hm, h⟩
    · exact .inl h
    · refine .inr ?_
      simp only [List.coe_toFinset, mem_ofPred, List.mem_append, List.mem_map]
      exact .inl ⟨m, hm, h⟩
    · refine .inr ?_
      simp only [List.coe_toFinset, mem_ofPred, List.mem_append, List.mem_map]
      exact .inr ⟨m, hm, h⟩
  have hMc : IsClosed M := ((hfin.subset sdiff_subset).image _).isClosed
  have haM : ∀ p ∈ a.trace, p ∉ M := by
    rintro p hp ⟨x, ⟨-, hx⟩, rfl⟩
    rcases trace_split a hp with h | h | h
    · exact realPt_not_half x (ha.2.2 h)
    · rw [ha.1.1, ← N7_3Fin.realPt_zero] at h; exact hx (realPt_inj h)
    · rw [ha.1.2.1] at h; exact OnePoint.coe_ne_infty _ h
  obtain ⟨h, α, β, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    exists_tube ha (hV.inter hMc.isOpen_compl) fun p hp => ⟨haV hp, haM p hp⟩
  obtain ⟨w, w1, w2, w3⟩ := tube_ac hk h1 h2 h3 h4 h5 h6 hv ht fun s m hm hm0 hmem =>
    (h7 hmem).2 ⟨m.1, ⟨(N7_1H.mem_marks v m.1).2 (.inr (by
      cases s
      · exact .inl ⟨m, hm, rfl⟩
      · exact .inr ⟨m, hm, rfl⟩)), hm0⟩, rfl⟩
  exact ⟨h, w, h1, h2, h7.trans inter_subset_left, h8, w1, w2, w3⟩

/-- **A chord stays near a middle path.** -/
theorem live_tube {k : ℝ} (hk : ordinary k) {v : Word} (hv : v.legal) (ht : ∀ s, v.total s = 0) (ha : Middle a)
    {V : Set Sph} (hV : IsOpen V) (haV : a.trace ⊆ V) : chordal k v {C | C.trace ⊆ V} ≠ 0 := by
  obtain ⟨h, w, h1, -, h3, -, h5, h6, -⟩ := live_embed hk hv ht ha hV haV
  intro hnull
  have n1 : ∀ᵐ C ∂chordal k v, ¬ C.trace ⊆ V := by rw [ae_iff]; simpa using hnull
  have n2 := ae_of_ae_map (N14_1.aemeasurable_map_chordal hk.1 h5.1 h1.cont) (h6.ae_le n1)
  have hP : IsProbabilityMeasure (chordal k w) := StageLaw.isProbabilityMeasure_chordal hk.1 h5.1
  obtain ⟨C, c1, c2⟩ := (n2.and (N3_2.ae_trace hk.1 h5.1)).exists
  refine c1 ?_
  rw [N6_4Fin.trace_map_on N6_4Fin.cpt_half c2 h1.cont]
  exact (image_mono c2).trans h3

end IGBlueprint.Lib.N77_3Fin.Sup

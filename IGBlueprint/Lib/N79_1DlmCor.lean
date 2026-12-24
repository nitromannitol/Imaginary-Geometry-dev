import IGBlueprint.Lib.N79_1DlmRay
import IGBlueprint.Lib.N79_1DlmClk

/-!
# Node 79.1, a contact with line 1: the plane part of the proof

`tail_clock`: the stopped rest `H` of line 2 of `I`, read by the closed map, is line 2 in a strict clock (taken from `N79_1ConMeetJoin.meetOn2_of_old`).
`meet_core`: at a contact with line 1 a line `K` of `J` which has run along `H` goes on along `H`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.Lib.N79_1Dlm

open IGBlueprint IGBlueprint.Lib IGBlueprint.AnnularCut IGBlueprint.Lib.N62_8Fin IGBlueprint.Root79Line2 IGBlueprint.Root79Tail
open IGBlueprint.Lib.N62_7Fin (exists_clocked)
open IGBlueprint.Lib.N79_1RingEdge (τ)

theorem tail_clock {I J : AnnularCut} {A₁ A H : Curve} {T : ℝ} {Φ Φc : ℂ → ℂ} (hgr : IGBlueprint.Root79Tail.Grown I J A₁ T Φ)
    (hc : IGBlueprint.Root79Tail.Closes I J Φ Φc) (hAs : A.Simple) {T₀ : ℝ} (hT₀ : T₀ ∈ Ico (0:ℝ) 1)
    (hAH : A.part T₀ 1 = H.map (fun q => pt (Φc (value q)))) (hHs : H.Simple) (htr : H.trace ⊆ J.strip ∪ J.base) :
    ∃ κ : ℝ → ℝ, ContinuousOn κ (Icc 0 1) ∧ StrictMonoOn κ (Icc 0 1) ∧ MapsTo κ (Icc 0 1) (Icc 0 1) ∧ κ 1 = 1 ∧
      ContinuousOn (fun v => value (H.run v)) (Icc 0 1) ∧ (∀ x ∈ Icc (0:ℝ) 1, H.run x = pt (value (H.run x)) ∧ (value (H.run x)).re ∈ Ico 0 J.modulus) ∧
      ∀ v ∈ Icc (0:ℝ) 1, A.run (κ v) = pt (Φc (value (H.run v))) := by
  have mJ : 0 < J.modulus := hgr.markJ.2.2.2.1
  set f : ℝ → Sph := fun v => pt (Φc (value (H.run v))) with hf
  have closedH : H.trace ⊆ pt '' IGBlueprint.Root79Tail.closedStrip J.modulus :=
    htr.trans (strip_base_closed J mJ)
  have zc : ContinuousOn (fun v => value (H.run v)) (Icc (0:ℝ) 1) :=
    (cont_value _).comp (IGBlueprint.Root79Back.crun H) fun x hx => closedH (mem_image_of_mem H.run hx)
  have zi : InjOn (fun v => value (H.run v)) (Icc (0:ℝ) 1) := by
    intro u hu v hv e
    obtain ⟨u', -, eu⟩ := closedH (mem_image_of_mem H.run hu)
    obtain ⟨v', -, ev⟩ := closedH (mem_image_of_mem H.run hv)
    refine hHs hu hv ?_
    have : u' = v' := by
      have e' := e
      simp only [← eu, ← ev] at e'
      exact e'
    rw [← eu, ← ev, this]
  have zm : ∀ x ∈ Icc (0:ℝ) 1, (value (H.run x)).re ∈ Ico 0 J.modulus := by
    intro x hx
    rcases htr (mem_image_of_mem H.run hx) with ⟨v, hv, e⟩ | ⟨v, hv, e⟩ <;>
      (have wv : value (H.run x) = v := by rw [← e]; rfl) <;> rw [wv]
    · exact Ioo_subset_Ico_self hv
    · rw [show v.re = 0 from hv]; exact ⟨le_rfl, mJ⟩
  have Fc : ContinuousOn f (Icc (0:ℝ) 1) := by
    refine OnePoint.continuous_coe.comp_continuousOn (hc.cont.comp zc fun x hx => ?_)
    exact ⟨(zm x hx).1, (zm x hx).2.le⟩
  obtain ⟨φ, hφ⟩ := exists_clocked Fc
  have φs : StrictMonoOn φ (Icc 0 1) := by
    refine hφ.strict fun u v hu huv hv => ?_
    have su : Icc u v ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc hu hv
    obtain ⟨w, hw, hne⟩ := IGBlueprint.Root79Back.not_const hgr hc huv (zc.mono su) (zi.mono su)
      (fun x hx => zm x (su hx))
    exact ⟨w, hw, fun e => hne (OnePoint.coe_injective e)⟩
  set α : ℝ → ℝ := fun v => T₀ + (1 - T₀) * v with hα
  have hT1 : 0 < 1 - T₀ := by linarith [hT₀.2]
  have αI : ∀ v ∈ Icc (0:ℝ) 1, α v ∈ Icc (0:ℝ) 1 := by
    intro v hv
    have m1 := mul_le_mul_of_nonneg_left hv.2 hT1.le
    have m2 := mul_nonneg hT1.le hv.1
    exact ⟨by simp only [hα]; linarith [hT₀.1], by simp only [hα]; linarith⟩
  have αs : StrictMono α := fun u v huv => by
    have := mul_lt_mul_of_pos_left huv hT1
    simp only [hα]; linarith
  have Gc : ContinuousOn (fun v => A.run (α v)) (Icc (0:ℝ) 1) :=
    (IGBlueprint.Root79Back.crun A).comp (by fun_prop : Continuous α).continuousOn αI
  obtain ⟨ψ, hψ⟩ := exists_clocked Gc
  have ψs : StrictMonoOn ψ (Icc 0 1) := by
    refine hψ.strict fun u v hu huv hv => ⟨v, ⟨huv.le, le_rfl⟩, fun e => ?_⟩
    have iu : u ∈ Icc (0:ℝ) 1 := ⟨hu, huv.le.trans hv⟩
    have iv : v ∈ Icc (0:ℝ) 1 := ⟨hu.trans huv.le, hv⟩
    exact huv.ne' (αs.injective (hAs (αI v iv) (αI u iu) e))
  have eAH : Curve.ofFun (fun v => A.run (α v)) = Curve.ofFun f := hAH
  have AH : ∀ v ∈ Icc (0:ℝ) 1, ∃ w ∈ Icc (0:ℝ) 1, f v = A.run (α w) := by
    intro v hv
    have m : f v ∈ (Curve.ofFun f).trace := by rw [hφ.trace]; exact mem_image_of_mem f hv
    rw [← eAH, hψ.trace] at m
    obtain ⟨w, hw, e⟩ := m
    exact ⟨w, hw, e.symm⟩
  have fi : InjOn f (Icc (0:ℝ) 1) := by
    intro u hu v hv e
    refine φs.injOn hu hv ?_
    have key : InjOn (Curve.ofFun f).run (Icc (0:ℝ) 1) := by
      rw [← eAH]
      intro x hx y hy exy
      obtain ⟨x', hx', rfl⟩ := hψ.surj hx
      obtain ⟨y', hy', rfl⟩ := hψ.surj hy
      rw [hψ.run x' hx', hψ.run y' hy'] at exy
      rw [αs.injective (hAs (αI x' hx') (αI y' hy') exy)]
    exact key (hφ.maps hu) (hφ.maps hv) (by rw [hφ.run u hu, hφ.run v hv, e])
  obtain ⟨κ, κc, κi, κI, κe⟩ := arc_through hAs (f := f) Fc fi (fun v hv => by
    obtain ⟨w, hw, e⟩ := AH v hv
    exact ⟨α w, αI w hw, e.symm⟩)
  have κ1 : κ 1 = 1 := by
    have i1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    refine hAs (κI i1) i1 ?_
    rw [κe 1 i1]
    have e1 : (Curve.ofFun f).run 1 = f 1 := hφ.finish
    have e2 : (Curve.ofFun (fun v => A.run (α v))).run 1 = A.run (α 1) := hψ.finish
    rw [← e1, ← eAH, e2]
    congr 1
    simp [hα]
  have κs : StrictMonoOn κ (Icc 0 1) := by
    refine κc.strictMonoOn_of_injOn_Icc zero_le_one ?_ κi
    rw [κ1]
    exact (κI ⟨le_rfl, zero_le_one⟩).2
  refine ⟨κ, κc, κs, κI, κ1, zc, fun x hx => ⟨?_, zm x hx⟩, κe⟩
  obtain ⟨z, -, e⟩ := closedH (mem_image_of_mem H.run hx)
  rw [← e]; rfl

/-- **The line goes on along the rest of line 2.** `m₀` is the clock of `K` on `H` up to the contact, `m₂` the clock of `K` on the small edge line. -/
theorem meet_core (p : PairParameters) (hp : p.good) {I J : AnnularCut} {A₁ : Curve} {T : ℝ} {Φ Φc : ℂ → ℂ} (hg : IGBlueprint.Root79Tail.Grown I J A₁ T Φ)
    (hc : IGBlueprint.Root79Tail.Closes I J Φ Φc) (h : Fld I.window) (hle : J.window ≤ I.window) (h1F : I.follows p h false A₁)
    {S : Set Sample} (hR : Rigid p.q S) (hRd : ∀ x ∈ S, N62_8Fin.Reads p.q x.1 x.2.2)
    (hr : ∀ (m : ℤ) (i j : DiscIx), DiscOk I {z | ratPoint z} i → DiscOk I {z | ratPoint z} j →
      (ball (i.1 + m * τ) (i.2.2.2.2 : ℝ) ∩ ball j.1 (j.2.2.2.2 : ℝ)).Nonempty → TurnPair p I (testOf S) h m i j)
    {A H K : Curve} (h2 : A.Simple) (h2F : I.follows p h true A)
    {κ : ℝ → ℝ} (κc : ContinuousOn κ (Icc 0 1)) (κs : StrictMonoOn κ (Icc 0 1)) (κI : MapsTo κ (Icc 0 1) (Icc 0 1)) (κ1 : κ 1 = 1)
    (zc : ContinuousOn (fun v => value (H.run v)) (Icc 0 1))
    (zm : ∀ x ∈ Icc (0:ℝ) 1, H.run x = pt (value (H.run x)) ∧ (value (H.run x)).re ∈ Ico 0 J.modulus)
    (κe : ∀ v ∈ Icc (0:ℝ) 1, A.run (κ v) = pt (Φc (value (H.run v))))
    {s t y₀ : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (ht : t ∈ Ioo (0:ℝ) 1) (hHs : H.run s = pt (y₀ * Complex.I)) (hKt : K.run t = H.run s)
    (hre : 0 < (Φc (y₀ * Complex.I)).re)
    {m₀ : ℝ → ℝ} (m0c : ContinuousOn m₀ (Icc 0 t)) (m0m : StrictMonoOn m₀ (Icc 0 t)) (m0I : MapsTo m₀ (Icc 0 t) (Icc 0 1))
    (m0e : ∀ x ∈ Icc 0 t, H.run (m₀ x) = K.run x) (m0t : m₀ t = s)
    {c ε y : ℝ} (hε0 : 0 < ε) (hε : 2 * ε < min π J.modulus) {a : Stage} {g : HField} (hst : EdgeStage p J true c ε y S (restrictField J.window h) a g)
    (hL : (J.edgeLine p true c ε y (restrictField J.window h)).Simple)
    (hz : ∀ z ∈ Icc (c - 2*ε) (c + 2*ε), ∀ n : ℤ, z ≠ J.driver + fullTurn * n ∧ z ≠ J.force + fullTurn * n)
    (side : 0 < (y - y₀) * (J.force - y₀)) {a₂ b₂ : ℝ} (ha₂ : 0 ≤ a₂) (hat : a₂ < t) (htb : t < b₂)
    {m₂ : ℝ → ℝ} (m2c : ContinuousOn m₂ (Icc a₂ b₂)) (m2m : StrictMonoOn m₂ (Icc a₂ b₂)) (m2I : MapsTo m₂ (Icc a₂ b₂) (Icc 0 1))
    (m2e : ∀ x ∈ Icc a₂ b₂, (J.edgeLine p true c ε y (restrictField J.window h)).run (m₂ x) = K.run x) :
    ∃ u ∈ Ioc s 1, ∃ t' ∈ Ioc t b₂, H.run '' Icc s u = K.run '' Icc t t' := by
  have hmods : 0 < I.modulus := hg.markI.2.2.2.1
  have sI : s ∈ Icc (0:ℝ) 1 := Ioo_subset_Icc_self hs
  have ia2 : a₂ ∈ Icc a₂ b₂ := ⟨le_rfl, (hat.trans htb).le⟩
  have ib2 : b₂ ∈ Icc a₂ b₂ := ⟨(hat.trans htb).le, le_rfl⟩
  have it2 : t ∈ Icc a₂ b₂ := ⟨hat.le, htb.le⟩
  set L := J.edgeLine p true c ε y (restrictField J.window h) with hLd
  -- the clock of the small line on the stage
  set b' : ℝ := (t + b₂) / 2 with hb'
  have ib' : b' ∈ Icc a₂ b₂ := ⟨by linarith, by linarith⟩
  have tb' : m₂ t < m₂ b' := m2m it2 ib' (by linarith)
  have b1 : m₂ b' < 1 := (m2m ib' ib2 (by linarith)).trans_le (m2I ib2).2
  have a2t : m₂ a₂ < m₂ t := m2m ia2 it2 hat
  obtain ⟨t₁, ht₁, ms, msc, msm, ms0, ms1, hms⟩ := stage_clock hst hL (x₁ := m₂ b') ⟨(m2I ia2).1.trans_lt (a2t.trans tb'), b1⟩
  obtain ⟨tc, htc, etc⟩ := intermediate_value_Icc ht₁.1.le msc (show m₂ t ∈ Icc (ms 0) (ms t₁) by rw [ms0, ms1]; exact ⟨(m2I it2).1, tb'.le⟩)
  obtain ⟨r₀, hr₀, er₀⟩ := intermediate_value_Icc ht₁.1.le msc (show m₂ a₂ ∈ Icc (ms 0) (ms t₁) by rw [ms0, ms1]; exact ⟨(m2I ia2).1, (a2t.trans tb').le⟩)
  have r0t : r₀ < tc := (msm.lt_iff_lt hr₀ htc).1 (by rw [er₀, etc]; exact a2t)
  have tct : tc < t₁ := (msm.lt_iff_lt htc ⟨ht₁.1.le, le_rfl⟩).1 (by rw [etc, ms1]; exact tb')
  have tc0 : 0 < tc := hr₀.1.trans_lt r0t
  obtain ⟨g₂, g2c, g2m, g2I, g2f, g2g⟩ := inv_clock (hat.trans htb).le m2c m2m
  have big : Icc r₀ t₁ ⊆ Icc 0 t₁ := Icc_subset_Icc hr₀.1 le_rfl
  have msI : ∀ r ∈ Icc r₀ t₁, ms r ∈ Icc (m₂ a₂) (m₂ b₂) := fun r hr =>
    ⟨er₀ ▸ msm.monotoneOn hr₀ (big hr) hr.1, (msm.monotoneOn (big hr) ⟨ht₁.1.le, le_rfl⟩ hr.2).trans (ms1 ▸ m2m.monotoneOn ib' ib2 ib'.2)⟩
  set k : ℝ → ℝ := fun r => g₂ (ms r) with hk
  have kc : ContinuousOn k (Icc r₀ t₁) := g2c.comp (msc.mono big) msI
  have km : StrictMonoOn k (Icc r₀ t₁) := fun r hr r' hr' hlt => g2m (msI r hr) (msI r' hr') (msm (big hr) (big hr') hlt)
  have kI : ∀ r ∈ Icc r₀ t₁, k r ∈ Icc a₂ b₂ := fun r hr => g2I (msI r hr)
  have ktc : k tc = t := by rw [hk]; show g₂ (ms tc) = t; rw [etc, g2g t it2]
  have kK : ∀ r ∈ Icc r₀ t₁, K.run (k r) = pt (toStrip y (value (a.path.run r))) := fun r hr => by
    rw [← m2e _ (kI r hr)]
    show L.run (m₂ (g₂ (ms r))) = _
    rw [g2f _ (msI r hr)]; exact (hms r (big hr)).1
  -- the contact on the stage
  have itc : tc ∈ Icc r₀ t₁ := ⟨r0t.le, tct.le⟩
  have vtc : value (a.path.run tc) = ((y - y₀ : ℝ) : ℂ) := by
    have h1 : pt (toStrip y (value (a.path.run tc))) = pt (y₀ * Complex.I) := by rw [← kK tc itc, ktc, hKt, hHs]
    have h2 := OnePoint.coe_injective h1
    refine toStrip_inj y (h2.trans ?_)
    rw [toStrip_real, sub_sub_cancel]
  have hx : realPt (y - y₀) = a.path.run tc := by
    obtain ⟨z, hz'⟩ := OnePoint.ne_infty_iff_exists.1 (hst.good.toStageGood.finite tc ⟨tc0.le, tct.trans ht₁.2⟩)
    have : value (a.path.run tc) = z := by rw [← hz']; rfl
    rw [← hz', ← this, vtc]; rfl
  have hy : |y₀ - c| < ε := by
    have h1 := (hms tc (big itc)).2
    rw [vtc] at h1
    have e : ((y - y₀ : ℝ) : ℂ) + ((-y : ℝ) : ℂ) + c = ((-(y₀ - c) : ℝ) : ℂ) := by push_cast; ring
    rwa [e, Complex.norm_real, Real.norm_eq_abs, abs_neg] at h1
  have z0 : value (H.run s) = y₀ * Complex.I := by rw [hHs]; rfl
  have W : Φc (y₀ * Complex.I) ∈ I.openStrip := by
    have mem : (y₀ : ℂ) * Complex.I ∈ closedStrip J.modulus := by
      show ((y₀ : ℂ) * Complex.I).re ∈ Icc 0 J.modulus
      simp [hg.markJ.2.2.2.1.le]
    refine ⟨hre, lt_of_le_of_ne (hc.maps _ mem).2 fun e => ?_⟩
    have := (hc.edge _ mem).2 e
    simp only [mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self] at this
    exact hg.markJ.2.2.2.1.ne this
  have κsI : κ s ∈ Ioo (0:ℝ) 1 := ⟨(κI ⟨le_rfl, zero_le_one⟩).1.trans_lt (κs ⟨le_rfl, zero_le_one⟩ sI hs.1), κ1 ▸ κs sI ⟨zero_le_one, le_rfl⟩ hs.2⟩
  have ER := edgeRead hg hc
  -- the arc before the contact
  have kb : ∀ r ∈ Icc r₀ tc, k r ∈ Icc 0 t := fun r hr =>
    ⟨ha₂.trans (kI r ⟨hr.1, hr.2.trans tct.le⟩).1, ktc ▸ km.monotoneOn ⟨hr.1, hr.2.trans tct.le⟩ itc hr.2⟩
  have sb : Icc r₀ tc ⊆ Icc r₀ t₁ := Icc_subset_Icc le_rfl tct.le
  obtain ⟨r₁, hr₁, w', wc, wm, wt, hw'⟩ := go_on p hp hg hc h hle hR hRd hε0 hε hst hz hy side hre ⟨tc0, tct.trans ht₁.2⟩ hx (A := A) (t₀ := κ s)
    (fun N v₀ hv₀ e => raysAt_of hg.markI hr hg.line.1 h1F h2 h2F ⟨hv₀.1, hv₀.2.trans hg.time.2⟩ κsI W (by rw [κe s sI, z0])
      (ER.fin v₀ (Ioo_subset_Icc_self hv₀)) e)
    (r₀ := r₀) ⟨hr₀.1, r0t⟩ (w := fun r => κ (m₀ (k r)))
    (κc.comp (m0c.comp (kc.mono sb) kb) fun r hr => m0I (kb r hr))
    (fun r hr r' hr' hlt => κs (m0I (kb r hr)) (m0I (kb r' hr')) (m0m (kb r hr) (kb r' hr') (km (sb hr) (sb hr') hlt)))
    (by show κ (m₀ (k tc)) = κ s; rw [ktc, m0t])
    (fun r hr => by
      show A.run (κ (m₀ (k r))) = _
      rw [κe _ (m0I (kb r hr)), m0e _ (kb r hr), kK r (sb hr)]; rfl)
  -- the arc after the contact
  have i1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have s1 : Icc s 1 ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc hs.1.le le_rfl
  obtain ⟨gk, gkc, gkm, gkI, gkf, gkg⟩ := inv_clock hs.2.le (κc.mono s1) (κs.mono s1)
  obtain ⟨ρ, hρ, tight⟩ := tight_exists (X := ⊤) hg hc (fun n => (hz y₀ ⟨by linarith [(abs_lt.1 hy).1], by linarith [(abs_lt.1 hy).2]⟩ n).1) hy trivial
  have inj := (tight ρ ⟨hρ, le_rfl⟩).inj
  set r₂ : ℝ := min r₁ t₁ with hr₂
  have r2t : tc < r₂ := lt_min hr₁.1 tct
  have itc2 : tc ∈ Icc tc r₂ := ⟨le_rfl, r2t.le⟩
  have sub2 : Icc tc r₂ ⊆ Icc tc r₁ := Icc_subset_Icc le_rfl (min_le_left _ _)
  have sub3 : Icc tc r₂ ⊆ Icc r₀ t₁ := Icc_subset_Icc r0t.le (min_le_right _ _)
  have near1 : ∀ᶠ r in 𝓝[Icc tc r₂] tc, w' r < 1 := ((wc.mono sub2) tc itc2).eventually (gt_mem_nhds (by rw [wt]; exact κsI.2))
  obtain ⟨δ, hδ, near⟩ := Metric.mem_nhdsWithin_iff.1 near1
  set r₃ : ℝ := min r₂ (tc + δ / 2) with hr₃
  have r3t : tc < r₃ := lt_min r2t (by linarith)
  have sub4 : Icc tc r₃ ⊆ Icc tc r₂ := Icc_subset_Icc le_rfl (min_le_left _ _)
  have itc3 : tc ∈ Icc tc r₃ := ⟨le_rfl, r3t.le⟩
  have wI : ∀ r ∈ Icc tc r₃, w' r ∈ Icc (κ s) (κ 1) := fun r hr => by
    refine ⟨wt ▸ wm.monotoneOn (sub2 itc2) (sub2 (sub4 hr)) hr.1, ?_⟩
    rw [κ1]
    refine le_of_lt (near ⟨?_, sub4 hr⟩)
    rw [mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hr.1, hr.2.trans (min_le_right _ _)]
  set v : ℝ → ℝ := fun r => gk (w' r) with hv
  have vc : ContinuousOn v (Icc tc r₃) := gkc.comp (wc.mono (sub4.trans sub2)) wI
  have vm : StrictMonoOn v (Icc tc r₃) := fun r hr r' hr' hlt => gkm (wI r hr) (wI r' hr') (wm (sub2 (sub4 hr)) (sub2 (sub4 hr')) hlt)
  have vI : ∀ r ∈ Icc tc r₃, v r ∈ Icc s 1 := fun r hr => gkI (wI r hr)
  have vtc' : v tc = s := by show gk (w' tc) = s; rw [wt, gkg s ⟨le_rfl, hs.2.le⟩]
  have eq : ∀ r ∈ Icc tc r₃, Φc (value (H.run (v r))) = Φc (value (K.run (k r))) := fun r hr => by
    have h1 := κe _ (s1 (vI r hr))
    have h2' : κ (v r) = w' r := gkf _ (wI r hr)
    rw [h2', hw' r (sub2 (sub4 hr))] at h1
    rw [kK r (sub3 (sub4 hr))]
    exact (OnePoint.coe_injective h1).symm
  have Hc : ContinuousOn (fun r => value (H.run (v r))) (Icc tc r₃) := zc.comp vc fun r hr => s1 (vI r hr)
  have Kc : ContinuousOn (fun r => value (K.run (k r))) (Icc tc r₃) := by
    have hK' : Continuous K.run := N17_2Window.continuous_run K
    refine (cont_value univ).comp (hK'.comp_continuousOn (kc.mono (sub4.trans sub3))) fun r hr => ?_
    show K.run (k r) ∈ _
    rw [kK r (sub3 (sub4 hr))]; exact ⟨_, mem_univ _, rfl⟩
  have dH : ∀ᶠ r in 𝓝[Icc tc r₃] tc, dist (value (H.run (v r))) (y₀ * Complex.I) < ρ := by
    have := Metric.tendsto_nhds.1 (Hc tc itc3) ρ hρ
    simp only [vtc', z0] at this
    exact this
  have dK : ∀ᶠ r in 𝓝[Icc tc r₃] tc, dist (value (K.run (k r))) (y₀ * Complex.I) < ρ := by
    have := Metric.tendsto_nhds.1 (Kc tc itc3) ρ hρ
    simp only [ktc, hKt, z0] at this
    exact this
  obtain ⟨δ', hδ', near'⟩ := Metric.mem_nhdsWithin_iff.1 (dH.and dK)
  set r₄ : ℝ := min r₃ (tc + δ' / 2) with hr₄
  have r4t : tc < r₄ := lt_min r3t (by linarith)
  have sub5 : Icc tc r₄ ⊆ Icc tc r₃ := Icc_subset_Icc le_rfl (min_le_left _ _)
  have same : ∀ r ∈ Icc tc r₄, H.run (v r) = K.run (k r) := fun r hr => by
    have hr3 := sub5 hr
    obtain ⟨d1, d2⟩ := near' ⟨by
      rw [mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hr.1, hr.2.trans (min_le_right _ _)], hr3⟩
    rw [dist_eq_norm] at d1 d2
    have h1 := zm _ (s1 (vI r hr3))
    have hkr := kK r (sub3 (sub4 hr3))
    have re0 : 0 ≤ (value (K.run (k r))).re := by
      rw [hkr]
      show 0 ≤ (toStrip y (value (a.path.run r))).re
      rw [toStrip_re]
      have hG := hst.good.toStageGood
      have r1 : r < 1 := (sub3 (sub4 hr3)).2.trans_lt ht₁.2
      obtain ⟨z, hz'⟩ := OnePoint.ne_infty_iff_exists.1 (hG.finite r ⟨tc0.le.trans hr.1, r1⟩)
      have hm := hG.upper (mem_image_of_mem a.path.run (⟨tc0.le.trans hr.1, r1.le⟩ : r ∈ Icc (0:ℝ) 1))
      rw [← hz'] at hm ⊢
      exact closed_im hm
    have h3 := inj ⟨h1.2.1, d1.le⟩ ⟨re0, d2.le⟩ (eq r hr3)
    rw [h1.1, h3, hkr]; rfl
  have i4 : r₄ ∈ Icc tc r₄ := ⟨r4t.le, le_rfl⟩
  have im1 := arc_image (f := fun r => H.run (v r)) (g := H.run) (vc.mono sub5) (vm.mono sub5) (fun r _ => rfl) le_rfl r4t.le le_rfl
  have im2 := arc_image (f := fun r => H.run (v r)) (g := K.run) (kc.mono (sub5.trans (sub4.trans sub3))) (km.mono (sub5.trans (sub4.trans sub3)))
    (fun r hr => (same r hr).symm) le_rfl r4t.le le_rfl
  rw [im1, vtc', ktc] at im2
  refine ⟨v r₄, ⟨vtc' ▸ vm itc3 (sub5 i4) r4t, (vI _ (sub5 i4)).2⟩, k r₄, ⟨?_, (kI _ (sub3 (sub4 (sub5 i4)))).2⟩, im2⟩
  have := km itc (sub3 (sub4 (sub5 i4))) r4t
  rwa [ktc] at this

end IGBlueprint.Lib.N79_1Dlm

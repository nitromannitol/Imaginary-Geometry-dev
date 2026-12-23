import IGBlueprint.Lib.N34_4BounceCase
import IGBlueprint.Lib.N34_4BounceThrough
import IGBlueprint.Lib.N34_4BounceOff
import IGBlueprint.Lib.N27_1RayRead

/-!
# Node 34.4, B3 at a wall: contacts which accumulate at the bounce

`beyond_of_accum`: as `beyond_of_leaves`, when the path meets the wall again and again just before the contact and also
leaves it again and again. No direction statement is used: the corner is taken at an earlier contact, close to the
bounce, and its path runs beyond it, so the reading at that contact runs beyond the bounce.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function

namespace IGBlueprint.Lib.N34_4

open IGBlueprint IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N27_5Fin IGBlueprint.Lib.N28_2FinPer IGBlueprint.Lib.N28_2P5
open IGBlueprint.Lib.N28_2Fin (ratC neg Co Fol)

/-- **Following cannot end**: a contact after which the path is still to leave the wall is a contact after which it
leaves the wall at once. -/
theorem leaves_of_contact {a c : ℝ → ℂ} (ac : Continuous a) (cc : Continuous c) {s₀ s₁ τ q v₁ lo hi : ℝ}
    (ai : InjOn a (Icc s₀ s₁)) (ci : InjOn c (Ioo lo hi)) (hlo : lo < τ) (hhi : v₁ < hi) (hτ : τ < v₁)
    (hq : q ∈ Ioo s₀ s₁) (meet : a q = c τ) (off : c v₁ ∉ a '' Icc s₀ s₁) (end₁ : ∀ v ∈ Icc τ v₁, c v ≠ a s₁)
    (norev : ¬ Co c (neg a) τ (-q))
    (keep : (¬ Co c a τ q) ∨ ∀ s ∈ Ioo τ v₁, ∀ t ∈ Ioo s₀ s₁, c s = a t → Co (neg c) (neg a) (-s) (-t) → Co c a s t) :
    ∃ᶠ v in 𝓝[>] τ, c v ∉ a '' Icc s₀ s₁ := by
  by_contra h
  rw [not_frequently] at h
  have h' : ∀ᶠ v in 𝓝[>] τ, c v ∈ a '' Icc s₀ s₁ := h.mono fun v hv => not_not.1 hv
  obtain ⟨u, hu, hsub⟩ := (mem_nhdsGT_iff_exists_Ioc_subset).1 h'
  have Acl : IsClosed (a '' Icc s₀ s₁) := (isCompact_Icc.image ac).isClosed
  set X : Set ℝ := {x | x ∈ Icc τ v₁ ∧ ∀ v ∈ Icc τ x, c v ∈ a '' Icc s₀ s₁} with hX
  have τX : τ ∈ X := ⟨⟨le_rfl, hτ.le⟩, fun v hv => by
    rw [le_antisymm hv.2 hv.1, ← meet]
    exact ⟨q, Ioo_subset_Icc_self hq, rfl⟩⟩
  have Xb : BddAbove X := ⟨v₁, fun x hx => hx.1.2⟩
  set x := sSup X with hx
  have τx : τ < x := by
    have h1 : min u v₁ ∈ X := ⟨⟨le_min (le_of_lt hu) hτ.le, min_le_right _ _⟩, fun v hv => by
      rcases hv.1.lt_or_eq with h1 | h1
      · exact hsub ⟨h1, hv.2.trans (min_le_left _ _)⟩
      · rw [← h1, ← meet]
        exact ⟨q, Ioo_subset_Icc_self hq, rfl⟩⟩
    exact (lt_min hu hτ).trans_le (le_csSup Xb h1)
  have xv : x ≤ v₁ := csSup_le ⟨τ, τX⟩ fun y hy => hy.1.2
  have below : ∀ v ∈ Ico τ x, c v ∈ a '' Icc s₀ s₁ := fun v hv => by
    obtain ⟨y, hy, vy⟩ := exists_lt_of_lt_csSup ⟨τ, τX⟩ hv.2
    exact hy.2 v ⟨hv.1, vy.le⟩
  have all : ∀ v ∈ Icc τ x, c v ∈ a '' Icc s₀ s₁ := fun v hv => by
    have : closure (Ico τ x) ⊆ c ⁻¹' (a '' Icc s₀ s₁) :=
      (Acl.preimage cc).closure_subset_iff.2 below
    rw [closure_Ico τx.ne] at this
    exact this hv
  have xv' : x < v₁ := lt_of_le_of_ne xv fun e => off (e ▸ all x (right_mem_Icc.2 τx.le))
  obtain ⟨g, gc, hg⟩ := arc_read (α := a) (β := c) (I := Icc s₀ s₁) (J := Icc τ x) isCompact_Icc ac.continuousOn ai
    cc.continuousOn (by
      rintro _ ⟨v, hv, rfl⟩
      exact all v hv)
  have inI : Icc τ x ⊆ Ioo lo hi := fun v hv => ⟨hlo.trans_le hv.1, (hv.2.trans xv).trans_lt hhi⟩
  have gi : InjOn g (Icc τ x) := fun v hv w hw e => by
    have := congrArg a e
    rw [(hg v hv).2, (hg w hw).2] at this
    exact ci (inI hv) (inI hw) this
  have τm : τ ∈ Icc τ x := left_mem_Icc.2 τx.le
  have xm : x ∈ Icc τ x := right_mem_Icc.2 τx.le
  have gτ : g τ = q := ai (hg τ τm).1 (Ioo_subset_Icc_self hq) ((hg τ τm).2.trans meet.symm)
  rcases gc.strictMonoOn_of_injOn_Icc' τx.le gi with mono | anti
  swap
  · refine norev ⟨x, τx, fun r => -g r, by simp only [gτ], gc.neg, fun v hv w hw h => neg_lt_neg (anti hv hw h), ?_⟩
    intro r hr
    simp only [neg, neg_neg]
    exact (hg r hr).2
  have fol : Fol c a τ x g := ⟨gc, mono, fun r hr => (hg r hr).2⟩
  rcases keep with keep | keep
  · exact keep ⟨x, τx, g, gτ, fol⟩
  have qx : q < g x := gτ ▸ mono τm xm τx
  have gx1 : g x < s₁ := lt_of_le_of_ne (hg x xm).1.2 fun e =>
    end₁ x ⟨τx.le, xv⟩ ((hg x xm).2.symm.trans (by rw [e]))
  have gxI : g x ∈ Ioo s₀ s₁ := ⟨hq.1.trans qx, gx1⟩
  have back : Co (neg c) (neg a) (-x) (-(g x)) := by
    refine ⟨-τ, neg_lt_neg τx, fun r => -g (-r), by simp, ?_, ?_, ?_⟩
    · refine (gc.comp continuous_neg.continuousOn fun r hr => ?_).neg
      exact ⟨le_neg_of_le_neg hr.2, neg_le.1 hr.1⟩
    · intro v hv w hw h
      exact neg_lt_neg (mono ⟨le_neg_of_le_neg hw.2, neg_le.1 hw.1⟩ ⟨le_neg_of_le_neg hv.2, neg_le.1 hv.1⟩
        (neg_lt_neg h))
    · intro r hr
      simp only [neg, neg_neg]
      exact (hg (-r) ⟨le_neg_of_le_neg hr.2, neg_le.1 hr.1⟩).2
  obtain ⟨y, xy, σ, σx, F⟩ := keep x ⟨τx, xv'⟩ (g x) gxI (hg x xm).2.symm back
  have h1 : ∀ᶠ v in 𝓝[Icc x y] x, σ v ∈ Ioo s₀ s₁ := by
    have := (F.cont x (left_mem_Icc.2 xy.le)).preimage_mem_nhdsWithin (σx ▸ isOpen_Ioo.mem_nhds gxI)
    exact this
  rw [nhdsWithin_Icc_eq_nhdsGE xy] at h1
  obtain ⟨w, xw, hw⟩ := (mem_nhdsGE_iff_exists_Icc_subset).1 h1
  set z := min (min w y) v₁ with hz
  have xz : x < z := lt_min (lt_min xw xy) xv'
  have zX : z ∈ X := ⟨⟨τx.le.trans xz.le, min_le_right _ _⟩, fun v hv => by
    rcases le_or_gt v x with h | h
    · exact all v ⟨hv.1, h⟩
    have vw : v ≤ w := hv.2.trans ((min_le_left _ _).trans (min_le_left _ _))
    have vy : v ≤ y := hv.2.trans ((min_le_left _ _).trans (min_le_right _ _))
    exact ⟨σ v, Ioo_subset_Icc_self (hw ⟨h.le, vw⟩), F.pos v ⟨h.le, vy⟩⟩⟩
  exact absurd (le_csSup Xb zX) (not_le.2 xz)

/-- **The ride from the contact passes the whole path of the corner**. -/
theorem lands_past {D Wc Γ E : Set ℂ} {j : ℝ → ℂ} {a c : Passage} {s₀ s₁ t₀ : ℚ} {t' τ q b : ℝ}
    (X : Touch D Wc Γ E j a c s₀ s₁ t₀ t' τ q b) :
    ∃ (i : ℚ × ℚ) (e : Side), ∃ N ∈ Kn, ∃ χ : ℂ → ℂ, ratC i ∈ D \ Wc ∧ ratC i ∈ E ∧
      Lands D (a.pos '' Ioc (s₀ : ℝ) s₁ ∪ c.pos '' Ioc (t₀ : ℝ) τ) (ratC i) N e c.pos τ χ ∧
      BijOn χ H (cellOf D Wc (ratC i)) ∧ ∀ (g : Curve) (τ' : ℝ), Rides N χ g c.pos τ τ' → b < τ' := by
  obtain ⟨i, e, N, hN, χ, hu, huE, hd, hbij, hbase, hcont, hin, hmaps, hflat,
    ⟨xr, ρ, hρ, hxc, hx0, hxray, hxj⟩, ⟨y, hyc, hy0, hy⟩, -⟩ := X.corner.chart
  have hNv := Kn_valid N hN
  refine ⟨i, e, N, hN, χ, hu, huE,
    lands_of_touch X hNv hd hbij hbase hcont hin hmaps hflat hρ hxc hx0 hxray hxj hyc hy0 hy, hbij,
    fun g τ' R => ?_⟩
  by_contra h
  have hτ' : τ' ∈ Icc τ b := ⟨R.lt.le, not_lt.1 h⟩
  obtain ⟨-, χy, yc, yn⟩ := hy τ' hτ'
  obtain ⟨ρ₁, -, -, -, ρ1, ρp⟩ := R.clock
  have sub : closure (points N.inner.inside) ⊆ closure (points N.outer.inside) :=
    closure_mono ((IGBlueprint.Lib.N27_1.points_subset_of_within hNv.2.2.2.1).trans (IGBlueprint.Lib.N27_1.points_subset_of_within hNv.2.2.2.2))
  have h1 := R.inside 1 (right_mem_Icc.2 zero_le_one)
  have h2 : χ (y τ') = χ (value (g.run 1)) := by
    rw [χy, ρp τ' (right_mem_Icc.2 R.lt.le), ρ1]
  have h3 := hin (sub yc) (sub h1) h2
  exact yn ⟨g.finish, R.last, h3.symm⟩

/-- **Contacts which accumulate**: the two samples agree a little beyond the contact. -/
theorem beyond_of_accum {k : ℝ} (hk : flowing k) {h₁ h₂ : PlaneField} {a a2 c c2 : Passage}
    (ac : Continuous a.pos) (a2c : Continuous a2.pos) (cc : Continuous c.pos) (c2c : Continuous c2.pos)
    (L₁ : PairLand Kn k h₁ a c) (L₂ : PairLand Kn k h₂ a2 c2)
    {W : Window} {K : ℝ} (hW : restrictField W h₂ = shift (restrictField W h₁) K)
    {sc tc r₁' r₂' : ℝ} (σ : Iic sc ≃o Iic tc) (hσ : ∀ r : Iic sc, c2.pos (σ r) = c.pos r)
    (σw : ℝ ≃o ℝ) (σr : σw r₁' = r₂') (germ : ∀ᶠ r in 𝓝 r₁', a2.pos (σw r) = a.pos r)
    (f : Flattening) (d : Side) (f0 : f.F (a.pos r₁') = 0)
    (hWc : ∀ᶠ p in 𝓝 (a.pos r₁'), 0 < d.sign * (f.F p).im → p ∈ points W)
    {N₀ : Set ℝ} (N₀o : IsOpen N₀) (mono : StrictMonoOn (fun t => (f.F (a.pos t)).re) N₀)
    (real : ∀ t ∈ N₀, (f.F (a.pos t)).im = 0)
    {l : ℝ} (side : ∀ r ∈ Icc l sc, 0 ≤ d.sign * (f.F (c.pos r)).im)
    (sideN : ∀ᶠ r in 𝓝 sc, 0 ≤ d.sign * (f.F (c.pos r)).im)
    -- the two frames
    {s₀ s₁ t₀ t₁ u₀ u₁ v₀ v₁ : ℚ} {q t' q₂ t'' : ℝ} (M₁ : Met a c s₀ s₁ t₀ t₁ q t')
    (M₂ : Met a2 c2 u₀ u₁ v₀ v₁ q₂ t'')
    (hr₁ : r₁' ∈ Ioo (s₀ : ℝ) s₁) (hr₂ : r₂' ∈ Ioo (u₀ : ℝ) u₁) (hsc : sc ∈ Ioo (t₀ : ℝ) t₁)
    (htc : tc ∈ Ioo (v₀ : ℝ) v₁) (meet : a.pos r₁' = c.pos sc)
    {T T₂ : ℝ} (hT : T ∈ Ioo (t₀ : ℝ) t₁) (scT : sc ≤ T) (e₁ : a.pos s₁ ∉ c.pos '' Icc (t₀ : ℝ) T)
    (hT₂ : T₂ ∈ Ioo (v₀ : ℝ) v₁) (tcT : tc ≤ T₂) (e₂ : a2.pos u₁ ∉ c2.pos '' Icc (v₀ : ℝ) T₂)
    (sub₁ : Icc (s₀ : ℝ) s₁ ⊆ N₀) (germ₂ : ∀ r ∈ Icc (u₀ : ℝ) u₁, a2.pos r = a.pos (σw.symm r) ∧ σw.symm r ∈ N₀)
    (lt₀ : l ≤ t₀) (lv : ∀ r : Iic sc, (v₀ : ℝ) ≤ σ r → l ≤ r)
    -- contacts and non-contacts accumulate
    (con : ∀ r < sc, ∃ r' ∈ Ioo r sc, c.pos r' ∈ a.pos '' Icc (s₀ : ℝ) s₁)
    (off₁ : ∀ r < sc, ∃ r' ∈ Ioo r sc, c.pos r' ∉ a.pos '' Icc (s₀ : ℝ) s₁)
    (off₂ : ∀ r < tc, ∃ r' ∈ Ioo r tc, c2.pos r' ∉ a2.pos '' Icc (u₀ : ℝ) u₁)
    (ord : ∀ v ∈ Icc (t₀ : ℝ) sc, ∀ w ∈ Icc (t₀ : ℝ) sc, ∀ x ∈ Icc (s₀ : ℝ) s₁, ∀ y ∈ Icc (s₀ : ℝ) s₁,
      a.pos x = c.pos v → a.pos y = c.pos w → v < w → x < y)
    (norev₁ : ∀ s t, c.pos s = a.pos t → ¬ Co c.pos (neg a.pos) s (-t))
    (norev₂ : ∀ s t, c2.pos s = a2.pos t → ¬ Co c2.pos (neg a2.pos) s (-t))
    (keep₁ : (∀ s t, c.pos s = a.pos t → ¬ Co c.pos a.pos s t) ∨
      ∀ s t, c.pos s = a.pos t → Co (neg c.pos) (neg a.pos) (-s) (-t) → Co c.pos a.pos s t)
    (keep₂ : (∀ s t, c2.pos s = a2.pos t → ¬ Co c2.pos a2.pos s t) ∨
      ∀ s t, c2.pos s = a2.pos t → Co (neg c2.pos) (neg a2.pos) (-s) (-t) → Co c2.pos a2.pos s t) :
    ∃ s' > sc, ∃ t' > tc, ∃ σ' : Iic s' ≃o Iic t', ∀ r : Iic s', c2.pos (σ' r) = c.pos r := by
  obtain ⟨σg, σgs, σgv⟩ := past_extend σ
  have past : ∀ r ≤ sc, c2.pos (σg r) = c.pos r := fun r hr => by
    rw [σgv r hr]
    exact hσ ⟨r, hr⟩
  have σgsi : σg.symm tc = sc := by rw [← σgs, σg.symm_apply_apply]
  have σm : ∀ r ≤ tc, σg.symm r ≤ sc := fun r hr => σgsi ▸ σg.symm.monotone hr
  have past' : ∀ r ≤ tc, c.pos (σg.symm r) = c2.pos r := fun r hr => by
    have h2 := past _ (σm r hr)
    rw [σg.apply_symm_apply] at h2
    exact h2.symm
  have hQ : c2.pos tc = c.pos sc := σgs ▸ past sc le_rfl
  have hQ2 : a2.pos r₂' = c.pos sc := by
    rw [(germ₂ r₂' (Ioo_subset_Icc_self hr₂)).1, ← σr, σw.symm_apply_apply, meet]
  have lv' : l ≤ σg.symm v₀ := by
    have h1 : σg.symm v₀ ≤ sc := σm _ htc.1.le
    have h2 := lv ⟨_, h1⟩ (by rw [← σgv _ h1, σg.apply_symm_apply])
    exact h2
  -- the flat picture with the path above
  obtain ⟨G, hG⟩ : ∃ G : ℂ ≃ₜ ℂ, ∀ z, (G z).re = (f.F z).re ∧ (G z).im = d.sign * (f.F z).im := by
    cases d
    · exact ⟨f.F.trans Complex.conjCLE.toHomeomorph, fun z => ⟨by simp, by simp [Side.sign]⟩⟩
    · exact ⟨f.F, fun z => ⟨rfl, by simp [Side.sign]⟩⟩
  have G0 : G (a.pos r₁') = 0 := Complex.ext (by rw [(hG _).1, f0]) (by rw [(hG _).2, f0]; simp)
  have Gim : ∀ t ∈ N₀, (G (a.pos t)).im = 0 := fun t ht => by rw [(hG _).2, real t ht, mul_zero]
  have Gmono : StrictMonoOn (fun t => (G (a.pos t)).re) N₀ := fun x hx y hy h => by
    have := mono hx hy h
    simpa only [(hG _).1] using this
  -- the flat picture moved along the wall
  have shifted : ∀ x : ℝ, x ∈ N₀ → ∃ H' : ℂ ≃ₜ ℂ, (∀ z, (H' z).im = (G z).im) ∧
      (∀ z, (H' z).re = (G z).re - (G (a.pos x)).re) ∧ H' (a.pos x) = 0 := fun x hx => by
    refine ⟨G.trans (Homeomorph.addRight (-(G (a.pos x)))), fun z => ?_, fun z => ?_, ?_⟩
    · simp [Gim x hx]
    · simp [sub_eq_add_neg]
    · simp
  -- the germ neighbourhoods
  obtain ⟨δW, hδW, δWs⟩ := Metric.eventually_nhds_iff_ball.1 hWc
  have germ' : ∀ᶠ r in 𝓝 r₂', a.pos (σw.symm r) = a2.pos r := by
    have h1 : Tendsto σw.symm (𝓝 r₂') (𝓝 r₁') := by
      have := σw.symm.continuous.tendsto r₂'
      rwa [← σr, σw.symm_apply_apply, σr] at this
    filter_upwards [h1.eventually germ] with r hr
    rw [σw.apply_symm_apply] at hr
    exact hr.symm
  obtain ⟨δa, δa0, ha⟩ := germ_near (S := univ) (y := a2.pos) ac M₁.inj.1 (Ioo_subset_Icc_self hr₁) σw σr hr₂
    (by rwa [nhdsWithin_univ])
  obtain ⟨δa', δa'0, ha'⟩ := germ_near (S := univ) (y := a.pos) a2c M₂.inj.1 (Ioo_subset_Icc_self hr₂) σw.symm
    (by rw [← σr, σw.symm_apply_apply]) hr₁ (by rwa [nhdsWithin_univ])
  obtain ⟨δc, δc0, hc⟩ := germ_near (S := Iic sc) (y := c2.pos) cc M₁.inj.2 (Ioo_subset_Icc_self hsc) σg σgs htc
    (by filter_upwards [self_mem_nhdsWithin] with r hr using past r hr)
  obtain ⟨δc', δc'0, hc'⟩ := germ_near (S := Iic tc) (y := c.pos) c2c M₂.inj.2 (Ioo_subset_Icc_self htc) σg.symm σgsi
    hsc (by filter_upwards [self_mem_nhdsWithin] with r hr using past' r hr)
  rw [meet] at ha
  rw [hQ2] at ha'
  rw [hQ] at hc'
  -- points of the first wall near the contact have parameters inside the window
  obtain ⟨δe, δe0, he⟩ := germ_near (S := univ) (y := a.pos) ac M₁.inj.1 (Ioo_subset_Icc_self hr₁)
    (OrderIso.refl ℝ) rfl hr₁ (by simp)
  rw [meet] at he
  set δ := min (min (min (min δa δa') (min δc δc')) δW) δe with hδ
  have δ0 : 0 < δ := lt_min (lt_min (lt_min (lt_min δa0 δa'0) (lt_min δc0 δc'0)) hδW) δe0
  have m0 : δ ≤ min (min (min δa δa') (min δc δc')) δW := min_le_left _ _
  have l9 : δ ≤ δe := min_le_right _ _
  have m1 : δ ≤ min (min δa δa') (min δc δc') := m0.trans (min_le_left _ _)
  have l3 : δ ≤ δW := m0.trans (min_le_right _ _)
  have l5 : δ ≤ δa := m1.trans ((min_le_left _ _).trans (min_le_left _ _))
  have l6 : δ ≤ δa' := m1.trans ((min_le_left _ _).trans (min_le_right _ _))
  have l7 : δ ≤ δc := m1.trans ((min_le_right _ _).trans (min_le_left _ _))
  have l8 : δ ≤ δc' := m1.trans ((min_le_right _ _).trans (min_le_right _ _))
  have cnear : ∀ᶠ v in 𝓝 sc, c.pos v ∈ ball (c.pos sc) δ :=
    cc.continuousAt.eventually (ball_mem_nhds _ δ0)
  obtain ⟨η, η0, hη⟩ := Metric.eventually_nhds_iff_ball.1 cnear
  -- a contact of the first path with the first wall is a contact of the second with the second
  have twin : ∀ v ∈ Ioc (t₀ : ℝ) sc, c.pos v ∈ ball (c.pos sc) δ → c.pos v ∈ a.pos '' Icc (s₀ : ℝ) s₁ →
      σg v ∈ Ioo (v₀ : ℝ) v₁ ∧ c2.pos (σg v) = c.pos v ∧ c2.pos (σg v) ∈ a2.pos '' Icc (u₀ : ℝ) u₁ := by
    intro v hv hb ⟨x, hx, e⟩
    obtain ⟨h1, h2⟩ := hc v ⟨hv.1.le, hv.2.trans hsc.2.le⟩ hv.2 (ball_subset_ball l7 hb)
    obtain ⟨h3, h4⟩ := ha x hx (mem_univ x) (e ▸ ball_subset_ball l5 hb)
    exact ⟨h1, h2, σw x, Ioo_subset_Icc_self h3, by rw [h4, e, h2]⟩
  -- the first landing of each sample
  have t's : t' < sc := by
    obtain ⟨v, hv, h⟩ := con t₀ hsc.1
    refine lt_of_le_of_lt (not_lt.1 fun h1 => ?_) hv.2
    exact M₁.first v ⟨hv.1, h1⟩ h
  have t's₂ : t'' < tc := by
    have h1 : ∀ᶠ v in 𝓝 sc, (v₀ : ℝ) < σg v :=
      σg.continuous.continuousAt.eventually (σgs.symm ▸ Ioi_mem_nhds htc.1)
    obtain ⟨η', η'0, hη'⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and cnear)
    obtain ⟨v, hv, h⟩ := con (max t₀ (sc - min η' η)) (max_lt hsc.1 (by linarith [lt_min η'0 η0]))
    have vI : v ∈ ball sc η' := by
      rw [Real.ball_eq_Ioo]
      exact ⟨by linarith [(le_max_right (t₀ : ℝ) _).trans_lt hv.1, min_le_left η' η], by linarith [hv.2]⟩
    obtain ⟨h2, h3⟩ := hη' v vI
    obtain ⟨-, -, h4⟩ := twin v ⟨(le_max_left _ _).trans_lt hv.1, hv.2.le⟩ h3 h
    have h5 : σg v < tc := σgs ▸ σg.strictMono hv.2
    refine lt_of_le_of_lt (not_lt.1 fun h6 => ?_) h5
    exact M₂.first (σg v) ⟨h2, h6⟩ h4
  obtain ⟨D₁, hD₁, hD₁b, hD₁U, hF₁⟩ := M₁.frm
  obtain ⟨D₂, hD₂, hD₂b, hD₂U, hF₂⟩ := M₂.frm
  have t'T : t' ≤ T := t's.le.trans scT
  have t'T₂ : t'' ≤ T₂ := t's₂.le.trans tcT
  obtain ⟨B₁, hB₁o, hB₁s, -, cl₁⟩ := L₁ D₁ hD₁ hD₁b hD₁U s₀ s₁ t₀ t₁ hF₁ T hT e₁ q M₁.hs t'
    ⟨M₁.ht.1, t'T⟩ M₁.meet M₁.first
  obtain ⟨B₂, hB₂o, hB₂s, -, cl₂⟩ := L₂ D₂ hD₂ hD₂b hD₂U u₀ u₁ v₀ v₁ hF₂ T₂ hT₂ e₂ q₂ M₂.hs t''
    ⟨M₂.ht.1, t'T₂⟩ M₂.meet M₂.first
  -- the first landing of the first sample
  have hit' : c.pos t' ∈ a.pos '' Icc (s₀ : ℝ) s₁ := ⟨q, Ioo_subset_Icc_self M₁.hs, M₁.meet⟩
  have land₁ : ∃ D' ∈ regions, D' ⊆ B₁ ∧ ∃ N' ∈ Kn, ∃ (i' : ℚ × ℚ) (e' : Side) (χ' : ℂ → ℂ),
      Lands D' (a.pos '' Ioc (s₀ : ℝ) s₁ ∪ c.pos '' Ioc (t₀ : ℝ) t') (ratC i') N' e' c.pos t' χ' := by
    have qN : q ∈ N₀ := sub₁ (Ioo_subset_Icc_self M₁.hs)
    obtain ⟨H', Him, Hre, H0⟩ := shifted q qN
    have straight : ∃ N ∈ 𝓝 q, StrictMonoOn (fun t => (H' (a.pos t)).re) N ∧ ∀ t ∈ N, (H' (a.pos t)).im = 0 := by
      refine ⟨N₀, N₀o.mem_nhds qN, fun x hx y hy h => ?_, fun t ht => (Him _).trans (Gim t ht)⟩
      simp only [Hre]
      exact sub_lt_sub_right (Gmono hx hy h) _
    have Hside : ∀ᶠ r in 𝓝 t', 0 ≤ (H' (c.pos r)).im := by
      filter_upwards [Ioo_mem_nhds M₁.ht.1 t's] with r hr
      rw [Him, (hG _).2]
      exact side r ⟨lt₀.trans hr.1.le, hr.2.le⟩
    have leaves : ∃ᶠ v in 𝓝[>] t', c.pos v ∉ a.pos '' Icc (s₀ : ℝ) s₁ := by
      obtain ⟨v, hv, h⟩ := off₁ t' t's
      refine leaves_of_contact ac cc M₁.inj.1 (lo := t₀) (hi := t₁) (M₁.inj.2.mono Ioo_subset_Icc_self) M₁.ht.1
        (hv.2.trans hsc.2) hv.1 M₁.hs M₁.meet h (fun w hw e => ?_) (norev₁ _ _ M₁.meet.symm) ?_
      · exact e₁ ⟨w, ⟨M₁.ht.1.le.trans hw.1, hw.2.trans (hv.2.le.trans scT)⟩, e⟩
      · rcases keep₁ with h | h
        · exact Or.inl (h _ _ M₁.meet.symm)
        · exact Or.inr fun s _ t _ e => h s t e
    obtain ⟨E, -, corners⟩ := corner_at ac cc M₁.inj.1 M₁.inj.2 M₁.hs M₁.ht M₁.meet H' H0 straight Hside
      ⟨t₀, M₁.ht.1, M₁.first⟩ leaves
    obtain ⟨ε, ε0, εB⟩ := Metric.isOpen_iff.1 hB₁o (c.pos t') (hB₁s ⟨hit', t', ⟨M₁.ht.1.le, t'T⟩, rfl⟩)
    obtain ⟨D, hD, Dε, b, Wc, Γ, j, hb, hC, hcut, harc, hpast, henters⟩ := corners ε ε0
    have X : Touch D Wc Γ E j a c s₀ s₁ t₀ t' t' t' b :=
      { corner := hC, after := le_rfl, le := le_rfl, lt := hb.1, cut := hcut, arc := harc, hit := hit'
        gap := ⟨t₀, ⟨le_rfl, M₁.ht.1⟩, M₁.first⟩, past := hpast, enters := henters }
    obtain ⟨i, e, N, hN, χ, -, -, lands, -⟩ := lands_exists X
    exact ⟨D, hD, Dε.trans εB, N, hN, i, e, χ, lands⟩
  -- the first landing of the second sample
  have hit'' : c2.pos t'' ∈ a2.pos '' Icc (u₀ : ℝ) u₁ := ⟨q₂, Ioo_subset_Icc_self M₂.hs, M₂.meet⟩
  have land₂ : ∃ D' ∈ regions, D' ⊆ B₂ ∧ ∃ N' ∈ Kn, ∃ (i' : ℚ × ℚ) (e' : Side) (χ' : ℂ → ℂ),
      Lands D' (a2.pos '' Ioc (u₀ : ℝ) u₁ ∪ c2.pos '' Ioc (v₀ : ℝ) t'') (ratC i') N' e' c2.pos t'' χ' := by
    have qI := Ioo_subset_Icc_self M₂.hs
    have qN : σw.symm q₂ ∈ N₀ := (germ₂ q₂ qI).2
    obtain ⟨H', Him, Hre, H0⟩ := shifted _ qN
    have H0' : H' (a2.pos q₂) = 0 := by rw [(germ₂ q₂ qI).1, H0]
    have straight : ∃ N ∈ 𝓝 q₂, StrictMonoOn (fun t => (H' (a2.pos t)).re) N ∧ ∀ t ∈ N, (H' (a2.pos t)).im = 0 := by
      refine ⟨Ioo (u₀ : ℝ) u₁, isOpen_Ioo.mem_nhds M₂.hs, fun x hx y hy h => ?_, fun t ht => ?_⟩
      · have hx' := germ₂ x (Ioo_subset_Icc_self hx)
        have hy' := germ₂ y (Ioo_subset_Icc_self hy)
        simp only [Hre, hx'.1, hy'.1]
        exact sub_lt_sub_right (Gmono hx'.2 hy'.2 (σw.symm.strictMono h)) _
      · have ht' := germ₂ t (Ioo_subset_Icc_self ht)
        rw [ht'.1, Him]
        exact Gim _ ht'.2
    have Hside : ∀ᶠ r in 𝓝 t'', 0 ≤ (H' (c2.pos r)).im := by
      filter_upwards [Ioo_mem_nhds M₂.ht.1 t's₂] with r hr
      rw [Him, ← past' r hr.2.le, (hG _).2]
      exact side _ ⟨lv'.trans (σg.symm.monotone hr.1.le), σm r hr.2.le⟩
    have leaves : ∃ᶠ v in 𝓝[>] t'', c2.pos v ∉ a2.pos '' Icc (u₀ : ℝ) u₁ := by
      obtain ⟨v, hv, h⟩ := off₂ t'' t's₂
      refine leaves_of_contact a2c c2c M₂.inj.1 (lo := v₀) (hi := v₁) (M₂.inj.2.mono Ioo_subset_Icc_self) M₂.ht.1
        (hv.2.trans htc.2) hv.1 M₂.hs M₂.meet h (fun w hw e => ?_) (norev₂ _ _ M₂.meet.symm) ?_
      · exact e₂ ⟨w, ⟨M₂.ht.1.le.trans hw.1, hw.2.trans (hv.2.le.trans tcT)⟩, e⟩
      · rcases keep₂ with h | h
        · exact Or.inl (h _ _ M₂.meet.symm)
        · exact Or.inr fun s _ t _ e => h s t e
    obtain ⟨E, -, corners⟩ := corner_at a2c c2c M₂.inj.1 M₂.inj.2 M₂.hs M₂.ht M₂.meet H' H0' straight Hside
      ⟨v₀, M₂.ht.1, M₂.first⟩ leaves
    obtain ⟨ε, ε0, εB⟩ := Metric.isOpen_iff.1 hB₂o (c2.pos t'') (hB₂s ⟨hit'', t'', ⟨M₂.ht.1.le, t'T₂⟩, rfl⟩)
    obtain ⟨D, hD, Dε, b, Wc, Γ, j, hb, hC, hcut, harc, hpast, henters⟩ := corners ε ε0
    have X : Touch D Wc Γ E j a2 c2 u₀ u₁ v₀ t'' t'' t'' b :=
      { corner := hC, after := le_rfl, le := le_rfl, lt := hb.1, cut := hcut, arc := harc, hit := hit''
        gap := ⟨v₀, ⟨le_rfl, M₂.ht.1⟩, M₂.first⟩, past := hpast, enters := henters }
    obtain ⟨i, e, N, hN, χ, -, -, lands, -⟩ := lands_exists X
    exact ⟨D, hD, Dε.trans εB, N, hN, i, e, χ, lands⟩
  -- the one region for all late contacts
  have scB : c.pos sc ∈ B₁ ∩ B₂ ∩ ball (c.pos sc) δ := by
    refine ⟨⟨hB₁s ⟨⟨r₁', Ioo_subset_Icc_self hr₁, meet⟩, sc, ⟨hsc.1.le, scT⟩, rfl⟩, ?_⟩, mem_ball_self δ0⟩
    exact hQ ▸ hB₂s ⟨⟨r₂', Ioo_subset_Icc_self hr₂, hQ2.trans hQ.symm⟩, tc, ⟨htc.1.le, tcT⟩, rfl⟩
  have Gside : ∀ᶠ r in 𝓝 sc, 0 ≤ (G (c.pos r)).im := by
    filter_upwards [sideN] with r hr
    rwa [(hG _).2]
  obtain ⟨D, hD, DB, b, κ, hb, κ0, through⟩ := corner_through ac cc M₁.inj.1 M₁.inj.2 hr₁ hsc meet G G0
    ⟨N₀, N₀o.mem_nhds (sub₁ (Ioo_subset_Icc_self hr₁)), Gmono, Gim⟩ Gside ((hB₁o.inter hB₂o).inter isOpen_ball) scB
  have DB₁ : D ⊆ B₁ := fun z hz => (DB hz).1.1
  have DB₂ : D ⊆ B₂ := fun z hz => (DB hz).1.2
  have Dδ : D ⊆ ball (c.pos sc) δ := fun z hz => (DB hz).2
  -- a late contact
  set m := max (max t' (sc - κ)) (sc - η) with hm
  have msc : m < sc := max_lt (max_lt t's (by linarith)) (by linarith)
  obtain ⟨w₀, hw₀, off₀⟩ := off₁ m msc
  obtain ⟨w₂, hw₂, con₂⟩ := con w₀ hw₀.2
  set C : Set ℝ := Icc w₀ w₂ ∩ c.pos ⁻¹' (a.pos '' Icc (s₀ : ℝ) s₁) with hC'
  have Ccl : IsClosed C := isClosed_Icc.inter ((isCompact_Icc.image ac).isClosed.preimage cc)
  have Cne : C.Nonempty := ⟨w₂, right_mem_Icc.2 hw₂.1.le, con₂⟩
  have Cb : BddBelow C := ⟨w₀, fun x hx => hx.1.1⟩
  set τ := sInf C with hτ
  have τC : τ ∈ C := Ccl.csInf_mem Cne Cb
  have w₀τ : w₀ < τ := lt_of_le_of_ne τC.1.1 fun h => off₀ (h ▸ τC.2)
  have τsc : τ < sc := τC.1.2.trans_lt hw₂.2
  have gap : ∀ v ∈ Ioo w₀ τ, c.pos v ∉ a.pos '' Icc (s₀ : ℝ) s₁ := fun v hv h =>
    absurd (csInf_le Cb (show v ∈ C from ⟨⟨hv.1.le, hv.2.le.trans τC.1.2⟩, h⟩)) (not_le.2 hv.2)
  have mw : m < w₀ := hw₀.1
  have t'τ : t' < τ := ((le_max_left _ _).trans (le_max_left _ _)).trans_lt (mw.trans w₀τ)
  have κτ : sc - κ < τ := ((le_max_right _ _).trans (le_max_left _ _)).trans_lt (mw.trans w₀τ)
  have t₀w : (t₀ : ℝ) < w₀ := M₁.ht.1.trans (((le_max_left _ _).trans (le_max_left _ _)).trans_lt mw)
  have inδ : ∀ v ∈ Icc w₀ sc, c.pos v ∈ ball (c.pos sc) δ := fun v hv => by
    refine hη v ?_
    rw [Real.ball_eq_Ioo]
    exact ⟨((le_max_right _ _).trans_lt mw).trans_le hv.1, by linarith [hv.2]⟩
  obtain ⟨x, hx, ex⟩ := τC.2
  have xI : x ∈ Ioo (s₀ : ℝ) s₁ :=
    (he x hx (mem_univ x) (ex ▸ ball_subset_ball l9 (inδ τ ⟨w₀τ.le, τsc.le⟩))).1
  obtain ⟨w₃, hw₃, con₃⟩ := con τ τsc
  obtain ⟨y, hy, ey⟩ := con₃
  have t₀τ : (t₀ : ℝ) < τ := t₀w.trans w₀τ
  have before : ∀ v ∈ Ico (t₀ : ℝ) τ, ∀ z ∈ Icc (s₀ : ℝ) s₁, a.pos z = c.pos v → z < x := fun v hv z hz e =>
    ord v ⟨hv.1, hv.2.le.trans τsc.le⟩ τ ⟨t₀τ.le, τsc.le⟩ z hz x hx e ex hv.2
  have later : ∃ v ∈ Ioo τ sc, ∃ z ∈ Icc (s₀ : ℝ) s₁, x < z ∧ a.pos z = c.pos v :=
    ⟨w₃, hw₃, y, hy, ord τ ⟨t₀τ.le, τsc.le⟩ w₃ ⟨(t₀τ.trans hw₃.1).le, hw₃.2.le⟩ x hx y hy ex ey hw₃.1, ey⟩
  have leaves : ∃ᶠ v in 𝓝[>] τ, c.pos v ∉ a.pos '' Icc (s₀ : ℝ) s₁ := by
    obtain ⟨v, hv, h⟩ := off₁ τ τsc
    refine leaves_of_contact ac cc M₁.inj.1 (lo := t₀) (hi := t₁) (M₁.inj.2.mono Ioo_subset_Icc_self) t₀τ
      (hv.2.trans hsc.2) hv.1 xI ex h (fun w hw e => ?_) (norev₁ _ _ ex.symm) ?_
    · exact e₁ ⟨w, ⟨t₀τ.le.trans hw.1, hw.2.trans (hv.2.le.trans scT)⟩, e⟩
    · rcases keep₁ with h | h
      · exact Or.inl (h _ _ ex.symm)
      · exact Or.inr fun s _ t _ e => h s t e
  obtain ⟨E, Wc, Γ, j, Eup, hCn, hcut, harc, hpast, henters⟩ := through τ ⟨κτ, τsc⟩ x xI ex before leaves later
  have hit : c.pos τ ∈ a.pos '' Icc (s₀ : ℝ) s₁ := τC.2
  have X : Touch D Wc Γ E j a c s₀ s₁ t₀ τ τ τ b :=
    { corner := hCn, after := le_rfl, le := le_rfl, lt := τsc.trans hb.1, cut := hcut, arc := harc, hit := hit
      gap := ⟨w₀, ⟨t₀w.le, w₀τ⟩, gap⟩, past := hpast, enters := henters }
  obtain ⟨i, e, N, hN, χ, hu, huE, lands, hbij, beyond⟩ := lands_past X
  have hNv := Kn_valid N hN
  obtain ⟨α, hα⟩ := N28_2P8a.exists_lift lands.holo hbij.injOn
  obtain ⟨τ₁', hτ₁', R₁⟩ := cl₁ land₁ D hD DB₁ N hN i e τ ⟨t'τ.le, τsc.le.trans scT⟩ hit
    ⟨w₀, ⟨t₀w.le, w₀τ⟩, gap⟩ χ α lands hα
  -- the second sample at the same contact
  have τball : c.pos τ ∈ ball (c.pos sc) δ := inδ τ ⟨w₀τ.le, τsc.le⟩
  obtain ⟨στ1, στ2, στ3⟩ := twin τ ⟨t₀τ, τsc.le⟩ τball hit
  have στtc : σg τ < tc := σgs ▸ σg.strictMono τsc
  have στw : σg w₀ < σg τ := σg.strictMono w₀τ
  have v₀w : (v₀ : ℝ) < σg w₀ := by
    have h1 := hc w₀ ⟨t₀w.le, (w₀τ.trans τsc).le.trans hsc.2.le⟩ (w₀τ.trans τsc).le
      (ball_subset_ball l7 (inδ w₀ ⟨le_rfl, (w₀τ.trans τsc).le⟩))
    exact h1.1.1
  have gap₂ : ∀ v ∈ Ioo (σg w₀) (σg τ), c2.pos v ∉ a2.pos '' Icc (u₀ : ℝ) u₁ := by
    rintro v hv ⟨z, hz, ez⟩
    have vtc : v ≤ tc := hv.2.le.trans στtc.le
    have h1 : w₀ < σg.symm v := by
      have := σg.symm.strictMono hv.1
      rwa [σg.symm_apply_apply] at this
    have h2 : σg.symm v < τ := by
      have := σg.symm.strictMono hv.2
      rwa [σg.symm_apply_apply] at this
    have h3 := inδ _ ⟨h1.le, σm v vtc⟩
    rw [past' v vtc] at h3
    obtain ⟨h4, h5⟩ := ha' z hz (mem_univ z) (ez ▸ ball_subset_ball l6 h3)
    exact gap _ ⟨h1, h2⟩ ⟨σw.symm z, Ioo_subset_Icc_self h4, by rw [h5, ez, past' v vtc]⟩
  have walls : D \ (a.pos '' Ioc (s₀ : ℝ) s₁ ∪ c.pos '' Ioc (t₀ : ℝ) τ) =
      D \ (a2.pos '' Ioc (u₀ : ℝ) u₁ ∪ c2.pos '' Ioc (v₀ : ℝ) (σg τ)) := by
    ext z
    refine and_congr_right fun zD => not_congr ?_
    have zb : ∀ {δ' : ℝ}, δ ≤ δ' → z ∈ ball (c.pos sc) δ' := fun h => ball_subset_ball h (Dδ zD)
    have στsi : σg.symm (σg τ) = τ := σg.symm_apply_apply τ
    constructor
    · rintro (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩)
      · obtain ⟨h1, h2⟩ := ha r (Ioc_subset_Icc_self hr) (mem_univ r) (zb l5)
        exact Or.inl ⟨σw r, Ioo_subset_Ioc_self h1, h2⟩
      · have rsc : r ≤ sc := hr.2.trans τsc.le
        obtain ⟨h1, h2⟩ := hc r ⟨hr.1.le, rsc.trans hsc.2.le⟩ rsc (zb l7)
        exact Or.inr ⟨σg r, ⟨h1.1, σg.monotone hr.2⟩, h2⟩
    · rintro (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩)
      · obtain ⟨h1, h2⟩ := ha' r (Ioc_subset_Icc_self hr) (mem_univ r) (zb l6)
        exact Or.inl ⟨σw.symm r, Ioo_subset_Ioc_self h1, h2⟩
      · have rtc : r ≤ tc := hr.2.trans στtc.le
        obtain ⟨h1, h2⟩ := hc' r ⟨hr.1.le, rtc.trans htc.2.le⟩ rtc (zb l8)
        exact Or.inr ⟨σg.symm r, ⟨h1.1, στsi ▸ σg.symm.monotone hr.2⟩, h2⟩
  have lands₂ : Lands D (a2.pos '' Ioc (u₀ : ℝ) u₁ ∪ c2.pos '' Ioc (v₀ : ℝ) (σg τ)) (ratC i) N e c2.pos (σg τ) χ := by
    have στsi : σg.symm (σg τ) = τ := σg.symm_apply_apply τ
    refine lands_congr hNv lands walls (φ := σg) (φ' := σg.symm) (tendsto_left σg rfl) (tendsto_right σg rfl)
      (tendsto_left σg.symm στsi) (tendsto_right σg.symm στsi) ?_ ?_
    · filter_upwards [Iio_mem_nhds τsc] with v hv using past v (le_of_lt hv)
    · filter_upwards [Iio_mem_nhds στtc] with v hv using past' v (le_of_lt hv)
  have hm : MapsTo χ H (points W) := fun z hz => by
    have h := hbij.mapsTo hz
    have zD : χ z ∈ D := (connectedComponentIn_subset _ _ h).1
    have zE : χ z ∈ E := hCn.cell_sub hu huE h
    refine δWs _ (meet ▸ ball_subset_ball l3 (Dδ zD)) ?_
    rw [← (hG _).2]
    exact Eup _ zE
  have B₂' := banked_twin hNv lands.holo hbij.injOn hm hα hW R₁.banked
  have t''τ : t'' ≤ σg τ := not_lt.1 fun h => M₂.first (σg τ) ⟨στ1.1, h⟩ στ3
  obtain ⟨τ₂', -, R₂⟩ := cl₂ land₂ D hD DB₂ N hN i e (σg τ) ⟨t''τ, στtc.le.trans tcT⟩ στ3
    ⟨σg w₀, ⟨v₀w.le, στw⟩, gap₂⟩ χ α lands₂ hα
  obtain ⟨cu, r₁, r₂⟩ := N28_2P1.same_curve hk hNv R₁ (landRead_twin hNv lands.holo hbij.injOn hm hα hW R₂)
  obtain ⟨ρ₁, ρ₁c, ρ₁m, ρ₁0, ρ₁1, ρ₁p⟩ := r₁.clock
  obtain ⟨ρ₂, ρ₂c, ρ₂m, ρ₂0, ρ₂1, ρ₂p⟩ := r₂.clock
  have past₁ : sc < τ₁' := hb.1.trans (beyond _ _ r₁)
  refine ride_beyond (g := fun l => χ (value (cu.run l))) σ hσ τsc.le (σgv τ τsc.le).symm r₁.lt r₂.lt ρ₁c ρ₁m ρ₁0 ρ₁1
    ρ₁p ρ₂c ρ₂m ρ₂0 ρ₂1 ρ₂p past₁ (M₂.inj.2.mono Ioo_subset_Icc_self) στ1.1 htc.2

end IGBlueprint.Lib.N34_4

import IGBlueprint.Lib.N34_4BounceCornerAt
import IGBlueprint.Lib.N34_4BounceChart
import IGBlueprint.Lib.N34_4BounceXfer
import IGBlueprint.Lib.N34_4BounceSide
import IGBlueprint.Lib.N28_2P1

/-!
# Node 34.4, B3 at a wall: a path which leaves the wall after a first contact

`beyond_of_leaves`: two samples, fields which agree on a window up to a constant, paths `c`, `c2` with matched pasts up
to their first contact with walls `a`, `a2` which agree near it. If the first path leaves the wall right after the
contact and the wall is ahead at the landing (`dir`), then the two paths agree a little beyond the contact.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function

namespace IGBlueprint.Lib.N34_4

open IGBlueprint IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N27_5Fin IGBlueprint.Lib.N28_2FinPer IGBlueprint.Lib.N28_2P5
open IGBlueprint.Lib.N28_2Fin (ratC)

/-- A frame for a wall and a path, at the first contact of the path with the wall. -/
structure Met (a c : Passage) (s₀ s₁ t₀ t₁ : ℚ) (s' t' : ℝ) : Prop where
  frm : ∃ D₀ ∈ regions, Bornology.IsBounded D₀ ∧ closure D₀ ⊆ points (⊤ : Window) ∧ Frm D₀ a c s₀ s₁ t₀ t₁
  hs : s' ∈ Ioo (s₀ : ℝ) s₁
  ht : t' ∈ Ioo (t₀ : ℝ) t₁
  meet : a.pos s' = c.pos t'
  first : ∀ v ∈ Ioo (t₀ : ℝ) t', c.pos v ∉ a.pos '' Icc (s₀ : ℝ) s₁
  endp : ∃ T ∈ Ioo (t₀ : ℝ) t₁, t' ≤ T ∧ a.pos s₁ ∉ c.pos '' Icc (t₀ : ℝ) T

theorem Met.inj {a c : Passage} {s₀ s₁ t₀ t₁ : ℚ} {s' t' : ℝ} (M : Met a c s₀ s₁ t₀ t₁ s' t') :
    InjOn a.pos (Icc (s₀ : ℝ) s₁) ∧ InjOn c.pos (Icc (t₀ : ℝ) t₁) := by
  obtain ⟨_, _, _, _, h⟩ := M.frm
  exact ⟨h.inj, h.inj'⟩

/-- Near a point of an injective arc, a matched arc runs through the same points. -/
theorem germ_near {x y : ℝ → ℂ} (xc : Continuous x) {l h p q l' h' : ℝ} (xi : InjOn x (Icc l h)) (hp : p ∈ Icc l h)
    (e : ℝ ≃o ℝ) (ep : e p = q) (hq : q ∈ Ioo l' h') {S : Set ℝ} (germ : ∀ᶠ r in 𝓝[S] p, y (e r) = x r) :
    ∃ δ > 0, ∀ r ∈ Icc l h, r ∈ S → x r ∈ ball (x p) δ → e r ∈ Ioo l' h' ∧ y (e r) = x r := by
  have h1 : ∀ᶠ r in 𝓝 p, e r ∈ Ioo l' h' :=
    e.continuous.continuousAt.preimage_mem_nhds (ep ▸ isOpen_Ioo.mem_nhds hq)
  obtain ⟨η, η0, hη⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and (eventually_nhdsWithin_iff.1 germ))
  have K : IsCompact (x '' (Icc l h \ ball p η)) := (isCompact_Icc.inter_right isOpen_ball.isClosed_compl).image xc
  have nm : x p ∉ x '' (Icc l h \ ball p η) := by
    rintro ⟨r, hr, e'⟩
    exact hr.2 (xi hr.1 hp e' ▸ mem_ball_self η0)
  obtain ⟨δ, δ0, hδ⟩ := Metric.isOpen_iff.1 K.isClosed.isOpen_compl _ nm
  refine ⟨δ, δ0, fun r hr hS h => ?_⟩
  have rb : r ∈ ball p η := by
    by_contra hn
    exact hδ h ⟨r, ⟨hr, hn⟩, rfl⟩
  exact ⟨(hη r rb).1, (hη r rb).2 hS⟩

theorem tendsto_left (e : ℝ ≃o ℝ) {p q : ℝ} (ep : e p = q) : Tendsto e (𝓝[<] p) (𝓝[<] q) := by
  refine tendsto_nhdsWithin_iff.2 ⟨ep ▸ e.continuous.continuousAt.mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact ep ▸ e.strictMono ht

theorem tendsto_right (e : ℝ ≃o ℝ) {p q : ℝ} (ep : e p = q) : Tendsto e (𝓝[>] p) (𝓝[>] q) := by
  refine tendsto_nhdsWithin_iff.2 ⟨ep ▸ e.continuous.continuousAt.mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact ep ▸ e.strictMono ht

/-- A matching of two pasts is the restriction of a matching of the whole lines. -/
theorem past_extend {s t : ℝ} (σ : Iic s ≃o Iic t) :
    ∃ e : ℝ ≃o ℝ, e s = t ∧ ∀ r (h : r ≤ s), e r = σ ⟨r, h⟩ := by
  have top : (σ ⟨s, mem_Iic.2 le_rfl⟩ : ℝ) = t := by
    rw [show (⟨s, mem_Iic.2 le_rfl⟩ : Iic s) = ⊤ from rfl, OrderIso.map_top]
    rfl
  set F : ℝ → ℝ := fun r => if h : r ≤ s then (σ ⟨r, h⟩ : ℝ) else t + (r - s) with hF
  have Fl : ∀ r (h : r ≤ s), F r = σ ⟨r, h⟩ := fun r h => dite_eq_left h
  have Fr : ∀ r, s < r → F r = t + (r - s) := fun r h => dite_eq_right h.not_ge
  have Fm : StrictMono F := fun v w hvw => by
    by_cases hw : w ≤ s
    · rw [Fl v (hvw.le.trans hw), Fl w hw]
      exact σ.strictMono (show (⟨v, hvw.le.trans hw⟩ : Iic s) < ⟨w, hw⟩ from hvw)
    have hw' := not_le.1 hw
    by_cases hv : v ≤ s
    · rw [Fl v hv, Fr w hw']
      have : (σ ⟨v, hv⟩ : ℝ) ≤ t := (σ ⟨v, hv⟩).2
      linarith
    · rw [Fr v (not_le.1 hv), Fr w hw']
      linarith
  have Fs : Surjective F := fun w => by
    rcases le_or_gt w t with h | h
    · set v := σ.symm ⟨w, h⟩ with hv
      refine ⟨v, ?_⟩
      rw [Fl _ v.2]
      show (σ v : ℝ) = w
      rw [hv, OrderIso.apply_symm_apply]
    · refine ⟨s + (w - t), ?_⟩
      rw [Fr _ (by linarith)]
      ring
  exact ⟨Fm.orderIsoOfSurjective F Fs, (Fl s le_rfl).trans top, fun r h => Fl r h⟩

/-- The bank passes from one field to a field which differs from it by a constant on the window. -/
theorem banked_twin {k : ℝ} {N : Nest} (hN : N.valid) {e : Side} {χ : ℂ → ℂ} {α : ℂ → ℝ}
    (hd : DifferentiableOn ℂ χ H) (hi : InjOn χ H) {W : Window} (hm : MapsTo χ H (points W)) (hα : Lift H χ α)
    {h₁ h₂ : PlaneField} {K : ℝ} (hW : restrictField W h₂ = shift (restrictField W h₁) K)
    (h : Banked k N e χ α h₁) : Banked k N e χ α h₂ := by
  have hs : ∀ {V : Window} (g : Fld V) (a b : ℝ), shift (shift g a) b = shift g (a + b) := fun g a b => by
    refine N21_2Fin.fld_ext fun φ => ?_
    simp only [N21_2Fin.shift_apply]
    ring
  have key : coordField N.middle.inside χ α (chi k) h₂ = shift (coordField N.middle.inside χ α (chi k) h₁) K := by
    rw [← N28_2P8a.chart_field (le_top : W ≤ ⊤) hN hd hi hm hα (chi k) h₂, hW,
      ← N28_2P8a.chart_field (le_top : W ≤ ⊤) hN hd hi hm hα (chi k) h₁]
    have hsub := N28_2P8a.middle_sub hN
    have := N21_2Fin.pullAdd_shift (V := N.middle.inside) (U := W) (f := χ) (hd.mono hsub) (hi.mono hsub)
      (hm.mono_left hsub) (g := fun z => -(chi k) * α z) (g' := fun z => -(chi k) * α z)
      (continuousOn_const.mul (hα.1.mono hsub)) K 0 (fun z _ => by simp) (restrictField W h₁)
    rw [sub_zero] at this
    exact this
  obtain ⟨v, c, hv, h'⟩ := h
  refine ⟨v, c - K, hv, fun i => ?_⟩
  rw [key, hs, add_sub_cancel]
  exact h' i

/-- **The path leaves the wall after the contact**: the two samples agree a little beyond it. -/
theorem beyond_of_leaves {k : ℝ} (hk : flowing k) {h₁ h₂ : PlaneField} {a a2 c c2 : Passage}
    (ac : Continuous a.pos) (a2c : Continuous a2.pos) (cc : Continuous c.pos) (c2c : Continuous c2.pos)
    (L₁ : PairLand Kn k h₁ a c) (L₂ : PairLand Kn k h₂ a2 c2)
    {W : Window} {K : ℝ} (hW : restrictField W h₂ = shift (restrictField W h₁) K)
    {sc tc r₁' r₂' : ℝ} (σ : Iic sc ≃o Iic tc) (hσ : ∀ r : Iic sc, c2.pos (σ r) = c.pos r)
    (σw : ℝ ≃o ℝ) (σr : σw r₁' = r₂') (germ : ∀ᶠ r in 𝓝 r₁', a2.pos (σw r) = a.pos r)
    (f : Flattening) (d : Side) (hs : f.straight a r₁')
    (hWc : ∀ᶠ p in 𝓝 (a.pos r₁'), 0 < d.sign * (f.F p).im → p ∈ points W)
    (side : ∀ᶠ r in 𝓝 sc, 0 ≤ d.sign * (f.F (c.pos r)).im)
    {s₀ s₁ t₀ t₁ u₀ u₁ v₀ v₁ : ℚ} (M₁ : Met a c s₀ s₁ t₀ t₁ r₁' sc) (M₂ : Met a2 c2 u₀ u₁ v₀ v₁ r₂' tc)
    (leaves : ∃ᶠ v in 𝓝[>] sc, c.pos v ∉ a.pos '' Icc (s₀ : ℝ) s₁)
    (dir : ∃ δ > 0, ∀ D ∈ regions, D ⊆ ball (c.pos sc) δ → ∀ N ∈ Kn, ∀ (i : ℚ × ℚ) (e : Side) (χ : ℂ → ℂ),
      Lands D (a.pos '' Ioc (s₀ : ℝ) s₁ ∪ c.pos '' Ioc (t₀ : ℝ) sc) (ratC i) N e c.pos sc χ →
      Ahead D (a.pos '' Ioc (s₀ : ℝ) s₁ ∪ c.pos '' Ioc (t₀ : ℝ) sc) (ratC i) N e c.pos sc χ a.pos r₁') :
    ∃ s' > sc, ∃ t' > tc, ∃ σ' : Iic s' ≃o Iic t', ∀ r : Iic s', c2.pos (σ' r) = c.pos r := by
  obtain ⟨σg, σgs, σgv⟩ := past_extend σ
  have past : ∀ r ≤ sc, c2.pos (σg r) = c.pos r := fun r hr => by
    rw [σgv r hr]
    exact hσ ⟨r, hr⟩
  have hQ : c2.pos tc = c.pos sc := σgs ▸ past sc le_rfl
  have hQa : a2.pos r₂' = c.pos sc := M₂.meet.trans hQ
  -- the flat picture with the path above
  obtain ⟨G, hG⟩ : ∃ G : ℂ ≃ₜ ℂ, ∀ z, (G z).re = (f.F z).re ∧ (G z).im = d.sign * (f.F z).im := by
    cases d
    · exact ⟨f.F.trans Complex.conjCLE.toHomeomorph, fun z => ⟨by simp, by simp [Side.sign]⟩⟩
    · exact ⟨f.F, fun z => ⟨rfl, by simp [Side.sign]⟩⟩
  obtain ⟨-, f0, N₀, hN₀, mono, real⟩ := hs
  have G0 : G (a.pos r₁') = 0 := Complex.ext (by rw [(hG _).1, f0]) (by rw [(hG _).2, f0]; simp)
  have straight : ∃ N ∈ 𝓝 r₁', StrictMonoOn (fun t => (G (a.pos t)).re) N ∧ ∀ t ∈ N, (G (a.pos t)).im = 0 := by
    refine ⟨N₀, hN₀, fun x hx y hy h => ?_, fun t ht => by rw [(hG _).2, real t ht, mul_zero]⟩
    have := mono hx hy h
    simpa only [(hG _).1] using this
  have Gside : ∀ᶠ r in 𝓝 sc, 0 ≤ (G (c.pos r)).im := by
    filter_upwards [side] with r hr
    rwa [(hG _).2]
  obtain ⟨E, Eup, corners⟩ := corner_at ac cc M₁.inj.1 M₁.inj.2 M₁.hs M₁.ht M₁.meet G G0 straight Gside
    ⟨t₀, M₁.ht.1, M₁.first⟩ leaves
  -- the two neighbourhoods of the overlaps
  obtain ⟨T₁, hT₁, scT, end₁⟩ := M₁.endp
  obtain ⟨T₂, hT₂, tcT, end₂⟩ := M₂.endp
  obtain ⟨D₁, hD₁, hD₁b, hD₁U, hF₁⟩ := M₁.frm
  obtain ⟨D₂, hD₂, hD₂b, hD₂U, hF₂⟩ := M₂.frm
  obtain ⟨B₁, hB₁o, hB₁s, -, cl₁⟩ := L₁ D₁ hD₁ hD₁b hD₁U s₀ s₁ t₀ t₁ hF₁ T₁ hT₁ end₁ r₁' M₁.hs sc
    ⟨M₁.ht.1, scT⟩ M₁.meet M₁.first
  obtain ⟨B₂, hB₂o, hB₂s, ah₂, -⟩ := L₂ D₂ hD₂ hD₂b hD₂U u₀ u₁ v₀ v₁ hF₂ T₂ hT₂ end₂ r₂' M₂.hs tc
    ⟨M₂.ht.1, tcT⟩ M₂.meet M₂.first
  have hit₁ : c.pos sc ∈ a.pos '' Icc (s₀ : ℝ) s₁ := ⟨r₁', Ioo_subset_Icc_self M₁.hs, M₁.meet⟩
  obtain ⟨δ₁, hδ₁, δ₁B⟩ := Metric.isOpen_iff.1 hB₁o (c.pos sc) (hB₁s ⟨hit₁, sc, ⟨M₁.ht.1.le, scT⟩, rfl⟩)
  obtain ⟨δ₂, hδ₂, δ₂B⟩ := Metric.isOpen_iff.1 hB₂o (c.pos sc)
    (hQ ▸ hB₂s ⟨⟨r₂', Ioo_subset_Icc_self M₂.hs, M₂.meet⟩, tc, ⟨M₂.ht.1.le, tcT⟩, rfl⟩)
  have hQa1 : a.pos r₁' = c.pos sc := M₁.meet
  obtain ⟨δW, hδW, δWs⟩ := Metric.eventually_nhds_iff_ball.1 hWc
  obtain ⟨δd, hδd, δds⟩ := dir
  -- the walls of the two samples are the same near the contact
  have germ' : ∀ᶠ r in 𝓝 r₂', a.pos (σw.symm r) = a2.pos r := by
    have h1 : Tendsto σw.symm (𝓝 r₂') (𝓝 r₁') := by
      have := σw.symm.continuous.tendsto r₂'
      rwa [← σr, σw.symm_apply_apply, σr] at this
    filter_upwards [h1.eventually germ] with r hr
    rw [σw.apply_symm_apply] at hr
    exact hr.symm
  obtain ⟨δa, δa0, ha⟩ := germ_near (S := univ) (y := a2.pos) ac M₁.inj.1 (Ioo_subset_Icc_self M₁.hs) σw σr M₂.hs
    (by rwa [nhdsWithin_univ])
  obtain ⟨δa', δa'0, ha'⟩ := germ_near (S := univ) (y := a.pos) a2c M₂.inj.1 (Ioo_subset_Icc_self M₂.hs) σw.symm
    (by rw [← σr, σw.symm_apply_apply]) M₁.hs (by rwa [nhdsWithin_univ])
  obtain ⟨δc, δc0, hc⟩ := germ_near (S := Iic sc) (y := c2.pos) cc M₁.inj.2 (Ioo_subset_Icc_self M₁.ht) σg σgs M₂.ht
    (by filter_upwards [self_mem_nhdsWithin] with r hr using past r hr)
  have σgsi : σg.symm tc = sc := by rw [← σgs, σg.symm_apply_apply]
  have past' : ∀ r ≤ tc, c.pos (σg.symm r) = c2.pos r := fun r hr => by
    have h1 : σg.symm r ≤ sc := by
      rw [← σgsi]
      exact σg.symm.monotone hr
    have h2 := past _ h1
    rw [σg.apply_symm_apply] at h2
    exact h2.symm
  obtain ⟨δc', δc'0, hc'⟩ := germ_near (S := Iic tc) (y := c.pos) c2c M₂.inj.2 (Ioo_subset_Icc_self M₂.ht) σg.symm σgsi
    M₁.ht (by filter_upwards [self_mem_nhdsWithin] with r hr using past' r hr)
  rw [hQa1] at ha
  rw [hQa] at ha'
  rw [hQ] at hc'
  set δ := min (min (min δ₁ δ₂) (min δW δd)) (min (min δa δa') (min δc δc')) with hδ
  have δ0 : 0 < δ := lt_min (lt_min (lt_min hδ₁ hδ₂) (lt_min hδW hδd)) (lt_min (lt_min δa0 δa'0) (lt_min δc0 δc'0))
  have l1 : δ ≤ δ₁ := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have l2 : δ ≤ δ₂ := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have l3 : δ ≤ δW := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have l4 : δ ≤ δd := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have l5 : δ ≤ δa := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have l6 : δ ≤ δa' := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have l7 : δ ≤ δc := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have l8 : δ ≤ δc' := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨D, hD, Dδ, b, Wc, Γ, j, hb, hC, hcut, harc, hpast, henters⟩ := corners δ δ0
  have X : Touch D Wc Γ E j a c s₀ s₁ t₀ sc sc sc b :=
    { corner := hC, after := le_rfl, le := le_rfl, lt := hb.1, cut := hcut, arc := harc, hit := hit₁
      gap := ⟨t₀, ⟨le_rfl, M₁.ht.1⟩, M₁.first⟩, past := hpast, enters := henters }
  have walls : D \ (a.pos '' Ioc (s₀ : ℝ) s₁ ∪ c.pos '' Ioc (t₀ : ℝ) sc) =
      D \ (a2.pos '' Ioc (u₀ : ℝ) u₁ ∪ c2.pos '' Ioc (v₀ : ℝ) tc) := by
    ext z
    refine and_congr_right fun zD => not_congr ?_
    have zb : ∀ {δ' : ℝ}, δ ≤ δ' → z ∈ ball (c.pos sc) δ' := fun h => ball_subset_ball h (Dδ zD)
    constructor
    · rintro (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩)
      · obtain ⟨h1, h2⟩ := ha r (Ioc_subset_Icc_self hr) (mem_univ r) (zb l5)
        exact Or.inl ⟨σw r, Ioo_subset_Ioc_self h1, h2⟩
      · obtain ⟨h1, h2⟩ := hc r ⟨hr.1.le, hr.2.trans M₁.ht.2.le⟩ hr.2 (zb l7)
        exact Or.inr ⟨σg r, ⟨h1.1, σgs ▸ σg.monotone hr.2⟩, h2⟩
    · rintro (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩)
      · obtain ⟨h1, h2⟩ := ha' r (Ioc_subset_Icc_self hr) (mem_univ r) (zb l6)
        exact Or.inl ⟨σw.symm r, Ioo_subset_Ioc_self h1, h2⟩
      · obtain ⟨h1, h2⟩ := hc' r ⟨hr.1.le, hr.2.trans M₂.ht.2.le⟩ hr.2 (zb l8)
        exact Or.inr ⟨σg.symm r, ⟨h1.1, σgsi ▸ σg.symm.monotone hr.2⟩, h2⟩
  obtain ⟨i, e, N, hN, χ, hu, huE, lands, hbij⟩ := lands_exists X
  have hNv := Kn_valid N hN
  obtain ⟨α, hα⟩ := N28_2P8a.exists_lift lands.holo hbij.injOn
  have DB₁ : D ⊆ B₁ := Dδ.trans ((ball_subset_ball l1).trans δ₁B)
  have DB₂ : D ⊆ B₂ := Dδ.trans ((ball_subset_ball l2).trans δ₂B)
  obtain ⟨τ₁', -, R₁⟩ := cl₁ ⟨D, hD, DB₁, N, hN, i, e, χ, lands⟩ D hD DB₁ N hN i e sc ⟨le_rfl, scT⟩ hit₁
    ⟨t₀, ⟨le_rfl, M₁.ht.1⟩, M₁.first⟩ χ α lands hα
  have A₁ := δds D hD (Dδ.trans (ball_subset_ball l4)) N hN i e χ lands
  have A₂ : Ahead D (a2.pos '' Ioc (u₀ : ℝ) u₁ ∪ c2.pos '' Ioc (v₀ : ℝ) tc) (ratC i) N e c2.pos tc χ a2.pos r₂' :=
    ahead_congr hNv A₁ walls (φ := σg) (φ' := σg.symm) (ψ := σw.symm) (tendsto_left σg σgs)
      (by filter_upwards [self_mem_nhdsWithin] with t ht using past t (le_of_lt ht))
      (tendsto_left σg.symm σgsi)
      (by filter_upwards [self_mem_nhdsWithin] with t ht using past' t (le_of_lt ht))
      (tendsto_right σw.symm (by rw [← σr, σw.symm_apply_apply]))
      (germ'.filter_mono nhdsWithin_le_nhds)
  have hm : MapsTo χ H (points W) := fun z hz => by
    have h := hbij.mapsTo hz
    have zD : χ z ∈ D := (connectedComponentIn_subset _ _ h).1
    have zE : χ z ∈ E := hC.cell_sub hu huE h
    refine δWs _ (hQa1 ▸ ball_subset_ball l3 (Dδ zD)) ?_
    rw [← (hG _).2]
    exact Eup _ zE
  have B₂' := banked_twin hNv lands.holo hbij.injOn hm hα hW R₁.banked
  obtain ⟨τ₂', -, R₂⟩ := ah₂ D hD DB₂ N hN i e χ α A₂ hα B₂'
  obtain ⟨cu, r₁, r₂⟩ := N28_2P1.same_curve hk hNv R₁ (landRead_twin hNv lands.holo hbij.injOn hm hα hW R₂)
  obtain ⟨ρ₁, ρ₁c, ρ₁m, ρ₁0, ρ₁1, ρ₁p⟩ := r₁.clock
  obtain ⟨ρ₂, ρ₂c, ρ₂m, ρ₂0, ρ₂1, ρ₂p⟩ := r₂.clock
  refine ride_beyond (g := fun l => χ (value (cu.run l))) σ hσ (le_refl sc) ?_ r₁.lt r₂.lt ρ₁c ρ₁m ρ₁0 ρ₁1
    ρ₁p ρ₂c ρ₂m ρ₂0 ρ₂1 ρ₂p r₁.lt (M₂.inj.2.mono Ioo_subset_Icc_self) M₂.ht.1 M₂.ht.2
  rw [← σgv sc le_rfl, σgs]

end IGBlueprint.Lib.N34_4

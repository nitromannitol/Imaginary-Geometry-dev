import IGBlueprint.Lib.N34_4LensFacts
import IGBlueprint.Lib.N34_3_LensShift
import IGBlueprint.Lib.N29_7Branches
import IGBlueprint.Lib.N34_4TwinSecants

/-! Every component of the gap between the two walls of a cell carries a lens which is based on the
walls, calibrated and scaled. The two walls may touch, so the ends of the lens can be finite
points. Calibration rests on the fact that two lines of which one does not cross the other have the
same lifted secant angle between two common points. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric Bornology
open IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5
open scoped Real

namespace IGBlueprint.Lib.N34_4

open IGBlueprint

lemma argOf_scale {x r : ℝ} {z : ℂ} (hr : 0 < r) (h : ArgOf x z) : ArgOf x ((r : ℂ) * z) := by
  refine ⟨mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') h.1, ?_⟩
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
  push_cast
  rw [mul_assoc, ← h.2]

lemma argOf_quot {x y : ℝ} {z w : ℂ} (hz : ArgOf x z) (hw : ArgOf y w) :
    ArgOf (x - y) (z / w) := by
  have hsub : cis (x - y) = cis x / cis y := by
    simp only [cis]
    push_cast
    rw [sub_mul, Complex.exp_sub]
  refine ⟨div_ne_zero hz.1 hw.1, ?_⟩
  conv_lhs => rw [hz.2, hw.2]
  rw [norm_div, hsub]
  push_cast
  ring

/-- Times on an injective path converge when the points converge and the times stay bounded. -/
lemma tendsto_of_line {α : Type*} {l : Filter α} {p : ℝ → ℂ} (hp : Continuous p)
    (hinj : Function.Injective p) {g : α → ℝ} {lo hi t : ℝ} (hg : ∀ᶠ y in l, g y ∈ Icc lo hi)
    (ht : Tendsto (fun y => p (g y)) l (𝓝 (p t))) : Tendsto g l (𝓝 t) := by
  rw [tendsto_iff_ultrafilter]
  intro U hU
  have hm : ↑(U.map g) ≤ 𝓟 (Icc lo hi) := le_principal_iff.2 (hU hg)
  obtain ⟨x, -, hx⟩ := isCompact_Icc.ultrafilter_le_nhds (U.map g) hm
  have h1 : Tendsto g U (𝓝 x) := hx
  have h2 : p x = p t := tendsto_nhds_unique ((hp.tendsto x).comp h1) (ht.mono_left hU)
  exact hinj h2 ▸ h1

/-- A lens based on two walls with compact room can be calibrated and scaled. -/
theorem exists_calibrated (a c : Passage) (ha : a.line) (hc : c.line) (htw : TwoWalls a c)
    (haA : a.arg = logSecants univ a.pos) (hcA : c.arg = logSecants univ c.pos)
    (l : Lens) (hl : l.incident a c) (hK : IsCompact (closure (points l.dom))) :
    ∃ l' : Lens, l'.incident a c ∧ l'.calibrated a c ∧ l'.scaled ∧ points l'.dom = points l.dom := by
  have hinc := hl
  have hv := hinc.1
  obtain ⟨⟨-, -, hcont, hbij, hpair⟩, -, hpa, hpc, hwa, hwc⟩ := hl
  have hPa := properLine_of_line ha
  have hPc := properLine_of_line hc
  have hpacked : Continuous packed := by
    rw [show packed = fun w => pt (dia w) from funext packed_eq]
    exact OnePoint.continuous_coe.comp continuous_dia
  have hpt : Continuous pt := OnePoint.continuous_coe
  have hroom : closure l.room ⊆ packed '' closure (points l.dom) :=
    closure_minimal (image_mono subset_closure) (hK.image hpacked).isClosed
  have eH : H = {z : ℂ | 0 < z.im} := rfl
  have hclH : closure H = {z : ℂ | 0 ≤ z.im} := by rw [eH, Complex.closure_setOf_lt_im]
  have hH : ∀ y ∈ closure H, pt y ∈ closure half := fun y hy =>
    image_closure_subset_closure_image hpt (mem_image_of_mem pt hy)
  have hreal : ∀ x : ℝ, (x : ℂ) ∈ closure H := fun x => by
    rw [hclH]
    simp
  have hchart : ∀ x ∈ closure half, ∃ w ∈ closure (points l.dom), l.chart x = packed w := by
    intro x hx
    obtain ⟨w, hw, h⟩ := hroom (hbij.mapsTo hx)
    exact ⟨w, hw, h.symm⟩
  have hform : ∀ y ∈ closure H, l.chart (pt y) = pt (dia (l.liftMap y)) := by
    intro y hy
    obtain ⟨w, -, h⟩ := hchart _ (hH y hy)
    have e : l.liftMap y = w := by
      show unpack (l.chart (pt y)) = w
      rw [h, unpack_packed]
    rw [h, e, packed_eq]
  have hdia : ContinuousOn (fun y => dia (l.liftMap y)) (closure H) := by
    rw [OnePoint.isOpenEmbedding_coe.isInducing.continuousOn_iff]
    exact (hcont.comp hpt.continuousOn hH).congr fun y hy => (hform y hy).symm
  have hf : ContinuousOn l.liftMap (closure H) :=
    (continuousOn_diaInv.comp hdia fun y _ => dia_mem _).congr fun y _ => (diaInv_dia _).symm
  have hpole : pole ∈ closure half := N34_3.pole_mem_closure_half
  obtain ⟨w₂, -, hw₂⟩ := hchart pole hpole
  have hfinf : Tendsto l.liftMap (cocompact ℂ ⊓ 𝓟 (closure H)) (𝓝 w₂) := by
    have h1 : Tendsto pt (cocompact ℂ ⊓ 𝓟 (closure H)) (𝓝[closure half] pole) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_inf_principal.2 (Eventually.of_forall hH)⟩
      refine Tendsto.mono_left ?_ inf_le_left
      rw [← coclosedCompact_eq_cocompact]
      exact OnePoint.tendsto_coe_infty
    have h2 : Tendsto (fun y => l.chart (pt y)) (cocompact ℂ ⊓ 𝓟 (closure H))
        (𝓝 (pt (dia w₂))) := by
      rw [← packed_eq, ← hw₂]
      exact (hcont pole hpole).tendsto.comp h1
    have h3 : Tendsto (fun y => dia (l.liftMap y)) (cocompact ℂ ⊓ 𝓟 (closure H))
        (𝓝 (dia w₂)) := by
      refine OnePoint.isOpenEmbedding_coe.tendsto_nhds_iff.2 (h2.congr' ?_)
      exact eventually_inf_principal.2 (Eventually.of_forall fun y hy => hform y hy)
    have h4 := (continuousOn_diaInv.continuousAt
      (isOpen_diamond.mem_nhds (dia_mem w₂))).tendsto.comp h3
    rw [diaInv_dia] at h4
    exact h4.congr fun y => diaInv_dia _
  have hinjH : ∀ y ∈ closure H, ∀ y' ∈ closure H, l.liftMap y = l.liftMap y' → y = y' := by
    intro y hy y' hy' h
    have : l.chart (pt y) = l.chart (pt y') := by rw [hform y hy, hform y' hy', h]
    exact OnePoint.coe_injective (hbij.injOn (hH y hy) (hH y' hy') this)
  have hraymem : ∀ s : Side, bank l.chart s = (fun x : ℝ => l.chart (pt x)) '' s.ray := fun s => by
    show l.chart '' (realPt '' s.ray) = _
    rw [image_image]
    rfl
  have hRr : ∀ x : ℝ, x ∈ Side.right.ray ↔ 0 < x := fun x => by
    show 0 < Side.right.sign * x ↔ 0 < x
    rw [show Side.right.sign = 1 from rfl, one_mul]
  have hRl : ∀ x : ℝ, x ∈ Side.left.ray ↔ x < 0 := fun x => by
    show 0 < Side.left.sign * x ↔ x < 0
    rw [show Side.left.sign = -1 from rfl, neg_one_mul, neg_pos]
  -- the two walls between the ends
  have key : ∀ (p : Passage), ProperLine p.pos → ∀ s : Side,
      p.packedLine.precedes l.entry l.exit →
      (p.packedLine.between l.entry l.exit).openTrace = bank l.chart s →
      ∃ σ₁ σ₂ : ℝ, σ₁ < σ₂ ∧ p.pos σ₁ = l.liftMap 0 ∧ p.pos σ₂ = w₂ ∧
        ∀ x ∈ s.ray, ∃ t ∈ Ioo σ₁ σ₂, p.pos t = l.liftMap x := by
    intro p hp s hprec hbet
    have horder := hprec
    obtain ⟨hx, hy, -⟩ := hprec
    rw [trace_line p hp] at hx hy
    obtain ⟨_, ⟨s₁, hs₁, rfl⟩, e₁⟩ := hx
    obtain ⟨_, ⟨s₂, hs₂, rfl⟩, e₂⟩ := hy
    have h0 : l.chart (pt 0) = pt (dia (l.liftMap 0)) := hform 0 (by simpa using hreal 0)
    have d₁ : phi p.pos s₁ = dia (l.liftMap 0) := OnePoint.coe_injective (e₁.trans h0)
    have d₂ : phi p.pos s₂ = dia w₂ :=
      OnePoint.coe_injective (e₂.trans (hw₂.trans (packed_eq _)))
    have hs1' := mem_Ioo_of_diamond p.pos hs₁ (d₁ ▸ dia_mem _)
    have hs2' := mem_Ioo_of_diamond p.pos hs₂ (d₂ ▸ dia_mem _)
    have hle : s₁ ≤ s₂ := (precedes_line p hp hs₁ hs₂).1 (by rw [e₁, e₂]; exact horder)
    have hne : s₁ ≠ s₂ := by
      intro h
      subst h
      have h' : l.chart (pt 0) = l.chart pole := e₁.symm.trans e₂
      exact OnePoint.coe_ne_infty 0 (hbij.injOn N34_3.zero_mem_closure_half hpole h')
    have hlt : s₁ < s₂ := lt_of_le_of_ne hle hne
    refine ⟨logit s₁, logit s₂, logit_lt_logit hs1' hs2' hlt, ?_, ?_, ?_⟩
    · exact dia_injective ((phi_of_mem _ hs1').symm.trans d₁)
    · exact dia_injective ((phi_of_mem _ hs2').symm.trans d₂)
    intro x hx
    have hb : l.chart (pt x) ∈ (p.packedLine.between l.entry l.exit).openTrace := by
      rw [hbet, hraymem]
      exact ⟨x, hx, rfl⟩
    rw [← e₁, ← e₂, (between_line p hp hs₁ hs₂ hlt).2] at hb
    obtain ⟨_, ⟨r, hr, rfl⟩, e⟩ := hb
    have hr' : r ∈ Ioo (0 : ℝ) 1 := ⟨hs1'.1.trans hr.1, hr.2.trans hs2'.2⟩
    refine ⟨logit r, ⟨logit_lt_logit hs1' hr' hr.1, logit_lt_logit hr' hs2' hr.2⟩, ?_⟩
    apply dia_injective
    rw [← phi_of_mem _ hr']
    exact OnePoint.coe_injective (e.trans (hform x (hreal x)))
  obtain ⟨σ₁, σ₂, hσ, ha1, ha2, haR⟩ := key a hPa .right hpa hwa
  obtain ⟨τ₁, τ₂, hτ, hc1, hc2, hcL⟩ := key c hPc .left hpc hwc
  have hord : ∀ t u, a.pos t = c.pos u → σ₁ < t → τ₁ < u := by
    intro t u e ht
    have e1 : phi a.pos (logistic σ₁) = phi c.pos (logistic τ₁) := by
      rw [phi_logistic, phi_logistic, ha1, hc1]
    have e2 : phi a.pos (logistic t) = phi c.pos (logistic u) := by
      rw [phi_logistic, phi_logistic, e]
    have h := (order_ac2 htw (Ioo_subset_Icc_self (logistic_mem σ₁))
      (Ioo_subset_Icc_self (logistic_mem t)) (Ioo_subset_Icc_self (logistic_mem τ₁))
      (Ioo_subset_Icc_self (logistic_mem u)) e1 e2).1 (strictMono_logistic ht).le
    refine lt_of_le_of_ne (strictMono_logistic.le_iff_le.1 h) fun h' => ?_
    rw [← h', hc1, ← ha1] at e
    exact ht.ne' (hPa.inj e)
  have htwin := twin_secants hPa hPc hσ hτ (ha1.trans hc1.symm) (ha2.trans hc2.symm) hord
  -- times of the boundary points
  set σ : ℝ → ℝ := fun x => Function.invFun a.pos (l.liftMap x) with hσdef
  set τ : ℝ → ℝ := fun x => Function.invFun c.pos (l.liftMap x) with hτdef
  have hσx : ∀ x : ℝ, 0 < x → a.pos (σ x) = l.liftMap x ∧ σ x ∈ Ioo σ₁ σ₂ := by
    intro x hx
    obtain ⟨t, ht, e⟩ := haR x ((hRr x).2 hx)
    have : σ x = t := by
      simp only [hσdef]
      rw [← e]
      exact Function.leftInverse_invFun hPa.inj t
    rw [this]
    exact ⟨e, ht⟩
  have hτx : ∀ x : ℝ, x < 0 → c.pos (τ x) = l.liftMap x ∧ τ x ∈ Ioo τ₁ τ₂ := by
    intro x hx
    obtain ⟨t, ht, e⟩ := hcL x ((hRl x).2 hx)
    have : τ x = t := by
      simp only [hτdef]
      rw [← e]
      exact Function.leftInverse_invFun hPc.inj t
    rw [this]
    exact ⟨e, ht⟩
  have hfr : Continuous fun x : ℝ => l.liftMap x :=
    hf.comp_continuous Complex.continuous_ofReal hreal
  have hf0 : Tendsto (fun x : ℝ => l.liftMap x) (𝓝 0) (𝓝 (l.liftMap 0)) := by
    have := hfr.tendsto 0
    simpa using this
  have hco : ∀ F : Filter ℝ, F ≤ cocompact ℝ →
      Tendsto (fun x : ℝ => l.liftMap x) F (𝓝 w₂) := by
    intro F hF
    refine hfinf.comp (tendsto_inf.2 ⟨?_, tendsto_principal.2 (Eventually.of_forall hreal)⟩)
    exact (Complex.isometry_ofReal.isClosedEmbedding.tendsto_cocompact).mono_left hF
  have hσc : ContinuousOn σ (Ioi 0) := by
    intro x hx
    refine tendsto_of_line hPa.cont hPa.inj (lo := σ₁) (hi := σ₂) ?_ ?_
    · exact eventually_nhdsWithin_of_forall fun y hy => Ioo_subset_Icc_self (hσx y hy).2
    · rw [(hσx x hx).1]
      exact ((hfr.tendsto x).mono_left nhdsWithin_le_nhds).congr'
        (eventually_nhdsWithin_of_forall fun y hy => ((hσx y hy).1).symm)
  have hτc : ContinuousOn τ (Iio 0) := by
    intro x hx
    refine tendsto_of_line hPc.cont hPc.inj (lo := τ₁) (hi := τ₂) ?_ ?_
    · exact eventually_nhdsWithin_of_forall fun y hy => Ioo_subset_Icc_self (hτx y hy).2
    · rw [(hτx x hx).1]
      exact ((hfr.tendsto x).mono_left nhdsWithin_le_nhds).congr'
        (eventually_nhdsWithin_of_forall fun y hy => ((hτx y hy).1).symm)
  have hσ0 : Tendsto σ (𝓝[>] 0) (𝓝 σ₁) := by
    refine tendsto_of_line hPa.cont hPa.inj (lo := σ₁) (hi := σ₂) ?_ ?_
    · exact eventually_nhdsWithin_of_forall fun y hy => Ioo_subset_Icc_self (hσx y hy).2
    · rw [ha1]
      exact (hf0.mono_left nhdsWithin_le_nhds).congr'
        (eventually_nhdsWithin_of_forall fun y hy => ((hσx y hy).1).symm)
  have hτ0 : Tendsto τ (𝓝[<] 0) (𝓝 τ₁) := by
    refine tendsto_of_line hPc.cont hPc.inj (lo := τ₁) (hi := τ₂) ?_ ?_
    · exact eventually_nhdsWithin_of_forall fun y hy => Ioo_subset_Icc_self (hτx y hy).2
    · rw [hc1]
      exact (hf0.mono_left nhdsWithin_le_nhds).congr'
        (eventually_nhdsWithin_of_forall fun y hy => ((hτx y hy).1).symm)
  have hσinf : Tendsto σ atTop (𝓝 σ₂) := by
    refine tendsto_of_line hPa.cont hPa.inj (lo := σ₁) (hi := σ₂) ?_ ?_
    · exact (eventually_gt_atTop 0).mono fun y hy => Ioo_subset_Icc_self (hσx y hy).2
    · rw [ha2]
      exact (hco atTop atTop_le_cocompact).congr'
        ((eventually_gt_atTop 0).mono fun y hy => ((hσx y hy).1).symm)
  have hτinf : Tendsto τ atBot (𝓝 τ₂) := by
    refine tendsto_of_line hPc.cont hPc.inj (lo := τ₁) (hi := τ₂) ?_ ?_
    · exact (eventually_lt_atBot 0).mono fun y hy => Ioo_subset_Icc_self (hτx y hy).2
    · rw [hc2]
      exact (hco atBot atBot_le_cocompact).congr'
        ((eventually_lt_atBot 0).mono fun y hy => ((hτx y hy).1).symm)
  have hrinj : ∀ x y : ℝ, l.liftMap x = l.liftMap y → x = y := fun x y h =>
    Complex.ofReal_injective (hinjH _ (hreal x) _ (hreal y) h)
  have hσmono : StrictMonoOn σ (Ioi 0) := by
    have hg : Continuous fun u => σ (Real.exp u) := hσc.comp_continuous Real.continuous_exp
      Real.exp_pos
    have hgi : Function.Injective fun u => σ (Real.exp u) := by
      intro u v h
      apply Real.exp_injective
      apply hrinj
      rw [← (hσx _ (Real.exp_pos u)).1, ← (hσx _ (Real.exp_pos v)).1]
      exact congrArg a.pos h
    rcases hg.strictMono_of_inj hgi with hm | hm
    · intro x hx y hy hxy
      have := hm (Real.log_lt_log hx hxy)
      simpa only [Real.exp_log hx, Real.exp_log (show 0 < y from hy)] using this
    · exfalso
      have h1 : Tendsto (fun u => σ (Real.exp u)) atBot (𝓝 σ₁) := hσ0.comp
        (tendsto_nhdsWithin_iff.2 ⟨Real.tendsto_exp_atBot, Eventually.of_forall Real.exp_pos⟩)
      have h2 : σ (Real.exp 0) ≤ σ₁ :=
        ge_of_tendsto h1 ((eventually_le_atBot (0 : ℝ)).mono fun u hu => hm.antitone hu)
      exact absurd (hσx _ (Real.exp_pos 0)).2.1 (not_lt.2 h2)
  have hτanti : StrictAntiOn τ (Iio 0) := by
    have hneg : ∀ u, -Real.exp u < 0 := fun u => neg_neg_of_pos (Real.exp_pos u)
    have hg : Continuous fun u => τ (-Real.exp u) :=
      hτc.comp_continuous Real.continuous_exp.neg hneg
    have hgi : Function.Injective fun u => τ (-Real.exp u) := by
      intro u v h
      apply Real.exp_injective
      apply neg_injective
      apply hrinj
      rw [← (hτx _ (hneg u)).1, ← (hτx _ (hneg v)).1]
      exact congrArg c.pos h
    rcases hg.strictMono_of_inj hgi with hm | hm
    · intro x hx y hy hxy
      have hx' : 0 < -x := neg_pos.2 hx
      have hy' : 0 < -y := neg_pos.2 hy
      have := hm (Real.log_lt_log hy' (neg_lt_neg hxy))
      simpa only [Real.exp_log hx', Real.exp_log hy', neg_neg] using this
    · exfalso
      have h1 : Tendsto (fun u => τ (-Real.exp u)) atBot (𝓝 τ₁) := by
        refine hτ0.comp (tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall hneg⟩)
        simpa using Real.tendsto_exp_atBot.neg
      have h2 : τ (-Real.exp 0) ≤ τ₁ :=
        ge_of_tendsto h1 ((eventually_le_atBot (0 : ℝ)).mono fun u hu => hm.antitone hu)
      exact absurd (hτx _ (hneg 0)).2.1 (not_lt.2 h2)
  -- the turn on distinct pairs
  set T : Set ℂ := closure H \ {0} with hTdef
  obtain ⟨hturnc, hturn⟩ := hpair
  have hrT : ∀ x : ℝ, x ≠ 0 → (x : ℂ) ∈ T := fun x hx =>
    ⟨hreal x, by simpa using hx⟩
  have hturnR : ∀ x y : ℝ, x ≠ 0 → y ≠ 0 → x ≠ y →
      ArgOf (l.turn x y) ((l.liftMap y - l.liftMap x) / ((y : ℂ) - x)) := fun x y hx hy h =>
    (hturn _ (hrT x hx) _ (hrT y hy) (fun e => h (Complex.ofReal_injective e))).1
  have hturncont : ∀ (g : ℝ → ℂ × ℂ) (S : Set ℝ), Continuous g →
      (∀ x ∈ S, (g x).1 ∈ T ∧ (g x).2 ∈ T ∧ (g x).1 ≠ (g x).2) →
      ContinuousOn (fun x => l.turn (g x).1 (g x).2) S := fun g S hg hS =>
    hturnc.comp hg.continuousOn hS
  have hAcont := (logSecants_spec hPa).1.1
  have hAarg := (logSecants_spec hPa).1.2
  have hCcont := (logSecants_spec hPc).1.1
  have hCarg := (logSecants_spec hPc).1.2
  have hmem : ∀ s t : ℝ, s < t → (s, t) ∈ secantDomain univ := fun s t h =>
    ⟨mem_univ _, mem_univ _, h⟩
  -- the constant on the right
  set φ : ℝ × ℝ → ℝ := fun q =>
    logSecants univ a.pos (σ q.1) (σ (q.1 + q.2)) - l.turn q.1 ((q.1 + q.2 : ℝ) : ℂ) with hφ
  set Q : Set (ℝ × ℝ) := Ioi 0 ×ˢ Ioi 0 with hQ
  have hφlat : ∀ q ∈ Q, ∃ n : ℤ, φ q = n * (2 * π) := by
    rintro ⟨x, δ⟩ ⟨hx, hδ⟩
    have hx0 : 0 < x := hx
    have hδ0 : 0 < δ := hδ
    have hy0 : 0 < x + δ := add_pos hx0 hδ0
    have hxy : x < x + δ := by linarith
    have h1 := hAarg (σ x, σ (x + δ)) (hmem _ _ (hσmono hx0 hy0 hxy))
    simp only at h1
    rw [(hσx _ hx0).1, (hσx _ hy0).1] at h1
    have h2 := argOf_scale (r := x + δ - x) (by linarith)
      (hturnR x (x + δ) hx0.ne' hy0.ne' hxy.ne)
    have hnz : (((x + δ : ℝ) : ℂ) - (x : ℂ)) ≠ 0 :=
      sub_ne_zero.2 fun e => hxy.ne' (Complex.ofReal_injective e)
    rw [show (((x + δ - x : ℝ)) : ℂ) = ((x + δ : ℝ) : ℂ) - (x : ℂ) from Complex.ofReal_sub _ _,
      mul_div_cancel₀ _ hnz] at h2
    exact argOf_lattice h1 h2
  have hφc : ContinuousOn φ Q := by
    have hadd : Continuous fun q : ℝ × ℝ => q.1 + q.2 := continuous_fst.add continuous_snd
    have hmaps : MapsTo (fun q : ℝ × ℝ => q.1 + q.2) Q (Ioi 0) := fun q hq =>
      add_pos (show 0 < q.1 from hq.1) (show 0 < q.2 from hq.2)
    have h1 : ContinuousOn (fun q : ℝ × ℝ => σ q.1) Q :=
      hσc.comp continuous_fst.continuousOn fun q hq => hq.1
    have h2 : ContinuousOn (fun q : ℝ × ℝ => σ (q.1 + q.2)) Q := hσc.comp hadd.continuousOn hmaps
    refine ContinuousOn.sub (hAcont.comp (h1.prodMk h2) fun q hq => hmem _ _
      (hσmono hq.1 (hmaps hq) (by linarith [show 0 < q.2 from hq.2]))) ?_
    refine hturnc.comp (Continuous.continuousOn ((Complex.continuous_ofReal.comp
      continuous_fst).prodMk (Complex.continuous_ofReal.comp hadd))) fun q hq => ?_
    have hx0 : 0 < q.1 := hq.1
    have hy0 : 0 < q.1 + q.2 := hmaps hq
    refine ⟨hrT _ hx0.ne', hrT _ hy0.ne', fun e => ?_⟩
    have := Complex.ofReal_injective e
    linarith [show 0 < q.2 from hq.2]
  have hQc : IsPreconnected Q := isPreconnected_Ioi.prod isPreconnected_Ioi
  set d : ℝ := φ (1, 1) with hd
  have h11 : ((1 : ℝ), (1 : ℝ)) ∈ Q := ⟨mem_Ioi.2 one_pos, mem_Ioi.2 one_pos⟩
  have hRc : ∀ q ∈ Q, φ q = d := fun q hq => const_of_lattice hQc hφc hφlat hq h11
  -- the constant on the left
  set ψ : ℝ × ℝ → ℝ := fun q =>
    logSecants univ c.pos (τ q.1) (τ (q.1 + q.2)) - l.turn q.1 ((q.1 + q.2 : ℝ) : ℂ) - π with hψ
  set Q' : Set (ℝ × ℝ) := Iio 0 ×ˢ Iio 0 with hQ'
  have hψlat : ∀ q ∈ Q', ∃ n : ℤ, ψ q = n * (2 * π) := by
    rintro ⟨x, δ⟩ ⟨hx, hδ⟩
    have hx0 : x < 0 := hx
    have hδ0 : δ < 0 := hδ
    have hy0 : x + δ < 0 := add_neg hx0 hδ0
    have hyx : x + δ < x := by linarith
    have h1 := hCarg (τ x, τ (x + δ)) (hmem _ _ (hτanti hy0 hx0 hyx))
    simp only at h1
    rw [(hτx _ hx0).1, (hτx _ hy0).1] at h1
    have h2 := argOf_scale (r := x - (x + δ)) (by linarith)
      (hturnR x (x + δ) hx0.ne hy0.ne hyx.ne')
    have hnz : (((x + δ : ℝ) : ℂ) - (x : ℂ)) ≠ 0 :=
      sub_ne_zero.2 fun e => hyx.ne (Complex.ofReal_injective e)
    have e : (((x - (x + δ) : ℝ)) : ℂ) *
        ((l.liftMap ((x + δ : ℝ) : ℂ) - l.liftMap x) / (((x + δ : ℝ) : ℂ) - x)) =
        -(l.liftMap ((x + δ : ℝ) : ℂ) - l.liftMap x) := by
      rw [show (((x - (x + δ) : ℝ)) : ℂ) = -(((x + δ : ℝ) : ℂ) - (x : ℂ)) by push_cast; ring,
        neg_mul, mul_div_cancel₀ _ hnz]
    rw [e] at h2
    have h3 := argOf_rot (θ := π) h2
    have hcis : cis π = -1 := Complex.exp_pi_mul_I
    rw [hcis, neg_one_mul, neg_neg] at h3
    obtain ⟨n, hn⟩ := argOf_lattice h1 h3
    refine ⟨n, ?_⟩
    simp only [hψ]
    linarith
  have hψc : ContinuousOn ψ Q' := by
    have hadd : Continuous fun q : ℝ × ℝ => q.1 + q.2 := continuous_fst.add continuous_snd
    have hmaps : MapsTo (fun q : ℝ × ℝ => q.1 + q.2) Q' (Iio 0) := fun q hq =>
      add_neg (show q.1 < 0 from hq.1) (show q.2 < 0 from hq.2)
    have h1 : ContinuousOn (fun q : ℝ × ℝ => τ q.1) Q' :=
      hτc.comp continuous_fst.continuousOn fun q hq => hq.1
    have h2 : ContinuousOn (fun q : ℝ × ℝ => τ (q.1 + q.2)) Q' := hτc.comp hadd.continuousOn hmaps
    refine ContinuousOn.sub (ContinuousOn.sub (hCcont.comp (h1.prodMk h2) fun q hq => hmem _ _
      (hτanti (hmaps hq) hq.1 (by linarith [show q.2 < 0 from hq.2]))) ?_) continuousOn_const
    refine hturnc.comp (Continuous.continuousOn ((Complex.continuous_ofReal.comp
      continuous_fst).prodMk (Complex.continuous_ofReal.comp hadd))) fun q hq => ?_
    have hx0 : q.1 < 0 := hq.1
    have hy0 : q.1 + q.2 < 0 := hmaps hq
    refine ⟨hrT _ hx0.ne, hrT _ hy0.ne, fun e => ?_⟩
    have := Complex.ofReal_injective e
    linarith [show q.2 < 0 from hq.2]
  have hQ'c : IsPreconnected Q' := isPreconnected_Iio.prod isPreconnected_Iio
  set d' : ℝ := ψ (-1, -1) with hd'
  have h11' : ((-1 : ℝ), (-1 : ℝ)) ∈ Q' :=
    ⟨mem_Iio.2 (by norm_num), mem_Iio.2 (by norm_num)⟩
  have hLc : ∀ q ∈ Q', ψ q = d' := fun q hq => const_of_lattice hQ'c hψc hψlat hq h11'
  obtain ⟨n, hn⟩ : ∃ n : ℤ, d = n * (2 * π) := hφlat _ h11
  obtain ⟨n', hn'⟩ : ∃ n : ℤ, d' = n * (2 * π) := hψlat _ h11'
  -- the two constants agree
  have hdd : d = d' := by
    have hcis : ∀ θ : ℝ, cis θ = (Real.cos θ : ℂ) + Real.sin θ * Complex.I := fun θ => by
      rw [cis, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    have hrot : ∀ r θ : ℝ, 0 < r → θ ∈ Icc 0 π →
        (r : ℂ) * cis θ ∈ closure H ∧ (r : ℂ) * cis θ ≠ 0 ∧ ‖(r : ℂ) * cis θ‖ = r := by
      intro r θ hr hθ
      have hc1 : ‖cis θ‖ = 1 := by simp [cis, Complex.norm_exp_ofReal_mul_I]
      refine ⟨?_, mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (Complex.exp_ne_zero _), ?_⟩
      · rw [hclH]
        show 0 ≤ ((r : ℂ) * cis θ).im
        have : ((r : ℂ) * cis θ).im = r * Real.sin θ := by
          rw [Complex.im_ofReal_mul, hcis, Complex.add_im, Complex.ofReal_im,
            Complex.im_ofReal_mul, Complex.I_im, zero_add, mul_one]
        rw [this]
        exact mul_nonneg hr.le (Real.sin_nonneg_of_mem_Icc hθ)
      · rw [norm_mul, hc1, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le]
    set F : Filter (ℝ × ℝ) := (𝓝[>] (0 : ℝ)) ×ˢ (atTop : Filter ℝ) with hF
    have hposF : ∀ᶠ p in F, 0 < p.1 ∧ p.1 < p.2 := by
      have h1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
      exact (h1.prod_mk (eventually_gt_atTop (1 : ℝ))).mono fun p hp =>
        ⟨hp.1.1, hp.1.2.trans hp.2⟩
    have hdiff : ∀ᶠ p in F, |logSecants univ a.pos (σ p.1) (σ p.2) -
        logSecants univ c.pos (τ (-p.1)) (τ (-p.2))| < π := by
      have hopen : ∀ s t : ℝ, s < t → secantDomain univ ∈ 𝓝 (s, t) := fun s t h =>
        mem_of_superset ((isOpen_lt continuous_fst continuous_snd).mem_nhds
          (show (s, t).1 < (s, t).2 from h)) fun p hp => hmem _ _ hp
      have hn0 : Tendsto (fun r : ℝ => -r) (𝓝[>] 0) (𝓝[<] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun r hr =>
          neg_neg_of_pos (show (0 : ℝ) < r from hr)⟩
        have : Tendsto (fun r : ℝ => -r) (𝓝 0) (𝓝 0) := by
          simpa using (continuous_neg.tendsto (0 : ℝ))
        exact this.mono_left nhdsWithin_le_nhds
      have h1 : Tendsto (fun p : ℝ × ℝ => logSecants univ a.pos (σ p.1) (σ p.2)) F
          (𝓝 (logSecants univ a.pos σ₁ σ₂)) :=
        (hAcont.continuousAt (hopen _ _ hσ)).tendsto.comp
          ((hσ0.comp tendsto_fst).prodMk_nhds (hσinf.comp tendsto_snd))
      have h2 : Tendsto (fun p : ℝ × ℝ => logSecants univ c.pos (τ (-p.1)) (τ (-p.2))) F
          (𝓝 (logSecants univ c.pos τ₁ τ₂)) :=
        (hCcont.continuousAt (hopen _ _ hτ)).tendsto.comp
          (((hτ0.comp hn0).comp tendsto_fst).prodMk_nhds
            ((hτinf.comp tendsto_neg_atTop_atBot).comp tendsto_snd))
      have h3 := (h1.sub h2).abs
      rw [htwin, sub_self, abs_zero] at h3
      exact h3.eventually (gt_mem_nhds Real.pi_pos)
    have hne12 : w₂ - l.liftMap 0 ≠ 0 := by
      rw [sub_ne_zero, ← ha1, ← ha2]
      exact fun e => hσ.ne' (hPa.inj e)
    have hunif : ∀ᶠ p in F, ∀ θ ∈ Icc (0 : ℝ) π,
        0 < ((l.liftMap ((p.2 : ℂ) * cis θ) - l.liftMap ((p.1 : ℂ) * cis θ)) /
          (w₂ - l.liftMap 0)).re := by
      rw [← eventually_prod_principal_iff (p := fun q : (ℝ × ℝ) × ℝ =>
        0 < ((l.liftMap ((q.1.2 : ℂ) * cis q.2) - l.liftMap ((q.1.1 : ℂ) * cis q.2)) /
          (w₂ - l.liftMap 0)).re)]
      set G := F ×ˢ 𝓟 (Icc (0 : ℝ) π) with hG
      have hgood : ∀ᶠ q in G, (0 < q.1.1 ∧ q.1.1 < q.1.2) ∧ q.2 ∈ Icc (0 : ℝ) π :=
        (hposF.prod_inl _).and ((eventually_principal.2 fun θ h => h).prod_inr _)
      have hr0 : Tendsto (fun q : (ℝ × ℝ) × ℝ => q.1.1) G (𝓝 0) :=
        (tendsto_fst.comp (tendsto_fst (f := F))).mono_right nhdsWithin_le_nhds
      have hRinf : Tendsto (fun q : (ℝ × ℝ) × ℝ => q.1.2) G atTop :=
        tendsto_snd.comp (tendsto_fst (f := F))
      have hz : Tendsto (fun q : (ℝ × ℝ) × ℝ => (q.1.1 : ℂ) * cis q.2) G (𝓝[closure H] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, hgood.mono fun q hq => (hrot _ _ hq.1.1 hq.2).1⟩
        rw [tendsto_zero_iff_norm_tendsto_zero]
        exact hr0.congr' (hgood.mono fun q hq => (hrot _ _ hq.1.1 hq.2).2.2.symm)
      have hw : Tendsto (fun q : (ℝ × ℝ) × ℝ => (q.1.2 : ℂ) * cis q.2) G
          (cocompact ℂ ⊓ 𝓟 (closure H)) := by
        refine tendsto_inf.2 ⟨?_, tendsto_principal.2 (hgood.mono fun q hq =>
          (hrot _ _ (hq.1.1.trans hq.1.2) hq.2).1)⟩
        rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
        exact hRinf.congr' (hgood.mono fun q hq =>
          (hrot _ _ (hq.1.1.trans hq.1.2) hq.2).2.2.symm)
      have h0H : (0 : ℂ) ∈ closure H := by simpa using hreal 0
      have h1 := (hf 0 h0H).tendsto.comp hz
      have h2 := hfinf.comp hw
      have h3 := (h2.sub h1).div_const (w₂ - l.liftMap 0)
      rw [div_self hne12] at h3
      have h4 := (Complex.continuous_re.tendsto (1 : ℂ)).comp h3
      exact h4.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < (1 : ℂ).re))
    have : F.NeBot := by
      rw [hF]
      infer_instance
    obtain ⟨p, ⟨hp, hpd⟩, hpu⟩ := ((hposF.and hdiff).and hunif).exists
    obtain ⟨r, R⟩ := p
    obtain ⟨hr, hrR⟩ := hp
    simp only at hr hrR hpd hpu
    have hR0 : 0 < R := hr.trans hrR
    set z : ℝ → ℂ := fun θ => (r : ℂ) * cis θ with hzdef
    set w : ℝ → ℂ := fun θ => (R : ℂ) * cis θ with hwdef
    have hcisc : Continuous cis :=
      Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
    have hzw : ∀ θ ∈ Icc (0 : ℝ) π, z θ ∈ T ∧ w θ ∈ T ∧ z θ ≠ w θ := by
      intro θ hθ
      obtain ⟨h1, h2, h3⟩ := hrot r θ hr hθ
      obtain ⟨h4, h5, h6⟩ := hrot R θ hR0 hθ
      refine ⟨⟨h1, h2⟩, ⟨h4, h5⟩, fun e => hrR.ne ?_⟩
      rw [← h3, ← h6]
      exact congrArg _ e
    set h : ℝ → ℝ := fun θ => l.turn (z θ) (w θ) + θ with hh
    have hha : ∀ θ ∈ Icc (0 : ℝ) π, ArgOf (h θ) (l.liftMap (w θ) - l.liftMap (z θ)) := by
      intro θ hθ
      obtain ⟨h1, h2, h3⟩ := hzw θ hθ
      have h4 := argOf_rot (θ := θ) (argOf_scale (r := R - r) (sub_pos.2 hrR)
        (hturn _ h1 _ h2 h3).1)
      have hnz : w θ - z θ ≠ 0 := sub_ne_zero.2 h3.symm
      have e : cis θ * (((R - r : ℝ) : ℂ) *
          ((l.liftMap (w θ) - l.liftMap (z θ)) / (w θ - z θ))) =
          l.liftMap (w θ) - l.liftMap (z θ) := by
        rw [← mul_assoc, show cis θ * (((R - r : ℝ) : ℂ)) = w θ - z θ by
          simp only [hwdef, hzdef]; push_cast; ring, mul_div_cancel₀ _ hnz]
      rw [e] at h4
      exact h4
    have hhc : ContinuousOn h (Icc 0 π) := by
      refine ContinuousOn.add ?_ continuousOn_id
      exact hturncont (fun θ => (z θ, w θ)) _
        ((continuous_const.mul hcisc).prodMk (continuous_const.mul hcisc)) hzw
    set α := (w₂ - l.liftMap 0).arg with hα
    have hαa : ArgOf α (w₂ - l.liftMap 0) :=
      ⟨hne12, (Complex.norm_mul_exp_arg_mul_I _).symm⟩
    set e : ℝ → ℂ := fun θ => (l.liftMap (w θ) - l.liftMap (z θ)) / (w₂ - l.liftMap 0) with he
    have hepos : ∀ θ ∈ Icc (0 : ℝ) π, 0 < (e θ).re := fun θ hθ => hpu θ hθ
    have hec : ContinuousOn e (Icc 0 π) := by
      refine ContinuousOn.div_const (ContinuousOn.sub ?_ ?_) _
      · exact hf.comp (continuous_const.mul hcisc).continuousOn fun θ hθ => (hzw θ hθ).2.1.1
      · exact hf.comp (continuous_const.mul hcisc).continuousOn fun θ hθ => (hzw θ hθ).1.1
    set m : ℝ → ℝ := fun θ => h θ - α - (e θ).arg with hm
    have hmc : ContinuousOn m (Icc 0 π) :=
      (hhc.sub continuousOn_const).sub
        (Complex.continuousOn_arg.comp hec fun θ hθ => Or.inl (hepos θ hθ))
    have hmlat : ∀ θ ∈ Icc (0 : ℝ) π, ∃ n : ℤ, m θ = n * (2 * π) := by
      intro θ hθ
      have h1 := argOf_quot (hha θ hθ) hαa
      exact argOf_lattice h1 ⟨h1.1, (Complex.norm_mul_exp_arg_mul_I _).symm⟩
    have h0π : (0 : ℝ) ∈ Icc (0 : ℝ) π := ⟨le_rfl, Real.pi_pos.le⟩
    have hππ : π ∈ Icc (0 : ℝ) π := ⟨Real.pi_pos.le, le_rfl⟩
    have hmm := const_of_lattice isPreconnected_Icc hmc hmlat h0π hππ
    have harg : ∀ θ ∈ Icc (0 : ℝ) π, |(e θ).arg| < π / 2 := fun θ hθ =>
      Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (hepos θ hθ))
    have hhd : |h π - h 0| < π := by
      have e1 : h π - h 0 = (e π).arg - (e 0).arg := by
        simp only [hm] at hmm
        linarith
      have a0 := abs_lt.1 (harg 0 h0π)
      have aπ := abs_lt.1 (harg π hππ)
      rw [e1, abs_lt]
      exact ⟨by linarith [a0.2, aπ.1], by linarith [a0.1, aπ.2]⟩
    have hc0 : cis 0 = 1 := by simp [cis]
    have hcπ : cis π = -1 := Complex.exp_pi_mul_I
    have h0 : h 0 = l.turn (r : ℂ) (R : ℂ) := by
      simp only [hh, hzdef, hwdef, hc0, mul_one, add_zero]
    have hπ' : h π = l.turn ((-r : ℝ) : ℂ) ((-R : ℝ) : ℂ) + π := by
      simp only [hh, hzdef, hwdef, hcπ, mul_neg, mul_one, Complex.ofReal_neg]
    have hR1 := hRc (r, R - r) ⟨hr, mem_Ioi.2 (sub_pos.2 hrR)⟩
    have hL1 := hLc (-r, -(R - r)) ⟨mem_Iio.2 (neg_neg_of_pos hr),
      mem_Iio.2 (neg_neg_of_pos (sub_pos.2 hrR))⟩
    simp only [hφ, add_sub_cancel] at hR1
    simp only [hψ, show -r + -(R - r) = -R by ring] at hL1
    have hsum : |d - d'| < 2 * π := by
      have : d - d' = (logSecants univ a.pos (σ r) (σ R) -
          logSecants univ c.pos (τ (-r)) (τ (-R))) + (h π - h 0) := by
        rw [← hR1, ← hL1, h0, hπ']
        ring
      rw [this]
      exact (abs_add_le _ _).trans_lt (by linarith)
    have hint : d - d' = ((n - n' : ℤ) : ℝ) * (2 * π) := by
      rw [hn, hn']
      push_cast
      ring
    rw [hint, abs_mul, abs_of_pos Real.two_pi_pos] at hsum
    have h1 : |((n - n' : ℤ) : ℝ)| < 1 := by
      by_contra hc1
      exact absurd hsum (not_lt.2 (le_mul_of_one_le_left Real.two_pi_pos.le (not_lt.1 hc1)))
    have h2 : |n - n'| < 1 := by exact_mod_cast h1
    have h3 : n = n' := by
      have := Int.abs_lt_one_iff.1 h2
      omega
    rw [hn, hn', h3]
  obtain ⟨κ, hκ, hs⟩ := N29_7.exists_scale hv
  have hmap : ∀ u : ℝ, (N29_7.rescaled l κ d).liftMap u = l.liftMap ((κ * u : ℝ) : ℂ) := by
    intro u
    show unpack (l.chart (N29_7.dilate κ (pt (u : ℂ)))) = unpack (l.chart (pt ((κ * u : ℝ) : ℂ)))
    rw [Complex.ofReal_mul]
    rfl
  refine ⟨N29_7.rescaled l κ d, N29_7.incident_rescaled hinc hκ n hn, ⟨?_, ?_⟩, hs d, rfl⟩
  · intro s _ t _ hst x hx y hy hxs hyt
    have hx0 : 0 < κ * x := mul_pos hκ ((hRr x).1 hx)
    have hy0 : 0 < κ * y := mul_pos hκ ((hRr y).1 hy)
    rw [hmap] at hxs hyt
    have es : σ (κ * x) = s := hPa.inj ((hσx _ hx0).1.trans hxs)
    have et : σ (κ * y) = t := hPa.inj ((hσx _ hy0).1.trans hyt)
    have hxy : κ * x < κ * y := by
      by_contra hcon
      have := hσmono.monotoneOn hy0 hx0 (not_lt.1 hcon)
      rw [es, et] at this
      exact absurd hst (not_lt.2 this)
    have h1 := hRc (κ * x, κ * y - κ * x) ⟨hx0, mem_Ioi.2 (sub_pos.2 hxy)⟩
    simp only [hφ, add_sub_cancel] at h1
    rw [es, et] at h1
    show a.arg s t = l.turn ((κ : ℂ) * x) ((κ : ℂ) * y) + d + Side.right.select π 0
    rw [haA, show Side.right.select π 0 = 0 from rfl, add_zero, ← Complex.ofReal_mul,
      ← Complex.ofReal_mul]
    linarith
  · intro s _ t _ hst x hx y hy hxs hyt
    have hx0 : κ * x < 0 := mul_neg_of_pos_of_neg hκ ((hRl x).1 hx)
    have hy0 : κ * y < 0 := mul_neg_of_pos_of_neg hκ ((hRl y).1 hy)
    rw [hmap] at hxs hyt
    have es : τ (κ * x) = s := hPc.inj ((hτx _ hx0).1.trans hxs)
    have et : τ (κ * y) = t := hPc.inj ((hτx _ hy0).1.trans hyt)
    have hyx : κ * y < κ * x := by
      by_contra hcon
      have := hτanti.antitoneOn hx0 hy0 (not_lt.1 hcon)
      rw [es, et] at this
      exact absurd hst (not_lt.2 this)
    have h1 := hLc (κ * x, κ * y - κ * x) ⟨hx0, mem_Iio.2 (sub_neg.2 hyx)⟩
    simp only [hψ, add_sub_cancel] at h1
    rw [es, et, ← hdd] at h1
    show c.arg s t = l.turn ((κ : ℂ) * x) ((κ : ℂ) * y) + d + Side.left.select π 0
    rw [hcA, show Side.left.select π 0 = π from rfl, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    linarith

/-- Every component of the gap between the two walls of a cell carries a calibrated, scaled lens
based on the walls. -/
theorem lens_exists (k : ℝ) (d : Walls) (e : Side) (z : ℂ) (hw : CellLines k d e)
    (hc : CofinalBanks k d e) (W : Set ℂ)
    (hW : IsComp ((incidentPair k d e).1.gapRegion (incidentPair k d e).2) W) :
    ∃ l : Lens, l.atWalls k d e ∧ l.scaled ∧ points l.dom = W := by
  have htw : TwoWalls (incidentPair k d e).1 (incidentPair k d e).2 := ⟨hw.1, hw.2.1, hw.2.2.1⟩
  obtain ⟨u₁, u₂, v₁, v₂, ex, hU⟩ := exc_of_isComp2 htw hW
  obtain ⟨l, hl, hpts, -, -⟩ := uniformize2 htw (cell_isCell2 ex htw)
  rw [← hU] at hpts
  have hK : IsCompact (closure (points l.dom)) := by
    refine gap_comp_compact htw hc ?_
    rw [hpts]
    exact hW
  have haA : (incidentPair k d e).1.arg = logSecants univ (incidentPair k d e).1.pos := by
    have h1 : (incidentPair k d e).1.arg =
        logSecants (incidentPair k d e).1.I (incidentPair k d e).1.pos := by cases e <;> rfl
    rwa [hw.1.1] at h1
  have hcA : (incidentPair k d e).2.arg = logSecants univ (incidentPair k d e).2.pos := by
    have h1 : (incidentPair k d e).2.arg =
        logSecants (incidentPair k d e).2.I (incidentPair k d e).2.pos := by cases e <;> rfl
    rwa [hw.2.1.1] at h1
  obtain ⟨l', hl', hcal, hsc, hpts'⟩ := exists_calibrated _ _ hw.1 hw.2.1 htw haA hcA l hl hK
  exact ⟨l', ⟨hl', hcal⟩, hsc, hpts'.trans hpts⟩

end IGBlueprint.Lib.N34_4

import IGBlueprint.Lib.N29_7Branches
import IGBlueprint.Lib.N34_4LensExists
import IGBlueprint.Lib.N34_3_LensShift

/-! A lens based on two disjoint whole lines can be calibrated and scaled. The two walls then run
from one end of the diamond to the other, the boundary values of the chart leave every bounded set
at both ends, and no hypothesis on the relative position of the lines is needed. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric Bornology
open IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5
open scoped Real

namespace IGBlueprint.Lib.N34_4

open IGBlueprint

lemma line_right {a : ℝ → ℂ} (ha : ProperLine a) (t₀ : ℝ) : ∃ M : ℝ, ∀ t ≥ t₀, M < (a t).re := by
  obtain ⟨T, hT⟩ := eventually_atTop.1 (ha.hi.eventually (eventually_ge_atTop (0 : ℝ)))
  obtain ⟨v, -, hv⟩ := (isCompact_Icc (a := t₀) (b := max T t₀)).exists_isMinOn
    (nonempty_Icc.2 (le_max_right _ _)) (Complex.continuous_re.comp ha.cont).continuousOn
  refine ⟨min (a v).re 0 - 1, fun t ht => ?_⟩
  rcases le_or_gt t (max T t₀) with h | h
  · have : (a v).re ≤ (a t).re := hv ⟨ht, h⟩
    linarith [min_le_left (a v).re 0]
  · have : 0 ≤ (a t).re := hT t ((le_max_left _ _).trans h.le)
    linarith [min_le_right (a v).re 0]

lemma line_left {a : ℝ → ℂ} (ha : ProperLine a) (s₀ : ℝ) : ∃ N : ℝ, ∀ s ≤ s₀, (a s).re < N := by
  obtain ⟨m, hm⟩ := eventually_atBot.1 (ha.lo.eventually (eventually_lt_atBot (0 : ℝ)))
  obtain ⟨v, -, hv⟩ := (isCompact_Icc (a := min m s₀) (b := s₀)).exists_isMaxOn
    (nonempty_Icc.2 (min_le_right _ _)) (Complex.continuous_re.comp ha.cont).continuousOn
  refine ⟨max (a v).re 0 + 1, fun s hs => ?_⟩
  rcases le_or_gt (min m s₀) s with h | h
  · have : (a s).re ≤ (a v).re := hv ⟨h, hs⟩
    linarith [le_max_left (a v).re 0]
  · have : (a s).re < 0 := hm s (h.le.trans (min_le_left _ _))
    linarith [le_max_right (a v).re 0]

/-- The lifted secant angle of a line between a point far behind and a point far ahead is the
principal one. -/
lemma far_secants {a : ℝ → ℂ} (ha : ProperLine a) :
    ∃ t₀ : ℝ, ∀ s ≤ (0 : ℝ), ∀ t ≥ t₀, |logSecants univ a s t| < π / 2 := by
  obtain ⟨⟨hAc, hAa⟩, hAp⟩ := logSecants_spec ha
  obtain ⟨N, hN⟩ := line_left ha 0
  obtain ⟨T, hT⟩ := eventually_atTop.1 (ha.hi.eventually (eventually_ge_atTop N))
  set t₀ := max T 1 with ht₀
  have hlt : ∀ s ≤ (0 : ℝ), ∀ t ≥ t₀, s < t := fun s hs t ht =>
    lt_of_le_of_lt hs (lt_of_lt_of_le one_pos ((le_max_right _ _).trans ht))
  have hpos : ∀ s ≤ (0 : ℝ), ∀ t ≥ t₀, 0 < (a t - a s).re := fun s hs t ht => by
    rw [Complex.sub_re]
    exact sub_pos.2 ((hN s hs).trans_le (hT t ((le_max_left _ _).trans ht)))
  have hnz : ∀ s ≤ (0 : ℝ), ∀ t ≥ t₀, a t - a s ≠ 0 := fun s hs t ht h => by
    have := hpos s hs t ht
    rw [h] at this
    exact lt_irrefl _ this
  set R : Set (ℝ × ℝ) := Iic 0 ×ˢ Ici t₀ with hR
  set D : ℝ × ℝ → ℝ := fun p => logSecants univ a p.1 p.2 - (a p.2 - a p.1).arg with hD
  have hDc : ContinuousOn D R := by
    refine ContinuousOn.sub (hAc.mono fun p hp => ⟨mem_univ _, mem_univ _, hlt _ hp.1 _ hp.2⟩) ?_
    exact Complex.continuousOn_arg.comp
      ((ha.cont.comp continuous_snd).sub (ha.cont.comp continuous_fst)).continuousOn
      fun p hp => Or.inl (hpos _ hp.1 _ hp.2)
  have hDl : ∀ p ∈ R, ∃ n : ℤ, D p = n * (2 * π) := fun p hp =>
    argOf_lattice (hAa p ⟨mem_univ _, mem_univ _, hlt _ hp.1 _ hp.2⟩)
      ⟨hnz _ hp.1 _ hp.2, (Complex.norm_mul_exp_arg_mul_I _).symm⟩
  refine ⟨t₀, fun s hs t ht => ?_⟩
  obtain ⟨u, hu1, hu2⟩ := ((hAp t₀).and (eventually_le_atBot (0 : ℝ))).exists
  have h := const_of_lattice (isPreconnected_Iic.prod isPreconnected_Ici) hDc hDl
    (x := (s, t)) (y := (u, t₀)) ⟨hs, ht⟩ ⟨hu2, self_mem_Ici⟩
  have h0 : D (u, t₀) = 0 := by
    simp only [hD]
    rw [hu1, sub_self]
  have e : logSecants univ a s t = (a t - a s).arg := sub_eq_zero.1 (h.trans h0)
  rw [e]
  exact Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (hpos s hs t ht))

lemma atBot_of_squeeze {α : Type*} {l : Filter α} {g : α → ℝ}
    (h : Tendsto (fun x => squeeze (g x)) l (𝓝 (-1))) : Tendsto g l atBot := by
  refine tendsto_atBot.2 fun M => ?_
  have hM : (-1 : ℝ) < squeeze M := (abs_lt.1 (abs_squeeze_lt M)).1
  exact (h.eventually (gt_mem_nhds hM)).mono fun x hx => (strictMono_squeeze.lt_iff_lt.1 hx).le

lemma atTop_of_squeeze {α : Type*} {l : Filter α} {g : α → ℝ}
    (h : Tendsto (fun x => squeeze (g x)) l (𝓝 1)) : Tendsto g l atTop := by
  refine tendsto_atTop.2 fun M => ?_
  have hM : squeeze M < 1 := (abs_lt.1 (abs_squeeze_lt M)).2
  exact (h.eventually (lt_mem_nhds hM)).mono fun x hx => (strictMono_squeeze.lt_iff_lt.1 hx).le

/-- A lens based on two disjoint whole lines can be calibrated and scaled, on the same domain. -/
theorem disjoint_calibrated (a c : Passage) (ha : a.line) (hc : c.line)
    (hd : Disjoint (range a.pos) (range c.pos))
    (haA : a.arg = logSecants univ a.pos) (hcA : c.arg = logSecants univ c.pos)
    (l : Lens) (hl : l.incident a c) :
    ∃ l' : Lens, l'.incident a c ∧ l'.calibrated a c ∧ l'.scaled ∧ points l'.dom = points l.dom := by
  have hinc := hl
  have hv := hinc.1
  obtain ⟨⟨-, hmaps, hcont, hbij, hpair⟩, -, hpa, hpc, hwa, hwc⟩ := hl
  have hPa := properLine_of_line ha
  have hPc := properLine_of_line hc
  have hpt : Continuous pt := OnePoint.continuous_coe
  have eH : H = {z : ℂ | 0 < z.im} := rfl
  have hclH : closure H = {z : ℂ | 0 ≤ z.im} := by rw [eH, Complex.closure_setOf_lt_im]
  have hH : ∀ y ∈ closure H, pt y ∈ closure half := fun y hy =>
    image_closure_subset_closure_image hpt (mem_image_of_mem pt hy)
  have hreal : ∀ x : ℝ, (x : ℂ) ∈ closure H := fun x => by
    rw [hclH]
    simp
  have hpole : pole ∈ closure half := N34_3.pole_mem_closure_half
  have h0half : pt 0 ∈ closure half := N34_3.zero_mem_closure_half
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
  have hne0 : l.entry ≠ l.exit := fun h => OnePoint.coe_ne_infty 0 (hbij.injOn h0half hpole h)
  -- the ends of the lens are the ends of the diamond
  have hex : l.entry ∈ a.packedLine.trace ∧ l.exit ∈ a.packedLine.trace ∧
      l.entry ∈ c.packedLine.trace ∧ l.exit ∈ c.packedLine.trace :=
    ⟨hpa.1, hpa.2.1, hpc.1, hpc.2.1⟩
  have hout : ∀ x : Sph, x ∈ a.packedLine.trace → x ∈ c.packedLine.trace →
      ∀ u ∈ Icc (0 : ℝ) 1, pt (phi a.pos u) = x → u = 0 ∨ u = 1 := by
    intro x _ hxc u hu hux
    by_contra h
    push Not at h
    have hu' : u ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hu.1 (Ne.symm h.1), lt_of_le_of_ne hu.2 h.2⟩
    rw [trace_line c hPc] at hxc
    obtain ⟨_, ⟨v, hv', rfl⟩, e⟩ := hxc
    have e' : phi c.pos v = phi a.pos u := OnePoint.coe_injective (e.trans hux.symm)
    have hv'' := mem_Ioo_of_diamond c.pos hv' (e' ▸ phi_diamond a.pos hu')
    rw [phi_of_mem _ hu', phi_of_mem _ hv''] at e'
    exact disjoint_left.1 hd (mem_range_self _) ⟨_, dia_injective e'⟩
  obtain ⟨u₁, hu₁, he₁⟩ : ∃ u ∈ Icc (0 : ℝ) 1, pt (phi a.pos u) = l.entry := by
    have h := hex.1
    rw [trace_line a hPa] at h
    obtain ⟨_, ⟨u, hu, rfl⟩, e⟩ := h
    exact ⟨u, hu, e⟩
  obtain ⟨u₂, hu₂, he₂⟩ : ∃ u ∈ Icc (0 : ℝ) 1, pt (phi a.pos u) = l.exit := by
    have h := hex.2.1
    rw [trace_line a hPa] at h
    obtain ⟨_, ⟨u, hu, rfl⟩, e⟩ := h
    exact ⟨u, hu, e⟩
  have hle : u₁ ≤ u₂ := (precedes_line a hPa hu₁ hu₂).1 (by rw [he₁, he₂]; exact hpa)
  have h12 : u₁ ≠ u₂ := fun h => hne0 (by rw [← he₁, ← he₂, h])
  obtain ⟨e1, e2⟩ : u₁ = 0 ∧ u₂ = 1 := by
    rcases hout _ hex.1 hex.2.2.1 u₁ hu₁ he₁ with h1 | h1 <;>
      rcases hout _ hex.2.1 hex.2.2.2 u₂ hu₂ he₂ with h2 | h2
    · exact absurd (h1.trans h2.symm) h12
    · exact ⟨h1, h2⟩
    · rw [h1, h2] at hle
      exact absurd hle (by norm_num)
    · exact absurd (h1.trans h2.symm) h12
  have hentry0 : l.entry = pt (-1) := by rw [← he₁, e1, phi_zero]
  have hexit1 : l.exit = pt 1 := by rw [← he₂, e2, phi_one]
  have hc01 : c.packedLine.precedes l.entry l.exit := hpc
  -- the two walls are the two boundary rays
  have key : ∀ (p : Passage), ProperLine p.pos → ∀ s : Side,
      p.packedLine.precedes l.entry l.exit →
      (p.packedLine.between l.entry l.exit).openTrace = bank l.chart s →
      ∀ x ∈ s.ray, ∃ t, l.chart (pt (x : ℂ)) = pt (dia (p.pos t)) := by
    intro p hp s _ hbet x hx
    have hb : l.chart (pt x) ∈ (p.packedLine.between l.entry l.exit).openTrace := by
      rw [hbet, hraymem]
      exact ⟨x, hx, rfl⟩
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    rw [hentry0, hexit1, show (-1 : ℂ) = phi p.pos 0 from (phi_zero _).symm,
      show (1 : ℂ) = phi p.pos 1 from (phi_one _).symm, (between_line p hp h0 h1 one_pos).2] at hb
    obtain ⟨_, ⟨r, hr, rfl⟩, e⟩ := hb
    exact ⟨logit r, by rw [← e, phi_of_mem _ hr]⟩
  have haR := key a hPa .right hpa hwa
  have hcL := key c hPc .left hc01 hwc
  -- boundary values of the chart away from the origin
  set T : Set ℂ := closure H \ {0} with hTdef
  have hrT : ∀ x : ℝ, x ≠ 0 → (x : ℂ) ∈ T := fun x hx => ⟨hreal x, by simpa using hx⟩
  have hval : ∀ y ∈ T, ∃ w : ℂ, l.chart (pt y) = pt (dia w) := by
    intro y hy
    rcases (show 0 ≤ y.im by
        have := hy.1
        rwa [hclH] at this).lt_or_eq with h | h
    · obtain ⟨w, -, e⟩ := hmaps (mem_image_of_mem pt (show y ∈ H from h))
      exact ⟨w, by rw [← e, packed_eq]⟩
    · have ey : y = (y.re : ℂ) := Complex.ext rfl (by simp [← h])
      have hy0 : y.re ≠ 0 := fun h0 => hy.2 (by
        show y = 0
        rw [ey, h0, Complex.ofReal_zero])
      rw [ey]
      rcases lt_or_gt_of_ne hy0 with h' | h'
      · obtain ⟨t, e⟩ := hcL _ ((hRl _).2 h')
        exact ⟨_, e⟩
      · obtain ⟨t, e⟩ := haR _ ((hRr _).2 h')
        exact ⟨_, e⟩
  have hform : ∀ y ∈ T, l.chart (pt y) = pt (dia (l.liftMap y)) := by
    intro y hy
    obtain ⟨w, h⟩ := hval y hy
    have e : l.liftMap y = w := by
      show unpack (l.chart (pt y)) = w
      rw [h, ← packed_eq, unpack_packed]
    rw [h, e]
  have hdia : ContinuousOn (fun y => dia (l.liftMap y)) T := by
    rw [OnePoint.isOpenEmbedding_coe.isInducing.continuousOn_iff]
    exact (hcont.comp hpt.continuousOn fun y hy => hH y hy.1).congr fun y hy => (hform y hy).symm
  have hf : ContinuousOn l.liftMap T :=
    (continuousOn_diaInv.comp hdia fun y _ => dia_mem _).congr fun y _ => (diaInv_dia _).symm
  have hre : ∀ {F : Filter ℂ} {q : Sph} {v : ℝ}, (∀ᶠ y in F, y ∈ T) → Tendsto pt F (𝓝[closure half] q) →
      q ∈ closure half → l.chart q = pt (v : ℂ) →
      Tendsto (fun y => squeeze (l.liftMap y).re) F (𝓝 v) := by
    intro F q v hFT hF hq hv'
    have h2 : Tendsto (fun y => l.chart (pt y)) F (𝓝 (pt (v : ℂ))) := by
      rw [← hv']
      exact (hcont q hq).tendsto.comp hF
    have h3 : Tendsto (fun y => dia (l.liftMap y)) F (𝓝 (v : ℂ)) := by
      refine OnePoint.isOpenEmbedding_coe.tendsto_nhds_iff.2 (h2.congr' ?_)
      exact hFT.mono fun y hy => hform y hy
    have h4 := (Complex.continuous_re.tendsto (v : ℂ)).comp h3
    rw [Complex.ofReal_re] at h4
    exact h4
  -- the two ends
  have hbot : Tendsto (fun y => (l.liftMap y).re) (𝓝[T] 0) atBot := by
    refine atBot_of_squeeze (hre (q := pt 0) (v := -1) self_mem_nhdsWithin ?_ h0half ?_)
    · refine tendsto_nhdsWithin_iff.2 ⟨(hpt.tendsto 0).mono_left nhdsWithin_le_nhds, ?_⟩
      exact eventually_nhdsWithin_of_forall fun y hy => hH y hy.1
    · rw [Complex.ofReal_neg, Complex.ofReal_one]
      exact hentry0
  set Finf : Filter ℂ := cocompact ℂ ⊓ 𝓟 T with hFinf
  have htop : Tendsto (fun y => (l.liftMap y).re) Finf atTop := by
    have hFT : ∀ᶠ y in Finf, y ∈ T := eventually_inf_principal.2 (Eventually.of_forall fun _ h => h)
    refine atTop_of_squeeze (hre (q := pole) (v := 1) hFT ?_ hpole ?_)
    · refine tendsto_nhdsWithin_iff.2 ⟨?_, hFT.mono fun y hy => hH y hy.1⟩
      refine Tendsto.mono_left ?_ inf_le_left
      rw [← coclosedCompact_eq_cocompact]
      exact OnePoint.tendsto_coe_infty
    · rw [Complex.ofReal_one]
      exact hexit1
  -- times of the boundary points
  set σ : ℝ → ℝ := fun x => Function.invFun a.pos (l.liftMap x) with hσdef
  set τ : ℝ → ℝ := fun x => Function.invFun c.pos (l.liftMap x) with hτdef
  have htime : ∀ (p : Passage), ProperLine p.pos → ∀ x : ℝ, x ≠ 0 →
      (∃ t, l.chart (pt (x : ℂ)) = pt (dia (p.pos t))) →
      p.pos (Function.invFun p.pos (l.liftMap x)) = l.liftMap x := by
    intro p _ x hx0 ⟨t, e⟩
    refine Function.invFun_eq ⟨t, ?_⟩
    exact dia_injective (OnePoint.coe_injective (e.symm.trans (hform _ (hrT x hx0))))
  have hσx : ∀ x : ℝ, 0 < x → a.pos (σ x) = l.liftMap x := fun x hx =>
    htime a hPa x hx.ne' (haR x ((hRr x).2 hx))
  have hτx : ∀ x : ℝ, x < 0 → c.pos (τ x) = l.liftMap x := fun x hx =>
    htime c hPc x hx.ne (hcL x ((hRl x).2 hx))
  have hfr : ∀ x : ℝ, x ≠ 0 → ContinuousAt (fun x : ℝ => l.liftMap x) x := by
    intro x hx
    have h1 : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝 x) (𝓝[T] (x : ℂ)) :=
      tendsto_nhdsWithin_iff.2 ⟨Complex.continuous_ofReal.tendsto x,
        (eventually_ne_nhds hx).mono fun y hy => hrT y hy⟩
    exact (hf _ (hrT x hx)).tendsto.comp h1
  -- times stay bounded near a point
  have hbdd : ∀ (p : ℝ → ℂ), ProperLine p → ∀ M : ℝ, ∃ R : ℝ, ∀ t, (p t).re ∈ Icc (M - 1) (M + 1) →
      t ∈ Icc (-R) R := by
    intro p hp M
    obtain ⟨T1, h1⟩ := eventually_atTop.1 (hp.hi.eventually (eventually_gt_atTop (M + 1)))
    obtain ⟨T2, h2⟩ := eventually_atBot.1 (hp.lo.eventually (eventually_lt_atBot (M - 1)))
    refine ⟨max T1 (-T2), fun t ht => ⟨?_, ?_⟩⟩
    · by_contra h
      have : t ≤ T2 := by
        have := le_max_right T1 (-T2)
        linarith [not_le.1 h]
      exact absurd (h2 t this) (not_lt.2 ht.1)
    · by_contra h
      have : T1 ≤ t := (le_max_left T1 (-T2)).trans (not_le.1 h).le
      exact absurd (h1 t this) (not_lt.2 ht.2)
  have hcontT : ∀ (p : ℝ → ℂ), ProperLine p → ∀ (g : ℝ → ℝ) (S : Set ℝ), IsOpen S →
      (∀ x ∈ S, x ≠ 0) → (∀ x ∈ S, p (g x) = l.liftMap x) → ContinuousOn g S := by
    intro p hp g S hS h0 hg x hx
    obtain ⟨R, hR⟩ := hbdd p hp (l.liftMap x).re
    have h1 : Tendsto (fun y : ℝ => l.liftMap y) (𝓝 x) (𝓝 (l.liftMap x)) := hfr x (h0 x hx)
    have h2 : ∀ᶠ y in 𝓝 x, g y ∈ Icc (-R) R := by
      have h3 := (Complex.continuous_re.tendsto _).comp h1
      have h4 : Icc ((l.liftMap x).re - 1) ((l.liftMap x).re + 1) ∈ 𝓝 (l.liftMap x).re :=
        Icc_mem_nhds (by linarith) (by linarith)
      filter_upwards [h3 h4, hS.mem_nhds hx] with y hy hyS
      exact hR _ (by rw [hg y hyS]; exact hy)
    refine (tendsto_of_line hp.cont hp.inj h2 ?_).mono_left nhdsWithin_le_nhds
    rw [hg x hx]
    exact h1.congr' (by
      filter_upwards [hS.mem_nhds hx] with y hy
      exact (hg y hy).symm)
  have hσc : ContinuousOn σ (Ioi 0) :=
    hcontT a.pos hPa σ _ isOpen_Ioi (fun x hx => (show 0 < x from hx).ne') fun x hx => hσx x hx
  have hτc : ContinuousOn τ (Iio 0) :=
    hcontT c.pos hPc τ _ isOpen_Iio (fun x hx => (show x < 0 from hx).ne) fun x hx => hτx x hx
  have hrb : ∀ F : Filter ℝ, Tendsto (fun x : ℝ => (x : ℂ)) F (𝓝[T] 0) →
      Tendsto (fun x : ℝ => (l.liftMap x).re) F atBot := fun F hF => hbot.comp hF
  have hrt : ∀ F : Filter ℝ, F ≤ cocompact ℝ → (∀ᶠ x in F, x ≠ 0) →
      Tendsto (fun x : ℝ => (l.liftMap x).re) F atTop := by
    intro F hF h0
    refine htop.comp (tendsto_inf.2 ⟨?_, tendsto_principal.2 (h0.mono fun x hx => hrT x hx)⟩)
    exact (Complex.isometry_ofReal.isClosedEmbedding.tendsto_cocompact).mono_left hF
  have hzp : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] 0) (𝓝[T] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun x hx =>
      hrT x (show (0 : ℝ) < x from hx).ne'⟩
    simpa using (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
  have hzm : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[<] 0) (𝓝[T] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun x hx =>
      hrT x (show x < (0 : ℝ) from hx).ne⟩
    simpa using (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
  -- limits of the times
  have hlow : ∀ (p : ℝ → ℂ), ProperLine p → ∀ (g : ℝ → ℝ) (F : Filter ℝ),
      (∀ᶠ x in F, p (g x) = l.liftMap x) → Tendsto (fun x : ℝ => (l.liftMap x).re) F atBot →
      Tendsto g F atBot := by
    intro p hp g F hg hF
    refine tendsto_atBot.2 fun M => ?_
    obtain ⟨m, hm⟩ := line_right hp M
    filter_upwards [hg, hF.eventually (eventually_le_atBot m)] with x h1 h2
    by_contra h
    have := hm (g x) (not_le.1 h).le
    rw [h1] at this
    exact absurd this (not_lt.2 h2)
  have hhigh : ∀ (p : ℝ → ℂ), ProperLine p → ∀ (g : ℝ → ℝ) (F : Filter ℝ),
      (∀ᶠ x in F, p (g x) = l.liftMap x) → Tendsto (fun x : ℝ => (l.liftMap x).re) F atTop →
      Tendsto g F atTop := by
    intro p hp g F hg hF
    refine tendsto_atTop.2 fun M => ?_
    obtain ⟨m, hm⟩ := line_left hp M
    filter_upwards [hg, hF.eventually (eventually_ge_atTop m)] with x h1 h2
    by_contra h
    have := hm (g x) (not_le.1 h).le
    rw [h1] at this
    exact absurd this (not_lt.2 h2)
  have hσ0 : Tendsto σ (𝓝[>] 0) atBot := hlow a.pos hPa σ _
    (eventually_nhdsWithin_of_forall fun x hx => hσx x hx) (hrb _ hzp)
  have hτ0 : Tendsto τ (𝓝[<] 0) atBot := hlow c.pos hPc τ _
    (eventually_nhdsWithin_of_forall fun x hx => hτx x hx) (hrb _ hzm)
  have hσinf : Tendsto σ atTop atTop := hhigh a.pos hPa σ _
    ((eventually_gt_atTop 0).mono fun x hx => hσx x hx)
    (hrt _ atTop_le_cocompact (eventually_ne_atTop 0))
  have hτinf : Tendsto τ atBot atTop := hhigh c.pos hPc τ _
    ((eventually_lt_atBot 0).mono fun x hx => hτx x hx)
    (hrt _ atBot_le_cocompact (eventually_ne_atBot 0))
  have hrinj : ∀ x y : ℝ, x ≠ 0 → y ≠ 0 → l.liftMap x = l.liftMap y → x = y := by
    intro x y hx hy h
    have : l.chart (pt x) = l.chart (pt y) := by
      rw [hform _ (hrT x hx), hform _ (hrT y hy), h]
    exact Complex.ofReal_injective (OnePoint.coe_injective
      (hbij.injOn (hH _ (hreal x)) (hH _ (hreal y)) this))
  have hσmono : StrictMonoOn σ (Ioi 0) := by
    have hg : Continuous fun u => σ (Real.exp u) :=
      hσc.comp_continuous Real.continuous_exp Real.exp_pos
    have hgi : Function.Injective fun u => σ (Real.exp u) := by
      intro u v h
      apply Real.exp_injective
      apply hrinj _ _ (Real.exp_pos u).ne' (Real.exp_pos v).ne'
      rw [← hσx _ (Real.exp_pos u), ← hσx _ (Real.exp_pos v)]
      exact congrArg a.pos h
    rcases hg.strictMono_of_inj hgi with hm | hm
    · intro x hx y hy hxy
      have := hm (Real.log_lt_log hx hxy)
      simpa only [Real.exp_log hx, Real.exp_log (show 0 < y from hy)] using this
    · exfalso
      have h1 : Tendsto (fun u => σ (Real.exp u)) atBot atBot := hσ0.comp
        (tendsto_nhdsWithin_iff.2 ⟨Real.tendsto_exp_atBot, Eventually.of_forall Real.exp_pos⟩)
      obtain ⟨u, hu1, hu2⟩ := ((h1.eventually (eventually_lt_atBot (σ (Real.exp 0)))).and
        (eventually_le_atBot (0 : ℝ))).exists
      exact absurd hu1 (not_lt.2 (hm.antitone hu2))
  have hτanti : StrictAntiOn τ (Iio 0) := by
    have hneg : ∀ u, -Real.exp u < 0 := fun u => neg_neg_of_pos (Real.exp_pos u)
    have hg : Continuous fun u => τ (-Real.exp u) :=
      hτc.comp_continuous Real.continuous_exp.neg hneg
    have hgi : Function.Injective fun u => τ (-Real.exp u) := by
      intro u v h
      apply Real.exp_injective
      apply neg_injective
      apply hrinj _ _ (hneg u).ne (hneg v).ne
      rw [← hτx _ (hneg u), ← hτx _ (hneg v)]
      exact congrArg c.pos h
    rcases hg.strictMono_of_inj hgi with hm | hm
    · intro x hx y hy hxy
      have hx' : 0 < -x := neg_pos.2 hx
      have hy' : 0 < -y := neg_pos.2 hy
      have := hm (Real.log_lt_log hy' (neg_lt_neg hxy))
      simpa only [Real.exp_log hx', Real.exp_log hy', neg_neg] using this
    · exfalso
      have h1 : Tendsto (fun u => τ (-Real.exp u)) atBot atBot := by
        refine hτ0.comp (tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall hneg⟩)
        simpa using Real.tendsto_exp_atBot.neg
      obtain ⟨u, hu1, hu2⟩ := ((h1.eventually (eventually_lt_atBot (τ (-Real.exp 0)))).and
        (eventually_le_atBot (0 : ℝ))).exists
      exact absurd hu1 (not_lt.2 (hm.antitone hu2))
  -- the turn on distinct pairs
  obtain ⟨hturnc, hturn⟩ := hpair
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
    rw [hσx _ hx0, hσx _ hy0] at h1
    have h2 := argOf_scale (r := x + δ - x) (by linarith)
      (hturnR x (x + δ) hx0.ne' hy0.ne' hxy.ne)
    have hnz : (((x + δ : ℝ) : ℂ) - (x : ℂ)) ≠ 0 :=
      sub_ne_zero.2 fun e => hxy.ne' (Complex.ofReal_injective e)
    rw [show (((x + δ - x : ℝ)) : ℂ) = ((x + δ : ℝ) : ℂ) - (x : ℂ) from Complex.ofReal_sub _ _,
      mul_div_cancel₀ _ hnz] at h2
    exact argOf_lattice h1 h2
  have hφc : ContinuousOn φ Q := by
    have hadd : Continuous fun q : ℝ × ℝ => q.1 + q.2 := continuous_fst.add continuous_snd
    have hmaps' : MapsTo (fun q : ℝ × ℝ => q.1 + q.2) Q (Ioi 0) := fun q hq =>
      add_pos (show 0 < q.1 from hq.1) (show 0 < q.2 from hq.2)
    have h1 : ContinuousOn (fun q : ℝ × ℝ => σ q.1) Q :=
      hσc.comp continuous_fst.continuousOn fun q hq => hq.1
    have h2 : ContinuousOn (fun q : ℝ × ℝ => σ (q.1 + q.2)) Q := hσc.comp hadd.continuousOn hmaps'
    refine ContinuousOn.sub (hAcont.comp (h1.prodMk h2) fun q hq => hmem _ _
      (hσmono hq.1 (hmaps' hq) (by linarith [show 0 < q.2 from hq.2]))) ?_
    refine hturnc.comp (Continuous.continuousOn ((Complex.continuous_ofReal.comp
      continuous_fst).prodMk (Complex.continuous_ofReal.comp hadd))) fun q hq => ?_
    have hx0 : 0 < q.1 := hq.1
    have hy0 : 0 < q.1 + q.2 := hmaps' hq
    refine ⟨hrT _ hx0.ne', hrT _ hy0.ne', fun e => ?_⟩
    have := Complex.ofReal_injective e
    linarith [show 0 < q.2 from hq.2]
  have hQc : IsPreconnected Q := isPreconnected_Ioi.prod isPreconnected_Ioi
  set d : ℝ := φ (1, 1) with hd'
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
    rw [hτx _ hx0, hτx _ hy0] at h1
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
    have hmaps' : MapsTo (fun q : ℝ × ℝ => q.1 + q.2) Q' (Iio 0) := fun q hq =>
      add_neg (show q.1 < 0 from hq.1) (show q.2 < 0 from hq.2)
    have h1 : ContinuousOn (fun q : ℝ × ℝ => τ q.1) Q' :=
      hτc.comp continuous_fst.continuousOn fun q hq => hq.1
    have h2 : ContinuousOn (fun q : ℝ × ℝ => τ (q.1 + q.2)) Q' :=
      hτc.comp hadd.continuousOn hmaps'
    refine ContinuousOn.sub (ContinuousOn.sub (hCcont.comp (h1.prodMk h2) fun q hq => hmem _ _
      (hτanti (hmaps' hq) hq.1 (by linarith [show q.2 < 0 from hq.2]))) ?_) continuousOn_const
    refine hturnc.comp (Continuous.continuousOn ((Complex.continuous_ofReal.comp
      continuous_fst).prodMk (Complex.continuous_ofReal.comp hadd))) fun q hq => ?_
    have hx0 : q.1 < 0 := hq.1
    have hy0 : q.1 + q.2 < 0 := hmaps' hq
    refine ⟨hrT _ hx0.ne, hrT _ hy0.ne, fun e => ?_⟩
    have := Complex.ofReal_injective e
    linarith [show q.2 < 0 from hq.2]
  have hQ'c : IsPreconnected Q' := isPreconnected_Iio.prod isPreconnected_Iio
  set d' : ℝ := ψ (-1, -1) with hd''
  have h11' : ((-1 : ℝ), (-1 : ℝ)) ∈ Q' := ⟨mem_Iio.2 (by norm_num), mem_Iio.2 (by norm_num)⟩
  have hLc : ∀ q ∈ Q', ψ q = d' := fun q hq => const_of_lattice hQ'c hψc hψlat hq h11'
  obtain ⟨n, hn⟩ : ∃ n : ℤ, d = n * (2 * π) := hφlat _ h11
  obtain ⟨n', hn'⟩ : ∃ n : ℤ, d' = n * (2 * π) := hψlat _ h11'
  -- the two constants agree
  have hdd : d = d' := by
    have hcis : ∀ θ : ℝ, cis θ = (Real.cos θ : ℂ) + Real.sin θ * Complex.I := fun θ => by
      rw [cis, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    have hrot : ∀ r θ : ℝ, 0 < r → θ ∈ Icc 0 π →
        (r : ℂ) * cis θ ∈ T ∧ ‖(r : ℂ) * cis θ‖ = r := by
      intro r θ hr hθ
      have hc1 : ‖cis θ‖ = 1 := by simp [cis, Complex.norm_exp_ofReal_mul_I]
      refine ⟨⟨?_, mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (Complex.exp_ne_zero _)⟩, ?_⟩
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
      obtain ⟨ta, hta⟩ := far_secants hPa
      obtain ⟨tc, htc⟩ := far_secants hPc
      have hn0 : Tendsto (fun r : ℝ => -r) (𝓝[>] 0) (𝓝[<] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun r hr =>
          neg_neg_of_pos (show (0 : ℝ) < r from hr)⟩
        have : Tendsto (fun r : ℝ => -r) (𝓝 0) (𝓝 0) := by
          simpa using (continuous_neg.tendsto (0 : ℝ))
        exact this.mono_left nhdsWithin_le_nhds
      have h1 := (hσ0.eventually (eventually_le_atBot (0 : ℝ))).prod_mk
        (hσinf.eventually (eventually_ge_atTop ta))
      have h2 := ((hτ0.comp hn0).eventually (eventually_le_atBot (0 : ℝ))).prod_mk
        ((hτinf.comp tendsto_neg_atTop_atBot).eventually (eventually_ge_atTop tc))
      filter_upwards [h1, h2] with p hp hq
      have x1 := abs_lt.1 (hta _ hp.1 _ hp.2)
      have x2 := abs_lt.1 (htc _ hq.1 _ hq.2)
      simp only [Function.comp_apply] at x2
      rw [abs_lt]
      exact ⟨by linarith [x1.1, x2.2], by linarith [x1.2, x2.1]⟩
    have hunif : ∀ᶠ p in F, ∀ θ ∈ Icc (0 : ℝ) π,
        (l.liftMap ((p.1 : ℂ) * cis θ)).re < 0 ∧ 0 < (l.liftMap ((p.2 : ℂ) * cis θ)).re := by
      rw [← eventually_prod_principal_iff (p := fun q : (ℝ × ℝ) × ℝ =>
        (l.liftMap ((q.1.1 : ℂ) * cis q.2)).re < 0 ∧
          0 < (l.liftMap ((q.1.2 : ℂ) * cis q.2)).re)]
      set G := F ×ˢ 𝓟 (Icc (0 : ℝ) π) with hG
      have hgood : ∀ᶠ q in G, (0 < q.1.1 ∧ q.1.1 < q.1.2) ∧ q.2 ∈ Icc (0 : ℝ) π :=
        (hposF.prod_inl _).and ((eventually_principal.2 fun θ h => h).prod_inr _)
      have hr0 : Tendsto (fun q : (ℝ × ℝ) × ℝ => q.1.1) G (𝓝 0) :=
        (tendsto_fst.comp (tendsto_fst (f := F))).mono_right nhdsWithin_le_nhds
      have hRinf : Tendsto (fun q : (ℝ × ℝ) × ℝ => q.1.2) G atTop :=
        tendsto_snd.comp (tendsto_fst (f := F))
      have hz : Tendsto (fun q : (ℝ × ℝ) × ℝ => (q.1.1 : ℂ) * cis q.2) G (𝓝[T] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, hgood.mono fun q hq => (hrot _ _ hq.1.1 hq.2).1⟩
        rw [tendsto_zero_iff_norm_tendsto_zero]
        exact hr0.congr' (hgood.mono fun q hq => (hrot _ _ hq.1.1 hq.2).2.symm)
      have hw : Tendsto (fun q : (ℝ × ℝ) × ℝ => (q.1.2 : ℂ) * cis q.2) G Finf := by
        refine tendsto_inf.2 ⟨?_, tendsto_principal.2 (hgood.mono fun q hq =>
          (hrot _ _ (hq.1.1.trans hq.1.2) hq.2).1)⟩
        rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
        exact hRinf.congr' (hgood.mono fun q hq =>
          (hrot _ _ (hq.1.1.trans hq.1.2) hq.2).2.symm)
      exact ((hbot.comp hz).eventually (eventually_lt_atBot 0)).and
        ((htop.comp hw).eventually (eventually_gt_atTop 0))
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
      obtain ⟨h1, h3⟩ := hrot r θ hr hθ
      obtain ⟨h4, h6⟩ := hrot R θ hR0 hθ
      refine ⟨h1, h4, fun e => hrR.ne ?_⟩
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
    set e : ℝ → ℂ := fun θ => l.liftMap (w θ) - l.liftMap (z θ) with he
    have hepos : ∀ θ ∈ Icc (0 : ℝ) π, 0 < (e θ).re := fun θ hθ => by
      have := hpu θ hθ
      simp only [he, hzdef, hwdef, Complex.sub_re]
      linarith [this.1, this.2]
    have hec : ContinuousOn e (Icc 0 π) := by
      refine ContinuousOn.sub ?_ ?_
      · exact hf.comp (continuous_const.mul hcisc).continuousOn fun θ hθ => (hzw θ hθ).2.1
      · exact hf.comp (continuous_const.mul hcisc).continuousOn fun θ hθ => (hzw θ hθ).1
    set m : ℝ → ℝ := fun θ => h θ - (e θ).arg with hm
    have hmc : ContinuousOn m (Icc 0 π) :=
      hhc.sub (Complex.continuousOn_arg.comp hec fun θ hθ => Or.inl (hepos θ hθ))
    have hmlat : ∀ θ ∈ Icc (0 : ℝ) π, ∃ n : ℤ, m θ = n * (2 * π) := by
      intro θ hθ
      have h1 := hha θ hθ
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
    have es : σ (κ * x) = s := hPa.inj ((hσx _ hx0).trans hxs)
    have et : σ (κ * y) = t := hPa.inj ((hσx _ hy0).trans hyt)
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
    have es : τ (κ * x) = s := hPc.inj ((hτx _ hx0).trans hxs)
    have et : τ (κ * y) = t := hPc.inj ((hτx _ hy0).trans hyt)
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

end IGBlueprint.Lib.N34_4

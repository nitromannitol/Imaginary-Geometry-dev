import IGBlueprint.Lib.N74_1Ubc

/-!
# Node 74.1, (D3): the initial arc at a cut

(IG.tex, proof of Lemma "The derivative at the seed": "For `v = s, t` take the first hit `p_v` of
radius `e^v/8`, and let `A_v` be the interval about `o_v` over the initial arc through `p_v` on both
sides of the prefix. Its length is bounded below and it stays away from `u_v` … For both `v` the
future has uniform clearance from that initial arc in the corresponding rescaling by simplicity of
the limit.")

* `sub_of_notMem`, `mem_of_between`: a connected part of an injective arc lies on one side of a
  point it misses, and contains every point between two of its points;
* `exists_first`: the first hit of radius `1/8` by a ray, strictly before a point of modulus `1`;
* `clear_init`: uniform clearance of the initial arc up to the first hit from the future of cut `0`,
  by the uniform arc modulus of the compact family;
* `cut_zero`: the arc `[α, β]` about the seed angle between the two accesses of the first hit;
* `ArcCut`, `cut_of_viewedAt`, `arc_cut`: the same at every cut, at the scale of the cut;
* `geomAt_of_cut`: `N74_1Ubc.ArcGeomAt` from `ArcCut` once the centre of the chart is far;
* `first_eq`, `ends_first`: the first radius point of the path is the first hit of the ray, so the
  ends of the arc of a cut are the point `p` of `N74_1Chart.ChartData`;
* `exists_centre`: a uniform centre off the curves of a compact family.
-/

noncomputable section

open Set Filter Topology Metric Bornology
open scoped Real

namespace IGBlueprint.Lib.N74_1Cut

open IGBlueprint IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.N74_1Ubc

attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric

local notation "D" => ball (0 : ℂ) 1

/-! ### Connected parts of an arc -/

/-- A preconnected part of an injective arc through `g a` that misses `g c`, with `a ≤ c`, lies in
`g '' [0, c]`. -/
theorem sub_of_notMem {g : ℝ → ℂ} (hg : ContinuousOn g (Icc 0 1)) (hinj : InjOn g (Icc 0 1))
    {C : Set ℂ} (hC : C ⊆ g '' Icc 0 1) (hCc : IsPreconnected C) {a c : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hc : c ∈ Icc (0 : ℝ) 1) (hac : a ≤ c) (hga : g a ∈ C)
    (hgc : g c ∉ C) : C ⊆ g '' Icc 0 c := by
  have hcl : ∀ x y : ℝ, 0 ≤ x → y ≤ 1 → IsClosed (g '' Icc x y) := fun x y hx hy =>
    (isCompact_Icc.image_of_continuousOn (hg.mono (Icc_subset_Icc hx hy))).isClosed
  have hcov : C ⊆ g '' Icc 0 c ∪ g '' Icc c 1 := by
    intro z hz
    obtain ⟨σ, hσ, rfl⟩ := hC hz
    rcases le_total σ c with h | h
    · exact Or.inl ⟨σ, ⟨hσ.1, h⟩, rfl⟩
    · exact Or.inr ⟨σ, ⟨h, hσ.2⟩, rfl⟩
  have hdisj : C ∩ (g '' Icc 0 c ∩ g '' Icc c 1) = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    rintro z ⟨hzC, ⟨σ, hσ, rfl⟩, ⟨σ', hσ', hσe⟩⟩
    have h1 := hinj ⟨hc.1.trans hσ'.1, hσ'.2⟩ ⟨hσ.1, hσ.2.trans hc.2⟩ hσe
    have hστ : σ = c := le_antisymm hσ.2 (h1 ▸ hσ'.1)
    rw [hστ] at hzC
    exact hgc hzC
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 hCc _ _ (hcl 0 c le_rfl hc.2)
    (hcl c 1 hc.1 le_rfl) hcov hdisj with h | h
  · exact h
  · obtain ⟨σ, hσ, hσe⟩ := h hga
    have h1 := hinj ⟨hc.1.trans hσ.1, hσ.2⟩ ha hσe
    have hac' : a = c := le_antisymm hac (h1 ▸ hσ.1)
    rw [hac'] at hga
    exact absurd hga hgc

/-- A preconnected part of an injective arc through `g a` and `g b` contains `g c` for every `c`
between `a` and `b`. -/
theorem mem_of_between {g : ℝ → ℂ} (hg : ContinuousOn g (Icc 0 1)) (hinj : InjOn g (Icc 0 1))
    {C : Set ℂ} (hC : C ⊆ g '' Icc 0 1) (hCc : IsPreconnected C) {a b c : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (hac : a ≤ c) (hcb : c ≤ b)
    (hga : g a ∈ C) (hgb : g b ∈ C) : g c ∈ C := by
  by_contra hgc
  have hc : c ∈ Icc (0 : ℝ) 1 := ⟨ha.1.trans hac, hcb.trans hb.2⟩
  obtain ⟨σ, hσ, hσe⟩ := sub_of_notMem hg hinj hC hCc ha hc hac hga hgc hgb
  have h1 := hinj ⟨hσ.1, hσ.2.trans hc.2⟩ hb hσe
  have hbc : b = c := le_antisymm (h1 ▸ hσ.2) hcb
  rw [hbc] at hgb
  exact hgc hgb

theorem arcFun_exp (e : PlaneRay) (u s : ℝ) : N74_1Ray.arcFun e u (Real.exp (s - u)) = e.η s := by
  unfold N74_1Ray.arcFun
  simp only [not_le.2 (Real.exp_pos (s - u)), ↓reduceIte, Real.log_exp]
  ring_nf

theorem continuous_cis : Continuous cis := by
  unfold cis
  fun_prop

theorem exists_shift (a x : ℝ) : ∃ y ∈ Ioc a (a + 2 * π), cis y = cis x := by
  have hp : (0 : ℝ) < 2 * π := by positivity
  refine ⟨toIocMod hp a x, toIocMod_mem_Ioc hp a x, ?_⟩
  rw [toIocMod, sub_eq_add_neg, ← neg_smul, N74_1Access.cis_add_int_mul]

/-! ### The initial arc of a ray -/

section Ray

variable {e : PlaneRay} (hg : e.generated) (ht : Tendsto e.η atTop (Bornology.cobounded ℂ))
  (hs : e.path.Simple)
include hg ht hs

/-- **The first hit of radius `1/8`**, at a time `sp`, strictly before a time `s1 ≤ 0` at which
the ray has modulus at least one. -/
theorem exists_first : ∃ sp s1 : ℝ, sp < s1 ∧ s1 ≤ 0 ∧ ‖e.η sp‖ = 1 / 8 ∧ 1 ≤ ‖e.η s1‖ ∧
    (∀ s ≤ sp, ‖e.η s‖ ≤ 1 / 8) ∧ ∀ s < sp, ‖e.η s‖ < 1 / 8 := by
  obtain ⟨z, hz, hzn⟩ := N74_1Kernel.exists_far hg ht hs 0
  rw [Real.exp_zero] at hzn
  obtain ⟨s1, hs1, hs1z⟩ : ∃ s1 ≤ (0 : ℝ), e.η s1 = z := by
    rcases hz with rfl | ⟨s1, hs1, rfl⟩
    · simp at hzn; linarith
    · exact ⟨s1, hs1, rfl⟩
  subst hs1z
  have hηc := N74_1Ray.continuous_eta hg
  set T := {s : ℝ | 1 / 8 ≤ ‖e.η s‖} with hT
  have hTc : IsClosed T := isClosed_le continuous_const (continuous_norm.comp hηc)
  have hs1T : s1 ∈ T := show 1 / 8 ≤ ‖e.η s1‖ by linarith
  obtain ⟨L, hL⟩ : ∃ L : ℝ, ∀ s ≤ L, ‖e.η s‖ < 1 / 8 := by
    have h0 : Tendsto e.η atBot (𝓝 0) := (hg 0).1
    have := h0.eventually (Metric.ball_mem_nhds (0 : ℂ) (show (0 : ℝ) < 1 / 8 by norm_num))
    obtain ⟨L, hL⟩ := eventually_atBot.1 this
    exact ⟨L, fun s hs => by simpa using hL s hs⟩
  have hbdd : BddBelow T := ⟨L, fun s hsT => by
    by_contra h
    push Not at h
    exact absurd (show 1 / 8 ≤ ‖e.η s‖ from hsT) (not_le.2 (hL s h.le))⟩
  set sp := sInf T with hsp
  have hspT : sp ∈ T := hTc.csInf_mem ⟨s1, hs1T⟩ hbdd
  have hsps1 : sp ≤ s1 := csInf_le hbdd hs1T
  have hlt : ∀ s < sp, ‖e.η s‖ < 1 / 8 := fun s hs => by
    by_contra h
    push Not at h
    exact absurd (csInf_le hbdd h) (not_le.2 hs)
  have hle : ∀ s ≤ sp, ‖e.η s‖ ≤ 1 / 8 := by
    have hcl : IsClosed {s : ℝ | ‖e.η s‖ ≤ 1 / 8} :=
      isClosed_le (continuous_norm.comp hηc) continuous_const
    have hsub : Iio sp ⊆ {s : ℝ | ‖e.η s‖ ≤ 1 / 8} := fun s hs => (hlt s hs).le
    have := hcl.closure_subset_iff.2 hsub
    rw [closure_Iio] at this
    exact fun s hs => this hs
  have heq : ‖e.η sp‖ = 1 / 8 := le_antisymm (hle sp le_rfl) hspT
  refine ⟨sp, s1, lt_of_le_of_ne hsps1 fun h => ?_, hs1, heq, hzn, hle, hlt⟩
  rw [h] at heq
  linarith

/-- A point of the initial arc up to time `sp`. -/
def Init (e : PlaneRay) (sp : ℝ) (w : ℂ) : Prop := w = 0 ∨ ∃ s ≤ sp, w = e.η s

omit hg ht hs in
theorem norm_le_of_init {sp : ℝ} (hle : ∀ s ≤ sp, ‖e.η s‖ ≤ 1 / 8) {w : ℂ} (hw : Init e sp w) :
    ‖w‖ ≤ 1 / 8 := by
  rcases hw with rfl | ⟨s, hs, rfl⟩
  · simp
  · exact hle s hs

theorem init_ne {sp u : ℝ} (hsp : sp < u) {w : ℂ} (hw : Init e sp w) : w ≠ e.η u := by
  rcases hw with rfl | ⟨_, _, rfl⟩
  · exact (N74_1Ray.eta_ne_zero hg ht hs u).symm
  · rename_i s' hs'
    intro h
    have := N74_1Ray.injective_eta hg ht hs h
    linarith

omit hs in
theorem mem_range_rep (u : ℝ) : pt '' e.trace u ⊆ range e.path.rep := by
  refine subset_trans ?_ (N74_1Gap.range_rawPath_subset hg ht)
  rintro _ ⟨z, hz, rfl⟩
  rcases hz with rfl | ⟨s, -, rfl⟩
  · exact ⟨⟨0, unitInterval.zero_mem⟩, N74_1Ray.pathFun_zero e⟩
  · exact ⟨⟨N74_1Ray.sig s, N74_1Ray.sig_mem s⟩, N74_1Ray.pathFun_sig e s⟩

end Ray

/-! ### Uniform clearance of the initial arc -/

/-- **Uniform clearance.** For rays in a compact family of simple curves, the initial arc up to a
time `sp < s1 ≤ 0` with `‖η sp‖ = 1/8 ≤ 1 ≤ ‖η s1‖` keeps a uniform distance from the future of
cut `0`. -/
theorem clear_init (B : Set Curve) (hB : @IsCompact Curve IGBlueprint.curveTopology B)
    (hsB : B ⊆ properCurves ∩ {c | c.Simple}) :
    ∃ d > (0 : ℝ), ∀ e : PlaneRay, e.generated → Tendsto e.η atTop (Bornology.cobounded ℂ) →
      e.path ∈ B → ∀ sp s1 : ℝ, sp < s1 → s1 ≤ 0 → ‖e.η sp‖ = 1 / 8 → 1 ≤ ‖e.η s1‖ →
      ∀ w : ℂ, Init e sp w → ∀ u, 0 ≤ u → d ≤ ‖e.η u - w‖ := by
  obtain ⟨δa, hδa, hmod⟩ := N74_1Mod.arc_modulus' hB (fun A hA => (hsB hA).2)
    (show (0 : ℝ) < 7 / 36 by norm_num)
  have hπ := Real.pi_pos
  refine ⟨δa / π, by positivity, fun e hg ht heB sp s1 hsp hs1 hp1 hz1 w hw u hu => ?_⟩
  have hs : e.path.Simple := (hsB heB).2
  by_contra hlt
  push Not at hlt
  have hspu : sp < u := by linarith
  have hs1u : s1 ≤ u := by linarith
  -- the subarc between `w` and `η u`
  set S := pt '' e.trace u with hS
  have hSc : IsPreconnected S := by
    rw [hS, ← N74_1Ray.image_arcFun e u]
    exact ((isPreconnected_Icc).image _ (N74_1Ray.continuousOn_arcFun hg u)).image _
      OnePoint.continuous_coe.continuousOn
  have hSp : pole ∉ S := fun ⟨q, _, hq⟩ => OnePoint.coe_ne_infty q hq
  have hwtr : w ∈ e.trace u := by
    rcases hw with rfl | ⟨s, hs', rfl⟩
    · exact N74_1Ray.zero_mem_trace e u
    · exact mem_insert_of_mem _ ⟨s, show s ≤ u by linarith, rfl⟩
  have hutr : e.η u ∈ e.trace u := mem_insert_of_mem _ ⟨u, show u ≤ u from le_rfl, rfl⟩
  have hne := init_ne hg ht hs hspu hw
  obtain ⟨σ₁, σ₂, hσ₁, hσ₂, v, hvc, hvi, hv0, hv1, hv⟩ :=
    N74_1Gap.arc_in hs hSc (mem_range_rep hg ht u) hSp (mem_image_of_mem pt hwtr)
      (mem_image_of_mem pt hutr) hne
  set V := v '' Icc 0 1 with hV
  have hVc : IsPreconnected V := isPreconnected_Icc.image _ hvc
  have hVsub : V ⊆ N74_1Ray.arcFun e u '' Icc 0 1 := by
    rw [N74_1Ray.image_arcFun]
    rintro _ ⟨t, ht', rfl⟩
    obtain ⟨q, hq, hqe⟩ := (hv t ht').1
    rw [← OnePoint.coe_injective hqe]
    exact hq
  have hgc := N74_1Ray.continuousOn_arcFun hg u
  have hgi := N74_1Ray.injOn_arcFun hg ht hs u
  have hexp : ∀ s ≤ u, Real.exp (s - u) ∈ Icc (0 : ℝ) 1 := fun s hs' =>
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by linarith)⟩
  -- the parameter of `w`
  obtain ⟨a, ha, haw, hap⟩ : ∃ a ∈ Icc (0 : ℝ) 1, N74_1Ray.arcFun e u a = w ∧
      a ≤ Real.exp (sp - u) := by
    rcases hw with rfl | ⟨s, hs', rfl⟩
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [N74_1Ray.arcFun], (Real.exp_pos _).le⟩
    · exact ⟨_, hexp s (by linarith), arcFun_exp e u s, Real.exp_le_exp.2 (by linarith)⟩
  have hwV : N74_1Ray.arcFun e u a ∈ V := by rw [haw, ← hv0]; exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have huV : N74_1Ray.arcFun e u (Real.exp (u - u)) ∈ V := by
    rw [arcFun_exp, ← hv1]; exact ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  have hu1 : Real.exp (u - u) = 1 := by rw [sub_self, Real.exp_zero]
  have hpV := mem_of_between (b := Real.exp (u - u)) (c := Real.exp (sp - u)) hgc hgi hVsub hVc ha (hexp u le_rfl) hap
    (by rw [hu1]; exact (hexp sp hspu.le).2) hwV huV
  have hzV := mem_of_between (b := Real.exp (u - u)) (c := Real.exp (s1 - u)) hgc hgi hVsub hVc ha (hexp u le_rfl)
    (hap.trans (Real.exp_le_exp.2 (by linarith))) (by rw [hu1]; exact (hexp s1 hs1u).2) hwV huV
  rw [arcFun_exp] at hpV hzV
  obtain ⟨t₁, ht₁, hvt₁⟩ := hpV
  obtain ⟨t₂, ht₂, hvt₂⟩ := hzV
  obtain ⟨-, τa, hτa, hτae⟩ := hv t₁ ht₁
  obtain ⟨-, τb, hτb, hτbe⟩ := hv t₂ ht₂
  rw [hvt₁] at hτae
  rw [hvt₂] at hτbe
  -- the ends are close
  have hd : sdist (pt w) (pt (e.η u)) < δa := by
    refine (N74_1Prefix.sdist_pt_le _ _).trans_lt ?_
    rw [norm_sub_rev]
    calc π * ‖e.η u - w‖ < π * (δa / π) := mul_lt_mul_of_pos_left hlt hπ
      _ = δa := by field_simp
  have hdm : sdist (e.path.rep (min σ₁ σ₂)) (e.path.rep (max σ₁ σ₂)) < δa := by
    rcases le_total σ₁ σ₂ with h | h
    · rw [min_eq_left h, max_eq_right h, hσ₁, hσ₂]
      exact hd
    · rw [min_eq_right h, max_eq_left h, hσ₁, hσ₂, CurveBorel.sdist_comm]
      exact hd
  have hsmall := hmod e.path heB (min σ₁ σ₂) (max σ₁ σ₂) min_le_max hdm τa τb hτa hτb
  rw [← hτae, ← hτbe] at hsmall
  -- but `η sp` and `η s1` are far apart
  have h1 := N74_1Prefix.norm_sub_le_sdist (e.η sp) (e.η s1)
  rw [hp1] at h1
  have h2 : ‖e.η s1‖ - 1 / 8 ≤ ‖e.η sp - e.η s1‖ := by
    have := norm_sub_norm_le (e.η s1) (e.η sp)
    rw [norm_sub_rev (e.η s1), hp1] at this
    linarith
  have h3 : (1 + 1 / 8) * (1 + ‖e.η s1‖) * sdist (pt (e.η sp)) (pt (e.η s1)) <
      (1 + 1 / 8) * (1 + ‖e.η s1‖) * (2 * (7 / 36)) :=
    mul_lt_mul_of_pos_left hsmall (by positivity)
  nlinarith

/-! ### The arc at cut `0` -/

/-- The arc of a cut: `ArcGeomAt` without the chart clause, with the initial arc inside the disc of
radius `exp v / 8`. -/
def ArcCut (e : PlaneRay) (v d α β θ : ℝ) : Prop :=
  α ≤ θ ∧ θ ≤ β ∧ β - α ≤ 2 * π ∧ cis θ = N74_1Ray.seed e v ∧
    Spread e v d α β ∧ Spread e v d β (α + 2 * π) ∧
    (∀ φ ∈ Icc α β, ∃ w : ℂ, e.inv v (pt (cis φ)) = pt w ∧ ‖w‖ ≤ Real.exp v / 8 ∧
      ∀ u, v ≤ u → d * Real.exp v ≤ ‖e.η u - w‖) ∧
    ∃ sp : ℝ, e.inv v (pt (cis α)) = pt (e.η sp) ∧ e.inv v (pt (cis β)) = pt (e.η sp) ∧
      ‖e.η sp‖ = Real.exp v / 8 ∧ ∀ s < sp, ‖e.η s‖ < Real.exp v / 8

theorem init_of_trace {e : PlaneRay} {sp : ℝ} (hsp : sp ≤ 0)
    {w : ℂ} (hw : w ∈ N74_1Ray.arcFun e 0 '' Icc 0 (Real.exp sp)) : Init e sp w := by
  obtain ⟨τ, hτ, rfl⟩ := hw
  unfold N74_1Ray.arcFun
  by_cases h : τ ≤ 0
  · left; simp [h]
  · right
    simp only [h, ↓reduceIte, zero_add]
    push Not at h
    refine ⟨Real.log τ, ?_, rfl⟩
    have := Real.log_le_log h hτ.2
    rwa [Real.log_exp] at this

/-- **The arc at cut `0`.** -/
theorem cut_zero (B : Set Curve) (hB : @IsCompact Curve IGBlueprint.curveTopology B)
    (hsB : B ⊆ properCurves ∩ {c | c.Simple}) :
    ∃ d > (0 : ℝ), ∀ e : PlaneRay, e.generated → Tendsto e.η atTop (Bornology.cobounded ℂ) →
      e.path ∈ B → ∃ α β θ : ℝ, ArcCut e 0 d α β θ := by
  obtain ⟨d₀, hd₀, hclear⟩ := clear_init B hB hsB
  refine ⟨min (1 / 8) d₀, lt_min (by norm_num) hd₀, fun e hg ht heB => ?_⟩
  have hs : e.path.Simple := (hsB heB).2
  set d := min (1 / 8) d₀ with hd
  have hd8 : d ≤ 1 / 8 := min_le_left _ _
  have hdd : d ≤ d₀ := min_le_right _ _
  obtain ⟨sp, s1, hsp, hs1, hp1, hz1, hle, hlt8⟩ := exists_first hg ht hs
  have hsp0 : sp < 0 := lt_of_lt_of_le hsp hs1
  have hcl := hclear e hg ht heB sp s1 hsp hs1 hp1 hz1
  set p := e.η sp with hpdef
  set f : ℝ → Sph := fun φ => e.inv 0 (pt (cis φ)) with hf
  have hfc : Continuous f :=
    (N74_1Refl.contOn hg 0).comp_continuous continuous_cis fun φ =>
      mem_closedBall_zero_iff.2 (N74_1Full.norm_cis' φ).le
  have hf2 : ∀ φ, f (φ + 2 * π) = f φ := fun φ => by
    simp only [hf, N74_1Full.cis_add_two_pi]
  have hfk : ∀ φ y, cis y = cis φ → f y = f φ := fun φ y h => by simp only [hf, h]
  -- the seed angle
  set θ := Complex.arg (N74_1Ray.seed e 0) with hθ
  have hθs : cis θ = N74_1Ray.seed e 0 := N74_1Full.cis_arg (N74_1Refl.norm_seed hg ht hs 0)
  have hfθ : f θ = pt 0 := by simp only [hf, hθs]; exact (N74_1Ray.seed_spec hg ht hs 0).2
  have hp0 : p ≠ 0 := by intro h; rw [h] at hp1; simp at hp1
  have hfθp : f θ ≠ pt p := by rw [hfθ]; exact fun h => hp0 (OnePoint.coe_injective h).symm
  -- the fibre of `p`
  set Z := {φ : ℝ | f φ = pt p} with hZ
  have hZc : IsClosed Z := isClosed_eq hfc continuous_const
  obtain ⟨φ₀, hφ₀⟩ : ∃ φ₀, f φ₀ = pt p := by
    have hI : range cis ⊆ sphere (0 : ℂ) 1 := by
      rintro _ ⟨φ, rfl⟩; exact mem_sphere_zero_iff_norm.2 (N74_1Full.norm_cis' φ)
    have himg := N74_1Kernel.image_side hg ht hs 0 hI (isPreconnected_range continuous_cis)
      ⟨θ, hθs⟩ ⟨e.w 0, rfl⟩
    have : pt p ∈ e.inv 0 '' (pt '' range cis) := by
      rw [himg]; exact mem_image_of_mem _ (mem_insert_of_mem _ ⟨sp, hsp0.le, rfl⟩)
    obtain ⟨_, ⟨_, ⟨φ, rfl⟩, rfl⟩, hφ⟩ := this
    exact ⟨φ, hφ⟩
  obtain ⟨φ₁, hφ₁m, hφ₁c⟩ := exists_shift (θ - 2 * π) φ₀
  have hφ₁ : φ₁ ∈ Z := by show f φ₁ = pt p; rw [hfk φ₀ φ₁ hφ₁c, hφ₀]
  have hφ₁m' : φ₁ ∈ Icc (θ - 2 * π) θ := ⟨hφ₁m.1.le, by linarith [hφ₁m.2]⟩
  set Zl := Z ∩ Icc (θ - 2 * π) θ with hZl
  set Zr := Z ∩ Icc θ (θ + 2 * π) with hZr
  have hZlc : IsCompact Zl := isCompact_Icc.inter_left hZc
  have hZrc : IsCompact Zr := isCompact_Icc.inter_left hZc
  have hφ₂ : φ₁ + 2 * π ∈ Zr := ⟨show f _ = _ by rw [hf2]; exact hφ₁,
    by linarith [hφ₁m.1], by linarith [hφ₁m.2]⟩
  set α := sSup Zl with hα
  set β := sInf Zr with hβ
  have hαZ : α ∈ Zl := hZlc.sSup_mem ⟨φ₁, hφ₁, hφ₁m'⟩
  have hβZ : β ∈ Zr := hZrc.sInf_mem ⟨_, hφ₂⟩
  have hZlb : BddAbove Zl := hZlc.bddAbove
  have hZrb : BddBelow Zr := hZrc.bddBelow
  have hαθ : α < θ := lt_of_le_of_ne hαZ.2.2 fun h => hfθp (h ▸ hαZ.1)
  have hθβ : θ < β := lt_of_le_of_ne hβZ.2.1 fun h => hfθp (h.symm ▸ hβZ.1)
  have hφ₁α : φ₁ ≤ α := le_csSup hZlb ⟨hφ₁, hφ₁m'⟩
  have hβα : β ≤ α + 2 * π := (csInf_le hZrb hφ₂).trans (by linarith)
  have hmid : ∀ φ ∈ Ioo α β, f φ ≠ pt p := by
    intro φ hφ hfp
    rcases le_total φ θ with h | h
    · have := le_csSup hZlb ⟨hfp, by linarith [hαZ.2.1, hφ.1], h⟩
      linarith [hφ.1]
    · have := csInf_le hZrb ⟨hfp, h, by linarith [hφ.2]⟩
      linarith [hφ.2]
  -- the image of the open arc lies in the initial arc
  set C := pt ⁻¹' (f '' Ioo α β) with hC
  have hfI : f '' Ioo α β ⊆ pt '' e.trace 0 := by
    rintro _ ⟨φ, -, rfl⟩
    exact N74_1Refl.circle_mem hg ht hs 0 (N74_1Full.norm_cis' φ)
  have hCimg : pt '' C = f '' Ioo α β :=
    image_preimage_eq_of_subset (hfI.trans (image_subset_range _ _))
  have hCc : IsPreconnected C := by
    rw [← OnePoint.isOpenEmbedding_coe.isInducing.isPreconnected_image]
    show IsPreconnected (pt '' C)
    rw [hCimg]
    exact isPreconnected_Ioo.image _ hfc.continuousOn
  have hCK : C ⊆ N74_1Ray.arcFun e 0 '' Icc 0 1 := by
    rw [N74_1Ray.image_arcFun]
    intro z hz
    obtain ⟨w, hw, hwz⟩ := hfI hz
    rwa [← OnePoint.coe_injective hwz]
  have hg0 : N74_1Ray.arcFun e 0 0 = 0 := by simp [N74_1Ray.arcFun]
  have h0C : N74_1Ray.arcFun e 0 0 ∈ C := by
    rw [hg0]; exact ⟨θ, ⟨hαθ, hθβ⟩, hfθ⟩
  have hpg : N74_1Ray.arcFun e 0 (Real.exp sp) = p := by
    have := arcFun_exp e 0 sp; rwa [sub_zero] at this
  have hpC : N74_1Ray.arcFun e 0 (Real.exp sp) ∉ C := by
    rw [hpg]; rintro ⟨φ, hφ, hφe⟩; exact hmid φ hφ hφe
  have hspI : Real.exp sp ∈ Icc (0 : ℝ) 1 :=
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 hsp0.le⟩
  have hCsub := sub_of_notMem (N74_1Ray.continuousOn_arcFun hg 0)
    (N74_1Ray.injOn_arcFun hg ht hs 0) hCK hCc ⟨le_rfl, zero_le_one⟩ hspI hspI.1 h0C hpC
  have hpinit : Init e sp p := Or.inr ⟨sp, le_rfl, rfl⟩
  have himg : ∀ φ ∈ Icc α β, ∃ w, f φ = pt w ∧ Init e sp w := by
    intro φ hφ
    rcases hφ.1.eq_or_lt with h | h
    · exact ⟨p, h ▸ hαZ.1, hpinit⟩
    rcases hφ.2.eq_or_lt with h' | h'
    · exact ⟨p, h' ▸ hβZ.1, hpinit⟩
    obtain ⟨w, -, hwz⟩ := hfI ⟨φ, ⟨h, h'⟩, rfl⟩
    refine ⟨w, hwz.symm, init_of_trace hsp0.le (hCsub ?_)⟩
    show pt w ∈ f '' Ioo α β
    exact ⟨φ, ⟨h, h'⟩, hwz.symm⟩
  -- the tip access lies in the complementary arc
  obtain ⟨φt, hφtm, hφtc⟩ := exists_shift α (e.w 0)
  have hft : f φt = pt (e.η 0) := by
    rw [hfk (e.w 0) φt hφtc]; exact (N74_1Ray.atTip_of_generated hg 0).2
  have hβt : β ≤ φt := by
    by_contra h
    push Not at h
    obtain ⟨w, hw, hwi⟩ := himg φt ⟨hφtm.1.le, h.le⟩
    rw [hft] at hw
    exact init_ne hg ht hs hsp0 hwi (OnePoint.coe_injective hw).symm
  have hexp0 : Real.exp 0 = 1 := Real.exp_zero
  refine ⟨α, β, θ, hαθ.le, hθβ.le, by linarith, hθs, ?_, ?_, ?_, ?_⟩
  · refine ⟨θ, ⟨hαθ.le, hθβ.le⟩, α, ⟨le_rfl, hαθ.le.trans hθβ.le⟩, 0, p, hfθ, hαZ.1, ?_⟩
    rw [hexp0, mul_one, zero_sub, norm_neg, hp1]
    exact hd8
  · refine ⟨β, ⟨le_rfl, hβα⟩, φt, ⟨hβt, hφtm.2⟩, p, e.η 0, hβZ.1, hft, ?_⟩
    rw [hexp0, mul_one, norm_sub_rev]
    exact hdd.trans (hcl p hpinit 0 le_rfl)
  · intro φ hφ
    obtain ⟨w, hw, hwi⟩ := himg φ hφ
    refine ⟨w, hw, ?_, fun u hu => ?_⟩
    · rw [hexp0]; exact norm_le_of_init hle hwi
    · rw [hexp0, mul_one]; exact hdd.trans (hcl w hwi u hu)
  · refine ⟨sp, hαZ.1, hβZ.1, by rw [hexp0]; exact hp1, fun s hs' => by rw [hexp0]; exact hlt8 s hs'⟩

/-! ### Every cut -/

theorem inv_of_viewedAt {e : PlaneRay} (hg : e.generated) (v : ℝ) {ζ w : ℂ}
    (h : (e.viewedAt v).inv 0 (pt ζ) = pt w) :
    e.inv v (pt ζ) = pt ((Real.exp v : ℂ) * w) := by
  rw [N74_1Scale.inv_viewedAt v hg, Function.comp_apply, zero_add] at h
  induction hy : e.inv v (pt ζ) using OnePoint.rec with
  | infty =>
    rw [hy] at h
    exact absurd h.symm (OnePoint.coe_ne_infty w)
  | coe z =>
    rw [hy] at h
    have hz : ((Real.exp (-v) : ℝ) : ℂ) * z = w := OnePoint.coe_injective h
    rw [← hz, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
      Complex.ofReal_one, one_mul]
    rfl

theorem spread_of_viewedAt {e : PlaneRay} (hg : e.generated) (v : ℝ) {d a b : ℝ}
    (h : Spread (e.viewedAt v) 0 d a b) : Spread e v d a b := by
  obtain ⟨φ₁, h₁, φ₂, h₂, w₁, w₂, hw₁, hw₂, hd⟩ := h
  refine ⟨φ₁, h₁, φ₂, h₂, _, _, inv_of_viewedAt hg v hw₁, inv_of_viewedAt hg v hw₂, ?_⟩
  rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos v).le]
  rw [Real.exp_zero, mul_one] at hd
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left hd (Real.exp_pos v).le

theorem cut_of_viewedAt {e : PlaneRay} (hg : e.generated) (v : ℝ) {d α β θ : ℝ}
    (h : ArcCut (e.viewedAt v) 0 d α β θ) : ArcCut e v d α β θ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, sp, h8, h9, h10, h11⟩ := h
  have hev := Real.exp_pos v
  have hη : ∀ s, (e.viewedAt v).η s = ((Real.exp (-v) : ℝ) : ℂ) * e.η (s + v) := fun s => rfl
  have hnη : ∀ s, ‖(e.viewedAt v).η s‖ = Real.exp (-v) * ‖e.η (s + v)‖ := fun s => by
    rw [hη, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hsc : ∀ x : ℝ, Real.exp (-v) * x = Real.exp 0 / 8 ↔ x = Real.exp v / 8 := fun x => by
    rw [Real.exp_zero, Real.exp_neg]
    constructor <;> intro h <;> field_simp at h ⊢ <;> linarith
  have hsc' : ∀ x : ℝ, Real.exp (-v) * x < Real.exp 0 / 8 ↔ x < Real.exp v / 8 := fun x => by
    rw [Real.exp_zero, Real.exp_neg, ← div_eq_inv_mul, div_lt_iff₀ hev]
    constructor <;> intro h <;> linarith
  have hpt : ∀ ζ, (e.viewedAt v).inv 0 (pt ζ) = pt ((e.viewedAt v).η sp) →
      e.inv v (pt ζ) = pt (e.η (sp + v)) := fun ζ h => by
    rw [inv_of_viewedAt hg v h, hη, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add,
      add_neg_cancel, Real.exp_zero, Complex.ofReal_one, one_mul]
  refine ⟨h1, h2, h3, by rw [h4, N74_1Scale.seed_viewedAt hg, zero_add],
    spread_of_viewedAt hg v h5, spread_of_viewedAt hg v h6, fun φ hφ => ?_,
    ⟨sp + v, hpt _ h8, hpt _ h9, (hsc _).1 (by rw [← hnη]; exact h10), fun s hs' => ?_⟩⟩
  swap
  · have := h11 (s - v) (by linarith)
    rw [hnη, sub_add_cancel] at this
    exact (hsc' _).1 this
  obtain ⟨w, hw, hwn, hwu⟩ := h7 φ hφ
  refine ⟨_, inv_of_viewedAt hg v hw, ?_, fun u hu => ?_⟩
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hev.le]
    rw [Real.exp_zero] at hwn
    calc Real.exp v * ‖w‖ ≤ Real.exp v * (1 / 8) := mul_le_mul_of_nonneg_left hwn hev.le
      _ = Real.exp v / 8 := by ring
  · have := hwu (u - v) (by linarith)
    rw [Real.exp_zero, mul_one] at this
    have hη : (e.viewedAt v).η (u - v) = ((Real.exp (-v) : ℝ) : ℂ) * e.η u := by
      show ((Real.exp (-v) : ℝ) : ℂ) * e.η (u - v + v) = _
      rw [sub_add_cancel]
    rw [hη] at this
    have heq : e.η u - (Real.exp v : ℂ) * w =
        ((Real.exp v : ℝ) : ℂ) * (((Real.exp (-v) : ℝ) : ℂ) * e.η u - w) := by
      rw [mul_sub, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel,
        Real.exp_zero, Complex.ofReal_one, one_mul]
    rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hev.le, mul_comm d]
    exact mul_le_mul_of_nonneg_left this hev.le

/-- **The arc of every cut**, uniformly over the family, at the scale of the cut. -/
theorem arc_cut (B : Set Curve) (hB : @IsCompact Curve IGBlueprint.curveTopology B)
    (hsB : B ⊆ properCurves ∩ {c | c.Simple}) :
    ∃ d > (0 : ℝ), ∀ v : ℝ, ∀ e : PlaneRay, e.generated →
      Tendsto e.η atTop (Bornology.cobounded ℂ) → e.path.map (dilation (Real.exp (-v))) ∈ B →
      ∃ α β θ : ℝ, ArcCut e v d α β θ := by
  obtain ⟨d, hd, h⟩ := cut_zero B hB hsB
  refine ⟨d, hd, fun v e hg ht heB => ?_⟩
  rw [← N74_1Scale.viewedAt_path hg ht v] at heB
  obtain ⟨α, β, θ, hc⟩ := h (e.viewedAt v) (N74_1Scale.viewedAt_generated v hg)
    (N74_1Scale.transient_viewedAt ht v) heB
  exact ⟨α, β, θ, cut_of_viewedAt hg v hc⟩

/-- **`ArcGeomAt` from `ArcCut`** when the centre of the chart is at distance at least
`(1/8 + d) · exp v` from `0`. -/
theorem geomAt_of_cut {e : PlaneRay} {G : SphereMap} {v d α β θ : ℝ} (h : ArcCut e v d α β θ)
    (hG : ∀ g, G (pt 0) = pt g → (1 / 8 + d) * Real.exp v ≤ ‖g‖) : ArcGeomAt e G v d α β θ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, -⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, fun φ hφ => ?_⟩
  obtain ⟨w, hw, hwn, hwu⟩ := h7 φ hφ
  refine ⟨w, hw, hwu, fun g hg => ?_⟩
  have := hG g hg
  have := norm_sub_norm_le g w
  linarith

/-! ### The first radius point of the path -/

/-- **The first radius point of the path is the first hit of the ray.** -/
theorem first_eq {e : PlaneRay} (hg : e.generated) (ht : Tendsto e.η atTop (Bornology.cobounded ℂ))
    (hs : e.path.Simple) (hA : e.path ∈ properCurves) {r sp : ℝ} (hr : 0 < r)
    (hsp : ‖e.η sp‖ = r) (hlt : ∀ s < sp, ‖e.η s‖ < r) :
    e.path.run (e.path.firstRadius r) = pt (e.η sp) := by
  set A := e.path with hAdef
  set τP := A.firstRadius r with hτP
  obtain ⟨hτ, hτr⟩ := N74_1Access.firstRadius_mem hA hr
  obtain ⟨zP, hzPn, hzP⟩ := hτr
  have hzPr : ‖zP‖ = r := hzPn
  rcases N74_1Chart.mem_path_trace hg ht (y := A.run τP) ⟨τP, Ioo_subset_Icc_self hτ, rfl⟩ with
    h | h | ⟨s, hs'⟩
  · rw [← hzP] at h; exact absurd h (OnePoint.coe_ne_infty zP)
  · rw [← hzP] at h
    rw [OnePoint.coe_injective h, norm_zero] at hzPr; linarith
  rw [← hzP] at hs' ⊢
  have hzs : zP = e.η s := OnePoint.coe_injective hs'
  rw [hzs] at hzPr ⊢
  have hss : sp ≤ s := by
    by_contra h
    push Not at h
    have := hlt s h
    linarith
  rcases hss.eq_or_lt with h | hlt'
  · rw [h]
  exfalso
  -- the arc of the path up to the first radius time
  set K := A.run '' Icc 0 τP with hK
  have hKp : pole ∉ K := by
    rintro ⟨t, ht', hte⟩
    exact N74_1Access.run_ne_pole hA ⟨ht'.1, ht'.2.trans_lt hτ.2⟩ hte
  have hKc : IsCompact K := isCompact_Icc.image (N74_1Full.continuous_run (A := A))
  set C := pt ⁻¹' K with hC
  have hCimg : pt '' C = K := image_preimage_eq_of_subset fun y hy => by
    induction y using OnePoint.rec with
    | infty => exact absurd hy hKp
    | coe z => exact ⟨z, rfl⟩
  have hCc : IsPreconnected C := by
    rw [← OnePoint.isOpenEmbedding_coe.isInducing.isPreconnected_image]
    show IsPreconnected (pt '' C)
    rw [hCimg]
    exact isPreconnected_Icc.image _ (N74_1Full.continuous_run (A := A)).continuousOn
  obtain ⟨U, hU⟩ : ∃ U, ∀ s' ≥ U, pt (e.η s') ∉ K := by
    have hpole : Tendsto (fun s' => pt (e.η s')) atTop (𝓝 pole) :=
      N74_1Ray.tendsto_pt_cobounded.comp ht
    exact eventually_atTop.1 (hpole.eventually (hKc.isClosed.isOpen_compl.mem_nhds hKp))
  set U' := max U s with hU'
  have hCsub : C ⊆ N74_1Ray.arcFun e U' '' Icc 0 1 := by
    rw [N74_1Ray.image_arcFun]
    intro z hz
    have hzK : pt z ∈ K := hz
    obtain ⟨t, ht', hte⟩ := hzK
    rcases N74_1Chart.mem_path_trace hg ht (y := pt z) ⟨t, ⟨ht'.1, ht'.2.trans hτ.2.le⟩, hte⟩
      with h | h | ⟨s', hs''⟩
    · exact absurd h (OnePoint.coe_ne_infty z)
    · rw [OnePoint.coe_injective h]; exact N74_1Ray.zero_mem_trace e U'
    · rw [OnePoint.coe_injective hs'']
      refine mem_insert_of_mem _ ⟨s', show s' ≤ U' from ?_, rfl⟩
      by_contra hlt''
      push Not at hlt''
      exact hU s' ((le_max_left U s).trans hlt''.le) (hs'' ▸ hz)
  have hexp : ∀ x ≤ U', Real.exp (x - U') ∈ Icc (0 : ℝ) 1 := fun x hx =>
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by linarith)⟩
  have h0C : N74_1Ray.arcFun e U' 0 ∈ C := by
    show pt (N74_1Ray.arcFun e U' 0) ∈ K
    have : N74_1Ray.arcFun e U' 0 = 0 := by simp [N74_1Ray.arcFun]
    rw [this, ← hA.1]
    exact ⟨0, ⟨le_rfl, hτ.1.le⟩, rfl⟩
  have hsC : N74_1Ray.arcFun e U' (Real.exp (s - U')) ∈ C := by
    show pt _ ∈ K
    rw [arcFun_exp, ← hs']
    exact ⟨τP, ⟨hτ.1.le, le_rfl⟩, hzP.symm⟩
  have hspC := mem_of_between (c := Real.exp (sp - U')) (N74_1Ray.continuousOn_arcFun hg U')
    (N74_1Ray.injOn_arcFun hg ht hs U') hCsub hCc ⟨le_rfl, zero_le_one⟩
    (hexp s (le_max_right U s)) (Real.exp_pos _).le (Real.exp_le_exp.2 (by linarith)) h0C hsC
  rw [arcFun_exp] at hspC
  obtain ⟨t', ht', hte'⟩ := (show pt (e.η sp) ∈ K from hspC)
  have ht'ne : t' ≠ τP := by
    intro h
    rw [h, ← hzP, hzs] at hte'
    have := N74_1Ray.injective_eta hg ht hs (OnePoint.coe_injective hte').symm
    linarith
  have hle : τP ≤ t' := by
    show sInf (insert 1 {t ∈ unitInterval | A.run t ∈ radiusSet r}) ≤ t'
    refine csInf_le ⟨0, ?_⟩ (mem_insert_of_mem _ ⟨⟨ht'.1, ht'.2.trans hτ.2.le⟩, ?_⟩)
    · rintro x (rfl | hx)
      · exact zero_le_one
      · exact hx.1.1
    · rw [hte']; exact ⟨_, show ‖e.η sp‖ = r from hsp, rfl⟩
  exact ht'ne (le_antisymm ht'.2 hle)

/-- **The ends of the arc of a cut are the first radius point** of radius `exp v / 8` of the path
(the point `p` of `N74_1Chart.ChartData` for `v = -n`). -/
theorem ends_first {e : PlaneRay} (hg : e.generated)
    (ht : Tendsto e.η atTop (Bornology.cobounded ℂ)) (hs : e.path.Simple)
    (hA : e.path ∈ properCurves) {v d α β θ : ℝ} (h : ArcCut e v d α β θ) :
    e.inv v (pt (cis α)) = e.path.run (e.path.firstRadius (Real.exp v / 8)) ∧
      e.inv v (pt (cis β)) = e.path.run (e.path.firstRadius (Real.exp v / 8)) := by
  obtain ⟨-, -, -, -, -, -, -, sp, h1, h2, h3, h4⟩ := h
  rw [first_eq hg ht hs hA (by positivity) h3 h4]
  exact ⟨h1, h2⟩

/-! ### A uniform centre for the chart -/

/-- **A uniform centre.** For a compact family of simple curves and any `ρ₀`, every curve of the
family has a point `y` with `ρ₀ ≤ ‖y‖ ≤ R` at chordal distance at least `r` from its trace. -/
theorem exists_centre (B : Set Curve) (hB : @IsCompact Curve IGBlueprint.curveTopology B)
    (hsB : ∀ A ∈ B, A.Simple) (ρ₀ : ℝ) :
    ∃ R r : ℝ, 0 < r ∧ ∀ A ∈ B, ∃ y : ℂ, ρ₀ ≤ ‖y‖ ∧ ‖y‖ ≤ R ∧ ∀ x ∈ A.trace, r ≤ dist x (pt y) := by
  by_contra hcon
  push Not at hcon
  have hex : ∀ k : ℕ, ∃ A ∈ B, ∀ y : ℂ, ρ₀ ≤ ‖y‖ → ‖y‖ ≤ k → ∃ x ∈ A.trace,
      dist x (pt y) < 1 / ((k : ℝ) + 1) := fun k => hcon k _ (by positivity)
  choose A hA hAy using hex
  obtain ⟨A₀, hA₀, φ, hφ, hlim⟩ := N74_1Scale.exists_subseq hB hA
  -- a point off the limit trace
  obtain ⟨y₀, hy₀n, hy₀⟩ : ∃ y₀ : ℂ, ρ₀ ≤ ‖y₀‖ ∧ pt y₀ ∉ A₀.trace := by
    by_contra h
    push Not at h
    set U : Set Sph := pt '' {z : ℂ | |ρ₀| < ‖z‖} with hU
    have hUo : IsOpen U := OnePoint.isOpenEmbedding_coe.isOpenMap _
      (isOpen_lt continuous_const continuous_norm)
    have hUs : U ⊆ A₀.trace := by
      rintro _ ⟨z, hz, rfl⟩
      exact h z ((le_abs_self ρ₀).trans (le_of_lt hz))
    have hne : U.Nonempty := ⟨pt ((|ρ₀| + 1 : ℝ) : ℂ), _, show |ρ₀| < ‖((|ρ₀| + 1 : ℝ) : ℂ)‖ by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith, rfl⟩
    have := interior_maximal hUs hUo
    rw [N74_1Full.interior_trace (hsB A₀ hA₀)] at this
    obtain ⟨x, hx⟩ := hne
    exact this hx
  have hcl : IsClosed A₀.trace := N74_1Full.isCompact_trace.isClosed
  have hne : A₀.trace.Nonempty := ⟨A₀.run 0, 0, unitInterval.zero_mem, rfl⟩
  have hr₀ : 0 < infDist (pt y₀) A₀.trace := (hcl.notMem_iff_infDist_pos hne).1 hy₀
  set r₀ := infDist (pt y₀) A₀.trace with hr₀def
  -- matchings
  have hmc : Tendsto (fun k => matchCost (A (φ k)).rep A₀.rep) atTop (𝓝 0) := by
    simpa only [N74_1Mod.matchCost_rep] using hlim
  obtain ⟨E, ε, hε, hE⟩ := N74_1Prefix.exists_matchings hmc
  have h1 : ∀ᶠ k in atTop, ε k < r₀ / 2 := hε.eventually (gt_mem_nhds (half_pos hr₀))
  have h2 : ∀ᶠ k : ℕ in atTop, ‖y₀‖ ≤ (φ k : ℝ) := by
    obtain ⟨m, hm⟩ := exists_nat_ge ‖y₀‖
    filter_upwards [eventually_ge_atTop m] with k hk
    exact hm.trans (by exact_mod_cast hk.trans (hφ.id_le k))
  have h3 : ∀ᶠ k : ℕ in atTop, 1 / ((φ k : ℝ) + 1) < r₀ / 2 := by
    have : Tendsto (fun k : ℕ => 1 / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
    exact this.eventually (gt_mem_nhds (half_pos hr₀))
  obtain ⟨k, hk1, hk2, hk3⟩ := (h1.and (h2.and h3)).exists
  obtain ⟨x, ⟨t, ht, rfl⟩, hx⟩ := hAy (φ k) y₀ hy₀n hk2
  set u : unitInterval := ⟨t, ht⟩
  have hxu : (A (φ k)).run t = (A (φ k)).rep u := N17_2Chart.run_coe _ u
  have hx' : A₀.rep (E k u) ∈ A₀.trace := ⟨E k u, (E k u).2, N17_2Chart.run_coe _ _⟩
  have hd1 : dist ((A (φ k)).rep u) (A₀.rep (E k u)) ≤ ε k :=
    (dist_le_sdist _ _).trans (hE k u)
  have hd2 := infDist_le_dist_of_mem (x := pt y₀) hx'
  have hd3 := dist_triangle (pt y₀) ((A (φ k)).rep u) (A₀.rep (E k u))
  rw [hxu] at hx
  rw [dist_comm] at hx
  linarith

/-! ### `ArcGeom` from the chart and its accesses -/

/-- What `ArcGeom` needs beyond the arcs of the two cuts: a chart of the complement of the whole
trace with a far centre, its four accesses, uniformly separated, and the limits of the chart
transitions at the ends of the two arcs (the accesses of `p` in either order). -/
def ChartAcc (B : Set Curve) (d : ℝ) : Prop :=
  ∃ c > (0 : ℝ), ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ e : PlaneRay,
    e.generated → Tendsto e.η atTop (Bornology.cobounded ℂ) → e.path.Simple →
    e.path.map (dilation (Real.exp n)) ∈ B →
    e.path.map (dilation (Real.exp (-(n : ℝ)))) ∈ B →
    ∀ α β θ α' β' θ' : ℝ, ArcCut e (-(n : ℝ)) d α β θ → ArcCut e n d α' β' θ' →
    ∃ (G : SphereMap) (p₁ p₂ b₁ b₂ : ℂ), N74_1Chart.ChartData e n G p₁ p₂ b₁ b₂ ∧
      c ≤ ‖b₁ - b₂‖ ∧ c ≤ ‖p₁ - b₁‖ ∧ c ≤ ‖p₂ - b₂‖ ∧
      (∀ g, G (pt 0) = pt g → (1 / 8 + d) * Real.exp n ≤ ‖g‖) ∧
      ((Tendsto (localCoord (InverseOn G disc ∘ e.inv (-(n : ℝ)))) (𝓝[D] (cis α)) (𝓝 p₁) ∧
        Tendsto (localCoord (InverseOn G disc ∘ e.inv (-(n : ℝ)))) (𝓝[D] (cis β)) (𝓝 p₂)) ∨
       (Tendsto (localCoord (InverseOn G disc ∘ e.inv (-(n : ℝ)))) (𝓝[D] (cis α)) (𝓝 p₂) ∧
        Tendsto (localCoord (InverseOn G disc ∘ e.inv (-(n : ℝ)))) (𝓝[D] (cis β)) (𝓝 p₁))) ∧
      ∃ q₁ q₂ : ℂ,
        Tendsto (localCoord (InverseOn G disc ∘ e.inv n)) (𝓝[D] (cis α')) (𝓝 q₁) ∧
        Tendsto (localCoord (InverseOn G disc ∘ e.inv n)) (𝓝[D] (cis β')) (𝓝 q₂) ∧
        c ≤ ‖q₁ - q₂‖

/-- **`ArcGeom` from `ChartAcc`.** -/
theorem arcGeom_of_chart (B : Set Curve) (hB : @IsCompact Curve IGBlueprint.curveTopology B)
    (hsB : B ⊆ properCurves ∩ {c | c.Simple}) (hC : ∀ d > (0 : ℝ), ChartAcc B d) : ArcGeom B := by
  obtain ⟨d, hd, hcut⟩ := arc_cut B hB hsB
  obtain ⟨c, hc, N, hN⟩ := hC d hd
  refine ⟨d, hd, c, hc, N, fun n hn e hg ht hs h1 h2 => ?_⟩
  obtain ⟨α, β, θ, hcs⟩ := hcut (-(n : ℝ)) e hg ht (by rwa [neg_neg])
  obtain ⟨α', β', θ', hct⟩ := hcut n e hg ht h2
  obtain ⟨G, p₁, p₂, b₁, b₂, hCD, hc1, hc2, hc3, hg0, htp, q₁, q₂, hq1, hq2, hq⟩ :=
    hN n hn e hg ht hs h1 h2 α β θ α' β' θ' hcs hct
  refine ⟨G, p₁, p₂, b₁, b₂, hCD, hc1, hc2, hc3, ⟨α, β, θ, geomAt_of_cut hcs fun g hgG => ?_,
    htp⟩, ⟨α', β', θ', geomAt_of_cut hct hg0, q₁, q₂, hq1, hq2, hq⟩⟩
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  exact le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by positivity))
    (hg0 g hgG)

end IGBlueprint.Lib.N74_1Cut

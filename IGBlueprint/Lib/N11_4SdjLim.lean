import IGBlueprint.Lib.N11_4SdjZig

/-!
# Node 11.4: a compact family of simple curves does not need the rest of a path

`short_core`: `K` is a compact family of simple curves. If every path which goes on from `F` after the time `b` by a thin zigzag has an
initial part in `K`, then so has `F` up to the time `b`: else the limit of the zigzags would be a member of `K` which is not simple.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N11_4Sdj

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4Rdn

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

local notation "I" => unitInterval

variable {G : ℕ → ℝ → Sph} {F : ℝ → Sph} {s : ℕ → ℝ} {s₀ θ : ℝ} {K : Set Curve}

/-- Uniform convergence on `[0,1]`. -/
def Cvg (G : ℕ → ℝ → Sph) (F : ℝ → Sph) : Prop := ∀ ε > 0, ∀ᶠ n in atTop, ∀ u ∈ I, dist (G n u) (F u) < ε

theorem pt_lim (hF : ContinuousOn F I) (h : Cvg G F) (hs : ∀ n, s n ∈ I) (h0 : s₀ ∈ I) (hl : Tendsto s atTop (𝓝 s₀)) :
    Tendsto (fun n => G n (s n)) atTop (𝓝 (F s₀)) := by
  refine Metric.tendsto_atTop'.2 fun ε hε => ?_
  have h1 : Tendsto (fun n => F (s n)) atTop (𝓝 (F s₀)) := (hF s₀ h0).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hl, .of_forall hs⟩)
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((h _ (half_pos hε)).and (h1.eventually (ball_mem_nhds _ (half_pos hε))))
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨h2, h3⟩ := hN n hn.le
  calc dist (G n (s n)) (F s₀) ≤ dist (G n (s n)) (F (s n)) + dist (F (s n)) (F s₀) := dist_triangle _ _ _
    _ < ε := by have := h2 _ (hs n); have h3 : dist (F (s n)) (F s₀) < ε / 2 := h3; linarith

/-- The initial parts converge. -/
theorem seg_lim (hG : ∀ n, ContinuousOn (G n) I) (hF : ContinuousOn F I) (h : Cvg G F) (hθ : θ ∈ I) (hs : ∀ n, s n ∈ I) (h0 : s₀ ∈ I)
    (hl : Tendsto s atTop (𝓝 s₀)) : Tendsto (fun n => seg (G n) θ (s n)) atTop (𝓝 (seg F θ s₀)) := by
  set r : ℕ → RawCurve := fun n => ⟨fun x => G n (θ + (s n - θ) * x), (seg_cont (hG n) hθ (hs n)).comp_continuous continuous_subtype_val Subtype.prop⟩
  set r₀ : RawCurve := ⟨fun x => F (θ + (s₀ - θ) * x), (seg_cont hF hθ h0).comp_continuous continuous_subtype_val Subtype.prop⟩
  have e : ∀ n, seg (G n) θ (s n) = Curve.ofRaw (r n) := fun n => N17_2Chart.ofFun_eq (p := r n) fun u => rfl
  have e₀ : seg F θ s₀ = Curve.ofRaw r₀ := N17_2Chart.ofFun_eq (p := r₀) fun u => rfl
  simp only [e, e₀]
  refine (CurveBorel.continuous_ofRaw.tendsto _).comp (Metric.tendsto_atTop'.2 fun ε hε => ?_)
  obtain ⟨δ, hδ, h1⟩ := Metric.uniformContinuousOn_iff.1 (isCompact_Icc.uniformContinuousOn_of_continuous hF) (ε / 4) (by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((h (ε / 4) (by positivity)).and (hl.eventually (ball_mem_nhds _ hδ)))
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨h2, h3⟩ := hN n hn.le
  have h3 : |s n - s₀| < δ := h3
  refine lt_of_le_of_lt ((ContinuousMap.dist_le (by positivity)).2 fun x => ?_) (half_lt_self hε)
  have m1 := mid_mem hθ (hs n) x.2
  have m2 := mid_mem hθ h0 x.2
  have h4 := h2 _ m1
  have h5 := h1 _ m1 _ m2 (by
    rw [Real.dist_eq, show θ + (s n - θ) * (x : ℝ) - (θ + (s₀ - θ) * x) = (s n - s₀) * x by ring, abs_mul, abs_of_nonneg x.2.1]
    exact (mul_le_of_le_one_right (abs_nonneg _) x.2.2).trans_lt h3)
  show dist (G n (θ + (s n - θ) * x)) (F (θ + (s₀ - θ) * x)) ≤ _
  linarith [dist_triangle (G n (θ + (s n - θ) * x)) (F (θ + (s n - θ) * x)) (F (θ + (s₀ - θ) * x))]

/-- What is asked of the time `s` of an initial part. -/
structure Cuts (K : Set Curve) (N N' : Set Sph) (F : ℝ → Sph) (θ s : ℝ) : Prop where
  mem : seg F θ s ∈ K
  off : F s ∉ N
  late : ∀ u ∈ Icc s 1, F u ∉ N'

/-- The clauses pass to the limit. -/
theorem cuts_lim (hK : IsClosed K) {N N' : Set Sph} (hN : IsOpen N) (hN' : IsOpen N') (hNN : N' ⊆ N) (hG : ∀ n, ContinuousOn (G n) I)
    (hF : ContinuousOn F I) (h : Cvg G F) (hθ : θ ∈ I) (hs : ∀ n, s n ∈ I) (h0 : s₀ ∈ I) (hl : Tendsto s atTop (𝓝 s₀))
    (hc : ∀ n, Cuts K N N' (G n) θ (s n)) : Cuts K N N' F θ s₀ := by
  have h1 : F s₀ ∉ N := hN.isClosed_compl.mem_of_tendsto (pt_lim hF h hs h0 hl) (.of_forall fun n => (hc n).off)
  refine ⟨hK.mem_of_tendsto (seg_lim hG hF h hθ hs h0 hl) (.of_forall fun n => (hc n).mem), h1, fun u hu => ?_⟩
  rcases hu.1.eq_or_lt with h2 | h2
  · rw [← h2]; exact fun h3 => h1 (hNN h3)
  · have hu' : u ∈ I := ⟨h0.1.trans hu.1, hu.2⟩
    refine hN'.isClosed_compl.mem_of_tendsto (pt_lim (s := fun _ => u) hF h (fun _ => hu') hu' tendsto_const_nhds) ?_
    filter_upwards [hl.eventually (gt_mem_nhds h2)] with n hn
    exact (hc n).late u ⟨hn.le, hu.2⟩

variable {t₁ t₂ : ℝ} {Γ : ℝ → ℝ → Sph} {ρ : ℝ → ℝ}

theorem Zig.path (Z : Zig F t₁ t₂ Γ ρ) {h : ℝ} (hh : h ∈ I) : ContinuousOn (Γ h) I :=
  Z.cont.comp (continuousOn_const.prodMk continuousOn_id) fun _ hu => ⟨hh, hu⟩

theorem Zig.limit (Z : Zig F t₁ t₂ Γ ρ) : ContinuousOn (fun u => F (ρ u)) I :=
  (Z.path I0).congr fun u _ => (Z.zero u).symm

theorem Zig.rI (Z : Zig F t₁ t₂ Γ ρ) (h1 : 0 ≤ t₁) (h2 : t₂ ≤ 1) : MapsTo ρ I I := fun u hu => by
  by_cases h : u ∈ Ioo t₁ t₂
  · have := Z.rm u (Ioo_subset_Icc_self h)
    exact ⟨h1.trans this.1, this.2.trans h2⟩
  · rw [Z.ro u h]; exact hu

/-- The paths converge. -/
theorem Zig.cvg (Z : Zig F t₁ t₂ Γ ρ) {h : ℕ → ℝ} (hh : ∀ n, h n ∈ I) (hl : Tendsto h atTop (𝓝 0)) : Cvg (fun n => Γ (h n)) fun u => F (ρ u) := by
  intro ε hε
  obtain ⟨δ, hδ, h1⟩ := Metric.uniformContinuousOn_iff.1 ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous Z.cont) ε hε
  filter_upwards [hl.eventually (ball_mem_nhds _ hδ)] with n hn u hu
  rw [← Z.zero u]
  refine h1 (h n, u) ⟨hh n, hu⟩ (0, u) ⟨I0, hu⟩ ?_
  rw [Prod.dist_eq, dist_self]
  exact max_lt hn hδ

/-- The limit is not simple once it has gone back. -/
theorem Zig.short (Z : Zig F t₁ t₂ Γ ρ) (iF : InjOn F I) (h1 : 0 ≤ t₁) (h2 : t₂ ≤ 1) (hθ : 0 ≤ θ) (hθ' : θ ≤ t₁) (h0 : s₀ ∈ I)
    (hs : (seg (fun u => F (ρ u)) θ s₀).Simple) : s₀ ≤ t₂ := by
  by_contra hn
  have hn := not_le.1 hn
  have t12 := Z.lt
  have hθI : θ ∈ I := ⟨hθ, by linarith⟩
  obtain ⟨a, b, a1, ab, b2, hab⟩ := Z.back
  obtain ⟨φ, f1, -, f3, -, -, -, f7⟩ := N11_1FinFin.clock_exists (seg_cont Z.limit hθI h0)
  have hd : 0 < s₀ - θ := by linarith
  have rI := Z.rI h1 h2
  have aI : a ∈ I := ⟨by linarith, by linarith⟩
  have bI : b ∈ I := ⟨by linarith, by linarith⟩
  -- a time before `a` with the place of `b`
  obtain ⟨c, hc, e⟩ : ∃ c ∈ Icc t₁ a, ρ c = ρ b := by
    refine intermediate_value_Icc a1.le (Z.rc.mono fun u hu => ⟨h1.trans hu.1, hu.2.trans aI.2⟩) ⟨?_, hab.le⟩
    rw [Z.ro t₁ fun h => lt_irrefl _ h.1]
    exact (Z.rm b ⟨by linarith, b2.le⟩).1
  set x : ℝ → ℝ := fun u => (u - θ) / (s₀ - θ) with hx
  have xI : ∀ u ∈ Icc θ s₀, x u ∈ I := fun u hu => ⟨div_nonneg (by linarith [hu.1]) hd.le, (div_le_one hd).2 (by linarith [hu.2])⟩
  have xm : ∀ {u v : ℝ}, u ≤ v → x u ≤ x v := fun huv => div_le_div_of_nonneg_right (by linarith) hd.le
  have key : ∀ u ∈ Icc θ s₀, (seg (fun u => F (ρ u)) θ s₀).run (φ (x u)) = F (ρ u) := fun u hu => by
    refine (f7 _ (xI u hu)).trans ?_
    show F (ρ (θ + (s₀ - θ) * ((u - θ) / (s₀ - θ)))) = _
    rw [mul_div_cancel₀ _ hd.ne', add_sub_cancel]
  have ma : a ∈ Icc θ s₀ := ⟨by linarith, by linarith⟩
  have mb : b ∈ Icc θ s₀ := ⟨by linarith, by linarith⟩
  have mc : c ∈ Icc θ s₀ := ⟨by linarith [hc.1], by linarith [hc.2]⟩
  have e1 : φ (x c) = φ (x b) := hs (f3 (xI c mc)) (f3 (xI b mb)) (by rw [key c mc, key b mb, e])
  have e2 : φ (x a) = φ (x b) := le_antisymm (f1 (xI a ma) (xI b mb) (xm ab.le)) (e1 ▸ f1 (xI c mc) (xI a ma) (xm hc.2))
  have e3 : F (ρ a) = F (ρ b) := by rw [← key a ma, ← key b mb, e2]
  exact hab.ne' (iF (rI aI) (rI bI) e3)

/-- One zigzag. -/
theorem zig_step (hK : IsClosed K) (sK : ∀ c ∈ K, c.Simple) {N N' W : Set Sph} (hN : IsOpen N) (hN' : IsOpen N') (hNN : N' ⊆ N) (hW : IsOpen W)
    (iF : InjOn F I) (Z : Zig F t₁ t₂ Γ ρ) (h1 : 0 ≤ t₁) (h2 : t₂ ≤ 1) (hθ : 0 ≤ θ) (hθ' : θ ≤ t₁)
    (far : ∀ u ∈ Icc t₁ 1, F u ∈ W)
    (all : ∀ h ∈ Ioc (0 : ℝ) 1, (∀ u ∈ Icc t₁ 1, Γ h u ∈ W) → ∃ s ∈ Icc θ 1, Cuts K N N' (Γ h) θ s) :
    ∃ s ∈ Icc θ t₂, Cuts K N N' (fun u => F (ρ u)) θ s := by
  have hθI : θ ∈ I := ⟨hθ, by linarith [Z.lt]⟩
  set h : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hh
  have hpos : ∀ n, h n ∈ Ioc (0 : ℝ) 1 := fun n => ⟨by positivity, (div_le_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
  have hI : ∀ n, h n ∈ I := fun n => ⟨(hpos n).1.le, (hpos n).2⟩
  have C := Z.cvg hI tendsto_one_div_add_atTop_nhds_zero_nat
  -- the zigzags stay in `W`
  have hcomp : IsCompact ((fun u => F (ρ u)) '' Icc t₁ 1) := isCompact_Icc.image_of_continuousOn (Z.limit.mono fun u hu => ⟨h1.trans hu.1, hu.2⟩)
  obtain ⟨ε, hε, hsub⟩ := hcomp.exists_thickening_subset_open hW (by
    rintro _ ⟨u, hu, rfl⟩
    refine far _ ?_
    by_cases h3 : u ∈ Ioo t₁ t₂
    · have := Z.rm u (Ioo_subset_Icc_self h3); exact ⟨this.1, this.2.trans h2⟩
    · rw [Z.ro u h3]; exact hu)
  obtain ⟨m, hm⟩ := eventually_atTop.1 (C ε hε)
  have ex : ∀ n, ∃ s ∈ Icc θ 1, Cuts K N N' (Γ (h (n + m))) θ s := fun n => all _ (hpos _) fun u hu =>
    hsub (mem_thickening_iff.2 ⟨_, ⟨u, hu, rfl⟩, hm _ (Nat.le_add_left _ _) u ⟨h1.trans hu.1, hu.2⟩⟩)
  choose s hs hc using ex
  obtain ⟨s₀, h0, ψ, hψ, hl⟩ := isCompact_Icc.tendsto_subseq hs
  have h0I : s₀ ∈ I := ⟨hθ.trans h0.1, h0.2⟩
  have C' : Cvg (fun n => Γ (h (ψ n + m))) fun u => F (ρ u) := fun ε hε =>
    ((tendsto_add_atTop_nat m).comp hψ.tendsto_atTop).eventually (C ε hε)
  have R := cuts_lim hK hN hN' hNN (fun n => Z.path (hI _)) Z.limit C' hθI (fun n => ⟨hθ.trans (hs (ψ n)).1, (hs (ψ n)).2⟩) h0I hl fun n => hc (ψ n)
  exact ⟨s₀, ⟨h0.1, Z.short iF h1 h2 hθ hθ' h0I (sK _ R.mem)⟩, R⟩

/-- **An initial part in the family ends before the time `b`.** -/
theorem short_core (hK : IsClosed K) (sK : ∀ c ∈ K, c.Simple) {N N' W : Set Sph} (hN : IsOpen N) (hN' : IsOpen N') (hNN : N' ⊆ N)
    (hW : IsOpen W) (hF : ContinuousOn F I) (iF : InjOn F I) {b : ℝ} (hθ : 0 ≤ θ) (hb : b ∈ Ico θ 1) (far : ∀ u ∈ Icc b 1, F u ∈ W)
    (zig : ∀ lo hi : ℝ, 0 ≤ lo → lo < hi → hi ≤ 1 → ∃ t₁ t₂ Γ ρ, lo < t₁ ∧ t₂ < hi ∧ Zig F t₁ t₂ Γ ρ)
    (all : ∀ t₁ t₂ Γ ρ, b < t₁ → t₂ < 1 → Zig F t₁ t₂ Γ ρ → ∀ h ∈ Ioc (0 : ℝ) 1, (∀ u ∈ Icc t₁ 1, Γ h u ∈ W) →
      ∃ s ∈ Icc θ 1, Cuts K N N' (Γ h) θ s) :
    ∃ s ∈ Icc θ b, Cuts K N N' F θ s := by
  have hb0 : 0 ≤ b := hθ.trans hb.1
  have hθI : θ ∈ I := ⟨hθ, hb.1.trans hb.2.le⟩
  have ex : ∀ n : ℕ, ∃ (ρ : ℝ → ℝ) (s : ℝ), ContinuousOn (fun u => F (ρ u)) I ∧ (∀ u ∈ I, ρ u ∈ I ∧ |ρ u - u| ≤ 1 / ((n : ℝ) + 1)) ∧
      s ∈ Icc θ (b + 1 / ((n : ℝ) + 1)) ∧ s ∈ I ∧ Cuts K N N' (fun u => F (ρ u)) θ s := fun n => by
    have hp : 0 < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨t₁, t₂, Γ, ρ, h1, h2, Z⟩ := zig b (min 1 (b + 1 / ((n : ℝ) + 1))) hb0 (lt_min hb.2 (by linarith)) (min_le_left _ _)
    have h3 := h2.trans_le (min_le_left _ _)
    have h4 := h2.trans_le (min_le_right _ _)
    have t12 := Z.lt
    obtain ⟨s, hs, hc⟩ := zig_step hK sK hN hN' hNN hW iF Z (hb0.trans h1.le) h3.le hθ (hb.1.trans h1.le)
      (fun u hu => far u ⟨h1.le.trans hu.1, hu.2⟩) (all _ _ _ _ h1 h3 Z)
    refine ⟨ρ, s, Z.limit, fun u hu => ⟨Z.rI (hb0.trans h1.le) h3.le hu, ?_⟩, ⟨hs.1, by linarith [hs.2]⟩, ⟨hθ.trans hs.1, by linarith [hs.2]⟩, hc⟩
    by_cases h5 : u ∈ Ioo t₁ t₂
    · have := Z.rm u (Ioo_subset_Icc_self h5)
      rw [abs_le]; constructor <;> linarith [this.1, this.2, h5.1, h5.2]
    · rw [Z.ro u h5, sub_self, abs_zero]; exact hp.le
  choose ρ s cρ hρ hs sI hc using ex
  obtain ⟨s₀, h0, ψ, hψ, hl⟩ := isCompact_Icc.tendsto_subseq sI
  have hlim := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have C : Cvg (fun n u => F (ρ (ψ n) u)) F := fun ε hε => by
    obtain ⟨δ, hδ, h1⟩ := Metric.uniformContinuousOn_iff.1 (isCompact_Icc.uniformContinuousOn_of_continuous hF) ε hε
    filter_upwards [(hlim.comp hψ.tendsto_atTop).eventually (gt_mem_nhds hδ)] with n hn u hu
    exact h1 _ (hρ _ u hu).1 _ hu ((hρ _ u hu).2.trans_lt hn)
  refine ⟨s₀, ⟨ge_of_tendsto' hl fun n => (hs (ψ n)).1, ?_⟩,
    cuts_lim hK hN hN' hNN (fun n => cρ _) hF C hθI (fun n => sI _) h0 hl fun n => hc (ψ n)⟩
  have h2 := (hlim.comp hψ.tendsto_atTop).const_add b
  rw [add_zero] at h2
  exact le_of_tendsto_of_tendsto' hl h2 fun n => (hs (ψ n)).2

end IGBlueprint.Lib.N11_4Sdj

end

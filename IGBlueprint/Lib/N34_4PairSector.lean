import IGBlueprint.Lib.N27_4_FixedRead
import IGBlueprint.Lib.N28_2FinPerLand
import IGBlueprint.Lib.N28_2P2bInlay

/-!
# Node 34.4, hypothesis PairDir, local part
At the first contact of a second curve `β` with a first curve `α`, let a conformal half-disk have
the future of `α` on one side and the past of `β` on the other, with `β` going on inside. Then every
landing chart of `β` there has the future of `α` ahead.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N34_4

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_2FinPer (cellOf Lands Ahead)
open IGBlueprint.Lib.N28_2P2b

/-- The inverse of an injective continuous map of a compact set is continuous. -/
theorem invOn_cont {f : ℂ → ℂ} {K : Set ℂ} (hK : IsCompact K) (hf : ContinuousOn f K) (hi : InjOn f K) :
    ContinuousOn (Function.invFunOn f K) (f '' K) := by
  rw [continuousOn_iff_isClosed]
  intro C hC
  refine ⟨f '' (C ∩ K), ((hK.inter_left hC).image_of_continuousOn (hf.mono inter_subset_right)).isClosed, ?_⟩
  ext w
  constructor
  · rintro ⟨h1, z, hz, rfl⟩
    rw [mem_preimage, hi.leftInvOn_invFunOn hz] at h1
    exact ⟨⟨z, ⟨h1, hz⟩, rfl⟩, z, hz, rfl⟩
  · rintro ⟨⟨z, ⟨hzC, hz⟩, rfl⟩, -⟩
    refine ⟨?_, z, hz, rfl⟩
    rwa [mem_preimage, hi.leftInvOn_invFunOn hz]

theorem mem_clHalf {r : ℝ} (hr : 0 < r) {z : ℂ} (h1 : 0 ≤ z.im) (h2 : ‖z‖ ≤ r) : z ∈ closure (halfDisk r) := by
  have ht : Tendsto (fun e : ℝ => ((1 - e : ℝ) : ℂ) * z + (e : ℂ) * (Complex.I * ((r / 2 : ℝ) : ℂ)))
      (𝓝[>] 0) (𝓝 z) := by
    have hc : Continuous fun e : ℝ => ((1 - e : ℝ) : ℂ) * z + (e : ℂ) * (Complex.I * ((r / 2 : ℝ) : ℂ)) := by
      fun_prop
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
    simpa using this
  refine mem_closure_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with e he
  refine ⟨?_, ?_⟩
  · have e1 : (((1 - e : ℝ) : ℂ) * z + (e : ℂ) * (Complex.I * ((r / 2 : ℝ) : ℂ))).im
        = (1 - e) * z.im + e * (r / 2) := by
      rw [Complex.add_im, Complex.im_ofReal_mul, Complex.im_ofReal_mul, Complex.I_mul_im,
        Complex.ofReal_re]
    show 0 < (((1 - e : ℝ) : ℂ) * z + (e : ℂ) * (Complex.I * ((r / 2 : ℝ) : ℂ))).im
    rw [e1]
    have h3 : 0 ≤ (1 - e) * z.im := mul_nonneg (by linarith [he.2]) h1
    have h4 : 0 < e * (r / 2) := mul_pos he.1 (by linarith)
    linarith
  · rw [mem_ball_zero_iff]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
      Complex.norm_I, Real.norm_of_nonneg (by linarith [he.2] : (0:ℝ) ≤ 1 - e),
      Real.norm_of_nonneg he.1.le, Real.norm_of_nonneg (by linarith : (0:ℝ) ≤ r / 2), one_mul]
    have h3 : (1 - e) * ‖z‖ ≤ (1 - e) * r := mul_le_mul_of_nonneg_left h2 (by linarith [he.2])
    nlinarith [mul_pos he.1 hr]

theorem clHalf_sub {r : ℝ} {z : ℂ} (h : z ∈ closure (halfDisk r)) : 0 ≤ z.im ∧ ‖z‖ ≤ r := by
  have hc : IsClosed {z : ℂ | 0 ≤ z.im ∧ ‖z‖ ≤ r} :=
    (isClosed_le continuous_const Complex.continuous_im).inter (isClosed_le continuous_norm continuous_const)
  exact closure_minimal (t := {z : ℂ | 0 ≤ z.im ∧ ‖z‖ ≤ r})
    (fun w hw => ⟨le_of_lt hw.1, (mem_ball_zero_iff.1 hw.2).le⟩) hc h

theorem compact_clHalf (r : ℝ) : IsCompact (closure (halfDisk r)) :=
  (isBounded_ball.subset inter_subset_right).isCompact_closure

/-- A side of the diameter near the origin is covered by the curve which starts there. -/
theorem fill_side {f : ℂ → ℂ} {K : Set ℂ} (hK : IsCompact K) (hf : ContinuousOn f K) (hi : InjOn f K)
    (h0 : (0:ℂ) ∈ K) {γ : ℝ → ℂ} {x : ℝ → ℝ} {σ : Side} {c d : ℝ} (hcd : c ≠ d)
    (hγ : ContinuousOn γ (uIcc c d)) (hc : γ c = f 0)
    (h : ∀ u ∈ uIcc c d, u ≠ c → x u ∈ σ.ray ∧ (x u : ℂ) ∈ K ∧ f (x u) = γ u)
    {w : ℝ} (hw : w ∈ σ.ray) (hle : |w| ≤ |x d|) : ∃ u ∈ uIcc c d, u ≠ c ∧ f (w : ℂ) = γ u := by
  have hγm : MapsTo γ (uIcc c d) (f '' K) := fun u hu => by
    rcases eq_or_ne u c with rfl | hne
    · rw [hc]; exact mem_image_of_mem f h0
    · rw [← (h u hu hne).2.2]; exact mem_image_of_mem f (h u hu hne).2.1
  set φ : ℝ → ℝ := fun u => (Function.invFunOn f K (γ u)).re with hφ
  have hφc : ContinuousOn φ (uIcc c d) :=
    Complex.continuous_re.comp_continuousOn ((invOn_cont hK hf hi).comp hγ hγm)
  have h1 : φ c = 0 := by simp only [hφ, hc, hi.leftInvOn_invFunOn h0, Complex.zero_re]
  have h2 : ∀ u ∈ uIcc c d, u ≠ c → φ u = x u := fun u hu hne => by
    obtain ⟨-, h3, h4⟩ := h u hu hne
    simp only [hφ, ← h4, hi.leftInvOn_invFunOn h3, Complex.ofReal_re]
  have hd := h2 d right_mem_uIcc hcd.symm
  have hxd := (h d right_mem_uIcc hcd.symm).1
  have h3 : w ∈ uIcc (φ c) (φ d) := by
    rw [h1, hd, mem_uIcc]
    have hs : σ.sign = 1 ∨ σ.sign = -1 := by cases σ <;> simp [Side.sign]
    have hw' : 0 < σ.sign * w := hw
    have hx' : 0 < σ.sign * x d := hxd
    rcases hs with e | e <;> rw [e] at hw' hx'
    · rw [abs_of_pos (by linarith), abs_of_pos (by linarith)] at hle
      exact Or.inl ⟨by linarith, hle⟩
    · rw [abs_of_neg (by linarith), abs_of_neg (by linarith)] at hle
      exact Or.inr ⟨by linarith, by linarith⟩
  obtain ⟨u, hu, hu'⟩ := intermediate_value_uIcc hφc h3
  have hne : u ≠ c := fun e => by
    rw [e, h1] at hu'
    have hw' : 0 < σ.sign * w := hw
    rw [← hu', mul_zero] at hw'
    exact lt_irrefl _ hw'
  refine ⟨u, hu, hne, ?_⟩
  rw [h2 u hu hne] at hu'
  rw [← hu']; exact (h u hu hne).2.2

/-- A conformal half-disk at the first contact, with the future of `α` on one side and the past of `β`
on the other, and `β` going on inside. -/
structure Forward (α β : ℝ → ℂ) (s t s₀ s₁ t₀ : ℝ) (e : Side) (r : ℝ) (f : ℂ → ℂ) (x y : ℝ → ℝ) : Prop where
  pos : 0 < r
  cont : ContinuousOn f (closure (halfDisk r))
  inj : InjOn f (closure (halfDisk r))
  holo : DifferentiableOn ℂ f (halfDisk r)
  zero : f 0 = α s
  tx : Tendsto x (𝓝[>] s) (𝓝 0)
  ex : ∀ᶠ u in 𝓝[>] s, x u ∈ e.opp.ray ∧ f (x u) = α u
  ty : Tendsto y (𝓝[<] t) (𝓝 0)
  ey : ∀ᶠ v in 𝓝[<] t, y v ∈ e.ray ∧ f (y v) = β v
  off : ∀ z ∈ halfDisk r, f z ∉ α '' Ioc s₀ s₁ ∪ β '' Ioc t₀ t
  next : ∀ᶠ v in 𝓝[>] t, β v ∈ f '' closure (halfDisk r)

/-- **Every landing chart at the contact has the first curve ahead.** -/
theorem ahead_of_forward {α β : ℝ → ℂ} {s t s₀ s₁ t₀ t₁ : ℝ} {e : Side} {r : ℝ} {f : ℂ → ℂ} {x y : ℝ → ℝ}
    (hs : s ∈ Ioo s₀ s₁) (ht : t ∈ Ioo t₀ t₁) (heq : α s = β t)
    (hαc : ContinuousOn α (Icc s₀ s₁)) (hβc : ContinuousOn β (Icc t₀ t₁))
    (F : Forward α β s t s₀ s₁ t₀ e r f x y) :
    ∃ δ > 0, ∀ D : Set ℂ, D ⊆ Metric.ball (β t) δ → ∀ N : Nest, N.valid → ∀ (u : ℂ) (e' : Side) (χ : ℂ → ℂ),
      Lands D (α '' Ioc s₀ s₁ ∪ β '' Ioc t₀ t) u N e' β t χ →
      Ahead D (α '' Ioc s₀ s₁ ∪ β '' Ioc t₀ t) u N e' β t χ α s := by
  set K := closure (halfDisk r) with hKdef
  have hKc : IsCompact K := compact_clHalf r
  have h0K : (0:ℂ) ∈ K := mem_clHalf F.pos (by simp) (by simpa using F.pos.le)
  have hreal : ∀ w : ℝ, |w| < r → (w:ℂ) ∈ K := fun w hw =>
    mem_clHalf F.pos (by simp) (by rw [Complex.norm_real, Real.norm_eq_abs]; exact hw.le)
  set W := α '' Ioc s₀ s₁ ∪ β '' Ioc t₀ t with hWdef
  have hxr : ∀ᶠ u in 𝓝[>] s, |x u| < r := by
    filter_upwards [F.tx.eventually (Ioo_mem_nhds (show -r < 0 by linarith [F.pos]) F.pos)] with u hu
    exact abs_lt.2 ⟨hu.1, hu.2⟩
  have hyr : ∀ᶠ v in 𝓝[<] t, |y v| < r := by
    filter_upwards [F.ty.eventually (Ioo_mem_nhds (show -r < 0 by linarith [F.pos]) F.pos)] with v hv
    exact abs_lt.2 ⟨hv.1, hv.2⟩
  -- the two sides of the diameter near the origin
  have hx1 : ∀ᶠ u in 𝓝[>] s, x u ∈ e.opp.ray ∧ (x u : ℂ) ∈ K ∧ f (x u) = α u ∧ u ∈ Ioo s s₁ := by
    filter_upwards [F.ex, hxr, Ioo_mem_nhdsGT hs.2] with u h1 h2 h3
    exact ⟨h1.1, hreal _ h2, h1.2, h3⟩
  have hy1 : ∀ᶠ v in 𝓝[<] t, y v ∈ e.ray ∧ (y v : ℂ) ∈ K ∧ f (y v) = β v ∧ v ∈ Ioo t₀ t := by
    filter_upwards [F.ey, hyr, Ioo_mem_nhdsLT ht.1] with v h1 h2 h3
    exact ⟨h1.1, hreal _ h2, h1.2, h3⟩
  obtain ⟨u₁, hu₁, hIu⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hx1
  obtain ⟨v₁, hv₁, hIv⟩ := mem_nhdsLT_iff_exists_Ico_subset.1 hy1
  have hu₁s : s < u₁ := hu₁
  have hv₁t : v₁ < t := hv₁
  have hu₁m := hIu (right_mem_Ioc.2 hu₁s)
  have hv₁m := hIv (left_mem_Ico.2 hv₁t)
  have hne : ∀ (σ : Side) (w : ℝ), w ∈ σ.ray → 0 < |w| := fun σ w hw => by
    refine abs_pos.2 fun h => ?_
    have h' : 0 < σ.sign * w := hw
    rw [h, mul_zero] at h'
    exact lt_irrefl _ h'
  set a := min |x u₁| |y v₁| with ha
  have ha0 : 0 < a := lt_min (hne _ _ hu₁m.1) (hne _ _ hv₁m.1)
  have hW : ∀ w : ℝ, |w| < a → f w ∈ W := by
    intro w hw
    have hsgn : e.opp.sign = -e.sign := by cases e <;> simp [Side.sign, Side.opp]
    rcases lt_trichotomy (e.sign * w) 0 with h | h | h
    · have hwr : w ∈ e.opp.ray := show 0 < e.opp.sign * w by rw [hsgn]; linarith
      have hI : uIcc s u₁ = Icc s u₁ := uIcc_of_le hu₁s.le
      obtain ⟨u, hu, hus, hfu⟩ := fill_side (γ := α) (x := x) (c := s) (d := u₁) hKc F.cont F.inj h0K
        hu₁s.ne (by
          rw [hI]
          exact hαc.mono (Icc_subset_Icc hs.1.le hu₁m.2.2.2.2.le))
        F.zero.symm (fun u hu hus => by
          rw [hI] at hu
          have h' := hIu ⟨lt_of_le_of_ne hu.1 hus.symm, hu.2⟩
          exact ⟨h'.1, h'.2.1, h'.2.2.1⟩)
        hwr (hw.le.trans (min_le_left _ _))
      rw [hI] at hu
      have h' := hIu ⟨lt_of_le_of_ne hu.1 hus.symm, hu.2⟩
      exact Or.inl ⟨u, ⟨hs.1.trans h'.2.2.2.1, h'.2.2.2.2.le⟩, hfu.symm⟩
    · have hw0 : w = 0 := by
        have : e.sign ≠ 0 := by cases e <;> simp [Side.sign]
        exact (mul_eq_zero.1 h).resolve_left this
      rw [hw0, Complex.ofReal_zero, F.zero]
      exact Or.inl ⟨s, ⟨hs.1, hs.2.le⟩, rfl⟩
    · have hwr : w ∈ e.ray := h
      have hI : uIcc t v₁ = Icc v₁ t := uIcc_of_ge hv₁t.le
      obtain ⟨v, hv, hvt, hfv⟩ := fill_side (γ := β) (x := y) (c := t) (d := v₁) hKc F.cont F.inj h0K
        hv₁t.ne' (by
          rw [hI]
          exact hβc.mono (Icc_subset_Icc hv₁m.2.2.2.1.le ht.2.le))
        (by rw [F.zero, heq]) (fun v hv hvt => by
          rw [hI] at hv
          have h' := hIv ⟨hv.1, lt_of_le_of_ne hv.2 hvt⟩
          exact ⟨h'.1, h'.2.1, h'.2.2.1⟩)
        hwr (hw.le.trans (min_le_right _ _))
      rw [hI] at hv
      have h' := hIv ⟨hv.1, lt_of_le_of_ne hv.2 hvt⟩
      exact Or.inr ⟨v, ⟨h'.2.2.2.1, h'.2.2.2.2.le⟩, hfv.symm⟩
  -- the smaller half-disk
  set ρ := min a r / 2 with hρdef
  have hρ : 0 < ρ := half_pos (lt_min ha0 F.pos)
  have hρa : ρ < a := (half_lt_self (lt_min ha0 F.pos)).trans_le (min_le_left _ _)
  have hρr : ρ < r := (half_lt_self (lt_min ha0 F.pos)).trans_le (min_le_right _ _)
  set K' := closure (halfDisk ρ) with hK'def
  have hK'K : K' ⊆ K := closure_mono (inter_subset_inter_right _ (ball_subset_ball hρr.le))
  have hVsub : halfDisk ρ ⊆ halfDisk r := inter_subset_inter_right _ (ball_subset_ball hρr.le)
  have hVo : IsOpen (halfDisk ρ) := QuantumZipper.isOpen_H.inter isOpen_ball
  have hfd : DifferentiableOn ℂ f (halfDisk ρ) := F.holo.mono hVsub
  have hfi : InjOn f (halfDisk ρ) := F.inj.mono (hVsub.trans subset_closure)
  set U := f '' halfDisk ρ with hUdef
  have hUo : IsOpen U := QuantumZipper.CA.isOpen_image_of_injOn' hVo hfd hfi
  have hUW : ∀ z ∈ halfDisk ρ, f z ∉ W := fun z hz => F.off z (hVsub hz)
  set arc := K' ∩ sphere (0:ℂ) ρ with harc
  have harcK : arc ⊆ K := inter_subset_left.trans hK'K
  have harcc : IsClosed (f '' arc) :=
    (((compact_clHalf ρ).inter_right isClosed_sphere).image_of_continuousOn (F.cont.mono harcK)).isClosed
  have hp : β t ∈ (f '' arc)ᶜ := by
    rintro ⟨z, hz, hfz⟩
    have hz0 : z = 0 := F.inj (harcK hz) h0K (by rw [hfz, F.zero, heq])
    have := mem_sphere_zero_iff_norm.1 hz.2
    rw [hz0, norm_zero] at this
    exact hρ.ne this
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 harcc.isOpen_compl _ hp
  have hsplit : ∀ z ∈ K', f z ∈ ball (β t) δ → z ∈ halfDisk ρ ∨ (z.im = 0 ∧ |z.re| < a) := by
    intro z hz hb
    obtain ⟨h1, h2⟩ := clHalf_sub hz
    rcases h2.lt_or_eq with h3 | h3
    · rcases h1.lt_or_eq with h4 | h4
      · exact Or.inl ⟨h4, mem_ball_zero_iff.2 h3⟩
      · exact Or.inr ⟨h4.symm, (Complex.abs_re_le_norm z).trans_lt (h3.trans hρa)⟩
    · exact absurd (mem_image_of_mem f (show z ∈ arc from ⟨hz, mem_sphere_zero_iff_norm.2 h3⟩)) (hball hb)
  have hofre : ∀ z : ℂ, z.im = 0 → ((z.re : ℝ) : ℂ) = z := fun z h => Complex.ext rfl (by simp [h])
  refine ⟨δ, hδ, fun D hD N hN u e' χ hL => ?_⟩
  set g := Function.invFunOn f K with hg
  have hgf : ∀ z ∈ K, g (f z) = z := fun z hz => F.inj.leftInvOn_invFunOn hz
  have hgc : ContinuousOn g (f '' K) := invOn_cont hKc F.cont F.inj
  -- the cell lies in the image of the half-disk
  have hcs : cellOf D W u ⊆ D \ W := connectedComponentIn_subset _ _
  have htβ : ContinuousAt β t := hβc.continuousAt (Icc_mem_nhds ht.1 ht.2)
  have hβp : Tendsto β (𝓝[>] t) (𝓝 (β t)) := htβ.tendsto.mono_left nhdsWithin_le_nhds
  have hpK : β t ∈ f '' K := ⟨0, h0K, by rw [F.zero, heq]⟩
  have hgβ : Tendsto (fun v => g (β v)) (𝓝[>] t) (𝓝 0) := by
    have h1 := (hgc (β t) hpK).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hβp, F.next⟩)
    have h2 : g (β t) = 0 := by rw [← heq, ← F.zero]; exact hgf 0 h0K
    rw [h2] at h1
    exact h1
  have hcellU : cellOf D W u ⊆ U := by
    have h1 : ∀ᶠ v in 𝓝[>] t, ‖g (β v)‖ < ρ ∧ β v ∈ f '' K := by
      refine Filter.Eventually.and ?_ F.next
      filter_upwards [Metric.tendsto_nhds.1 hgβ ρ hρ] with v hv
      rwa [dist_zero_right] at hv
    obtain ⟨v, hvc, hv1, hv2⟩ := (hL.enters.and_eventually h1).exists
    have hwK : g (β v) ∈ K := Function.invFunOn_mem hv2
    have hwf : f (g (β v)) = β v := Function.invFunOn_eq hv2
    have hwK' : g (β v) ∈ K' := mem_clHalf hρ (clHalf_sub hwK).1 hv1.le
    have hvU : β v ∈ U := by
      rcases hsplit _ hwK' (by rw [hwf]; exact hD (hcs hvc).1) with h | h
      · exact ⟨_, h, hwf⟩
      · have h2 := hW _ h.2
        rw [hofre _ h.1, hwf] at h2
        exact absurd h2 (hcs hvc).2
    have hK'c : IsClosed (f '' K') :=
      ((compact_clHalf ρ).image_of_continuousOn (F.cont.mono hK'K)).isClosed
    refine IsPreconnected.subset_left_of_subset_union hUo hK'c.isOpen_compl
      (disjoint_compl_right.mono_left (image_mono subset_closure)) (fun z hz => ?_)
      ⟨β v, hvc, hvU⟩ isPreconnected_connectedComponentIn
    by_cases h : z ∈ f '' K'
    · obtain ⟨w, hw, rfl⟩ := h
      rcases hsplit w hw (hD (hcs hz).1) with h' | h'
      · exact Or.inl (mem_image_of_mem f h')
      · have h2 := hW _ h'.2
        rw [hofre _ h'.1] at h2
        exact absurd h2 (hcs hz).2
    · exact Or.inr h
  -- the composed chart on the cap
  have hsubH : points N.outer.inside ⊆ H := N4_1.inside_le_hWin hN.2.2.1
  have hK'c : IsClosed (f '' K') :=
    ((compact_clHalf ρ).image_of_continuousOn (F.cont.mono hK'K)).isClosed
  have hcap : ∀ z ∈ closure (points N.outer.inside), g (χ z) ∈ K' ∧ f (g (χ z)) = χ z ∧ χ z ∈ ball (β t) δ := by
    intro z hz
    have h1 : χ z ∈ closure (cellOf D W u) := by
      refine closure_mono ?_ (hL.cont.image_closure (mem_image_of_mem χ hz))
      rintro _ ⟨w, hw, rfl⟩
      exact hL.bij.mapsTo (hsubH hw)
    have h2 : χ z ∈ f '' K' :=
      closure_minimal (hcellU.trans (image_mono subset_closure)) hK'c h1
    obtain ⟨w, hw, hfw⟩ := h2
    have h3 : g (χ z) = w := by rw [← hfw]; exact hgf w (hK'K hw)
    exact ⟨h3 ▸ hw, by rw [h3, hfw], hD (hL.maps hz)⟩
  set B : ℂ → ℂ := fun z => g (χ z) with hB
  have hBc : ContinuousOn B (closure (points N.outer.inside)) :=
    hgc.comp hL.cont fun z hz => ⟨_, hK'K (hcap z hz).1, (hcap z hz).2.1⟩
  have hBi : InjOn B (closure (points N.outer.inside)) := by
    intro z hz z' hz' h
    apply hL.inj hz hz'
    rw [← (hcap z hz).2.1, ← (hcap z' hz').2.1]
    exact congrArg f h
  have hBm : MapsTo B H H := by
    intro z hz
    obtain ⟨w, hw, hfw⟩ := hcellU (hL.bij.mapsTo hz)
    have h1 : B z = w := by
      show g (χ z) = w
      rw [← hfw]; exact hgf w (subset_closure (hVsub hw))
    rw [h1]; exact hw.1
  have hBd : DifferentiableOn ℂ B H := by
    have h1 : DifferentiableOn ℂ g U :=
      SmallGammaGeodesics.CC.differentiableOn_leftInv hVo hfd hfi fun z hz => hgf z (subset_closure (hVsub hz))
    exact h1.comp hL.holo fun z hz => hcellU (hL.bij.mapsTo hz)
  have hflatC : ∀ q ∈ N.outer.flat, (q : ℂ) ∈ closure (points N.outer.inside) := fun q hq =>
    N37_3.mem_closure_points hN.2.2.1 hq
  have hBr : ∀ q ∈ N.outer.flat, (B q).im = 0 := by
    intro q hq
    obtain ⟨h1, h2, h3⟩ := hcap _ (hflatC q hq)
    rcases hsplit _ h1 (by rw [h2]; exact h3) with h | h
    · have h4 := hUW _ h
      rw [h2] at h4
      exact absurd (hL.wall q hq) h4
    · exact h.1
  have hmono := wall_mono hN hBc fun q hq => flat_piece hN hBd hBm hBc hBi hBr hq
  set φ : ℝ → ℝ := fun q => (B q).re with hφ
  have hφc : ContinuousOn φ N.outer.flat :=
    Complex.continuous_re.comp_continuousOn (hBc.comp Complex.continuous_ofReal.continuousOn hflatC)
  have hl0 : N.outer.l < 0 := hN.2.2.1.1
  have hr0 : 0 < N.outer.r := hN.2.2.1.2.1
  have h0f : (0:ℝ) ∈ N.outer.flat := ⟨hl0.le, hr0.le⟩
  have hflat_nhds : N.outer.flat ∈ 𝓝 (0:ℝ) := Icc_mem_nhds hl0 hr0
  have hχ0 : χ 0 = β t := by
    obtain ⟨q, hq, hq'⟩ := hL.back
    have h1 : Tendsto (fun v => ((q v : ℝ) : ℂ)) (𝓝[<] t) (𝓝[closure (points N.outer.inside)] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have := (Complex.continuous_ofReal.tendsto 0).comp hq
        simpa [Function.comp_def] using this
      · filter_upwards [hq.eventually hflat_nhds] with v hv
        exact hflatC _ hv
    have h00 : (0:ℂ) ∈ closure (points N.outer.inside) := by simpa using hflatC 0 h0f
    have h2 := (hL.cont 0 h00).tendsto.comp h1
    have h3 : Tendsto (fun v => χ ((q v : ℝ) : ℂ)) (𝓝[<] t) (𝓝 (β t)) := by
      refine (htβ.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [hq'] with v hv
      exact hv.2.symm
    exact tendsto_nhds_unique h2 h3
  have hφ0 : φ 0 = 0 := by
    show (g (χ ((0:ℝ):ℂ))).re = 0
    rw [Complex.ofReal_zero, hχ0, ← heq, ← F.zero, hgf 0 h0K, Complex.zero_re]
  have hsign : ∀ (σ : Side) (q : ℝ), q ∈ N.outer.flat → (φ q ∈ σ.ray ↔ q ∈ σ.ray) := by
    intro σ q hq
    have h1 : 0 < φ q ↔ 0 < q := by
      have := hmono.lt_iff_lt h0f hq
      rwa [hφ0] at this
    have h2 : φ q < 0 ↔ q < 0 := by
      have := hmono.lt_iff_lt hq h0f
      rwa [hφ0] at this
    change 0 < σ.sign * φ q ↔ 0 < σ.sign * q
    cases σ <;> simp [Side.sign, h1, h2]
  have he' : e' = e.opp := by
    obtain ⟨q, hq, hq'⟩ := hL.back
    have hyρ : ∀ᶠ v in 𝓝[<] t, |y v| < ρ := by
      filter_upwards [F.ty.eventually (Ioo_mem_nhds (show -ρ < 0 by linarith) hρ)] with v hv
      exact abs_lt.2 ⟨hv.1, hv.2⟩
    obtain ⟨v, ⟨h1, h2⟩, h3, h4, h5⟩ :=
      (hq'.and ((hq.eventually hflat_nhds).and (F.ey.and hyρ))).exists
    have hyK : (y v : ℂ) ∈ K := hreal _ (h5.trans hρr)
    have h6 : φ (q v) = y v := by
      show (g (χ (q v))).re = y v
      rw [h2, ← h4.2, hgf _ hyK, Complex.ofReal_re]
    have h7 : q v ∈ e.ray := by
      rw [← hsign e _ h3, h6]; exact h4.1
    have k1 : 0 < e'.opp.sign * q v := h1
    have k2 : 0 < e.sign * q v := h7
    cases e <;> cases e' <;> simp [Side.sign, Side.opp] at k1 k2 ⊢ <;> linarith
  subst he'
  refine ⟨hL.holo, hL.bij, hL.base, hL.cont, hL.inj, hL.maps, hL.wall, hL.back, ?_⟩
  set w : ℝ → ℝ := fun u => Function.invFunOn φ N.outer.flat (x u) with hw
  have hφl : φ N.outer.l < 0 := by
    have := hmono (left_mem_Icc.2 (hl0.trans hr0).le) h0f hl0
    rwa [hφ0] at this
  have hφr : 0 < φ N.outer.r := by
    have := hmono h0f (right_mem_Icc.2 (hl0.trans hr0).le) hr0
    rwa [hφ0] at this
  have himg : ∀ᶠ u in 𝓝[>] s, w u ∈ N.outer.flat ∧ φ (w u) = x u := by
    filter_upwards [F.tx.eventually (Ioo_mem_nhds hφl hφr)] with u hu
    have h1 : x u ∈ φ '' N.outer.flat :=
      intermediate_value_Icc (hl0.trans hr0).le hφc (Ioo_subset_Icc_self hu)
    exact ⟨Function.invFunOn_mem h1, Function.invFunOn_eq h1⟩
  refine ⟨w, ?_, ?_⟩
  · refine Metric.tendsto_nhds.2 fun ε hε => ?_
    set d := min (ε / 2) (min (-N.outer.l) N.outer.r) with hd
    have hd0 : 0 < d := lt_min (half_pos hε) (lt_min (by linarith) hr0)
    have hdε : d < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
    have hdl : d ≤ -N.outer.l := (min_le_right _ _).trans (min_le_left _ _)
    have hdr : d ≤ N.outer.r := (min_le_right _ _).trans (min_le_right _ _)
    have m1 : -d ∈ N.outer.flat := ⟨by linarith, by linarith⟩
    have m2 : d ∈ N.outer.flat := ⟨by linarith, hdr⟩
    have n1 : φ (-d) < 0 := by
      have := hmono m1 h0f (by linarith : -d < 0)
      rwa [hφ0] at this
    have n2 : 0 < φ d := by
      have := hmono h0f m2 hd0
      rwa [hφ0] at this
    filter_upwards [himg, F.tx.eventually (Ioo_mem_nhds n1 n2)] with u h1 h2
    rw [← h1.2] at h2
    have h3 := (hmono.lt_iff_lt m1 h1.1).1 h2.1
    have h4 := (hmono.lt_iff_lt h1.1 m2).1 h2.2
    rw [dist_zero_right, Real.norm_eq_abs, abs_lt]
    exact ⟨by linarith, by linarith⟩
  · filter_upwards [himg, F.ex, hxr] with u h1 h2 h3
    have h4 : w u ∈ e.opp.ray := by
      rw [← hsign _ _ h1.1, h1.2]; exact h2.1
    refine ⟨h4, ?_⟩
    obtain ⟨c1, c2, -⟩ := hcap _ (hflatC _ h1.1)
    have h5 : g (χ (w u)) = (x u : ℂ) := by
      rw [← h1.2]
      exact (hofre _ (hBr _ h1.1)).symm
    rw [← c2, h5]
    exact h2.2

end IGBlueprint.Lib.N34_4

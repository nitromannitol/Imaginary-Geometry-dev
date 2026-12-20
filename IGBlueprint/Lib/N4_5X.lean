import IGBlueprint.Lib.N4_5U
import IGBlueprint.Lib.N4_5

/-!
# Node 4.5, the frozen value: the assembly of the limit

The convergence of the means at closing (IG.tex 1785-1796), given its three analytic inputs. In
the pocket chart the mean at time `s` reads

  `m_s(z) = U_s(ψ_s z) − χ L_s(z) + χ a(z)`,

where `ψ_s` is the renormalized uniformizing map (univalent from `ℍ` into `ℍ`, real on a real
interval `(−r_s, r_s)` with `r_s → ∞`, fixing `0` and `1`), `U_s` the renormalized harmonic
extension of the force data, `L_s` a continuous argument of `ψ_s'` vanishing at a real point, and
`a` the calibrated argument of the chart. If `U_s → u` continuously on `ℍ` then
`m_s → u + χ a` locally uniformly on `ℍ` (`frozen_assembly`).

The argument of `ψ_s'` is matched with the principal one on `ℍ ∩ B(0, ρ)` (`lift_eq_arg`): both
are continuous there, they differ by multiples of `2π`, and they agree at the real point after
reflection, where the reflected derivative is close to `1`.
-/

set_option autoImplicit false

noncomputable section

open Set Metric Filter Topology Complex

namespace IGBlueprint.Lib.N4_5X

local notation "QH" => QuantumZipper.H
local notation "QHb" => QuantumZipper.Hbar

open IGBlueprint.Lib.N4_5U

/-- Two arguments of the same number differ by a multiple of `2π`. -/
theorem argOf_sub_mem_TT {x : ℝ} {z : ℂ} (h : IGBlueprint.ArgOf x z) :
    x - Complex.arg z ∈ IGBlueprint.Lib.N4_5.TT := by
  obtain ⟨hz, he⟩ := h
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
  have harg : Complex.arg z = toIocMod Real.two_pi_pos (-Real.pi) x := by
    rw [he, Complex.arg_real_mul _ hn]
    simp only [IGBlueprint.cis]
    rw [Complex.arg_exp]
    simp
  rw [harg, self_sub_toIocMod]
  exact ⟨toIocDiv Real.two_pi_pos (-Real.pi) x, rfl⟩

theorem nhdsWithin_QH_neBot (x : ℝ) : (𝓝[QH] (x : ℂ)).NeBot := by
  refine mem_closure_iff_nhdsWithin_neBot.1 ?_
  show (x : ℂ) ∈ closure {z : ℂ | 0 < z.im}
  rw [Complex.closure_setOfPred_lt_im]
  simp

variable {ι : Type*} {l : Filter ι}

/-- The reflected maps, normalized, and their convergence on a closed disc. -/
theorem exists_ext {ψ : ι → ℂ → ℂ} {r : ι → ℝ} (hr : Tendsto r l atTop)
    (hd : ∀ i, DifferentiableOn ℂ (ψ i) (QH ∩ ball 0 (r i)))
    (hinj : ∀ i, InjOn (ψ i) (QH ∩ ball 0 (r i))) (hmap : ∀ i, MapsTo (ψ i) (QH ∩ ball 0 (r i)) QH)
    (hc : ∀ i, ContinuousOn (ψ i) (QHb ∩ ball 0 (r i)))
    (hreal : ∀ i, ∀ z ∈ ball (0 : ℂ) (r i), z.im = 0 → (ψ i z).im = 0)
    (h0 : ∀ i, ψ i 0 = 0) (h1 : ∀ i, ψ i 1 = 1) (ρ : ℝ) :
    ∃ G : ι → ℂ → ℂ, (∀ i, DifferentiableOn ℂ (G i) (ball 0 (r i))) ∧
      (∀ i, 1 < r i → EqOn (G i) (ψ i) (QHb ∩ ball 0 (r i))) ∧
      TendstoUniformlyOn G id l (closedBall 0 ρ) ∧
      TendstoUniformlyOn (fun i => deriv (G i)) (fun _ => 1) l (closedBall 0 ρ) := by
  have hG := fun i => exists_univalent_reflection (hd i) (hinj i) (hmap i) (hc i) (hreal i)
  choose G hGd hGi hGE using hG
  open scoped Classical in
  set G' : ι → ℂ → ℂ := fun i => if 1 < r i then G i else id
  have hG'd : ∀ i, DifferentiableOn ℂ (G' i) (ball 0 (r i)) := fun i => by
    by_cases h : 1 < r i
    · simp only [G', ite_eq_left h]; exact hGd i
    · simp only [G', ite_eq_right h]; exact differentiableOn_id
  have hG'i : ∀ i, InjOn (G' i) (ball 0 (r i)) := fun i => by
    by_cases h : 1 < r i
    · simp only [G', ite_eq_left h]; exact hGi i
    · simp only [G', ite_eq_right h]; exact injOn_id _
  have hmem : ∀ i, 1 < r i → ∀ x : ℝ, |x| ≤ 1 → (x : ℂ) ∈ QHb ∩ ball 0 (r i) := fun i h x hx =>
    ⟨by simp [QuantumZipper.Hbar],
      by rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; linarith⟩
  have hG'0 : ∀ i, G' i 0 = 0 := fun i => by
    by_cases h : 1 < r i
    · simp only [G', ite_eq_left h]
      have := hGE i (hmem i h 0 (by simp))
      rw [Complex.ofReal_zero] at this
      rw [this, h0 i]
    · simp [G', h]
  have hG'1 : ∀ i, G' i 1 = 1 := fun i => by
    by_cases h : 1 < r i
    · simp only [G', ite_eq_left h]
      have := hGE i (hmem i h 1 (by simp))
      rw [Complex.ofReal_one] at this
      rw [this, h1 i]
    · simp [G', h]
  obtain ⟨hu, hdu⟩ := tendstoUniformlyOn_id hr hG'd hG'i hG'0 hG'1 ρ
  refine ⟨G', hG'd, fun i h => ?_, hu, hdu⟩
  simp only [G', ite_eq_left h]; exact hGE i

/-- Uniform convergence on a neighbourhood gives joint convergence. -/
theorem tendsto_prod_of_unif {F : ι → ℂ → ℂ} {f : ℂ → ℂ} {K : Set ℂ} {z₀ : ℂ}
    (h : TendstoUniformlyOn F f l K) (hK : K ∈ 𝓝 z₀) (hf : ContinuousAt f z₀) :
    Tendsto (fun q : ι × ℂ => F q.1 q.2) (l ×ˢ 𝓝 z₀) (𝓝 (f z₀)) := by
  have h1 := (tendstoUniformlyOn_iff_tendsto.1 h).mono_left
    (Filter.prod_mono le_rfl (le_principal_iff.2 hK))
  exact (hf.tendsto.comp tendsto_snd).congr_uniformity h1

/-- **Matching the argument of the derivative.** -/
theorem lift_eq_arg {ψ G : ℂ → ℂ} {R ρ : ℝ} (hρR : ρ < R) (hGd : DifferentiableOn ℂ G (ball 0 R))
    (hGE : EqOn G ψ (QHb ∩ ball 0 R)) (hreal : ∀ z ∈ ball (0 : ℂ) R, z.im = 0 → (ψ z).im = 0)
    (hG1 : ∀ w ∈ closedBall (0 : ℂ) ρ, ‖deriv G w - 1‖ < 1)
    {L : ℂ → ℝ} (hLc : ContinuousOn L (QH ∩ ball 0 ρ))
    (hLa : ∀ z ∈ QH ∩ ball 0 ρ, IGBlueprint.ArgOf (L z) (deriv ψ z))
    {x₀ : ℝ} (hx₀ : |x₀| < ρ) (hLb : Tendsto L (𝓝[QH] (x₀ : ℂ)) (𝓝 0)) :
    ∀ z ∈ QH ∩ ball 0 ρ, L z = Complex.arg (deriv G z) := by
  have hsubR : ball (0 : ℂ) ρ ⊆ ball 0 R := ball_subset_ball hρR.le
  have hcl : closedBall (0 : ℂ) ρ ⊆ ball 0 R := closedBall_subset_ball hρR
  have hderiv : ∀ z ∈ QH ∩ ball (0 : ℂ) ρ, deriv ψ z = deriv G z := fun z hz => by
    have hmem : QH ∩ ball (0 : ℂ) ρ ∈ 𝓝 z := (QuantumZipper.isOpen_H.inter isOpen_ball).mem_nhds hz
    exact (Filter.eventuallyEq_of_mem hmem fun w hw =>
      (hGE ⟨show 0 ≤ w.im from le_of_lt hw.1, hsubR hw.2⟩).symm).deriv_eq
  have hre : ∀ w ∈ closedBall (0 : ℂ) ρ, 0 < (deriv G w).re := fun w hw => by
    have h1 := hG1 w hw
    have h2 : |(deriv G w - 1).re| ≤ ‖deriv G w - 1‖ := Complex.abs_re_le_norm _
    rw [Complex.sub_re, Complex.one_re] at h2
    have := (abs_lt.1 (h2.trans_lt h1)).1
    linarith
  have hdc : ∀ w ∈ ball (0 : ℂ) R, ContinuousAt (deriv G) w := fun w hw =>
    ((hGd.deriv isOpen_ball) w hw).differentiableAt (isOpen_ball.mem_nhds hw) |>.continuousAt
  set S := QH ∩ ball (0 : ℂ) ρ
  have hSc : IsPreconnected S :=
    ((convex_halfSpace_im_gt 0).inter (convex_ball _ _)).isPreconnected
  set d : ℂ → ℝ := fun z => L z - Complex.arg (deriv G z)
  have hdcont : ContinuousOn d S := by
    refine hLc.sub fun z hz => ?_
    have hzc : z ∈ closedBall (0 : ℂ) ρ := ball_subset_closedBall hz.2
    exact ((Complex.continuousAt_arg (Or.inl (hre z hzc))).comp
      (hdc z (hcl hzc))).continuousWithinAt
  have hdT : MapsTo d S IGBlueprint.Lib.N4_5.TT := fun z hz => by
    have := argOf_sub_mem_TT (hLa z hz)
    simp only [d]
    rwa [hderiv z hz] at this
  -- the value at the real point
  have hx₀B : ((x₀ : ℝ) : ℂ) ∈ ball (0 : ℂ) ρ := by
    rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; exact hx₀
  have hgim : (deriv G x₀).im = 0 := by
    refine IGBlueprint.Lib.N4_5.im_deriv_eq_zero
      ((hGd.differentiableAt (isOpen_ball.mem_nhds (hsubR hx₀B))).hasDerivAt) ?_
    have hc' : Tendsto (fun y : ℝ => (y : ℂ)) (𝓝 x₀) (𝓝 (x₀ : ℂ)) :=
      Complex.continuous_ofReal.tendsto x₀
    filter_upwards [hc'.eventually (isOpen_ball.mem_nhds (hsubR hx₀B))] with y hy
    rw [hGE ⟨show (0 : ℝ) ≤ ((y : ℝ) : ℂ).im by simp, hy⟩]
    exact hreal _ hy (by simp)
  have hgarg : Complex.arg (deriv G x₀) = 0 := by
    have e : deriv G x₀ = (((deriv G x₀).re : ℝ) : ℂ) := by apply Complex.ext <;> simp [hgim]
    rw [e]; exact Complex.arg_ofReal_of_nonneg (hre _ (ball_subset_closedBall hx₀B)).le
  have hdlim : Tendsto d (𝓝[QH] (x₀ : ℂ)) (𝓝 0) := by
    have h1 : Tendsto (fun z => Complex.arg (deriv G z)) (𝓝[QH] (x₀ : ℂ)) (𝓝 0) := by
      rw [← hgarg]
      exact ((Complex.continuousAt_arg (Or.inl (hre _ (ball_subset_closedBall hx₀B)))).comp
        (hdc _ (hsubR hx₀B))).tendsto.mono_left nhdsWithin_le_nhds
    simpa using hLb.sub h1
  have hSm : S ∈ 𝓝[QH] (x₀ : ℂ) := inter_mem_nhdsWithin QH (isOpen_ball.mem_nhds hx₀B)
  have := nhdsWithin_QH_neBot x₀
  intro z hz
  have hconst : ∀ᶠ w in 𝓝[QH] (x₀ : ℂ), d w = d z := by
    filter_upwards [hSm] with w hw
    exact hSc.constant_of_mapsTo IGBlueprint.Lib.N4_5.isDiscrete_TT hdcont hdT hw hz
  have h0 : d z = 0 :=
    tendsto_nhds_unique (tendsto_const_nhds.congr' (hconst.mono fun w hw => hw.symm)) hdlim
  simp only [d] at h0
  linarith

/-- **The frozen value, assembled.** -/
theorem frozen_assembly {ψ : ι → ℂ → ℂ} {r : ι → ℝ} (hr : Tendsto r l atTop)
    (hd : ∀ i, DifferentiableOn ℂ (ψ i) (QH ∩ ball 0 (r i)))
    (hinj : ∀ i, InjOn (ψ i) (QH ∩ ball 0 (r i))) (hmap : ∀ i, MapsTo (ψ i) (QH ∩ ball 0 (r i)) QH)
    (hc : ∀ i, ContinuousOn (ψ i) (QHb ∩ ball 0 (r i)))
    (hreal : ∀ i, ∀ z ∈ ball (0 : ℂ) (r i), z.im = 0 → (ψ i z).im = 0)
    (h0 : ∀ i, ψ i 0 = 0) (h1 : ∀ i, ψ i 1 = 1)
    {U : ι → ℂ → ℝ} {u : ℂ → ℝ} (hu : ContinuousOn u QH)
    (hU : ∀ z₀ ∈ QH, Tendsto (fun q : ι × ℂ => U q.1 q.2) (l ×ˢ 𝓝 z₀) (𝓝 (u z₀)))
    {L : ι → ℂ → ℝ}
    (hL : ∀ᶠ i in l, ContinuousOn (L i) (QH ∩ ball 0 (r i)) ∧
      ∀ z ∈ QH ∩ ball 0 (r i), IGBlueprint.ArgOf (L i z) (deriv (ψ i) z))
    {x₀ : ℝ} (hLb : ∀ᶠ i in l, Tendsto (L i) (𝓝[QH] (x₀ : ℂ)) (𝓝 0))
    {m : ι → ℂ → ℝ} (a : ℂ → ℝ) (χ : ℝ)
    (hm : ∀ᶠ i in l, ∀ z ∈ QH, m i z = U i (ψ i z) - χ * L i z + χ * a z) :
    TendstoLocallyUniformlyOn m (fun z => u z + χ * a z) l QH := by
  refine tendstoLocallyUniformlyOn_iff_forall_tendsto.2 fun z₀ hz₀ => ?_
  rw [QuantumZipper.isOpen_H.nhdsWithin_eq hz₀, tendsto_uniformity_iff_dist_tendsto_zero]
  set ρ := ‖z₀‖ + |x₀| + 1
  have hρ1 : 1 ≤ ρ := by have := norm_nonneg z₀; have := abs_nonneg x₀; linarith
  have hz₀ρ : z₀ ∈ ball (0 : ℂ) ρ := by
    rw [mem_ball, dist_zero_right]; have := abs_nonneg x₀; linarith
  have hx₀ρ : |x₀| < ρ := by have := norm_nonneg z₀; linarith
  obtain ⟨G, hGd, hGE, hGu, hGdu⟩ := exists_ext hr hd hinj hmap hc hreal h0 h1 ρ
  have hK : closedBall (0 : ℂ) ρ ∈ 𝓝 z₀ :=
    mem_of_superset (isOpen_ball.mem_nhds hz₀ρ) ball_subset_closedBall
  have hNz : QH ∩ ball (0 : ℂ) ρ ∈ 𝓝 z₀ :=
    (QuantumZipper.isOpen_H.inter isOpen_ball).mem_nhds ⟨hz₀, hz₀ρ⟩
  have hE2 : ∀ᶠ i in l, ∀ w ∈ closedBall (0 : ℂ) ρ, ‖deriv (G i) w - 1‖ < 1 := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 hGdu 1 one_pos] with i hi w hw
    rw [← dist_eq_norm, dist_comm]; exact hi w hw
  have hgood : ∀ᶠ i in l, ρ + 1 < r i ∧ ∀ z ∈ QH ∩ ball (0 : ℂ) ρ,
      ψ i z = G i z ∧ L i z = Complex.arg (deriv (G i) z) := by
    filter_upwards [hr.eventually_gt_atTop (ρ + 1), hE2, hL, hLb] with i hri hi2 hiL hib
    have hsub : QH ∩ ball (0 : ℂ) ρ ⊆ QH ∩ ball 0 (r i) :=
      inter_subset_inter_right _ (ball_subset_ball (by linarith))
    have hEq := hGE i (by linarith)
    refine ⟨hri, fun z hz => ⟨(hEq ⟨le_of_lt (show 0 < z.im from hz.1), hsub hz |>.2⟩).symm, ?_⟩⟩
    exact lift_eq_arg (R := r i) (by linarith) (hGd i) hEq (hreal i) hi2 (hiL.1.mono hsub)
      (fun z hz => hiL.2 z (hsub hz)) hx₀ρ hib z hz
  have hev : ∀ᶠ q in l ×ˢ 𝓝 z₀, (ρ + 1 < r q.1 ∧ ∀ z ∈ QH ∩ ball (0 : ℂ) ρ,
      ψ q.1 z = G q.1 z ∧ L q.1 z = Complex.arg (deriv (G q.1) z)) ∧
      q.2 ∈ QH ∩ ball (0 : ℂ) ρ := hgood.prod_mk hNz
  have T1 : Tendsto (fun q : ι × ℂ => ψ q.1 q.2) (l ×ˢ 𝓝 z₀) (𝓝 z₀) := by
    refine (tendsto_prod_of_unif hGu hK continuousAt_id).congr' ?_
    filter_upwards [hev] with q hq
    exact (hq.1.2 q.2 hq.2).1.symm
  have T2 : Tendsto (fun q : ι × ℂ => deriv (G q.1) q.2) (l ×ˢ 𝓝 z₀) (𝓝 1) :=
    tendsto_prod_of_unif hGdu hK continuousAt_const
  have T3 : Tendsto (fun q : ι × ℂ => L q.1 q.2) (l ×ˢ 𝓝 z₀) (𝓝 0) := by
    have h := (Complex.continuousAt_arg (Or.inl (by simp : (0 : ℝ) < (1 : ℂ).re))).tendsto.comp T2
    rw [Complex.arg_one] at h
    refine h.congr' ?_
    filter_upwards [hev] with q hq
    exact (hq.1.2 q.2 hq.2).2.symm
  have T4 : Tendsto (fun q : ι × ℂ => U q.1 (ψ q.1 q.2)) (l ×ˢ 𝓝 z₀) (𝓝 (u z₀)) :=
    (hU z₀ hz₀).comp (tendsto_fst.prodMk T1)
  have T5 : Tendsto (fun q : ι × ℂ => u q.2) (l ×ˢ 𝓝 z₀) (𝓝 (u z₀)) :=
    (hu.continuousAt (QuantumZipper.isOpen_H.mem_nhds hz₀)).tendsto.comp tendsto_snd
  have T6 := ((T5.sub T4).add (T3.const_mul χ)).abs
  simp only [sub_self, mul_zero, add_zero, abs_zero] at T6
  refine T6.congr' ?_
  filter_upwards [hm.prod_mk hNz] with q hq
  rw [Real.dist_eq, hq.1 q.2 hq.2.1]
  congr 1
  ring

/-- The univalence hypotheses of `frozen_assembly` at one index. -/
def Univ (ψ : ℂ → ℂ) (r : ℝ) : Prop :=
  DifferentiableOn ℂ ψ (QH ∩ ball 0 r) ∧ InjOn ψ (QH ∩ ball 0 r) ∧ MapsTo ψ (QH ∩ ball 0 r) QH ∧
    ContinuousOn ψ (QHb ∩ ball 0 r) ∧ (∀ z ∈ ball (0 : ℂ) r, z.im = 0 → (ψ z).im = 0) ∧
    ψ 0 = 0 ∧ ψ 1 = 1

theorem univ_id (r : ℝ) : Univ id r :=
  ⟨differentiableOn_id, injOn_id _, fun _ hz => hz.1, continuousOn_id, fun _ _ h => h, rfl, rfl⟩

/-- **The frozen value, assembled**, with the hypotheses holding eventually. -/
theorem frozen_assembly' {ψ : ι → ℂ → ℂ} {r : ι → ℝ} (hr : Tendsto r l atTop)
    (hP : ∀ᶠ i in l, Univ (ψ i) (r i))
    {U : ι → ℂ → ℝ} {u : ℂ → ℝ} (hu : ContinuousOn u QH)
    (hU : ∀ z₀ ∈ QH, Tendsto (fun q : ι × ℂ => U q.1 q.2) (l ×ˢ 𝓝 z₀) (𝓝 (u z₀)))
    {L : ι → ℂ → ℝ}
    (hL : ∀ᶠ i in l, ContinuousOn (L i) (QH ∩ ball 0 (r i)) ∧
      ∀ z ∈ QH ∩ ball 0 (r i), IGBlueprint.ArgOf (L i z) (deriv (ψ i) z))
    {x₀ : ℝ} (hLb : ∀ᶠ i in l, Tendsto (L i) (𝓝[QH] (x₀ : ℂ)) (𝓝 0))
    {m : ι → ℂ → ℝ} (a : ℂ → ℝ) (χ : ℝ)
    (hm : ∀ᶠ i in l, ∀ z ∈ QH, m i z = U i (ψ i z) - χ * L i z + χ * a z) :
    TendstoLocallyUniformlyOn m (fun z => u z + χ * a z) l QH := by
  classical
  set ψ' : ι → ℂ → ℂ := fun i => if Univ (ψ i) (r i) then ψ i else id
  have key : ∀ i, Univ (ψ i) (r i) → ψ' i = ψ i := fun i h => by simp only [ψ', ite_eq_left h]
  have hgood : ∀ i, Univ (ψ' i) (r i) := fun i => by
    by_cases h : Univ (ψ i) (r i)
    · rw [key i h]; exact h
    · simp only [ψ', ite_eq_right h]; exact univ_id _
  refine frozen_assembly hr (fun i => (hgood i).1) (fun i => (hgood i).2.1)
    (fun i => (hgood i).2.2.1) (fun i => (hgood i).2.2.2.1) (fun i => (hgood i).2.2.2.2.1)
    (fun i => (hgood i).2.2.2.2.2.1) (fun i => (hgood i).2.2.2.2.2.2) hu hU (L := L) ?_ hLb a χ ?_
  · filter_upwards [hL, hP] with i h1 h2
    rw [key i h2]; exact h1
  · filter_upwards [hm, hP] with i h1 h2
    rw [key i h2]; exact h1

/-! ### Arguments of products: the winding term -/

theorem argOf_mul {x y : ℝ} {w v : ℂ} (h1 : IGBlueprint.ArgOf x w) (h2 : IGBlueprint.ArgOf y v) :
    IGBlueprint.ArgOf (x + y) (w * v) := by
  refine ⟨mul_ne_zero h1.1 h2.1, ?_⟩
  have e1 := h1.2
  have e2 := h2.2
  rw [norm_mul]
  conv_lhs => rw [e1, e2]
  simp only [IGBlueprint.cis]
  rw [show (((x + y : ℝ) : ℂ) * Complex.I) = (x : ℂ) * Complex.I + (y : ℂ) * Complex.I by
    push_cast; ring, Complex.exp_add]
  push_cast
  ring

theorem argOf_exp (Λ : ℂ) : IGBlueprint.ArgOf Λ.im (Complex.exp Λ) := by
  refine ⟨Complex.exp_ne_zero _, ?_⟩
  rw [Complex.norm_exp, Complex.ofReal_exp]
  simp only [IGBlueprint.cis]
  rw [← Complex.exp_add]
  congr 1
  exact (Complex.re_add_im Λ).symm

theorem argOf_pos {lam : ℝ} (hl : 0 < lam) : IGBlueprint.ArgOf 0 (lam : ℂ) := by
  refine ⟨Complex.ofReal_ne_zero.2 hl.ne', ?_⟩
  simp [IGBlueprint.cis, Complex.norm_real, abs_of_pos hl]

/-- **The winding term.** For `ψ = λ F ∘ φ + μ` with `F' = exp Λ` and `a` an argument of `φ'`,
`Im Λ + a` is an argument of `ψ'`. -/
theorem argOf_deriv_flow {F φ : ℂ → ℂ} {z Λ φ' : ℂ} {a lam : ℝ} (μ : ℂ)
    (hF : HasDerivAt F (Complex.exp Λ) (φ z)) (hφ : HasDerivAt φ φ' z)
    (ha : IGBlueprint.ArgOf a φ') (hl : 0 < lam) :
    IGBlueprint.ArgOf (Λ.im + a) (deriv (fun z => (lam : ℂ) * F (φ z) + μ) z) := by
  have hd : HasDerivAt (fun z => (lam : ℂ) * F (φ z) + μ) ((lam : ℂ) * (Complex.exp Λ * φ')) z :=
    ((hF.comp z hφ).const_mul (lam : ℂ)).add_const μ
  rw [hd.deriv]
  have := argOf_mul (argOf_pos hl) (argOf_mul (argOf_exp Λ) ha)
  rwa [zero_add] at this

end IGBlueprint.Lib.N4_5X

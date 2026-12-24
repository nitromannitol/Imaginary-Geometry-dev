import IGBlueprint.Lib.N78_DecEdg
import QuantumZipper.Proofs.Complex.KoebeBasic

/-! Node 78.1, the true marks: `logChart` and `edgeLog`. There is a function `L` on the closed disc off the preimages of the pole with
`exp (L z) * z = value (f z)`, real at 0 (`exists_radLog`); `logChart ζ = ζ + L (exp ζ)` (`logChart_eq`), so `edgeLog y = i y + L (cis y)`
where the chart is finite (`edgeLog_eq`). -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N78_Dec
open IGBlueprint.E3 IGBlueprint.E3.Datum

/-- One whole turn. -/
abbrev tpi : ℂ := 2 * π * Complex.I

/-- Two logarithms of one function on a connected set differ by a constant number of turns. -/
theorem exp_const {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsPreconnected S) {A B : X → ℂ} (hA : ContinuousOn A S)
    (hB : ContinuousOn B S) (h : ∀ x ∈ S, Complex.exp (A x) = Complex.exp (B x)) : ∃ n : ℤ, ∀ x ∈ S, A x = B x + n * tpi := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, h₀⟩
  · exact ⟨0, fun x hx => hx.elim⟩
  have hn : ∀ x ∈ S, ∃ n : ℤ, A x = B x + n * tpi := fun x hx => Complex.exp_eq_exp_iff_exists_int.1 (h x hx)
  obtain ⟨n, hn0⟩ := hn x₀ h₀
  refine ⟨n, fun x hx => ?_⟩
  obtain ⟨k, hk⟩ := hn x hx
  set φ : X → ℝ := fun x => (A x - B x).im / (2 * π) with hφ
  have hφc : ContinuousOn φ S := ((Complex.continuous_im.comp_continuousOn (hA.sub hB))).div_const _
  have hp := Real.pi_pos
  have hval : ∀ {y : X} {i : ℤ}, A y = B y + i * tpi → φ y = i := by
    intro y i hy
    have : A y - B y = ((i * (2 * π) : ℝ) : ℂ) * Complex.I := by rw [hy]; push_cast; ring
    simp only [hφ, this, Complex.im_ofReal_mul, Complex.I_im, mul_one]
    field_simp
  have key : ∀ {a b : X}, a ∈ S → b ∈ S → ∀ {i j : ℤ}, φ a = i → φ b = j → ¬ i < j := by
    intro a b ha hb i j hi hj hij
    have h1 : ((i : ℝ) + 1 / 2) ∈ Icc (φ a) (φ b) := by
      have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
      rw [hi, hj]; constructor <;> linarith
    obtain ⟨c, hc, he⟩ := hS.intermediate_value ha hb hφc h1
    obtain ⟨l, hl⟩ := hn c hc
    rw [hval hl] at he
    have h2 : (2 * l : ℝ) = 2 * i + 1 := by linarith
    have h3 : 2 * l = 2 * i + 1 := by exact_mod_cast h2
    omega
  have hkn : k = n := by
    rcases lt_trichotomy k n with h1 | h1 | h1
    · exact absurd h1 (key hx h₀ (hval hk) (hval hn0))
    · exact h1
    · exact absurd h1 (key h₀ hx (hval hn0) (hval hk))
  rw [hk, hkn]

section
variable {e : Exp} {m : Curve × Curve} {f : SphereMap} (h : Fine e m) (hf : Disk m f)

/-- The closed disc off the preimages of the pole. -/
def finSet (f : SphereMap) : Set ℂ := {z ∈ closedBall (0 : ℂ) 1 | f (pt z) ≠ pole}

include h hf in
theorem coord_ne {z : ℂ} (hz : z ∈ finSet f) (h0 : z ≠ 0) : localCoord f z ≠ 0 := by
  intro he
  have h1 : f (pt z) = pt 0 := by rw [← pt_value hz.2]; exact congrArg pt he
  have hz1 := mem_closedBall_zero_iff.1 hz.1
  rcases hz1.lt_or_eq with h2 | h2
  · rw [← hf.zero] at h1
    exact h0 (OnePoint.coe_injective (hf.ext.1.2.2.1.injOn (pt_mem_disc.2 h2) (pt_mem_disc.2 (by simp)) h1))
  · exact circle_ne_zero h hf h2 h1

include h hf in
theorem ball_fin : ball (0 : ℂ) 1 ⊆ finSet f := fun _ hz => ⟨ball_subset_closedBall hz, disc_ne_pole h hf (mem_ball_zero_iff.1 hz)⟩

include h hf in
/-- The logarithm of the chart over the variable, real at 0. -/
theorem exists_radLog : ∃ L : ℂ → ℂ, ContinuousOn L (finSet f) ∧ (∀ z ∈ finSet f, Complex.exp (L z) * z = localCoord f z) ∧
    L 0 = (Real.log (deriv (localCoord f) 0).re : ℝ) := by
  obtain ⟨hd, hi⟩ := holo hf.ext (pole_reg h)
  set G := localCoord f with hG
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hG0 : G 0 = 0 := by show value (f (pt 0)) = 0; rw [hf.zero]; rfl
  set g := dslope G 0 with hg
  have hgd : DifferentiableOn ℂ g (ball 0 1) := (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds h0)).2 hd
  have hgz : ∀ z : ℂ, g z * z = G z := by
    intro z
    have := sub_smul_dslope G 0 z
    rw [sub_zero, hG0, sub_zero, smul_eq_mul, mul_comm] at this
    exact this
  have hg0 : g 0 = deriv G 0 := dslope_same _ _
  have hd0 : deriv G 0 = ((deriv G 0).re : ℂ) := Complex.ext rfl (by rw [hf.im, Complex.ofReal_im])
  have hgn : ∀ z ∈ ball (0 : ℂ) 1, g z ≠ 0 := by
    intro z hz he
    by_cases hz0 : z = 0
    · rw [hz0, hg0] at he
      have := hf.re
      rw [← hG, he] at this
      exact lt_irrefl _ this
    · have h1 := hgz z
      rw [he, zero_mul] at h1
      exact coord_ne h hf (ball_fin h hf hz) hz0 h1.symm
  obtain ⟨L₀, hL₀d, hL₀⟩ := QuantumZipper.CA.Koebe.exists_log_of_ne_zero_ball hgd hgn
  set c : ℂ := ((Real.log (deriv G 0).re : ℝ) : ℂ) with hc
  have hexpc : Complex.exp c = g 0 := by
    rw [hc, ← Complex.ofReal_exp, Real.exp_log hf.re, hg0, ← hd0]
  set L₁ : ℂ → ℂ := fun z => L₀ z - L₀ 0 + c with hL₁
  have hL₁c : ContinuousOn L₁ (ball 0 1) := (hL₀d.continuousOn.sub continuousOn_const).add continuousOn_const
  have hL₁e : ∀ z ∈ ball (0 : ℂ) 1, Complex.exp (L₁ z) = g z := by
    intro z hz
    rw [hL₁]
    simp only
    rw [Complex.exp_add, Complex.exp_sub, hL₀ z hz, hL₀ 0 h0, hexpc, div_mul_cancel₀ _ (hgn 0 h0)]
  have hB : finSet f ⊆ closure (ball (0 : ℂ) 1) := by
    rw [closure_ball _ one_ne_zero]
    exact fun z hz => hz.1
  have hlim : ∀ z ∈ finSet f, ∃ y, Tendsto L₁ (𝓝[ball 0 1] z) (𝓝 y) := by
    intro z hz
    rcases (mem_closedBall_zero_iff.1 hz.1).lt_or_eq with hz1 | hz1
    · exact ⟨_, hL₁c z (mem_ball_zero_iff.2 hz1)⟩
    have hz0 : z ≠ 0 := by rintro rfl; simp at hz1
    set w₀ := G z / z with hw₀
    have hw0 : w₀ ≠ 0 := div_ne_zero (coord_ne h hf hz hz0) hz0
    have hgt : Tendsto g (𝓝[ball 0 1] z) (𝓝 w₀) := by
      have h1 : Tendsto (fun x => G x / x) (𝓝[ball 0 1] z) (𝓝 w₀) :=
        ((coord_cont hf hz1.le hz.2).mono ball_subset_closedBall).tendsto.div (continuousWithinAt_id.tendsto) hz0
      refine h1.congr' ?_
      have h2 : ∀ᶠ x in 𝓝[ball 0 1] z, x ≠ 0 := nhdsWithin_le_nhds (isOpen_ne.mem_nhds hz0)
      filter_upwards [h2] with x hx
      rw [← hgz x, mul_div_cancel_right₀ _ hx]
    have hrt : Tendsto (fun x => g x / w₀) (𝓝[ball 0 1] z) (𝓝 1) := by
      have := hgt.div_const w₀
      rwa [div_self hw0] at this
    have hsl : ∀ᶠ x in 𝓝[ball 0 1] z, g x / w₀ ∈ Complex.slitPlane :=
      hrt.eventually (Complex.isOpen_slitPlane.mem_nhds Complex.one_mem_slitPlane)
    obtain ⟨δ, hδ, hδs⟩ := Metric.mem_nhdsWithin_iff.1 hsl
    set N := ball z δ ∩ ball (0 : ℂ) 1 with hN
    have hNc : IsPreconnected N := ((convex_ball z δ).inter (convex_ball 0 1)).isPreconnected
    obtain ⟨c₀, hc₀⟩ : ∃ c₀, Complex.exp c₀ = w₀ := ⟨Complex.log w₀, Complex.exp_log hw0⟩
    set M : ℂ → ℂ := fun x => c₀ + Complex.log (g x / w₀) with hM
    have hMc : ContinuousOn M N := by
      refine continuousOn_const.add (ContinuousOn.clog ?_ fun x hx => hδs hx)
      exact (hgd.continuousOn.mono inter_subset_right).div_const _
    have hMe : ∀ x ∈ N, Complex.exp (L₁ x) = Complex.exp (M x) := by
      intro x hx
      rw [hL₁e x hx.2, hM]
      simp only
      rw [Complex.exp_add, hc₀, Complex.exp_log (div_ne_zero (hgn x hx.2) hw0), mul_div_cancel₀ _ hw0]
    obtain ⟨n, hn⟩ := exp_const hNc (hL₁c.mono inter_subset_right) hMc hMe
    refine ⟨c₀ + Complex.log 1 + n * tpi, ?_⟩
    have h3 : Tendsto (fun x => M x + n * tpi) (𝓝[ball 0 1] z) (𝓝 (c₀ + Complex.log 1 + n * tpi)) :=
      ((tendsto_const_nhds.add ((continuousAt_clog Complex.one_mem_slitPlane).tendsto.comp hrt))).add tendsto_const_nhds
    refine h3.congr' ?_
    have h4 : N ∈ 𝓝[ball 0 1] z := by
      rw [hN, inter_comm]
      exact inter_mem_nhdsWithin _ (ball_mem_nhds z hδ)
    filter_upwards [h4] with x hx
    exact (hn x hx).symm
  set L := extendFrom (ball (0 : ℂ) 1) L₁ with hL
  have hLc : ContinuousOn L (finSet f) := continuousOn_extendFrom hB hlim
  have hLb : ∀ z ∈ ball (0 : ℂ) 1, L z = L₁ z := fun z hz => extendFrom_eq (subset_closure hz) (hL₁c z hz)
  refine ⟨L, hLc, fun z hz => ?_, ?_⟩
  · rcases (mem_closedBall_zero_iff.1 hz.1).lt_or_eq with hz1 | hz1
    · have hzb := mem_ball_zero_iff.2 hz1
      rw [hLb z hzb, hL₁e z hzb, hgz]
    · have hne : (𝓝[ball 0 1] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hB hz)
      have h1 : Tendsto (fun x => Complex.exp (L x) * x) (𝓝[ball 0 1] z) (𝓝 (Complex.exp (L z) * z)) :=
        ((Complex.continuous_exp.continuousAt.tendsto.comp ((hLc z hz).mono (ball_fin h hf)).tendsto)).mul continuousWithinAt_id.tendsto
      have h2 : Tendsto G (𝓝[ball 0 1] z) (𝓝 (G z)) := ((coord_cont hf hz1.le hz.2).mono ball_subset_closedBall).tendsto
      refine tendsto_nhds_unique (h1.congr' ?_) h2
      filter_upwards [self_mem_nhdsWithin] with x hx
      rw [hLb x hx, hL₁e x hx, hgz]
  · rw [hLb 0 h0, hL₁]
    simp

end

section
variable {e : Exp} {m : Curve × Curve} (h : Fine e m)

theorem exp_fin {ζ : ℂ} (hζ : ζ ∈ logDom e m) : Complex.exp ζ ∈ finSet (bare e m).diskChart :=
  ⟨by rw [mem_closedBall_zero_iff, Complex.norm_exp]; exact Real.exp_le_one_iff.2 hζ.1, hζ.2⟩

/-- The function `ζ + L (exp ζ)` is the only `log` of the chart. -/
theorem logChart_unique {L : ℂ → ℂ} (hLc : ContinuousOn L (finSet (bare e m).diskChart))
    (hLe : ∀ z ∈ finSet (bare e m).diskChart, Complex.exp (L z) * z = localCoord (bare e m).diskChart z)
    (hL0 : L 0 = (Real.log (deriv (localCoord (bare e m).diskChart) 0).re : ℝ)) (h00 : (0 : ℂ) ∈ finSet (bare e m).diskChart)
    (hin : ball (0 : ℂ) 1 ⊆ finSet (bare e m).diskChart) :
    IsLogChart e m (fun ζ => ζ + L (Complex.exp ζ)) ∧
      ∀ G, IsLogChart e m G → ∀ ζ ∈ logDom e m, G ζ = ζ + L (Complex.exp ζ) := by
  have hcont : ContinuousOn (fun ζ => ζ + L (Complex.exp ζ)) (logDom e m) :=
    continuousOn_id.add (hLc.comp Complex.continuous_exp.continuousOn fun ζ hζ => exp_fin hζ)
  have hexp : ∀ ζ ∈ logDom e m, Complex.exp (ζ + L (Complex.exp ζ)) = value ((bare e m).diskChart (pt (Complex.exp ζ))) := by
    intro ζ hζ
    rw [Complex.exp_add, mul_comm]
    exact hLe _ (exp_fin hζ)
  have hlim : Tendsto (fun ζ => L (Complex.exp ζ)) (comap Complex.re atBot ⊓ 𝓟 (logDom e m)) (𝓝 (L 0)) := by
    have h1 : Tendsto Complex.exp (comap Complex.re atBot ⊓ 𝓟 (logDom e m)) (𝓝[finSet (bare e m).diskChart] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨(Complex.tendsto_exp_comap_re_atBot.mono_left inf_le_left), ?_⟩
      exact Filter.mem_inf_of_right (fun ζ hζ => exp_fin hζ)
    exact (hLc 0 h00).tendsto.comp h1
  refine ⟨⟨hcont, hexp, ?_⟩, ?_⟩
  · have := hlim
    rw [hL0] at this
    refine this.congr fun ζ => ?_
    ring
  · rintro G ⟨hGc, hGe, hGl⟩ ζ hζ
    -- the half line to the left of `ζ`
    set l : ℝ → ℂ := fun s => ζ - s with hl
    have hlm : ∀ s ∈ Ici (0 : ℝ), l s ∈ logDom e m := by
      intro s hs
      rcases (mem_Ici.1 hs).eq_or_lt with h1 | h1
      · rw [hl]; simp only [← h1, Complex.ofReal_zero, sub_zero]; exact hζ
      · have h2 : (l s).re < 0 := by
          have := hζ.1
          simp only [hl, Complex.sub_re, Complex.ofReal_re]; linarith
        refine ⟨h2.le, (hin ?_).2⟩
        rw [mem_ball_zero_iff, Complex.norm_exp]
        rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 h2
    have hlc : Continuous l := by fun_prop
    obtain ⟨n, hn⟩ := exp_const (A := fun s => G (l s)) (B := fun s => l s + L (Complex.exp (l s))) (isPreconnected_Ici (a := (0 : ℝ)))
      (hGc.comp hlc.continuousOn hlm) (hcont.comp hlc.continuousOn hlm) (fun s hs => (hGe _ (hlm s hs)).trans (hexp _ (hlm s hs)).symm)
    have hlt : Tendsto l atTop (comap Complex.re atBot ⊓ 𝓟 (logDom e m)) := by
      refine tendsto_inf.2 ⟨tendsto_comap_iff.2 ?_, tendsto_principal.2 ?_⟩
      · have : (Complex.re ∘ l) = fun s => ζ.re - s := by funext s; simp [hl]
        rw [this]
        exact tendsto_const_nhds.add_atBot tendsto_neg_atTop_atBot |>.congr fun s => by ring
      · filter_upwards [Ici_mem_atTop (0 : ℝ)] with s hs
        exact hlm s hs
    have h1 := hGl.comp hlt
    have h2 := hlim.comp hlt
    rw [hL0] at h2
    have h3 : Tendsto (fun _ : ℝ => (n : ℂ) * tpi) atTop (𝓝 0) := by
      have := h1.sub h2
      rw [sub_self] at this
      refine this.congr' ?_
      filter_upwards [Ici_mem_atTop (0 : ℝ)] with s hs
      simp only [Function.comp]
      rw [hn s hs]; ring
    have h4 : (n : ℂ) * tpi = 0 := tendsto_nhds_unique tendsto_const_nhds h3
    have h5 := hn 0 self_mem_Ici
    simp only [hl, Complex.ofReal_zero, sub_zero, h4, add_zero] at h5
    exact h5

include h in
/-- **The chart logarithm on the circle.** -/
theorem edgeLog_eq : ∃ L : ℂ → ℂ, ContinuousOn L (finSet (bare e m).diskChart) ∧
    (∀ z ∈ finSet (bare e m).diskChart, Complex.exp (L z) * z = localCoord (bare e m).diskChart z) ∧ (L 0).im = 0 ∧
    ∀ y : ℝ, edge e m y ≠ pole → edgeLog e m y = y * Complex.I + L (cis y) := by
  have hf := disk_spec h
  obtain ⟨L, hLc, hLe, hL0⟩ := exists_radLog h hf
  obtain ⟨h1, h2⟩ := logChart_unique hLc hLe hL0 (ball_fin h hf (mem_ball_self one_pos)) (ball_fin h hf)
  refine ⟨L, hLc, hLe, by rw [hL0, Complex.ofReal_im], fun y hy => ?_⟩
  have h3 : IsLogChart e m (logChart e m) := Classical.epsilon_spec (p := IsLogChart e m) ⟨_, h1⟩
  refine h2 _ h3 _ ⟨by simp, hy⟩

end

end IGBlueprint.Lib.N78_Dec

import IGBlueprint.Lib.PrintedP16CutoffWord
import IGBlueprint.Lib.PrintedP16CutoffArc
import IGBlueprint.Lib.PrintedP16CutoffK3

/-!
# Components cut off by the path: the values on the circle do not change

`step8_of` is the piece `Step8`, from the pieces `Step7` and `Labels`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.PrintedIV.Cutoff

open IGBlueprint.Lib

private theorem cis_eq_iff {a b : ℝ} (h : cis a = cis b) : ∃ n : ℤ, a = b + 2 * π * n := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  refine ⟨n, ?_⟩
  have := congrArg Complex.im hn
  simp at this
  linarith

private theorem cis_ne_one {θ : ℝ} (h₀ : 0 < θ) (h₁ : θ < 2 * π) : cis θ ≠ 1 := fun h => by
  obtain ⟨n, hn⟩ := cis_eq_iff (a := θ) (b := 0) (by rw [h]; simp [cis])
  rw [zero_add] at hn
  have h2 : (0 : ℝ) < n := by
    by_contra hc; push Not at hc
    nlinarith [Real.pi_pos]
  have h3 : (n : ℝ) < 1 := by
    by_contra hc; push Not at hc
    nlinarith [Real.pi_pos]
  have h4 : 0 < n := by exact_mod_cast h2
  have h5 : n < 1 := by exact_mod_cast h3
  omega

private theorem slit_of {w : ℂ} (hw : ‖w‖ = 1) (h : w ≠ 1) : 1 - w ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_contra hc
  push Not at hc
  obtain ⟨h1, h2⟩ := hc
  simp at h1 h2
  have h3 : w.re ≤ 1 := (Complex.re_le_norm w).trans hw.le
  exact h (Complex.ext (by simp; linarith) (by simp [h2]))

/-- A continuous function which avoids the multiples of a full turn stays between the same two. -/
private theorem turn_const {X : Type} [TopologicalSpace X] {s : Set X} (hs : IsPreconnected s)
    {g : X → ℝ} (hg : ContinuousOn g s) (hne : ∀ z ∈ s, ∀ n : ℤ, g z ≠ 2 * π * n)
    {z z' : X} (hz : z ∈ s) (hz' : z' ∈ s) {n n' : ℤ}
    (h : g z ∈ Ioo (2 * π * n) (2 * π * (n + 1)))
    (h' : g z' ∈ Ioo (2 * π * n') (2 * π * (n' + 1))) : n = n' := by
  have key : ∀ {z z' : X}, z ∈ s → z' ∈ s → ∀ {n n' : ℤ},
      g z ∈ Ioo (2 * π * n) (2 * π * (n + 1)) →
      g z' ∈ Ioo (2 * π * n') (2 * π * (n' + 1)) → ¬ n < n' := by
    intro z z' hz hz' n n' h h' hlt
    have h1 : ((n : ℝ) + 1) ≤ n' := by exact_mod_cast hlt
    have h2 : 2 * π * ((n : ℝ) + 1) ≤ 2 * π * n' :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : 2 * π * ((n : ℝ) + 1) ∈ Icc (g z) (g z') := ⟨h.2.le, h2.trans h'.1.le⟩
    obtain ⟨y, hy, he⟩ := hs.intermediate_value hz hz' hg h3
    exact hne y hy (n + 1) (by rw [he]; push_cast; ring)
  exact le_antisymm (not_lt.1 (key hz' hz h' h)) (not_lt.1 (key hz hz' h h'))

private theorem harmonic_lifted_eq (p : Seed) (e : PlaneRay) (t : ℝ) (y : ℂ) :
    (e.lifted p.ρ t).harmonic p.q p.C y =
      p.C - (-e.U t + p.ρ * (-(e.U t + e.X t)) / 2) / Real.sqrt p.q -
        2 / Real.sqrt p.q * (1 - y * cis (e.U t)).arg -
        p.ρ / Real.sqrt p.q * (1 - y * cis (e.U t + e.X t)).arg := by
  unfold PlaneRay.lifted CircleWord.harmonic CircleWord.reciprocal CircleWord.v CircleWord.ρ
    CircleWord.Idx PlaneRay.V
  simp

private theorem cis_mul2 (a b : ℝ) : cis a * cis b = cis (a + b) := by
  unfold cis; rw [← Complex.exp_add]; push_cast; ring_nf

private theorem harmonic_continuousAt (p : Seed) (e : PlaneRay) (t X : ℝ)
    (h₁ : cis (X + e.U t) ≠ 1) (h₂ : cis (X + (e.U t + e.X t)) ≠ 1) :
    ContinuousAt ((e.lifted p.ρ t).harmonic p.q p.C) (cis X) := by
  have hc : ∀ a : ℝ, cis (X + a) ≠ 1 →
      ContinuousAt (fun y : ℂ => (1 - y * cis a).arg) (cis X) := fun a ha => by
    refine ContinuousAt.comp (g := Complex.arg) (f := fun y : ℂ => 1 - y * cis a)
      (Complex.continuousAt_arg ?_) (by fun_prop)
    rw [cis_mul2]
    exact slit_of (N24_3Fin.norm_cis' _) ha
  rw [funext (harmonic_lifted_eq p e t)]
  exact (continuousAt_const.sub (continuousAt_const.mul (hc _ h₁))).sub
    (continuousAt_const.mul (hc _ h₂))

theorem step8_of (h7 : Step7) (hL : Labels) : Step8 := by
  intro p e F LF LD S t₀ α β hp hA hcoh hB ht₀ hαβ hβ hgood
  obtain ⟨P, Q, k, ⟨j₀, k₀, hk⟩, hPc, hQc, hPQ⟩ := h7 p e F LF LD S t₀ hp hA hB ht₀
  have hIoo : ∀ {m : ℝ}, m ∈ Ioo α β → m ∈ Icc α β := fun h => Ioo_subset_Icc_self h
  have hg : ∀ t ∈ Ico t₀ S, ∀ u ∈ Icc α β, cis u ∈ good e F S t := fun t ht u hu =>
    k3 e F S t₀ t hA ht.1 ht.2 (hgood u hu)
  have hW : ∀ u ∈ Icc α β, cis u ∈ D ∪ good e F S t₀ := fun u hu => Or.inr (hgood u hu)
  -- the two logarithms at a boundary point
  have phase : ∀ t ∈ Ico t₀ S, ∀ u ∈ Icc α β, ∀ X : ℝ, BdryValue (psi e F t) u (cis X) →
      ∃ M N : ℤ, (P t (cis u)).im = X + 2 * π * M ∧ (Q t (cis u)).im = X - u + 2 * π * N ∧
        (P t (cis u)).re = 0 := by
    intro t ht u hu X hX
    have hne : (𝓝[D] cis u).NeBot := neBot_circle (cis_on_circle u)
    have hsub : D ⊆ D ∪ good e F S t₀ := subset_union_left
    have hcont : ∀ R : ℝ → ℂ → ℂ, ContinuousOn (Function.uncurry R)
        (Ico t₀ S ×ˢ (D ∪ good e F S t₀)) →
        Tendsto (R t) (𝓝[D] cis u) (𝓝 (R t (cis u))) := fun R hR => by
      have h1 : ContinuousOn (R t) (D ∪ good e F S t₀) :=
        hR.comp (Continuous.prodMk_right t).continuousOn fun y hy => ⟨ht, hy⟩
      exact (h1 _ (hW u hu)).mono_left (nhdsWithin_mono _ hsub)
    have eP : Complex.exp (P t (cis u)) = cis X := by
      refine tendsto_nhds_unique (Complex.continuous_exp.continuousAt.tendsto.comp (hcont P hPc))
        (hX.congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact (hPQ t ht y hy).1.symm
    have hre : (P t (cis u)).re = 0 := by
      have h1 := congrArg (‖·‖) eP
      rwa [Complex.norm_exp, N24_3Fin.norm_cis', Real.exp_eq_one_iff] at h1
    have hPim : cis (P t (cis u)).im = cis X := by
      rw [← eP, cis]
      conv_rhs => rw [← Complex.re_add_im (P t (cis u)), hre]
      simp
    obtain ⟨⟨N₁, G, hN₁, hsub₁, hGd, hGi, hGe⟩, -⟩ := arcLift e F S t u u hA ht.2 le_rfl
      (by unfold fullTurn; linarith [Real.pi_pos]) fun v hv => by
        rw [Icc_self, mem_singleton_iff] at hv
        exact hv ▸ hg t ht u hu
    have huN : cis u ∈ N₁ := hsub₁ (mem_image_of_mem cis (left_mem_Icc.2 le_rfl))
    obtain ⟨-, N₂, G₂, hN₂, huN₂, hG₂d, hG₂e, hG₂c, -⟩ := hg t ht u hu
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hN₁.inter hN₂) (cis u) ⟨huN, huN₂⟩
    have eq12 : ∀ z ∈ ball (cis u) ε, z ∈ circle → G z = G₂ z := fun z hz hzc => by
      have : (𝓝[D] z).NeBot := neBot_circle hzc
      have h1 : Tendsto G (𝓝[D] z) (𝓝 (G z)) :=
        (hGd.continuousOn.continuousAt (hN₁.mem_nhds (hball hz).1)).continuousWithinAt
      have h2 : Tendsto G₂ (𝓝[D] z) (𝓝 (G₂ z)) :=
        (hG₂d.continuousOn.continuousAt (hN₂.mem_nhds (hball hz).2)).continuousWithinAt
      refine tendsto_nhds_unique (h1.congr' ?_) h2
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hz)] with y hy hyb
      rw [hGe ⟨(hball hyb).1, hy⟩, hG₂e ⟨(hball hyb).2, hy⟩]
    have hGu : G (cis u) = cis X := by
      have h1 : Tendsto G (𝓝[D] cis u) (𝓝 (G (cis u))) :=
        (hGd.continuousOn.continuousAt (hN₁.mem_nhds huN)).continuousWithinAt
      refine tendsto_nhds_unique (h1.congr' ?_) hX
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (hN₁.mem_nhds huN)] with y hy hyN
      exact hGe ⟨hyN, hy⟩
    have eQ : Complex.exp (Q t (cis u)) = deriv G (cis u) := by
      have h1 : Tendsto (deriv G) (𝓝[D] cis u) (𝓝 (deriv G (cis u))) :=
        ((hGd.deriv hN₁).continuousOn.continuousAt (hN₁.mem_nhds huN)).continuousWithinAt
      refine tendsto_nhds_unique (Complex.continuous_exp.continuousAt.tendsto.comp (hcont Q hQc))
        (h1.congr' ?_)
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (hN₁.mem_nhds huN)] with y hy hyN
      have h2 : G =ᶠ[𝓝 y] psi e F t :=
        hGe.eventuallyEq_of_mem ((hN₁.inter isOpen_ball).mem_nhds ⟨hyN, hy⟩)
      rw [Function.comp_apply, (hPQ t ht y hy).2.1]
      exact h2.deriv_eq
    obtain ⟨r, hr, har⟩ := angular_pos (f := G) isOpen_ball
      (hGd.mono fun z hz => (hball hz).1) (hGi.mono fun z hz => (hball hz).1)
      (fun z hz h1 => by
        have hzD : z ∈ D := mem_D.2 h1
        rw [hGe ⟨(hball hz).1, hzD⟩]
        exact (hA.psi_mem ht.2 hzD).1.1)
      (fun z hz h1 => by
        have hzc : z ∈ circle := mem_sphere_zero_iff_norm.2 h1
        rw [eq12 z hz hzc]
        exact mem_sphere_zero_iff_norm.1 (hG₂c z ⟨(hball hz).2, hzc⟩))
      (u := u) (mem_ball_self hε)
    have eQ' : Complex.exp (Q t (cis u)) = r * cis (X - u) := by
      rw [eQ, show X - u = X + -u by ring, ← cis_mul2, ← mul_assoc, ← hGu, ← har,
        mul_comm (cis u), mul_assoc, cis_mul_neg, mul_one]
    have hQre : Real.exp (Q t (cis u)).re = r := by
      have h1 := congrArg (‖·‖) eQ'
      rwa [Complex.norm_exp, norm_mul, N24_3Fin.norm_cis', mul_one, Complex.norm_real,
        Real.norm_of_nonneg hr.le] at h1
    have hQim : cis (Q t (cis u)).im = cis (X - u) := by
      have h1 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
      refine mul_left_cancel₀ h1 ?_
      rw [← eQ', ← hQre, Complex.ofReal_exp]
      show Complex.exp _ * Complex.exp (((Q t (cis u)).im : ℂ) * Complex.I) = _
      rw [← Complex.exp_add, Complex.re_add_im]
    obtain ⟨M, hM⟩ := cis_eq_iff hPim
    obtain ⟨N, hN⟩ := cis_eq_iff hQim
    exact ⟨M, N, hM, hN, hre⟩
  -- the value of the corrected mean there
  have value : ∀ t ∈ Ico t₀ S, ∀ u ∈ Icc α β, ∀ X : ℝ, BdryValue (psi e F t) u (cis X) →
      cis (X + e.U t) ≠ 1 → cis (X + (e.U t + e.X t)) ≠ 1 →
      BdryValue (Ht p e F LF LD t) u ((e.lifted p.ρ t).harmonic p.q p.C (cis X) +
        p.a * (P t (cis u)).im - p.σ * (Q t (cis u)).im + k) := by
    intro t ht u hu X hX h₁ h₂
    have hcont : ∀ R : ℝ → ℂ → ℂ, ContinuousOn (Function.uncurry R)
        (Ico t₀ S ×ˢ (D ∪ good e F S t₀)) →
        Tendsto (R t) (𝓝[D] cis u) (𝓝 (R t (cis u))) := fun R hR => by
      have h1 : ContinuousOn (R t) (D ∪ good e F S t₀) :=
        hR.comp (Continuous.prodMk_right t).continuousOn fun y hy => ⟨ht, hy⟩
      exact (h1 _ (hW u hu)).mono_left (nhdsWithin_mono _ subset_union_left)
    obtain ⟨-, -, -, -, hre⟩ := phase t ht u hu X hX
    have h1 := (harmonic_continuousAt p e t X h₁ h₂).tendsto.comp hX
    have h2 := (Complex.continuous_im.tendsto _).comp (hcont P hPc)
    have h3 := (Complex.continuous_im.tendsto _).comp (hcont Q hQc)
    have h4 := (Complex.continuous_re.tendsto _).comp (hcont P hPc)
    have h5 := (((h1.add (h2.const_mul p.a)).sub (h3.const_mul p.σ)).add
      (h4.const_mul p.b)).add_const k
    rw [hre, mul_zero, add_zero] at h5
    refine h5.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (hPQ t ht y hy).2.2.symm
  -- the data of the word and of the labels
  have hX2 : ∀ t ∈ Ico t₀ S, e.X t ∈ Icc 0 fullTurn := fun t ht => (hA.1.2.2.2 t ht.2.le).1
  have hUc : ContinuousOn (fun z : ℝ × ℝ => e.U z.1) (Ico t₀ S ×ˢ Icc α β) :=
    hA.1.2.1.comp continuousOn_fst fun z hz => (mem_Iic.2 hz.1.2.le)
  have hRc : ∀ R : ℝ → ℂ → ℂ, ContinuousOn (Function.uncurry R)
      (Ico t₀ S ×ˢ (D ∪ good e F S t₀)) →
      ContinuousOn (fun z : ℝ × ℝ => (R z.1 (cis z.2)).im) (Ico t₀ S ×ˢ Icc α β) := fun R hR =>
    Complex.continuous_im.comp_continuousOn
      (hR.comp (continuous_fst.prodMk (cont_cis.comp continuous_snd)).continuousOn
        fun z hz => ⟨hz.1, hW _ hz.2⟩)
  have hprod : IsPreconnected (Ico t₀ S ×ˢ Icc α β) :=
    isPreconnected_Ico.prod isPreconnected_Icc
  -- the difference of the two turning numbers is one integer
  have hd : ∃ d : ℤ, ∀ t ∈ Ico t₀ S, ∀ u ∈ Icc α β,
      (P t (cis u)).im - (Q t (cis u)).im - u = 2 * π * d := by
    have hint : ∀ z ∈ Ico t₀ S ×ˢ Icc α β, ∃ n : ℤ,
        (P z.1 (cis z.2)).im - (Q z.1 (cis z.2)).im - z.2 = 2 * π * n := by
      rintro ⟨t, u⟩ ⟨ht, hu⟩
      obtain ⟨-, x, -, -, -, hx⟩ := arcLift e F S t u u hA ht.2 le_rfl
        (by unfold fullTurn; linarith [Real.pi_pos]) fun v hv => by
          rw [Icc_self, mem_singleton_iff] at hv
          exact hv ▸ hg t ht u hu
      obtain ⟨M, N, hM, hN, -⟩ := phase t ht u hu (x u) (hx u (left_mem_Icc.2 le_rfl)).1
      exact ⟨M - N, by dsimp only; rw [hM, hN]; push_cast; ring⟩
    have h0 : (t₀, α) ∈ Ico t₀ S ×ˢ Icc α β := ⟨⟨le_rfl, ht₀⟩, left_mem_Icc.2 hαβ⟩
    obtain ⟨d, hd⟩ := hint _ h0
    refine ⟨d, fun t ht u hu => ?_⟩
    obtain ⟨n, hn⟩ := hint (t, u) ⟨ht, hu⟩
    set g : ℝ × ℝ → ℝ := fun z => (P z.1 (cis z.2)).im - (Q z.1 (cis z.2)).im - z.2 + π with hgd
    have hgc : ContinuousOn g (Ico t₀ S ×ˢ Icc α β) :=
      (((hRc P hPc).sub (hRc Q hQc)).sub continuousOn_snd).add continuousOn_const
    have hne : ∀ z ∈ Ico t₀ S ×ˢ Icc α β, ∀ m : ℤ, g z ≠ 2 * π * m := fun z hz m h => by
      obtain ⟨n', hn'⟩ := hint z hz
      rw [hgd] at h
      dsimp only at h
      rw [hn'] at h
      have h1 : ((2 * (m - n') : ℤ) : ℝ) = (1 : ℤ) := by
        have h2 : π * (2 * ((m : ℝ) - n')) = π * 1 := by linear_combination -h
        have := mul_left_cancel₀ Real.pi_ne_zero h2
        exact_mod_cast this
      have h3 : 2 * (m - n') = 1 := by exact_mod_cast h1
      omega
    have hin : ∀ (z : ℝ × ℝ) (m : ℤ),
        (P z.1 (cis z.2)).im - (Q z.1 (cis z.2)).im - z.2 = 2 * π * m →
        g z ∈ Ioo (2 * π * m) (2 * π * (m + 1)) := fun z m h => by
      rw [hgd]; dsimp only; rw [h]
      constructor <;> nlinarith [Real.pi_pos]
    have := turn_const hprod hgc hne (z := (t, u)) (z' := (t₀, α)) ⟨ht, hu⟩ h0
      (hin (t, u) n hn) (hin (t₀, α) d hd)
    rw [← this]; exact hn
  obtain ⟨d, hd⟩ := hd
  -- the value on a point of one label
  have left : ∀ t ∈ Ico t₀ S, ∀ u ∈ Icc α β, ∀ X ∈ leftArc e t,
      BdryValue (psi e F t) u (cis X) → ∀ M : ℤ, (P t (cis u)).im = X + 2 * π * M →
      BdryValue (Ht p e F LF LD t) u
        (leftData p u + ((M + j₀ : ℤ) * p.r + (d + k₀ : ℤ) * (fullTurn * p.σ))) := by
    intro t ht u hu X hXl hX M hM
    have h1 : -e.U t - e.X t < X := hXl.1
    have h2 : X < -e.U t := hXl.2
    have hX' := hX2 t ht
    have hXb : e.X t ≤ 2 * π := hX'.2
    have n1 : cis (X + e.U t) ≠ 1 := by
      have : cis (X + e.U t + 2 * π) ≠ 1 := cis_ne_one (by linarith) (by linarith)
      rwa [show cis (X + e.U t + 2 * π) = cis (X + e.U t) by
        rw [← cis_mul2]; simp [cis, Complex.exp_two_pi_mul_I]] at this
    have n2 : cis (X + (e.U t + e.X t)) ≠ 1 := cis_ne_one (by linarith) (by linarith [hX'.1])
    have h3 := value t ht u hu X hX n1 n2
    have h4 := (wordData p e t hp hX').1 X hXl
    have hQ : (Q t (cis u)).im = X - u + 2 * π * ((M : ℝ) - d) := by
      have := hd t ht u hu
      linear_combination hM - this
    have ha : p.a = p.σ + p.r / (2 * π) := by unfold Seed.a Seed.A fullTurn; ring
    have hπ : (π : ℝ) ≠ 0 := Real.pi_ne_zero
    have key : (e.lifted p.ρ t).harmonic p.q p.C (cis X) + p.a * (P t (cis u)).im -
        p.σ * (Q t (cis u)).im + k =
        leftData p u + ((M + j₀ : ℤ) * p.r + (d + k₀ : ℤ) * (fullTurn * p.σ)) := by
      rw [show (e.lifted p.ρ t).harmonic p.q p.C (cis X) = leftData p X - p.a * X by linarith,
        hM, hQ, hk, ha]
      unfold leftData fullTurn
      push_cast
      field_simp
      ring
    rwa [key] at h3
  have right : ∀ t ∈ Ico t₀ S, ∀ u ∈ Icc α β, ∀ X ∈ rightArc e t,
      BdryValue (psi e F t) u (cis X) → ∀ M : ℤ, (P t (cis u)).im = X + 2 * π * M →
      BdryValue (Ht p e F LF LD t) u
        (rightData p u + ((M + j₀ : ℤ) * p.r + (d + k₀ : ℤ) * (fullTurn * p.σ))) := by
    intro t ht u hu X hXr hX M hM
    have h1 : -e.U t < X := hXr.1
    have h2 : X < -e.U t + 2 * π - e.X t := hXr.2
    have hX' := hX2 t ht
    have hXa : 0 ≤ e.X t := hX'.1
    have n1 : cis (X + e.U t) ≠ 1 := cis_ne_one (by linarith) (by linarith)
    have n2 : cis (X + (e.U t + e.X t)) ≠ 1 := cis_ne_one (by linarith) (by linarith)
    have h3 := value t ht u hu X hX n1 n2
    have h4 := (wordData p e t hp hX').2 X hXr
    have hQ : (Q t (cis u)).im = X - u + 2 * π * ((M : ℝ) - d) := by
      have := hd t ht u hu
      linear_combination hM - this
    have ha : p.a = p.σ + p.r / (2 * π) := by unfold Seed.a Seed.A fullTurn; ring
    have hπ : (π : ℝ) ≠ 0 := Real.pi_ne_zero
    have key : (e.lifted p.ρ t).harmonic p.q p.C (cis X) + p.a * (P t (cis u)).im -
        p.σ * (Q t (cis u)).im + k =
        rightData p u + ((M + j₀ : ℤ) * p.r + (d + k₀ : ℤ) * (fullTurn * p.σ)) := by
      rw [show (e.lifted p.ρ t).harmonic p.q p.C (cis X) = rightData p X - p.a * X by linarith,
        hM, hQ, hk, ha]
      unfold rightData fullTurn
      push_cast
      field_simp
      ring
    rwa [key] at h3
  -- the labels persist
  have lab : ∀ t ∈ Ico t₀ S, ∀ u ∈ Icc α β,
      (SeenIn e F t₀ u (leftArc e t₀) → SeenIn e F t u (leftArc e t)) ∧
      (SeenIn e F t₀ u (rightArc e t₀) → SeenIn e F t u (rightArc e t)) ∧
      (SeenAtMark e F t₀ u → SeenAtMark e F t u) := by
    intro t ht u hu
    rcases ht.1.eq_or_lt with h | h
    · subst h; exact ⟨id, id, id⟩
    · exact hL e F S t₀ t u hA hcoh h ht.2 (hgood u hu)
  -- an arc of one label: the turning number does not depend on the time or the point
  have turnL : (∀ u ∈ Icc α β, SeenIn e F t₀ u (leftArc e t₀)) → ∃ M : ℤ,
      ∀ t ∈ Ico t₀ S, ∀ u ∈ Icc α β, ∃ X ∈ leftArc e t,
        BdryValue (psi e F t) u (cis X) ∧ (P t (cis u)).im = X + 2 * π * M := by
    intro hl
    set g : ℝ × ℝ → ℝ := fun z => (P z.1 (cis z.2)).im + e.U z.1 with hgd
    have hgc : ContinuousOn g (Ico t₀ S ×ˢ Icc α β) := (hRc P hPc).add hUc
    have key : ∀ z ∈ Ico t₀ S ×ˢ Icc α β, ∃ M : ℤ, ∃ X ∈ leftArc e z.1,
        BdryValue (psi e F z.1) z.2 (cis X) ∧ (P z.1 (cis z.2)).im = X + 2 * π * M ∧
        g z ∈ Ioo (2 * π * ((M - 1 : ℤ) : ℝ)) (2 * π * (((M - 1 : ℤ) : ℝ) + 1)) := by
      rintro ⟨t, u⟩ ⟨ht, hu⟩
      obtain ⟨X, hXl, hX⟩ := (lab t ht u hu).1 (hl u hu)
      obtain ⟨M, -, hM, -, -⟩ := phase t ht u hu X hX
      refine ⟨M, X, hXl, hX, hM, ?_⟩
      have h1 : -e.U t - e.X t < X := hXl.1
      have h2 : X < -e.U t := hXl.2
      have h3 : e.X t ≤ 2 * π := (hX2 t ht).2
      rw [hgd]; dsimp only; rw [hM]; push_cast
      constructor <;> linarith
    have hne : ∀ z ∈ Ico t₀ S ×ˢ Icc α β, ∀ m : ℤ, g z ≠ 2 * π * m := by
      intro z hz m h
      obtain ⟨M, -, -, -, -, hI⟩ := key z hz
      rw [h] at hI
      have h1 := lt_of_mul_lt_mul_left hI.1 (by positivity)
      have h2 := lt_of_mul_lt_mul_left hI.2 (by positivity)
      have h3 : M - 1 < m := by exact_mod_cast h1
      have h4 : m < M - 1 + 1 := by exact_mod_cast h2
      omega
    have h0 : (t₀, α) ∈ Ico t₀ S ×ˢ Icc α β := ⟨⟨le_rfl, ht₀⟩, left_mem_Icc.2 hαβ⟩
    obtain ⟨M₀, -, -, -, -, hI₀⟩ := key _ h0
    refine ⟨M₀, fun t ht u hu => ?_⟩
    obtain ⟨M, X, hXl, hX, hM, hI⟩ := key (t, u) ⟨ht, hu⟩
    have := turn_const hprod hgc hne (z := (t, u)) (z' := (t₀, α)) ⟨ht, hu⟩ h0 hI hI₀
    obtain rfl : M = M₀ := by omega
    exact ⟨X, hXl, hX, hM⟩
  have turnR : (∀ u ∈ Icc α β, SeenIn e F t₀ u (rightArc e t₀)) → ∃ M : ℤ,
      ∀ t ∈ Ico t₀ S, ∀ u ∈ Icc α β, ∃ X ∈ rightArc e t,
        BdryValue (psi e F t) u (cis X) ∧ (P t (cis u)).im = X + 2 * π * M := by
    intro hl
    set g : ℝ × ℝ → ℝ := fun z => (P z.1 (cis z.2)).im + e.U z.1 with hgd
    have hgc : ContinuousOn g (Ico t₀ S ×ˢ Icc α β) := (hRc P hPc).add hUc
    have key : ∀ z ∈ Ico t₀ S ×ˢ Icc α β, ∃ M : ℤ, ∃ X ∈ rightArc e z.1,
        BdryValue (psi e F z.1) z.2 (cis X) ∧ (P z.1 (cis z.2)).im = X + 2 * π * M ∧
        g z ∈ Ioo (2 * π * (M : ℝ)) (2 * π * ((M : ℝ) + 1)) := by
      rintro ⟨t, u⟩ ⟨ht, hu⟩
      obtain ⟨X, hXr, hX⟩ := (lab t ht u hu).2.1 (hl u hu)
      obtain ⟨M, -, hM, -, -⟩ := phase t ht u hu X hX
      refine ⟨M, X, hXr, hX, hM, ?_⟩
      have h1 : -e.U t < X := hXr.1
      have h2 : X < -e.U t + 2 * π - e.X t := hXr.2
      have h3 : 0 ≤ e.X t := (hX2 t ht).1
      rw [hgd]; dsimp only; rw [hM]
      constructor <;> linarith
    have hne : ∀ z ∈ Ico t₀ S ×ˢ Icc α β, ∀ m : ℤ, g z ≠ 2 * π * m := by
      intro z hz m h
      obtain ⟨M, -, -, -, -, hI⟩ := key z hz
      rw [h] at hI
      have h1 := lt_of_mul_lt_mul_left hI.1 (by positivity)
      have h2 := lt_of_mul_lt_mul_left hI.2 (by positivity)
      have h3 : M < m := by exact_mod_cast h1
      have h4 : m < M + 1 := by exact_mod_cast h2
      omega
    have h0 : (t₀, α) ∈ Ico t₀ S ×ˢ Icc α β := ⟨⟨le_rfl, ht₀⟩, left_mem_Icc.2 hαβ⟩
    obtain ⟨M₀, -, -, -, -, hI₀⟩ := key _ h0
    refine ⟨M₀, fun t ht u hu => ?_⟩
    obtain ⟨M, X, hXr, hX, hM, hI⟩ := key (t, u) ⟨ht, hu⟩
    have := turn_const hprod hgc hne (z := (t, u)) (z' := (t₀, α)) ⟨ht, hu⟩ h0 hI hI₀
    obtain rfl : M = M₀ := by omega
    exact ⟨X, hXr, hX, hM⟩
  refine ⟨fun hl => ?_, fun hr => ?_, fun m hm hmark => ?_⟩
  · obtain ⟨M, hM⟩ := turnL hl
    refine ⟨_, ⟨M + j₀, d + k₀, rfl⟩, fun t ht u hu => ?_⟩
    obtain ⟨X, hXl, hX, hP⟩ := hM t ht u hu
    exact left t ht u hu X hXl hX M hP
  · obtain ⟨M, hM⟩ := turnR hr
    refine ⟨_, ⟨M + 1 + j₀, d + k₀, rfl⟩, fun t ht u hu => ?_⟩
    obtain ⟨X, hXr, hX, hP⟩ := hM t ht u hu
    convert right t ht u hu X hXr hX M hP using 1
    push_cast; ring
  -- through the mark: one lift of the arc, left after the mark and right before it
  have split : ∀ t ∈ Ico t₀ S, ∃ M : ℤ,
      (∀ u ∈ Ico α m, ∃ X ∈ rightArc e t, BdryValue (psi e F t) u (cis X) ∧
        (P t (cis u)).im = X + 2 * π * ((M - 1 : ℤ) : ℝ)) ∧
      (∀ u ∈ Ioc m β, ∃ X ∈ leftArc e t, BdryValue (psi e F t) u (cis X) ∧
        (P t (cis u)).im = X + 2 * π * M) := by
    intro t ht
    have hmI := hIoo hm
    obtain ⟨-, x, hxc, hxm, hx2, hx⟩ := arcLift e F S t α β hA ht.2 hαβ hβ (hg t ht)
    have hx2' : x β < x α + 2 * π := hx2
    have hmk : BdryValue (psi e F t) m (cis (-e.U t - e.X t)) := (lab t ht m hmI).2.2 hmark
    have hne : (𝓝[D] cis m).NeBot := neBot_circle (cis_on_circle m)
    obtain ⟨j, hj⟩ := cis_eq_iff (tendsto_nhds_unique (hx m hmI).1 hmk)
    set y : ℝ → ℝ := fun u => x u - 2 * π * j with hy
    have hym : y m = -e.U t - e.X t := by rw [hy]; dsimp only; rw [hj]; ring
    have hyc : ContinuousOn y (Icc α β) := hxc.sub continuousOn_const
    have hyX : ∀ u ∈ Icc α β, BdryValue (psi e F t) u (cis (y u)) := fun u hu => by
      have : cis (y u) = cis (x u) := by
        rw [hy]; dsimp only
        unfold cis
        rw [show (((x u - 2 * π * j : ℝ)) : ℂ) * Complex.I =
          (x u : ℂ) * Complex.I + ((-j : ℤ) : ℂ) * (2 * π * Complex.I) by push_cast; ring,
          Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      rw [this]; exact (hx u hu).1
    have htip : ∀ u ∈ Icc α β, ∀ n : ℤ, y u ≠ -e.U t + 2 * π * n := fun u hu n h => by
      apply (hx u hu).2
      have h1 : x u = -e.U t + ((j + n : ℤ) : ℝ) * (2 * π) := by
        rw [hy] at h; dsimp only at h; push_cast; linear_combination h
      rw [h1]
      unfold cis
      rw [show (((-e.U t + ((j + n : ℤ) : ℝ) * (2 * π) : ℝ)) : ℂ) * Complex.I =
        ((-e.U t : ℝ) : ℂ) * Complex.I + ((j + n : ℤ) : ℂ) * (2 * π * Complex.I) by
          push_cast; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have hX' := hX2 t ht
    have hXa : 0 ≤ e.X t := hX'.1
    have hXb : e.X t ≤ 2 * π := hX'.2
    have hR : ∀ u ∈ Ico α m, y u + 2 * π ∈ rightArc e t := fun u hu => by
      have huI : u ∈ Icc α β := ⟨hu.1, hu.2.le.trans hmI.2⟩
      have h1 : y u < y m := by
        have := hxm huI hmI hu.2
        rw [hy]; dsimp only; linarith
      have h2 : y m - 2 * π < y u := by
        have h3 := hxm.monotoneOn (left_mem_Icc.2 hαβ) huI hu.1
        have h4 := hxm.monotoneOn hmI (right_mem_Icc.2 hαβ) hmI.2
        rw [hy]; dsimp only; linarith
      have h5 : -e.U t - 2 * π < y u := by
        by_contra hc
        push Not at hc
        have h6 : -e.U t - 2 * π ∈ Icc (y u) (y m) := ⟨hc, by rw [hym]; linarith⟩
        obtain ⟨v, hv, he⟩ := intermediate_value_Icc hu.2.le
          (hyc.mono (Icc_subset_Icc huI.1 hmI.2)) h6
        exact htip v ⟨huI.1.trans hv.1, hv.2.trans hmI.2⟩ (-1) (by rw [he]; push_cast; ring)
      rw [hym] at h1
      exact (⟨by linarith, by linarith⟩ : y u + 2 * π ∈ Ioo (-e.U t) (-e.U t + 2 * π - e.X t))
    have hLm : ∀ u ∈ Ioc m β, y u ∈ leftArc e t := fun u hu => by
      have huI : u ∈ Icc α β := ⟨hmI.1.trans hu.1.le, hu.2⟩
      have h1 : y m < y u := by
        have := hxm hmI huI hu.1
        rw [hy]; dsimp only; linarith
      have h5 : y u < -e.U t := by
        by_contra hc
        push Not at hc
        have h6 : -e.U t ∈ Icc (y m) (y u) := ⟨by rw [hym]; linarith, hc⟩
        obtain ⟨v, hv, he⟩ := intermediate_value_Icc hu.1.le
          (hyc.mono (Icc_subset_Icc hmI.1 huI.2)) h6
        exact htip v ⟨hmI.1.trans hv.1, hv.2.trans huI.2⟩ 0 (by rw [he]; simp)
      rw [hym] at h1
      exact ⟨h1, h5⟩
    obtain ⟨M, -, hM, -, -⟩ := phase t ht m hmI (y m) (hyX m hmI)
    have hPy : ∀ u ∈ Icc α β, (P t (cis u)).im = y u + 2 * π * M := by
      intro u hu
      have hint : ∀ v ∈ Icc α β, ∃ n : ℤ, (P t (cis v)).im - y v = 2 * π * n := fun v hv => by
        obtain ⟨n, -, hn, -, -⟩ := phase t ht v hv (y v) (hyX v hv)
        exact ⟨n, by rw [hn]; ring⟩
      set g : ℝ → ℝ := fun v => (P t (cis v)).im - y v + π with hgd
      have hgc : ContinuousOn g (Icc α β) :=
        (((hRc P hPc).comp (Continuous.prodMk_right t).continuousOn
          fun v hv => ⟨ht, hv⟩).sub hyc).add continuousOn_const
      have hne' : ∀ v ∈ Icc α β, ∀ n : ℤ, g v ≠ 2 * π * n := fun v hv n h => by
        obtain ⟨n', hn'⟩ := hint v hv
        rw [hgd] at h
        dsimp only at h
        rw [hn'] at h
        have h2 : π * (2 * ((n : ℝ) - n')) = π * 1 := by linear_combination -h
        have h1 := mul_left_cancel₀ Real.pi_ne_zero h2
        have h3 : 2 * (n - n') = 1 := by exact_mod_cast h1
        omega
      have hin : ∀ (v : ℝ) (n : ℤ), (P t (cis v)).im - y v = 2 * π * n →
          g v ∈ Ioo (2 * π * n) (2 * π * (n + 1)) := fun v n h => by
        rw [hgd]; dsimp only; rw [h]
        constructor <;> nlinarith [Real.pi_pos]
      obtain ⟨n, hn⟩ := hint u hu
      have := turn_const isPreconnected_Icc hgc hne' hu hmI (hin u n hn)
        (hin m M (by rw [hM]; ring))
      rw [this] at hn
      linear_combination hn
    refine ⟨M, fun u hu => ?_, fun u hu => ?_⟩
    · have huI : u ∈ Icc α β := ⟨hu.1, hu.2.le.trans hmI.2⟩
      refine ⟨y u + 2 * π, hR u hu, ?_, ?_⟩
      · have : cis (y u + 2 * π) = cis (y u) := by
          rw [← cis_mul2]; simp [cis, Complex.exp_two_pi_mul_I]
        rw [this]; exact hyX u huI
      · rw [hPy u huI]; push_cast; ring
    · have huI : u ∈ Icc α β := ⟨hmI.1.trans hu.1.le, hu.2⟩
      exact ⟨y u, hLm u hu, hyX u huI, hPy u huI⟩
  obtain ⟨M, -, hM⟩ := split t₀ ⟨le_rfl, ht₀⟩
  have hconst : ∀ t ∈ Ico t₀ S, ∀ M' : ℤ,
      (∀ u ∈ Ioc m β, ∃ X ∈ leftArc e t, BdryValue (psi e F t) u (cis X) ∧
        (P t (cis u)).im = X + 2 * π * M') → M' = M := by
    intro t ht M' hM'
    have hmI := hIoo hm
    have hβI : β ∈ Icc α β := right_mem_Icc.2 hαβ
    have hβm : β ∈ Ioc m β := ⟨hm.2, le_rfl⟩
    set g : ℝ → ℝ := fun s => (P s (cis β)).im + e.U s with hgd
    have hgc : ContinuousOn g (Ico t₀ S) :=
      ((hRc P hPc).add hUc).comp (Continuous.prodMk_left β).continuousOn fun s hs => ⟨hs, hβI⟩
    have key : ∀ s ∈ Ico t₀ S, ∀ n : ℤ, (∃ X ∈ leftArc e s, (P s (cis β)).im = X + 2 * π * n) →
        g s ∈ Ioo (2 * π * ((n - 1 : ℤ) : ℝ)) (2 * π * (((n - 1 : ℤ) : ℝ) + 1)) := by
      rintro s hs n ⟨X, hXl, hn⟩
      have h1 : -e.U s - e.X s < X := hXl.1
      have h2 : X < -e.U s := hXl.2
      have h3 : e.X s ≤ 2 * π := (hX2 s hs).2
      rw [hgd]; dsimp only; rw [hn]; push_cast
      constructor <;> linarith
    have hne : ∀ s ∈ Ico t₀ S, ∀ n : ℤ, g s ≠ 2 * π * n := by
      intro s hs n h
      obtain ⟨n', -, hn'⟩ := split s hs
      obtain ⟨X, hXl, -, hP⟩ := hn' β hβm
      have hI := key s hs n' ⟨X, hXl, hP⟩
      rw [h] at hI
      have h1 := lt_of_mul_lt_mul_left hI.1 (by positivity)
      have h2 := lt_of_mul_lt_mul_left hI.2 (by positivity)
      have h3 : n' - 1 < n := by exact_mod_cast h1
      have h4 : n < n' - 1 + 1 := by exact_mod_cast h2
      omega
    have h0 : t₀ ∈ Ico t₀ S := ⟨le_rfl, ht₀⟩
    obtain ⟨X, hXl, -, hP⟩ := hM' β hβm
    obtain ⟨X₀, hXl₀, -, hP₀⟩ := hM β hβm
    have := turn_const isPreconnected_Ico hgc hne ht h0 (key t ht M' ⟨X, hXl, hP⟩)
      (key t₀ h0 M ⟨X₀, hXl₀, hP₀⟩)
    omega
  refine ⟨_, ⟨M + j₀, d + k₀, rfl⟩, fun t ht => ?_⟩
  obtain ⟨M', hR', hL'⟩ := split t ht
  obtain rfl := hconst t ht M' hL'
  refine ⟨fun u hu => ?_, fun u hu => ?_⟩
  · have huI : u ∈ Icc α β := ⟨hu.1, hu.2.le.trans (hIoo hm).2⟩
    obtain ⟨X, hXr, hX, hP⟩ := hR' u hu
    convert right t ht u huI X hXr hX _ hP using 1
    push_cast; ring
  · have huI : u ∈ Icc α β := ⟨(hIoo hm).1.trans hu.1.le, hu.2⟩
    obtain ⟨X, hXl, hX, hP⟩ := hL' u hu
    exact left t ht u huI X hXl hX _ hP

end IGBlueprint.PrintedIV.Cutoff

import IGBlueprint.Lib.N27_1FinCorr

/-!
# Node 27.3: the corridor chart, flat at two prime ends

`BkChart Ω σ x r p`: a conformal half-disk at the boundary of `Ω`, over the prime end at `x`, which
tends to the point `p`. No extension of `σ` across the diameter is assumed. If `F` maps the unit
disk onto `Ω` and `φ` is its inverse, `φ ∘ σ` has a limit on the circle (`BkChart.disk_lim`), and the
disk map precomposed with an explicit Möbius map `Mb θ m a` of the half-plane is flat at `0` and at
`s = 1` or `-1` over the two prime ends (`two_bank`). The three numbers `Pm s q₀ q₁` depend only on
the two limits.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N27_3Fin

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N24_3Fin IGBlueprint.Lib.N27_1Fin

structure BkChart (Ω : Set ℂ) (σ : ℂ → ℂ) (x r : ℝ) (p : ℂ) : Prop where
  rpos : 0 < r
  diff : DifferentiableOn ℂ σ (H ∩ ball (x : ℂ) r)
  inj : InjOn σ (H ∩ ball (x : ℂ) r)
  up : MapsTo σ (H ∩ ball (x : ℂ) r) Ω
  proper : ∀ t : ℝ, (t : ℂ) ∈ ball (x : ℂ) r → ∀ L ⊆ Ω, IsCompact L →
    ∀ᶠ z in 𝓝[H] (t : ℂ), σ z ∉ L
  lim : Tendsto σ (𝓝[H] (x : ℂ)) (𝓝 p)

/-- A disk map with its inverse. -/
structure DiskMap (Ω : Set ℂ) (F φ : ℂ → ℂ) : Prop where
  op : IsOpen Ω
  dF : DifferentiableOn ℂ F (ball 0 1)
  dφ : DifferentiableOn ℂ φ Ω
  mF : MapsTo F (ball 0 1) Ω
  mφ : MapsTo φ Ω (ball 0 1)
  l : ∀ w ∈ ball (0 : ℂ) 1, φ (F w) = w
  r : ∀ z ∈ Ω, F (φ z) = z

variable {Ω : Set ℂ} {F φ σ : ℂ → ℂ} {x r : ℝ} {p : ℂ}

theorem DiskMap.injφ (h : DiskMap Ω F φ) : InjOn φ Ω := fun z hz w hw e => by
  rw [← h.r z hz, ← h.r w hw, e]

theorem diskMap_of (hΩ : IsOpen Ω) (hF : DifferentiableOn ℂ F (ball 0 1))
    (hb : BijOn F (ball 0 1) Ω) (hφ : ∀ w ∈ ball (0 : ℂ) 1, φ (F w) = w) : DiskMap Ω F φ := by
  have hr : ∀ z ∈ Ω, F (φ z) = z := fun z hz => by
    obtain ⟨w, hw, rfl⟩ := hb.surjOn hz
    rw [hφ w hw]
  refine ⟨hΩ, hF, ?_, hb.mapsTo, fun z hz => ?_, hφ, hr⟩
  · have := SmallGammaGeodesics.CC.differentiableOn_leftInv isOpen_ball hF hb.injOn hφ
    rwa [hb.image_eq] at this
  · obtain ⟨w, hw, rfl⟩ := hb.surjOn hz
    rw [hφ w hw]; exact hw

theorem BkChart.large (hσ : BkChart Ω σ x r p) (h : DiskMap Ω F φ) {t ρ : ℝ}
    (ht : (t : ℂ) ∈ ball (x : ℂ) r) (hρ : ρ < 1) :
    ∀ᶠ z in 𝓝[H] (t : ℂ), ρ < ‖φ (σ z)‖ := by
  have hsub : closedBall (0 : ℂ) ρ ⊆ ball 0 1 := closedBall_subset_ball hρ
  have hc : IsCompact (F '' closedBall (0 : ℂ) ρ) :=
    (isCompact_closedBall _ _).image_of_continuousOn (h.dF.continuousOn.mono hsub)
  filter_upwards [hσ.proper t ht _ (image_subset_iff.2 fun w hw => h.mF (hsub hw)) hc,
    self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds ht)] with z h1 h2 h3
  by_contra h4
  exact h1 ⟨φ (σ z), mem_closedBall_zero_iff.2 (not_lt.1 h4), h.r _ (hσ.up ⟨h2, h3⟩)⟩

/-- The logarithm of the disk map is flat along a bank chart. -/
theorem BkChart.log_flat (hσ : BkChart Ω σ x r p) (h : DiskMap Ω F φ) :
    ∃ r' > 0, r' ≤ r ∧ ∃ Λ : ℂ → ℂ, FlatAt Λ x r' ∧
      ∀ z ∈ H ∩ ball (x : ℂ) r', E (Λ z) = φ (σ z) := by
  have hx : (x : ℂ) ∈ ball (x : ℂ) r := mem_ball_self hσ.rpos
  have h1 := hσ.large h hx (ρ := 1 / 2) (by norm_num)
  rw [eventually_nhdsWithin_iff] at h1
  obtain ⟨r₁, hr₁, hb₁⟩ := Metric.eventually_nhds_iff_ball.1 h1
  set r' := min r₁ r with hr'
  have hr'0 : 0 < r' := lt_min hr₁ hσ.rpos
  have hsub : ball (x : ℂ) r' ⊆ ball (x : ℂ) r := ball_subset_ball (min_le_right _ _)
  have hsub' : H ∩ ball (x : ℂ) r' ⊆ H ∩ ball (x : ℂ) r := inter_subset_inter_right _ hsub
  have hne : ∀ z ∈ H ∩ ball (x : ℂ) r', φ (σ z) ≠ 0 := fun z hz h => by
    have := hb₁ z (ball_subset_ball (min_le_left _ _) hz.2) hz.1
    rw [h, norm_zero] at this; norm_num at this
  have hBo : IsOpen (H ∩ ball (x : ℂ) r') := N27_1Fin.isOpen_H.inter isOpen_ball
  have hBc : Convex ℝ (H ∩ ball (x : ℂ) r') := convex_H.inter (convex_ball _ _)
  have hBn : (H ∩ ball (x : ℂ) r').Nonempty := by
    refine ⟨x + (r' / 2 : ℝ) * Complex.I, ?_, ?_⟩
    · show 0 < ((x : ℂ) + (r' / 2 : ℝ) * Complex.I).im
      simp; linarith
    · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
  have hBs : IsSimplyConnected (H ∩ ball (x : ℂ) r') := by
    have : ContractibleSpace (H ∩ ball (x : ℂ) r' : Set ℂ) := hBc.contractibleSpace hBn
    exact (inferInstance : SimplyConnectedSpace (H ∩ ball (x : ℂ) r' : Set ℂ))
  have hcomp : DifferentiableOn ℂ (fun z => φ (σ z)) (H ∩ ball (x : ℂ) r') :=
    h.dφ.comp (hσ.diff.mono hsub') fun z hz => hσ.up (hsub' hz)
  obtain ⟨l, hl, hle⟩ := InteractingSLE.exists_differentiableOn_exp_eq_of_isSimplyConnected
    hBo hBs hcomp hne
  let Λ₀ : ℂ → ℂ := fun z => -Complex.I * l z
  have hE : ∀ z ∈ H ∩ ball (x : ℂ) r', E (Λ₀ z) = φ (σ z) := fun z hz => by
    show Complex.exp (-Complex.I * l z * Complex.I) = _
    rw [show -Complex.I * l z * Complex.I = l z by
      rw [mul_right_comm, neg_mul, Complex.I_mul_I, neg_neg, one_mul]]
    exact hle z hz
  have hnorm : ∀ z ∈ H ∩ ball (x : ℂ) r', ‖φ (σ z)‖ = Real.exp (-(Λ₀ z).im) := fun z hz => by
    rw [← hE z hz, norm_E]
  obtain ⟨Λ, hΛ, hΛe⟩ := exists_flat_ext (φ := Λ₀) hr'0 (hl.const_mul _) (fun z hz w hw e => by
      have h2 : φ (σ z) = φ (σ w) := by rw [← hE z hz, ← hE w hw, e]
      exact hσ.inj (hsub' hz) (hsub' hw) (h.injφ (hσ.up (hsub' hz)) (hσ.up (hsub' hw)) h2))
    (fun z hz => by
      have h2 := mem_ball_zero_iff.1 (h.mφ (hσ.up (hsub' hz)))
      rw [hnorm z hz, Real.exp_lt_one_iff] at h2
      show 0 < (Λ₀ z).im
      linarith) (fun t ht => by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have h3 : Real.exp (-ε) < 1 := by rw [Real.exp_lt_one_iff]; linarith
      have h4 := (hσ.large h (hsub ht) h3).filter_mono
        (nhdsWithin_mono (t : ℂ) (inter_subset_right (s := ball (x : ℂ) r')))
      filter_upwards [h4, self_mem_nhdsWithin] with z hz hzm
      have hzm' : z ∈ H ∩ ball (x : ℂ) r' := ⟨hzm.2, hzm.1⟩
      have h5 := mem_ball_zero_iff.1 (h.mφ (hσ.up (hsub' hzm')))
      rw [hnorm z hzm'] at hz h5
      rw [Real.exp_lt_exp] at hz
      rw [Real.exp_lt_one_iff] at h5
      rw [dist_zero_right, Real.norm_eq_abs, abs_lt]
      constructor <;> linarith)
  exact ⟨r', hr'0, min_le_right _ _, Λ, hΛ, fun z hz => by rw [hΛe hz]; exact hE z hz⟩

/-- The prime end as a point of the circle. -/
theorem lim_of_flat {Λ : ℂ → ℂ} {r' : ℝ} (hr : 0 < r') (hΛ : FlatAt Λ x r')
    (hE : ∀ z ∈ H ∩ ball (x : ℂ) r', E (Λ z) = φ (σ z)) :
    Tendsto (fun z => φ (σ z)) (𝓝[H] (x : ℂ)) (𝓝 (E ((Λ x).re : ℂ))) := by
  have h1 := (E_cont.tendsto (Λ x)).comp (hΛ.tendsto hr)
  rw [← hΛ.value hr]
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (x : ℂ) hr)]
    with z h2 h3 using hE z ⟨h2, h3⟩

theorem BkChart.disk_lim (hσ : BkChart Ω σ x r p) (h : DiskMap Ω F φ) :
    ∃ q : ℂ, Tendsto (fun z => φ (σ z)) (𝓝[H] (x : ℂ)) (𝓝 q) := by
  obtain ⟨r', h1, -, Λ, h2, h3⟩ := hσ.log_flat h
  exact ⟨_, lim_of_flat h1 h2 h3⟩

/-- The angle from `q₀` to `q₁`, in `(0, 2π]`. -/
def gapA (q₀ q₁ : ℂ) : ℝ :=
  if 0 < (q₁ / q₀).arg then (q₁ / q₀).arg else (q₁ / q₀).arg + 2 * π

/-- Pole angle, scale and shift of the normalizing Möbius map. -/
def Pm (s : ℝ) (q₀ q₁ : ℂ) : ℝ × ℝ × ℝ :=
  let t₀ := q₀.arg
  let t₁ := t₀ + gapA q₀ q₁ - (if s = 1 then 0 else 2 * π)
  let θ := t₀ + gapA q₀ q₁ / 2 + (if s = 1 then π else 0)
  let a := -(Real.cos ((t₀ - θ) / 2) / Real.sin ((t₀ - θ) / 2))
  let b := -(Real.cos ((t₁ - θ) / 2) / Real.sin ((t₁ - θ) / 2))
  (θ, s * (b - a), a)

theorem measurable_Pm (s : ℝ) : Measurable fun q : ℂ × ℂ => Pm s q.1 q.2 := by
  have h1 : Measurable fun q : ℂ × ℂ => (q.2 / q.1).arg :=
    Complex.measurable_arg.comp (measurable_snd.div measurable_fst)
  have h2 : Measurable fun q : ℂ × ℂ => gapA q.1 q.2 :=
    Measurable.ite (measurableSet_lt measurable_const h1) h1 (h1.add_const _)
  have h3 : Measurable fun q : ℂ × ℂ => q.1.arg := Complex.measurable_arg.comp measurable_fst
  have h4 : ∀ c : ℝ, Measurable fun q : ℂ × ℂ => q.1.arg + gapA q.1 q.2 / 2 + c :=
    fun c => (h3.add (h2.div_const 2)).add_const c
  have h5 : ∀ {f : ℂ × ℂ → ℝ}, Measurable f →
      Measurable fun q => -(Real.cos (f q / 2) / Real.sin (f q / 2)) := fun hf =>
    ((Real.measurable_cos.comp (hf.div_const 2)).div (Real.measurable_sin.comp (hf.div_const 2))).neg
  have h6 := h5 (h3.sub (h4 (if s = 1 then π else 0)))
  have h7 := h5 (((h3.add h2).sub_const (if s = 1 then 0 else 2 * π)).sub (h4 (if s = 1 then π else 0)))
  exact (h4 _).prodMk (((h7.sub h6).const_mul s).prodMk h6)

/-- The Möbius map of the half-plane onto the disk. -/
def Mb (P : ℝ × ℝ × ℝ) (u : ℂ) : ℂ := mobI P.1 ((P.2.1 : ℂ) * u + (P.2.2 : ℂ))

theorem gapA_spec {t₀ t₁ : ℝ} (hne : ∀ n : ℤ, t₁ + n * (2 * π) ≠ t₀) :
    ∃ m n : ℤ, (E (t₀ : ℂ)).arg = t₀ + m * (2 * π) ∧
      (E (t₀ : ℂ)).arg + gapA (E t₀) (E t₁) = t₁ + n * (2 * π) ∧
      gapA (E t₀) (E t₁) ∈ Ioo 0 (2 * π) := by
  have hp := Real.pi_pos
  have key : ∀ (t : ℝ) , ∃ m : ℤ, (E (t : ℂ)).arg = t + m * (2 * π) := fun t => by
    have h1 : E ((E (t : ℂ)).arg : ℂ) = E t := by
      have h2 := Complex.norm_mul_exp_arg_mul_I (E (t : ℂ))
      have h3 : ‖E (t : ℂ)‖ = 1 := by rw [norm_E]; simp
      rw [h3, Complex.ofReal_one, one_mul] at h2
      exact h2
    obtain ⟨m, hm⟩ := E_eq h1
    exact ⟨m, by exact_mod_cast hm⟩
  obtain ⟨m, hm⟩ := key t₀
  have hdiv : E (t₁ : ℂ) / E (t₀ : ℂ) = E ((t₁ - t₀ : ℝ) : ℂ) := by
    unfold E
    rw [← Complex.exp_sub]; congr 1; push_cast; ring
  obtain ⟨j, hj⟩ := key (t₁ - t₀)
  have ha := Complex.arg_mem_Ioc (E ((t₁ - t₀ : ℝ) : ℂ))
  have hne0 : (E ((t₁ - t₀ : ℝ) : ℂ)).arg ≠ 0 := fun h0 => hne j (by linarith)
  have h4 : gapA (E t₀) (E t₁) = if 0 < (E ((t₁ - t₀ : ℝ) : ℂ)).arg then
      (E ((t₁ - t₀ : ℝ) : ℂ)).arg else (E ((t₁ - t₀ : ℝ) : ℂ)).arg + 2 * π := by
    unfold gapA; rw [hdiv]
  by_cases h5 : 0 < (E ((t₁ - t₀ : ℝ) : ℂ)).arg
  · rw [ite_eq_left h5] at h4
    refine ⟨m, m + j, hm, ?_, ?_⟩
    · rw [h4, hm, hj]; push_cast; ring
    · rw [h4]; exact ⟨h5, by linarith [ha.2]⟩
  · rw [ite_eq_right h5] at h4
    refine ⟨m, m + j + 1, hm, ?_, ?_⟩
    · rw [h4, hm, hj]; push_cast; ring
    · have h6 := lt_of_le_of_ne (not_lt.1 h5) hne0
      rw [h4]; exact ⟨by linarith [ha.1], by linarith⟩

end IGBlueprint.Lib.N27_3Fin

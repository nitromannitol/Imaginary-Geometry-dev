import IGBlueprint.Lib.N59_2FinBV
import IGBlueprint.Lib.N4_6FieldRead
import IGBlueprint.Lib.N25_6FinCollar

/-!
# Node 59.2: transfer of local readings

`LocalRead F L x ε χ h b` is the local clause of `Curve.readsAtTip`. `read_transfer` carries it
through a holomorphic germ `G`, real and increasing on the reals, when `F' = F ∘ G` and
`L' = L ∘ G + arg G' + 2πn`: the boundary values change by `-χ (2πn)`. `read_unique`: a local reading
determines its boundary values.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real ContDiff

namespace IGBlueprint.Lib.N59_2Fin

variable {G Ψ : ℂ → ℂ} {p q r ρ : ℝ}

/-- The local clause of a reading at a real point. -/
def LocalRead (F : ℂ → ℂ) (L : ℂ → ℝ) (x ε χ : ℝ) (h : HField) (b : Side → ℝ) : Prop :=
  let U := win (ball (x : ℂ) ε ∩ H)
  InjOn F (points U) ∧ MapsTo F (points U) H ∧ Lift (points U) F L ∧
    ∀ s : Side, boundaryValue (coordField U F L χ h) {y | s.sign * (y - x) ∈ Ioo 0 ε} (b s)

theorem isOpen_uh : IsOpen H := isOpen_lt continuous_const Complex.continuous_im

theorem points_half (x ε : ℝ) : points (win (ball (x : ℂ) ε ∩ H)) = ball (x : ℂ) ε ∩ H :=
  (isOpen_ball.inter isOpen_uh).interior_eq

theorem continuousOn_arg_deriv (h : RH G p r) (hre : ∀ z ∈ ball (p : ℂ) r, 0 < (deriv G z).re) :
    ContinuousOn (fun z => Complex.arg (deriv G z)) (ball (p : ℂ) r) := fun z hz =>
  (ContinuousAt.comp (g := Complex.arg) (f := deriv G)
    (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 (Or.inl (hre z hz))))
    (h.deriv.diff.continuousOn.continuousAt (isOpen_ball.mem_nhds hz))).continuousWithinAt

theorem arg_deriv_real (h : RH G p r) (hre : ∀ z ∈ ball (p : ℂ) r, 0 < (deriv G z).re) (x : ℝ)
    (hx : (x : ℂ) ∈ ball (p : ℂ) r) : Complex.arg (deriv G x) = 0 :=
  Complex.arg_eq_zero_iff_zero_le.2 (Complex.le_def.2 ⟨by simpa using (hre x hx).le,
    by simpa using (h.deriv.real x hx).symm⟩)

theorem argOf_principal {w : ℂ} (hw : w ≠ 0) : ArgOf (Complex.arg w) w :=
  N25_6Fin.argOf_arg hw

theorem argOf_add_int {a : ℝ} {w : ℂ} (h : ArgOf a w) (n : ℤ) : ArgOf (a + n * (2 * π)) w := by
  refine ⟨h.1, h.2.trans ?_⟩
  congr 1
  unfold cis
  rw [Complex.exp_eq_exp_iff_exists_int]
  exact ⟨-n, by push_cast; ring⟩

/-- Transfer of a reading with explicit radii. -/
theorem transfer_aux {F F' : ℂ → ℂ} {L L' : ℂ → ℝ} {ε ε' χ : ℝ} {h : HField} {b : Side → ℝ}
    (hB : LocalRead F L q ε' χ h b) (g : Germ G Ψ p q r ρ) (hε : ε ≤ r) (hε' : ε' < ρ)
    (hm : MapsTo G (ball (p : ℂ) ε) (ball (q : ℂ) ε')) (n : ℤ)
    (hF : ∀ z ∈ ball (p : ℂ) ε ∩ H, F' z = F (G z))
    (hL : ∀ z ∈ ball (p : ℂ) ε ∩ H, L' z = L (G z) + (Complex.arg (deriv G z) + n * (2 * π))) :
    LocalRead F' L' p ε χ h (fun s => b s - χ * (n * (2 * π))) := by
  obtain ⟨hBi, hBm, hBl, hBb⟩ := hB
  set V := win (ball (q : ℂ) ε' ∩ H) with hV
  have hVp : points V = ball (q : ℂ) ε' ∩ H := points_half q ε'
  unfold LocalRead
  set U := win (ball (p : ℂ) ε ∩ H) with hU
  have hUp : points U = ball (p : ℂ) ε ∩ H := points_half p ε
  have hsub : ball (p : ℂ) ε ⊆ ball (p : ℂ) r := ball_subset_ball hε
  have hUr : points U ⊆ ball (p : ℂ) r := by rw [hUp]; exact inter_subset_left.trans hsub
  have hmU : MapsTo G (points U) (points V) := by
    intro z hz
    rw [hUp] at hz
    rw [hVp]
    exact ⟨hm hz.1, im_pos_of_re g.rhG g.re (hsub hz.1) hz.2⟩
  have hF' : EqOn F' (F ∘ G) (points U) := fun z hz => hF z (hUp ▸ hz)
  have hL' : ∀ z ∈ points U, L' z = L (G z) + (Complex.arg (deriv G z) + n * (2 * π)) :=
    fun z hz => hL z (hUp ▸ hz)
  have hFd : DifferentiableOn ℂ F (points V) := fun z hz =>
    (differentiableAt_of_deriv_ne_zero (hBl.2 z hz).1).differentiableWithinAt
  have hGd : DifferentiableOn ℂ G (points U) := g.rhG.diff.mono hUr
  have hGi : InjOn G (points U) := g.injG.mono hUr
  have hac := (continuousOn_arg_deriv g.rhG g.re).mono hUr
  refine ⟨?_, ?_, ⟨?_, ?_⟩, fun s => ?_⟩
  · exact (hBi.comp hGi hmU).congr hF'.symm
  · exact (hBm.comp hmU).congr hF'.symm
  · exact ((hBl.1.comp hGd.continuousOn hmU).add (hac.add continuousOn_const)).congr hL'
  · intro z hz
    have h1 := (hFd.differentiableAt (V.isOpen.mem_nhds (hmU hz))).hasDerivAt.comp z
      (hGd.differentiableAt (U.isOpen.mem_nhds hz)).hasDerivAt
    have h2 : deriv F' z = deriv F (G z) * deriv G z :=
      (h1.congr_of_eventuallyEq (hF'.eventuallyEq_of_mem (U.isOpen.mem_nhds hz))).deriv
    rw [h2, hL' z hz]
    refine N25_6Fin.argOf_mul (hBl.2 _ (hmU hz)) (argOf_add_int (argOf_principal ?_) n)
    intro h0
    have := g.re z (hUr hz)
    rw [h0] at this
    simp at this
  · let β : ℂ → ℝ := fun z => -χ * (Complex.arg (deriv G z) + n * (2 * π))
    have hβ : ContinuousOn β (ball (p : ℂ) r) :=
      continuousOn_const.mul ((continuousOn_arg_deriv g.rhG g.re).add continuousOn_const)
    have h1 := bv_transport g hε hε' hm hUp hVp hβ (β₀ := -χ * (n * (2 * π)))
      (fun x hx => by simp only [β, arg_deriv_real g.rhG g.re x hx, zero_add]) (hBb s)
    have h2 : coordField U F' L' χ h = pullAdd U G β (coordField V F L χ h) := by
      unfold coordField
      have ha : ContinuousOn (fun z => -χ * L z) (points V) := continuousOn_const.mul hBl.1
      rw [N4_6FieldCompose.pullAdd_comp hFd hBi (show MapsTo F (points V) (points hWin) from hBm) ha hGd hGi hmU
        (hβ.mono hUr)]
      refine N4_6FieldRead.pullAdd_congr_on h hF' fun z hz => ?_
      simp only [hL' z hz, β]
      ring
    have h3 : b s - χ * (n * (2 * π)) = b s + -χ * (n * (2 * π)) := by ring
    show boundaryValue _ _ (b s - χ * (n * (2 * π)))
    rw [h2, h3]
    exact h1

theorem germ_id (q R : ℝ) : Germ id id q q R R where
  rhG := ⟨differentiableOn_id, fun x _ => by simp⟩
  rhΨ := ⟨differentiableOn_id, fun x _ => by simp⟩
  injΨ := injOn_id _
  val := rfl
  re := fun z _ => by rw [deriv_id]; simp
  maps := mapsTo_id _
  left := fun _ _ => rfl

theorem LocalRead.shrink {F : ℂ → ℂ} {L : ℂ → ℝ} {ε ε' χ : ℝ} {h : HField} {b : Side → ℝ}
    (hB : LocalRead F L q ε' χ h b) (hε : ε ≤ ε') : LocalRead F L q ε χ h b := by
  have h1 := transfer_aux hB (germ_id q (ε' + 1)) (ε := ε) (by linarith) (by linarith)
    (fun z hz => ball_subset_ball hε hz) 0 (F' := F) (L' := L) (fun _ _ => rfl)
    (fun z _ => by rw [deriv_id]; simp)
  simpa using h1

/-- **Transfer of a local reading through a germ.** -/
theorem read_transfer {F F' : ℂ → ℂ} {L L' : ℂ → ℝ} {ε' δ χ : ℝ} {h : HField} {b : Side → ℝ}
    (hB : LocalRead F L q ε' χ h b) (hε' : 0 < ε') (g : Germ G Ψ p q r ρ) (hr : 0 < r) (hδ : 0 < δ)
    (n : ℤ) (hF : ∀ z ∈ ball (p : ℂ) δ ∩ H, F' z = F (G z))
    (hL : ∀ z ∈ ball (p : ℂ) δ ∩ H, L' z = L (G z) + (Complex.arg (deriv G z) + n * (2 * π))) :
    ∃ ε > 0, LocalRead F' L' p ε χ h (fun s => b s - χ * (n * (2 * π))) := by
  have hρ : 0 < ρ := by
    have := g.maps (mem_ball_self (x := (p : ℂ)) hr)
    exact (dist_nonneg).trans_lt (mem_ball.1 this)
  set ε₁ := min ε' (ρ / 2)
  have hε₁ : 0 < ε₁ := lt_min hε' (by positivity)
  have hB₁ := hB.shrink (min_le_left ε' (ρ / 2))
  have hc : ContinuousAt G p := g.rhG.diff.continuousOn.continuousAt (ball_mem_nhds _ hr)
  obtain ⟨η, hη, hηm⟩ := Metric.continuousAt_iff.1 hc ε₁ hε₁
  refine ⟨min (min r δ) η, lt_min (lt_min hr hδ) hη, ?_⟩
  refine transfer_aux hB₁ g ((min_le_left _ _).trans (min_le_left _ _))
    ((min_le_right _ _).trans_lt (by linarith)) ?_ n ?_ ?_
  · intro z hz
    have h1 := hηm (mem_ball.1 (ball_subset_ball (min_le_right _ _) hz))
    rw [g.val] at h1
    exact h1
  · exact fun z hz => hF z ⟨ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hz.1, hz.2⟩
  · exact fun z hz => hL z ⟨ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hz.1, hz.2⟩

/-- A boundary value over a nonempty interval is unique. -/
theorem boundaryValue_unique {U : Window} {k : Fld U} {I : Set ℝ} {b b' : ℝ} (hI : IsOpen I)
    (hne : I.Nonempty) (h : boundaryValue k I b) (h' : boundaryValue k I b') : b = b' := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨ε, hε, hεI⟩ := Metric.isOpen_iff.1 hI x hx
  set c : ℂ := x + Complex.I
  set δ := min (ε / 2) (1 / 2) with hδ
  have hδ0 : 0 < δ := lt_min (by positivity) (by norm_num)
  let f : ContDiffBump c := ⟨δ / 2, δ, by positivity, by linarith⟩
  let φ : PlaneTest := ⟨f, f.contDiff, f.hasCompactSupport, subset_univ _⟩
  have hφ : ⇑φ = f := rfl
  have hts : tsupport φ = closedBall c δ := by rw [hφ]; exact f.tsupport_eq
  have hre : ∀ z ∈ closedBall c δ, z.re ∈ I := by
    intro z hz
    refine hεI ?_
    rw [mem_ball, Real.dist_eq]
    rw [mem_closedBall, Complex.dist_eq] at hz
    have h1 := (Complex.abs_re_le_norm (z - c)).trans hz
    simp only [c, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.I_re, add_zero] at h1
    have h2 : δ ≤ ε / 2 := min_le_left _ _
    linarith
  have him : ∀ z ∈ closedBall c δ, 0 < z.im := by
    intro z hz
    rw [mem_closedBall, Complex.dist_eq] at hz
    have h1 := (Complex.abs_im_le_norm (z - c)).trans hz
    simp only [c, Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.I_im, zero_add] at h1
    have h2 : δ ≤ 1 / 2 := min_le_right _ _
    have := (abs_le.1 h1).1
    linarith
  have hin : ∀ b, boundaryValue k I b → Tendsto (fun n : ℕ =>
      k (asTest U (thinTest φ n)) - b * ∫ z : ℂ, φ z) atTop (𝓝 0) := fun b hb =>
    (hb (closedBall c δ) (isCompact_closedBall _ _) him (by rintro _ ⟨z, hz, rfl⟩; exact hre z hz)
      (fun _ => φ) (fun _ => hts.subset) ⟨_, fun _ => le_rfl⟩).2
  have h1 := (hin b h).sub (hin b' h')
  have h2 : Tendsto (fun _ : ℕ => (b' - b) * ∫ z : ℂ, φ z) atTop (𝓝 (0 - 0)) :=
    h1.congr fun n => by ring
  have h3 := tendsto_nhds_unique tendsto_const_nhds h2
  have h4 : 0 < ∫ z : ℂ, φ z := f.integral_pos
  rw [sub_zero] at h3
  have h5 := (mul_eq_zero.1 h3).resolve_right h4.ne'
  linarith

/-- **A local reading determines its boundary values.** -/
theorem read_unique {F : ℂ → ℂ} {L : ℂ → ℝ} {ε ε' χ : ℝ} {h : HField} {b b' : Side → ℝ}
    (hε : 0 < ε) (hε' : 0 < ε') (hB : LocalRead F L q ε χ h b) (hB' : LocalRead F L q ε' χ h b')
    (s : Side) : b s = b' s := by
  have h1 := (hB.shrink (min_le_left ε ε')).2.2.2 s
  have h2 := (hB'.shrink (min_le_right ε ε')).2.2.2 s
  refine boundaryValue_unique (isOpen_Ioo.preimage (by fun_prop)) ?_ h1 h2
  refine ⟨q + s.sign * (min ε ε' / 2), ?_⟩
  have h0 : 0 < min ε ε' := lt_min hε hε'
  show s.sign * (q + s.sign * (min ε ε' / 2) - q) ∈ Ioo 0 (min ε ε')
  have hs : s.sign * s.sign = 1 := by cases s <;> simp [Side.sign]
  rw [add_sub_cancel_left, ← mul_assoc, hs, one_mul]
  constructor <;> linarith

end IGBlueprint.Lib.N59_2Fin

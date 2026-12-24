import IGBlueprint.Lib.N79_1SndJExtends
import IGBlueprint.Lib.N79_1ConTurn
import IGBlueprint.Lib.N79_1ConEdge
import IGBlueprint.Lib.N79_1EdgeReflect
import IGBlueprint.Lib.N79_1ConLaunch

/-! # The strip map of `J` near the force mark, as a real chart of the half plane

`Φ` reads the strip of `J` in that of `I`. Where it takes the left edge near `J.force` to the left edge with
`Φ(J.force i) = I.force i`, the map `z ↦ i Φ(-i(z - J.force)) + I.force` reflects to a real chart `G` at `0`,
and the argument of `G'` which vanishes on the real segment is the difference of the two disc turnings:
no full turn is lost. -/

open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.CutRefRot IGBlueprint.StartTurn IGBlueprint.Lib.N79_1EdgeReflect
  IGBlueprint.Lib.N79_1EdgeLaunch Set Filter Topology Complex Metric
open QuantumZipper.CA (schwarzReflect)
open scoped Real

namespace IGBlueprint.StartFree

theorem argOf_inv' {a : ℝ} {z : ℂ} (h : ArgOf a z) : ArgOf (-a) z⁻¹ := by
  obtain ⟨hz, e⟩ := h
  refine ⟨inv_ne_zero hz, ?_⟩
  have hc : (cis a)⁻¹ = cis (-a) := by
    unfold cis
    rw [← Complex.exp_neg]
    congr 1; push_cast; ring
  conv_lhs => rw [e]
  rw [mul_inv, hc, norm_inv, Complex.ofReal_inv]

theorem argOf_div' {a b : ℝ} {z w : ℂ} (ha : ArgOf a z) (hb : ArgOf b w) : ArgOf (a - b) (z/w) := by
  have h := argOf_mul (argOf_inv' hb) ha
  rwa [div_eq_mul_inv, sub_eq_add_neg]

theorem chart (I J : AnnularCut) (hI : I.marked) (hJ : J.marked) (ho : J.outer = I.outer) {Φ Φc : ℂ → ℂ}
    (hc : ContinuousOn Φ J.openStrip)
    (hv : ∀ w ∈ J.openStrip, Φ w ∈ I.openStrip ∧ I.logPoint (Φ w) = J.logPoint w)
    (hm : Tendsto Φ (𝓝[J.openStrip] J.modulus) (𝓝 I.modulus))
    (cl : IGBlueprint.Root79Tail.Closes I J Φ Φc) (hf : Φc (J.force * Complex.I) = I.force * Complex.I)
    {ρ : ℝ} (hρ : 0 < ρ) (hre : ∀ y : ℝ, |y - J.force| < ρ → (Φc (y * Complex.I)).re = 0) :
    ∃ (r : ℝ) (G : ℂ → ℂ) (a : ℂ → ℝ), RealChart G r ∧ Lift (ball 0 r) G a ∧ (∀ x : ℝ, |x| < r → a x = 0) ∧
      (∀ z ∈ ball (0 : ℂ) r, 0 < z.im → -Complex.I * (z - J.force) ∈ J.openStrip ∧
        G z = Complex.I * Φ (-Complex.I * (z - J.force)) + I.force ∧
        a z = J.diskTurn (-Complex.I * (z - J.force)) - I.diskTurn (Φ (-Complex.I * (z - J.force)))) ∧
      (∀ z ∈ ball (0 : ℂ) r, z.im < 0 → (G z).im < 0) ∧
      (∀ x : ℝ, |x| < r → G x = Complex.I * Φc (-Complex.I * (x - J.force)) + I.force) ∧
      (∀ w ∈ J.openStrip, I.diskLift (Φ w) = J.diskLift w) := by
  have R := IGBlueprint.QGrow.read_facts I J Φ hI hJ ho hc hv
  have hmJ : 0 < J.modulus := R.posJ
  have hmI : 0 < I.modulus := R.posI
  have hopenJ : IsOpen J.openStrip := isOpen_Ioo.preimage Complex.continuous_re
  have hopenI : IsOpen I.openStrip := isOpen_Ioo.preimage Complex.continuous_re
  have hΦmaps : MapsTo Φ J.openStrip I.openStrip := fun w hw => (hv w hw).1
  have hΦd : DifferentiableOn ℂ Φ J.openStrip := R.differentiableOn
  have hsub : J.openStrip ⊆ IGBlueprint.Root79Tail.closedStrip J.modulus := fun w hw =>
    ⟨hw.1.le, hw.2.le⟩
  -- one turn of the strip of `J` is one turn of the strip of `I`
  have hΦper : ∀ w ∈ J.openStrip, ∀ n : ℤ, Φ (w + n * (2 * π * Complex.I)) = Φ w + n * (2 * π * Complex.I) := by
    obtain ⟨k, hk0, hk⟩ := R.shift
    have hk1 : k = 1 := by
      by_contra hk1
      obtain ⟨M, hM⟩ := cl.near
      set w0 : ℂ := ((J.modulus/2 : ℝ) : ℂ) with hw0
      have hw0m : w0 ∈ J.openStrip := by
        show w0.re ∈ Ioo 0 J.modulus
        rw [hw0, Complex.ofReal_re]; exact ⟨by linarith, by linarith⟩
      obtain ⟨n, hn⟩ := exists_nat_gt ((M + |(Φ w0).im|) / (2 * π))
      have hmem : w0 + ((n : ℤ) : ℂ) * (2 * π * Complex.I) ∈ J.openStrip := by
        show (w0 + ((n : ℤ) : ℂ) * (2 * π * Complex.I)).re ∈ Ioo 0 J.modulus
        have : (w0 + ((n : ℤ) : ℂ) * (2 * π * Complex.I)).re = w0.re := by simp
        rw [this]; exact hw0m
      have h1 := hM _ (hsub hmem)
      have e1 : Φ (w0 + ((n : ℤ) : ℂ) * (2 * π * Complex.I)) = Φ w0 + ((n : ℤ) : ℂ) * (k : ℂ) * (2 * π * Complex.I) :=
        hk w0 hw0m n
      rw [cl.eq hmem, e1] at h1
      have e2 : (Φ w0 + ((n : ℤ) : ℂ) * (k : ℂ) * (2 * π * Complex.I)).im -
          (w0 + ((n : ℤ) : ℂ) * (2 * π * Complex.I)).im = (Φ w0).im + 2 * π * n * ((k : ℝ) - 1) := by
        simp [hw0]; ring
      rw [e2] at h1
      have h2 : (1 : ℝ) ≤ |(k : ℝ) - 1| := by
        have : (1 : ℤ) ≤ |k - 1| := Int.one_le_abs (sub_ne_zero.2 hk1)
        exact_mod_cast this
      have h3 : 2 * π * n ≤ |2 * π * n * ((k : ℝ) - 1)| := by
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * π * n)]
        exact le_mul_of_one_le_right (by positivity) h2
      have h4 : M + |(Φ w0).im| < 2 * π * n := by
        rw [div_lt_iff₀ Real.two_pi_pos] at hn
        linarith
      have h5 : |2 * π * n * ((k : ℝ) - 1)| ≤ M + |(Φ w0).im| := by
        have h6 := abs_sub ((Φ w0).im + 2 * π * n * ((k : ℝ) - 1)) (Φ w0).im
        rw [add_sub_cancel_left] at h6
        linarith
      linarith
    intro w hw n
    have h := hk w hw n
    rw [hk1, Int.cast_one, mul_one] at h
    exact h
  -- the two disc lifts agree along `Φ`
  have hcl := IGBlueprint.QLines.cut_lift hJ
  have hclI := IGBlueprint.QLines.cut_lift hI
  have hdc : ContinuousOn I.diskLift I.openStrip := hclI.1.1.continuousOn
  have hdL : ∀ w ∈ J.openStrip, I.diskLift (Φ w) = J.diskLift w := by
    set a : ℂ → ℂ := fun w => I.diskLift (Φ w) with ha
    set b : ℂ → ℂ := J.diskLift with hb
    have hac : ContinuousOn a J.openStrip := hdc.comp hc hΦmaps
    have hbc : ContinuousOn b J.openStrip := hcl.1.1.continuousOn
    have hexp : ∀ z ∈ J.openStrip, Complex.exp (a z) = Complex.exp (b z) := by
      intro z hz
      have h1 : Complex.exp (a z) = I.diskLog (Φ z) := hclI.1.2.1 _ (hΦmaps hz)
      have h2 : Complex.exp (b z) = J.diskLog z := hcl.1.2.1 _ hz
      rw [h1, h2]
      unfold AnnularCut.diskLog
      rw [ho, (hv z hz).2]
    intro w hw
    have hn : ∀ z ∈ J.openStrip, ∃ n : ℤ, a z - b z = n * (2 * π * Complex.I) := fun z hz => by
      obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (hexp z hz)
      exact ⟨n, by rw [hn]; ring⟩
    have hconn : IsPreconnected J.openStrip :=
      ((convex_Ioo 0 J.modulus).linear_preimage Complex.reLm).isPreconnected
    have him : ∀ z ∈ J.openStrip, (a z - b z).im = (a w - b w).im := fun z hz => by
      refine const_of_turns hconn (f := fun x => (a x - b x).im)
        (Complex.continuous_im.comp_continuousOn (hac.sub hbc)) (x₀ := 0) (fun x hx => ?_) hz hw
      obtain ⟨n, hn⟩ := hn x hx
      exact ⟨n, by rw [hn]; simp⟩
    set F1 := 𝓝[J.openStrip] ((J.modulus : ℂ)) with hF1
    have hNB : F1.NeBot := by
      refine mem_closure_iff_nhdsWithin_neBot.1 ?_
      have h1 : (J.modulus : ℂ) ∈ closure (Ioo 0 J.modulus ×ℂ univ) := by
        rw [Complex.closure_reProdIm, closure_Ioo hmJ.ne, closure_univ]
        exact ⟨by simpa using hmJ.le, mem_univ _⟩
      refine closure_mono ?_ h1
      intro z hz
      exact hz.1
    have l1 : Tendsto a F1 (𝓝 0) := by
      have h : Tendsto Φ F1 (𝓝[I.openStrip] (I.modulus : ℂ)) :=
        tendsto_nhdsWithin_iff.2 ⟨hm, eventually_mem_nhdsWithin.mono fun w hw => hΦmaps hw⟩
      exact Tendsto.comp (show Tendsto I.diskLift (𝓝[I.openStrip] (I.modulus : ℂ)) (𝓝 0) from hclI.1.2.2) h
    have l2 : Tendsto b F1 (𝓝 0) := hcl.1.2.2
    have l3 : Tendsto (fun z => (a z - b z).im) F1 (𝓝 0) := by
      have h := (Complex.continuous_im.tendsto _).comp (l1.sub l2)
      rw [sub_zero, Complex.zero_im] at h
      exact h
    have l4 : Tendsto (fun z => (a z - b z).im) F1 (𝓝 (a w - b w).im) :=
      tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun z hz => (him z hz).symm)
    have h0 := tendsto_nhds_unique l4 l3
    obtain ⟨n, hn⟩ := hn w hw
    rw [hn] at h0
    have hn0 : (n : ℝ) * (2 * π) = 0 := by simpa using h0
    have : n = 0 := by
      rcases mul_eq_zero.1 hn0 with h | h
      · exact_mod_cast h
      · exact absurd h Real.two_pi_pos.ne'
    rw [this, Int.cast_zero, zero_mul, sub_eq_zero] at hn
    exact hn
  -- the turning of `Φ`
  set θ : ℂ → ℝ := fun w => J.diskTurn w - I.diskTurn (Φ w) with hθ
  have hLJ : Lift J.openStrip J.diskLift J.diskTurn := hcl.2.2.2.1
  have hLI : Lift I.openStrip I.diskLift I.diskTurn := hclI.2.2.2.1
  have hΦat : ∀ w ∈ J.openStrip, HasDerivAt Φ (deriv Φ w) w := fun w hw =>
    (hΦd.differentiableAt (hopenJ.mem_nhds hw)).hasDerivAt
  have hθarg : ∀ w ∈ J.openStrip, ArgOf (θ w) (deriv Φ w) := by
    intro w hw
    have hdI : DifferentiableAt ℂ I.diskLift (Φ w) :=
      (show DifferentiableOn ℂ I.diskLift I.openStrip from hclI.1.1).differentiableAt (hopenI.mem_nhds (hΦmaps hw))
    have h1 : HasDerivAt (fun x => I.diskLift (Φ x)) (deriv I.diskLift (Φ w) * deriv Φ w) w :=
      hdI.hasDerivAt.comp w (hΦat w hw)
    have h2 : (fun x => I.diskLift (Φ x)) =ᶠ[𝓝 w] J.diskLift :=
      Filter.eventuallyEq_of_mem (hopenJ.mem_nhds hw) hdL
    have h3 : deriv J.diskLift w = deriv I.diskLift (Φ w) * deriv Φ w := by
      rw [← h2.deriv_eq]; exact h1.deriv
    have aI := hLI.2 _ (hΦmaps hw)
    have aJ := hLJ.2 _ hw
    have e : deriv Φ w = deriv J.diskLift w / deriv I.diskLift (Φ w) := by
      rw [h3, mul_div_cancel_left₀ _ aI.1]
    rw [e]
    exact argOf_div' aJ aI
  have hθc : ContinuousOn θ J.openStrip := hLJ.1.sub (hLI.1.comp hc hΦmaps)
  have hθper : ∀ (w : ℂ) (n : ℤ), w.re ∈ Ioo 0 J.modulus → θ (w + (n * (2 * π) : ℝ) * Complex.I) = θ w := by
    intro w n hw
    have e : ((n * (2 * π) : ℝ) : ℂ) * Complex.I = n * (2 * π * Complex.I) := by push_cast; ring
    have hmemJ : ∀ (v : ℂ), v ∈ J.openStrip → ∀ j : ℤ, v + j * (2 * π * Complex.I) ∈ J.openStrip := by
      intro v hv' j
      show (v + j * (2 * π * Complex.I)).re ∈ Ioo 0 J.modulus
      have : (v + j * (2 * π * Complex.I)).re = v.re := by simp
      rw [this]; exact hv'
    have hmemI : ∀ (v : ℂ), v ∈ I.openStrip → ∀ j : ℤ, v + j * (2 * π * Complex.I) ∈ I.openStrip := by
      intro v hv' j
      show (v + j * (2 * π * Complex.I)).re ∈ Ioo 0 I.modulus
      have : (v + j * (2 * π * Complex.I)).re = v.re := by simp
      rw [this]; exact hv'
    have pJ : ∀ (j : ℤ), J.diskTurn (w + j * (2 * π * Complex.I)) = J.diskTurn w := by
      have h1 : ∀ v ∈ J.openStrip, J.diskTurn (v + 2 * π * Complex.I) = J.diskTurn v := fun v hv' => by
        have h := hcl.2.2.2.2.2.2 v hv'
        push_cast at h; exact h
      intro j
      induction j using Int.induction_on with
      | zero => simp
      | succ i ih =>
        have h := h1 _ (hmemJ w hw i)
        rw [show w + ((i + 1 : ℤ) : ℂ) * (2 * π * Complex.I) = w + ((i : ℤ) : ℂ) * (2 * π * Complex.I) + 2 * π * Complex.I
          by push_cast; ring, h]
        exact ih
      | pred i ih =>
        have h := h1 _ (hmemJ w hw (-(i : ℤ) - 1))
        rw [show w + ((-(i : ℤ) - 1 : ℤ) : ℂ) * (2 * π * Complex.I) + 2 * π * Complex.I
          = w + ((-(i : ℤ) : ℤ) : ℂ) * (2 * π * Complex.I) by push_cast; ring] at h
        rw [← h]; exact ih
    have pI : ∀ (v : ℂ), v ∈ I.openStrip → ∀ (j : ℤ), I.diskTurn (v + j * (2 * π * Complex.I)) = I.diskTurn v := by
      intro v hv'
      have h1 : ∀ u ∈ I.openStrip, I.diskTurn (u + 2 * π * Complex.I) = I.diskTurn u := fun u hu => by
        have h := hclI.2.2.2.2.2.2 u hu
        push_cast at h; exact h
      intro j
      induction j using Int.induction_on with
      | zero => simp
      | succ i ih =>
        have h := h1 _ (hmemI v hv' i)
        rw [show v + ((i + 1 : ℤ) : ℂ) * (2 * π * Complex.I) = v + ((i : ℤ) : ℂ) * (2 * π * Complex.I) + 2 * π * Complex.I
          by push_cast; ring, h]
        exact ih
      | pred i ih =>
        have h := h1 _ (hmemI v hv' (-(i : ℤ) - 1))
        rw [show v + ((-(i : ℤ) - 1 : ℤ) : ℂ) * (2 * π * Complex.I) + 2 * π * Complex.I
          = v + ((-(i : ℤ) : ℤ) : ℂ) * (2 * π * Complex.I) by push_cast; ring] at h
        rw [← h]; exact ih
    show J.diskTurn _ - I.diskTurn (Φ _) = J.diskTurn w - I.diskTurn (Φ w)
    rw [e, pJ n, hΦper w hw n, pI _ (hΦmaps hw) n]
  -- the reflection at the force mark
  set r := min ρ J.modulus with hrdef
  have hr : 0 < r := lt_min hρ hmJ
  have hlimΦ : ∀ y : ℝ, Tendsto Φ (𝓝[J.openStrip] ((y : ℂ) * Complex.I)) (𝓝 (Φc (y * Complex.I))) := by
    intro y
    have hmem : (y : ℂ) * Complex.I ∈ IGBlueprint.Root79Tail.closedStrip J.modulus := by
      show ((y : ℂ) * Complex.I).re ∈ Icc 0 J.modulus
      simp [hmJ.le]
    have h := (cl.cont _ hmem).mono hsub
    exact h.congr' (eventually_mem_nhdsWithin.mono fun w hw => cl.eq hw)
  have himΦ : ∀ y : ℝ, |y - J.force| < r → Φc (y * Complex.I) = ((Φc (y * Complex.I)).im : ℂ) * Complex.I := by
    intro y hy
    have h := hre y (lt_of_lt_of_le hy (min_le_left _ _))
    apply Complex.ext <;> simp [h]
  obtain ⟨φ, hφ, hφv, hφr⟩ := edge_reflect (Φ := Φ) (m := J.modulus) (y0 := J.force) (r := r) (min_le_right _ _)
    hΦd (R.injOn.mono inter_subset_left) (fun w hw => (hΦmaps hw.1).1)
    (fun y hy => ⟨(Φc (y * Complex.I)).im, by rw [← himΦ y hy]; exact hlimΦ y⟩)
  set G : ℂ → ℂ := fun z => schwarzReflect φ (z + ((-J.force : ℝ) : ℂ)) - schwarzReflect φ ((-J.force : ℝ) : ℂ)
    with hGdef
  have hG : RealChart G r := realChart_of hr hφ
  have h0 : schwarzReflect φ ((-J.force : ℝ) : ℂ) = -(I.force : ℂ) := by
    have h1 : schwarzReflect φ ((-J.force : ℝ) : ℂ) = φ ((-J.force : ℝ) : ℂ) := by
      unfold QuantumZipper.CA.schwarzReflect
      rw [if_pos (by rw [Complex.ofReal_im])]
    have hy : |J.force - J.force| < r := by simpa using hr
    have h2 : Φc (J.force * Complex.I) = (I.force : ℂ) * Complex.I := hf
    have h3 := hφr J.force hy I.force (by rw [← h2]; exact hlimΦ _)
    rw [h1, h3, Complex.ofReal_neg]
  have hGz : ∀ z : ℂ, G z = schwarzReflect φ (z - J.force) + I.force := by
    intro z
    show schwarzReflect φ (z + ((-J.force : ℝ) : ℂ)) - schwarzReflect φ ((-J.force : ℝ) : ℂ) = _
    rw [h0, sub_neg_eq_add, Complex.ofReal_neg, ← sub_eq_add_neg]
  set u : ℂ → ℂ := fun z => -Complex.I * (z - J.force) with hu
  have hure : ∀ z : ℂ, (u z).re = z.im := fun z => by simp [hu]
  have humem : ∀ z ∈ ball (0 : ℂ) r, 0 < z.im → u z ∈ J.openStrip := by
    intro z hz hzi
    show (u z).re ∈ Ioo 0 J.modulus
    rw [hure]
    refine ⟨hzi, ?_⟩
    have h1 : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
    rw [mem_ball_zero_iff] at hz
    linarith [le_abs_self z.im, min_le_right ρ J.modulus]
  have hsubball : ∀ z ∈ ball (0 : ℂ) r, z - (J.force : ℂ) ∈ ball ((-J.force : ℝ) : ℂ) r := by
    intro z hz
    rw [mem_ball_iff_norm]
    rw [mem_ball_zero_iff] at hz
    have : z - (J.force : ℂ) - ((-J.force : ℝ) : ℂ) = z := by push_cast; ring
    rwa [this]
  have hGup : ∀ z ∈ ball (0 : ℂ) r, 0 < z.im → G z = Complex.I * Φ (u z) + I.force := by
    intro z hz hzi
    have hzi' : 0 < (z - (J.force : ℂ)).im := by simpa using hzi
    have h1 : schwarzReflect φ (z - J.force) = φ (z - J.force) := by
      unfold QuantumZipper.CA.schwarzReflect
      rw [if_pos hzi'.le]
    rw [hGz, h1, hφv _ ⟨hzi', hsubball z hz⟩]
  have hGlow : ∀ z ∈ ball (0 : ℂ) r, z.im < 0 → (G z).im < 0 := by
    intro z hz hzi
    have hzi' : (z - (J.force : ℂ)).im < 0 := by simpa using hzi
    have h := (hφ.im_schwarzReflect (hsubball z hz)).2.2 hzi'
    rw [hGz]
    simpa using h
  have hGreal : ∀ x : ℝ, |x| < r → G x = Complex.I * Φc (u x) + I.force := by
    intro x hx
    set y := J.force - x with hydef
    have hy : |y - J.force| < r := by
      have : y - J.force = -x := by rw [hydef]; ring
      rwa [this, abs_neg]
    have hux : u x = (y : ℂ) * Complex.I := by
      simp only [hu, hydef]; push_cast; ring
    have e : ((x : ℂ) - J.force) = ((-y : ℝ) : ℂ) := by rw [hydef]; push_cast; ring
    have h1 : schwarzReflect φ ((-y : ℝ) : ℂ) = φ ((-y : ℝ) : ℂ) := by
      unfold QuantumZipper.CA.schwarzReflect
      rw [if_pos (by rw [Complex.ofReal_im])]
    have h3 := hφr y hy (Φc (y * Complex.I)).im (by rw [← himΦ y hy]; exact hlimΦ y)
    rw [hGz, e, h1, h3, hux]
    conv_rhs => rw [himΦ y hy]
    push_cast
    linear_combination (-((Φc (↑y * Complex.I)).im : ℂ)) * Complex.I_sq
  obtain ⟨a, ha, ha0⟩ := exists_arg hG
  -- the argument of the chart is the turning of `Φ`
  set U : Set ℂ := ball (0 : ℂ) r ∩ {z | 0 < z.im} with hUdef
  have hUo : IsOpen U := isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_im)
  have hUc : IsPreconnected U := ((convex_ball (0 : ℂ) r).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have huc : Continuous u := by rw [hu]; fun_prop
  have hfU : ∀ z ∈ U, ∃ n : ℤ, a z - θ (u z) - 0 = n * (2 * π) := by
    intro z hz
    have huz := humem z hz.1 hz.2
    have h1 : HasDerivAt u (-Complex.I) z := by
      have h := ((hasDerivAt_id z).sub_const (J.force : ℂ)).const_mul (-Complex.I)
      rw [mul_one] at h
      exact h
    have h2 : HasDerivAt (fun x => Complex.I * Φ (u x) + I.force) (Complex.I * (deriv Φ (u z) * -Complex.I)) z :=
      (((hΦat _ huz).comp z h1).const_mul Complex.I).add_const _
    have h3 : G =ᶠ[𝓝 z] fun x => Complex.I * Φ (u x) + I.force :=
      Filter.eventuallyEq_of_mem (hUo.mem_nhds hz) fun x hx => hGup x hx.1 hx.2
    have h4 : deriv G z = deriv Φ (u z) := by
      rw [h3.deriv_eq, h2.deriv]
      linear_combination (-(deriv Φ (u z))) * Complex.I_sq
    have a1 := ha.2 z hz.1
    rw [h4] at a1
    obtain ⟨n, hn⟩ := argOf_sub a1 (hθarg _ huz)
    exact ⟨n, by rw [sub_zero]; exact hn⟩
  have hfc : ContinuousOn (fun z => a z - θ (u z)) U :=
    (ha.1.mono inter_subset_left).sub (hθc.comp huc.continuousOn fun z hz => humem z hz.1 hz.2)
  set z0 : ℂ := ((r/2 : ℝ) : ℂ) * Complex.I with hz0def
  have hz0 : z0 ∈ U := by
    refine ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff, hz0def, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith : 0 < r/2)]
      linarith
    · show 0 < z0.im
      simp [hz0def, hr]
  obtain ⟨n0, hn0⟩ := hfU z0 hz0
  rw [sub_zero] at hn0
  have hfconst : ∀ z ∈ U, a z - θ (u z) = n0 * (2 * π) := by
    intro z hz
    rw [← hn0]
    exact const_of_turns hUc hfc (x₀ := 0) hfU hz hz0
  have hn00 : n0 = 0 := by
    have S : Strip (Ioo 0 J.modulus) Φ (deriv Φ) θ :=
      { conn := ordConnected_Ioo
        isOpen := isOpen_Ioo
        deriv := fun v hv' => hΦat v hv'
        cont := (hΦd.deriv hopenJ).continuousOn
        inj := R.injOn
        per := fun v hv' => by
          have h := hΦper v hv' 1
          rw [Int.cast_one, one_mul] at h
          have e : ((2 * π : ℝ) : ℂ) * Complex.I = 2 * π * Complex.I := by push_cast; ring
          rw [e]; exact h
        arg := fun v hv' => hθarg v hv'
        argc := hθc }
    obtain ⟨xJ, hxJ, hTJ⟩ := IGBlueprint.CutRefEdge.edge_turn hJ (ε := 1 / 2) (by norm_num)
    obtain ⟨xI, hxI, hTI⟩ := IGBlueprint.CutRefEdge.edge_turn hI (ε := 1 / 2) (by norm_num)
    have hT : ∃ t < J.modulus, ∀ w : ℂ, w.re ∈ Icc 0 J.modulus → w.im ∈ Icc 0 (2 * π) → (Φc w).re ≤ xI → w.re ≤ t := by
      set K : Set ℂ := Icc 0 J.modulus ×ℂ Icc 0 (2 * π) with hK
      set T : Set ℂ := K ∩ Φc ⁻¹' {v | v.re ≤ xI} with hTdef
      have hKc : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
      have hTc : IsCompact T := by
        have hcl' : IsClosed T :=
          (cl.cont.mono fun w hw => hw.1).preimage_isClosed_of_isClosed hKc.isClosed
            (isClosed_le Complex.continuous_re continuous_const)
        exact hKc.of_isClosed_subset hcl' inter_subset_left
      by_cases hne : T.Nonempty
      · obtain ⟨w0, hw0, hmax⟩ := hTc.exists_isMaxOn hne Complex.continuous_re.continuousOn
        refine ⟨w0.re, lt_of_le_of_ne hw0.1.1.2 fun h => ?_, fun w h1 h2 h3 => hmax ⟨⟨h1, h2⟩, h3⟩⟩
        have h4 := (cl.edge w0 hw0.1.1).1 h
        have h5 : (Φc w0).re ≤ xI := hw0.2
        rw [h4] at h5
        exact absurd hxI (not_lt.2 h5)
      · exact ⟨0, hmJ, fun w h1 h2 h3 => absurd ⟨w, ⟨h1, h2⟩, h3⟩ hne⟩
    obtain ⟨t, ht, hTt⟩ := hT
    set x0 := (max (max t xJ) 0 + J.modulus) / 2 with hx0def
    have hmax : max (max t xJ) 0 < J.modulus := max_lt (max_lt ht hxJ) hmJ
    have h0x : (0 : ℝ) ≤ max (max t xJ) 0 := le_max_right _ _
    have htx : t < x0 := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) (by rw [hx0def]; linarith)
    have hJx : xJ < x0 := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) (by rw [hx0def]; linarith)
    have hx0 : x0 ∈ Ioo 0 J.modulus := ⟨by rw [hx0def]; linarith, by rw [hx0def]; linarith⟩
    have hβ : ∀ y : ℝ, |θ (x0 + y * Complex.I)| < 1 := by
      intro y
      set n : ℤ := ⌊y / (2 * π)⌋ with hn
      set y' := y - n * (2 * π) with hy'
      have hy'0 : 0 ≤ y' := by
        have h := Int.floor_le (y / (2 * π))
        rw [le_div_iff₀ Real.two_pi_pos] at h
        rw [hy', hn]; linarith
      have hy'1 : y' ≤ 2 * π := by
        have h := Int.lt_floor_add_one (y / (2 * π))
        rw [div_lt_iff₀ Real.two_pi_pos] at h
        rw [hy', hn]; linarith
      set w : ℂ := x0 + y' * Complex.I with hw
      have hwre : w.re = x0 := by simp [hw]
      have hwim : w.im = y' := by simp [hw]
      have hwm : w ∈ J.openStrip := by show w.re ∈ Ioo 0 J.modulus; rw [hwre]; exact hx0
      have e : (x0 : ℂ) + y * Complex.I = w + (n * (2 * π) : ℝ) * Complex.I := by
        rw [hw, hy']; push_cast; ring
      rw [e, hθper w n hwm]
      have hbig : xI < (Φ w).re := by
        rw [← cl.eq hwm]
        by_contra hcon
        have := hTt w (by rw [hwre]; exact ⟨hx0.1.le, hx0.2.le⟩) (by rw [hwim]; exact ⟨hy'0, hy'1⟩) (not_lt.1 hcon)
        rw [hwre] at this
        exact absurd htx (not_lt.2 this)
      have h1 := hTJ w hwm (by rw [hwre]; exact hJx)
      have h2 := hTI (Φ w) (hΦmaps hwm) hbig
      have h3 := abs_sub (J.diskTurn w) (I.diskTurn (Φ w))
      show |J.diskTurn w - I.diskTurn (Φ w)| < 1
      linarith
    have hθlim : Tendsto θ (𝓝[J.openStrip] ((J.force : ℂ) * Complex.I)) (𝓝 (((-n0 : ℤ) : ℝ) * (2 * π))) := by
      set v : ℂ → ℂ := fun w => Complex.I * w + J.force with hvdef
      have hv0 : v ((J.force : ℂ) * Complex.I) = 0 := by
        simp only [hvdef]; linear_combination (J.force : ℂ) * Complex.I_sq
      have huv : ∀ w, u (v w) = w := fun w => by
        simp only [hu, hvdef]; linear_combination (-w) * Complex.I_sq
      have hvt : Tendsto v (𝓝[J.openStrip] ((J.force : ℂ) * Complex.I)) (𝓝 0) := by
        have h : Continuous v := by rw [hvdef]; fun_prop
        rw [← hv0]; exact h.continuousAt.continuousWithinAt.tendsto
      have hvU : ∀ᶠ w in 𝓝[J.openStrip] ((J.force : ℂ) * Complex.I), v w ∈ U := by
        filter_upwards [hvt.eventually_mem (ball_mem_nhds 0 hr), eventually_mem_nhdsWithin] with w h1 h2
        refine ⟨h1, ?_⟩
        show 0 < (v w).im
        have : (v w).im = w.re := by simp [hvdef]
        rw [this]; exact h2.1
      have ha00 : a 0 = 0 := by
        have h := ha0 0 (by simpa using hr)
        rwa [Complex.ofReal_zero] at h
      have hat : Tendsto (fun w => a (v w)) (𝓝[J.openStrip] ((J.force : ℂ) * Complex.I)) (𝓝 0) := by
        have h : ContinuousAt a 0 := ha.1.continuousAt (ball_mem_nhds 0 hr)
        rw [← ha00]; exact h.tendsto.comp hvt
      have h := hat.sub_const ((n0 : ℝ) * (2 * π))
      have e : (0 : ℝ) - n0 * (2 * π) = ((-n0 : ℤ) : ℝ) * (2 * π) := by push_cast; ring
      rw [e] at h
      refine h.congr' ?_
      filter_upwards [hvU] with w hw
      have h1 := hfconst _ hw
      rw [huv] at h1
      linarith
    have hrelim : Tendsto (fun w => (Φ w).re) (𝓝[J.openStrip] ((J.force : ℂ) * Complex.I)) (𝓝 0) := by
      have h := (Complex.continuous_re.tendsto _).comp (hlimΦ J.force)
      have e : (Φc (J.force * Complex.I)).re = 0 := by rw [hf]; simp
      rw [e] at h
      exact h
    have := turn_zero S hθper (fun w hw => (hΦmaps hw).1) hx0 hβ (y0 := J.force) (k := -n0) hθlim hrelim
    omega
  refine ⟨r, G, a, hG, ha, ha0, fun z hz hzi => ⟨humem z hz hzi, hGup z hz hzi, ?_⟩, hGlow, hGreal, hdL⟩
  have h := hfconst z ⟨hz, hzi⟩
  rw [hn00, Int.cast_zero, zero_mul, sub_eq_zero] at h
  exact h

end IGBlueprint.StartFree

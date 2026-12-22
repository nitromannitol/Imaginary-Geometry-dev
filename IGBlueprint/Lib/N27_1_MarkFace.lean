import IGBlueprint.Lib.N27_1_ExpTurn
import IGBlueprint.Lib.N21_3ExtLog
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N27_1.Q025
open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 IGBlueprint.Lib.N25_6
open IGBlueprint.Lib.N21_3
namespace Items

variable {U : Window} {b : PlaneRay} {T s q : ℝ}
variable {e : Side} {c r : ℚ} {g ψ : ℂ → ℂ} {p : ℝ → ℝ} {A : ℂ × ℂ → ℝ}

open N4_2

/-- IG 27.1 piece 7.18: the lift of the divided difference of the bank map. -/
theorem markFace (h : ExitReg U b T) (hq : q ≤ T) (hl : LogExterior b q ψ)
    (ha : Attached b q ψ A) (hf : SmallFace U b T s q e c r g p ψ) :
    ∃ L, PairLift (closure (halfDisk r)) g L ∧ Lift (halfDisk r) g (bankF b q c g) ∧
      (∀ z ∈ halfDisk r, Tendsto (L z) (𝓝[≠] z) (𝓝 (bankF b q c g z))) ∧
      ∀ x ∈ Ioo (-(r:ℝ)) r, ∀ y ∈ Ioo (-(r:ℝ)) r, x ≠ y →
        L x y = bankL b q c ψ A x y := by
  obtain ⟨hfd, hψc, hψe, -⟩ := hf
  obtain ⟨-, -, heq, hgc, hgi, -⟩ := hfd
  obtain ⟨hd, -, hform, hin, -, -⟩ := hl
  obtain ⟨⟨hAc, hAa, hAd⟩, hatt⟩ := ha
  have hrec : reciprocalDisk (b.trace q) q (b.inv q) := (h.1.1.2.2.2 q hq).2.1.1
  have hopen : IsOpen rightHP := isOpen_lt continuous_const Complex.continuous_re
  set K : Set ℂ := closure (halfDisk (r:ℝ)) with hK
  set I0 : Set ℂ := K ∩ {z : ℂ | 0 < z.im} with hI0
  set u : ℂ → ℂ := fun z => faceW b q c z with hu
  set v : ℂ → ℂ := fun z => ψ (faceW b q c z) with hv
  have hure : ∀ z, (u z).re = z.im := by
    intro z
    simp [hu, faceW]
  have huim : ∀ z, (u z).im = -((c:ℝ) + z.re + b.U q) := by
    intro z
    simp [hu, faceW]
  have huc : Continuous u := by
    show Continuous fun z : ℂ => -Complex.I * (((c:ℝ):ℂ) + z + (b.U q : ℂ))
    fun_prop
  have hhd : ∀ z : ℂ, z ∈ halfDisk (r:ℝ) ↔ 0 < z.im ∧ ‖z‖ < r := by
    intro z
    refine ⟨fun hz => ⟨hz.1, mem_ball_zero_iff.1 hz.2⟩, fun hz => ⟨hz.1, mem_ball_zero_iff.2 hz.2⟩⟩
  have hhdo : IsOpen (halfDisk (r:ℝ)) :=
    (isOpen_lt continuous_const Complex.continuous_im).inter isOpen_ball
  have hKconv : Convex ℝ K := by
    have h1 : Convex ℝ (halfDisk (r:ℝ)) :=
      (convex_halfSpace_im_gt 0).inter (convex_ball 0 _)
    exact h1.closure
  have hsubK : halfDisk (r:ℝ) ⊆ K := subset_closure
  have hsubI : halfDisk (r:ℝ) ⊆ I0 := fun z hz => ⟨subset_closure hz, hz.1⟩
  have hKim : ∀ z ∈ K, 0 ≤ z.im := by
    intro z hz
    exact closure_minimal (s := halfDisk (r:ℝ)) (t := {w : ℂ | 0 ≤ w.im})
      (fun w hw => le_of_lt (show 0 < w.im from hw.1)) (isClosed_le continuous_const Complex.continuous_im) hz
  have hIr : ∀ z ∈ I0, u z ∈ rightHP := by
    intro z hz
    show 0 < (u z).re
    rw [hure]
    exact hz.2
  have hexp : ∀ z ∈ K, Complex.exp (v z) = g z := fun z hz => (hψe z hz).1
  have hgne : ∀ z ∈ K, ∀ w ∈ K, z ≠ w → g z ≠ g w := fun z hz w hw hne hh =>
    hne (hgi hz hw hh)
  have hvne : ∀ z ∈ K, ∀ w ∈ K, z ≠ w → v z ≠ v w := by
    intro z hz w hw hne hh
    apply hgne z hz w hw hne
    rw [← hexp z hz, ← hexp w hw, hh]
  have hvim : ∀ z ∈ K, ∀ w ∈ K, |(v w).im - (v z).im| < π := by
    intro z hz w hw
    have h1 := (hψe z hz).2
    have h2 := (hψe w hw).2
    have h3 := abs_sub_le (v w).im (b.tipLog s).im (v z).im
    rw [abs_sub_comm (b.tipLog s).im] at h3
    have h4 : |(v z).im - (b.tipLog s).im| < π/3 := h1
    have h5 : |(v w).im - (b.tipLog s).im| < π/3 := h2
    linarith [Real.pi_pos]
  set Λ : ℂ × ℂ → ℝ := fun z => bankL b q c ψ A z.1 z.2 with hΛ
  have hΛe : ∀ z : ℂ × ℂ, Λ z = A (u z.1, u z.2) - π/2 + expTurn (v z.1) (v z.2) := fun _ => rfl
  set Q : ℂ × ℂ → ℂ := fun z => (g z.2 - g z.1) / (z.2 - z.1) with hQ
  set S : Set (ℂ × ℂ) := {z | z.1 ∈ I0 ∧ z.2 ∈ I0 ∧ z.1 ≠ z.2} with hS
  set B : Set (ℂ × ℂ) := {z | z.1 ∈ K ∧ z.2 ∈ K ∧ z.1 ≠ z.2} with hB
  have hSB : S ⊆ B := fun z hz => ⟨hz.1.1, hz.2.1.1, hz.2.2⟩
  have hBc : B ⊆ closure S := by
    intro z hz
    have h1 : S = {z : ℂ × ℂ | z.1 ≠ z.2} ∩ (I0 ×ˢ I0) := by
      ext w
      simp only [hS, mem_setOf_eq, mem_inter_iff, mem_prod]
      tauto
    have h2 : K ⊆ closure I0 := by
      rw [hK]
      exact closure_minimal (fun w hw => subset_closure (hsubI hw)) isClosed_closure
    rw [h1]
    refine (isOpen_ne_fun continuous_fst continuous_snd).inter_closure ⟨hz.2.2, ?_⟩
    rw [closure_prod_eq]
    exact ⟨h2 hz.1, h2 hz.2.1⟩
  have hnb : ∀ z ∈ B, (𝓝[S] z).NeBot := fun z hz =>
    mem_closure_iff_nhdsWithin_neBot.1 (hBc hz)
  have hψK : ContinuousOn v K := hψc
  have hvt : ∀ z ∈ K, Tendsto v (𝓝[K] z) (𝓝 (v z)) := fun z hz => hψK z hz
  have hfst : ∀ z ∈ B, Tendsto (fun w : ℂ × ℂ => w.1) (𝓝[S] z) (𝓝[K] z.1) := by
    intro z _
    refine tendsto_nhdsWithin_iff.2 ⟨continuous_fst.continuousWithinAt, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact hw.1.1
  have hsnd : ∀ z ∈ B, Tendsto (fun w : ℂ × ℂ => w.2) (𝓝[S] z) (𝓝[K] z.2) := by
    intro z _
    refine tendsto_nhdsWithin_iff.2 ⟨continuous_snd.continuousWithinAt, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact hw.2.1.1
  have hQt : ∀ z ∈ B, Tendsto Q (𝓝[S] z) (𝓝 (Q z)) := by
    intro z hz
    have h1 : Tendsto (fun w : ℂ × ℂ => g w.1) (𝓝[S] z) (𝓝 (g z.1)) :=
      (hgc z.1 hz.1).tendsto.comp (hfst z hz)
    have h2 : Tendsto (fun w : ℂ × ℂ => g w.2) (𝓝[S] z) (𝓝 (g z.2)) :=
      (hgc z.2 hz.2.1).tendsto.comp (hsnd z hz)
    have h3 : Tendsto (fun w : ℂ × ℂ => w.2 - w.1) (𝓝[S] z) (𝓝 (z.2 - z.1)) :=
      ((continuous_snd.sub continuous_fst).tendsto z).mono_left nhdsWithin_le_nhds
    exact (h2.sub h1).div h3 (sub_ne_zero.2 hz.2.2.symm)
  have hQ0 : ∀ z ∈ B, Q z ≠ 0 := fun z hz => div_ne_zero
    (sub_ne_zero.2 (hgne _ hz.2.1 _ hz.1 hz.2.2.symm)) (sub_ne_zero.2 hz.2.2.symm)
  -- the interior lift
  have hΛa : ∀ z ∈ S, ArgOf (Λ z) (Q z) := by
    intro z hz
    have h1 : u z.1 ∈ rightHP := hIr _ hz.1
    have h2 : u z.2 ∈ rightHP := hIr _ hz.2.1
    have hvv : v z.1 ≠ v z.2 := hvne _ hz.1.1 _ hz.2.1.1 hz.2.2
    have huu : u z.1 ≠ u z.2 := by
      intro hh
      apply hvv
      show ψ (u z.1) = ψ (u z.2)
      rw [hh]
    have hE : expQuot (v z.2 - v z.1) ≠ 0 :=
      slitPlane_ne_zero (expQuot_mem_slitPlane (by rw [sub_im]; exact hvim _ hz.1.1 _ hz.2.1.1))
    have a1 := argOf_exp_sub hvv hE
    have a2 : ArgOf (A (u z.1, u z.2)) (dd ψ (u z.1) (u z.2)) := hAa _ h1 _ h2
    have a3 := argOf_mul (argOf_mul a1 a2) argOf_neg_I
    have h3 : (Complex.exp (v z.2) - Complex.exp (v z.1)) / (v z.2 - v z.1) *
        dd ψ (u z.1) (u z.2) * -I = Q z := by
      have h4 : u z.1 - u z.2 = I * (z.2 - z.1) := by
        simp only [hu, faceW]
        ring
      have h5 : v z.2 - v z.1 ≠ 0 := sub_ne_zero.2 hvv.symm
      have h6 : z.2 - z.1 ≠ 0 := sub_ne_zero.2 hz.2.2.symm
      rw [dd, if_neg huu, hexp _ hz.1.1, hexp _ hz.2.1.1,
        show ψ (u z.1) - ψ (u z.2) = -(v z.2 - v z.1) by simp only [hu, hv]; ring, h4, hQ]
      simp only
      field_simp
    rw [h3] at a3
    have h7 : Λ z = expTurn (v z.1) (v z.2) + A (u z.1, u z.2) + -(π/2) := by
      rw [hΛe]
      ring
    rw [h7]
    exact a3
  have hdiff : ∀ z ∈ I0, DifferentiableAt ℂ ψ (u z) := fun z hz =>
    (hd _ (hIr z hz)).differentiableAt (hopen.mem_nhds (hIr z hz))
  have hvc : ContinuousOn v I0 := hψK.mono inter_subset_left
  have hΛc : ContinuousOn Λ S := by
    have h1 : ContinuousOn (fun z : ℂ × ℂ => A (u z.1, u z.2)) S := by
      refine hAc.comp (by fun_prop) fun z hz => ⟨hIr _ hz.1, hIr _ hz.2.1⟩
    have h2 : ContinuousOn (fun z : ℂ × ℂ => expTurn (v z.1) (v z.2)) S := by
      intro z hz
      have h3 : ContinuousWithinAt (fun w : ℂ × ℂ => v w.1) S z :=
        (hvc _ hz.1).comp continuous_fst.continuousWithinAt fun w hw => hw.1
      have h4 : ContinuousWithinAt (fun w : ℂ × ℂ => v w.2) S z :=
        (hvc _ hz.2.1).comp continuous_snd.continuousWithinAt fun w hw => hw.2.1
      exact tendsto_expTurn h3 h4 (hvim _ hz.1.1 _ hz.2.1.1)
    exact (h1.sub continuousOn_const).add h2
  have hAsym : ∀ x ∈ rightHP, ∀ y ∈ rightHP, A (x, y) = A (y, x) := by
    have hPpre : IsPreconnected (rightHP ×ˢ rightHP) :=
      ((convex_halfSpace_re_gt 0).prod (convex_halfSpace_re_gt 0)).isPreconnected
    set f : ℂ × ℂ → ℝ := fun z => A z - A z.swap with hf
    have hfc : ContinuousOn f (rightHP ×ˢ rightHP) :=
      hAc.sub (hAc.comp continuous_swap.continuousOn fun z hz => ⟨hz.2, hz.1⟩)
    have hturn : ∀ z ∈ rightHP ×ˢ rightHP, ∃ n : ℤ, f z = n * (2*π) := by
      intro z hz
      have a1 : ArgOf (A z) (dd ψ z.1 z.2) := hAa _ hz.1 _ hz.2
      have a2 : ArgOf (A z.swap) (dd ψ z.2 z.1) := hAa _ hz.2 _ hz.1
      have hsym : dd ψ z.2 z.1 = dd ψ z.1 z.2 := by
        unfold dd
        by_cases hh : z.1 = z.2
        · rw [hh]
        · rw [if_neg hh, if_neg (Ne.symm hh), ← neg_div_neg_eq, neg_sub, neg_sub]
      rw [hsym] at a2
      have hn0 : (‖dd ψ z.1 z.2‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 a1.1
      have h3 : cis (A z) = cis (A z.swap) := mul_left_cancel₀ hn0 (a1.2.symm.trans a2.2)
      have h4 : Complex.exp (((f z : ℝ) : ℂ) * I) = 1 := by
        have h5 : f z = A z - A z.swap := by rw [hf]
        rw [h5, Complex.ofReal_sub, sub_mul, Complex.exp_sub]
        show cis (A z) / cis (A z.swap) = 1
        rw [h3, div_self (show cis (A z.swap) ≠ 0 from Complex.exp_ne_zero _)]
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h4
      refine ⟨n, ?_⟩
      have h6 := congrArg Complex.im hn
      simpa using h6
    intro x hx y hy
    have h1 : f (x, y) = f (x, x) := const_of_turns hPpre hfc hturn ⟨hx, hy⟩ ⟨hx, hx⟩
    have h2 : f (x, x) = 0 := by simp [hf]
    rw [h2] at h1
    exact sub_eq_zero.1 h1
  have hΛsym : ∀ x ∈ I0, ∀ y ∈ I0, Λ (x, y) = Λ (y, x) := by
    intro x hx y hy
    rw [hΛe, hΛe, hAsym _ (hIr x hx) _ (hIr y hy), expTurn_comm (hvim _ hx.1 _ hy.1)]
  have hlim : ∀ z ∈ B, ∃ k, Tendsto Λ (𝓝[S] z) (𝓝 k) := by
    intro z hz
    have h1 : Tendsto (fun w => Q w / Q z) (𝓝[S] z) (𝓝 1) := by
      have := (hQt z hz).div_const (Q z)
      rwa [div_self (hQ0 z hz)] at this
    have h2 : ∀ᶠ w in 𝓝[S] z, ‖Q w / Q z - 1‖ < 1/2 := by
      have h3 := Metric.tendsto_nhds.1 h1 (1/2) (by norm_num)
      simpa [dist_eq_norm] using h3
    obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhdsWithin_iff.1 h2
    have hd0 : 0 < ‖z.1 - z.2‖ := norm_pos_iff.2 (sub_ne_zero.2 hz.2.2)
    set δ := min ε (‖z.1 - z.2‖/2) with hδ
    have hδ0 : 0 < δ := lt_min hε (half_pos hd0)
    set V : Set (ℂ × ℂ) := (ball z.1 δ ∩ I0) ×ˢ (ball z.2 δ ∩ I0) with hV
    have hVS : V ⊆ S := by
      intro w hw
      refine ⟨hw.1.2, hw.2.2, fun hh => ?_⟩
      have h3 := mem_ball_iff_norm.1 hw.1.1
      have h4 := mem_ball_iff_norm.1 hw.2.1
      have h5 := norm_sub_le_norm_sub_add_norm_sub z.1 w.1 z.2
      rw [norm_sub_rev z.1 w.1] at h5
      rw [hh] at h3 h5
      linarith [min_le_right ε (‖z.1 - z.2‖/2)]
    have hIconv : Convex ℝ I0 := hKconv.inter (convex_halfSpace_im_gt 0)
    have hVpre : IsPreconnected V :=
      (((convex_ball _ _).inter hIconv).prod ((convex_ball _ _).inter hIconv)).isPreconnected
    have hVnear : ∀ w ∈ V, ‖Q w / Q z - 1‖ < 1/2 := by
      intro w hw
      refine hεs ⟨ball_subset_ball (min_le_left ε (‖z.1 - z.2‖/2)) ?_, hVS hw⟩
      rw [show z = (z.1, z.2) from rfl, ← ball_prod_same]
      exact ⟨hw.1.1, hw.2.1⟩
    have hVev : ∀ᶠ w in 𝓝[S] z, w ∈ V := by
      have h3 : ∀ᶠ w in 𝓝[S] z, w ∈ ball z δ :=
        nhdsWithin_le_nhds (ball_mem_nhds z hδ0)
      filter_upwards [h3, self_mem_nhdsWithin] with w hw hwS
      rw [show z = (z.1, z.2) from rfl, ← ball_prod_same] at hw
      exact ⟨⟨hw.1, hwS.1⟩, ⟨hw.2, hwS.2.1⟩⟩
    have hsl : ∀ x : ℂ, ‖x - 1‖ ≤ 1/2 → x ∈ slitPlane := by
      intro x hx
      refine Or.inl ?_
      have h3 := (Complex.abs_re_le_norm (x - 1)).trans hx
      rw [sub_re, one_re, abs_le] at h3
      linarith
    have hQc : ContinuousOn Q V := by
      intro w hw
      have h3 : w ∈ B := hSB (hVS hw)
      have h4 : ContinuousWithinAt (fun x : ℂ × ℂ => g x.1) V w :=
        (hgc _ h3.1).comp continuous_fst.continuousWithinAt fun x hx => (hSB (hVS hx)).1
      have h5 : ContinuousWithinAt (fun x : ℂ × ℂ => g x.2) V w :=
        (hgc _ h3.2.1).comp continuous_snd.continuousWithinAt fun x hx => (hSB (hVS hx)).2.1
      exact (h5.sub h4).div (continuous_snd.sub continuous_fst).continuousWithinAt
        (sub_ne_zero.2 h3.2.2.symm)
    set f : ℂ × ℂ → ℝ := fun w => Λ w - (Q w / Q z).arg with hf
    have hfc : ContinuousOn f V := by
      refine (hΛc.mono hVS).sub fun w hw => ?_
      have h3 : ContinuousWithinAt (fun x => Q x / Q z) V w := (hQc w hw).div_const (Q z)
      exact (Complex.continuousAt_arg (hsl _ (hVnear w hw).le)).comp_continuousWithinAt
        (f := fun x => Q x / Q z) h3
    have hturn : ∀ w ∈ V, ∃ n : ℤ, f w - (Q z).arg = n * (2*π) := by
      intro w hw
      have a1 := hΛa w (hVS hw)
      have hQn : (‖Q w‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 a1.1
      have h2' : cis (Λ w) = cis ((Q w / Q z).arg + (Q z).arg) := by
        refine mul_left_cancel₀ hQn (a1.2.symm.trans ?_)
        have h3 := Complex.norm_mul_exp_arg_mul_I (Q w / Q z)
        have h4 := Complex.norm_mul_exp_arg_mul_I (Q z)
        have h5 : (‖Q w‖ : ℂ) = (‖Q w / Q z‖ : ℂ) * (‖Q z‖ : ℂ) := by
          rw [← Complex.ofReal_mul, ← norm_mul, div_mul_cancel₀ _ (hQ0 z hz)]
        show Q w = (‖Q w‖ : ℂ) * Complex.exp ((((Q w / Q z).arg + (Q z).arg : ℝ) : ℂ) * I)
        rw [h5, Complex.ofReal_add, add_mul, Complex.exp_add, mul_mul_mul_comm, h3, h4,
          div_mul_cancel₀ _ (hQ0 z hz)]
      have h6 : Complex.exp (((f w - (Q z).arg : ℝ) : ℂ) * I) = 1 := by
        have h7 : f w - (Q z).arg = Λ w - ((Q w / Q z).arg + (Q z).arg) := by rw [hf]; ring
        rw [h7, Complex.ofReal_sub, sub_mul, Complex.exp_sub]
        show cis (Λ w) / cis ((Q w / Q z).arg + (Q z).arg) = 1
        rw [h2', div_self (show cis ((Q w / Q z).arg + (Q z).arg) ≠ 0 from Complex.exp_ne_zero _)]
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h6
      refine ⟨n, ?_⟩
      have h8 := congrArg Complex.im hn
      simpa using h8
    obtain ⟨w0, hw0⟩ : V.Nonempty := by
      have := hnb z hz
      exact hVev.exists
    refine ⟨f w0, ?_⟩
    have h3 : Tendsto (fun w => f w0 + (Q w / Q z).arg) (𝓝[S] z) (𝓝 (f w0)) := by
      have h4 := ((Complex.continuousAt_arg (hsl 1 (by norm_num))).tendsto.comp h1).const_add
        (f w0)
      rwa [Complex.arg_one, add_zero] at h4
    refine h3.congr' ?_
    filter_upwards [hVev] with w hw
    have h5 : f w - (Q z).arg = f w0 - (Q z).arg :=
      const_of_turns hVpre (hfc.sub continuousOn_const) hturn hw hw0
    have h6 : f w = f w0 := by linarith
    have h7 : f w = Λ w - (Q w / Q z).arg := by rw [hf]
    linarith
  -- boundary values of the lift
  have hreal : ∀ z ∈ K, ¬ 0 < z.im → z.im = 0 := fun z hz h0 =>
    le_antisymm (not_lt.1 h0) (hKim z hz)
  have hbnz : ∀ z ∈ K, z.im = 0 → diskLogPt b q (u z) ≠ 0 := by
    intro z hz h0
    set ζ : ℂ → ℂ := fun w => Complex.exp (-(b.U q : ℂ)*I - u w) with hζ
    have hζe : ∀ w, ζ w = Complex.exp (I * (((c:ℝ):ℂ) + w)) := by
      intro w
      rw [hζ]
      simp only [hu, faceW]
      congr 1
      push_cast
      ring
    have hζc : Continuous ζ := by
      show Continuous fun w => Complex.exp (-(b.U q : ℂ)*I - u w)
      fun_prop
    have hζP : ∀ w ∈ halfDisk (r:ℝ), ζ w ∈ (puncDisc : Set ℂ) := by
      intro w hw
      have hw' : 0 < w.im := hw.1
      refine ⟨?_, fun hh => Complex.exp_ne_zero _ hh⟩
      rw [mem_ball_zero_iff, hζe, Complex.norm_exp, Real.exp_lt_one_iff]
      have h1 : (I * (((c:ℝ):ℂ) + w)).re = -w.im := by simp
      rw [h1]
      linarith
    have hinv : ∀ w ∈ halfDisk (r:ℝ), b.inv q (pt (ζ w)) = pt (g w) := by
      intro w hw
      have h1 : g w = chart (b.inv q) (ζ w) := by
        rw [heq hw]
        unfold shore
        rw [if_pos (show w ∈ IGBlueprint.H from hw.1), hζe]
        push_cast
        rfl
      rw [chart_spec hrec (hζP w hw), h1]
    have hzc : z ∈ closure (halfDisk (r:ℝ)) := hz
    have hnbz : (𝓝[halfDisk (r:ℝ)] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hzc
    have hcl : pt (ζ z) ∈ closure disc := by
      have h1 : ζ z ∈ closure D := by
        refine mem_closure_of_tendsto (b := 𝓝[halfDisk (r:ℝ)] z)
          ((hζc.tendsto z).mono_left nhdsWithin_le_nhds) ?_
        filter_upwards [self_mem_nhdsWithin] with w hw
        exact (hζP w hw).1
      exact image_closure_subset_closure_image OnePoint.continuous_coe (mem_image_of_mem _ h1)
    have ht1 : Tendsto (fun w => b.inv q (pt (ζ w))) (𝓝[halfDisk (r:ℝ)] z)
        (𝓝 (b.inv q (pt (ζ z)))) := by
      have h1 := hrec.1.2 _ hcl
      refine h1.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · exact ((OnePoint.continuous_coe.comp hζc).tendsto z).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with w hw
        exact subset_closure (mem_image_of_mem _ (hζP w hw).1)
    have ht2 : Tendsto (fun w => b.inv q (pt (ζ w))) (𝓝[halfDisk (r:ℝ)] z) (𝓝 (pt (g z))) := by
      have h1 : Tendsto g (𝓝[halfDisk (r:ℝ)] z) (𝓝 (g z)) :=
        (hgc z hz).mono hsubK
      refine ((OnePoint.continuous_coe.tendsto (g z)).comp h1).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      exact (hinv w hw).symm
    have h3 : b.inv q (pt (ζ z)) = pt (g z) := tendsto_nhds_unique ht1 ht2
    have h4 : diskLogPt b q (u z) = g z := by
      show value (b.inv q (pt (ζ z))) = g z
      rw [h3]
      rfl
    rw [h4, ← hexp z hz]
    exact Complex.exp_ne_zero _
  have hu0 : ∀ z : ℂ, z.im = 0 → (u z).re = 0 := fun z hz => by rw [hure, hz]
  -- the values along one variable
  have hone : ∀ x ∈ K, x.im = 0 → ∀ w ∈ I0,
      Tendsto (fun z => Λ (z, w)) (𝓝[I0] x) (𝓝 (Λ (x, w))) := by
    intro x hx h0 w hw
    have hux := hatt (u x) (hu0 x h0) (hbnz x hx h0)
    have h1 : Tendsto u (𝓝[I0] x) (𝓝[rightHP] (u x)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨(huc.tendsto x).mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact hIr z hz
    have h2 : Tendsto (fun z => A (u z, u w)) (𝓝[I0] x) (𝓝 (A (u x, u w))) :=
      (hux.1.2 (u w) (hIr w hw)).comp h1
    have h3 : Tendsto v (𝓝[I0] x) (𝓝 (v x)) := (hvt x hx).mono_left
      (nhdsWithin_mono _ inter_subset_left)
    have h4 := tendsto_expTurn h3 (tendsto_const_nhds (x := v w)) (hvim x hx w hw.1)
    exact (h2.sub_const _).add h4
  set L : ℂ → ℂ → ℝ := fun z w => if 0 < z.im ∧ ¬ 0 < w.im then Λ (w, z) else Λ (z, w) with hL
  have hLt : ∀ z ∈ B, Tendsto Λ (𝓝[S] z) (𝓝 (L z.1 z.2)) := by
    intro z hz
    obtain ⟨k, hk⟩ := hlim z hz
    have := hnb z hz
    obtain ⟨x, y⟩ := z
    have hx : x ∈ K := hz.1
    have hy : y ∈ K := hz.2.1
    have hxy : x ≠ y := hz.2.2
    -- a one-variable approach identifies the limit
    have hid : ∀ x' ∈ K, x'.im = 0 → ∀ w ∈ I0, ∀ l : ℂ → ℂ × ℂ,
        (∀ z ∈ I0, z ≠ w → l z ∈ S ∧ Λ (l z) = Λ (z, w)) →
        Tendsto l (𝓝 x') (𝓝 (x, y)) → k = Λ (x', w) := by
      intro x' hx' h0 w hw l hl1 hl2
      have hx'w : x' ≠ w := by
        intro hh
        have := hw.2
        rw [← hh] at this
        exact absurd h0 (ne_of_gt this)
      have hnbx : (𝓝[I0] x').NeBot := by
        apply mem_closure_iff_nhdsWithin_neBot.1
        have h1 : K ⊆ closure I0 := by
          rw [hK]
          exact closure_minimal (fun w hw => subset_closure (hsubI hw)) isClosed_closure
        exact h1 hx'
      have h1 : ∀ᶠ z in 𝓝[I0] x', z ∈ I0 ∧ z ≠ w := by
        refine Filter.Eventually.and self_mem_nhdsWithin (nhdsWithin_le_nhds ?_)
        exact (isOpen_ne_fun continuous_id continuous_const).mem_nhds hx'w
      have h2 : Tendsto l (𝓝[I0] x') (𝓝[S] (x, y)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨hl2.mono_left nhdsWithin_le_nhds, ?_⟩
        filter_upwards [h1] with z hz
        exact (hl1 z hz.1 hz.2).1
      have h3 : Tendsto (fun z => Λ (z, w)) (𝓝[I0] x') (𝓝 k) := by
        refine (hk.comp h2).congr' ?_
        filter_upwards [h1] with z hz
        exact (hl1 z hz.1 hz.2).2
      exact tendsto_nhds_unique h3 (hone x' hx' h0 w hw)
    have hkL : k = L x y := by
      by_cases h1 : 0 < x.im
      · by_cases h2 : 0 < y.im
        · have hS1 : (x, y) ∈ S := ⟨⟨hx, h1⟩, ⟨hy, h2⟩, hxy⟩
          have h3 : L x y = Λ (x, y) := by
            rw [hL]
            simp only [h2, not_true, and_false, if_false]
          rw [h3]
          exact tendsto_nhds_unique hk (hΛc (x, y) hS1)
        · have h3 : L x y = Λ (y, x) := by
            rw [hL]
            simp only [h1, h2, not_false_eq_true, and_self, if_true]
          rw [h3]
          have hxI : x ∈ I0 := ⟨hx, h1⟩
          refine hid y hy (hreal y hy h2) x hxI (fun z => (x, z)) (fun z hz hzx => ?_)
            (tendsto_const_nhds.prodMk_nhds tendsto_id)
          exact ⟨⟨hxI, hz, hzx.symm⟩, hΛsym x hxI z hz⟩
      · have h3 : L x y = Λ (x, y) := by
          rw [hL]
          simp only [h1, false_and, if_false]
        rw [h3]
        have hx0 := hreal x hx h1
        by_cases h2 : 0 < y.im
        · have hyI : y ∈ I0 := ⟨hy, h2⟩
          refine hid x hx hx0 y hyI (fun z => (z, y)) (fun z hz hzy => ?_)
            (tendsto_id.prodMk_nhds tendsto_const_nhds)
          exact ⟨⟨hz, hyI, hzy⟩, rfl⟩
        · have hy0 := hreal y hy h2
          have hne : ψ (u x) ≠ ψ (u y) := hvne x hx y hy hxy
          have hj := ((hatt (u x) (hu0 x hx0) (hbnz x hx hx0)).2 (u y) (hu0 y hy0)
            (hbnz y hy hy0) hne).1
          have h4 : Tendsto (fun z : ℂ × ℂ => (u z.1, u z.2)) (𝓝[S] (x, y))
              (𝓝[rightHP ×ˢ rightHP] (u x, u y)) := by
            refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
            · exact (((huc.comp continuous_fst).prodMk (huc.comp continuous_snd)).tendsto
                (x, y)).mono_left nhdsWithin_le_nhds
            · filter_upwards [self_mem_nhdsWithin] with z hz
              exact ⟨hIr _ hz.1, hIr _ hz.2.1⟩
          have h5 := tendsto_expTurn ((hvt x hx).comp (hfst (x, y) hz))
            ((hvt y hy).comp (hsnd (x, y) hz)) (hvim x hx y hy)
          exact tendsto_nhds_unique hk (((hj.comp h4).sub_const _).add h5)
    rwa [hkL] at hk
  have hPL : PairLift K g L := by
    refine ⟨?_, fun z hz w hw hzw => ?_⟩
    · have h1 : ContinuousOn (extendFrom S Λ) B :=
        continuousOn_extendFrom hBc fun z hz => hlim z hz
      refine h1.congr fun z hz => ?_
      exact (extendFrom_eq (hBc hz) (hLt z hz)).symm
    · have hzw' : (z, w) ∈ B := ⟨hz, hw, hzw⟩
      have hwz' : (w, z) ∈ B := ⟨hw, hz, hzw.symm⟩
      have h1 := hLt (z, w) hzw'
      have := hnb (z, w) hzw'
      refine ⟨?_, ?_⟩
      · have h2 := hQt (z, w) hzw'
        refine ⟨hQ0 _ hzw', ?_⟩
        show Q (z, w) = (‖Q (z, w)‖ : ℂ) * Complex.exp ((L z w : ℂ) * I)
        have h3 : Tendsto (fun x => (‖Q x‖ : ℂ) * Complex.exp ((Λ x : ℂ) * I)) (𝓝[S] (z, w))
            (𝓝 ((‖Q (z, w)‖ : ℂ) * Complex.exp ((L z w : ℂ) * I))) :=
          ((Complex.continuous_ofReal.tendsto _).comp h2.norm).mul
            ((Complex.continuous_exp.tendsto _).comp
              (((Complex.continuous_ofReal.tendsto _).comp h1).mul_const I))
        refine tendsto_nhds_unique h2 (h3.congr' ?_)
        filter_upwards [self_mem_nhdsWithin] with x hx
        exact ((hΛa x hx).2).symm
      · have h4 : Tendsto Prod.swap (𝓝[S] (z, w)) (𝓝[S] (w, z)) := by
          refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
          · exact (continuous_swap.tendsto (z, w)).mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with x hx
            exact ⟨hx.2.1, hx.1, hx.2.2.symm⟩
        have h5 : Tendsto Λ (𝓝[S] (z, w)) (𝓝 (L w z)) := by
          refine ((hLt (w, z) hwz').comp h4).congr' ?_
          filter_upwards [self_mem_nhdsWithin] with x hx
          exact hΛsym x.2 hx.2.1 x.1 hx.1
        exact tendsto_nhds_unique h1 h5
  -- the diagonal
  have hbank : ∀ z ∈ I0, bankF b q c g z = A (u z, u z) - π/2 + (v z).im := by
    intro z hz
    have h1 := hIr z hz
    have h2 : diskLogPt b q (u z) = g z := by
      rw [← (hin _ h1).1]
      exact hexp z hz.1
    have h3 : (v z).im = (u z).im + b.U q + (qLog b q (g z)).im := by
      show (ψ (u z)).im = _
      rw [hform _ h1, h2]
      simp
    have h4 : A (u z, u z) = (qLog b q (g z) - lLog b q (g z)).im := by
      rw [hAd _ h1, alpha, h2]
    have h5 : exteriorPhase b q (g z) =
        2 * (qLog b q (g z)).im - (lLog b q (g z)).im - π := rfl
    rw [bankF, h3, h4, h5, huim, sub_im]
    ring
  have hself : ∀ z, expTurn (v z) (v z) = (v z).im := fun z => by
    rw [expTurn_eq, sub_self, expQuot_zero, Complex.arg_one, add_zero]
  have hψd : ∀ z ∈ I0, ContinuousAt v z := fun z hz =>
    ((hdiff z hz).continuousAt).comp huc.continuousAt
  have hAdiag : ∀ z ∈ I0, ContinuousAt (fun w => A (u w, u z)) z ∧
      ContinuousAt (fun w => A (u w, u w)) z := by
    intro z hz
    have h1 : ContinuousAt A (u z, u z) :=
      hAc.continuousAt ((hopen.prod hopen).mem_nhds ⟨hIr z hz, hIr z hz⟩)
    exact ⟨h1.comp_of_eq (huc.continuousAt.prodMk continuousAt_const) rfl,
      h1.comp_of_eq (huc.continuousAt.prodMk huc.continuousAt) rfl⟩
  refine ⟨L, hPL, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro z hz
    have hzI := hsubI hz
    have h1 : ContinuousAt (fun w => A (u w, u w) - π/2 + (v w).im) z :=
      ((hAdiag z hzI).2.sub continuousAt_const).add
        (Complex.continuous_im.continuousAt.comp (hψd z hzI))
    refine (h1.congr ?_).continuousWithinAt
    filter_upwards [hhdo.mem_nhds hz] with w hw
    exact (hbank w (hsubI hw)).symm
  · intro z hz
    have hzI := hsubI hz
    have h1 := hIr z hzI
    have hud : HasDerivAt u (-I) z := by
      have h2 := (((hasDerivAt_id z).const_add (((c:ℝ):ℂ))).add_const (b.U q : ℂ)).const_mul (-I)
      simpa [hu, faceW] using h2
    have hvd : HasDerivAt v (deriv ψ (u z) * -I) z :=
      ((hdiff z hzI).hasDerivAt).comp z hud
    have hgd : HasDerivAt g (Complex.exp (v z) * (deriv ψ (u z) * -I)) z := by
      refine hvd.cexp.congr_of_eventuallyEq ?_
      filter_upwards [hhdo.mem_nhds hz] with w hw
      exact (hexp w (hsubK hw)).symm
    have a1 : ArgOf (v z).im (Complex.exp (v z)) := by
      refine ⟨Complex.exp_ne_zero _, ?_⟩
      show _ = (‖Complex.exp (v z)‖ : ℂ) * Complex.exp (((v z).im : ℂ) * I)
      rw [Complex.norm_exp, Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]
    have a2 : ArgOf (A (u z, u z)) (deriv ψ (u z)) := by
      have h3 := hAa _ h1 _ h1
      rwa [dd, if_pos rfl] at h3
    have a3 := argOf_mul (argOf_mul a1 a2) argOf_neg_I
    rw [hgd.deriv]
    have h4 : bankF b q c g z = (v z).im + A (u z, u z) + -(π/2) := by
      rw [hbank z hzI]
      ring
    rw [h4, ← mul_assoc]
    exact a3
  · intro z hz
    have hzI := hsubI hz
    have h1 : Tendsto (fun w => Λ (z, w)) (𝓝[≠] z) (𝓝 (bankF b q c g z)) := by
      have h2 : Tendsto (fun w => A (u z, u w)) (𝓝 z) (𝓝 (A (u z, u z))) := by
        have h3 : ContinuousAt A (u z, u z) :=
          hAc.continuousAt ((hopen.prod hopen).mem_nhds ⟨hIr z hzI, hIr z hzI⟩)
        exact h3.tendsto.comp (tendsto_const_nhds.prodMk_nhds (huc.tendsto z))
      have h4 := tendsto_expTurn (tendsto_const_nhds (x := v z)) (hψd z hzI).tendsto
        (hvim z hzI.1 z hzI.1)
      have h5 := (h2.sub_const (π/2)).add h4
      rw [hself, ← hbank z hzI] at h5
      exact h5.mono_left nhdsWithin_le_nhds
    refine h1.congr' ?_
    have h6 : ∀ᶠ w in 𝓝[≠] z, w ∈ halfDisk (r:ℝ) := nhdsWithin_le_nhds (hhdo.mem_nhds hz)
    filter_upwards [h6] with w hw
    rw [hL]
    simp only [show 0 < w.im from hw.1, not_true, and_false, if_false]
  · intro x hx y hy hxy
    rw [hL]
    simp only [ofReal_im, lt_irrefl, false_and, if_false]
    rfl

end Items
end IGBlueprint.Lib.N27_1.Q025

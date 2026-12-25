import IGBlueprint.Lib.PrintedP16CutoffStep9
import IGBlueprint.Lib.PrintedP16CutoffK2
import IGBlueprint.Lib.PrintedP16CutoffArc

/-!
# Components cut off by the path: uniform limits and branches of logarithms

Used for `Step10`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real ComplexConjugate Uniformity

namespace IGBlueprint.PrintedIV.Cutoff

open IGBlueprint.Lib

/-! ## Uniform convergence -/

theorem unif_of_local {X β : Type*} [TopologicalSpace X] [UniformSpace β] {K W : Set X}
    (hK : IsCompact K) {f : ℝ → X → β} {g : X → β} {l : Filter ℝ}
    (h : ∀ z ∈ K, ∃ N ∈ 𝓝 z, TendstoUniformlyOn f g l (N ∩ W)) :
    TendstoUniformlyOn f g l (K ∩ W) := by
  refine hK.induction_on (p := fun s => TendstoUniformlyOn f g l (s ∩ W)) ?_ ?_ ?_ ?_
  · intro u _
    exact Eventually.of_forall fun t x hx => hx.1.elim
  · exact fun s t hst ht => ht.mono (inter_subset_inter_left _ hst)
  · intro s t hs ht u hu
    filter_upwards [hs u hu, ht u hu] with i h1 h2 x hx
    exact hx.1.elim (fun h => h1 x ⟨h, hx.2⟩) fun h => h2 x ⟨h, hx.2⟩
  · intro z hz
    obtain ⟨N, hN, hu⟩ := h z hz
    exact ⟨N, mem_nhdsWithin_of_mem_nhds hN, hu⟩

theorem unif_comp {X α β : Type*} [UniformSpace α] [UniformSpace β] {g : α → β} {C : Set α}
    (hC : IsCompact C) (hg : ∀ w ∈ C, ContinuousAt g w) {F : ℝ → X → α} {f : X → α} {l : Filter ℝ}
    {U : Set X} (hf : ∀ x ∈ U, f x ∈ C) (h : TendstoUniformlyOn F f l U) :
    TendstoUniformlyOn (fun t x => g (F t x)) (fun x => g (f x)) l U := by
  intro u hu
  filter_upwards [h _ (hC.uniformContinuousAt_of_continuousAt g hg hu)] with t ht x hx
  exact ht x hx (hf x hx)

theorem unif_pair {X : Type*} {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]
    {F : ℝ → X → α} {f : X → α} {G : ℝ → X → β} {g : X → β} {l : Filter ℝ} {U : Set X}
    (h1 : TendstoUniformlyOn F f l U) (h2 : TendstoUniformlyOn G g l U) :
    TendstoUniformlyOn (fun t x => (F t x, G t x)) (fun x => (f x, g x)) l U := by
  rw [Metric.tendstoUniformlyOn_iff] at h1 h2 ⊢
  intro ε hε
  filter_upwards [h1 ε hε, h2 ε hε] with t a b x hx
  rw [Prod.dist_eq]
  exact max_lt (a x hx) (b x hx)

theorem unif_const {X α : Type*} [PseudoMetricSpace α] {c : ℝ → α} {a : α} {l : Filter ℝ}
    {U : Set X} (h : Tendsto c l (𝓝 a)) :
    TendstoUniformlyOn (fun t _ => c t) (fun _ : X => a) l U := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.1 h ε hε] with t ht x _
  rwa [dist_comm]

/-- A logarithm which vanishes at `0` and whose exponential is close to one on a connected set is
the principal one. -/
theorem log_branch {U : Set ℂ} (hU : IsPreconnected U) (h0 : (0 : ℂ) ∈ U) {l : Filter ℝ}
    {L : ℝ → ℂ → ℂ} (hc : ∀ᶠ t in l, ContinuousOn (L t) U) (h00 : ∀ᶠ t in l, L t 0 = 0)
    (he : TendstoUniformlyOn (fun t x => Complex.exp (L t x)) (fun _ => 1) l U) :
    ∀ᶠ t in l, ∀ x ∈ U, L t x = Complex.log (Complex.exp (L t x)) := by
  filter_upwards [hc, h00, Metric.tendstoUniformlyOn_iff.1 he 1 one_pos] with t hc h00 h x hx
  have key : |(L t x).im| < π := by
    by_contra hn
    have hf : ContinuousOn (fun z => |(L t z).im|) U :=
      (Complex.continuous_im.comp_continuousOn hc).abs
    obtain ⟨z, hz, hzi⟩ := hU.intermediate_value h0 hx hf
      (show π ∈ Icc |(L t 0).im| |(L t x).im| from
        ⟨by rw [h00]; simp [Real.pi_pos.le], not_lt.1 hn⟩)
    have h1 : Complex.exp (L t z) = -(Real.exp (L t z).re : ℂ) := by
      have hs : Real.sin (L t z).im = 0 ∧ Real.cos (L t z).im = -1 := by
        rcases (abs_eq Real.pi_pos.le).1 hzi with h2 | h2 <;> rw [h2] <;> simp
      apply Complex.ext
      · rw [Complex.exp_re, hs.2, Complex.neg_re, Complex.ofReal_re]
        ring
      · rw [Complex.exp_im, hs.1, Complex.neg_im, Complex.ofReal_im]
        ring
    have h2 := h z hz
    rw [h1, dist_eq_norm, sub_neg_eq_add, ← Complex.ofReal_one, ← Complex.ofReal_add,
      Complex.norm_of_nonneg (by positivity)] at h2
    linarith [Real.exp_pos (L t z).re]
  rw [abs_lt] at key
  exact (Complex.log_exp key.1 key.2.le).symm

/-! ## The circle -/

theorem cis_ne_of_sub {a b : ℝ} (h : a - b ∈ Ioo 0 fullTurn) : cis a ≠ cis b := by
  intro he
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 he
  have h1 : a = b + n * (2 * π) := by
    have h2 := congrArg Complex.im hn
    simpa using h2
  have h3 : a - b = n * (2 * π) := by linarith
  have hp := Real.pi_pos
  unfold fullTurn at h
  rw [h3] at h
  have h4 : (0 : ℝ) < n := pos_of_mul_pos_left h.1 (by positivity)
  have h5 : (n : ℝ) < 1 := by
    have h6 := h.2
    nlinarith
  have h7 : 0 < n := by exact_mod_cast h4
  have h8 : n < 1 := by exact_mod_cast h5
  omega

theorem re_lt {z P : ℂ} (hz : ‖z‖ ≤ 1) (hP : ‖P‖ = 1) (h : z ≠ P) : (z * conj P).re < 1 := by
  have h1 := Complex.normSq_pos.2 (sub_ne_zero.2 h)
  rw [Complex.normSq_sub, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, hP] at h1
  nlinarith [norm_nonneg z]

theorem div_unit (x : ℂ) {P : ℂ} (hP : ‖P‖ = 1) : x / P = x * conj P := by
  rw [div_eq_mul_inv, Complex.inv_eq_conj hP]

/-- A good point from an extension of the chart map along an arc around it. -/
theorem good_of_onArc {e : PlaneRay} {F : ℂ → ℂ} {S t u η : ℝ} {I : Set ℝ} (hη : 0 < η)
    (h : OnArc e F S t (Icc (u - η) (u + η)) I) :
    cis u ∈ good e F S t ∧ SeenIn e F t u I := by
  obtain ⟨⟨N, G, hN, hJ, hG, -, hE⟩, x, -, -, hx⟩ := h
  have hu : u ∈ Icc (u - η) (u + η) := ⟨by linarith, by linarith⟩
  have hGe : ∀ v ∈ Icc (u - η) (u + η), G (cis v) = cis (x v) := fun v hv => by
    have hm : cis v ∈ N := hJ (mem_image_of_mem cis hv)
    have := neBot_circle (cis_on_circle v)
    exact tendsto_nhds_unique (tendsto_ext hN hG hE hm) (hx v hv).2.1
  refine ⟨⟨cis_on_circle u, ?_⟩, x u, (hx u hu).1, (hx u hu).2.1⟩
  have h1 : ContinuousAt (fun z => (z * cis (-u)).arg) (cis u) := by
    refine (Complex.continuousAt_arg ?_).comp (f := fun z => z * cis (-u))
      (continuousAt_id.mul continuousAt_const)
    show cis u * cis (-u) ∈ Complex.slitPlane
    rw [cis_mul_neg]
    exact Complex.one_mem_slitPlane
  obtain ⟨r, hr, hr'⟩ := Metric.continuousAt_iff.1 h1 η hη
  refine ⟨N ∩ ball (cis u) r, G, hN.inter isOpen_ball,
    ⟨hJ (mem_image_of_mem cis hu), mem_ball_self hr⟩, hG.mono inter_subset_left,
    fun z hz => hE ⟨hz.1.1, hz.2⟩, fun z hz => ?_, by rw [hGe u hu]; exact (hx u hu).2.2⟩
  have h2 := hr' (mem_ball.1 hz.1.2)
  rw [cis_mul_neg, Complex.arg_one, Real.dist_eq, sub_zero, abs_lt] at h2
  have h3 : ‖z * cis (-u)‖ = 1 := by
    rw [norm_mul, mem_sphere_zero_iff_norm.1 hz.2, norm_cis_one, one_mul]
  have h4 : cis (u + (z * cis (-u)).arg) = z := by
    have h5 : cis (z * cis (-u)).arg = z * cis (-u) := by
      have h6 := Complex.norm_mul_exp_arg_mul_I (z * cis (-u))
      rwa [h3, Complex.ofReal_one, one_mul] at h6
    have h7 : ∀ a b : ℝ, cis (a + b) = cis a * cis b := fun a b => by
      unfold cis
      rw [← Complex.exp_add]
      push_cast
      ring_nf
    rw [h7, h5, mul_left_comm, cis_mul_neg, mul_one]
  rw [← h4, hGe _ ⟨by linarith [h2.1], by linarith [h2.2]⟩]
  exact cis_on_circle _

/-! ## The normalized maps before the cut -/

theorem chart_facts {e : PlaneRay} {F : ℂ → ℂ} {S t : ℝ} (h : AtCut e F S) (ht : t < S) :
    ∃ o c : ℂ, ‖o‖ = 1 ∧ ‖c‖ < 1 ∧ norm e F t = aut o c ∧ norm e F t 0 = -(o * c) ∧
      hmap e F t 0 = 0 ∧ DifferentiableOn ℂ (hmap e F t) D ∧ ∀ x ∈ D, ‖hmap e F t x‖ < 1 ∧
        1 - conj (norm e F t 0) * hmap e F t x ≠ 0 ∧
        ‖(hmap e F t x - norm e F t 0) / (1 - conj (norm e F t 0) * hmap e F t x)‖ =
          ‖psi e F t x‖ := by
  obtain ⟨o, c, ho, hc, hcp, hna⟩ := h.norm_aut ht
  have hy : norm e F t 0 = -(o * c) := by
    rw [hna]
    simp [aut]
  have hoo : conj o * o = 1 := by
    rw [Complex.conj_mul', ho]
    simp
  have hfun : hmap e F t = aut o c ∘ psi e F t := funext fun z => by rw [hmap, hna]; rfl
  have hpn : ∀ x ∈ D, ‖psi e F t x‖ < 1 := fun x hx => (h.psi_mem ht hx).1.1
  refine ⟨o, c, ho, hc, hna, hy, ?_, ?_, fun x hx => ?_⟩
  · rw [hmap, hna, ← hcp]
    simp [aut]
  · intro x hx
    rw [hfun]
    exact ((aut_differentiableAt hc (hpn x hx).le).comp x
      ((h.psi_diff ht).differentiableAt (isOpen_ball.mem_nhds hx))).differentiableWithinAt
  · have h1 : 1 - conj c * psi e F t x ≠ 0 := aut_den hc (hpn x hx).le
    have h1' : 1 - psi e F t x * conj c ≠ 0 := by rwa [mul_comm]
    have h2 : hmap e F t x = o * ((psi e F t x - c) / (1 - conj c * psi e F t x)) := by
      rw [hfun]
      rfl
    have hn : ‖hmap e F t x‖ < 1 := by
      rw [hfun]
      exact aut_lt ho hc (hpn x hx)
    have h3 : 1 - conj (norm e F t 0) * hmap e F t x =
        (1 - conj c * c) / (1 - conj c * psi e F t x) := by
      have h4 : conj (norm e F t 0) = -(conj o * conj c) := by rw [hy, map_neg, map_mul]
      have h5 : 1 - conj (norm e F t 0) * hmap e F t x =
          1 + conj c * ((psi e F t x - c) / (1 - conj c * psi e F t x)) := by
        rw [h4, h2]
        linear_combination (conj c * ((psi e F t x - c) / (1 - conj c * psi e F t x))) * hoo
      rw [h5, eq_div_iff h1, add_mul, one_mul, mul_assoc, div_mul_cancel₀ _ h1]
      ring
    have h6 : 1 - conj (norm e F t 0) * hmap e F t x ≠ 0 := by
      rw [h3]
      exact div_ne_zero (aut_den hc hc.le) h1
    have h7 : hmap e F t x - norm e F t 0 =
        o * psi e F t x * (1 - conj (norm e F t 0) * hmap e F t x) := by
      rw [h3, h2, hy]
      field_simp
      ring
    refine ⟨hn, h6, ?_⟩
    rw [h7, mul_div_cancel_right₀ _ h6, norm_mul, ho, one_mul]

end IGBlueprint.PrintedIV.Cutoff

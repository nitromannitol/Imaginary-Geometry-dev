import IGBlueprint.Lib.RingGrowthGrow
import IGBlueprint.Lib.RingGrowthFill
import QuantumZipper.Proofs.Complex.BasicsMontel
import QuantumZipper.Proofs.Complex.BasicsHurwitz

/-!
# Ring growth: the modulus is continuous

A limit of the ring maps (from the left) or of their inverses (from the right) is again an essential map of rings, and
`GoalGrow` gives the missing inequality. `power_le` keeps the outer circle under control along the family.
-/

set_option autoImplicit false

open Set Filter Topology Metric
open IGBlueprint.Lib.N30_1FinKoebe (Ann)

namespace IGBlueprint.Lib.RingGrowth

/-- Maximum modulus on a ring, from bounds near both circles. -/
theorem ann_le {r C : ℝ} (hr : 0 ≤ r) {Φ : ℂ → ℂ} (hd : DifferentiableOn ℂ Φ (Ann r 1))
    (hin : ∀ ε > 0, ∃ a0 > r, ∀ z ∈ Ann r 1, ‖z‖ < a0 → ‖Φ z‖ ≤ C + ε)
    (hout : ∀ ε > 0, ∃ ρ < 1, ∀ z ∈ Ann r 1, ρ < ‖z‖ → ‖Φ z‖ ≤ C + ε) :
    ∀ z ∈ Ann r 1, ‖Φ z‖ ≤ C := by
  intro z hz
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨a0, ha0, h0⟩ := hin ε hε
  obtain ⟨ρ1, hρ1, h1⟩ := hout ε hε
  obtain ⟨a, ha1, ha2⟩ : ∃ a, r < a ∧ a < min ‖z‖ a0 := exists_between (lt_min hz.1 ha0)
  obtain ⟨b, hb1, hb2⟩ : ∃ b, max ‖z‖ ρ1 < b ∧ b < 1 := exists_between (max_lt hz.2 hρ1)
  have haz : a < ‖z‖ := ha2.trans_le (min_le_left _ _)
  have hzb : ‖z‖ < b := (le_max_left _ _).trans_lt hb1
  set W : Set ℂ := ball 0 b \ closedBall 0 a with hW
  have hWcl : closure W ⊆ closedBall 0 b \ ball 0 a :=
    closure_minimal (fun w hw => ⟨ball_subset_closedBall hw.1, fun h => hw.2 (ball_subset_closedBall h)⟩)
      (isClosed_closedBall.sdiff isOpen_ball)
  have hsub : closedBall (0 : ℂ) b \ ball 0 a ⊆ Ann r 1 := fun w hw =>
    ⟨ha1.trans_le (not_lt.1 fun h => hw.2 (mem_ball_zero_iff.2 h)), (mem_closedBall_zero_iff.1 hw.1).trans_lt hb2⟩
  refine Complex.norm_le_of_forall_mem_frontier_norm_le (isBounded_ball.subset sdiff_subset)
    (DifferentiableOn.diffContOnCl (hd.mono (hWcl.trans hsub))) ?_
    (subset_closure (show z ∈ W from ⟨mem_ball_zero_iff.2 hzb,
      fun h => absurd (mem_closedBall_zero_iff.1 h) (not_le.2 haz)⟩))
  intro w hw
  have hWo : IsOpen W := isOpen_ball.sdiff isClosed_closedBall
  rw [hWo.frontier_eq] at hw
  have hwc := hWcl hw.1
  have hwU := hsub hwc
  have hwb : ‖w‖ ≤ b := mem_closedBall_zero_iff.1 hwc.1
  have hwa : a ≤ ‖w‖ := not_lt.1 fun h => hwc.2 (mem_ball_zero_iff.2 h)
  rcases hwb.lt_or_eq with hlt | heq
  · have hwa' : ‖w‖ = a := by
      refine le_antisymm (not_lt.1 fun h => hw.2 ⟨mem_ball_zero_iff.2 hlt, fun h' => ?_⟩) hwa
      exact absurd (mem_closedBall_zero_iff.1 h') (not_le.2 h)
    exact h0 w hwU (hwa' ▸ ha2.trans_le (min_le_right _ _))
  · exact h1 w hwU (heq ▸ (le_max_right _ _).trans_lt hb1)

/-- Composition with the inverse of a ring map. -/
theorem lift {A : Set ℂ} {a : ℝ} {f F : ℂ → ℂ} {W : Set ℂ} (hA : Hull A) (hf : RingMap A a f)
    (hF : DifferentiableOn ℂ F W) (hm : MapsTo F W (ball 0 1 \ A)) :
    DifferentiableOn ℂ (Function.invFunOn f (Ann (Real.exp (-a)) 1) ∘ F) W ∧
      MapsTo (Function.invFunOn f (Ann (Real.exp (-a)) 1) ∘ F) W (Ann (Real.exp (-a)) 1) ∧
      ∀ z ∈ W, f (Function.invFunOn f (Ann (Real.exp (-a)) 1) (F z)) = F z :=
  ⟨(differentiableOn_inv (isOpen_ann _ _) hf.diff hf.bij).comp hF hm,
    fun _ hz => hf.bij.surjOn.mapsTo_invFunOn (hm hz), fun _ hz => hf.bij.surjOn.rightInvOn_invFunOn (hm hz)⟩

theorem inv_out {A : Set ℂ} {a : ℝ} {f : ℂ → ℂ} (hf : RingMap A a f) {ε : ℝ} (hε : 0 < ε) :
    ∃ r < 1, ∀ w ∈ ball (0 : ℂ) 1 \ A, r < ‖w‖ → 1 - ε < ‖Function.invFunOn f (Ann (Real.exp (-a)) 1) w‖ := by
  obtain ⟨r, hr, h⟩ := hf.back (1 - ε) (by linarith)
  refine ⟨r, hr, fun w hw hrw => h _ (hf.bij.surjOn.mapsTo_invFunOn hw) ?_⟩
  rwa [hf.bij.surjOn.rightInvOn_invFunOn hw]

/-- The outer circle stays under control along a family of hulls. -/
theorem power_le {A B : Set ℂ} {a b : ℝ} {f g : ℂ → ℂ} (hA : Hull A) (hf : RingMap A a f) (hg : RingMap B b g)
    (hAB : A ⊆ B) {N : ℕ} (hN : a ≤ N * b) :
    ∀ z ∈ Ann (Real.exp (-b)) 1, ‖z‖ ^ N ≤ ‖Function.invFunOn f (Ann (Real.exp (-a)) 1) (g z)‖ := by
  have hm : MapsTo g (Ann (Real.exp (-b)) 1) (ball 0 1 \ A) :=
    fun z hz => sdiff_subset_sdiff_right hAB (hg.bij.mapsTo hz)
  obtain ⟨hhd, hhm, hfh⟩ := lift hA hf hg.diff hm
  set h := Function.invFunOn f (Ann (Real.exp (-a)) 1) ∘ g with hh
  have h0 : ∀ z ∈ Ann (Real.exp (-b)) 1, 0 < ‖h z‖ := fun z hz => (Real.exp_pos _).trans (hhm hz).1
  have hle : ∀ z ∈ Ann (Real.exp (-b)) 1, ‖z ^ N / h z‖ ≤ 1 := by
    refine ann_le (Real.exp_pos _).le ((differentiableOn_id.pow N).div hhd fun z hz => norm_pos_iff.1 (h0 z hz))
      (fun ε hε => ?_) (fun ε hε => ?_)
    · have ht : Tendsto (fun x : ℝ => x ^ N * Real.exp a) (𝓝 (Real.exp (-b)))
          (𝓝 (Real.exp (-b) ^ N * Real.exp a)) := ((continuous_pow N).mul continuous_const).tendsto _
      have h1 : Real.exp (-b) ^ N * Real.exp a ≤ 1 := by
        rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_one_iff]
        linarith
      have hev : ∀ᶠ x in 𝓝 (Real.exp (-b)), x ^ N * Real.exp a < 1 + ε :=
        ht.eventually_lt_const (by linarith)
      obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
      refine ⟨Real.exp (-b) + δ, by linarith, fun z hz hza => ?_⟩
      have h2 : dist ‖z‖ (Real.exp (-b)) < δ := by
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [hz.1]
      have h3 := hball h2
      rw [norm_div, norm_pow, div_le_iff₀ (h0 z hz)]
      have h4 : Real.exp (-a) < ‖h z‖ := (hhm hz).1
      have h5 : 1 ≤ Real.exp a * ‖h z‖ := by
        have := mul_le_mul_of_nonneg_left h4.le (Real.exp_pos a).le
        rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
      calc ‖z‖ ^ N ≤ ‖z‖ ^ N * (Real.exp a * ‖h z‖) := le_mul_of_one_le_right (by positivity) h5
        _ = ‖z‖ ^ N * Real.exp a * ‖h z‖ := by ring
        _ ≤ (1 + ε) * ‖h z‖ := mul_le_mul_of_nonneg_right h3.le (norm_nonneg _)
    · set ε' := ε / (1 + ε) with hε'
      have hε'0 : 0 < ε' := by positivity
      obtain ⟨r, hr, hr'⟩ := inv_out hf hε'0
      obtain ⟨ρ, hρ, hρ'⟩ := hg.out (1 - r) (by linarith)
      refine ⟨ρ, hρ, fun z hz hzρ => ?_⟩
      have h1 : r < ‖g z‖ := by
        have := hρ' z hz hzρ
        linarith
      have h2 : 1 - ε' < ‖h z‖ := hr' _ (hm hz) h1
      have h3 : (1 + ε) * (1 - ε') = 1 := by
        rw [hε']
        field_simp
        ring
      rw [norm_div, norm_pow, div_le_iff₀ (h0 z hz)]
      calc ‖z‖ ^ N ≤ 1 := pow_le_one₀ (norm_nonneg _) hz.2.le
        _ = (1 + ε) * (1 - ε') := h3.symm
        _ ≤ (1 + ε) * ‖h z‖ := mul_le_mul_of_nonneg_left h2.le (by linarith)
  intro z hz
  have h1 := hle z hz
  rwa [norm_div, norm_pow, div_le_one (h0 z hz)] at h1

/-- An essential map of rings cannot send a whole inner circle close to the unit circle. -/
theorem exists_low {r ρ s : ℝ} (hr : 0 < r) (hrρ : r < ρ) (hρs : ρ < s) (hs : s < 1) {h : ℂ → ℂ}
    (hd : DifferentiableOn ℂ h (Ann r 1)) (hm : ∀ z ∈ Ann r 1, 0 < ‖h z‖ ∧ ‖h z‖ < 1)
    (hout : ∀ ε > 0, ∃ ρ' < 1, ∀ z ∈ Ann r 1, ρ' < ‖z‖ → 1 - ε < ‖h z‖) :
    ∃ z : ℂ, ‖z‖ = ρ ∧ ‖h z‖ ≤ s := by
  by_contra hcon
  push Not at hcon
  have hs0 : 0 < s := hr.trans (hrρ.trans hρs)
  have hsub : Ann ρ 1 ⊆ Ann r 1 := fun z hz => ⟨hrρ.trans hz.1, hz.2⟩
  have hρ0 : 0 < ρ := hr.trans hrρ
  have hinv : ∀ z ∈ Ann ρ 1, ‖(h z)⁻¹‖ ≤ s⁻¹ := by
    refine ann_le hρ0.le ((hd.mono hsub).inv fun z hz => norm_pos_iff.1 (hm z (hsub hz)).1)
      (fun ε hε => ?_) (fun ε hε => ?_)
    · have hcirc : ∀ z : ℂ, ‖z‖ = ρ → ∀ᶠ w in 𝓝 z, w ∈ Ann r 1 ∧ s < ‖h w‖ := by
        intro z hz
        have hzU : z ∈ Ann r 1 := ⟨hz.symm ▸ hrρ, hz.symm ▸ hρs.trans hs⟩
        have hc := (hd.differentiableAt ((isOpen_ann _ _).mem_nhds hzU)).continuousAt.norm
        exact Filter.Eventually.and ((isOpen_ann _ _).mem_nhds hzU) (hc.tendsto.eventually_const_lt (hcon z hz))
      have hopen : IsOpen {w : ℂ | w ∈ Ann r 1 ∧ s < ‖h w‖} :=
        (hd.continuousOn.norm).isOpen_inter_preimage (isOpen_ann _ _) isOpen_Ioi
      have hsph : sphere (0 : ℂ) ρ ⊆ {w : ℂ | w ∈ Ann r 1 ∧ s < ‖h w‖} := fun z hz =>
        (hcirc z (mem_sphere_zero_iff_norm.1 hz)).self_of_nhds
      obtain ⟨δ, hδ, hth⟩ := (isCompact_sphere (0 : ℂ) ρ).exists_thickening_subset_open hopen hsph
      refine ⟨ρ + δ, by linarith, fun z hz hzδ => ?_⟩
      have hz0 : (‖z‖ : ℂ) ≠ 0 := by
        rw [Ne, Complex.ofReal_eq_zero]
        linarith [hz.1]
      have hzpos : 0 < ‖z‖ := hρ0.trans hz.1
      have hmem : z ∈ thickening δ (sphere (0 : ℂ) ρ) := by
        refine mem_thickening_iff.2 ⟨((ρ / ‖z‖ : ℝ) : ℂ) * z, ?_, ?_⟩
        · rw [mem_sphere_zero_iff_norm, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
            div_mul_cancel₀ _ hzpos.ne']
        · have h1 : z - ((ρ / ‖z‖ : ℝ) : ℂ) * z = ((1 - ρ / ‖z‖ : ℝ) : ℂ) * z := by
            push_cast
            ring
          have h2 : 0 ≤ 1 - ρ / ‖z‖ := by
            rw [sub_nonneg, div_le_one hzpos]
            exact hz.1.le
          rw [dist_eq_norm, h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg h2, sub_mul, one_mul,
            div_mul_cancel₀ _ hzpos.ne']
          linarith
      rw [norm_inv]
      have := (hth hmem).2
      linarith [(inv_le_inv₀ (hm z (hsub hz)).1 hs0).2 this.le]
    · set ε' := 1 - (s⁻¹ + ε)⁻¹ with hε'
      have h1s : 1 < s⁻¹ := (one_lt_inv₀ hs0).2 hs
      have hε'0 : 0 < ε' := by
        have : (s⁻¹ + ε)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
        rw [hε']
        linarith
      obtain ⟨ρ', hρ', h⟩ := hout ε' hε'0
      refine ⟨ρ', hρ', fun z hz hzρ => ?_⟩
      have h2 := h z (hsub hz) hzρ
      rw [hε', sub_sub_cancel] at h2
      rw [norm_inv]
      have h3 : 0 < (s⁻¹ + ε)⁻¹ := by
        have : 0 < s⁻¹ + ε := by linarith
        positivity
      have h4 := (inv_le_inv₀ (hm z (hsub hz)).1 h3).2 h2.le
      rwa [inv_inv] at h4
  obtain ⟨s', hs'1, hs'2⟩ : ∃ s', ρ < s' ∧ s' < s := exists_between hρs
  have hmaps : MapsTo h (Ann ρ 1) (Ann s' 1) := by
    intro z hz
    have h1 := hinv z hz
    rw [norm_inv] at h1
    exact ⟨hs'2.trans_le ((inv_le_inv₀ (hm z (hsub hz)).1 hs0).1 h1), (hm z (hsub hz)).2⟩
  have hout' : ∀ ε > 0, ∃ ρ' < 1, ∀ z ∈ Ann ρ 1, ρ' < ‖z‖ → 1 - ε < ‖h z‖ := fun ε hε => by
    obtain ⟨ρ', hρ', h⟩ := hout ε hε
    exact ⟨ρ', hρ', fun z hz hzρ => h z (hsub hz) hzρ⟩
  have h := (goalGrow ρ s' h hρ0 (hρs.trans hs) (hρ0.trans hs'1) (hd.mono hsub) hmaps hout').1
  linarith

theorem modulus_le {A B : Set ℂ} {a b : ℝ} {f g : ℂ → ℂ} (hA : Hull A) (hf : RingMap A a f) (hg : RingMap B b g)
    (hAB : A ⊆ B) : b ≤ a := by
  have hm : MapsTo g (Ann (Real.exp (-b)) 1) (ball 0 1 \ A) :=
    fun z hz => sdiff_subset_sdiff_right hAB (hg.bij.mapsTo hz)
  obtain ⟨hhd, hhm, hfh⟩ := lift hA hf hg.diff hm
  have hout : ∀ ε > 0, ∃ ρ < 1, ∀ z ∈ Ann (Real.exp (-b)) 1, ρ < ‖z‖ →
      1 - ε < ‖(Function.invFunOn f (Ann (Real.exp (-a)) 1) ∘ g) z‖ := by
    intro ε hε
    obtain ⟨r, hr, hr'⟩ := inv_out hf hε
    obtain ⟨ρ, hρ, hρ'⟩ := hg.out (1 - r) (by linarith)
    refine ⟨ρ, hρ, fun z hz hzρ => hr' _ (hm hz) ?_⟩
    have := hρ' z hz hzρ
    linarith
  have h := (goalGrow _ _ _ (Real.exp_pos (-b)) (Real.exp_lt_one_iff.2 (by linarith [hg.pos]))
    (Real.exp_pos (-a)) hhd hhm hout).1
  have := Real.exp_le_exp.1 h
  linarith

/-- A holomorphic function of modulus at most `1` on a domain with a point of modulus `1` is constant. -/
theorem eqOn_const_of_norm_eq_one {U : Set ℂ} (hU : IsOpen U) (hUc : IsPreconnected U) {F : ℂ → ℂ}
    (hd : DifferentiableOn ℂ F U) (h1 : ∀ z ∈ U, ‖F z‖ ≤ 1) {x : ℂ} (hx : x ∈ U) (hFx : ‖F x‖ = 1) :
    ∀ z ∈ U, F z = F x := by
  have hmax : IsMaxOn (norm ∘ F) U x := fun z hz => by
    show ‖F z‖ ≤ ‖F x‖
    rw [hFx]
    exact h1 z hz
  exact fun z hz => Complex.eqOn_of_isPreconnected_of_isMaxOn_norm hUc hU hd hx hmax hz

theorem goalLeft : GoalLeft := by
  intro K a t hat hHull hmono hpocket m f hR
  have htI : t ∈ Icc a t := right_mem_Icc.2 hat.le
  have haI : a ∈ Icc a t := left_mem_Icc.2 hat.le
  have hanti : ∀ x ∈ Icc a t, ∀ y ∈ Icc a t, x ≤ y → m y ≤ m x := fun x hx y hy hxy =>
    modulus_le (hHull x hx) (hR x hx) (hR y hy) (hmono hx hy hxy)
  have key : ∀ ε > 0, ∃ s0 ∈ Ico a t, m s0 < m t + ε := by
    intro ε hε
    by_contra hcon
    push Not at hcon
    set L := m t + ε with hL
    have hL0 : 0 < L := by
      rw [hL]
      linarith [(hR t htI).pos]
    set r := Real.exp (-L) with hr
    have hr0 : 0 < r := Real.exp_pos _
    have hr1 : r < 1 := Real.exp_lt_one_iff.2 (by linarith)
    set s : ℕ → ℝ := fun n => t - (t - a) / (n + 2) with hs
    have hsI : ∀ n, s n ∈ Ico a t := by
      intro n
      have hn : (0 : ℝ) < n + 2 := by positivity
      have h1 : (t - a) / (n + 2) ≤ t - a := div_le_self (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) n])
      have h2 : 0 < (t - a) / (n + 2) := div_pos (by linarith) hn
      exact ⟨by simp only [hs]; linarith, by simp only [hs]; linarith⟩
    have hsI' : ∀ n, s n ∈ Icc a t := fun n => Ico_subset_Icc_self (hsI n)
    have hst : Tendsto s atTop (𝓝 t) := by
      have h1 : Tendsto (fun n : ℕ => (t - a) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        Tendsto.const_div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds) _
      have h2 := (tendsto_const_nhds (x := t)).sub h1
      rwa [sub_zero] at h2
    have hrs : ∀ n, Ann r 1 ⊆ Ann (Real.exp (-m (s n))) 1 := fun n z hz =>
      ⟨lt_of_le_of_lt (Real.exp_le_exp.2 (neg_le_neg (hcon _ (hsI n)))) hz.1, hz.2⟩
    set F : ℕ → ℂ → ℂ := fun n => f (s n) with hF
    have hFd : ∀ n, DifferentiableOn ℂ (F n) (Ann r 1) := fun n => (hR _ (hsI' n)).diff.mono (hrs n)
    have hFm : ∀ n, ∀ z ∈ Ann r 1, F n z ∈ ball (0 : ℂ) 1 \ K (s n) := fun n z hz =>
      (hR _ (hsI' n)).bij.mapsTo (hrs n hz)
    obtain ⟨φ, G, hφ, hGd, hlim⟩ := QuantumZipper.CA.montel (isOpen_ann r 1) hFd (fun C hCU _ =>
      ⟨1, fun n z hz => (mem_ball_zero_iff.1 (hFm n z (hCU hz)).1).le⟩)
    have hpt : ∀ z ∈ Ann r 1, Tendsto (fun n => F (φ n) z) atTop (𝓝 (G z)) := fun z hz => hlim.tendsto_at hz
    have hG1 : ∀ z ∈ Ann r 1, ‖G z‖ ≤ 1 := fun z hz =>
      le_of_tendsto (hpt z hz).norm (Eventually.of_forall fun n => (mem_ball_zero_iff.1 (hFm _ z hz).1).le)
    -- the outer circle
    obtain ⟨N, hN⟩ : ∃ N : ℕ, m a ≤ N * m t := by
      obtain ⟨N, hN⟩ := exists_nat_ge (m a / m t)
      exact ⟨N, (div_le_iff₀ (hR t htI).pos).1 hN⟩
    have hGout : ∀ ε' > 0, ∃ ρ < 1, ∀ z ∈ Ann r 1, ρ < ‖z‖ → 1 - ε' ≤ ‖G z‖ := by
      intro ε' hε'
      obtain ⟨ρa, hρa, h⟩ := (hR a haI).out ε' hε'
      set ρa' := max ρa 0 with hρa'
      have hρa'1 : ρa' < 1 := max_lt hρa one_pos
      have hev : ∀ᶠ x : ℝ in 𝓝[<] 1, ρa' < x ^ (N + 1) := by
        have h1 : Tendsto (fun x : ℝ => x ^ (N + 1)) (𝓝 1) (𝓝 (1 ^ (N + 1))) := (continuous_pow _).tendsto _
        rw [one_pow] at h1
        exact (h1.mono_left nhdsWithin_le_nhds).eventually_const_lt hρa'1
      obtain ⟨ρ, hρ1, hρ⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' zero_lt_one).1 hev
      refine ⟨max ρ 0, max_lt hρ1 one_pos, fun z hz hzρ => ?_⟩
      refine ge_of_tendsto (hpt z hz).norm (Eventually.of_forall fun n => ?_)
      have hn := hsI' (φ n)
      have hzn := hrs (φ n) hz
      have hNn : m a ≤ N * m (s (φ n)) := hN.trans (mul_le_mul_of_nonneg_left (hanti _ hn t htI hn.2) (Nat.cast_nonneg _))
      have h1 := power_le (hHull a haI) (hR a haI) (hR _ hn) (hmono haI hn hn.1) hNn z hzn
      have h2 : ρa' < ‖z‖ ^ (N + 1) := hρ ⟨(le_max_left _ _).trans_lt hzρ, hz.2⟩
      have h3 : ‖z‖ ^ (N + 1) ≤ ‖z‖ ^ N := pow_le_pow_of_le_one (norm_nonneg _) hz.2.le (Nat.le_succ N)
      have hFa : F (φ n) z ∈ ball (0 : ℂ) 1 \ K a :=
        sdiff_subset_sdiff_right (hmono haI hn hn.1) (hFm _ z hz)
      set w := Function.invFunOn (f a) (Ann (Real.exp (-m a)) 1) (F (φ n) z) with hw
      have hwA : w ∈ Ann (Real.exp (-m a)) 1 := (hR a haI).bij.surjOn.mapsTo_invFunOn hFa
      have hfw : f a w = F (φ n) z := (hR a haI).bij.surjOn.rightInvOn_invFunOn hFa
      have h4 := h w hwA ((le_max_left _ _).trans_lt (h2.trans_le (h3.trans h1)))
      rw [hfw] at h4
      exact h4.le
    -- the limit is not a unimodular constant
    obtain ⟨ρ, hρ1, hρ2⟩ : ∃ ρ, r < ρ ∧ ρ < 1 := exists_between hr1
    obtain ⟨σ, hσ1, hσ2⟩ : ∃ σ, ρ < σ ∧ σ < 1 := exists_between hρ2
    have hρ0 : 0 < ρ := hr0.trans hρ1
    have hsph : sphere (0 : ℂ) ρ ⊆ Ann r 1 := fun z hz => by
      rw [mem_sphere_zero_iff_norm] at hz
      exact ⟨hz.symm ▸ hρ1, hz.symm ▸ hρ2⟩
    have hGlt : ∀ z ∈ Ann r 1, ‖G z‖ < 1 := by
      intro x hx
      refine lt_of_le_of_ne (hG1 x hx) fun h => ?_
      have hc := eqOn_const_of_norm_eq_one (isOpen_ann r 1) (isPreconnected_ann hr0.le) hGd hG1 hx h
      have hu : TendstoUniformlyOn (fun n => F (φ n)) G atTop (sphere (0 : ℂ) ρ) :=
        (tendstoLocallyUniformlyOn_iff_forall_isCompact (isOpen_ann r 1)).1 hlim _ hsph (isCompact_sphere _ _)
      obtain ⟨ra, hra, hra'⟩ := inv_out (hR a haI) (show (0 : ℝ) < 1 - σ by linarith)
      obtain ⟨n, hn⟩ := (Metric.tendstoUniformlyOn_iff.1 hu (1 - ra) (by linarith)).exists
      have hsn := hsI' (φ n)
      have hm' : MapsTo (F (φ n)) (Ann (Real.exp (-m (s (φ n)))) 1) (ball 0 1 \ K a) := fun z hz =>
        sdiff_subset_sdiff_right (hmono haI hsn hsn.1) ((hR _ hsn).bij.mapsTo hz)
      obtain ⟨hhd, hhm, -⟩ := lift (hHull a haI) (hR a haI) (hR _ hsn).diff hm'
      have hrn : Real.exp (-m (s (φ n))) < ρ :=
        (Real.exp_le_exp.2 (neg_le_neg (hcon _ (hsI (φ n))))).trans_lt hρ1
      obtain ⟨z, hz, hzσ⟩ := exists_low (Real.exp_pos _) hrn hσ1 hσ2 hhd
        (fun z hz => ⟨(Real.exp_pos _).trans (hhm hz).1, (hhm hz).2⟩) (fun ε' hε' => by
          obtain ⟨r', hr', h'⟩ := inv_out (hR a haI) hε'
          obtain ⟨ρ', hρ', h''⟩ := (hR _ hsn).out (1 - r') (by linarith)
          refine ⟨ρ', hρ', fun z hz hzρ => h' _ (hm' hz) ?_⟩
          have := h'' z hz hzρ
          change 1 - (1 - r') < ‖F (φ n) z‖ at this
          linarith)
      have hzs : z ∈ sphere (0 : ℂ) ρ := mem_sphere_zero_iff_norm.2 hz
      have h1 := hn z hzs
      have h2 : ra < ‖F (φ n) z‖ := by
        have h3 : ‖G z‖ = 1 := by rw [hc z (hsph hzs), h]
        have h4 := norm_le_norm_add_norm_sub' (G z) (F (φ n) z)
        rw [← dist_eq_norm] at h4
        linarith
      have h5 := hra' _ (hm' (hrs (φ n) (hsph hzs))) h2
      rw [sub_sub_cancel] at h5
      exact absurd hzσ (not_le.2 h5)
    have hGnc : ¬ ∃ c, ∀ z ∈ Ann r 1, G z = c := by
      rintro ⟨c, hc⟩
      have hz1 : (ρ : ℂ) ∈ Ann r 1 := hsph (by rw [mem_sphere_zero_iff_norm, Complex.norm_real,
        Real.norm_of_nonneg hρ0.le])
      have hc1 : ‖c‖ < 1 := hc _ hz1 ▸ hGlt _ hz1
      obtain ⟨ρ', hρ', h⟩ := hGout ((1 - ‖c‖) / 2) (by linarith)
      obtain ⟨y, hy1, hy2⟩ : ∃ y, max ρ' r < y ∧ y < 1 := exists_between (max_lt hρ' hr1)
      have hy0 : 0 ≤ y := hr0.le.trans ((le_max_right _ _).trans hy1.le)
      have hyn : ‖(y : ℂ)‖ = y := by rw [Complex.norm_real, Real.norm_of_nonneg hy0]
      have hyA : (y : ℂ) ∈ Ann r 1 := by
        show r < ‖(y : ℂ)‖ ∧ ‖(y : ℂ)‖ < 1
        rw [hyn]
        exact ⟨(le_max_right _ _).trans_lt hy1, hy2⟩
      have h1 := h _ hyA (by rw [hyn]; exact (le_max_left _ _).trans_lt hy1)
      rw [hc _ hyA] at h1
      linarith
    -- the limit stays out of the earlier hulls
    have hGs : ∀ x ∈ Ico a t, Disjoint (G '' Ann r 1) (K x) := by
      intro x hx
      refine disjoint_left.2 ?_
      rintro w ⟨z0, hz0, rfl⟩ hwK
      have hnw : ¬ ∀ᶠ z in 𝓝 z0, G z = G z0 := by
        intro h
        refine hGnc ⟨G z0, fun z hz => ?_⟩
        exact (hGd.analyticOnNhd (isOpen_ann r 1)).eqOn_of_preconnected_of_eventuallyEq
          analyticOnNhd_const (isPreconnected_ann hr0.le) hz0 h hz
      have hex := QuantumZipper.CA.hurwitz_eventually_exists_eq (isOpen_ann r 1) (fun n => hFd (φ n)) hlim hz0
        rfl hnw one_pos
      have hsx : ∀ᶠ n in atTop, x < s (φ n) :=
        (hst.comp hφ.tendsto_atTop).eventually_const_lt hx.2
      obtain ⟨n, ⟨z, hz, -, hzw⟩, hn⟩ := (hex.and hsx).exists
      have h1 := hFm (φ n) z hz
      rw [hzw] at h1
      exact h1.2 (hmono (Ico_subset_Icc_self hx) (hsI' (φ n)) hn.le hwK)
    have hGimg : G '' Ann r 1 ⊆ ball 0 1 \ K t := by
      have hopen : IsOpen (G '' Ann r 1) := by
        rcases (hGd.analyticOnNhd (isOpen_ann r 1)).is_constant_or_isOpen (isPreconnected_ann hr0.le) with h | h
        · exact absurd h hGnc
        · exact h _ Subset.rfl (isOpen_ann r 1)
      have hball : G '' Ann r 1 ⊆ ball 0 1 := by
        rintro _ ⟨z, hz, rfl⟩
        exact mem_ball_zero_iff.2 (hGlt z hz)
      have hne : (G '' Ann r 1 \ K t).Nonempty := by
        obtain ⟨rt, hrt0, hrt1, hrt⟩ := exists_radius (hHull t htI).compact (hHull t htI).sub
        obtain ⟨ρ', hρ', h⟩ := hGout ((1 - rt) / 2) (by linarith)
        obtain ⟨y, hy1, hy2⟩ : ∃ y, max ρ' r < y ∧ y < 1 := exists_between (max_lt hρ' hr1)
        have hy0 : 0 ≤ y := hr0.le.trans ((le_max_right _ _).trans hy1.le)
        have hyn : ‖(y : ℂ)‖ = y := by rw [Complex.norm_real, Real.norm_of_nonneg hy0]
        have hyA : (y : ℂ) ∈ Ann r 1 := by
          show r < ‖(y : ℂ)‖ ∧ ‖(y : ℂ)‖ < 1
          rw [hyn]
          exact ⟨(le_max_right _ _).trans_lt hy1, hy2⟩
        have h1 := h _ hyA (by rw [hyn]; exact (le_max_left _ _).trans_lt hy1)
        refine ⟨G y, mem_image_of_mem G hyA, fun h2 => ?_⟩
        have h3 := mem_closedBall_zero_iff.1 (hrt h2)
        linarith
      have hdisj : Disjoint (G '' Ann r 1) (K t) :=
        hpocket _ hopen ((isPreconnected_ann hr0.le).image _ hGd.continuousOn) hball hne hGs
      exact fun w hw => ⟨hball hw, fun h => hdisj.le_bot ⟨hw, h⟩⟩
    have hGm : MapsTo G (Ann r 1) (ball 0 1 \ K t) := mapsTo_iff_image_subset.2 hGimg
    obtain ⟨hhd, hhm, -⟩ := lift (hHull t htI) (hR t htI) hGd hGm
    have hout : ∀ ε' > 0, ∃ ρ' < 1, ∀ z ∈ Ann r 1, ρ' < ‖z‖ →
        1 - ε' < ‖(Function.invFunOn (f t) (Ann (Real.exp (-m t)) 1) ∘ G) z‖ := by
      intro ε' hε'
      obtain ⟨r', hr', h'⟩ := inv_out (hR t htI) hε'
      obtain ⟨ρ', hρ', h''⟩ := hGout ((1 - r') / 2) (by linarith)
      refine ⟨ρ', hρ', fun z hz hzρ => h' _ (hGm hz) ?_⟩
      have := h'' z hz hzρ
      linarith
    have h := (goalGrow _ _ _ hr0 hr1 (Real.exp_pos (-m t)) hhd hhm hout).1
    have := Real.exp_le_exp.1 h
    linarith
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨s0, hs0, h⟩ := key ε hε
  filter_upwards [Ioo_mem_nhdsLT hs0.2] with x hx
  have hxI : x ∈ Icc a t := ⟨hs0.1.trans hx.1.le, hx.2.le⟩
  have h1 := hanti x hxI t htI hx.2.le
  have h2 := hanti s0 (Ico_subset_Icc_self hs0) x hxI hx.1.le
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

theorem goalRight : GoalRight := by
  intro K t b htb hHull hmono hright m f hR
  have htI : t ∈ Icc t b := left_mem_Icc.2 htb.le
  have hbI : b ∈ Icc t b := right_mem_Icc.2 htb.le
  have hanti : ∀ x ∈ Icc t b, ∀ y ∈ Icc t b, x ≤ y → m y ≤ m x := fun x hx y hy hxy =>
    modulus_le (hHull x hx) (hR x hx) (hR y hy) (hmono hx hy hxy)
  have key : ∀ ε > 0, ∃ s0 ∈ Ioc t b, m t - ε < m s0 := by
    intro ε hε
    by_contra hcon
    push Not at hcon
    set L := m t - ε with hL
    have hL0 : 0 < L := (hR b hbI).pos.trans_le (hcon b ⟨htb, le_rfl⟩)
    set r := Real.exp (-L) with hr
    have hr0 : 0 < r := Real.exp_pos _
    have hr1 : r < 1 := Real.exp_lt_one_iff.2 (by linarith)
    set s : ℕ → ℝ := fun n => t + (b - t) / (n + 2) with hs
    have hsI : ∀ n, s n ∈ Ioc t b := by
      intro n
      have hn : (0 : ℝ) < n + 2 := by positivity
      have h1 : (b - t) / (n + 2) ≤ b - t := div_le_self (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) n])
      have h2 : 0 < (b - t) / (n + 2) := div_pos (by linarith) hn
      exact ⟨by simp only [hs]; linarith, by simp only [hs]; linarith⟩
    have hsI' : ∀ n, s n ∈ Icc t b := fun n => Ioc_subset_Icc_self (hsI n)
    have hsanti : ∀ j n : ℕ, j ≤ n → s n ≤ s j := by
      intro j n h
      have h1 : (b - t) / ((n : ℝ) + 2) ≤ (b - t) / ((j : ℝ) + 2) :=
        div_le_div_of_nonneg_left (by linarith) (by positivity) (by exact_mod_cast Nat.add_le_add_right h 2)
      simp only [hs]
      linarith
    have hst : Tendsto s atTop (𝓝[>] t) := by
      have h1 : Tendsto (fun n : ℕ => (b - t) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        Tendsto.const_div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds) _
      have h2 := (tendsto_const_nhds (x := t)).add h1
      rw [add_zero] at h2
      exact tendsto_nhdsWithin_iff.2 ⟨h2, Eventually.of_forall fun n => (hsI n).1⟩
    set g : ℕ → ℂ → ℂ := fun n => Function.invFunOn (f (s n)) (Ann (Real.exp (-m (s n))) 1) with hg
    set V : ℕ → Set ℂ := fun j => ball 0 1 \ K (s j) with hV
    set Vb : Set ℂ := ball 0 1 \ K b with hVb
    set U : Set ℂ := ball 0 1 \ K t with hU
    have hUo : IsOpen U := isOpen_ball.sdiff (hHull t htI).compact.isClosed
    have hVo : ∀ j, IsOpen (V j) := fun j => isOpen_ball.sdiff (hHull _ (hsI' j)).compact.isClosed
    have hVbo : IsOpen Vb := isOpen_ball.sdiff (hHull b hbI).compact.isClosed
    have hVbV : ∀ j, Vb ⊆ V j := fun j => sdiff_subset_sdiff_right (hmono (hsI' j) hbI (hsI j).2)
    have hVV : ∀ j n : ℕ, j ≤ n → V j ⊆ V n := fun j n h =>
      sdiff_subset_sdiff_right (hmono (hsI' n) (hsI' j) (hsanti j n h))
    have hgd : ∀ n, DifferentiableOn ℂ (g n) (V n) := fun n =>
      differentiableOn_inv (isOpen_ann _ _) (hR _ (hsI' n)).diff (hR _ (hsI' n)).bij
    have hgm : ∀ n, ∀ w ∈ V n, g n w ∈ Ann (Real.exp (-m (s n))) 1 := fun n w hw =>
      (hR _ (hsI' n)).bij.surjOn.mapsTo_invFunOn hw
    obtain ⟨φ, G0, hφ, hG0d, hlim0⟩ := QuantumZipper.CA.montel hVbo
      (fun n => (hgd n).mono (hVbV n)) (fun C hCV _ =>
      ⟨1, fun n z hz => (hgm n z (hVbV n (hCV hz))).2.le⟩)
    -- the limit on the larger domains
    obtain ⟨rb, hrb0, hrb1, hrb⟩ := exists_radius (hHull b hbI).compact (hHull b hbI).sub
    obtain ⟨y0, hy1, hy2⟩ := exists_between hrb1
    have hy0 : 0 ≤ y0 := hrb0.trans hy1.le
    have hyn : ‖(y0 : ℂ)‖ = y0 := by rw [Complex.norm_real, Real.norm_of_nonneg hy0]
    have hyVb : (y0 : ℂ) ∈ Vb := by
      refine ⟨mem_ball_zero_iff.2 (hyn.symm ▸ hy2), fun h => ?_⟩
      have := mem_closedBall_zero_iff.1 (hrb h)
      rw [hyn] at this
      linarith
    have hvit : ∀ j, ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (V j) ∧
        ∀ x ∈ V j, Tendsto (fun n => g (φ n) x) atTop (𝓝 (H x)) := by
      intro j
      have hmont : ∀ ns : ℕ → ℕ, Tendsto ns atTop atTop → ∃ (ψ : ℕ → ℕ) (H : ℂ → ℂ), StrictMono ψ ∧
          DifferentiableOn ℂ H (V j) ∧ (∀ x ∈ V j, Tendsto (fun n => g (φ (ns (ψ n) + j)) x) atTop (𝓝 (H x))) ∧
          EqOn H G0 Vb := by
        intro ns hns
        have hidx : ∀ n, j ≤ φ (ns n + j) := fun n => (Nat.le_add_left j (ns n)).trans (hφ.id_le _)
        obtain ⟨ψ, H, hψ, hHd, hl⟩ := QuantumZipper.CA.montel (hVo j)
          (F := fun n => g (φ (ns n + j))) (fun n => (hgd _).mono (hVV j _ (hidx n)))
          (fun C hCV _ => ⟨1, fun n z hz => (hgm _ z (hVV j _ (hidx n) (hCV hz))).2.le⟩)
        refine ⟨ψ, H, hψ, hHd, fun x hx => hl.tendsto_at hx, fun x hx => ?_⟩
        have h1 : Tendsto (fun n => ns (ψ n) + j) atTop atTop :=
          tendsto_atTop_mono (fun n => Nat.le_add_right _ _) (hns.comp hψ.tendsto_atTop)
        exact tendsto_nhds_unique (hl.tendsto_at (hVbV j hx)) ((hlim0.tendsto_at hx).comp h1)
      obtain ⟨ψ, H, hψ, hHd, -, hHG⟩ := hmont id tendsto_id
      refine ⟨H, hHd, fun x hx => ?_⟩
      have hshift : Tendsto (fun n => g (φ (n + j)) x) atTop (𝓝 (H x)) := by
        refine tendsto_of_subseq_tendsto fun ns hns => ?_
        obtain ⟨ψ', H', hψ', hHd', hl', hHG'⟩ := hmont ns hns
        have heq : EqOn H' H (V j) := by
          have hev : H' =ᶠ[𝓝 (y0 : ℂ)] H := by
            filter_upwards [hVbo.mem_nhds hyVb] with w hw
            rw [hHG' hw, hHG hw]
          exact (hHd'.analyticOnNhd (hVo j)).eqOn_of_preconnected_of_eventuallyEq (hHd.analyticOnNhd (hVo j))
            (hHull _ (hsI' j)).compl.isPreconnected (hVbV j hyVb) hev
        exact ⟨ψ', heq hx ▸ hl' x hx⟩
      exact (tendsto_add_atTop_iff_nat (f := fun n => g (φ n) x) j).1 hshift
    choose H hHd hHlim using hvit
    set G : ℂ → ℂ := fun x => limUnder atTop fun n => g (φ n) x with hG
    have hGH : ∀ j, EqOn G (H j) (V j) := fun j x hx => (hHlim j x hx).limUnder_eq
    have hUV : ∀ x ∈ U, ∀ᶠ j in atTop, x ∈ V j := by
      intro x hx
      have h := hright {x} isCompact_singleton (singleton_subset_iff.2 hx)
      filter_upwards [hst.eventually h] with j hj
      exact ⟨hx.1, fun h' => hj.le_bot ⟨rfl, h'⟩⟩
    have hGpt : ∀ x ∈ U, Tendsto (fun n => g (φ n) x) atTop (𝓝 (G x)) := by
      intro x hx
      obtain ⟨j, hj⟩ := (hUV x hx).exists
      rw [hGH j hj]
      exact hHlim j x hj
    have hGd : DifferentiableOn ℂ G U := by
      intro x hx
      obtain ⟨j, hj⟩ := (hUV x hx).exists
      have h1 : DifferentiableAt ℂ (H j) x := (hHd j).differentiableAt ((hVo j).mem_nhds hj)
      refine (h1.congr_of_eventuallyEq ?_).differentiableWithinAt
      filter_upwards [(hVo j).mem_nhds hj] with w hw using hGH j hw
    have hev : ∀ x ∈ U, ∀ᶠ n in atTop, x ∈ V (φ n) := fun x hx => hφ.tendsto_atTop.eventually (hUV x hx)
    have hrs : ∀ n, r ≤ Real.exp (-m (s n)) := fun n => Real.exp_le_exp.2 (neg_le_neg (hcon _ (hsI n)))
    have hG1 : ∀ x ∈ U, ‖G x‖ ≤ 1 := fun x hx => by
      refine le_of_tendsto (hGpt x hx).norm ?_
      filter_upwards [hev x hx] with n hn using (hgm _ x hn).2.le
    have hGr : ∀ x ∈ U, r ≤ ‖G x‖ := fun x hx => by
      refine ge_of_tendsto (hGpt x hx).norm ?_
      filter_upwards [hev x hx] with n hn using ((hrs _).trans_lt (hgm _ x hn).1).le
    -- the outer circle
    obtain ⟨N, hN⟩ : ∃ N : ℕ, m t ≤ N * m b := by
      obtain ⟨N, hN⟩ := exists_nat_ge (m t / m b)
      exact ⟨N, (div_le_iff₀ (hR b hbI).pos).1 hN⟩
    have hGout : ∀ ε' > 0, ∃ ρ < 1, ∀ w ∈ U, ρ < ‖w‖ → 1 - ε' ≤ ‖G w‖ := by
      intro ε' hε'
      have hev1 : ∀ᶠ x : ℝ in 𝓝[<] 1, 1 - ε' < x ^ (N + 1) := by
        have h1 : Tendsto (fun x : ℝ => x ^ (N + 1)) (𝓝 1) (𝓝 (1 ^ (N + 1))) := (continuous_pow _).tendsto _
        rw [one_pow] at h1
        exact (h1.mono_left nhdsWithin_le_nhds).eventually_const_lt (by linarith)
      obtain ⟨c, hc1, hc⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' zero_lt_one).1 hev1
      set c' := max c 0 with hc'
      have hc'1 : c' < 1 := max_lt hc1 one_pos
      obtain ⟨rr, hrr, h⟩ := inv_out (hR b hbI) (show (0 : ℝ) < 1 - c' by linarith)
      refine ⟨max rr rb, max_lt hrr hrb1, fun w hw hwρ => ?_⟩
      have hwb : w ∈ Vb := by
        refine ⟨hw.1, fun h' => ?_⟩
        have := mem_closedBall_zero_iff.1 (hrb h')
        exact absurd ((le_max_right _ _).trans_lt hwρ) (not_lt.2 this)
      refine ge_of_tendsto (hGpt w hw).norm (Eventually.of_forall fun n => ?_)
      set z := Function.invFunOn (f b) (Ann (Real.exp (-m b)) 1) w with hz
      have hzA : z ∈ Ann (Real.exp (-m b)) 1 := (hR b hbI).bij.surjOn.mapsTo_invFunOn hwb
      have hfz : f b z = w := (hR b hbI).bij.surjOn.rightInvOn_invFunOn hwb
      have hzc : c' < ‖z‖ := by
        have := h w hwb ((le_max_left _ _).trans_lt hwρ)
        rwa [sub_sub_cancel] at this
      have hn := hsI' (φ n)
      have hNn : m (s (φ n)) ≤ N * m b := (hanti t htI _ hn hn.1).trans hN
      have h1 := power_le (hHull _ hn) (hR _ hn) (hR b hbI) (hmono hn hbI (hsI (φ n)).2) hNn z hzA
      rw [hfz] at h1
      have h2 : 1 - ε' < ‖z‖ ^ (N + 1) := hc ⟨(le_max_left _ _).trans_lt hzc, hzA.2⟩
      have h3 : ‖z‖ ^ (N + 1) ≤ ‖z‖ ^ N := pow_le_pow_of_le_one (norm_nonneg _) hzA.2.le (Nat.le_succ N)
      exact (h2.trans_le (h3.trans h1)).le
    -- the limit is not a unimodular constant
    have hrbm : Real.exp (-m b) < 1 := Real.exp_lt_one_iff.2 (by linarith [(hR b hbI).pos])
    obtain ⟨ρ, hρ1, hρ2⟩ : ∃ ρ, Real.exp (-m b) < ρ ∧ ρ < 1 := exists_between hrbm
    obtain ⟨σ, hσ1, hσ2⟩ : ∃ σ, ρ < σ ∧ σ < 1 := exists_between hρ2
    have hsph : sphere (0 : ℂ) ρ ⊆ Ann (Real.exp (-m b)) 1 := fun z hz => by
      rw [mem_sphere_zero_iff_norm] at hz
      exact ⟨hz.symm ▸ hρ1, hz.symm ▸ hρ2⟩
    have hUc : IsPreconnected U := (hHull t htI).compl.isPreconnected
    have hVbU : Vb ⊆ U := sdiff_subset_sdiff_right (hmono htI hbI htb.le)
    have hGlt : ∀ x ∈ U, ‖G x‖ < 1 := by
      intro x hx
      refine lt_of_le_of_ne (hG1 x hx) fun h => ?_
      have hc := eqOn_const_of_norm_eq_one hUo hUc hGd hG1 hx h
      set C := f b '' sphere (0 : ℂ) ρ with hC
      have hCc : IsCompact C := (isCompact_sphere _ _).image_of_continuousOn ((hR b hbI).diff.continuousOn.mono hsph)
      have hCV : C ⊆ Vb := by
        rintro _ ⟨z, hz, rfl⟩
        exact (hR b hbI).bij.mapsTo (hsph hz)
      have hu : TendstoUniformlyOn (fun n => g (φ n)) G0 atTop C :=
        (tendstoLocallyUniformlyOn_iff_forall_isCompact hVbo).1 hlim0 _ hCV hCc
      obtain ⟨n, hn⟩ := (Metric.tendstoUniformlyOn_iff.1 hu (1 - σ) (by linarith)).exists
      have hsn := hsI' (φ n)
      have hm' : MapsTo (f b) (Ann (Real.exp (-m b)) 1) (ball 0 1 \ K (s (φ n))) := fun z hz =>
        hVbV (φ n) ((hR b hbI).bij.mapsTo hz)
      obtain ⟨hhd, hhm, -⟩ := lift (hHull _ hsn) (hR _ hsn) (hR b hbI).diff hm'
      obtain ⟨z, hz, hzσ⟩ := exists_low (Real.exp_pos _) hρ1 hσ1 hσ2 hhd
        (fun z hz => ⟨(Real.exp_pos _).trans (hhm hz).1, (hhm hz).2⟩) (fun ε' hε' => by
          obtain ⟨r', hr', h'⟩ := inv_out (hR _ hsn) hε'
          obtain ⟨ρ', hρ', h''⟩ := (hR b hbI).out (1 - r') (by linarith)
          refine ⟨ρ', hρ', fun z hz hzρ => h' _ (hm' hz) ?_⟩
          have := h'' z hz hzρ
          linarith)
      have hzs : z ∈ sphere (0 : ℂ) ρ := mem_sphere_zero_iff_norm.2 hz
      have hwC : f b z ∈ C := mem_image_of_mem _ hzs
      have h1 := hn _ hwC
      have hG0x : ‖G0 (f b z)‖ = 1 := by
        have hwV := hCV hwC
        have h2 : G (f b z) = G0 (f b z) :=
          tendsto_nhds_unique (hGpt _ (hVbU hwV)) (hlim0.tendsto_at hwV)
        rw [← h2, hc _ (hVbU hwV), h]
      have h4 := norm_le_norm_add_norm_sub' (G0 (f b z)) (g (φ n) (f b z))
      rw [← dist_eq_norm] at h4
      have h5 : σ < ‖g (φ n) (f b z)‖ := by linarith
      exact absurd hzσ (not_le.2 h5)
    have hGnc : ¬ ∃ c, ∀ z ∈ U, G z = c := by
      rintro ⟨c, hc⟩
      have hc1 : ‖c‖ < 1 := hc _ (hVbU hyVb) ▸ hGlt _ (hVbU hyVb)
      obtain ⟨ρ', hρ', h⟩ := hGout ((1 - ‖c‖) / 2) (by linarith)
      obtain ⟨y, hy1', hy2'⟩ : ∃ y, max ρ' rb < y ∧ y < 1 := exists_between (max_lt hρ' hrb1)
      have hy0' : 0 ≤ y := hrb0.trans ((le_max_right _ _).trans hy1'.le)
      have hyn' : ‖(y : ℂ)‖ = y := by rw [Complex.norm_real, Real.norm_of_nonneg hy0']
      have hyb : (y : ℂ) ∈ Vb := by
        refine ⟨mem_ball_zero_iff.2 (hyn'.symm ▸ hy2'), fun h' => ?_⟩
        have := mem_closedBall_zero_iff.1 (hrb h')
        rw [hyn'] at this
        exact absurd ((le_max_right _ _).trans_lt hy1') (not_lt.2 this)
      have h1 := h _ (hVbU hyb) (by rw [hyn']; exact (le_max_left _ _).trans_lt hy1')
      rw [hc _ (hVbU hyb)] at h1
      linarith
    have hopen : IsOpen (G '' U) := by
      rcases (hGd.analyticOnNhd hUo).is_constant_or_isOpen hUc with h | h
      · exact absurd h hGnc
      · exact h _ Subset.rfl hUo
    have hGm : MapsTo G U (Ann r 1) := by
      intro x hx
      refine ⟨lt_of_le_of_ne (hGr x hx) fun h => ?_, hGlt x hx⟩
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopen _ (mem_image_of_mem G hx)
      set c : ℝ := max (1 - δ / (2 * r)) 0 with hc
      have hc0 : 0 ≤ c := le_max_right _ _
      have hc1 : c < 1 := by
        rw [hc]
        refine max_lt ?_ one_pos
        have : 0 < δ / (2 * r) := by positivity
        linarith
      have hmem : (c : ℂ) * G x ∈ ball (G x) δ := by
        have h1 : (c : ℂ) * G x - G x = ((c - 1 : ℝ) : ℂ) * G x := by push_cast; ring
        rw [mem_ball, dist_eq_norm, h1, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith),
          ← h]
        have h2 : 1 - δ / (2 * r) ≤ c := le_max_left _ _
        have h3 : δ / (2 * r) * r = δ / 2 := by field_simp
        nlinarith [mul_le_mul_of_nonneg_right (show -(c - 1) ≤ δ / (2 * r) by linarith) hr0.le]
      obtain ⟨y, hy, hyc⟩ := hball hmem
      have h1 := hGr y hy
      rw [hyc, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc0, ← h] at h1
      exact absurd h1 (not_le.2 (mul_lt_of_lt_one_left hr0 hc1))
    have hft : MapsTo (f t) (Ann (Real.exp (-m t)) 1) U := (hR t htI).bij.mapsTo
    have hout : ∀ ε' > 0, ∃ ρ' < 1, ∀ z ∈ Ann (Real.exp (-m t)) 1, ρ' < ‖z‖ → 1 - ε' < ‖(G ∘ f t) z‖ := by
      intro ε' hε'
      obtain ⟨c, hc, h'⟩ := hGout (ε' / 2) (by linarith)
      obtain ⟨ρ', hρ', h''⟩ := (hR t htI).out (1 - c) (by linarith)
      refine ⟨ρ', hρ', fun z hz hzρ => ?_⟩
      have h1 := h'' z hz hzρ
      have h2 := h' _ (hft hz) (by linarith)
      show 1 - ε' < ‖G (f t z)‖
      linarith
    have h := (goalGrow _ _ (G ∘ f t) (Real.exp_pos (-m t))
      (Real.exp_lt_one_iff.2 (by linarith [(hR t htI).pos])) hr0 (hGd.comp (hR t htI).diff hft)
      (hGm.comp hft) hout).1
    have := Real.exp_le_exp.1 h
    linarith
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨s0, hs0, h⟩ := key ε hε
  filter_upwards [Ioo_mem_nhdsGT hs0.1] with x hx
  have hxI : x ∈ Icc t b := ⟨hx.1.le, hx.2.le.trans hs0.2⟩
  have h1 := hanti t htI x hxI hx.1.le
  have h2 := hanti x hxI s0 (Ioc_subset_Icc_self hs0) hx.2.le
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end IGBlueprint.Lib.RingGrowth

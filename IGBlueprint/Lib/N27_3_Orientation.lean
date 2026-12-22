import IGBlueprint.Meetings
import IGBlueprint.Lib.N7_4ShieldUniq
import IGBlueprint.Lib.N5_3LiftBase
import InteractingSLE.Spec.Supplement.S9BSide

/-! Node 27.3: the two sides of a proper curve agree with the orientation of a positively
oriented chart, by the variation of the argument along the curve. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3

open InteractingSLE InteractingSLE.Supp9B

/-- The variation of the argument of a nowhere zero path on an interval. -/
def turnVar (f : ℝ → ℂ) (a b : ℝ) : ℝ :=
  if h : ∃ θ, N7_4.IsArgLift f a b θ then h.choose b - h.choose a else 0

theorem turnVar_eq {f : ℝ → ℂ} {a b : ℝ} {θ : ℝ → ℝ} (hab : a ≤ b)
    (hne : ∀ t ∈ Icc a b, f t ≠ 0) (h : N7_4.IsArgLift f a b θ) :
    turnVar f a b = θ b - θ a := by
  have he : ∃ θ, N7_4.IsArgLift f a b θ := ⟨θ, h⟩
  rw [turnVar, dif_pos he]
  exact N7_4.isArgLift_diff_const hab hne he.choose_spec h

theorem turnVar_add {f : ℝ → ℂ} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hf : ContinuousOn f (Icc a c)) (hne : ∀ t ∈ Icc a c, f t ≠ 0) :
    turnVar f a c = turnVar f a b + turnVar f b c := by
  obtain ⟨θ, hθ⟩ := N7_4.exists_arg_lift (hab.trans hbc) hf hne
  have h1 : Icc a b ⊆ Icc a c := Icc_subset_Icc_right hbc
  have h2 : Icc b c ⊆ Icc a c := Icc_subset_Icc_left hab
  rw [turnVar_eq (hab.trans hbc) hne hθ,
    turnVar_eq hab (fun t ht => hne t (h1 ht)) ⟨hθ.1.mono h1, fun t ht => hθ.2 t (h1 ht)⟩,
    turnVar_eq hbc (fun t ht => hne t (h2 ht)) ⟨hθ.1.mono h2, fun t ht => hθ.2 t (h2 ht)⟩]
  ring

theorem continuousOn_turnVar {f : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    {U : Set ℂ} (hU : IsOpen U) (h : ∀ w ∈ U, ∀ t ∈ Icc a b, f t ≠ w) :
    ContinuousOn (fun w => turnVar (fun t => f t - w) a b) U := by
  intro w0 hw0
  refine ContinuousAt.continuousWithinAt ?_
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU w0 hw0
  set D : Set (ℂ × ℝ) := ball w0 ε ×ˢ Icc a b with hD
  have hcv : Convex ℝ D := (convex_ball _ _).prod (convex_Icc _ _)
  have hg : ContinuousOn (fun p : ℂ × ℝ => f p.2 - p.1) D :=
    (hf.comp continuous_snd.continuousOn fun p hp => hp.2).sub continuous_fst.continuousOn
  have hne : ∀ p ∈ D, f p.2 - p.1 ≠ 0 := fun p hp =>
    sub_ne_zero.2 (h p.1 (hball hp.1) p.2 hp.2)
  have h0 : (w0, a) ∈ D := ⟨mem_ball_self hε, le_rfl, hab⟩
  obtain ⟨L, hL, -, hLa⟩ := N5_3LiftBase.exists_arg_lift_convex hcv hg hne h0
    (a₀ := Complex.arg (f a - w0))
    ⟨hne _ h0, (Complex.norm_mul_exp_arg_mul_I _).symm⟩
  have heq : ∀ w ∈ ball w0 ε, turnVar (fun t => f t - w) a b = L (w, b) - L (w, a) := by
    intro w hw
    refine turnVar_eq (θ := fun t => L (w, t)) hab (fun t ht => hne (w, t) ⟨hw, ht⟩) ⟨?_, ?_⟩
    · exact hL.comp (Continuous.prodMk_right w).continuousOn fun t ht => ⟨hw, ht⟩
    · exact fun t ht => (hLa (w, t) ⟨hw, ht⟩).2
  have hc : ∀ t ∈ Icc a b, ContinuousAt (fun w => L (w, t)) w0 := by
    intro t ht
    have : ContinuousOn (fun w => L (w, t)) (ball w0 ε) :=
      hL.comp (Continuous.prodMk_left t).continuousOn fun w hw => ⟨hw, ht⟩
    exact this.continuousAt (ball_mem_nhds _ hε)
  refine ((hc b ⟨hab, le_rfl⟩).sub (hc a ⟨le_rfl, hab⟩)).congr ?_
  exact Filter.eventuallyEq_of_mem (ball_mem_nhds _ hε) fun w hw => (heq w hw).symm

theorem abs_arg_one_sub_le {u : ℂ} (hu : ‖u‖ ≤ 1 / 8) : |Complex.arg (1 - u)| ≤ 1 / 4 := by
  have h1 : ‖-u‖ ≤ 1 / 2 := by rw [norm_neg]; linarith
  have h2 := Complex.norm_log_one_add_half_le_self h1
  rw [← sub_eq_add_neg, norm_neg] at h2
  have h3 := Complex.abs_im_le_norm (Complex.log (1 - u))
  rw [Complex.log_im] at h3
  linarith

/-- On a bounded preconnected set far from the two ends the variation is nearly constant. -/
theorem turnVar_close {f : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    {P : Set ℂ} (hP : IsPreconnected P) (hav : ∀ w ∈ P, ∀ t ∈ Icc a b, f t ≠ w) {R : ℝ}
    (hR : ∀ w ∈ P, ‖w‖ ≤ R) (ha : 8 * R < ‖f a‖) (hb : 8 * R < ‖f b‖) {w w' : ℂ}
    (hw : w ∈ P) (hw' : w' ∈ P) :
    |turnVar (fun t => f t - w) a b - turnVar (fun t => f t - w') a b| ≤ 1 := by
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR w hw)
  have hfa : f a ≠ 0 := norm_pos_iff.1 (by linarith)
  have hfb : f b ≠ 0 := norm_pos_iff.1 (by linarith)
  set A : ℝ → ℂ → ℝ := fun t z => Complex.arg (1 - z / f t) with hA
  have hsmall : ∀ t, 8 * R < ‖f t‖ → f t ≠ 0 → ∀ z ∈ P, ‖z / f t‖ ≤ 1 / 8 := by
    intro t ht ht0 z hz
    rw [norm_div, div_le_iff₀ (norm_pos_iff.2 ht0)]
    linarith [hR z hz]
  set h : ℂ → ℝ := fun z => turnVar (fun t => f t - z) a b - (A b z - A a z) with hh
  set c : ℝ := Complex.arg (f b) - Complex.arg (f a) with hc
  -- the values differ from `c` by full turns
  have hfull : ∀ z ∈ P, ∃ n : ℤ, h z - c = n * (2 * π) := by
    intro z hz
    have hne : ∀ t ∈ Icc a b, f t - z ≠ 0 := fun t ht => sub_ne_zero.2 (hav z hz t ht)
    obtain ⟨θ, hθ⟩ := N7_4.exists_arg_lift (γ := fun t => f t - z) hab
      (hf.sub continuousOn_const) hne
    have hsplit : ∀ t ∈ Icc a b, 8 * R < ‖f t‖ → f t ≠ 0 →
        Complex.exp ((θ t : ℂ) * I) =
          Complex.exp (((Complex.arg (f t) + A t z : ℝ) : ℂ) * I) := by
      intro t ht hbig ht0
      have h1 := hθ.2 t ht
      have h2 : f t - z = f t * (1 - z / f t) := by field_simp
      have h3 : f t - z = ((‖f t‖ * ‖1 - z / f t‖ : ℝ) : ℂ) *
          Complex.exp (((Complex.arg (f t) + A t z : ℝ) : ℂ) * I) := by
        have e3 : (((Complex.arg (f t) + A t z : ℝ)) : ℂ) * I =
            (Complex.arg (f t) : ℂ) * I + (Complex.arg (1 - z / f t) : ℂ) * I := by
          simp only [hA]; push_cast; ring
        have e4 : ((‖f t‖ : ℂ) * Complex.exp ((Complex.arg (f t) : ℂ) * I)) *
            ((‖1 - z / f t‖ : ℂ) * Complex.exp ((Complex.arg (1 - z / f t) : ℂ) * I)) =
            f t * (1 - z / f t) := by
          rw [Complex.norm_mul_exp_arg_mul_I, Complex.norm_mul_exp_arg_mul_I]
        rw [e3, Complex.exp_add, ofReal_mul]
        refine h2.trans (e4.symm.trans ?_)
        ring
      have h4 : ‖f t - z‖ = ‖f t‖ * ‖1 - z / f t‖ := by rw [← norm_mul, ← h2]
      rw [h4] at h1
      have h5 : ((‖f t‖ * ‖1 - z / f t‖ : ℝ) : ℂ) ≠ 0 := by
        rw [← h4]; exact_mod_cast norm_ne_zero_iff.2 (hne t ht)
      exact mul_left_cancel₀ h5 (h1.symm.trans h3)
    have eb := hsplit b ⟨hab, le_rfl⟩ hb hfb
    have ea := hsplit a ⟨le_rfl, hab⟩ ha hfa
    have hex : Complex.exp (((h z - c : ℝ) : ℂ) * I) = 1 := by
      have e0 : h z - c = (θ b - (Complex.arg (f b) + A b z)) -
          (θ a - (Complex.arg (f a) + A a z)) := by
        rw [hh, hc]
        dsimp only
        rw [turnVar_eq hab hne hθ]
        ring
      have e1 : ∀ x y : ℝ, Complex.exp ((x : ℂ) * I) = Complex.exp ((y : ℂ) * I) →
          Complex.exp (((x - y : ℝ) : ℂ) * I) = 1 := by
        intro x y hxy
        push_cast
        rw [sub_mul, Complex.exp_sub, hxy, div_self (Complex.exp_ne_zero _)]
      rw [e0]
      push_cast
      rw [sub_mul, Complex.exp_sub]
      have eb' := e1 _ _ eb
      have ea' := e1 _ _ ea
      push_cast at eb' ea'
      rw [eb', ea', div_one]
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 hex
    refine ⟨n, ?_⟩
    have := congrArg Complex.im hn
    simpa using this
  have hcont : ContinuousOn h P := by
    set U : Set ℂ := (f '' Icc a b)ᶜ with hU
    have hUo : IsOpen U := (isCompact_Icc.image_of_continuousOn hf).isClosed.isOpen_compl
    have h1 : ContinuousOn (fun z => turnVar (fun t => f t - z) a b) P :=
      (continuousOn_turnVar hab hf hUo fun z hz t ht he => hz ⟨t, ht, he⟩).mono
        fun z hz ⟨t, ht, he⟩ => hav z hz t ht he
    have h2 : ∀ t, 8 * R < ‖f t‖ → f t ≠ 0 → ContinuousOn (A t) P := by
      intro t ht ht0 z hz
      have hsl : 1 - z / f t ∈ slitPlane := by
        refine Or.inl ?_
        have h3 := (Complex.re_le_norm (z / f t)).trans (hsmall t ht ht0 z hz)
        rw [Complex.sub_re, Complex.one_re]
        linarith
      have h4 : ContinuousAt (fun z : ℂ => 1 - z / f t) z :=
        continuousAt_const.sub (continuousAt_id.div_const _)
      exact (ContinuousAt.comp (g := Complex.arg) (f := fun y : ℂ => 1 - y / f t)
        (Complex.continuousAt_arg hsl) h4).continuousWithinAt
    exact h1.sub ((h2 b hb hfb).sub (h2 a ha hfa))
  have hconst : h w = h w' := by
    by_contra hne
    have key : ∀ x ∈ P, ∀ y ∈ P, h x < h y → False := by
      intro x hx y hy hlt
      obtain ⟨n, hn⟩ := hfull x hx
      obtain ⟨m, hm⟩ := hfull y hy
      have hπ := Real.pi_pos
      have hnm : n < m := by
        have : (n : ℝ) * (2 * π) < m * (2 * π) := by rw [← hn, ← hm]; linarith
        exact_mod_cast lt_of_mul_lt_mul_right this (by positivity)
      have hle : (n : ℝ) + 1 ≤ m := by exact_mod_cast hnm
      have hmid : c + n * (2 * π) + π ∈ Icc (h x) (h y) := by
        have := mul_le_mul_of_nonneg_right hle (show (0 : ℝ) ≤ 2 * π by positivity)
        constructor <;> nlinarith
      obtain ⟨z, hz, hze⟩ := hP.intermediate_value hx hy hcont hmid
      obtain ⟨j, hj⟩ := hfull z hz
      have : ((2 * j : ℤ) : ℝ) * π = ((2 * n + 1 : ℤ) : ℝ) * π := by
        push_cast
        linear_combination -hj + hze
      have h2 : (2 * j : ℤ) = 2 * n + 1 := by
        exact_mod_cast mul_right_cancel₀ hπ.ne' this
      omega
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact key w hw w' hw' hlt
    · exact key w' hw' w hw hlt
  have hbd : ∀ t, 8 * R < ‖f t‖ → f t ≠ 0 → ∀ z ∈ P, |A t z| ≤ 1 / 4 := fun t ht ht0 z hz =>
    abs_arg_one_sub_le (hsmall t ht ht0 z hz)
  have h1 := abs_le.1 (hbd a ha hfa w hw)
  have h2 := abs_le.1 (hbd b hb hfb w hw)
  have h3 := abs_le.1 (hbd a ha hfa w' hw')
  have h4 := abs_le.1 (hbd b hb hfb w' hw')
  simp only [hh] at hconst
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]

/-- Crossing a positively oriented image of a real segment changes the variation by a full
turn. -/
theorem turnVar_jump {f : ℝ → ℂ} {a p q b : ℝ} (hap : a ≤ p) (hpq : p ≤ q) (hqb : q ≤ b)
    (hf : ContinuousOn f (Icc a b)) {G : ℂ → ℂ} {K : ℂ → ℂ → ℝ} {c x1 x2 r : ℝ} (hr : 0 < r)
    (hK : PairLift (ball (c : ℂ) r) G K) (hG : ContinuousAt G c) (hx1 : x1 ∈ Ioo (c - r) c)
    (hx2 : x2 ∈ Ioo c (c + r)) {p' q' : ℝ} (hpq' : p' ≤ q') {ρ y : ℝ → ℝ}
    (hρ : ContinuousOn ρ (Icc p' q')) (hρp : ρ p' = p) (hρq : ρ q' = q)
    (hρm : MapsTo ρ (Icc p' q') (Icc p q)) (hy : ContinuousOn y (Icc p' q')) (hyp : y p' = x1)
    (hyq : y q' = x2) (hym : ∀ u ∈ Icc p' q', (y u : ℂ) ∈ ball (c : ℂ) r)
    (hfy : ∀ u ∈ Icc p' q', f (ρ u) = G (y u)) (hout : ∀ t ∈ Icc a p ∪ Icc q b, f t ≠ G c) :
    Tendsto (fun η : ℝ => turnVar (fun t => f t - G (c + η * I)) a b
      - turnVar (fun t => f t - G (c - η * I)) a b) (𝓝[>] 0) (𝓝 (2 * π)) := by
  have hab : a ≤ b := hap.trans (hpq.trans hqb)
  have hIap : Icc a p ⊆ Icc a b := Icc_subset_Icc_right (hpq.trans hqb)
  have hIqb : Icc q b ⊆ Icc a b := Icc_subset_Icc_left (hap.trans hpq)
  have hIpq : Icc p q ⊆ Icc a b := Icc_subset_Icc hap hqb
  have hsurj : Icc p q ⊆ ρ '' Icc p' q' := by
    rw [← hρp, ← hρq]
    exact intermediate_value_Icc hpq' hρ
  have hx1b : (x1 : ℂ) ∈ ball (c : ℂ) r := by
    rw [← hyp]; exact hym p' ⟨le_rfl, hpq'⟩
  have hx2b : (x2 : ℂ) ∈ ball (c : ℂ) r := by
    rw [← hyq]; exact hym q' ⟨hpq', le_rfl⟩
  -- the two approach points
  have happ : ∀ s : ℝ, (s = 1 ∨ s = -1) →
      Tendsto (fun η : ℝ => (c : ℂ) + s * (η * I)) (𝓝[>] 0) (𝓝 (c : ℂ)) := by
    intro s _
    have : Continuous (fun η : ℝ => (c : ℂ) + s * (η * I)) := by fun_prop
    have h0 := this.tendsto 0
    simp only [ofReal_zero, zero_mul, mul_zero, add_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  set U1 : Set ℂ := (f '' Icc a p)ᶜ with hU1
  set U2 : Set ℂ := (f '' Icc q b)ᶜ with hU2
  have hU1o : IsOpen U1 := (isCompact_Icc.image_of_continuousOn (hf.mono hIap)).isClosed.isOpen_compl
  have hU2o : IsOpen U2 := (isCompact_Icc.image_of_continuousOn (hf.mono hIqb)).isClosed.isOpen_compl
  have hGU1 : G c ∈ U1 := fun ⟨t, ht, he⟩ => hout t (Or.inl ht) he
  have hGU2 : G c ∈ U2 := fun ⟨t, ht, he⟩ => hout t (Or.inr ht) he
  have hV1 := (continuousOn_turnVar hap (hf.mono hIap) hU1o
    fun w hw t ht he => hw ⟨t, ht, he⟩).continuousAt (hU1o.mem_nhds hGU1)
  have hV2 := (continuousOn_turnVar hqb (hf.mono hIqb) hU2o
    fun w hw t ht he => hw ⟨t, ht, he⟩).continuousAt (hU2o.mem_nhds hGU2)
  have hmid : ∀ s : ℝ, (s = 1 ∨ s = -1) → ∀ᶠ η : ℝ in 𝓝[>] 0,
      turnVar (fun t => f t - G ((c : ℂ) + s * (η * I))) a b =
        turnVar (fun t => f t - G ((c : ℂ) + s * (η * I))) a p
        + ((K ((c : ℂ) + s * (η * I)) x2 - K ((c : ℂ) + s * (η * I)) x1)
          + (Complex.arg ((x2 : ℂ) - ((c : ℂ) + s * (η * I)))
            - Complex.arg ((x1 : ℂ) - ((c : ℂ) + s * (η * I)))))
        + turnVar (fun t => f t - G ((c : ℂ) + s * (η * I))) q b := by
    intro s hs
    have hGw : Tendsto (fun η : ℝ => G ((c : ℂ) + s * (η * I))) (𝓝[>] 0) (𝓝 (G c)) :=
      hG.tendsto.comp (happ s hs)
    filter_upwards [hGw.eventually (hU1o.mem_nhds hGU1), hGw.eventually (hU2o.mem_nhds hGU2),
      (happ s hs).eventually (ball_mem_nhds (c : ℂ) hr), self_mem_nhdsWithin] with η h1 h2 hb hη
    set w : ℂ := (c : ℂ) + s * (η * I) with hw
    have hη0 : (0 : ℝ) < η := hη
    have hsne : s * η ≠ 0 := by
      rcases hs with rfl | rfl
      · simpa using hη0.ne'
      · simpa using hη0.ne'
    have hsub : ∀ x : ℝ, ((x : ℂ) - w).im ≠ 0 := by
      intro x
      have : ((x : ℂ) - w).im = -(s * η) := by simp [hw]
      rw [this]
      exact neg_ne_zero.2 hsne
    have hwx : ∀ x : ℝ, w ≠ x := fun x he => hsub x (by rw [he, sub_self, zero_im])
    have hKa : ∀ u ∈ Icc p' q', ArgOf (K w (y u)) ((G (y u) - G w) / ((y u : ℂ) - w)) :=
      fun u hu => (hK.2 w hb _ (hym u hu) (hwx _)).1
    have hne : ∀ t ∈ Icc a b, f t - G w ≠ 0 := by
      intro t ht
      refine sub_ne_zero.2 fun he => ?_
      rcases le_total t p with htp | htp
      · exact h1 ⟨t, ⟨ht.1, htp⟩, he⟩
      rcases le_total q t with htq | htq
      · exact h2 ⟨t, ⟨htq, ht.2⟩, he⟩
      obtain ⟨u, hu, rfl⟩ := hsurj ⟨htp, htq⟩
      rw [hfy u hu] at he
      exact (hKa u hu).1 (by rw [he, sub_self, zero_div])
    have hfc : ContinuousOn (fun t => f t - G w) (Icc a b) := hf.sub continuousOn_const
    have hsplit1 := turnVar_add hap (hpq.trans hqb) hfc hne
    have hsplit2 := turnVar_add hpq hqb (hfc.mono (Icc_subset_Icc_left hap))
      (fun t ht => hne t (Icc_subset_Icc_left hap ht))
    obtain ⟨θ, hθ⟩ := N7_4.exists_arg_lift (γ := fun t => f t - G w) hpq (hfc.mono hIpq)
      (fun t ht => hne t (hIpq ht))
    set L1 : ℝ → ℝ := fun u => θ (ρ u) with hL1
    set L2 : ℝ → ℝ := fun u => K w (y u) + Complex.arg ((y u : ℂ) - w) with hL2
    set g : ℝ → ℂ := fun u => G (y u) - G w with hg
    have hgne : ∀ u ∈ Icc p' q', g u ≠ 0 := by
      intro u hu he
      exact (hKa u hu).1 (by rw [show G (y u) - G w = 0 from he, zero_div])
    have l1 : N7_4.IsArgLift g p' q' L1 := by
      refine ⟨hθ.1.comp hρ hρm, fun u hu => ?_⟩
      have := hθ.2 (ρ u) (hρm hu)
      simp only [hfy u hu] at this
      exact this
    have hyc : ContinuousOn (fun u => (y u : ℂ)) (Icc p' q') :=
      Complex.continuous_ofReal.comp_continuousOn hy
    have l2 : N7_4.IsArgLift g p' q' L2 := by
      refine ⟨?_, fun u hu => ?_⟩
      · refine ContinuousOn.add ?_ ?_
        · exact hK.1.comp (continuousOn_const.prodMk hyc) fun u hu =>
            ⟨hb, hym u hu, hwx _⟩
        · intro u hu
          exact ContinuousAt.comp_continuousWithinAt (g := Complex.arg)
            (Complex.continuousAt_arg (Or.inr (hsub _))) ((hyc u hu).sub continuousWithinAt_const)
      · have hA := (hKa u hu).2
        set z := (y u : ℂ) - w with hz
        have hz0 : z ≠ 0 := fun h0 => hsub (y u) (by rw [← hz, h0, zero_im])
        set v := (G (y u) - G w) / z with hv
        have hgv : g u = v * z := by rw [hv, div_mul_cancel₀ _ hz0]
        have hn : ‖g u‖ = ‖v‖ * ‖z‖ := by rw [hgv, norm_mul]
        rw [hn, hgv]
        conv_lhs => rw [hA, ← Complex.norm_mul_exp_arg_mul_I z]
        unfold cis
        simp only [hL2, ← hz]
        push_cast
        rw [add_mul, Complex.exp_add]
        ring
    have heq := N7_4.isArgLift_diff_const hpq' hgne l1 l2
    have hmidv : turnVar (fun t => f t - G w) p q =
        (K w x2 - K w x1) + (Complex.arg ((x2 : ℂ) - w) - Complex.arg ((x1 : ℂ) - w)) := by
      rw [turnVar_eq hpq (fun t ht => hne t (hIpq ht)) hθ]
      simp only [hL1, hL2, hρp, hρq, hyp, hyq] at heq
      rw [heq]
      ring
    rw [hsplit1, hsplit2, hmidv]
    ring
  -- limits of the middle terms
  have hKlim : ∀ s : ℝ, (s = 1 ∨ s = -1) → ∀ x : ℝ, (x : ℂ) ∈ ball (c : ℂ) r → x ≠ c →
      Tendsto (fun η : ℝ => K ((c : ℂ) + s * (η * I)) x) (𝓝[>] 0) (𝓝 (K c x)) := by
    intro s hs x hx hxc
    set S : Set (ℂ × ℂ) := {z | z.1 ∈ ball (c : ℂ) r ∧ z.2 ∈ ball (c : ℂ) r ∧ z.1 ≠ z.2}
    have hcx : ((c : ℂ), (x : ℂ)) ∈ S :=
      ⟨mem_ball_self hr, hx, fun h => hxc (Complex.ofReal_injective h).symm⟩
    have h1 : Tendsto (fun η : ℝ => ((c : ℂ) + s * (η * I), (x : ℂ))) (𝓝[>] 0)
        (𝓝[S] ((c : ℂ), (x : ℂ))) := by
      refine tendsto_nhdsWithin_iff.2 ⟨(happ s hs).prodMk_nhds tendsto_const_nhds, ?_⟩
      filter_upwards [(happ s hs).eventually (ball_mem_nhds (c : ℂ) hr),
        (happ s hs).eventually (isOpen_ne.mem_nhds
          (show (c : ℂ) ≠ (x : ℂ) from fun h => hxc (by exact_mod_cast h.symm)))] with η h2 h3
      exact ⟨h2, hx, h3⟩
    exact Filter.Tendsto.comp (hK.1 _ hcx) h1
  have hx2c : x2 ≠ c := hx2.1.ne'
  have hx1c : x1 ≠ c := hx1.2.ne
  have harg2 : ∀ s : ℝ, (s = 1 ∨ s = -1) →
      Tendsto (fun η : ℝ => Complex.arg ((x2 : ℂ) - ((c : ℂ) + s * (η * I)))) (𝓝[>] 0) (𝓝 0) := by
    intro s hs
    have h1 : Tendsto (fun η : ℝ => (x2 : ℂ) - ((c : ℂ) + s * (η * I))) (𝓝[>] 0)
        (𝓝 ((x2 - c : ℝ) : ℂ)) := by
      rw [ofReal_sub]
      exact tendsto_const_nhds.sub (happ s hs)
    have hpos : 0 < x2 - c := sub_pos.2 hx2.1
    have h2 := (Complex.continuousAt_arg (x := ((x2 - c : ℝ) : ℂ))
      (Or.inl (by rwa [ofReal_re]))).tendsto.comp h1
    rwa [Complex.arg_ofReal_of_nonneg hpos.le] at h2
  have hneg : x1 - c < 0 := sub_neg.2 hx1.2
  have h1 : ∀ s : ℝ, (s = 1 ∨ s = -1) →
      Tendsto (fun η : ℝ => (x1 : ℂ) - ((c : ℂ) + s * (η * I))) (𝓝[>] 0)
        (𝓝 ((x1 - c : ℝ) : ℂ)) := by
    intro s hs
    rw [ofReal_sub]
    exact tendsto_const_nhds.sub (happ s hs)
  have harg1u : Tendsto (fun η : ℝ => Complex.arg ((x1 : ℂ) - ((c : ℂ) + (1 : ℝ) * (η * I))))
      (𝓝[>] 0) (𝓝 (-π)) := by
    refine (tendsto_arg_nhdsWithin_im_neg_of_re_neg_of_im_zero
      (z := ((x1 - c : ℝ) : ℂ)) (by rwa [ofReal_re]) (ofReal_im _)).comp
      (tendsto_nhdsWithin_iff.2 ⟨h1 1 (Or.inl rfl), ?_⟩)
    filter_upwards [self_mem_nhdsWithin] with η (hη : (0 : ℝ) < η)
    simpa using hη
  have harg1l : Tendsto (fun η : ℝ => Complex.arg ((x1 : ℂ) - ((c : ℂ) + (-1 : ℝ) * (η * I))))
      (𝓝[>] 0) (𝓝 π) := by
    refine (tendsto_arg_nhdsWithin_im_nonneg_of_re_neg_of_im_zero
      (z := ((x1 - c : ℝ) : ℂ)) (by rwa [ofReal_re]) (ofReal_im _)).comp
      (tendsto_nhdsWithin_iff.2 ⟨h1 (-1) (Or.inr rfl), ?_⟩)
    filter_upwards [self_mem_nhdsWithin] with η (hη : (0 : ℝ) < η)
    show 0 ≤ ((x1 : ℂ) - ((c : ℂ) + (-1 : ℝ) * (η * I))).im
    simpa using hη.le
  have hout1 : ∀ s : ℝ, (s = 1 ∨ s = -1) →
      Tendsto (fun η : ℝ => turnVar (fun t => f t - G ((c : ℂ) + s * (η * I))) a p) (𝓝[>] 0)
        (𝓝 (turnVar (fun t => f t - G c) a p)) := fun s hs =>
    hV1.tendsto.comp (hG.tendsto.comp (happ s hs))
  have hout2 : ∀ s : ℝ, (s = 1 ∨ s = -1) →
      Tendsto (fun η : ℝ => turnVar (fun t => f t - G ((c : ℂ) + s * (η * I))) q b) (𝓝[>] 0)
        (𝓝 (turnVar (fun t => f t - G c) q b)) := fun s hs =>
    hV2.tendsto.comp (hG.tendsto.comp (happ s hs))
  have hp1 : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1 := Or.inl rfl
  have hm1 : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1 := Or.inr rfl
  have hU := ((hout1 1 hp1).add (((hKlim 1 hp1 x2 hx2b hx2c).sub (hKlim 1 hp1 x1 hx1b hx1c)).add
    ((harg2 1 hp1).sub harg1u))).add (hout2 1 hp1)
  have hL := ((hout1 (-1) hm1).add (((hKlim (-1) hm1 x2 hx2b hx2c).sub
    (hKlim (-1) hm1 x1 hx1b hx1c)).add ((harg2 (-1) hm1).sub harg1l))).add (hout2 (-1) hm1)
  have hsub := (hU.congr' ((hmid 1 hp1).mono fun η h => h.symm)).sub
    (hL.congr' ((hmid (-1) hm1).mono fun η h => h.symm))
  have hu : ∀ η : ℝ, (c : ℂ) + ((1 : ℝ) : ℂ) * (η * I) = c + η * I := fun η => by simp
  have hl : ∀ η : ℝ, (c : ℂ) + ((-1 : ℝ) : ℂ) * (η * I) = c - η * I := fun η => by
    push_cast; ring
  simp only [hu, hl] at hsub
  convert hsub using 2
  ring

/-- The curve together with its lower vertical ray, as one path. -/
def rayPath (α : ℝ≥0 → ℂ) (τ : ℝ) : ℂ := if 0 ≤ τ then α τ.toNNReal else τ * I

theorem continuous_rayPath {α : ℝ≥0 → ℂ} (hα : Continuous α) (h0 : α 0 = 0) :
    Continuous (rayPath α) := by
  refine Continuous.if_le (hα.comp continuous_real_toNNReal) (by fun_prop) continuous_const
    continuous_id fun x hx => ?_
  rw [← hx]; simp [h0]

theorem rayPath_of_nonpos {α : ℝ≥0 → ℂ} (h0 : α 0 = 0) {τ : ℝ} (hτ : τ ≤ 0) :
    rayPath α τ = τ * I := by
  unfold rayPath
  split_ifs with h
  · have : τ = 0 := le_antisymm hτ h
    simp [this, h0]
  · rfl

theorem rayPath_mem {α : ℝ≥0 → ℂ} (h0 : α 0 = 0) (τ : ℝ) : rayPath α τ ∈ seedRayClosure α := by
  rcases le_total τ 0 with h | h
  · rw [rayPath_of_nonpos h0 h]
    exact Or.inr ⟨by simp [h0], by simpa [h0] using h⟩
  · unfold rayPath
    rw [if_pos h]
    exact Or.inl (mem_range_self _)

theorem rayPath_eq_of_mem {α : ℝ≥0 → ℂ} (h0 : α 0 = 0) {w : ℂ} (hw : w ∈ seedRayClosure α) :
    ∃ τ, rayPath α τ = w := by
  rcases hw with ⟨t, rfl⟩ | ⟨h1, h2⟩
  · exact ⟨t, by simp [rayPath]⟩
  · rw [h0] at h1 h2
    refine ⟨w.im, ?_⟩
    rw [rayPath_of_nonpos h0 (by simpa using h2)]
    exact Complex.ext (by simpa using h1.symm) (by simp)

/-- At an interior point of the curve, read in a positively oriented chart, the upper half is
on the left side and the lower half on the right side. -/
theorem side_of_chart {α : ℝ≥0 → ℂ} (hα : IsProperCurve α) (h0 : α 0 = 0)
    {G : ℂ → ℂ} {K : ℂ → ℂ → ℝ} {c x1 x2 r : ℝ} (hr : 0 < r)
    (hK : PairLift (ball (c : ℂ) r) G K) (hG : ContinuousOn G (ball (c : ℂ) r))
    (hx1 : x1 ∈ Ioo (c - r) c) (hx2 : x2 ∈ Ioo c (c + r)) {p q τ1 : ℝ} (hp : 0 < p)
    (hτ : τ1 ∈ Ioo p q) {p' q' : ℝ} (hpq' : p' ≤ q') {ρ y : ℝ → ℝ}
    (hρ : ContinuousOn ρ (Icc p' q')) (hρp : ρ p' = p) (hρq : ρ q' = q)
    (hρm : MapsTo ρ (Icc p' q') (Icc p q)) (hy : ContinuousOn y (Icc p' q')) (hyp : y p' = x1)
    (hyq : y q' = x2) (hym : ∀ u ∈ Icc p' q', (y u : ℂ) ∈ ball (c : ℂ) r)
    (hfy : ∀ u ∈ Icc p' q', α (ρ u).toNNReal = G (y u)) (hGc : G c = α τ1.toNNReal)
    (him : 0 < (G c).im) :
    ∀ᶠ η : ℝ in 𝓝[>] 0, G (c + η * I) ∈ leftSide α ∧ G (c - η * I) ∈ rightSide α := by
  have hpq : p ≤ q := (hτ.1.trans hτ.2).le
  have hτ0 : 0 < τ1 := hp.trans hτ.1
  set Γ : ℝ → ℂ := rayPath α with hΓ
  have hΓc : Continuous Γ := continuous_rayPath hα.1 h0
  have hΓpos : ∀ t : ℝ, 0 ≤ t → Γ t = α t.toNNReal := fun t ht => if_pos ht
  have hα0i : (α 0).im = 0 := by rw [h0]; rfl
  have hcb : (c : ℂ) ∈ ball (c : ℂ) r := mem_ball_self hr
  have hGca : ContinuousAt G c := hG.continuousAt (isOpen_ball.mem_nhds hcb)
  -- the sides
  have hLo : IsOpen (leftSide α) := (isClosed_seedRayClosure hα).isOpen_compl.connectedComponentIn
  have hRo : IsOpen (rightSide α) := (isClosed_seedRayClosure hα).isOpen_compl.connectedComponentIn
  have hdis := disjoint_leftSide_rightSide hα hα0i
  have hcompl := compl_seedRayClosure_eq hα hα0i
  have hLc : leftSide α ⊆ (seedRayClosure α)ᶜ := connectedComponentIn_subset _ _
  have hRc : rightSide α ⊆ (seedRayClosure α)ᶜ := connectedComponentIn_subset _ _
  have hside : ∀ P : Set ℂ, IsPreconnected P → P ⊆ (seedRayClosure α)ᶜ →
      P ⊆ leftSide α ∨ P ⊆ rightSide α := fun P hP hPc =>
    hP.subset_or_subset hLo hRo hdis (hPc.trans hcompl.subset)
  -- ray points
  have hbelow : ∀ z : ℂ, z.im < 0 → z.re ≠ 0 → z ∉ seedRayClosure α := by
    rintro z h1 h2 (⟨t, ht⟩ | ⟨h3, -⟩)
    · have := hα.2.2.1 t
      rw [ht] at this
      linarith
    · exact h2 (by rw [h3, h0, zero_re])
  have hraypre : ∀ s : ℝ, (s = 1 ∨ s = -1) →
      IsPreconnected ((fun η : ℝ => ((s * η : ℝ) : ℂ) - I) '' Ioc 0 1) := fun s _ =>
    isPreconnected_Ioc.image _ (by fun_prop : Continuous _).continuousOn
  have hrayc : ∀ s : ℝ, (s = 1 ∨ s = -1) →
      (fun η : ℝ => ((s * η : ℝ) : ℂ) - I) '' Ioc 0 1 ⊆ (seedRayClosure α)ᶜ := by
    rintro s hs _ ⟨η, hη, rfl⟩
    refine hbelow _ (by simp) ?_
    rcases hs with rfl | rfl <;> simpa using hη.1.ne'
  have hlray : (fun η : ℝ => (((-1) * η : ℝ) : ℂ) - I) '' Ioc 0 1 ⊆ leftSide α := by
    refine (hraypre (-1) (Or.inr rfl)).subset_connectedComponentIn ⟨1, ⟨one_pos, le_rfl⟩, ?_⟩
      (hrayc (-1) (Or.inr rfl))
    rw [h0]; push_cast; ring
  have hrray : (fun η : ℝ => ((1 * η : ℝ) : ℂ) - I) '' Ioc 0 1 ⊆ rightSide α := by
    refine (hraypre 1 (Or.inl rfl)).subset_connectedComponentIn ⟨1, ⟨one_pos, le_rfl⟩, ?_⟩
      (hrayc 1 (Or.inl rfl))
    rw [h0]; push_cast; ring
  -- the two points near the interior point avoid the closed curve
  have hGcS : G c ∉ α '' (Iic p.toNNReal ∪ Ici q.toNNReal) := by
    rintro ⟨t, ht, he⟩
    have ht1 : t = τ1.toNNReal := hα.2.1 (he.trans hGc)
    rcases ht with ht | ht
    · rw [ht1] at ht
      exact absurd ht (not_le.2 ((Real.toNNReal_lt_toNNReal_iff hτ0).2 hτ.1))
    · rw [ht1] at ht
      exact absurd ht (not_le.2 ((Real.toNNReal_lt_toNNReal_iff (hτ0.trans hτ.2)).2 hτ.2))
  have hclosed : IsClosed (α '' (Iic p.toNNReal ∪ Ici q.toNNReal)) := by
    have hpm : IsProperMap α := by
      refine isProperMap_iff_tendsto_cocompact.2 ⟨hα.1, ?_⟩
      rw [cocompact_eq_atTop, ← Metric.cobounded_eq_cocompact, ← comap_norm_atTop]
      exact tendsto_comap_iff.2 hα.2.2.2
    exact hpm.isClosedMap _ (isClosed_Iic.union isClosed_Ici)
  have hsurj : Icc p q ⊆ ρ '' Icc p' q' := by
    rw [← hρp, ← hρq]
    exact intermediate_value_Icc hpq' hρ
  have havoid : ∀ w : ℂ → ℂ, (∀ z ∈ ball (c : ℂ) r, w z = G z) → ∀ᶠ z in 𝓝 (c : ℂ),
      z.im ≠ 0 → G z ∉ seedRayClosure α := by
    intro _ _
    filter_upwards [isOpen_ball.mem_nhds hcb,
      hGca.eventually (hclosed.isOpen_compl.mem_nhds hGcS),
      hGca.eventually ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds him)]
      with z hz h1 h2
    rintro hzim (⟨t, ht⟩ | ⟨-, h3⟩)
    · have htm : p.toNNReal < t ∧ t < q.toNNReal :=
        ⟨lt_of_not_ge fun h => h1 ⟨t, Or.inl h, ht⟩, lt_of_not_ge fun h => h1 ⟨t, Or.inr h, ht⟩⟩
      have htI : (t : ℝ) ∈ Icc p q :=
        ⟨(Real.toNNReal_lt_iff_lt_coe hp.le).1 htm.1 |>.le,
          (Real.lt_toNNReal_iff_coe_lt.1 htm.2).le⟩
      obtain ⟨u, hu, hue⟩ := hsurj htI
      have h4 := hfy u hu
      rw [hue, Real.toNNReal_coe, ht] at h4
      have hzy : (y u : ℂ) ≠ z := fun h => hzim (by rw [← h, ofReal_im])
      exact (hK.2 z hz _ (hym u hu) hzy.symm).1.1 (by rw [← h4, sub_self, zero_div])
    · rw [h0, zero_im] at h3
      exact absurd h2 (not_lt.2 h3)
  obtain ⟨δ, hδ, hδP⟩ := Metric.eventually_nhds_iff.1 (havoid G fun _ _ => rfl)
  set η0 : ℝ := min δ r / 2 with hη0
  have hη00 : 0 < η0 := by have := lt_min hδ hr; positivity
  have hη0δ : η0 < δ := (half_lt_self (lt_min hδ hr)).trans_le (min_le_left _ _)
  have hη0r : η0 < r := (half_lt_self (lt_min hδ hr)).trans_le (min_le_right _ _)
  have hnorm : ∀ s η : ℝ, (s = 1 ∨ s = -1) → 0 < η →
      dist ((c : ℂ) + s * (η * I)) c = η := by
    intro s η hs hη
    rw [dist_eq_norm, add_sub_cancel_left, norm_mul, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hη.le]
    rcases hs with rfl | rfl <;> simp
  have himne : ∀ s η : ℝ, (s = 1 ∨ s = -1) → 0 < η → ((c : ℂ) + s * (η * I)).im ≠ 0 := by
    intro s η hs hη
    rcases hs with rfl | rfl <;> simpa using hη.ne'
  set S : ℝ → Set ℂ := fun s => (fun η : ℝ => G ((c : ℂ) + s * (η * I))) '' Ioc 0 η0 with hSdef
  have hmemb : ∀ s : ℝ, (s = 1 ∨ s = -1) → ∀ η ∈ Ioc 0 η0,
      (c : ℂ) + s * (η * I) ∈ ball (c : ℂ) r := fun s hs η hη => by
    rw [mem_ball, hnorm s η hs hη.1]; exact hη.2.trans_lt hη0r
  have hSpre : ∀ s : ℝ, (s = 1 ∨ s = -1) → IsPreconnected (S s) := by
    intro s hs
    refine isPreconnected_Ioc.image _ (hG.comp (by fun_prop : Continuous _).continuousOn ?_)
    exact fun η hη => hmemb s hs η hη
  have hSc : ∀ s : ℝ, (s = 1 ∨ s = -1) → S s ⊆ (seedRayClosure α)ᶜ := by
    rintro s hs _ ⟨η, hη, rfl⟩
    refine hδP ?_ (himne s η hs hη.1)
    rw [hnorm s η hs hη.1]
    exact hη.2.trans_lt hη0δ
  have hSbd : ∀ s : ℝ, (s = 1 ∨ s = -1) → ∃ R, ∀ w ∈ S s, ‖w‖ ≤ R := by
    intro s hs
    have hcl : closedBall (c : ℂ) η0 ⊆ ball (c : ℂ) r := closedBall_subset_ball hη0r
    obtain ⟨R, hR⟩ := (isCompact_closedBall (c : ℂ) η0).exists_bound_of_continuousOn (hG.mono hcl)
    refine ⟨R, ?_⟩
    rintro _ ⟨η, hη, rfl⟩
    refine hR _ ?_
    rw [mem_closedBall, hnorm s η hs hη.1]; exact hη.2
  -- far truncations
  have hfar : ∀ R : ℝ, ∃ M T : ℝ, 3 / 2 ≤ M ∧ q ≤ T ∧ 8 * R < ‖Γ (-M)‖ ∧ 8 * R < ‖Γ T‖ := by
    intro R
    refine ⟨max (3 / 2) (8 * R + 1), ?_⟩
    have h1 : Tendsto (fun T : ℝ => ‖α T.toNNReal‖) atTop atTop :=
      hα.2.2.2.comp tendsto_real_toNNReal_atTop
    obtain ⟨T, hT1, hT2⟩ := ((h1.eventually_gt_atTop (8 * R)).and
      (eventually_ge_atTop (max q 0))).exists
    refine ⟨T, le_max_left _ _, (le_max_left _ _).trans hT2, ?_, ?_⟩
    · have hM : (0 : ℝ) ≤ max (3 / 2) (8 * R + 1) := le_trans (by norm_num) (le_max_left _ _)
      rw [hΓ, rayPath_of_nonpos h0 (neg_nonpos.2 hM), norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real, norm_neg, Real.norm_of_nonneg hM]
      exact lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
    · rw [hΓpos T ((le_max_right _ _).trans hT2)]
      exact hT1
  have hclose : ∀ (P : Set ℂ), IsPreconnected P → P ⊆ (seedRayClosure α)ᶜ → ∀ R M T : ℝ,
      (∀ w ∈ P, ‖w‖ ≤ R) → 0 ≤ M → 0 ≤ T → 8 * R < ‖Γ (-M)‖ → 8 * R < ‖Γ T‖ → ∀ w ∈ P,
      ∀ w' ∈ P, |turnVar (fun t => Γ t - w) (-M) T - turnVar (fun t => Γ t - w') (-M) T| ≤ 1 := by
    intro P hP hPc R M T hR hM hT ha hb w hw w' hw'
    exact turnVar_close (by linarith) hΓc.continuousOn hP
      (fun z hz t _ he => hPc hz (he ▸ rayPath_mem h0 t)) hR ha hb hw hw'
  -- the two jumps
  have hjump : ∀ M T : ℝ, 3 / 2 ≤ M → q ≤ T →
      Tendsto (fun η : ℝ => turnVar (fun t => Γ t - G (c + η * I)) (-M) T
        - turnVar (fun t => Γ t - G (c - η * I)) (-M) T) (𝓝[>] 0) (𝓝 (2 * π)) := by
    intro M T hM hT
    refine turnVar_jump (by linarith) hpq hT hΓc.continuousOn hr hK hGca hx1 hx2 hpq' hρ hρp hρq
      hρm hy hyp hyq hym (fun u hu => ?_) (fun t ht he => ?_)
    · rw [hΓpos _ (hp.le.trans (hρm hu).1)]; exact hfy u hu
    · rcases le_total t 0 with ht0 | ht0
      · rw [hΓ, rayPath_of_nonpos h0 ht0] at he
        have : (G c).im = t := by rw [← he]; simp
        linarith
      · rw [hΓpos t ht0] at he
        refine hGcS ⟨t.toNNReal, ?_, he⟩
        rcases ht with ht | ht
        · exact Or.inl (Real.toNNReal_le_toNNReal ht.2)
        · exact Or.inr (Real.toNNReal_le_toNNReal ht.1)
  have hrayjump : ∀ M T : ℝ, 3 / 2 ≤ M → 0 ≤ T →
      Tendsto (fun η : ℝ => turnVar (fun t => Γ t - (((-1) * η : ℝ) - I)) (-M) T
        - turnVar (fun t => Γ t - ((1 * η : ℝ) - I)) (-M) T) (𝓝[>] 0) (𝓝 (2 * π)) := by
    intro M T hM hT
    have hI : PairLift (ball ((-1 : ℝ) : ℂ) 1) (fun w => I * w) (fun _ _ => π / 2) := by
      refine ⟨continuousOn_const, fun z _ w _ hzw => ⟨⟨?_, ?_⟩, rfl⟩⟩
      · rw [← mul_sub, mul_div_cancel_right₀ _ (sub_ne_zero.2 hzw.symm)]
        exact I_ne_zero
      · rw [← mul_sub, mul_div_cancel_right₀ _ (sub_ne_zero.2 hzw.symm)]
        unfold cis
        rw [Complex.norm_I, ofReal_one, one_mul]
        push_cast
        rw [Complex.exp_pi_div_two_mul_I]
    have h := turnVar_jump (f := Γ) (a := -M) (p := -(3 / 2)) (q := -(1 / 2)) (b := T)
      (G := fun w => I * w) (K := fun _ _ => π / 2) (c := -1) (x1 := -(3 / 2)) (x2 := -(1 / 2))
      (r := 1) (by linarith) (by norm_num) (by linarith) hΓc.continuousOn one_pos hI
      (by fun_prop : Continuous fun w : ℂ => I * w).continuousAt (by norm_num) (by norm_num)
      (p' := -(3 / 2)) (q' := -(1 / 2)) (by norm_num) (ρ := id) (y := id) continuousOn_id rfl rfl
      (mapsTo_id _) continuousOn_id rfl rfl (fun u hu => by
        rw [mem_ball, id_eq, Complex.dist_eq, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
          abs_lt]
        exact ⟨by linarith [hu.1], by linarith [hu.2]⟩)
      (fun u hu => by
        rw [id_eq, hΓ, rayPath_of_nonpos h0 (by linarith [hu.2]), mul_comm]) (fun t ht he => by
        have e : (I : ℂ) * ((-1 : ℝ) : ℂ) = -I := by push_cast; ring
        rw [e] at he
        rcases le_total t 0 with ht0 | ht0
        · rw [hΓ, rayPath_of_nonpos h0 ht0] at he
          have : t = -1 := by simpa using congrArg Complex.im he
          rcases ht with ht | ht
          · linarith [ht.2]
          · linarith [ht.1]
        · rw [hΓpos t ht0] at he
          have := hα.2.2.1 t.toNNReal
          rw [he] at this
          norm_num at this)
    refine h.congr fun η => ?_
    have e1 : I * (((-1 : ℝ) : ℂ) + η * I) = (((-1) * η : ℝ) : ℂ) - I := by
      push_cast
      linear_combination (η : ℂ) * I_sq
    have e2 : I * (((-1 : ℝ) : ℂ) - η * I) = ((1 * η : ℝ) : ℂ) - I := by
      push_cast
      linear_combination -(η : ℂ) * I_sq
    simp only [e1, e2]
  have hπ := Real.pi_gt_three
  have hev : ∀ {F : ℝ → ℝ}, Tendsto F (𝓝[>] 0) (𝓝 (2 * π)) →
      ∀ᶠ η in 𝓝[>] (0 : ℝ), 2 * π - 1 ≤ F η := fun hF =>
    hF.eventually (Ici_mem_nhds (by linarith))
  have hsmall : ∀ ε : ℝ, 0 < ε → ∀ᶠ η in 𝓝[>] (0 : ℝ), η ∈ Ioc 0 ε := fun ε hε =>
    Ioc_mem_nhdsGT hε
  set z : ℝ → ℂ := fun s => G ((c : ℂ) + s * (η0 * I)) with hzdef
  have hzS : ∀ s, z s ∈ S s := fun s => ⟨η0, ⟨hη00, le_rfl⟩, rfl⟩
  have hGS : ∀ s : ℝ, ∀ η ∈ Ioc 0 η0, G ((c : ℂ) + s * (η * I)) ∈ S s := fun s η hη =>
    ⟨η, hη, rfl⟩
  have hp1 : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1 := Or.inl rfl
  have hm1 : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1 := Or.inr rfl
  have hu : ∀ η : ℝ, (c : ℂ) + ((1 : ℝ) : ℂ) * (η * I) = c + η * I := fun η => by simp
  have hl : ∀ η : ℝ, (c : ℂ) + ((-1 : ℝ) : ℂ) * (η * I) = c - η * I := fun η => by
    push_cast; ring
  have hpath : ∀ T : Set ℂ, IsOpen T → IsPreconnected T → ∀ v w : ℂ, v ∈ T → w ∈ T →
      ∃ P : Set ℂ, P ⊆ T ∧ IsPreconnected P ∧ v ∈ P ∧ w ∈ P ∧ ∃ R, ∀ x ∈ P, ‖x‖ ≤ R := by
    intro T hTo hTc v w hv hw
    have hpc : IsPathConnected T := hTo.isConnected_iff_isPathConnected.1 ⟨⟨v, hv⟩, hTc⟩
    obtain ⟨γ, hγ⟩ := hpc.joinedIn v hv w hw
    obtain ⟨R, hR⟩ := (isCompact_range γ.continuous).isBounded.exists_norm_le
    exact ⟨range γ, range_subset_iff.2 hγ, isPreconnected_range γ.continuous,
      ⟨0, γ.source⟩, ⟨1, γ.target⟩, R, hR⟩
  have hUn : ∀ P Q : Set ℂ, (∃ R, ∀ x ∈ P, ‖x‖ ≤ R) → (∃ R, ∀ x ∈ Q, ‖x‖ ≤ R) →
      ∃ R, ∀ x ∈ P ∪ Q, ‖x‖ ≤ R := by
    rintro P Q ⟨R1, h1⟩ ⟨R2, h2⟩
    exact ⟨max R1 R2, fun x hx => hx.elim (fun h => (h1 x h).trans (le_max_left _ _))
      fun h => (h2 x h).trans (le_max_right _ _)⟩
  -- the two points are on different sides
  have hdiff : ∀ T : Set ℂ, IsOpen T → IsPreconnected T → T ⊆ (seedRayClosure α)ᶜ →
      S 1 ⊆ T → S (-1) ⊆ T → False := by
    intro T hTo hTc hTs h1 h2
    obtain ⟨P, hPT, hP, hv, hw, hPb⟩ := hpath T hTo hTc _ _ (h1 (hzS 1)) (h2 (hzS (-1)))
    set Q : Set ℂ := (S 1 ∪ P) ∪ S (-1) with hQ
    have hQp : IsPreconnected Q :=
      IsPreconnected.union (z (-1)) (Or.inr hw) (hzS (-1))
        (IsPreconnected.union (z 1) (hzS 1) hv (hSpre 1 hp1) hP) (hSpre (-1) hm1)
    have hQc : Q ⊆ (seedRayClosure α)ᶜ :=
      union_subset (union_subset (hSc 1 hp1) (hPT.trans hTs)) (hSc (-1) hm1)
    obtain ⟨R, hR⟩ := hUn _ _ (hUn _ _ (hSbd 1 hp1) hPb) (hSbd (-1) hm1)
    obtain ⟨M, T', hM, hT', ha, hb⟩ := hfar R
    have hT0 : 0 ≤ T' := le_trans (hp.le.trans hpq) hT'
    obtain ⟨η, hj, hη⟩ := ((hev (hjump M T' hM hT')).and (hsmall η0 hη00)).exists
    have h3 := hclose Q hQp hQc R M T' hR (by linarith) hT0 ha hb _
      (Or.inl (Or.inl (hGS 1 η hη))) _ (Or.inr (hGS (-1) η hη))
    simp only [hu, hl] at h3
    linarith [(abs_le.1 h3).2]
  have hleft : S 1 ⊆ leftSide α := by
    rcases hside _ (hSpre 1 hp1) (hSc 1 hp1) with h | h
    · exact h
    exfalso
    have hother : S (-1) ⊆ leftSide α := by
      rcases hside _ (hSpre (-1) hm1) (hSc (-1) hm1) with h' | h'
      · exact h'
      · exact (hdiff _ hRo isPreconnected_connectedComponentIn hRc h h').elim
    set l : ℂ := (((-1) * 1 : ℝ) : ℂ) - I with hldef
    set rr : ℂ := ((1 * 1 : ℝ) : ℂ) - I with hrdef
    have hlr : l ∈ (fun η : ℝ => (((-1) * η : ℝ) : ℂ) - I) '' Ioc 0 1 :=
      ⟨1, ⟨one_pos, le_rfl⟩, rfl⟩
    have hrr : rr ∈ (fun η : ℝ => ((1 * η : ℝ) : ℂ) - I) '' Ioc 0 1 :=
      ⟨1, ⟨one_pos, le_rfl⟩, rfl⟩
    obtain ⟨P, hPT, hP, hv, hw, hPb⟩ := hpath _ hRo isPreconnected_connectedComponentIn _ _
      (h (hzS 1)) (hrray hrr)
    obtain ⟨P', hPT', hP', hv', hw', hPb'⟩ := hpath _ hLo isPreconnected_connectedComponentIn _ _
      (hother (hzS (-1))) (hlray hlr)
    have hbd : ∀ s : ℝ, (s = 1 ∨ s = -1) →
        ∃ R, ∀ x ∈ (fun η : ℝ => ((s * η : ℝ) : ℂ) - I) '' Ioc 0 1, ‖x‖ ≤ R := by
      intro s hs
      refine ⟨2, ?_⟩
      rintro _ ⟨η, hη, rfl⟩
      refine (norm_sub_le _ _).trans ?_
      rw [Complex.norm_real, Complex.norm_I, Real.norm_eq_abs]
      have : |s * η| ≤ 1 := by
        rw [abs_mul, show |s| = 1 by rcases hs with rfl | rfl <;> simp, one_mul,
          abs_of_pos hη.1]
        exact hη.2
      linarith
    set Qr : Set ℂ := (S 1 ∪ P) ∪ (fun η : ℝ => ((1 * η : ℝ) : ℂ) - I) '' Ioc 0 1 with hQr
    set Ql : Set ℂ := (S (-1) ∪ P') ∪ (fun η : ℝ => (((-1) * η : ℝ) : ℂ) - I) '' Ioc 0 1
      with hQl
    have hQrp : IsPreconnected Qr :=
      IsPreconnected.union rr (Or.inr hw) hrr
        (IsPreconnected.union (z 1) (hzS 1) hv (hSpre 1 hp1) hP) (hraypre 1 hp1)
    have hQlp : IsPreconnected Ql :=
      IsPreconnected.union l (Or.inr hw') hlr
        (IsPreconnected.union (z (-1)) (hzS (-1)) hv' (hSpre (-1) hm1) hP') (hraypre (-1) hm1)
    have hQrc : Qr ⊆ (seedRayClosure α)ᶜ :=
      union_subset (union_subset (hSc 1 hp1) (hPT.trans hRc)) (hrayc 1 hp1)
    have hQlc : Ql ⊆ (seedRayClosure α)ᶜ :=
      union_subset (union_subset (hSc (-1) hm1) (hPT'.trans hLc)) (hrayc (-1) hm1)
    obtain ⟨R, hR⟩ := hUn _ _ (hUn _ _ (hUn _ _ (hSbd 1 hp1) hPb) (hbd 1 hp1))
      (hUn _ _ (hUn _ _ (hSbd (-1) hm1) hPb') (hbd (-1) hm1))
    obtain ⟨M, T', hM, hT', ha, hb⟩ := hfar R
    have hT0 : 0 ≤ T' := le_trans (hp.le.trans hpq) hT'
    obtain ⟨η, ⟨⟨hj, hj'⟩, hη⟩, hη1⟩ := ((((hev (hjump M T' hM hT')).and
      (hev (hrayjump M T' hM hT0))).and (hsmall η0 hη00)).and (hsmall 1 one_pos)).exists
    have hRr : ∀ w ∈ Qr, ‖w‖ ≤ R := fun w hw => hR w (Or.inl hw)
    have hRl : ∀ w ∈ Ql, ‖w‖ ≤ R := fun w hw => hR w (Or.inr hw)
    have cr := hclose Qr hQrp hQrc R M T' hRr (by linarith) hT0 ha hb
    have cl := hclose Ql hQlp hQlc R M T' hRl (by linarith) hT0 ha hb
    have hr0 : rr ∈ Qr := Or.inr hrr
    have hl0 : l ∈ Ql := Or.inr hlr
    have c1 := cr _ (Or.inl (Or.inl (hGS 1 η hη))) _ hr0
    have c2 := cr _ (Or.inr ⟨η, hη1, rfl⟩) _ hr0
    have c3 := cl _ (Or.inl (Or.inl (hGS (-1) η hη))) _ hl0
    have c4 := cl _ (Or.inr ⟨η, hη1, rfl⟩) _ hl0
    simp only [hu, hl] at c1 c3
    linarith [(abs_le.1 c1).1, (abs_le.1 c1).2, (abs_le.1 c2).1, (abs_le.1 c2).2,
      (abs_le.1 c3).1, (abs_le.1 c3).2, (abs_le.1 c4).1, (abs_le.1 c4).2]
  have hright : S (-1) ⊆ rightSide α := by
    rcases hside _ (hSpre (-1) hm1) (hSc (-1) hm1) with h | h
    · exact (hdiff _ hLo isPreconnected_connectedComponentIn hLc hleft h).elim
    · exact h
  filter_upwards [hsmall η0 hη00] with η hη
  have h1 := hleft (hGS 1 η hη)
  have h2 := hright (hGS (-1) η hη)
  rw [hu] at h1
  rw [hl] at h2
  exact ⟨h1, h2⟩

end IGBlueprint.Lib.N27_3

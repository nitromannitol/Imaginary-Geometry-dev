import IGBlueprint.Lib.N11_1FinCycB

/-! # Node 11.1: the turning of the derivative between two regular boundary points -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open Filter Topology Set Function
open IGBlueprint.Lib.N11_1FinRail (IsArg isArg_arg isArg_exp int_const)

namespace IGBlueprint.Lib.N11_1FinCyc

variable {O : Set ℂ} {N N' : ℂ → ℂ} {w : ℂ} {γ γ' : ℝ → ℂ} {x y x' y' : ℝ}

/-- The transition is analytic at the end, with a positive derivative. -/
structure Reg (N N' : ℂ → ℂ) (γ : ℝ → ℂ) (x y : ℝ) : Prop where
  ex : ∃ (S : ℂ → ℂ) (σ : ℝ), AnalyticAt ℂ S x ∧ S x = y ∧ deriv S x = σ ∧ 0 < σ ∧
    ∀ᶠ t in 𝓝[<] (1 : ℝ), ∀ᶠ z in 𝓝 (γ t), N' z = S (N z)

theorem diag_lim (h : Duo O N N') (A : Acc O N N' w γ x y) {S : ℂ → ℂ} {σ : ℝ}
    (hS : AnalyticAt ℂ S x) (hSx : S x = y) (hσ : deriv S x = σ)
    (he : ∀ᶠ t in 𝓝[<] (1 : ℝ), ∀ᶠ z in 𝓝 (γ t), N' z = S (N z)) :
    Tendsto (Kb N N' γ γ x y x y) (𝓝[sq \ {(1, 1)}] (1, 1)) (𝓝 σ) := by
  have e1 := rd_cont h.op h.d A.cont A.mem A.lim
  obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1 hS.eventually_analyticAt
  have hSU : DifferentiableOn ℂ S U := fun z hz => (hU z hz).differentiableAt.differentiableWithinAt
  have h1 := slope_cont hUo hSU hxU
  rw [hσ] at h1
  have hn : Tendsto (rd N γ x) (𝓝[Icc 0 1] 1) (𝓝 x) := by
    have := e1 1 (by simp)
    rwa [ContinuousWithinAt, rd_one] at this
  have hf : Tendsto (Prod.fst : ℝ × ℝ → ℝ) (𝓝[sq \ {(1, 1)}] (1, 1)) (𝓝[Icc 0 1] 1) :=
    tendsto_nhdsWithin_iff.2 ⟨(continuous_fst.tendsto ((1 : ℝ), (1 : ℝ))).mono_left nhdsWithin_le_nhds,
      by filter_upwards [self_mem_nhdsWithin] with p hp using hp.1.1⟩
  have hs : Tendsto (Prod.snd : ℝ × ℝ → ℝ) (𝓝[sq \ {(1, 1)}] (1, 1)) (𝓝[Icc 0 1] 1) :=
    tendsto_nhdsWithin_iff.2 ⟨(continuous_snd.tendsto ((1 : ℝ), (1 : ℝ))).mono_left nhdsWithin_le_nhds,
      by filter_upwards [self_mem_nhdsWithin] with p hp using hp.1.2⟩
  have h2 : Tendsto (fun p : ℝ × ℝ => (rd N γ x p.1, rd N γ x p.2)) (𝓝[sq \ {(1, 1)}] (1, 1))
      (𝓝 ((x : ℂ), (x : ℂ))) := (hn.comp hf).prodMk_nhds (hn.comp hs)
  have he' : ∀ᶠ t in 𝓝[Icc 0 1] (1 : ℝ), t < 1 → (∀ᶠ z in 𝓝 (γ t), N' z = S (N z)) ∧ N (γ t) ∈ U := by
    have h3 := (he.and (A.lim.eventually (hUo.mem_nhds hxU)))
    rw [eventually_nhdsWithin_iff] at h3
    filter_upwards [nhdsWithin_le_nhds h3] with t ht hlt using ht hlt
  refine (h1.comp h2).congr' ?_
  filter_upwards [hf.eventually he', hs.eventually he', self_mem_nhdsWithin] with p hp1 hp2 hp
  have val : ∀ t : ℝ, t ∈ Icc (0 : ℝ) 1 → (t < 1 → (∀ᶠ z in 𝓝 (γ t), N' z = S (N z)) ∧ N (γ t) ∈ U) →
      rd N' γ y t = S (rd N γ x t) := fun t ht h3 => by
    rcases lt_or_eq_of_le ht.2 with h4 | rfl
    · rw [rd_lt h4, rd_lt h4]
      exact (h3 h4).1.self_of_nhds
    · rw [rd_one, rd_one, hSx]
  simp only [comp_apply]
  by_cases hq : ¬(p.1 < 1 ∧ p.2 < 1) ∨ γ p.1 ≠ γ p.2
  · have hne : rd N γ x p.1 ≠ rd N γ x p.2 := by
      by_cases h5 : p.1 < 1 ∧ p.2 < 1
      · rw [rd_lt h5.1, rd_lt h5.2]
        rcases hq with hq | hq
        · exact absurd h5 hq
        · exact fun e => hq (h.i (A.mem _ ⟨hp.1.1.1, h5.1⟩) (A.mem _ ⟨hp.1.2.1, h5.2⟩) e)
      · exact (A.sep h A hp.1 h5 fun e => absurd e hp.2).1
    rw [ite_eq_right hne, Kb_quot hq, val _ hp.1.1 hp1, val _ hp.1.2 hp2]
  · push Not at hq
    obtain ⟨⟨h5, h6⟩, h7⟩ := hq
    have h8 := hp1 h5
    have hz : γ p.1 ∈ O := A.mem _ ⟨hp.1.1.1, h5⟩
    rw [rd_lt h5, rd_lt h6, h7, ite_eq_left rfl, Kb, ite_eq_left ⟨h5, h6⟩, KO, ite_eq_left h7]
    have h9 : HasDerivAt N (deriv N (γ p.1)) (γ p.1) :=
      (h.d.differentiableAt (h.op.mem_nhds hz)).hasDerivAt
    have h10 : HasDerivAt S (deriv S (N (γ p.1))) (N (γ p.1)) :=
      (hU _ h8.2).differentiableAt.hasDerivAt
    have h11 : deriv N' (γ p.1) = deriv S (N (γ p.1)) * deriv N (γ p.1) :=
      ((h10.comp _ h9).congr_of_eventuallyEq h8.1).deriv
    rw [← h7]
    simp only
    rw [h11, mul_div_cancel_right₀ _ (h.dne hz)]

/-- The principal arguments of the secants from a regular point tend to the same value. -/
theorem side_lim (h : Duo O N N') (A : Acc O N N' w γ x y) {S : ℂ → ℂ} {σ : ℝ}
    (hσ0 : 0 < σ) (hS : AnalyticAt ℂ S x) (hSx : S x = y) (hσ : deriv S x = σ)
    (he : ∀ᶠ t in 𝓝[<] (1 : ℝ), ∀ᶠ z in 𝓝 (γ t), N' z = S (N z)) {l : ℝ}
    (hl : Tendsto (fun t => (rd N' γ y t - y).arg - (rd N γ x t - x).arg) (𝓝[<] 1) (𝓝 l)) : l = 0 := by
  have hp : Tendsto (fun t : ℝ => ((1 : ℝ), t)) (𝓝[<] 1) (𝓝[sq \ {(1, 1)}] (1, 1)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨((continuous_const.prodMk continuous_id).tendsto
      (1 : ℝ)).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
    refine ⟨⟨by simp, ht.1.le, ht.2.le⟩, fun e => ?_⟩
    have := congrArg Prod.snd e
    exact ht.2.ne this
  have h1 := (diag_lim h A hS hSx hσ he).comp hp
  have hmem : ∀ᶠ t in 𝓝[<] (1 : ℝ), t ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT zero_lt_one
  have harg : ∀ᶠ t in 𝓝[<] (1 : ℝ), IsArg ((rd N' γ y t - y).arg - (rd N γ x t - x).arg)
      (Kb N N' γ γ x y x y (1, t)) := by
    filter_upwards [hmem] with t ht
    rw [Kb_quot (Or.inl fun e => lt_irrefl _ e.1)]
    simp only
    rw [rd_one, rd_one, ← neg_sub (rd N' γ y t), ← neg_sub (rd N γ x t), neg_div_neg_eq]
    have h3 := A.rd_im h ⟨ht.1.le, ht.2.le⟩ ht.2
    exact isArg_div (sub_real_ne h3.2 y) (sub_real_ne h3.1 x)
  have hle : ∀ᶠ t in 𝓝[<] (1 : ℝ), |(rd N' γ y t - y).arg - (rd N γ x t - x).arg| ≤ Real.pi := by
    filter_upwards [hmem] with t ht
    have h3 := A.rd_im h ⟨ht.1.le, ht.2.le⟩ ht.2
    have e1 : 0 ≤ (rd N' γ y t - y).arg := Complex.arg_nonneg_iff.2 (by
      rw [Complex.sub_im, Complex.ofReal_im, sub_zero]
      exact h3.2.le)
    have e2 : 0 ≤ (rd N γ x t - x).arg := Complex.arg_nonneg_iff.2 (by
      rw [Complex.sub_im, Complex.ofReal_im, sub_zero]
      exact h3.1.le)
    have e3 := Complex.arg_le_pi (rd N' γ y t - y)
    have e4 := Complex.arg_le_pi (rd N γ x t - x)
    rw [abs_le]
    constructor <;> linarith
  have h2 : |l| ≤ Real.pi := le_of_tendsto hl.abs hle
  have h3 : Tendsto (fun t => (‖Kb N N' γ γ x y x y (1, t)‖ : ℂ) *
      Complex.exp (((rd N' γ y t - y).arg - (rd N γ x t - x).arg : ℝ) * Complex.I)) (𝓝[<] 1)
      (𝓝 ((‖(σ : ℂ)‖ : ℂ) * Complex.exp (l * Complex.I))) :=
    ((Complex.continuous_ofReal.tendsto _).comp h1.norm).mul
      ((Complex.continuous_exp.tendsto _).comp
        (((Complex.continuous_ofReal.tendsto _).comp hl).mul_const Complex.I))
  have h4 : (σ : ℂ) = (‖(σ : ℂ)‖ : ℂ) * Complex.exp (l * Complex.I) := by
    refine tendsto_nhds_unique (h1.congr' ?_) h3
    filter_upwards [harg] with t ht
    exact ht.2
  have h5 : IsArg l (σ : ℂ) := ⟨by exact_mod_cast hσ0.ne', h4⟩
  have h6 : IsArg 0 (σ : ℂ) := by
    refine ⟨by exact_mod_cast hσ0.ne', ?_⟩
    rw [Complex.norm_real, Real.norm_of_nonneg hσ0.le]
    simp
  obtain ⟨n, hn⟩ := h5.int h6
  rw [sub_zero] at hn
  have hpi := Real.pi_pos
  rw [hn, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at h2
  have h7 : |(n : ℝ)| < 1 := by
    by_contra hc
    push Not at hc
    nlinarith
  have h8 : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h7)
  rw [hn, h8]
  simp

/-- **The argument of the derivative at a regular end is the constant of the end.** -/
theorem diag_end (h : Duo O N N') (A : Acc O N N' w γ x y) (R : Reg N N' γ x y) {c : ℝ}
    (hc : Cst N N' w γ x y c) {a : ℂ → ℝ} (ha : ContinuousOn a O)
    (ha1 : ∀ z ∈ O, IsArg (a z) (deriv N' z / deriv N z)) :
    Tendsto (fun t => a (γ t)) (𝓝[<] 1) (𝓝 (c + a w - (deriv N' w / deriv N w).arg)) := by
  classical
  obtain ⟨S, σ, hS, hSx, hσ, hσ0, he⟩ := R.ex
  have hw := A.mem_w
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hs1 : ((1 : ℝ), (1 : ℝ)) ∈ sq := ⟨h11, h11⟩
  set Kd : ℝ × ℝ → ℂ := update (Kb N N' γ γ x y x y) (1, 1) σ with hKd
  have hKe : ∀ p : ℝ × ℝ, p ≠ (1, 1) → Kd p = Kb N N' γ γ x y x y p := fun p hp =>
    update_of_ne hp _ _
  have hK1 : Kd (1, 1) = σ := update_self _ _ _
  have hK : ContinuousOn Kd sq := fun p hp => by
    by_cases h1 : p = (1, 1)
    · rw [h1, ContinuousWithinAt, hK1]
      have h2 := diag_lim h A hS hSx hσ he
      have h3 : Tendsto Kd (𝓝[sq \ {(1, 1)}] (1, 1)) (𝓝 σ) := by
        refine h2.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with q hq
        exact (hKe q hq.2).symm
      have h4 : 𝓝[sq] ((1 : ℝ), (1 : ℝ)) ≤ 𝓝[sq \ {(1, 1)}] (1, 1) ⊔ pure (1, 1) := by
        rw [← nhdsWithin_singleton, ← nhdsWithin_union]
        exact nhdsWithin_mono _ fun q hq => (em (q = (1, 1))).elim Or.inr fun hn => Or.inl ⟨hq, hn⟩
      refine (h3.sup ?_).mono_left h4
      rw [tendsto_pure_left]
      intro s hs
      rw [hK1]
      exact mem_of_mem_nhds hs
    · refine (Kb_contAt h A A hp fun e => absurd e h1).congr_of_eventuallyEq ?_ (hKe p h1)
      filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds h1)] with q hq
      exact hKe q hq
  have hKn : ∀ p ∈ sq, Kd p ≠ 0 := fun p hp => by
    by_cases h1 : p = (1, 1)
    · rw [h1, hK1]
      exact_mod_cast hσ0.ne'
    · rw [hKe p h1]
      exact Kb_ne h A A hp fun e => absurd e h1
  have h00 : ((0 : ℝ), (0 : ℝ)) ≠ (1, 1) := fun e => by simp at e
  obtain ⟨L, hL, hL1, hL0⟩ := lift_sq hK hKn (l := (deriv N' w / deriv N w).arg) (by
    rw [hKe _ h00, Kb_zero A.base A.base]
    exact isArg_arg (div_ne_zero (h.dne' hw) (h.dne hw)))
  obtain ⟨b, hb, hb1, hb0, hbc⟩ := hc
  have hne0 : ∀ s : ℝ, (s, (0 : ℝ)) ≠ (1, 1) := fun s e => by simp at e
  have e1 := lift_eq (S := Icc (0 : ℝ) 1) isPreconnected_Icc (a := fun s => L (s, 0)) (b := b)
    (hL.comp (by fun_prop) fun s hs => slice_one hs) hb
    (fun s hs => by
      have := hL1 _ (slice_one hs)
      rwa [hKe _ (hne0 s), Kb_const A.base] at this) hb1 h11 h01
  simp only [hL0, hb0, sub_self, hbc] at e1
  -- the side of the square
  have hside : ContinuousOn (fun t => (rd N' γ y t - y).arg - (rd N γ x t - x).arg) (Ico 0 1) := by
    have key : ∀ {M : ℂ → ℂ} {b : ℝ}, ContinuousOn (rd M γ b) (Icc 0 1) →
        (∀ t ∈ Ico (0 : ℝ) 1, 0 < (rd M γ b t).im) →
        ContinuousOn (fun t => (rd M γ b t - b).arg) (Ico 0 1) := fun {M b} hc him t ht =>
      ContinuousAt.comp_continuousWithinAt (g := Complex.arg) (f := fun s => rd M γ b s - (b : ℂ))
        (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 (Or.inr (by
          rw [Complex.sub_im, Complex.ofReal_im, sub_zero]
          exact (him t ht).ne'))))
        (((hc t ⟨ht.1, ht.2.le⟩).mono Ico_subset_Icc_self).sub continuousWithinAt_const)
    exact (key (rd_cont h.op h.d' A.cont A.mem A.lim') fun t ht =>
      (A.rd_im h ⟨ht.1, ht.2.le⟩ ht.2).2).sub (key (rd_cont h.op h.d A.cont A.mem A.lim) fun t ht =>
        (A.rd_im h ⟨ht.1, ht.2.le⟩ ht.2).1)
  have h0 : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := by simp
  have e2 : ∀ t ∈ Ico (0 : ℝ) 1, L (1, t) = (rd N' γ y t - y).arg - (rd N γ x t - x).arg + c :=
    fun t ht => by
    have := lift_eq (S := Ico (0 : ℝ) 1) isPreconnected_Ico (a := fun t => L (1, t))
      (b := fun t => (rd N' γ y t - y).arg - (rd N γ x t - x).arg)
      (w := fun t => Kb N N' γ γ x y x y (1, t))
      (hL.comp (by fun_prop) fun s hs => ⟨h11, hs.1, hs.2.le⟩) hside
      (fun s hs => by
        have h3 := hL1 (1, s) ⟨h11, hs.1, hs.2.le⟩
        rwa [hKe _ fun e => hs.2.ne (congrArg Prod.snd e)] at h3) (fun s hs => by
          rw [Kb_quot (Or.inl fun e => lt_irrefl _ e.1)]
          simp only
          rw [rd_one, rd_one, ← neg_sub (rd N' γ y s), ← neg_sub (rd N γ x s), neg_div_neg_eq]
          have h3 := A.rd_im h ⟨hs.1, hs.2.le⟩ hs.2
          exact isArg_div (sub_real_ne h3.2 y) (sub_real_ne h3.1 x)) ht h0
    simp only [rd_lt zero_lt_one, A.base] at this
    rw [pr] at e1
    linarith
  have hLs : ∀ {f : ℝ → ℝ × ℝ}, Continuous f → f 1 = (1, 1) → (∀ t ∈ Ico (0 : ℝ) 1, f t ∈ sq) →
      Tendsto (fun t => L (f t)) (𝓝[<] 1) (𝓝 (L (1, 1))) := fun {f} hf h3 h4 => by
    refine (hL (1, 1) hs1).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · rw [← h3]
      exact (hf.tendsto 1).mono_left nhdsWithin_le_nhds
    · filter_upwards [Ico_mem_nhdsLT zero_lt_one] with t ht using h4 t ht
  have e3 : L (1, 1) = c := by
    have h3 := hLs (f := fun t => (1, t)) (by fun_prop) rfl fun t ht => ⟨h11, ht.1, ht.2.le⟩
    have h4 := side_lim h A hσ0 hS hSx hσ he (l := L (1, 1) - c) (by
      refine (h3.sub_const c).congr' ?_
      filter_upwards [Ico_mem_nhdsLT zero_lt_one] with t ht
      rw [e2 t ht]
      ring)
    linarith
  have h3 := hLs (f := fun t => (t, t)) (by fun_prop) rfl fun t ht => ⟨⟨ht.1, ht.2.le⟩, ht.1, ht.2.le⟩
  rw [e3] at h3
  have h4 := (h3.add_const (a w - (deriv N' w / deriv N w).arg))
  rw [← add_sub_assoc] at h4
  refine h4.congr' ?_
  filter_upwards [Ico_mem_nhdsLT zero_lt_one] with t ht
  have := lift_eq (S := Ico (0 : ℝ) 1) isPreconnected_Ico (a := fun t => L (t, t))
    (b := fun t => a (γ t)) (w := fun t => Kb N N' γ γ x y x y (t, t))
    (hL.comp (by fun_prop) fun s hs => ⟨⟨hs.1, hs.2.le⟩, hs.1, hs.2.le⟩)
    (ha.comp A.cont A.mem)
    (fun s hs => by
      have h5 := hL1 (s, s) ⟨⟨hs.1, hs.2.le⟩, hs.1, hs.2.le⟩
      rwa [hKe _ fun e => hs.2.ne (congrArg Prod.snd e)] at h5) (fun s hs => by
        rw [Kb, ite_eq_left ⟨hs.2, hs.2⟩, KO, ite_eq_left rfl]
        exact ha1 _ (A.mem s hs)) ht h0
  simp only [hL0, A.base] at this
  linarith

/-- **The turning between two regular boundary points.** -/
theorem wind (h : Duo O N N') (A : Acc O N N' w γ x y) (A' : Acc O N N' w γ' x' y')
    (R : Reg N N' γ x y) (R' : Reg N N' γ' x' y') (hx : x ≠ x') (hy : y ≠ y') {a : ℂ → ℝ}
    (ha : ContinuousOn a O) (ha1 : ∀ z ∈ O, IsArg (a z) (deriv N' z / deriv N z)) :
    ∃ α α' : ℝ, Tendsto (fun t => a (γ t)) (𝓝[<] 1) (𝓝 α) ∧
      Tendsto (fun t => a (γ' t)) (𝓝[<] 1) (𝓝 α') ∧
      α' - α = ((if y' < y then Real.pi else 0) - (if x' < x then Real.pi else 0)) -
        ((if y < y' then Real.pi else 0) - (if x < x' then Real.pi else 0)) := by
  obtain ⟨c, hc⟩ := exists_cst h A
  obtain ⟨c', hc'⟩ := exists_cst h A'
  refine ⟨_, _, diag_end h A R hc ha ha1, diag_end h A' R' hc' ha ha1, ?_⟩
  have e1 := cst_pair h A A' hx hy hc hc'
  rw [arg_real _ (sub_ne_zero.2 hy.symm), arg_real _ (sub_ne_zero.2 hx.symm),
    arg_real _ (sub_ne_zero.2 hy), arg_real _ (sub_ne_zero.2 hx)] at e1
  simp only [sub_neg] at e1
  linarith

end IGBlueprint.Lib.N11_1FinCyc

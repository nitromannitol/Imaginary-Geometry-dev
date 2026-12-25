import IGBlueprint.Lib.N76_5Side
import IGBlueprint.Lib.N76_5Locrem

/-! The glued map is a conformal map between the two sides of the pole. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Function
open scoped ENNReal Real

namespace IGBlueprint.Lib.N76_5Tail

open IGBlueprint IGBlueprint.Lib.CurveBorel IGBlueprint.N765
open IGBlueprint.Lib.N76_4Rigid (edge sgn pt_closure_half pole_closure_half value_pt)
attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric

variable {γ lam κ : ℝ} {D D' : BeadSequence} {A A' : Curve} {n₀ n₀' : ℕ} {σ : ℕ → ℕ}
  {x₀ yL yR : ℝ} {xs : Side → ℝ}

/-- A map which carries one holomorphic chart to another on an open set is holomorphic. -/
theorem conformal_at {Φ : Sph → Sph} {g g' : ℂ → ℂ} {V : Set ℂ} (hV : IsOpen V)
    (hVH : V ⊆ QuantumZipper.H) (hg : DifferentiableOn ℂ g QuantumZipper.H)
    (hg' : DifferentiableOn ℂ g' QuantumZipper.H) (hi : InjOn g QuantumZipper.H)
    (he : ∀ w ∈ V, Φ (pt (g w)) = pt (g' w)) {w : ℂ} (hw : w ∈ V) :
    DifferentiableAt ℂ (localCoord Φ) (g w) := by
  have hH : IsOpen QuantumZipper.H := isOpen_lt continuous_const Complex.continuous_im
  have hwH := hVH hw
  have hs : HasStrictDerivAt g (deriv g w) w := (hg.analyticAt (hH.mem_nhds hwH)).hasStrictDerivAt
  have hne : deriv g w ≠ 0 := QuantumZipper.CA.deriv_ne_zero_of_injOn hH hg hi hwH
  set r := hs.localInverse g (deriv g w) w hne with hr
  have hrd : HasStrictDerivAt r (deriv g w)⁻¹ (g w) := hs.to_localInverse hne
  have hrz : r (g w) = w := (hs.hasStrictFDerivAt_equiv hne).localInverse_apply_image
  have hright : ∀ᶠ y in 𝓝 (g w), g (r y) = y :=
    (hs.hasStrictFDerivAt_equiv hne).eventually_right_inverse
  have hin : ∀ᶠ y in 𝓝 (g w), r y ∈ V :=
    hrd.hasDerivAt.continuousAt.preimage_mem_nhds (hrz.symm ▸ hV.mem_nhds hw)
  have hev : localCoord Φ =ᶠ[𝓝 (g w)] g' ∘ r := by
    filter_upwards [hright, hin] with y h1 h2
    show value (Φ (pt y)) = g' (r y)
    conv_lhs => rw [← h1]
    rw [he _ h2, value_pt]
  refine (DifferentiableAt.comp (g w) ?_ hrd.hasDerivAt.differentiableAt).congr_of_eventuallyEq hev
  rw [hrz]
  exact (hg' w hwH).differentiableAt (hH.mem_nhds hwH)

namespace Side₀

variable (S : Side₀ γ D A n₀ x₀ xs)

theorem no_touch {τ : ℝ} (hτ : τ ∈ Ico 0 S.t₀) (e : A.run τ = A.run S.t₀) : False := by
  have hm : τ ∈ Ico (0:ℝ) 1 := ⟨hτ.1, hτ.2.trans S.t_mem.2⟩
  have mt : S.t₀ ∈ Ico (0:ℝ) 1 := ⟨S.t_mem.1.le, S.t_mem.2⟩
  have hq := (S.C.seam.2.2.2 τ hm S.t₀ mt).1 e
  have key := eqvGen_transport (D' := D) S.C S.M S.meet (g := fun z => z) continuous_id
    (fun z hz => by
      obtain ⟨k, hk | hk⟩ := hz
      · exact ⟨k, S.C.pos k, Or.inl hk.2⟩
      · exact ⟨k, S.C.pos k, Or.inr hk.2⟩) hq
  have h1 : clk γ D τ < x₀ := S.clk_t ▸ clk_mono S.C hm mt hτ.2
  exact absurd (key.1.1 h1) (not_lt.2 S.clk_t.ge)

/-- A boundary point of the half plane of the bead of the loop, inside the crosscut, is visited
strictly before the loop. -/
theorem inner_real {w : ℂ} (hw0 : w ≠ 0) (him : w.im = 0)
    (h1 : ‖w‖ < Real.exp (line xs (angle w))) :
    ∃ τ ∈ Ico 0 S.t₀, N76_4Rigid.disc (S.M.F n₀) (pt w) = A.run τ := by
  have hwr : w = (w.re : ℂ) := Complex.ext rfl (by simp [him])
  have hre : w.re ≠ 0 := fun c => hw0 (by rw [hwr, c, Complex.ofReal_zero])
  have mem : ∀ (s : Side) (y : ℝ), y < xs s → S.M.u n₀ s y ∈ Ico 0 S.t₀ := fun s y hy =>
    ⟨(u_mem01 S.M _ _ _).1.le,
      (S.M.umono n₀ s hy).trans_le (tmeet_eq S.C S.M S.meet s).le⟩
  have far : ∀ (s : Side), |w.re| < Real.exp (xs s) →
      w.re = edge s (Real.log |w.re|) → ∃ τ ∈ Ico 0 S.t₀, N76_4Rigid.disc (S.M.F n₀) (pt w) = A.run τ := by
    intro s hlt es
    refine ⟨_, mem s (Real.log |w.re|) ?_, ?_⟩
    · have := Real.log_lt_log (abs_pos.2 hre) hlt
      rwa [Real.log_exp] at this
    · rw [← S.M.edge]
      rw [← es, ← hwr]
  have hn : ‖w‖ = |w.re| := by
    conv_lhs => rw [hwr]
    rw [Complex.norm_real, Real.norm_eq_abs]
  rcases lt_or_gt_of_ne hre with hr | hr
  · have hang : angle w = π := by
      rw [angle, hn, abs_of_neg hr, div_neg, div_self hr.ne, Real.arccos_neg_one]
    have el : line xs π = xs .left := by
      unfold line; rw [div_self Real.pi_ne_zero]; ring
    rw [hang, el, hn] at h1
    refine far .left h1 ?_
    unfold N76_4Rigid.edge N76_4Rigid.sgn
    rw [if_pos rfl, abs_of_neg hr, Real.exp_log (neg_pos.2 hr), neg_neg]
  · have hang : angle w = 0 := by
      rw [angle, hn, abs_of_pos hr, div_self hr.ne', Real.arccos_one]
    have el : line xs 0 = xs .right := by simp [line]
    rw [hang, el, hn] at h1
    refine far .right h1 ?_
    unfold N76_4Rigid.edge N76_4Rigid.sgn
    rw [if_neg (by decide), abs_of_pos hr, Real.exp_log hr]

/-- A point of the closure of the side, read in the half plane of the bead of the loop, lies
outside the crosscut. -/
theorem outer_of_closure {w : ℂ} (hw0 : w ≠ 0) (him : 0 ≤ w.im)
    (hp : N76_4Rigid.disc (S.M.F n₀) (pt w) ∈ closure S.side) : Real.exp (line xs (angle w)) ≤ ‖w‖ := by
  by_contra hlt
  rw [not_le] at hlt
  set p := N76_4Rigid.disc (S.M.F n₀) (pt w) with hpdef
  have hb := S.closure_side hp
  have P := future_discs S.C S.M S.meet
  -- an open disc point of the side lies outside the crosscut
  have disc_side : p ∈ (D n₀).2.openDisk → 0 < w.im → p ∈ S.side → False := by
    rintro hO hi (⟨τ, hτ, e⟩ | h)
    · exact openDisk_sub S.M n₀ hO ⟨τ, ⟨(S.t_mem.1.trans hτ.1).le, hτ.2⟩, e⟩
    obtain ⟨m, hm, q, hq, e⟩ := mem_iUnion₂.1 h
    have hmO : p ∈ (D m).2.openDisk := famI_image S.M m ⟨q, hq, e⟩
    have hmn := openDisk_eq S.C S.M hmO hO
    subst m
    unfold famI at hq
    rw [if_pos rfl] at hq
    obtain ⟨v, hv, rfl⟩ := hq
    unfold famG at e
    rw [if_pos rfl] at e
    change N76_4Rigid.disc (S.M.F n₀) (stretchS xs (pt v)) =
      N76_4Rigid.disc (S.M.F n₀) (pt w) at e
    have hv' : pt (stretch xs v) ∈ half := pt_mem_half.2 (stretch_im_pos hv.1)
    have e' := pt_injective (S.M.inj n₀ hv' (pt_mem_half.2 hi) e)
    rw [← e', stretch, angle_smul (Real.exp_pos _), norm_mul,
      Complex.norm_of_nonneg (Real.exp_pos _).le] at hlt
    exact absurd hlt (not_lt.2 (le_mul_of_one_le_right (Real.exp_pos _).le hv.2.le))
  have loop_end : ∀ θ ∈ Icc 0 π, loopPt S.M n₀ xs θ = p → p ∉ A.trace → 0 < w.im → False := by
    intro θ hθ e ht hi
    have hθ' : θ ∈ Ioo 0 π := by
      refine ⟨lt_of_le_of_ne hθ.1 fun c => ht ?_, lt_of_le_of_ne hθ.2 fun c => ht ?_⟩
      · rw [← e, ← c, loopPt_zero S.C S.M S.meet]
        exact ⟨_, ⟨S.t_mem.1.le, S.t_mem.2.le⟩, rfl⟩
      · rw [← e, c, loopPt_pi]
        exact ⟨_, ⟨S.t_mem.1.le, S.t_mem.2.le⟩, rfl⟩
    obtain ⟨h1, h2, -⟩ := loop_in_disk (n₀ := n₀) (xs := xs) S.M hθ'
    rw [h2] at e
    have e' := S.M.inj n₀ h1 (pt_mem_half.2 hi) e
    rw [stretchS_pt] at e'
    have e'' := pt_injective e'
    rw [← e'', stretch, angle_smul (Real.exp_pos _), norm_mul,
      Complex.norm_of_nonneg (Real.exp_pos _).le, Complex.norm_exp_ofReal_mul_I, mul_one] at hlt
    exact lt_irrefl _ hlt
  rcases him.eq_or_lt with hi | hi
  swap
  · have hO : p ∈ (D n₀).2.openDisk := by
      rw [← S.M.image]
      exact mem_image_of_mem _ (pt_mem_half.2 hi)
    by_cases hl : p ∈ S.loop
    · obtain ⟨θ, hθ, e⟩ := hl
      exact loop_end θ hθ e (openDisk_sub S.M n₀ hO) hi
    · exact disc_side hO hi (S.body_eq ▸ ⟨hb, hl⟩)
  obtain ⟨τ, hτ, e⟩ := S.inner_real hw0 hi.symm hlt
  change p = A.run τ at e
  by_cases hl : p ∈ S.loop
  · obtain ⟨θ, hθ, e'⟩ := hl
    rcases hθ.1.eq_or_lt with c | c
    · rw [← c, loopPt_zero S.C S.M S.meet] at e'
      exact S.no_touch hτ (e.symm.trans e'.symm)
    rcases hθ.2.eq_or_lt with c' | c'
    · rw [c', loopPt_pi] at e'
      exact S.no_touch hτ (e.symm.trans e'.symm)
    exact loop_off S.M ⟨c, c'⟩ τ ⟨hτ.1, hτ.2.le.trans S.t_mem.2.le⟩ (e'.trans e)
  have hside : p ∈ S.side := S.body_eq ▸ ⟨hb, hl⟩
  rcases hside with ⟨τ₁, hτ₁, e₁⟩ | h
  · exact S.no_cross hτ₁ ⟨hτ.1, hτ.2.le⟩ (e₁.trans e)
  obtain ⟨m, hm, q, hq, e₁⟩ := mem_iUnion₂.1 h
  have hmO : p ∈ (D m).2.openDisk := famI_image S.M m ⟨q, hq, e₁⟩
  exact openDisk_sub S.M m hmO
    ⟨τ, ⟨hτ.1, hτ.2.le.trans S.t_mem.2.le⟩, e.symm⟩

end Side₀

namespace Pair

variable (P : Pair γ lam κ D D' A A' n₀ n₀' σ x₀ xs)

def side₀ : Side₀ γ D A n₀ x₀ xs := ⟨P.C, P.M, P.meet⟩
def side₀' : Side₀ γ D' A' n₀' (lam * x₀ + κ) xs := ⟨P.C', P.M', P.meet'⟩

/-- The index map backwards. -/
def inv (_P : Pair γ lam κ D D' A A' n₀ n₀' σ x₀ xs) : ℕ → ℕ := invFunOn σ (lateSet D n₀)

theorem inv_on : InvOn P.inv σ (lateSet D n₀) (lateSet D' n₀') :=
  BijOn.invOn_invFunOn (show BijOn σ (lateSet D n₀) (lateSet D' n₀') from P.corr.bij)

theorem inv_bij : BijOn P.inv (lateSet D' n₀') (lateSet D n₀) :=
  BijOn.symm P.inv_on.symm (show BijOn σ (lateSet D n₀) (lateSet D' n₀') from P.corr.bij)

/-- The correspondence read backwards. -/
def symm : Pair γ lam⁻¹ (-κ / lam) D' D A' A n₀' n₀ P.inv (lam * x₀ + κ) xs where
  C := P.C'
  M := P.M'
  C' := P.C
  M' := P.M
  meet := P.meet'
  pos := inv_pos.2 P.pos
  corr :=
    { bij := P.inv_bij
      base := by
        have := P.inv_on.1 (show n₀ ∈ lateSet D n₀ from le_refl (D n₀).1)
        rwa [P.corr.base] at this
      mono := fun m k hm hmk => by
        have hk : k ∈ lateSet D' n₀' := le_trans hm hmk.le
        have am := P.inv_bij.mapsTo (show m ∈ lateSet D' n₀' from hm)
        have ak := P.inv_bij.mapsTo hk
        have rm : σ (P.inv m) = m := P.inv_on.2 (show m ∈ lateSet D' n₀' from hm)
        have rk : σ (P.inv k) = k := P.inv_on.2 hk
        rcases lt_trichotomy (D (P.inv m)).1 (D (P.inv k)).1 with h | h | h
        · exact h
        · have := P.C.inj h
          rw [← rm, ← rk, this] at hmk
          exact absurd hmk (lt_irrefl _)
        · have := P.corr.mono _ _ ak h
          rw [rm, rk] at this
          exact absurd hmk (not_lt.2 this.le)
      len := fun m hm s S => by
        have am := P.inv_bij.mapsTo (show m ∈ lateSet D' n₀' from hm)
        have rm : σ (P.inv m) = m := P.inv_on.2 (show m ∈ lateSet D' n₀' from hm)
        have := P.corr.len _ am s S
        rw [rm] at this
        rw [this, ← mul_assoc, ← ENNReal.ofReal_mul (inv_pos.2 P.pos).le,
          inv_mul_cancel₀ P.pos.ne', ENNReal.ofReal_one, one_mul] }
  shift := fun s => by
    have h := P.shift s
    unfold shiftBy at h ⊢
    have h0 := P.pos.ne'
    rw [← h]
    field_simp
    ring

theorem g_back {τ : ℝ} (hτ : τ ∈ Icc P.t₀ 1) : P.symm.g (P.g τ) = τ := by
  rcases hτ.2.eq_or_lt with h | h
  · rw [h, g_one, g_one]
  have h1 := P.g_spec ⟨hτ.1, h⟩
  have h2 : P.g τ < 1 := h1.1.2
  refine P.symm.g_eq ⟨(P.g_ge hτ).1, h2⟩ ⟨P.t_mem.1.le.trans hτ.1, h⟩ ?_
  have h0 := P.pos.ne'
  rw [h1.2]
  field_simp
  ring

theorem exists_conformal (hE : LocRem (pt ⁻¹' A.trace)) :
    ∃ f : SphereMap, IsUniformization f P.side₀.side P.side₀'.side ∧ f pole = pole ∧
      (∀ n ∈ lateSet D n₀, ∀ q ∈ famH n₀ n,
        f (famG P.M n₀ xs n q) = famG P.M' n₀' xs (σ n) q) ∧
      (∀ τ ∈ Icc P.t₀ 1, f (A.run τ) = A'.run (P.g τ)) := by
  obtain ⟨Φ, h1, h3, -, h4⟩ := P.exists_map
  obtain ⟨Ψ, -, k3, -, k4⟩ := P.symm.exists_map
  set S := P.side₀ with hS
  set S' := P.side₀' with hS'
  have Pd := future_discs S.C S.M S.meet
  have hσ : ∀ n ∈ lateSet D n₀, σ n ∈ lateSet D' n₀' := P.corr.bij.mapsTo
  have hbase : ∀ n ∈ lateSet D n₀, (σ n = n₀' ↔ n = n₀) := fun n hn =>
    ⟨fun h => P.corr.bij.injOn hn (le_refl (D n₀).1) (h.trans P.corr.base.symm),
      fun h => by rw [h, P.corr.base]⟩
  have hI : ∀ n ∈ lateSet D n₀, famI n₀' (σ n) = famI n₀ n := fun n hn =>
    if_congr (hbase n hn) rfl rfl
  have hIH : ∀ n ∈ lateSet D n₀, famI n₀ n ⊆ famH n₀ n := Pd.sub
  have gmem : ∀ τ ∈ Ioc P.t₀ 1, P.g τ ∈ Ioc P.t₀' 1 := by
    intro τ hτ
    have h := P.g_strict ⟨le_rfl, P.t_mem.2.le⟩ (Ioc_subset_Icc_self hτ) hτ.1
    rw [P.g_t] at h
    exact ⟨h, (P.g_ge (Ioc_subset_Icc_self hτ)).2⟩
  have maps : MapsTo Φ S.side S'.side := by
    rintro p (⟨τ, hτ, rfl⟩ | hp)
    · rw [h4 τ (Ioc_subset_Icc_self hτ)]
      exact Or.inl ⟨_, gmem τ hτ, rfl⟩
    obtain ⟨n, hn, q, hq, rfl⟩ := mem_iUnion₂.1 hp
    change Φ (famG P.M n₀ xs n q) ∈ S'.side
    rw [h3 n hn q (hIH n hn hq)]
    exact Or.inr (mem_iUnion₂.2 ⟨σ n, hσ n hn, q, (hI n hn).symm ▸ hq, rfl⟩)
  have linv : LeftInvOn Ψ Φ S.side := by
    rintro p (⟨τ, hτ, rfl⟩ | hp)
    · have hτ' := Ioc_subset_Icc_self hτ
      rw [h4 τ hτ', k4 _ (P.g_ge hτ'), P.g_back hτ']
    obtain ⟨n, hn, q, hq, rfl⟩ := mem_iUnion₂.1 hp
    have hq' : q ∈ famH n₀' (σ n) := by
      have := hIH n hn hq
      unfold famH at this ⊢
      rwa [if_congr (hbase n hn) rfl rfl]
    exact (congrArg Ψ (h3 n hn q (hIH n hn hq))).trans
      ((k3 _ (hσ n hn) q hq').trans (congrArg (fun m => famG P.M n₀ xs m q) (P.inv_on.1 hn)))
  have surj : SurjOn Φ S.side S'.side := by
    rintro p (⟨τ', hτ', rfl⟩ | hp)
    · obtain ⟨τ, hτ, e⟩ := P.g_surj (Ioc_subset_Icc_self hτ')
      have h : P.t₀ < τ := lt_of_le_of_ne hτ.1 fun c => by
        rw [← c, P.g_t] at e
        exact hτ'.1.ne e
      exact ⟨A.run τ, Or.inl ⟨τ, ⟨h, hτ.2⟩, rfl⟩, by rw [h4 τ hτ, e]⟩
    obtain ⟨m, hm, q, hq, rfl⟩ := mem_iUnion₂.1 hp
    obtain ⟨n, hn, rfl⟩ := P.corr.bij.surjOn hm
    change n ∈ lateSet D n₀ at hn
    rw [hI n hn] at hq
    exact ⟨_, Or.inr (mem_iUnion₂.2 ⟨n, hn, q, hq, rfl⟩), h3 n hn q (hIH n hn hq)⟩
  have hinj : InjOn Φ S.side := linv.injOn
  have hsub : S.side ⊆ P.body₁ := fun p h => (S.body_eq.symm ▸ h : p ∈ S.body₁ \ S.loop).1
  have hcont : ContinuousOn Φ S.side := h1.mono hsub
  have conf : ∀ z, pt z ∈ S.side → Φ (pt z) ≠ pole →
      DifferentiableAt ℂ (localCoord Φ) z := by
    set O : Set ℂ := {z | pt z ∈ S.side ∧ Φ (pt z) ≠ pole} with hO
    have hpt : Continuous pt := OnePoint.continuous_coe
    have hOo : IsOpen O :=
      (hcont.comp hpt.continuousOn (mapsTo_preimage pt S.side)).isOpen_inter_preimage
        (S.side_open.preimage hpt) isOpen_compl_singleton
    have hlc : ContinuousOn (localCoord Φ) O := by
      intro z hz
      have h5 : ContinuousAt Φ (pt z) := hcont.continuousAt (S.side_open.mem_nhds hz.1)
      have h6 : ContinuousAt value (Φ (pt z)) := by
        obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 hz.2
        rw [← hw]
        exact OnePoint.continuousAt_coe.2 continuousAt_id
      exact (ContinuousAt.comp (f := fun y => Φ (pt y)) h6
        (ContinuousAt.comp (f := pt) h5 hpt.continuousAt)).continuousWithinAt
    have hli : InjOn (localCoord Φ) O := by
      intro z hz w hw e
      obtain ⟨a, ha⟩ := OnePoint.ne_infty_iff_exists.1 hz.2
      obtain ⟨b, hb⟩ := OnePoint.ne_infty_iff_exists.1 hw.2
      change value (Φ (pt z)) = value (Φ (pt w)) at e
      rw [← ha, ← hb] at e
      change a = b at e
      refine pt_injective (hinj hz.1 hw.1 ?_)
      rw [← ha, ← hb, e]
    have hEc : IsClosed (pt ⁻¹' A.trace) :=
      ((isCompact_Icc.image (N17_2Window.continuous_run A)).isClosed).preimage hpt
    have off : ∀ z ∈ O \ pt ⁻¹' A.trace, DifferentiableAt ℂ (localCoord Φ) z := by
      rintro z ⟨⟨hz, -⟩, hzt⟩
      rcases hz with ⟨τ, hτ, e⟩ | hz
      · exact absurd (show pt z ∈ A.trace from
          ⟨τ, ⟨(P.t_mem.1.trans hτ.1).le, hτ.2⟩, e⟩) hzt
      obtain ⟨n, hn, q, hq, e⟩ := mem_iUnion₂.1 hz
      set g : ℂ → ℂ := fun w => Complex.exp (value (S.M.F n (pt w))) with hg
      set g' : ℂ → ℂ := fun w => Complex.exp (value (P.M'.F (σ n) (pt w))) with hg'
      have gi : InjOn g QuantumZipper.H := by
        intro a ha b hb hab
        refine pt_injective (S.M.inj n (pt_mem_half.2 ha) (pt_mem_half.2 hb) ?_)
        exact congrArg pt hab
      have finish : ∀ V : Set ℂ, IsOpen V → V ⊆ QuantumZipper.H →
          (∀ w ∈ V, Φ (pt (g w)) = pt (g' w)) → ∀ w ∈ V, pt (g w) = pt z →
          DifferentiableAt ℂ (localCoord Φ) z := by
        intro V hV hVH he w hw ew
        rw [← pt_injective ew]
        exact conformal_at hV hVH (S.M.holo n) (P.M'.holo (σ n)) gi he hw
      by_cases hmn : n = n₀
      swap
      · have hq0 := hq
        unfold famI at hq0
        rw [if_neg hmn] at hq0
        obtain ⟨w, hw, rfl⟩ := hq0
        have eG : famG P.M n₀ xs n = N76_4Rigid.disc (P.M.F n) := if_neg hmn
        have eG' : famG P.M' n₀' xs (σ n) = N76_4Rigid.disc (P.M'.F (σ n)) :=
          if_neg fun c => hmn ((hbase n hn).1 c)
        refine finish QuantumZipper.H (isOpen_lt continuous_const Complex.continuous_im)
          subset_rfl (fun v hv => ?_) w hw ?_
        · have := h3 n hn (pt v) (hIH n hn (by
            unfold famI; rw [if_neg hmn]; exact ⟨v, hv, rfl⟩))
          rw [eG, eG'] at this
          exact this
        · rw [show famG S.M n₀ xs n = N76_4Rigid.disc (S.M.F n) from if_neg hmn] at e
          exact e
      subst n
      set V : Set ℂ := QuantumZipper.H ∩
        (fun w => ‖w‖ - Real.exp (line xs (angle w))) ⁻¹' Ioi 0 with hVdef
      have hV : IsOpen V := by
        refine ContinuousOn.isOpen_inter_preimage (fun w hw => ?_)
          (isOpen_lt continuous_const Complex.continuous_im) isOpen_Ioi
        have hw0 : w ≠ 0 := fun c => by
          rw [c] at hw
          exact lt_irrefl (0:ℝ) hw
        have ha : ContinuousAt angle w := by
          refine Real.continuous_arccos.continuousAt.comp ?_
          exact Complex.continuous_re.continuousAt.div continuous_norm.continuousAt
            (norm_ne_zero_iff.2 hw0)
        have hl : ContinuousAt (fun w => line xs (angle w)) w := by
          unfold line
          exact continuousAt_const.sub ((ha.div_const _).mul continuousAt_const)
        exact (continuous_norm.continuousAt.sub
          (Real.continuous_exp.continuousAt.comp hl)).continuousWithinAt
      have vmem : ∀ v ∈ QuantumZipper.H, 1 < ‖v‖ → stretch xs v ∈ V := by
        intro v hv hn1
        refine ⟨stretch_im_pos hv, ?_⟩
        have ea : angle (stretch xs v) = angle v := angle_smul (Real.exp_pos _) _
        have en : ‖stretch xs v‖ = Real.exp (line xs (angle v)) * ‖v‖ := by
          rw [stretch, norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le]
        change 0 < ‖stretch xs v‖ - Real.exp (line xs (angle (stretch xs v)))
        rw [ea, en, sub_pos]
        exact lt_mul_of_one_lt_right (Real.exp_pos _) hn1
      have hq0 := hq
      unfold famI at hq0
      rw [if_pos rfl] at hq0
      obtain ⟨v, hv, rfl⟩ := hq0
      have eG : famG S.M n₀ xs n₀ = fun q => N76_4Rigid.disc (S.M.F n₀) (stretchS xs q) :=
        if_pos rfl
      refine finish V hV inter_subset_left (fun w hw => ?_) (stretch xs v) (vmem v hv.1 hv.2)
        (by rw [eG] at e; exact e)
      set w' : ℂ := (Real.exp (-line xs (angle w)) : ℂ) * w with hw'
      have ea : angle w' = angle w := angle_smul (Real.exp_pos _) _
      have es : stretch xs w' = w := by
        rw [stretch, ea, hw', ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add,
          add_neg_cancel, Real.exp_zero, Complex.ofReal_one, one_mul]
      have hw'H : 0 < w'.im := by
        rw [hw', Complex.im_ofReal_mul]
        exact mul_pos (Real.exp_pos _) hw.1
      have hw'1 : 1 < ‖w'‖ := by
        have h7 : Real.exp (line xs (angle w)) < ‖w‖ := sub_pos.1 hw.2
        rw [hw', norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le, Real.exp_neg,
          inv_mul_eq_div, one_lt_div (Real.exp_pos _)]
        exact h7
      have := h3 n₀ hn (pt w') (hIH n₀ hn (by
        unfold famI; rw [if_pos rfl]; exact ⟨w', ⟨hw'H, hw'1⟩, rfl⟩))
      have eG1 : famG P.M n₀ xs n₀ = fun q => N76_4Rigid.disc (P.M.F n₀) (stretchS xs q) :=
        if_pos rfl
      have eG2 : famG P.M' n₀' xs (σ n₀) =
          fun q => N76_4Rigid.disc (P.M'.F n₀') (stretchS xs q) := if_pos P.corr.base
      rw [eG1, eG2] at this
      dsimp only at this
      rw [stretchS_pt, es] at this
      change Φ (pt (g w)) = pt (Complex.exp (value (P.M'.F (σ n₀) (pt w))))
      rw [P.corr.base]
      exact this
    have han : ∀ z ∈ O, z ∉ pt ⁻¹' A.trace → AnalyticAt ℂ (localCoord Φ) z := by
      intro z hz hzt
      have hd : DifferentiableOn ℂ (localCoord Φ) (O \ pt ⁻¹' A.trace) :=
        fun y hy => (off y hy).differentiableWithinAt
      exact hd.analyticAt ((hOo.sdiff hEc).mem_nhds ⟨hz, hzt⟩)
    have hD := hE O (localCoord Φ) hOo hlc hli han
    exact fun z hz hp => hD.differentiableAt (hOo.mem_nhds ⟨hz, hp⟩)
  have reg : ∀ {γ₁ : ℝ} {D₁ : BeadSequence} {A₁ : Curve} {m : ℕ} {y : ℝ} {ys : Side → ℝ}
      (T : Side₀ γ₁ D₁ A₁ m y ys), IsRegion T.side := fun T =>
    ⟨T.side_open, ⟨pole, Or.inl T.pole_side⟩, T.side_pre⟩
  have hpole : Φ pole = pole := by
    have h := h4 1 ⟨P.t_mem.2.le, le_rfl⟩
    rwa [run_one P.C, P.g_one, run_one P.C'] at h
  exact ⟨Φ, ⟨reg S, reg S', ⟨maps, hinj, surj⟩, hcont, conf⟩, hpole, h3, h4⟩

end Pair

end IGBlueprint.Lib.N76_5Tail

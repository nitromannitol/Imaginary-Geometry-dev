import IGBlueprint.Lib.N27_1FinIdxC
import IGBlueprint.Lib.N27_1FinBdv
import IGBlueprint.Lib.N28_2FinRay
import IGBlueprint.Lib.N25_1FinCut
import IGBlueprint.Arrivals

/-!
# Node 27.1: the wall trial from a path through the corridor

`landed`: a maximal ray in the half-plane from `i` whose path after the time `τ` runs in the corridor
coordinate from the tip to the wall point satisfies all requirements of the wall trial, with the
terminal integer read by the corridor argument.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N27_1Fin

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N24_3Fin IGBlueprint.Lib.N25_6Fin
  IGBlueprint.Lib.N28_2Fin

theorem late_Iio (T : ℝ) : late (Iio T) = 𝓝[<] T := by
  refine le_antisymm (fun S hS => ?_) (le_iInf₂ fun s hs => ?_)
  · obtain ⟨l, hl, h1⟩ := (mem_nhdsLT_iff_exists_Ioo_subset (a := T)).1 hS
    exact mem_of_superset (late_mem (I := Iio T) (s := l) hl) fun t ht => h1 ⟨ht.2, ht.1⟩
  · rw [le_principal_iff]
    exact inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Ioi_mem_nhds hs))

/-- The log chart at the tip. -/
theorem tipLg_lim {e : PlaneRay} {t : ℝ} (ht : e.atTip t) (hη : e.η t ≠ 0) :
    Tendsto (Lg t (e.inv t)) (𝓝[H] ((-e.U t : ℝ) : ℂ)) (𝓝 (e.tipLog t)) := by
  have hEc : Continuous E := by unfold E; fun_prop
  have hE : E ((-e.U t : ℝ) : ℂ) = cis (-e.U t) := rfl
  have hn : ‖cis (-e.U t)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hp : cis (-e.U t) ∈ closure D := by rw [N29_1.closure_D_eq, mem_closedBall_zero_iff, hn]
  have htip : e.inv t (pt (cis (-e.U t))) = pt (e.η t) := by
    have := ht.2
    unfold cpt PlaneRay.w at this
    rwa [N29_1.cis_neg_fracTurn] at this
  obtain ⟨h1, -, -⟩ := bdLog_props ht.1 (mem_insert _ _) hp hη htip
  have h2 : Tendsto (fun ζ => bdLog t (e.inv t) (E ζ)) (𝓝[H] ((-e.U t : ℝ) : ℂ))
      (𝓝 (bdLog t (e.inv t) (cis (-e.U t)))) := by
    refine h1.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · rw [← hE]; exact (hEc.tendsto _).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ζ hζ using subset_closure (E_mem_D hζ)
  have h3 : Tendsto (fun ζ : ℂ => (t : ℂ) - Complex.I * ζ) (𝓝[H] ((-e.U t : ℝ) : ℂ))
      (𝓝 ((t : ℂ) - Complex.I * ((-e.U t : ℝ) : ℂ))) :=
    ((continuous_const.sub (continuous_const.mul continuous_id)).tendsto _).mono_left nhdsWithin_le_nhds
  have h4 : e.tipLog t = (t : ℂ) - Complex.I * ((-e.U t : ℝ) : ℂ) + bdLog t (e.inv t) (cis (-e.U t)) := by
    show (t : ℂ) + bdLog t (e.inv t) (cis (-e.U t)) + e.U t * Complex.I = _
    push_cast; ring
  rw [h4]
  exact h3.add h2

/-- The event of the wall trial. -/
def Lands (k : ℝ) (e : Side) (J : Set ℝ) (γ : Ray) : Prop :=
  let b := Passage.ray hWin Complex.I γ k 0
  (Ray.rangeAt hWin Complex.I γ ⊆ ball 0 2) ∧ (∃ s, Ray.fresh hWin Complex.I γ s) ∧
    ∃ x ∈ J, |x| < 2 ∧ Ray.lands hWin Complex.I γ (realPt x) ∧ b.wallGap k x (e.sign * lam k) e 0

/-- The corridor data of a ray stopped at `τ`. -/
structure Run (γ : Ray) (τ : ℝ) (n₀ : ℕ) (o : Opening) (s : ℝ) (G k₀ Q : ℂ → ℂ) (δ : ℝ) (ℓ₁ ℓ₂ ℓ₃ : ℂ → ℂ) : Prop where
  fine : Fine (around hWin Complex.I) γ
  le : τ ≤ Ray.endTime (around hWin Complex.I) γ n₀
  C : Corr ((γ n₀).trace τ) o s G k₀ Q δ
  L : Logs o G k₀ δ ℓ₁ ℓ₂ ℓ₃
  w : o.a.w = -(γ n₀).U τ
  small : (γ n₀).trace τ ⊆ closedBall 0 (1 / 2)

local notation "V₀" => around hWin Complex.I

theorem mem_V₀ {w : ℂ} : w ∈ points V₀ ↔ -1 < w.im := by
  rw [N30_1SelectedCut.mem_around_iff]
  have h1 : points hWin = H := rfl
  rw [h1, mem_H, Complex.add_im, Complex.I_im]
  constructor <;> intro h <;> linarith

variable {γ : Ray} {τ : ℝ} {n₀ : ℕ} {o : Opening} {s : ℝ} {G k₀ Q : ℂ → ℂ} {δ : ℝ} {ℓ₁ ℓ₂ ℓ₃ : ℂ → ℂ}

theorem Run.landed (R : Run γ τ n₀ o s G k₀ Q δ ℓ₁ ℓ₂ ℓ₃) {k : ℝ} {d : Side} (hs : s = d.sign)
    (hn : ∀ x ∈ Ioo (s - δ) (s + δ),
      Tendsto (aC ((γ n₀).trace τ) ℓ₁ ℓ₂ ℓ₃) (𝓝[H] (x : ℂ)) (𝓝 (d.sign * fullTurn)))
    {e x : ℝ} (he : 0 < e) (hx : x ∈ Ioo (s - δ) (s + δ)) (hx0 : 0 < s * x) {q : ℝ → ℂ}
    (hqc : ContinuousOn q (Icc 0 e)) (hqi : InjOn q (Icc 0 e)) (hq0 : q 0 = 0) (hqe : q e = x)
    (hqH : ∀ t ∈ Ioo 0 e, q t ∈ H) (hlive : ∀ t < e, τ + t ∈ Alive V₀ γ)
    (hread : ∀ t ∈ Ioo 0 e, posAt V₀ γ (τ + t) = phys ((γ n₀).trace τ) o (G (q t)))
    {J : Set ℝ} (hJ : (Q x).re ∈ J) (hJ2 : |(Q x).re| < 2) : Lands k d J γ := by
  have hz := R.C.hz
  have F := R.fine
  set K := (γ n₀).trace τ with hK
  have hg := F.walks.geo n₀
  -- the landing
  have hq' : Tendsto q (𝓝[<] e) (𝓝[H] (x : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := (hqc e ⟨he.le, le_rfl⟩).tendsto
      rw [hqe] at this
      exact this.mono_left (nhdsWithin_le_iff.2 (mem_of_superset (Ioo_mem_nhdsLT he) Ioo_subset_Icc_self))
    · filter_upwards [Ioo_mem_nhdsLT he] with t ht using hqH t ht
  have hland₀ : Tendsto (fun t => posAt V₀ γ (τ + t)) (𝓝[<] e) (𝓝 (((Q x).re : ℂ) - Complex.I)) := by
    refine ((R.C.wall_tendsto hx).comp hq').congr' ?_
    filter_upwards [Ioo_mem_nhdsLT he] with t ht using (hread t ht).symm
  have hshift : Tendsto (fun t => t - τ) (𝓝[<] (τ + e)) (𝓝[<] e) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h1 : Continuous fun t : ℝ => t - τ := by fun_prop
      have h2 := h1.tendsto (τ + e)
      rw [add_sub_cancel_left] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      show t - τ < e
      have : t < τ + e := ht
      linarith
  have hland : Tendsto (posAt V₀ γ) (𝓝[<] (τ + e)) (𝓝 (((Q x).re : ℂ) - Complex.I)) := by
    refine (hland₀.comp hshift).congr fun t => ?_
    show posAt V₀ γ (τ + (t - τ)) = _
    rw [add_sub_cancel]
  -- the live times
  have hal : Alive V₀ γ = Iio (τ + e) := by
    ext t
    constructor
    · intro ht
      by_contra hlt
      have hlt : τ + e ≤ t := not_lt.1 hlt
      have h1 : τ + e ∈ Alive V₀ γ := low_alive ht hlt
      have h2 := ((F.walks.continuousAt_pos h1).tendsto.mono_left nhdsWithin_le_nhds : Tendsto _ (𝓝[<] (τ + e)) _)
      have h3 := F.walks.pos_mem h1
      rw [tendsto_nhds_unique h2 hland, mem_V₀] at h3
      simp at h3
    · intro ht
      have ht : t < τ + e := ht
      have := hlive (t - τ) (by linarith)
      rwa [add_sub_cancel] at this
  have hτa : τ ∈ Alive V₀ γ := by rw [hal]; show τ < τ + e; linarith
  have hpast : ∀ t ≤ τ, posAt V₀ γ t ∈ K := fun t ht => by
    rw [(F.walks.read (ht.trans R.le)).2]
    exact mem_insert_of_mem _ ⟨t, ht, rfl⟩
  have hfut : ∀ t ∈ Ioo τ (τ + e), posAt V₀ γ t = phys K o (G (q (t - τ))) ∧ q (t - τ) ∈ H := fun t ht => by
    have h1 : t - τ ∈ Ioo 0 e := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have := hread _ h1
    rw [add_sub_cancel] at this
    exact ⟨this, hqH _ h1⟩
  have hfutK : ∀ t ∈ Ioo τ (τ + e), posAt V₀ γ t ∉ K := fun t ht h1 => by
    rw [(hfut t ht).1] at h1
    exact Hull.ext_disjoint (R.C.phys_ext (hfut t ht).2) h1
  have hcη := fun n => F.walks.continuous_η n
  have hat : ∀ t, Ray.atPoint hWin Complex.I γ t = posAt V₀ γ t + Complex.I := fun t => rfl
  have hin : ∀ t < τ + e, ‖posAt V₀ γ t + Complex.I‖ < 2 := fun t ht => by
    rcases le_or_gt t τ with h1 | h1
    · have h2 := mem_closedBall_zero_iff.1 (R.small (hpast t h1))
      calc ‖posAt V₀ γ t + Complex.I‖ ≤ ‖posAt V₀ γ t‖ + ‖Complex.I‖ := norm_add_le _ _
        _ < 2 := by rw [Complex.norm_I]; linarith
    · rw [(hfut t ⟨h1, ht⟩).1]; exact (R.C.conf _ (hfut t ⟨h1, ht⟩).2).2
  refine ⟨?_, ⟨τ, hτa, ?_, ?_⟩, (Q x).re, hJ, hJ2, ?_, ?_⟩
  · -- the range
    refine iUnion_subset fun i => ?_
    have h1 : (Ray.geometry hWin Complex.I γ i).finiteTrace =
        (· + Complex.I) '' (γ i).trace (Ray.endTime V₀ γ i) :=
      N25_1Fin.finiteTrace_prefix (F.walks.frozen i) (hcη i) (F.walks.geo i).1 Complex.I
    rw [h1]
    rintro _ ⟨y, hy, rfl⟩
    rw [mem_ball_zero_iff]
    rcases hy with rfl | ⟨t, ht, rfl⟩
    · simp
    · have h2 : t ∈ Alive V₀ γ := ⟨i, ht⟩
      have h3 := (F.walks.read ht).2
      beta_reduce
      rw [← h3]
      rw [hal] at h2
      exact hin t h2
  · -- injectivity
    rintro t ⟨ht1, ht2⟩ u ⟨hu1, hu2⟩ heq
    have ht2 : t ∈ Alive V₀ γ := ht2
    have hu2 : u ∈ Alive V₀ γ := hu2
    rw [hal] at ht2 hu2
    rw [hat, hat] at heq
    have heq := add_right_cancel heq
    rcases eq_or_lt_of_le ht1 with h1 | h1 <;> rcases eq_or_lt_of_le hu1 with h2 | h2
    · rw [← h1, ← h2]
    · exact absurd (heq ▸ hpast t h1.ge) (hfutK u ⟨h2, hu2⟩)
    · exact absurd (heq ▸ hpast u h2.ge) (hfutK t ⟨h1, ht2⟩)
    · have h3 := hfut t ⟨h1, ht2⟩
      have h4 := hfut u ⟨h2, hu2⟩
      rw [h3.1, h4.1] at heq
      have h5 := R.C.phys_inj h3.2 h4.2 heq
      have ht2 : t < τ + e := ht2
      have hu2 : u < τ + e := hu2
      have h6 := hqi ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ h5
      linarith
  · rintro t ⟨ht1, ht2⟩ hlt h1
    have ht2 : t ∈ Alive V₀ γ := ht2
    rw [hal] at ht2
    rw [N30_2Cpl.front_finiteTrace (U := hWin) (z := Complex.I) (g := γ) (s := τ)
      (hcη _) (F.walks.geo _).1] at h1
    obtain ⟨y, hy, he'⟩ := h1
    rw [hat] at he'
    have he' := add_right_cancel he'
    refine hfutK t ⟨hlt, ht2⟩ ?_
    rw [← he']
    rcases hy with rfl | ⟨u, hu, rfl⟩
    · exact mem_insert _ _
    · have h4 : τ ≤ Ray.endTime V₀ γ (N30_2Cpl.clockLevel V₀ γ τ) :=
        N30_1SelectedCut.selected_level_live ⟨n₀, R.le⟩
      rw [← (F.walks.read (le_trans hu h4)).2]; exact hpast u hu
  · -- the landing point
    refine lands_of_tendsto ?_
    rw [hal, late_Iio]
    have h1 : Tendsto (fun t => posAt V₀ γ t + Complex.I) (𝓝[<] (τ + e)) (𝓝 ((Q x).re : ℂ)) := by
      have := hland.add_const Complex.I
      rwa [sub_add_cancel] at this
    exact ((OnePoint.continuous_coe (X := ℂ)).tendsto _).comp h1
  · -- the terminal integer
    set v := deck 0 ∘ Ray.logPath V₀ γ with hv
    have hv0 : ∀ t, v t = Ray.logPath V₀ γ t := fun t => by simp [hv, deck]
    have hexp : ∀ t < τ + e, Complex.exp (v t) = posAt V₀ γ t := fun t ht => by
      have h1 : t ∈ Alive V₀ γ := by rw [hal]; exact ht
      rw [hv0]; exact F.walks.exp_logPath h1 (F.ne_zero h1)
    have hLA : LogArc (Iio (τ + e)) v := by rw [← hal]; exact F.logArc 0
    have hReach : Reach K o G v (fun t => q (t - τ)) τ (τ + e) x := by
      have hsub : Continuous fun t : ℝ => t - τ := by fun_prop
      refine ⟨by linarith, hqc.comp hsub.continuousOn fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩,
        fun t ht u hu heq => ?_, by simpa using hq0, by simpa using hqe, fun t ht => (hfut t ht).2,
        fun t ht => by rw [hexp t ht.2, (hfut t ht).1]⟩
      have := hqi ⟨by linarith [ht.1], by linarith [ht.2]⟩ ⟨by linarith [hu.1], by linarith [hu.2]⟩ heq
      linarith
    have hx00 : x ≠ 0 := by rintro rfl; simp at hx0
    have hτlim : Tendsto (Lg (capOf K) (mapOf K)) (𝓝[H] (o.a.w : ℂ)) (𝓝 (v τ)) := by
      have hr := (hg.2.2.2 τ R.le).2.1
      have hne : (γ n₀).η τ ≠ 0 := by
        have := F.ne_zero hτa; rwa [(F.walks.read R.le).2] at this
      rw [capOf_trace hg R.le, mapOf_trace hg R.le, hv0, (F.walks.read R.le).1, R.w]
      exact tipLg_lim hr hne
    have hwall := hn x hx
    obtain ⟨n, hns⟩ : ∃ n : ℤ, (n : ℝ) = d.sign := by
      cases d
      · exact ⟨-1, by simp [Side.sign]⟩
      · exact ⟨1, by simp [Side.sign]⟩
    rw [← hns] at hwall
    have hidx := R.C.index R.L (n := n) hLA (fun u hu => by
      rw [hexp u (by linarith)]; exact hpast u hu) hτlim hReach hx hx00 hwall
    refine ⟨d.select 0 1, ⟨?_, ?_⟩, ?_⟩
    · show Tendsto (fun t => Complex.exp (v t) + Complex.I) (late (Alive V₀ γ)) _
      rw [hal, late_Iio]
      have h1 := hland.add_const Complex.I
      rw [sub_add_cancel] at h1
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [hexp t ht]
    · show ∀ᶠ u in late (Alive V₀ γ), Complex.exp (v u) + Complex.I ∈ H ∧
        Tendsto (fun t => logSecants (Alive V₀ γ) v u t + expTurn (v u) (v t)) (late (Alive V₀ γ)) _
      rw [hal, late_Iio]
      filter_upwards [hidx, self_mem_nhdsWithin] with u hu hu'
      have hu' : u < τ + e := hu'
      refine ⟨?_, ?_⟩
      · have h1 := F.walks.pos_mem (show u ∈ Alive V₀ γ by rw [hal]; exact hu')
        rw [mem_V₀] at h1
        rw [hexp u hu', mem_H, Complex.add_im, Complex.I_im]; linarith
      · have h1 : ((Q x).re : ℂ) - Complex.I - Complex.exp (v u) =
          ((Q x).re : ℂ) - (Complex.exp (v u) + Complex.I) := by ring
        rw [h1] at hu
        have h2 : (n * fullTurn + if x < 0 then fullTurn else 0) =
            ((d.select (0 : ℤ) 1 : ℤ) : ℝ) * fullTurn := by
          rw [hns]
          subst hs
          cases d
          · have : x < 0 := by simp only [Side.sign] at hx0; linarith
            rw [ite_eq_left this]; simp [Side.sign, Side.select]
          · have : ¬ x < 0 := by simp only [Side.sign] at hx0; linarith
            rw [ite_eq_right this]; simp [Side.sign, Side.select]
        rw [h2] at hu
        exact hu
    · show (0 : ℝ) = (-0 * _ - ((0 : ℤ) : ℝ) * _) + ((d.select (0 : ℤ) 1 : ℤ) : ℝ) * period k +
        d.select (-lam k) (lam k - period k) - d.sign * lam k
      cases d
      · simp [Side.sign, Side.select]
      · simp [Side.sign, Side.select]

end IGBlueprint.Lib.N27_1Fin

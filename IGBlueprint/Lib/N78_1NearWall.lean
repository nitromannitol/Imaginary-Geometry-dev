import IGBlueprint.S27Arrival
import IGBlueprint.S23
import IGBlueprint.Lib.N30_2FinComp
import IGBlueprint.Lib.N27_1Law
import IGBlueprint.Lib.N27_1FreshClear
import IGBlueprint.Lib.N34_3_BranchEnds
import IGBlueprint.Lib.N8_4FinTail
import IGBlueprint.Lib.N28_4Tail
import IGBlueprint.Lib.N5_2

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N78_1

open IGBlueprint IGBlueprint.Lib

attribute [local instance] CurveBorel.sphMetric
attribute [-instance] IGBlueprint.curveTopology

local notation "I" => unitInterval

theorem dist_le_sdist (x y : Sph) : dist x y ≤ sdist x y := by
  have h0 : 0 ≤ CurveBorel.sarg x y := by
    have h : 0 ≤ dist x y := dist_nonneg
    rw [CurveBorel.sph_dist] at h
    linarith
  have h1 : CurveBorel.sarg x y ≤ 1 := by
    have h : dist x y ≤ 2 := by
      rw [show dist x y = ‖CurveBorel.vec x - CurveBorel.vec y‖ from dist_eq_norm (CurveBorel.vec x) (CurveBorel.vec y)]
      refine (norm_sub_le _ _).trans ?_
      rw [CurveBorel.norm_vec, CurveBorel.norm_vec]
      norm_num
    rw [CurveBorel.sph_dist] at h
    linarith
  rw [CurveBorel.sph_dist, CurveBorel.sdist_eq]
  have h2 := Real.sin_le (Real.arcsin_nonneg.2 h0)
  rw [Real.sin_arcsin (by linarith) h1] at h2
  linarith

theorem ofFun_congr {f g : ℝ → Sph} (h : EqOn f g I) : Curve.ofFun f = Curve.ofFun g := by
  unfold Curve.ofFun
  congr 1
  congr 1
  funext p
  exact propext (forall_congr' fun u => by rw [h u.2])

theorem translate_neg_translate (u : ℂ) (x : Sph) : translate (-u) (translate u x) = x := by
  induction x using OnePoint.rec with
  | infty => rfl
  | coe z =>
    change pt (z + u + -u) = pt z
    rw [add_neg_cancel_right]

/-- A ray read on a clock of the unit interval that runs through its whole life. -/
structure Clocked (A : ℝ → ℂ) (T : ℕ → ℝ) (c : ℝ → ℝ) : Prop where
  cont : ContinuousOn c (Ioo 0 1)
  mono : StrictMonoOn c (Ioo 0 1)
  bot : Tendsto c (𝓝[>] 0) atBot
  live : ∀ τ ∈ Ioo (0:ℝ) 1, ∃ n, c τ ≤ T n
  late : ∀ n, ∀ᶠ τ in 𝓝[<] 1, T n < c τ
  surj : ∀ t, (∃ n, t ≤ T n) → ∃ τ ∈ Ioo (0:ℝ) 1, c τ = t

def whole (u : ℂ) (y : ℝ) (A : ℝ → ℂ) (c : ℝ → ℝ) (τ : ℝ) : Sph :=
  if τ ≤ 0 then pt u else if τ < 1 then pt (A (c τ)) else pt (y : ℂ)

theorem whole_mid {u : ℂ} {y : ℝ} {A : ℝ → ℂ} {c : ℝ → ℝ} {τ : ℝ} (h : τ ∈ Ioo (0:ℝ) 1) :
    whole u y A c τ = pt (A (c τ)) := by
  rw [whole, if_neg (not_le.2 h.1), if_pos h.2]

theorem whole_continuous {u : ℂ} {y : ℝ} {A : ℝ → ℂ} {T : ℕ → ℝ} {c : ℝ → ℝ} (h : Clocked A T c)
    (hstrict : ∀ n, T n < T (n+1))
    (hA : ∀ n, ContinuousOn A (Iic (T n))) (hbot : Tendsto A atBot (𝓝 u))
    (hland : ∀ ε : ℝ, 0 < ε → ∃ i, ∀ t, (∃ n, t ≤ T n) → T i < t → sdist (pt (A t)) (pt (y:ℂ)) < ε) :
    ContinuousOn (whole u y A c) I := by
  have hAc : ∀ t, (∃ n, t ≤ T n) → ContinuousAt A t := by
    rintro t ⟨n, hn⟩
    exact (hA (n+1)).continuousAt (Iic_mem_nhds (lt_of_le_of_lt hn (hstrict n)))
  have hptc : Continuous (pt : ℂ → Sph) := OnePoint.continuous_coe
  intro τ hτ
  rcases eq_or_lt_of_le hτ.1 with h0 | h0
  · subst h0
    have hlim : Tendsto (whole u y A c) (𝓝[>] 0) (𝓝 (pt u)) := by
      refine Tendsto.congr' ?_ ((hptc.tendsto u).comp (hbot.comp h.bot))
      filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with s hs
      rw [whole_mid hs]
      rfl
    have h2 : ContinuousWithinAt (whole u y A c) (Ici 0) 0 := by
      rw [← continuousWithinAt_Ioi_iff_Ici]
      unfold ContinuousWithinAt
      rw [show whole u y A c 0 = pt u from if_pos le_rfl]
      exact hlim
    exact h2.mono fun s hs => hs.1
  rcases eq_or_lt_of_le hτ.2 with h1 | h1
  · subst h1
    have hlim : Tendsto (whole u y A c) (𝓝[<] 1) (𝓝 (pt (y:ℂ))) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨i, hi⟩ := hland ε hε
      filter_upwards [h.late i, Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with s hs hs'
      rw [whole_mid hs']
      exact lt_of_le_of_lt (dist_le_sdist _ _) (hi _ (h.live s hs') hs)
    have h2 : ContinuousWithinAt (whole u y A c) (Iic 1) 1 := by
      rw [← continuousWithinAt_Iio_iff_Iic]
      unfold ContinuousWithinAt
      rw [show whole u y A c 1 = pt (y:ℂ) from by
        rw [whole, if_neg (by norm_num), if_neg (lt_irrefl _)]]
      exact hlim
    exact h2.mono fun s hs => hs.2
  · have hmid : τ ∈ Ioo (0:ℝ) 1 := ⟨h0, h1⟩
    have hca : ContinuousAt (fun s => pt (A (c s))) τ :=
      hptc.continuousAt.comp ((hAc _ (h.live τ hmid)).comp
        (h.cont.continuousAt (isOpen_Ioo.mem_nhds hmid)))
    refine (hca.congr ?_).continuousWithinAt
    filter_upwards [isOpen_Ioo.mem_nhds hmid] with s hs
    rw [whole_mid hs]

/-- The curve of the clocked path starts at the seed, ends at the landing point, stays in the
set of the ray and is simple after a time which it never revisits from later on. -/
theorem curve_facts {u : ℂ} {y : ℝ} {A : ℝ → ℂ} {T : ℕ → ℝ} {c : ℝ → ℝ} {S : Set ℂ} {s : ℝ}
    (h : Clocked A T c) (hQ : ContinuousOn (whole u y A c) I)
    (huH : u ∈ H) (hS : S ⊆ H) (hin : ∀ t, (∃ n, t ≤ T n) → A t ∈ S)
    (hloc : ∀ a b : ℝ, a < b → (∀ t ∈ Icc a b, ∃ n, t ≤ T n) → ¬ ∀ t ∈ Icc a b, A t = A a)
    (hs : ∃ n, s < T n)
    (hinj : InjOn A {t | s ≤ t ∧ ∃ n, t ≤ T n})
    (hav : ∀ t, s < t → (∃ n, t ≤ T n) → A t ≠ u ∧ ∀ r ≤ s, A t ≠ A r) :
    let α := Curve.ofFun (whole u y A c)
    α.start = pt u ∧ α.finish = pt (y : ℂ) ∧ α.openTrace ⊆ pt '' S ∧
      ∃ σ ∈ Ioo (0:ℝ) 1, InjOn α.run (Icc σ 1) ∧ Disjoint (α.run '' Ico 0 σ) (α.run '' Icc σ 1) := by
  intro α
  set Q := whole u y A c with hQdef
  have hQ0 : Q 0 = pt u := if_pos le_rfl
  have hQ1 : Q 1 = pt (y:ℂ) := by
    rw [hQdef, whole, if_neg (by norm_num), if_neg (lt_irrefl _)]
  have hyS : (y:ℂ) ∉ H := fun hy => by
    have : 0 < (y:ℂ).im := hy
    simp at this
  have hpt : Function.Injective (pt : ℂ → Sph) := OnePoint.coe_injective
  have hnp : ∀ a b : I, a < b → ¬ ∀ z ∈ Icc a b, Q z = Q a := by
    intro a b hab hcon
    have hab' : (a:ℝ) < b := hab
    obtain ⟨p, q, hap, hpq, hqb⟩ : ∃ p q : ℝ, (a:ℝ) < p ∧ p < q ∧ q < b := by
      refine ⟨a + (b - a)/3, a + 2*(b-a)/3, ?_, ?_, ?_⟩ <;> linarith
    have hIoo : ∀ r ∈ Icc p q, r ∈ Ioo (0:ℝ) 1 := fun r hr =>
      ⟨lt_of_le_of_lt a.2.1 (lt_of_lt_of_le hap hr.1), lt_of_le_of_lt hr.2 (lt_of_lt_of_le hqb b.2.2)⟩
    have hp : p ∈ Ioo (0:ℝ) 1 := hIoo p ⟨le_rfl, hpq.le⟩
    have hq : q ∈ Ioo (0:ℝ) 1 := hIoo q ⟨hpq.le, le_rfl⟩
    have hconst : ∀ r ∈ Icc p q, A (c r) = A (c p) := by
      intro r hr
      have key : ∀ w ∈ Icc p q, pt (A (c w)) = Q a := fun w hw => by
        rw [← whole_mid (u := u) (y := y) (A := A) (c := c) (hIoo w hw)]
        exact hcon ⟨w, Ioo_subset_Icc_self (hIoo w hw)⟩
          ⟨show (a:ℝ) ≤ w from hap.le.trans hw.1, show w ≤ (b:ℝ) from hw.2.trans hqb.le⟩
      exact hpt ((key r hr).trans (key p ⟨le_rfl, hpq.le⟩).symm)
    have hcpq : c p < c q := h.mono hp hq hpq
    have himg : ∀ t ∈ Icc (c p) (c q), ∃ r ∈ Icc p q, c r = t := fun t ht =>
      intermediate_value_Icc hpq.le (h.cont.mono hIoo) ht
    refine hloc (c p) (c q) hcpq (fun t ht => ?_) (fun t ht => ?_)
    · obtain ⟨r, hr, rfl⟩ := himg t ht
      exact h.live r (hIoo r hr)
    · obtain ⟨r, hr, rfl⟩ := himg t ht
      exact hconst r hr
  obtain ⟨φ, hφ⟩ := N28_4.run_param_of_noPause hQ hnp
  have hrun : ∀ t ∈ I, α.run t = Q (projIcc 0 1 zero_le_one t |> φ) := fun t ht => by
    rw [projIcc_of_mem _ ht]
    exact hφ ⟨t, ht⟩
  have hφ0 : φ 0 = 0 := le_antisymm
    (by have := φ.monotone (show (0:I) ≤ φ.symm 0 from (φ.symm 0).2.1)
        rwa [φ.apply_symm_apply] at this) (φ 0).2.1
  have hφ1 : φ 1 = 1 := le_antisymm (φ 1).2.2
    (by have := φ.monotone (show φ.symm 1 ≤ (1:I) from (φ.symm 1).2.2)
        rwa [φ.apply_symm_apply] at this)
  have hstart : α.start = pt u := by
    change α.run 0 = pt u
    rw [show α.run 0 = Q (φ 0) from hφ 0, hφ0]
    exact hQ0
  have hfin : α.finish = pt (y:ℂ) := by
    change α.run 1 = pt (y:ℂ)
    rw [show α.run 1 = Q (φ 1) from hφ 1, hφ1]
    exact hQ1
  have hmid : ∀ t : I, (0:ℝ) < t → (t:ℝ) < 1 → ((φ t : I) : ℝ) ∈ Ioo (0:ℝ) 1 := by
    intro t h0 h1
    constructor
    · have : φ 0 < φ t := φ.strictMono (show (0:I) < t from h0)
      rw [hφ0] at this
      exact this
    · have : φ t < φ 1 := φ.strictMono (show t < (1:I) from h1)
      rw [hφ1] at this
      exact this
  refine ⟨hstart, hfin, ?_, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    have htI : t ∈ I := Ioo_subset_Icc_self ht
    have hm := hmid ⟨t, htI⟩ ht.1 ht.2
    rw [show α.run t = Q (φ ⟨t, htI⟩) from hφ ⟨t, htI⟩, hQdef, whole_mid hm]
    exact ⟨_, hin _ (h.live _ hm), rfl⟩
  · obtain ⟨n, hn⟩ := hs
    obtain ⟨s', hss', hs'n⟩ := exists_between hn
    obtain ⟨σ₀, hσ₀, hcσ⟩ := h.surj s' ⟨n, hs'n.le⟩
    set σ : I := φ.symm ⟨σ₀, Ioo_subset_Icc_self hσ₀⟩ with hσdef
    have hφσ : φ σ = ⟨σ₀, Ioo_subset_Icc_self hσ₀⟩ := φ.apply_symm_apply _
    have hσ : (σ:ℝ) ∈ Ioo (0:ℝ) 1 := by
      constructor
      · have : (0:I) < σ := by
          rw [← φ.lt_iff_lt, hφσ, hφ0]; exact hσ₀.1
        exact this
      · have : σ < (1:I) := by
          rw [← φ.lt_iff_lt, hφσ, hφ1]; exact hσ₀.2
        exact this
    -- the two kinds of late and early parameters on the clock of the ray
    have hlate : ∀ t : I, σ ≤ t → (t:ℝ) < 1 → ∃ w ∈ Ico σ₀ 1,
        ((φ t : I):ℝ) = w ∧ Q (φ t) = pt (A (c w)) ∧ s' ≤ c w ∧ ∃ m, c w ≤ T m := by
      intro t ht ht1
      have hw1 : σ₀ ≤ ((φ t : I):ℝ) := by
        have := φ.monotone ht
        rw [hφσ] at this
        exact this
      have hw2 : ((φ t : I):ℝ) < 1 := by
        have : φ t < φ 1 := φ.strictMono (show t < (1:I) from ht1)
        rw [hφ1] at this
        exact this
      have hwI : ((φ t : I):ℝ) ∈ Ioo (0:ℝ) 1 := ⟨lt_of_lt_of_le hσ₀.1 hw1, hw2⟩
      refine ⟨_, ⟨hw1, hw2⟩, rfl, ?_, ?_, h.live _ hwI⟩
      · rw [hQdef, whole_mid hwI]
      · rw [← hcσ]
        exact h.mono.monotoneOn hσ₀ hwI hw1
    have hearly : ∀ t : I, t < σ → Q (φ t) = pt u ∨
        ∃ w ∈ Ioo (0:ℝ) σ₀, ((φ t : I):ℝ) = w ∧ Q (φ t) = pt (A (c w)) ∧ c w < s' := by
      intro t ht
      have hw2 : ((φ t : I):ℝ) < σ₀ := by
        have := φ.strictMono ht
        rw [hφσ] at this
        exact this
      rcases eq_or_lt_of_le (φ t).2.1 with h0 | h0
      · left
        rw [← h0]
        exact hQ0
      · right
        have hwI : ((φ t : I):ℝ) ∈ Ioo (0:ℝ) 1 := ⟨h0, hw2.trans hσ₀.2⟩
        refine ⟨_, ⟨h0, hw2⟩, rfl, ?_, ?_⟩
        · rw [hQdef, whole_mid hwI]
        · rw [← hcσ]
          exact h.mono hwI hσ₀ hw2
    have hφinj : ∀ a b : I, ((φ a : I):ℝ) = ((φ b : I):ℝ) → a = b := fun a b hab =>
      φ.injective (Subtype.ext hab)
    have hrunI : ∀ t (ht : t ∈ I), α.run t = Q (φ ⟨t, ht⟩) := fun t ht => hφ ⟨t, ht⟩
    have hsub : Icc (σ:ℝ) 1 ⊆ I := fun t ht => ⟨σ.2.1.trans ht.1, ht.2⟩
    have hsub' : Ico 0 (σ:ℝ) ⊆ I := fun t ht => ⟨ht.1, ht.2.le.trans σ.2.2⟩
    have hend : ∀ t : I, (t:ℝ) = 1 → Q (φ t) = pt (y:ℂ) := fun t ht => by
      rw [show t = 1 from Subtype.ext ht, hφ1]
      exact hQ1
    have hptA : ∀ t, (∃ m, t ≤ T m) → pt (A t) ≠ pt (y:ℂ) := fun t ht he =>
      hyS (hS (hpt he ▸ hin t ht))
    have hptu : pt u ≠ pt (y:ℂ) := fun he => hyS (hpt he ▸ huH)
    refine ⟨σ, hσ, ?_, ?_⟩
    · intro a ha b hb hab
      rw [hrunI a (hsub ha), hrunI b (hsub hb)] at hab
      set a' : I := ⟨a, hsub ha⟩
      set b' : I := ⟨b, hsub hb⟩
      suffices a' = b' from congrArg Subtype.val this
      rcases lt_or_eq_of_le ha.2 with ha1 | ha1 <;> rcases lt_or_eq_of_le hb.2 with hb1 | hb1
      · obtain ⟨w, hw, hwa, hQa, hsw, hlw⟩ := hlate a' ha.1 ha1
        obtain ⟨w', hw', hwb, hQb, hsw', hlw'⟩ := hlate b' hb.1 hb1
        rw [hQa, hQb] at hab
        have hcc := hinj ⟨hss'.le.trans hsw, hlw⟩ ⟨hss'.le.trans hsw', hlw'⟩ (hpt hab)
        have hwI : w ∈ Ioo (0:ℝ) 1 := ⟨lt_of_lt_of_le hσ₀.1 hw.1, hw.2⟩
        have hwI' : w' ∈ Ioo (0:ℝ) 1 := ⟨lt_of_lt_of_le hσ₀.1 hw'.1, hw'.2⟩
        exact hφinj a' b' (hwa.trans ((h.mono.injOn hwI hwI' hcc).trans hwb.symm))
      · obtain ⟨w, -, -, hQa, -, hlw⟩ := hlate a' ha.1 ha1
        rw [hQa, hend b' hb1] at hab
        exact absurd hab (hptA _ hlw)
      · obtain ⟨w, -, -, hQb, -, hlw⟩ := hlate b' hb.1 hb1
        rw [hQb, hend a' ha1] at hab
        exact absurd hab.symm (hptA _ hlw)
      · exact Subtype.ext (ha1.trans hb1.symm)
    · rw [Set.disjoint_left]
      rintro z ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
      rw [hrunI a (hsub' ha), hrunI b (hsub hb)] at hab
      set a' : I := ⟨a, hsub' ha⟩
      set b' : I := ⟨b, hsub hb⟩
      have haσ : a' < σ := ha.2
      rcases lt_or_eq_of_le hb.2 with hb1 | hb1
      · obtain ⟨w, -, -, hQb, hsw, hlw⟩ := hlate b' hb.1 hb1
        have hsc : s < c w := lt_of_lt_of_le hss' hsw
        rcases hearly a' haσ with hQa | ⟨v, hv, -, hQa, hcv⟩
        · rw [hQa, hQb] at hab
          exact (hav _ hsc hlw).1 (hpt hab)
        · rw [hQa, hQb] at hab
          have hvI : v ∈ Ioo (0:ℝ) 1 := ⟨hv.1, hv.2.trans hσ₀.2⟩
          rcases le_or_gt (c v) s with hvs | hvs
          · exact (hav _ hsc hlw).2 _ hvs (hpt hab)
          · have := hinj ⟨hss'.le.trans hsw, hlw⟩ ⟨hvs.le, h.live v hvI⟩ (hpt hab)
            linarith
      · rw [hend b' hb1] at hab
        rcases hearly a' haσ with hQa | ⟨v, hv, -, hQa, -⟩
        · rw [hQa] at hab
          exact hptu hab.symm
        · rw [hQa] at hab
          have hvI : v ∈ Ioo (0:ℝ) 1 := ⟨hv.1, hv.2.trans hσ₀.2⟩
          exact hptA _ (h.live v hvI) hab.symm

/-- **The limit path of a ray from a seed that lands on the wall.** -/
theorem near_limit {u : ℂ} {γ : Ray} {y s : ℝ} (hu : u ∈ H)
    (hex : Exhausts (around hWin u) (exhauster (around hWin u)))
    (hc : Ray.consistent (exhauster (around hWin u)) γ)
    (hgeo : ∀ i, (γ i).geometricTo (Ray.endTime (around hWin u) γ i))
    (hsl : ∀ i, (γ i).simpleLiftTo (Ray.endTime (around hWin u) γ i))
    (hl : Ray.lands hWin u γ (realPt y)) (hf : Ray.fresh hWin u γ s)
    {S : Set ℂ} (hS : S ⊆ H)
    (hin : ∀ t, Ray.live (around hWin u) γ t → Ray.atPoint hWin u γ t ∈ S) :
    let α := Ray.limitPath hWin u γ
    α.start = pt u ∧ α.finish = pt (y : ℂ) ∧ α.openTrace ⊆ pt '' S ∧
      ∃ σ ∈ Ioo (0:ℝ) 1, InjOn α.run (Icc σ 1) ∧ Disjoint (α.run '' Ico 0 σ) (α.run '' Icc σ 1) := by
  intro α
  set V := around hWin u with hVdef
  set T : ℕ → ℝ := fun i => Ray.endTime V γ i with hTdef
  set A : ℝ → ℂ := fun t => Ray.atPoint hWin u γ t with hAdef
  obtain ⟨hmono, hstep⟩ := N27_1.mono_step_of_consistent hex hc
  have hag : ∀ n t, t ≤ T n → A t = (γ n).η t + u := by
    intro n t ht
    have hne : {m | t ≤ Ray.endTime V γ m}.Nonempty := ⟨n, ht⟩
    have hm := Nat.sInf_mem hne
    have hle : sInf {m | t ≤ Ray.endTime V γ m} ≤ n := Nat.sInf_le ht
    rw [hAdef]
    beta_reduce
    rw [N27_1.atPoint_eq_eta, ← hVdef, N27_1.eta_agree_of_step hmono hstep hle hm]
  have hηc : ∀ n, ContinuousOn (γ n).η (Iic (T n)) := fun n => (hgeo n).2.2.1
  have hAc : ∀ n, ContinuousOn A (Iic (T n)) := fun n =>
    ((hηc n).add continuousOn_const).congr fun t ht => hag n t ht
  have hstrict : ∀ n, T n < T (n+1) := by
    intro n
    refine lt_of_le_of_ne (hmono (Nat.le_succ n)) fun he => ?_
    have h1 := (hc n).1
    have h2 := (hc (n+1)).1
    have hmem : (γ n).η (T n) ∈ closure (points (exhauster V n)) := by
      have hcw : ContinuousWithinAt (γ n).η (Iio (T n)) (T n) :=
        ((hηc n) (T n) self_mem_Iic).mono Iio_subset_Iic_self
      exact hcw.mem_closure (by rw [closure_Iio]; exact self_mem_Iic) fun r hr => h1.2.1 r hr
    have hin' := (hex.1 n).2.2 hmem
    have h3 : (γ (n+1)).η (T n) = (γ n).η (T n) := hstep n _ le_rfl
    have h4 : (γ (n+1)).η (T (n+1)) ∉ points (exhauster V (n+1)) := h2.1
    rw [← he, h3] at h4
    exact h4 hin'
  have hbot : Tendsto A atBot (𝓝 u) := by
    have h1 : Tendsto (fun t => (γ 0).η t + u) atBot (𝓝 u) := by
      simpa using (hgeo 0).1.add_const u
    refine h1.congr' ?_
    filter_upwards [eventually_le_atBot (T 0)] with t ht
    exact (hag 0 t ht).symm
  have hland : ∀ ε : ℝ, 0 < ε → ∃ i, ∀ t, (∃ n, t ≤ T n) → T i < t →
      sdist (pt (A t)) (pt (y:ℂ)) < ε := fun ε hε => hl ε hε
  have hinA : ∀ t, (∃ n, t ≤ T n) → A t ∈ S := hin
  have hloc : ∀ a b : ℝ, a < b → (∀ t ∈ Icc a b, ∃ n, t ≤ T n) → ¬ ∀ t ∈ Icc a b, A t = A a := by
    intro a b hab hlive hcon
    obtain ⟨n, hn⟩ := hlive b ⟨hab.le, le_rfl⟩
    obtain ⟨l, hlc, hli, hle⟩ := hsl n
    have hη : ∀ t ∈ Icc a b, (γ n).η t = (γ n).η a := fun t ht => by
      have h1 := hag n t (ht.2.trans hn)
      have h2 := hag n a (hab.le.trans hn)
      have h3 := hcon t ht
      rw [h1, h2] at h3
      exact add_right_cancel h3
    have hsub : Icc a b ⊆ Iic (T n) := fun t ht => ht.2.trans hn
    have hex1 : ∀ t ∈ Icc a b, ∃ k : ℤ, l t = l a + k * (2 * (Real.pi : ℂ) * Complex.I) := by
      intro t ht
      refine Complex.exp_eq_exp_iff_exists_int.1 ?_
      rw [hle t (hsub ht), hle a (hsub ⟨le_rfl, hab.le⟩), hη t ht]
    have hcount : (l '' Icc a b).Countable := by
      refine (countable_range fun k : ℤ => l a + k * (2 * (Real.pi : ℂ) * Complex.I)).mono ?_
      rintro _ ⟨t, ht, rfl⟩
      obtain ⟨k, hk⟩ := hex1 t ht
      exact ⟨k, hk.symm⟩
    have hinj' : InjOn l (Icc a b) := hli.mono hsub
    have : (Icc a b).Countable :=
      Set.MapsTo.countable_of_injOn (mapsTo_image l _) hinj' hcount
    exact absurd (Cardinal.Real.Ioo_countable_iff.1 (this.mono Ioo_subset_Icc_self)) (not_le.2 hab)
  obtain ⟨hfl, hfi, hfa⟩ := hf
  have hs : ∃ n, s < T n := by
    obtain ⟨n, hn⟩ := hfl
    exact ⟨n+1, lt_of_le_of_lt hn (hstrict n)⟩
  have hav : ∀ t, s < t → (∃ n, t ≤ T n) → A t ≠ u ∧ ∀ r ≤ s, A t ≠ A r := by
    intro t ht hlt
    have h1 := hfa t ⟨ht.le, hlt⟩ ht
    have hfront : ∀ r ≤ s, A r ∈ (Ray.front hWin u γ s).finiteTrace ∧
        u ∈ (Ray.front hWin u γ s).finiteTrace := by
      intro r hr
      obtain ⟨n, hn⟩ := hfl
      have hn' : s ≤ T n := hn
      have hst : sInf {m | s ≤ Ray.endTime V γ m} ≤ n := Nat.sInf_le hn
      have hsm := Nat.sInf_mem (⟨n, hn⟩ : {m | s ≤ Ray.endTime V γ m}.Nonempty)
      set m := sInf {m | s ≤ Ray.endTime V γ m} with hmdef
      set G : ℝ → Sph := fun τ => if τ ≤ 0 then pt u else pt (A (s + Real.log τ)) with hGdef
      have hsn : s < T (n+1) := lt_of_le_of_lt hn' (hstrict n)
      have hptc : Continuous (pt : ℂ → Sph) := OnePoint.continuous_coe
      have hFc : ContinuousOn G I := by
        intro τ hτ
        rcases eq_or_lt_of_le hτ.1 with h0 | h0
        · subst h0
          have hlim : Tendsto G (𝓝[>] 0) (𝓝 (pt u)) := by
            have h1 : Tendsto (fun x => s + Real.log x) (𝓝[>] (0:ℝ)) atBot :=
              tendsto_atBot_add_const_left _ s Real.tendsto_log_nhdsGT_zero
            refine Tendsto.congr' ?_ ((hptc.tendsto u).comp (hbot.comp h1))
            filter_upwards [self_mem_nhdsWithin] with x hx
            exact (if_neg (not_le.2 (show (0:ℝ) < x from hx))).symm
          have h2 : ContinuousWithinAt G (Ici 0) 0 := by
            rw [← continuousWithinAt_Ioi_iff_Ici]
            unfold ContinuousWithinAt
            rw [show G 0 = pt u from if_pos le_rfl]
            exact hlim
          exact h2.mono fun x hx => hx.1
        · have hlog : s + Real.log τ < T (n+1) := by
            have := Real.log_nonpos hτ.1 hτ.2
            linarith
          have h1 : ContinuousAt (fun x => s + Real.log x) τ :=
            continuousAt_const.add (Real.continuousAt_log (ne_of_gt h0))
          have h2 : ContinuousAt (fun x => A (s + Real.log x)) τ :=
            ContinuousAt.comp (g := A) (f := fun x => s + Real.log x)
              ((hAc (n+1)).continuousAt (Iic_mem_nhds hlog)) h1
          have hca : ContinuousAt (fun x => pt (A (s + Real.log x))) τ :=
            hptc.continuousAt.comp h2
          refine (hca.congr ?_).continuousWithinAt
          filter_upwards [lt_mem_nhds h0] with x hx
          exact (if_neg (not_le.2 hx)).symm
      have hfr : Ray.front hWin u γ s = Curve.ofFun G := by
        set f0 : ℝ → Sph :=
          fun τ => if τ ≤ 0 then pt 0 else pt ((γ m).η (min s (s + Real.log τ))) with hf0
        have hfg : ∀ τ ∈ I, translate u (f0 τ) = G τ := by
          intro τ hτ
          rw [hf0, hGdef]
          beta_reduce
          split
          · change pt (0 + u) = pt u
            rw [zero_add]
          · have hlog := Real.log_nonpos hτ.1 hτ.2
            rw [min_eq_right (by linarith), hag m _ (le_trans (by linarith) hsm)]
            rfl
        have hfc : ContinuousOn f0 I := by
          refine ((N5_2.continuous_translate (-u)).comp_continuousOn hFc).congr fun τ hτ => ?_
          change f0 τ = translate (-u) (G τ)
          rw [← hfg τ hτ, translate_neg_translate]
        change (((γ m).absolute s).prefixTo s).map (translate u) = Curve.ofFun G
        have hpre : ((γ m).absolute s).prefixTo s = Curve.ofFun f0 := rfl
        rw [hpre, N5_2.map_ofFun hfc (N5_2.continuous_translate u)]
        exact ofFun_congr fun τ hτ => hfg τ hτ
      have htr : (Ray.front hWin u γ s).trace = G '' I := by
        rw [hfr]
        exact N5_2.trace_ofFun hFc
      constructor
      · change pt (A r) ∈ (Ray.front hWin u γ s).trace
        rw [htr]
        refine ⟨Real.exp (r - s), ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by linarith)⟩, ?_⟩
        change (if Real.exp (r - s) ≤ 0 then pt u else pt (A (s + Real.log (Real.exp (r - s))))) = pt (A r)
        rw [if_neg (not_le.2 (Real.exp_pos _)), Real.log_exp, add_sub_cancel]
      · change pt u ∈ (Ray.front hWin u γ s).trace
        rw [htr]
        exact ⟨0, ⟨le_rfl, zero_le_one⟩, if_pos le_rfl⟩
    refine ⟨fun he => h1 ?_, fun r hr he => h1 ?_⟩
    · change A t ∈ _
      rw [he]; exact (hfront s le_rfl).2
    · change A t ∈ _
      rw [he]; exact (hfront r hr).1
  have hinj : InjOn A {t | s ≤ t ∧ ∃ n, t ≤ T n} := hfi
  -- the two clocks
  have main : ∀ c : ℝ → ℝ, Clocked A T c →
      (∀ Q : ℝ → Sph, Q = whole u y A c → ContinuousOn Q I →
        directedLimit atTop (Ray.geometry hWin u γ) (Curve.ofFun Q)) →
      α.start = pt u ∧ α.finish = pt (y : ℂ) ∧ α.openTrace ⊆ pt '' S ∧
        ∃ σ ∈ Ioo (0:ℝ) 1, InjOn α.run (Icc σ 1) ∧ Disjoint (α.run '' Ico 0 σ) (α.run '' Icc σ 1) := by
    intro c hcl hlim
    have hQ := whole_continuous (y := y) (u := u) hcl hstrict hAc hbot hland
    have hd := hlim _ rfl hQ
    have hd' : directedLimit atTop (Ray.geometry hWin u γ) α :=
      Classical.epsilon_spec (p := fun c => directedLimit atTop (Ray.geometry hWin u γ) c) ⟨_, hd⟩
    have he : α = Curve.ofFun (whole u y A c) :=
      tendsto_nhds_unique ((CurveMeas.directedLimit_iff _ _).1 hd') ((CurveMeas.directedLimit_iff _ _).1 hd)
    rw [he]
    exact curve_facts hcl hQ hu hS hinA hloc hs hinj hav
  -- the stopped prefixes of the ray
  have hgeom : ∀ i (G : ℝ → Sph), ContinuousOn G I →
      (∀ τ ∈ I, G τ = if τ ≤ 0 then pt u else pt (A (T i + Real.log τ))) →
      Ray.geometry hWin u γ i = Curve.ofFun G := by
    intro i G hGc hG
    set f0 : ℝ → Sph := fun τ => if τ ≤ 0 then pt 0 else pt ((γ i).η (T i + Real.log τ)) with hf0
    have hfg : ∀ τ ∈ I, translate u (f0 τ) = G τ := by
      intro τ hτ
      rw [hG τ hτ, hf0]
      beta_reduce
      split
      · change pt (0 + u) = pt u
        rw [zero_add]
      · rename_i h0
        have hlog : Real.log τ ≤ 0 := Real.log_nonpos hτ.1 hτ.2
        rw [hag i _ (by linarith)]
        rfl
    have hfc : ContinuousOn f0 I := by
      refine ((N5_2.continuous_translate (-u)).comp_continuousOn hGc).congr fun τ hτ => ?_
      change f0 τ = translate (-u) (G τ)
      rw [← hfg τ hτ, translate_neg_translate]
    change ((γ i).prefixTo (T i)).map (translate u) = Curve.ofFun G
    have hpre : (γ i).prefixTo (T i) = Curve.ofFun f0 := rfl
    rw [hpre, N5_2.map_ofFun hfc (N5_2.continuous_translate u)]
    exact ofFun_congr fun τ hτ => hfg τ hτ
  by_cases hbdd : BddAbove (range T)
  · set L := ⨆ n, T n with hL
    have hTL : ∀ n, T n < L := fun n => lt_of_lt_of_le (hstrict n) (le_ciSup hbdd _)
    refine main (fun τ => L + Real.log τ) ?_ ?_
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact continuousOn_const.add (Real.continuousOn_log.mono fun τ hτ => ne_of_gt hτ.1)
      · intro a ha b _ hab
        have := Real.log_lt_log ha.1 hab
        linarith
      · exact tendsto_atBot_add_const_left _ L Real.tendsto_log_nhdsGT_zero
      · intro τ hτ
        have : L + Real.log τ < L := by
          have := Real.log_neg hτ.1 hτ.2; linarith
        obtain ⟨n, hn⟩ := exists_lt_of_lt_ciSup this
        exact ⟨n, hn.le⟩
      · intro n
        have h1 : Tendsto (fun τ => L + Real.log τ) (𝓝 1) (𝓝 L) := by
          have := (Real.continuousAt_log one_ne_zero).tendsto.const_add L
          rwa [Real.log_one, add_zero] at this
        exact (h1.mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds (hTL n))
      · rintro t ⟨n, hn⟩
        have htL : t < L := lt_of_le_of_lt hn (hTL n)
        refine ⟨Real.exp (t - L), ⟨Real.exp_pos _, Real.exp_lt_one_iff.2 (by linarith)⟩, ?_⟩
        beta_reduce
        rw [Real.log_exp]; ring
    · intro Q hQdef hQ
      set a : ℕ → ℝ := fun i => Real.exp (T i - L) with ha
      have ha0 : ∀ i, 0 < a i := fun i => Real.exp_pos _
      have ha1 : ∀ i, a i < 1 := fun i => Real.exp_lt_one_iff.2 (by linarith [hTL i])
      have hmaps : ∀ i, MapsTo (fun τ => a i * τ) I I := fun i τ hτ =>
        ⟨mul_nonneg (ha0 i).le hτ.1, mul_le_one₀ (ha1 i).le hτ.1 hτ.2⟩
      have hGc : ∀ i, ContinuousOn (fun τ => Q (a i * τ)) I := fun i =>
        hQ.comp (continuous_const.mul continuous_id).continuousOn (hmaps i)
      have hgi : ∀ i, Ray.geometry hWin u γ i = Curve.ofFun (fun τ => Q (a i * τ)) := by
        intro i
        refine hgeom i _ (hGc i) fun τ hτ => ?_
        rcases le_or_gt τ 0 with h0 | h0
        · have : τ = 0 := le_antisymm h0 hτ.1
          rw [if_pos h0, this, mul_zero, hQdef]
          exact if_pos le_rfl
        · have hm : a i * τ ∈ Ioo (0:ℝ) 1 :=
            ⟨mul_pos (ha0 i) h0, lt_of_le_of_lt (mul_le_of_le_one_right (ha0 i).le hτ.2) (ha1 i)⟩
          rw [if_neg (not_le.2 h0), hQdef, whole_mid hm, Real.log_mul (ha0 i).ne' h0.ne', ha]
          beta_reduce
          rw [Real.log_exp]
          congr 2
          ring
      have hTt : Tendsto T atTop (𝓝 L) := tendsto_atTop_ciSup hmono hbdd
      have hat : Tendsto a atTop (𝓝 1) := by
        have := (Real.continuous_exp.tendsto _).comp (hTt.sub_const L)
        rwa [sub_self, Real.exp_zero] at this
      change Tendsto (fun i => dist (Ray.geometry hWin u γ i) (Curve.ofFun Q)) atTop (𝓝 0)
      rw [Metric.tendsto_atTop]
      intro ε hε
      have huc : UniformContinuousOn Q I := isCompact_Icc.uniformContinuousOn_of_continuous hQ
      have hε' : 0 < ε / Real.pi := div_pos hε Real.pi_pos
      obtain ⟨δ, hδ, hQδ⟩ := Metric.uniformContinuousOn_iff_le.1 huc _ hε'
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hat δ hδ
      refine ⟨N, fun i hi => ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, hgi i]
      refine lt_of_le_of_lt (N8_4Fin.dist_ofFun (hGc i) hQ hε'.le fun τ hτ => ?_) ?_
      · refine hQδ _ (hmaps i hτ) _ hτ ?_
        have h1 := hN i hi
        rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith [ha1 i])] at h1
        rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg]
        · have : τ - a i * τ = (1 - a i) * τ := by ring
          rw [this]
          exact (mul_le_of_le_one_right (by linarith [ha1 i]) hτ.2).trans h1.le
        · have := mul_le_of_le_one_left hτ.1 (ha1 i).le
          linarith
      · have : Real.pi / 2 * (ε / Real.pi) = ε / 2 := by
          field_simp
        rw [this]
        linarith
  · have hTt : Tendsto T atTop atTop :=
      tendsto_atTop_atTop_of_monotone' hmono hbdd
    have hlive : ∀ t : ℝ, ∃ n, t ≤ T n := fun t => (hTt.eventually_ge_atTop t).exists
    refine main (fun τ => Real.log τ - Real.log (1 - τ)) ?_ ?_
    · refine ⟨?_, ?_, ?_, fun τ _ => hlive _, ?_, ?_⟩
      · refine (Real.continuousOn_log.mono fun τ hτ => ne_of_gt hτ.1).sub
          (Real.continuousOn_log.comp (continuousOn_const.sub continuousOn_id) fun τ hτ => ?_)
        exact ne_of_gt (show (0:ℝ) < 1 - τ by linarith [hτ.2])
      · intro p hp q hq hpq
        have h1 := Real.log_lt_log hp.1 hpq
        have h2 := Real.log_lt_log (show (0:ℝ) < 1 - q by linarith [hq.2])
          (show 1 - q < 1 - p by linarith)
        beta_reduce
        linarith
      · have h1 : Tendsto (fun τ => -Real.log (1 - τ)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
          have h2 : ContinuousAt (fun τ : ℝ => -Real.log (1 - τ)) 0 :=
            ((continuousAt_const.sub continuousAt_id).log (by norm_num)).neg
          have := h2.tendsto
          simp only [sub_zero, Real.log_one, neg_zero] at this
          exact this.mono_left nhdsWithin_le_nhds
        exact Real.tendsto_log_nhdsGT_zero.atBot_add h1
      · intro n
        have h1 : Tendsto (fun τ : ℝ => Real.log (1 - τ)) (𝓝[<] 1) atBot := by
          refine Real.tendsto_log_nhdsGT_zero.comp ?_
          refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
          · have h3 : Tendsto (fun τ : ℝ => 1 - τ) (𝓝 1) (𝓝 (1 - 1)) := tendsto_const_nhds.sub tendsto_id
            rw [sub_self] at h3
            exact h3.mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with τ hτ
            exact show (0:ℝ) < 1 - τ by linarith [show τ < 1 from hτ]
        have h2 : Tendsto Real.log (𝓝[<] 1) (𝓝 0) := by
          have := (Real.continuousAt_log one_ne_zero).tendsto
          rw [Real.log_one] at this
          exact this.mono_left nhdsWithin_le_nhds
        have h4 : Tendsto (fun τ => Real.log τ - Real.log (1 - τ)) (𝓝[<] 1) atTop :=
          h2.add_atTop (tendsto_neg_atBot_atTop.comp h1)
        exact h4.eventually_gt_atTop _
      · intro t _
        have he := Real.exp_pos t
        have h1 : (0:ℝ) < 1 + Real.exp t := by linarith
        refine ⟨Real.exp t / (1 + Real.exp t), ⟨div_pos he h1, (div_lt_one h1).2 (by linarith)⟩, ?_⟩
        have h2 : 1 - Real.exp t / (1 + Real.exp t) = (1 + Real.exp t)⁻¹ := by
          field_simp
          ring
        beta_reduce
        rw [h2, Real.log_div he.ne' h1.ne', Real.log_inv, Real.log_exp]
        ring
    · intro Q hQdef hQ
      set a : ℕ → ℝ := fun i => Real.exp (T i) with ha
      have ha0 : ∀ i, 0 ≤ a i := fun i => (Real.exp_pos _).le
      have hinf : Tendsto a atTop atTop := Real.tendsto_exp_atTop.comp hTt
      set P : RawCurve := ⟨fun t => Q t, hQ.comp_continuous continuous_subtype_val Subtype.prop⟩ with hP
      have hQP : Curve.ofFun Q = Curve.ofRaw P := N1_2.ofFun_eq_ofRaw fun t => rfl
      have hgi : ∀ i, Ray.geometry hWin u γ i = Curve.ofRaw (P.comp (N34_3.shrink (a i) (ha0 i))) := by
        intro i
        set G : ℝ → Sph := fun τ => Q (a i * τ / (1 + a i * τ)) with hG
        have hmaps : MapsTo (fun τ => a i * τ / (1 + a i * τ)) I I := fun τ hτ =>
          ((N34_3.shrink (a i) (ha0 i)) ⟨τ, hτ⟩).2
        have hGc : ContinuousOn G I := by
          refine hQ.comp (ContinuousOn.div (continuousOn_const.mul continuousOn_id)
            (continuousOn_const.add (continuousOn_const.mul continuousOn_id)) fun τ hτ => ?_) hmaps
          have := mul_nonneg (ha0 i) hτ.1
          exact ne_of_gt (show (0:ℝ) < 1 + a i * τ by linarith)
        have h1 : Ray.geometry hWin u γ i = Curve.ofFun G := by
          refine hgeom i G hGc fun τ hτ => ?_
          rcases le_or_gt τ 0 with h0 | h0
          · have : τ = 0 := le_antisymm h0 hτ.1
            rw [if_pos h0, hG, this]
            beta_reduce
            rw [mul_zero, zero_div, hQdef]
            exact if_pos le_rfl
          · have hp : 0 < a i * τ := mul_pos (Real.exp_pos _) h0
            have h1p : (0:ℝ) < 1 + a i * τ := by linarith
            have hm : a i * τ / (1 + a i * τ) ∈ Ioo (0:ℝ) 1 :=
              ⟨div_pos hp h1p, (div_lt_one h1p).2 (by linarith)⟩
            have h2 : 1 - a i * τ / (1 + a i * τ) = (1 + a i * τ)⁻¹ := by
              field_simp
              ring
            rw [if_neg (not_le.2 h0), hG]
            beta_reduce
            rw [hQdef, whole_mid hm]
            beta_reduce
            rw [h2, Real.log_div hp.ne' h1p.ne', Real.log_inv, sub_neg_eq_add,
              sub_add_cancel, Real.log_mul (Real.exp_pos _).ne' h0.ne', Real.log_exp]
        rw [h1]
        exact N1_2.ofFun_eq_ofRaw fun t => rfl
      rw [hQP, show Ray.geometry hWin u γ = fun i => Curve.ofRaw (P.comp (N34_3.shrink (a i) (ha0 i)))
        from funext hgi]
      exact N34_3.tendsto_shrink P ha0 hinf

/-- **The wall trial seen from the seed `i`.** With one flow height on the whole line, the ray
from `i` lands within distance one of the origin with positive probability, stays in the half
disk of radius two and a half, and is simple after a time which it never revisits. -/
theorem wall_near (q : ℝ) (hq : q ∈ Ioo (0:ℝ) 4) (c : ℝ) (hc : c = lam q ∨ c = -lam q) :
    0 < ((maximal (Seed.flow q 0 0) (around hWin Complex.I) (fun _ => c)).map Prod.fst)
      {γ | ∃ y : ℝ, |y - Complex.I.re| < Complex.I.im ∧ Ray.lands hWin Complex.I γ (realPt y) ∧
        let α := Ray.limitPath hWin Complex.I γ
        α.start = pt Complex.I ∧ α.finish = pt (y : ℂ) ∧
          α.openTrace ⊆ pt '' (H ∩ Metric.ball (Complex.I.re : ℂ) (5 / 2 * Complex.I.im)) ∧
          ∃ σ ∈ Ioo (0:ℝ) 1, InjOn α.run (Icc σ 1) ∧
            Disjoint (α.run '' Ico 0 σ) (α.run '' Icc σ 1)} := by
  have hk : flowing q := ⟨hq.1, hq.2⟩
  obtain ⟨e, he⟩ : ∃ e : Side, e.sign * lam q = c := by
    rcases hc with rfl | rfl
    · exact ⟨.right, one_mul _⟩
    · exact ⟨.left, neg_one_mul _⟩
  have htrial := (IGBlueprint.n27_1 q hk).1 e (Ioo (-1) 1) isOpen_Ioo ⟨by norm_num, by norm_num⟩
  unfold WallTrial at htrial
  beta_reduce at htrial
  rw [he] at htrial
  obtain ⟨B, -, hB, hBpos⟩ := htrial
  have h23 : N27_1.H23 := IGBlueprint.n23_1
  have hp := N27_1.flow_good' hk
  have hU := N27_1.properData_aroundI c
  have hex := N27_1.exhausts_exhauster N30_2Fin.h22 hp hU
  obtain ⟨-, hcons, hlaw⟩ := N27_1.maximal_spec N30_2Fin.h22 hp hU
  have hgeo := N27_1.SimpleLink.ae_geometricTo_of_exitLaws hlaw fun i =>
    N27_1.exitJoint_spec N30_2Fin.h22 hp hU (hex.1 i).1
  have hsl := N27_1.FreshLift.ae_simpleLift_stages N30_2Fin.h22 h23 hp
    (show (Seed.flow q 0 0).q < 4 from hk.2) hU
  refine lt_of_lt_of_le hBpos ((measure_mono_ae ?_).trans
    (Measure.le_map_apply measurable_fst.aemeasurable _))
  filter_upwards [hcons, hgeo, hsl] with y hc' hg hs hyB
  obtain ⟨hR, ⟨s, hf⟩, x, hx, -, hl, -⟩ := hB hyB
  have hin : ∀ t, Ray.live (around hWin Complex.I) y.1 t →
      Ray.atPoint hWin Complex.I y.1 t ∈ H ∩ Metric.ball 0 (5 / 2) := by
    intro t ht
    obtain ⟨hmono, hstep⟩ := N27_1.mono_step_of_consistent hex hc'
    have h1 := N27_1.FreshClear.atPoint_mem hex hc' hg ht
    have h2 := N27_1.FreshClear.norm_lt_of_rangeAt hmono hstep hg hR ht
    have h3 := N27_1.mem_aroundI.1 h1
    simp at h3
    refine ⟨show 0 < (Ray.atPoint hWin Complex.I y.1 t).im by linarith, ?_⟩
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  have hI : Complex.I ∈ H := show (0:ℝ) < Complex.I.im by simp
  refine ⟨x, ?_, hl, ?_⟩
  · rw [Complex.I_re, Complex.I_im, sub_zero, abs_lt]
    exact hx
  · have h := near_limit (S := H ∩ Metric.ball 0 (5 / 2)) hI hex hc' hg hs hl hf inter_subset_left hin
    simp only [Complex.I_re, Complex.I_im, Complex.ofReal_zero, mul_one]
    exact h

end IGBlueprint.Lib.N78_1

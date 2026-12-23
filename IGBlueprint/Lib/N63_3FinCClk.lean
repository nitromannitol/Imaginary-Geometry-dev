import IGBlueprint.Lib.N63_3FinCFld
import IGBlueprint.Lib.N62_8FinDetFol

/-!
# Node 63.3: the clocks at a landing

`match_small`: the change of time between two parametrizations of one curve starts at `0`. `cap_clock`: the passage in the cap on the clock of the sample, near the
start. **`cap_out`**: after the landing the passage runs along the launch.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N63_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N4_3Rep
open IGBlueprint.Lib.N28_2Fin (IsPath)

theorem match_small {p q : RawCurve} (h : Curve.ofRaw p = Curve.ofRaw q) {u₀ u₁ : unitInterval} (hp : p u₀ ≠ p 0) (hq : q u₁ ≠ q 0) :
    ∃ S : unitInterval → unitInterval, Monotone S ∧ (∀ u, q (S u) = p u) ∧ ∃ ε > (0 : ℝ), ∀ u : unitInterval, (u : ℝ) < ε → S u ≤ u₁ := by
  have hLp : 0 < Curve.clock p 1 := N6_3.clock_pos_of_ne hp
  have hLq : 0 < Curve.clock q 1 := N6_3.clock_pos_of_ne hq
  have h0 : 0 < Phi q u₁ := lt_of_le_of_ne (Phi q u₁).2.1 fun e => hq (by
    have e' : Phi q u₁ = Phi q 0 := by rw [Phi_zero q hLq]; exact e.symm
    rw [← N1_1.rep_ofRaw_Phi hLq, e', N1_1.rep_ofRaw_Phi hLq])
  refine ⟨fun u => sec q hLq (Phi p u), fun u v huv => ?_, fun u => ?_, ?_⟩
  · have h1 := Phi_mono p huv
    rcases h1.eq_or_lt with h2 | h2
    · dsimp only; rw [h2]
    · by_contra hn
      have h3 := Phi_mono q (not_le.1 hn).le
      rw [Phi_sec, Phi_sec] at h3
      exact absurd h2 (not_lt.2 h3)
  · rw [← N1_1.rep_ofRaw_Phi hLq, Phi_sec, ← h, N1_1.rep_ofRaw_Phi hLp]
  · have h1 : ∀ᶠ u in 𝓝 (0 : unitInterval), Phi p u < Phi q u₁ :=
      (Phi_continuous p).continuousAt.eventually_lt continuousAt_const (by rw [Phi_zero p hLp]; exact h0)
    obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
    refine ⟨ε, hε, fun u hu => ?_⟩
    have h3 := h2 u (by rw [mem_ball, Subtype.dist_eq, Real.dist_eq]; show |(u : ℝ) - 0| < ε; rwa [sub_zero, abs_of_nonneg u.2.1])
    by_contra hn
    have h4 := Phi_mono q (not_le.1 hn).le
    rw [Phi_sec] at h4
    exact absurd h3 (not_lt.2 h4)

/-- **The passage in the cap on the clock of the sample.** -/
theorem cap_clock {R : RecordCap} {C : Passage} {c : Curve} {t₁ : ℝ} (hr : R.chart.r = 2)
    (hc : ContinuousOn R.chart.f (closure (halfDisk 2))) (hi : InjOn R.chart.f (closure (halfDisk 2)))
    (hlt : R.incoming < R.finish) (hCc : ContinuousOn C.pos (Icc R.incoming R.finish)) (h0 : R.chart.f 0 = C.pos R.incoming)
    (hin : ∀ v ∈ Icc R.incoming R.finish, ∃ z ∈ closure (halfDisk 2), R.chart.f z = C.pos v)
    (hfin : ∃ z ∈ closure (halfDisk 2), ‖z‖ = 1 ∧ R.chart.f z = C.pos R.finish)
    (h : R.segment C = c.through (outerCircle 1)) (ht : t₁ ∈ Ioo (0 : ℝ) 1) (hne : c.run t₁ ≠ c.run 0) :
    ∃ v₁ ∈ Ioc R.incoming R.finish, ∃ T₁ : ℝ → ℝ, MonotoneOn T₁ (Icc R.incoming v₁) ∧ ∀ v ∈ Icc R.incoming v₁, T₁ v ∈ Icc 0 t₁ ∧
      c.run (T₁ v) = pt (R.chart.inv (C.pos v)) := by
  have hie := N36_1Fin.inv_eq R.chart hr hi
  have hicc := N36_1Fin.inv_cont R.chart hr hc hi
  set L := R.finish - R.incoming with hL
  have hL0 : 0 < L := sub_pos.2 hlt
  have hv : ∀ u ∈ Icc (0 : ℝ) 1, R.incoming + u * L ∈ Icc R.incoming R.finish := fun u hu =>
    ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
  have hpc : ContinuousOn (fun u : ℝ => R.chart.inv (C.pos (R.incoming + u * L))) (Icc 0 1) :=
    hicc.comp (hCc.comp (by fun_prop) hv) fun u hu => by
      obtain ⟨z, hz, he⟩ := hin _ (hv u hu); exact ⟨z, hz, he⟩
  let p : RawCurve := ⟨fun u => pt (R.chart.inv (C.pos (R.incoming + u * L))),
    OnePoint.continuous_coe.comp (hpc.comp_continuous continuous_subtype_val fun u => u.2)⟩
  set t₀ := c.firstTime (outerCircle 1) with ht₀
  have ht₀m : t₀ ∈ Icc (0 : ℝ) 1 := by
    have hbd : BddBelow (insert (1 : ℝ) {t ∈ unitInterval | c.run t ∈ outerCircle 1}) :=
      ⟨0, by rintro x (rfl | hx); exacts [zero_le_one, hx.1.1]⟩
    exact ⟨le_csInf ⟨1, mem_insert _ _⟩ (by rintro x (rfl | hx); exacts [zero_le_one, hx.1.1]), csInf_le hbd (mem_insert _ _)⟩
  let q : RawCurve := ⟨fun u => c.run (0 + (t₀ - 0) * u), (N17_2Window.continuous_run c).comp (by fun_prop)⟩
  have e1 : R.segment C = Curve.ofRaw p := N17_2Chart.ofFun_eq fun u => rfl
  have e2 : c.through (outerCircle 1) = Curve.ofRaw q :=
    N17_2Chart.ofFun_eq (p := q) (F := fun u => c.run (0 + (t₀ - 0) * u)) fun u => rfl
  have hp0 : p 1 ≠ p 0 := fun he => by
    have h1 : R.chart.inv (C.pos (R.incoming + (1 : ℝ) * L)) = R.chart.inv (C.pos (R.incoming + (0 : ℝ) * L)) := N62_8Fin.pt_inj he
    obtain ⟨z, hz, hz1, hzf⟩ := hfin
    rw [zero_mul, add_zero, one_mul, show R.incoming + L = R.finish by rw [hL]; ring, ← hzf, ← h0, hie z hz,
      hie 0 N36_1Fin.zero_mem_cap] at h1
    rw [h1, norm_zero] at hz1
    exact zero_ne_one hz1
  obtain ⟨S, hS, hS', ε, hε, hSε⟩ : ∃ S : unitInterval → unitInterval, Monotone S ∧ (∀ u, q (S u) = p u) ∧ ∃ ε > (0 : ℝ), ∀ u : unitInterval, (u : ℝ) < ε → t₀ * S u ≤ t₁ := by
    rcases le_total t₀ t₁ with h2 | h2
    · obtain ⟨S, h3, h4⟩ := N62_8Fin.exists_match (e1.symm.trans (h.trans e2)) hp0
      exact ⟨S, h3, h4, 1, one_pos, fun u _ => (mul_le_of_le_one_right ht₀m.1 (S u).2.2).trans h2⟩
    · have h0 : 0 < t₀ := ht.1.trans_le h2
      have hm : t₁ / t₀ ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg ht.1.le h0.le, (div_le_one h0).2 h2⟩
      obtain ⟨S, h3, h4, ε, hε, h5⟩ := match_small (e1.symm.trans (h.trans e2)) hp0 (u₁ := ⟨t₁ / t₀, hm⟩) (fun e => hne (by
        have e' : c.run (0 + (t₀ - 0) * (t₁ / t₀)) = c.run (0 + (t₀ - 0) * (0 : ℝ)) := e
        rwa [sub_zero, zero_add, mul_div_cancel₀ _ h0.ne', mul_zero, zero_add] at e'))
      refine ⟨S, h3, h4, ε, hε, fun u hu => ?_⟩
      have h6 : (S u : ℝ) ≤ t₁ / t₀ := h5 u hu
      calc t₀ * S u ≤ t₀ * (t₁ / t₀) := mul_le_mul_of_nonneg_left h6 h0.le
        _ = t₁ := mul_div_cancel₀ _ h0.ne'
  have hu : ∀ v ∈ Icc R.incoming R.finish, (v - R.incoming) / L ∈ Icc (0 : ℝ) 1 := fun v hv =>
    ⟨div_nonneg (sub_nonneg.2 hv.1) hL0.le, (div_le_one hL0).2 (by linarith [hv.2])⟩
  have hm : 0 < min L (ε * L / 2) := lt_min hL0 (by positivity)
  have hsub : Icc R.incoming (R.incoming + min L (ε * L / 2)) ⊆ Icc R.incoming R.finish :=
    Icc_subset_Icc_right (by linarith [min_le_left L (ε * L / 2)])
  refine ⟨R.incoming + min L (ε * L / 2), ⟨by linarith, by linarith [min_le_left L (ε * L / 2)]⟩,
    fun v => t₀ * S (projIcc 0 1 zero_le_one ((v - R.incoming) / L)), fun v hv v' hv' hvv => ?_, fun v hv' => ⟨?_, ?_⟩⟩
  · exact mul_le_mul_of_nonneg_left (hS (monotone_projIcc _ (by gcongr))) ht₀m.1
  · have h1 := (S (projIcc 0 1 zero_le_one ((v - R.incoming) / L))).2
    refine ⟨mul_nonneg ht₀m.1 h1.1, hSε _ ?_⟩
    rw [projIcc_of_mem zero_le_one (hu v (hsub hv'))]
    show (v - R.incoming) / L < ε
    rw [div_lt_iff₀ hL0]
    have h2 : 0 < ε * L := by positivity
    linarith [hv'.2, min_le_right L (ε * L / 2)]
  · have hv := hsub hv'
    have h1 := hS' (projIcc 0 1 zero_le_one ((v - R.incoming) / L))
    have h2 : c.run (0 + (t₀ - 0) * S (projIcc 0 1 zero_le_one ((v - R.incoming) / L))) =
      pt (R.chart.inv (C.pos (R.incoming + (projIcc 0 1 zero_le_one ((v - R.incoming) / L) : ℝ) * L))) := h1
    rw [zero_add, sub_zero, projIcc_of_mem zero_le_one (hu v hv)] at h2
    dsimp only
    rw [projIcc_of_mem zero_le_one (hu v hv), h2]
    dsimp only
    rw [div_mul_cancel₀ _ hL0.ne', add_sub_cancel]

variable {k x₀ s' t' e₀ t₁ : ℝ} {V : Window} {A C : Passage} {Z : ℝ → ℂ} {F M : SphereMap} {c : Side} {R : RecordCap} {T G : ℂ → ℂ} {c₁ c₂ : Curve} {σ : ℝ → ℝ}

/-- **After the landing the passage runs along the launch.** -/
theorem cap_out {e : Side} (hC : IsPath C) (hi : R.incident V A C s' t' e) (D : Cpd Z x₀ c F t' R T) (hseg : R.segment C = c₁.through (outerCircle 1))
    (hG : Gm G e₀) (hM : ∀ z ∈ ball (0 : ℂ) e₀, 0 ≤ z.im → M (pt (G z)) = pt (T z)) (hc₂ : InjOn c₂.run (Ico 0 1)) (h0₂ : c₂.run 0 = pt 0)
    (ht : t₁ ∈ Ioo (0 : ℝ) 1) (σ0 : σ 0 = 0) (σc : ContinuousOn σ (Icc 0 t₁)) (σm : StrictMonoOn σ (Icc 0 t₁)) (σr : MapsTo σ (Icc 0 t₁) (Ico 0 1))
    (σa : ∀ u ∈ Icc 0 t₁, ∃ z : ℂ, 0 ≤ z.im ∧ ‖z‖ < e₀ ∧ c₁.run u = pt z ∧ c₂.run (σ u) = pt (G z)) (hne : c₁.run t₁ ≠ pt 0) :
    Out (Ps C) (fun u => F (M (c₂.run u))) t' 0 := by
  obtain ⟨i1, -, -, ⟨-, ⟨-, c1'⟩, -, -⟩, -, iI, ⟨x, y, ⟨-, f1, f2, -, -, -, f3, -⟩, -⟩, -, i7, i8⟩ := hi
  have hat := D.at_
  rw [i1] at f1 f2
  have hie := N36_1Fin.inv_eq R.chart i1 f2
  have hicc := N36_1Fin.inv_cont R.chart i1 f1 f2
  have hz1 : ∀ v ∈ Icc R.incoming R.finish, ∃ z ∈ closure (halfDisk 2), ‖z‖ ≤ 1 ∧ R.chart.f z = C.pos v := fun v hv => by
    rcases hv.2.lt_or_eq with h1 | h1
    · obtain ⟨z, hz, he⟩ := i7 v ⟨hv.1, h1⟩
      have h2 := (mem_ball_zero_iff.1 hz.2).le
      exact ⟨z, N62_8Fin.norm_le_cap hz.1 h2, h2, he⟩
    · obtain ⟨z, hz, he⟩ := i8
      have h2 : ‖z‖ ≤ 1 := (mem_sphere_zero_iff_norm.1 hz.2).le
      exact ⟨z, N62_8Fin.norm_le_cap hz.1 h2, h2, by rw [h1]; exact he⟩
  have hcC : ContinuousOn C.pos (Icc R.incoming R.finish) := hC.cont.mono iI
  have h0I : (0 : ℝ) ∈ Icc 0 t₁ := ⟨le_rfl, ht.1.le⟩
  have h10 : c₁.run 0 = pt 0 := by
    obtain ⟨z, -, z2, z3, z4⟩ := σa 0 h0I
    rw [σ0, h0₂, ← hG.zero] at z4
    rw [z3, hG.inj (mem_ball_zero_iff.2 z2) (mem_ball_self hG.pos) (N62_8Fin.pt_inj z4).symm]
  have hci : InjOn c₁.run (Icc 0 t₁) := fun u hu v hv huv => by
    obtain ⟨z, -, -, z3, z4⟩ := σa u hu
    obtain ⟨w, -, -, w3, w4⟩ := σa v hv
    rw [z3, w3] at huv
    refine σm.injOn hu hv (hc₂ (σr hu) (σr hv) ?_)
    rw [z4, w4, N62_8Fin.pt_inj huv]
  have hlt : R.incoming < R.finish := by rw [hat]; exact c1'
  obtain ⟨v₁, hv₁, T₁, m1, m2⟩ := cap_clock i1 f1 f2 hlt hcC f3 (fun v hv => by
      obtain ⟨z, h1, -, h2⟩ := hz1 v hv; exact ⟨z, h1, h2⟩)
    (by obtain ⟨z, hz, he⟩ := i8
        have h2 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1 hz.2
        exact ⟨z, N62_8Fin.norm_le_cap hz.1 h2.le, h2, he⟩) hseg ht (by rw [h10]; exact hne)
  rw [hat] at hv₁ m1 m2 hcC hz1 f3 iI
  set W : ℝ → ℂ := fun v => R.chart.inv (C.pos v) with hW
  have hWm : ∀ v ∈ Icc t' R.finish, W v ∈ closure (halfDisk 2) ∧ R.chart.f (W v) = C.pos v := fun v hv => by
    obtain ⟨z, h1, -, h2⟩ := hz1 v hv
    have h3 : W v = z := by simp only [hW]; rw [← h2, hie z h1]
    rw [h3]; exact ⟨h1, h2⟩
  have htI : t' ∈ Icc t' R.finish := ⟨le_rfl, c1'.le⟩
  obtain ⟨e, he, -, -, e3, -⟩ := hC.arc t' (iI htI)
  set v₂ := min v₁ (t' + e) with hv₂
  have htv : t' < v₂ := lt_min hv₁.1 (by linarith)
  have hsub : Icc t' v₂ ⊆ Icc t' v₁ := Icc_subset_Icc_right (min_le_left _ _)
  have hsub1 : Icc t' v₂ ⊆ Icc t' R.finish := hsub.trans (Icc_subset_Icc_right hv₁.2)
  have hsub' : Icc t' v₂ ⊆ Icc (t' - e) (t' + e) := fun v hv => ⟨by linarith [hv.1], hv.2.trans (min_le_right _ _)⟩
  have h2I : v₂ ∈ Icc t' v₂ := ⟨htv.le, le_rfl⟩
  have hWc : ContinuousOn W (Icc t' v₂) := hicc.comp (hcC.mono hsub1) fun v hv => ⟨W v, hWm v (hsub1 hv)⟩
  have hWi : InjOn W (Icc t' v₂) := fun v hv v' hv' hvv =>
    e3 (hsub' hv) (hsub' hv') (by rw [← (hWm v (hsub1 hv)).2, ← (hWm v' (hsub1 hv')).2, hvv])
  have hT2 := (m2 v₂ (hsub h2I)).1
  have hI : Icc 0 (T₁ v₂) ⊆ Icc 0 t₁ := Icc_subset_Icc_right hT2.2
  have hc₁v : ∀ u ∈ Icc 0 t₁, c₁.run u = pt (value (c₁.run u)) := fun u hu => by
    obtain ⟨z, -, -, z3, -⟩ := σa u hu
    rw [z3]; rfl
  obtain ⟨κ, κc, κm, κ0, κ1, κe⟩ := N28_2Fin.follow_of_subset (β := fun u => value (c₁.run u)) htv hT2.1 hWc
    (vl_cont (N60_4Fin.run_cont c₁).continuousOn fun u hu => hc₁v u (hI hu)) hWi (fun u hu v hv huv => hci (hI hu) (hI hv) (by
      rw [hc₁v u (hI hu), hc₁v v (hI hv)]; exact congrArg pt huv)) (by
      show R.chart.inv (C.pos t') = value (c₁.run 0)
      rw [h10, ← f3, hie 0 N36_1Fin.zero_mem_cap]; rfl)
    fun v hv => ⟨T₁ v, ⟨(m2 v (hsub hv)).1.1, m1 (hsub hv) (hsub h2I) hv.2⟩, by show value (c₁.run (T₁ v)) = W v; rw [(m2 v (hsub hv)).2]; rfl⟩
  have hκ : MapsTo κ (Icc t' v₂) (Icc 0 t₁) := fun v hv =>
    ⟨by rw [← κ0]; exact κm.monotoneOn ⟨le_rfl, htv.le⟩ hv hv.1, (κm.monotoneOn hv h2I hv.2).trans (κ1.trans hT2.2)⟩
  refine ⟨v₂, htv, σ (κ v₂), σ ∘ κ, σc.comp κc hκ, σm.comp κm hκ, by rw [Function.comp, κ0, σ0], rfl, fun v hv => ?_⟩
  obtain ⟨z, z1, z2, z3, z4⟩ := σa _ (hκ hv)
  have h5 : z = W v := by rw [← κe v hv, z3]; rfl
  have h6 := hWm v (hsub1 hv)
  show pt (C.pos v) = F (M (c₂.run (σ (κ v))))
  rw [z4, hM z (mem_ball_zero_iff.2 z2) z1, h5, (D.coord _ h6.1).2, h6.2]

end IGBlueprint.Lib.N63_3Fin

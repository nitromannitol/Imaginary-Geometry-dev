import IGBlueprint.Lib.N27_4FinScene

/-!
# Node 27.4: every contact lies in a small cap

`landings`: landings accumulate at a real visit that is not itself one. `Scene.cover`: every contact
of the two lines is seen in arbitrarily small caps, either at the first contact or at a landing.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_4Fin

open IGBlueprint IGBlueprint.Lib.N42_1Fin
open QuantumZipper (Hbar)

variable {e : Side} {w : Word} {a : Stage}

/-- The strand is not real on an interval of time. -/
theorem not_real (h : Reg w a) (hl : a.life = ⊤)
    (thin : ∀ t : ℝ≥0, 0 < t → ∀ x : ℚ, a.η t ≠ ((x : ℝ) : ℂ)) {t₁ T : ℝ≥0} (h1 : t₁ < T) :
    ∃ t ∈ Ioo t₁ T, (a.η t).im ≠ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨x, hx1, hx2⟩ := exists_between h1
  obtain ⟨y, hy1, hy2⟩ := exists_between hx2
  have hc : ContinuousOn (fun t => (a.η t).re) (uIcc x y) :=
    (Complex.continuous_re.comp h.cont).continuousOn
  have hr : ∀ t ∈ Icc x y, a.η t = ((a.η t).re : ℂ) := fun t ht =>
    Complex.ext (Complex.ofReal_re _).symm
      ((hcon t ⟨hx1.trans_le ht.1, ht.2.trans_lt hy2⟩).trans (Complex.ofReal_im _).symm)
  have hne : (a.η x).re ≠ (a.η y).re := fun h2 => by
    have h3 : a.η x = a.η y := by
      rw [hr x ⟨le_rfl, hy1.le⟩, hr y ⟨hy1.le, le_rfl⟩, h2]
    exact hy1.ne (h.inj (show (x : ℝ≥0∞) ≤ a.life by rw [hl]; exact le_top)
      (show (y : ℝ≥0∞) ≤ a.life by rw [hl]; exact le_top) h3)
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (min_lt_max.2 hne)
  obtain ⟨t, ht, h4⟩ := intermediate_value_uIcc hc ⟨hq1.le, hq2.le⟩
  rw [uIcc_of_le hy1.le] at ht
  refine thin t (bot_le.trans_lt (hx1.trans_le ht.1)) q ?_
  rw [hr t ht]; exact congrArg _ h4

theorem landings (h : Reg w a) (hl : a.life = ⊤) (he : ∀ t, ∀ x ∈ e.ray, a.η t ≠ (x : ℂ))
    (thin : ∀ t : ℝ≥0, 0 < t → ∀ x : ℚ, a.η t ≠ ((x : ℝ) : ℂ)) {T r₀ : ℝ≥0} (hr₀ : r₀ < T)
    (him : (a.η T).im = 0) : ∃ r, r₀ < r ∧ r ≤ T ∧ NewRecord a e.opp r ∧
      ∃ u < r, ∀ v ∈ Ioo u r, (a.η v).im ≠ 0 := by
  obtain ⟨u, hu, hu0⟩ := not_real h hl thin hr₀
  let S : Set ℝ≥0 := {t | u ≤ t ∧ (a.η t).im = 0}
  have hS : IsClosed S := isClosed_Ici.inter
    (isClosed_eq (Complex.continuous_im.comp h.cont) continuous_const)
  have hSn : S.Nonempty := ⟨T, hu.2.le, him⟩
  have hr := hS.csInf_mem hSn (OrderBot.bddBelow S)
  have hur : u < sInf S := lt_of_le_of_ne hr.1 fun h1 => hu0 (by rw [h1]; exact hr.2)
  have hr0 : 0 < sInf S := bot_le.trans_lt hur
  refine ⟨sInf S, hu.1.trans hur, csInf_le (OrderBot.bddBelow S) ⟨hu.2.le, him⟩, ?_, u, hur,
    fun v hv h1 => absurd (csInf_le (OrderBot.bddBelow S) (show v ∈ S from ⟨hv.1.le, h1⟩)) (not_le.2 hv.2)⟩
  obtain ⟨s, hs⟩ := N2_8.exists_record h.gen.1 h.fr.1 h.zero h.inj hr0
    (by rw [hl]; exact le_top) hr.2
  have h1 : a.η (sInf S) = ((a.η (sInf S)).re : ℂ) :=
    Complex.ext (Complex.ofReal_re _).symm (hr.2.trans (Complex.ofReal_im _).symm)
  have h2 : s ≠ e := fun h3 => he _ _ (h3 ▸ hs.2.1) h1
  have h3 : s = e.opp := by cases s <;> cases e <;> simp_all [Side.opp]
  rwa [h3] at hs

variable {Γ Δ : ℝ≥0 → ℂ} {xb : ℝ} {W : ℂ → ℂ} {α : ℂ → ℝ} {s₀ t₀ : ℝ≥0} {ρ : ℝ≥0 → ℝ≥0}

theorem Scene.cover (h : Scene e Γ Δ xb W α s₀ t₀ w a ρ) (hb : ∀ r, 0 < r → NewRecord a e.opp r →
      (∃ u < r, ∀ v ∈ Ioo u r, (a.η v).im ≠ 0) → ∃ b, Later a r b) {s t : ℝ≥0}
    (hst : Γ s = Δ t) {ε : ℝ} (hε : 0 < ε) :
    ∃ c₀ > 0, ∀ c, 0 < c → c ≤ c₀ →
      ((∀ z ∈ Hbar, ‖z‖ ≤ 2 * c → ‖W z - Γ s‖ < ε) ∧ ∃ r', t = ρ r' ∧ ∀ v ≤ r', ‖a.η v‖ < c) ∨
      ∃ r > 0, NewRecord a e.opp r ∧ (∃ u < r, ∀ v ∈ Ioo u r, (a.η v).im ≠ 0) ∧
        (∀ z ∈ Hbar, ‖z‖ ≤ 2 * c → ‖W (zipMap a r z) - Γ s‖ < ε) ∧
        ∀ b, Later a r b → ∃ r', t = ρ (r + r') ∧ ∀ v ≤ r', ‖b.η v‖ < c := by
  have hall : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ a.life := fun t => by rw [h.life]; exact le_top
  have h0b : (0 : ℂ) ∈ Hbar := by simpa using real_mem_Hbar 0
  have hηb := reg_bar h.reg h.life
  have hf := h.first s t hst
  obtain ⟨T, hT⟩ := h.onto t hf.2
  obtain ⟨V, hV0, hV⟩ := h.wedge.clock
  have hP : W (a.η T) = Γ s := by rw [h.read, hT, hst]
  obtain ⟨δ, hδ, hWδ⟩ := Metric.continuousWithinAt_iff.1 (h.wedge.plate.cont _ (hηb T)) ε hε
  rcases eq_or_lt_of_le (bot_le : 0 ≤ T) with h1 | h1
  · refine ⟨δ / 3, by positivity, fun c hc hc1 => Or.inl ⟨fun z hz hzn => ?_, T, hT.symm, fun v hv => ?_⟩⟩
    · have h2 := hWδ hz (by
        rw [← h1, show a.η ⊥ = 0 from h.reg.gen.1.1, dist_zero_right]; linarith)
      rwa [hP, dist_eq_norm] at h2
    · have h2 : v = ⊥ := le_antisymm (hv.trans h1.ge) bot_le
      rw [h2, show a.η ⊥ = 0 from h.reg.gen.1.1, norm_zero]; exact hc
  -- the visited point is real
  have hreal : ∃ y : ℝ, a.η T = (y : ℂ) := by
    have h2 : rim e Γ Δ s₀ t₀ xb (-(s - s₀)) = Γ s := rim_neg s hf.1
    rw [← V.apply_symm_apply (-((s : ℝ) - s₀)), ← hV, ← hP] at h2
    exact ⟨_, (bank_inj h.wedge.bank (real_mem_Hbar _) (hηb T) h2).symm⟩
  obtain ⟨y, hy⟩ := hreal
  have him : (a.η T).im = 0 := by rw [hy, Complex.ofReal_im]
  have hn : NewRecord a e.opp T := by
    obtain ⟨s', hs⟩ := N2_8.exists_record h.reg.gen.1 h.reg.fr.1 h.reg.zero h.reg.inj h1 (hall T) him
    have h2 : s' ≠ e := fun h3 => h.miss T _ (h3 ▸ hs.2.1) (by rw [hy, Complex.ofReal_re])
    have h3 : s' = e.opp := by cases s' <;> cases e <;> simp_all [Side.opp]
    rwa [h3] at hs
  obtain ⟨ρ₁, hρ₁, hsm⟩ := landing_small h.reg h.life h1 hn h.miss (half_pos hδ)
  refine ⟨ρ₁ / 2, by positivity, fun c hc hc1 => Or.inr ?_⟩
  obtain ⟨r₀, hr₀, hr⟩ := hsm c hc
  obtain ⟨r, hr1, hr2, hr3, hr4⟩ := landings h.reg h.life h.miss h.thin hr₀ him
  have hr0 : 0 < r := bot_le.trans_lt hr1
  have hF := landing_map h.reg hr0 (hall r) hr3
  have hbk : ∀ b, Later a r b → ∀ t > 0, ∃ y ≥ |(a.η r).re|,
      zipMap a r ((-(e.sign * t) : ℝ) : ℂ) = ((-(e.sign * y) : ℝ) : ℂ) := by
    intro b hb' t ht
    obtain ⟨s₁, hv⟩ := h.view hr0 hr3 hb'
    exact hv.wedge.bank_real h.mono.monotone h.read hv.meet hF ht
  obtain ⟨b₀, hb₀⟩ := hb r hr0 hr3 hr4
  refine ⟨r, hr0, hr3, hr4, fun z hz hzn => ?_, fun b hb' => ⟨T - r, ?_, fun v hv => ?_⟩⟩
  · have h2 := (hr r hr1 hr2 hr3 (hbk b₀ hb₀) b₀ hb₀).1 z hz (by linarith)
    have h3 := hWδ (hF.plate.maps hz) (by rw [dist_eq_norm]; linarith)
    rwa [hP, dist_eq_norm] at h3
  · rw [add_tsub_cancel_of_le hr2, hT]
  · refine (hr r hr1 hr2 hr3 (hbk b hb') b hb').2 v ?_
    calc r + v ≤ r + (T - r) := by gcongr
      _ = T := add_tsub_cancel_of_le hr2

end IGBlueprint.Lib.N27_4Fin

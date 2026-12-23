import IGBlueprint.Lib.N62_8FinAsm

/-!
# Node 62.8: the frozen statement from the steps
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N62_8Fin

open IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N27_3Fin

variable {d : Receiver} {a b A C : Passage} {U : Window} {k θ q t u : ℝ}

/-- The clock of the wall for a passage which follows the wall. -/
theorem wall_push (hx : t ∈ d.base) {ρ : ℝ → ℝ}
    (r1 : ContinuousOn ρ d.base) (r2 : StrictMonoOn (fun x => d.s.sign * ρ x) d.base)
    (r3 : ∀ x ∈ d.base, ρ x ∈ a.I ∧ d.F (realPt x) = pt (a.pos (ρ x))) {s' : ℝ}
    (h : Twin a A (ρ t) s') : ∃ ε > 0, ∃ ρ' : ℝ → ℝ, ρ' t = s' ∧ Icc (t - ε) (t + ε) ⊆ d.base ∧
      ContinuousOn ρ' (Icc (t - ε) (t + ε)) ∧
      StrictMonoOn (fun x => d.s.sign * ρ' x) (Icc (t - ε) (t + ε)) ∧
      ∀ x ∈ Icc (t - ε) (t + ε), ρ' x ∈ A.I ∧ d.F (realPt x) = pt (A.pos (ρ' x)) := by
  obtain ⟨-, δ, hδ, σ, h1, h2, h3, h4, h5, h6, -⟩ := h.fwd
  have hop : d.base ∈ 𝓝 t := isOpen_Ioo.mem_nhds hx
  have hc : ContinuousAt ρ t := r1.continuousAt hop
  have h7 : ∀ᶠ x in 𝓝 t, x ∈ d.base ∧ ρ x ∈ Icc (ρ t - δ) (ρ t + δ) :=
    Filter.Eventually.and hop (hc (Icc_mem_nhds (by linarith) (by linarith)))
  obtain ⟨ε, hε, h8⟩ := Metric.eventually_nhds_iff.1 h7
  have h9 : ∀ x ∈ Icc (t - ε / 2) (t + ε / 2), x ∈ d.base ∧ ρ x ∈ Icc (ρ t - δ) (ρ t + δ) :=
    fun x hx => h8 (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2])
  refine ⟨ε / 2, half_pos hε, σ ∘ ρ, h1, fun x hx => (h9 x hx).1,
    h4.comp (r1.mono fun x hx => (h9 x hx).1) fun x hx => (h9 x hx).2, ?_, fun x hx => ⟨h3 (h9 x hx).2, ?_⟩⟩
  · intro x hx y hy hxy
    have := r2 (h9 x hx).1 (h9 y hy).1 hxy
    cases hs : d.s <;> rw [hs] at this <;> simp only [Side.sign, Function.comp_apply] at this ⊢
    · linarith [h5 (h9 y hy).2 (h9 x hx).2 (by linarith)]
    · linarith [h5 (h9 x hx).2 (h9 y hy).2 (by linarith)]
  · rw [(r3 x (h9 x hx).1).2, Function.comp_apply, h6 _ (h9 x hx).2]

/-- An incoming clock for a passage which follows the ray. -/
theorem in_push {X : Curve} {s : ℝ} (hs : s ∈ Ico 0 t) {σ : ℝ → ℝ} (h : Carried d X b s t σ) {t' : ℝ}
    (hT : Twin b C (σ t) t') : ∃ s ∈ Ico 0 t, ∃ σ, σ t = t' ∧ Carried d X C s t σ := by
  obtain ⟨-, δ, hδ, τ, h1, -, h3, h4, h5, h6, -⟩ := hT.fwd
  have hc : ContinuousWithinAt σ (Iic t) t := by
    have := h.cont t ⟨hs.2.le, le_rfl⟩
    rwa [ContinuousWithinAt, nhdsWithin_Icc_eq_nhdsLE hs.2] at this
  have h7 : ∀ᶠ r in 𝓝[≤] t, σ r ∈ Icc (σ t - δ) (σ t + δ) :=
    hc (Icc_mem_nhds (by linarith) (by linarith))
  obtain ⟨p, hp, hp'⟩ := (mem_nhdsLE_iff_exists_Icc_subset (a := t)).1 h7
  have hm : max s p < t := max_lt hs.2 hp
  have h8 : ∀ r ∈ Icc (max s p) t, r ∈ Icc s t ∧ σ r ∈ Icc (σ t - δ) (σ t + δ) := fun r hr =>
    ⟨⟨(le_max_left _ _).trans hr.1, hr.2⟩, hp' ⟨(le_max_right _ _).trans hr.1, hr.2⟩⟩
  refine ⟨max s p, ⟨hs.1.trans (le_max_left _ _), hm⟩, τ ∘ σ, h1,
    h4.comp (h.cont.mono fun r hr => (h8 r hr).1) fun r hr => (h8 r hr).2,
    fun x hx y hy hxy => h5 (h8 x hx).2 (h8 y hy).2 (h.mono (h8 x hx).1 (h8 y hy).1 hxy), fun r hr => ?_⟩
  have h9 := h.mem r (h8 r hr).1
  exact ⟨h9.1, h3 (h8 r hr).2, by rw [Function.comp_apply, h6 _ (h8 r hr).2]; exact h9.2.2⟩

/-- An outgoing clock for a passage which follows the ray. -/
theorem out_push {X : Curve} {s : ℝ} (hs : s ∈ Ioo t 1) {σ : ℝ → ℝ} (h : Carried d X b t s σ) {t' : ℝ}
    (hT : Twin b C (σ t) t') : ∃ s ∈ Ioo t 1, ∃ σ, σ t = t' ∧ Carried d X C t s σ := by
  obtain ⟨-, δ, hδ, τ, h1, -, h3, h4, h5, h6, -⟩ := hT.fwd
  have hc : ContinuousWithinAt σ (Ici t) t := by
    have := h.cont t ⟨le_rfl, hs.1.le⟩
    rwa [ContinuousWithinAt, nhdsWithin_Icc_eq_nhdsGE hs.1] at this
  have h7 : ∀ᶠ r in 𝓝[≥] t, σ r ∈ Icc (σ t - δ) (σ t + δ) :=
    hc (Icc_mem_nhds (by linarith) (by linarith))
  obtain ⟨p, hp, hp'⟩ := (mem_nhdsGE_iff_exists_Icc_subset (a := t)).1 h7
  have hm : t < min s p := lt_min hs.1 hp
  have h8 : ∀ r ∈ Icc t (min s p), r ∈ Icc t s ∧ σ r ∈ Icc (σ t - δ) (σ t + δ) := fun r hr =>
    ⟨⟨hr.1, hr.2.trans (min_le_left _ _)⟩, hp' ⟨hr.1, hr.2.trans (min_le_right _ _)⟩⟩
  refine ⟨min s p, ⟨hm, (min_le_left _ _).trans_lt hs.2⟩, τ ∘ σ, h1,
    h4.comp (h.cont.mono fun r hr => (h8 r hr).1) fun r hr => (h8 r hr).2,
    fun x hx y hy hxy => h5 (h8 x hx).2 (h8 y hy).2 (h.mono (h8 x hx).1 (h8 y hy).1 hxy), fun r hr => ?_⟩
  have h9 := h.mem r (h8 r hr).1
  exact ⟨h9.1, h3 (h8 r hr).2, by rw [Function.comp_apply, h6 _ (h8 r hr).2]; exact h9.2.2⟩

/-- **The assembly.** -/
theorem n62_8_of_steps (h1 : ∀ k, flowing k → RigidStep k) (h2 : ∀ k, flowing k → StageStep k)
    (h3 : ∀ k, flowing k → PairStep k) (h4 : ∀ k, flowing k → TestStep k)
    (h5 : ∀ k, flowing k → HeightStep k) (h6 : ∀ k, flowing k → MergeStep k)
    {Ω ι : Type} [MeasurableSpace Ω] [Countable ι]
    (B : Background) (k : ℝ) (P : Measure Ω) (z : ι → ℂ) (θ : ι → ℝ)
    (h : Ω → Fld B.U) (γ : Ω → ι → Ray) (Y : Ω → HeldStage)
    (hf : SameField B k P z θ h γ) (hy : heldLaw k P Y) :
    ∀ᵐ x ∂P, ∀ i j,
      let a := Passage.ray B.U (z i) (γ x i) k (θ i)
      let b := Passage.ray B.U (z j) (γ x j) k (θ j)
      let X := (Y x).X.path
      ∀ d : Receiver, ∀ q, -2 < q → d.meets a (Y x).w q →
        d.transports k (θ j) (h x) (Y x) →
        ∀ t ∈ Ioo (0 : ℝ) 1, X.run t ∈ realPt '' d.base →
          q < avoid k ∧ ∀ u ∈ b.I, b.localArc u →
            d.F (X.run t) = pt (b.pos u) → d.continues X b t u := by
  have hk := hf.1
  have := hf.2.2.1
  obtain ⟨S, hS, hR, hRd⟩ := h1 k hk
  filter_upwards [stage_ae (h2 k hk) hS hy, h3 k hk B P z θ h γ hf (testOf S) (h4 k hk S hS)]
    with x hG hP
  intro i j
  dsimp only
  intro d q hq hm ht t ht01 hxt
  obtain ⟨m0, m1, m2, m3, m4, m5, m6⟩ := hm
  obtain ⟨x₀, hx₀, hx₀'⟩ := hxt
  refine ⟨lt_of_not_ge fun hle => hG.misses d.s d.base q m1 hle t ht01 ⟨x₀, hx₀, hx₀'⟩, ?_⟩
  intro u hu _ hut s hs v hv hvu htr hpc
  obtain ⟨pa, pb, hP⟩ := hP i j
  set a := Passage.ray B.U (z i) (γ x i) k (θ i) with had
  set b := Passage.ray B.U (z j) (γ x j) k (θ j) with hbd
  obtain ⟨ρ, r1, r2, r3⟩ := exists_wall m0 m2 m3 ht.1 pa m6
  obtain ⟨s₁, hs₁, σ, rfl, hσ⟩ := exists_incoming m0 m2 m3 ht.1 hG.upper hG.inj ht01 hx₀ hx₀'.symm pb hu hv
    hvu hs htr hpc
  have hns := not_sameIn m2 m0 m3 hG.leaves pa pb ht01 hx₀ r1 r2 r3 hs₁ hσ
  have hab : a.pos (ρ x₀) = b.pos (σ t) := pt_inj (by rw [← (r3 x₀ hx₀).2, hx₀', hut])
  obtain ⟨A, C, s', t', O, hO, haO, tA, tC, hfr, hrl, bA, bC, hat⟩ :=
    hP (ρ x₀) (r3 x₀ hx₀).1 (σ t) hu hab hns
  have hpic : Picture k (θ j) (h x) (Y x).w (Y x).X (Y x).h d q A C t x₀ s' t' :=
    { pos := m0, read := m1, cont := m2, inj := m3, diff := m4, lift := m5, maps := ht.1, field := ht.2,
      time := ht01, base := hx₀, at_ := hx₀'.symm, wall := wall_push hx₀ r1 r2 r3 tA,
      incoming := in_push hs₁ hσ tC, pathA := tA.pb, pathC := tC.pb, fresh := hfr
      offset := by
        rw [← tC.fwd.1, hbd]
        show -(θ j) * chi k - ((0 : ℤ) : ℝ) * _ = _
        push_cast; ring }
  obtain ⟨D, hD, hDv⟩ := h5 k hk S (θ j) q t x₀ s' t' (h x) (Y x).w (Y x).X (Y x).h d A C hG hpic hrl bA bC
  have hlam : 0 < lam k := N18_1Fin.lam_pos hk.1
  have hpos : 0 < d.s.opp.sign * D := by rw [hDv]; exact mul_pos hlam (by linarith)
  have hon := ((hrl.2.1 _ _ hD).2.2.2.2.1 hpos).1
  have hns' : ¬ A.sameIn C s' t' := fun hc => hns (sameIn_tr tA.symm tC.symm hc)
  have hat' := ((hat d.s.opp hon).2 hns').2 D hD
  have hopp : d.s.opp.opp = d.s := by cases d.s <;> rfl
  have hwt : d.s.opp.sign * D / lam k - 2 = q := by rw [hDv]; field_simp; ring
  obtain ⟨r, hr, τ, hτ, hCr⟩ := h6 k hk S (θ j) q t x₀ s' t' (h x) (Y x).w (Y x).X (Y x).h d A C hR hRd hG
    hpic hq hO (tA.pos ▸ haO) fun V hV hc => by
      have := (hat'.2.2 hpos).2.2 V hV hc
      rwa [hopp, hwt] at this
  subst hτ
  obtain ⟨r', hr', τ', hτ', hCb⟩ := out_push hr hCr tC.symm
  obtain ⟨c1, c2, c3, c4⟩ := out_of_carried m2 ht.1 pb ht01.1.le hr' hCb
  rw [hτ'] at c2 c4
  exact ⟨r', hr', τ' r', c1, c2, c3, c4⟩

end IGBlueprint.Lib.N62_8Fin

import IGBlueprint.Lib.N28_2P9Def
import IGBlueprint.Lib.N28_2P2Strands
import IGBlueprint.Lib.N28_2P2Scene
import IGBlueprint.Lib.N28_2P7Real

/-!
# Node 28.2, piece P9c: the room behind a contact

`Cap`: two paths at their first contact, the outer chart, and the first path after the contact as a chord `A` in this
chart. `Cap.top`: the first path has an infinite lifetime. `Cap.room`: the outer chart composed with the marked chart
of the pocket of `A` on the side `e` is a `Room`. The second path may end; the paths may touch the segment between the
two roots.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Real NNReal ENNReal unitInterval
open IGBlueprint IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N28_2FinPer IGBlueprint.Lib.N28_2P7
open IGBlueprint.Lib.N27_4Fin IGBlueprint.Lib.N28_2P2 IGBlueprint.Lib.N5_2 IGBlueprint.Lib.N5_3Fin
open InteractingSLE
open QuantumZipper (Hbar)

namespace IGBlueprint.Lib.N28_2P9Low

/-- A simple completed trace which ends at the pole has an infinite lifetime. -/
theorem top_of_good {γ : ℝ≥0 → ℂ} {U : ℝ≥0∞} (hc : ContinuousOn γ {u | (u : ℝ≥0∞) ≤ U})
    (hi : InjOn γ {u | (u : ℝ≥0∞) ≤ U}) (h0 : 0 < U) (hg : Good (completedTrace γ U)) : U = ⊤ := by
  by_contra hne
  obtain ⟨φ, -, -, -, hφ, h4⟩ := ct_clock ⟨hc, fun h => absurd h hne⟩ (hi.mono fun u (hu : (u : ℝ≥0∞) < U) => le_of_lt hu) h0
  have h5 : φ 1 = 1 := by
    have := (h4 1).not.2 (by simp)
    exact le_antisymm (φ 1).2.2 (not_lt.1 this)
  have h6 := hφ 1
  rw [h5] at h6
  have h7 : (completedTrace γ U).run 1 = pole := hg.2.2.1
  rw [show ((1 : I) : ℝ) = 1 from rfl, h7, ctFun] at h6
  simp [hne, pt, pole] at h6

/-- The closed past of a passage at an inner time, for any lifetime. -/
theorem past_eq' {A : Passage} {Γ : ℝ≥0 → ℂ} {ζ : ℝ≥0∞} {τ : ℝ → ℝ≥0} (h : N27_4Fin.Rides A Γ ζ τ) {u : ℝ}
    (hu : u ∈ Ico (0 : ℝ) 1) (h0 : 0 < τ u) : A.earlier u = Γ '' Icc 0 (τ u) := by
  have hz : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, one_pos⟩
  have hc : ContinuousOn Γ (Icc 0 (τ u)) :=
    h.path.mono fun t ht => (ENNReal.coe_le_coe.2 ht.2).trans_lt (h.lt u hu)
  have him : A.pos '' (A.I ∩ Iic u) = Γ '' Ioc 0 (τ u) := by
    rw [h.I]
    ext z; constructor
    · rintro ⟨v, ⟨hv, hvu⟩, rfl⟩
      have hv' : v ∈ Ico (0 : ℝ) 1 := ⟨hv.1.le, hv.2⟩
      exact ⟨τ v, ⟨by rw [← h.zero]; exact h.mono hz hv' hv.1, h.mono.monotoneOn hv' hu hvu⟩, (h.pos v hv').symm⟩
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨v, hv, rfl⟩ := h.surj t ((ENNReal.coe_le_coe.2 ht.2).trans_lt (h.lt u hu))
      have hv0 : 0 < v := (h.mono.lt_iff_lt hz hv).1 (by rw [h.zero]; exact ht.1)
      exact ⟨v, ⟨⟨hv0, hv.2⟩, (h.mono.le_iff_le hv hu).1 ht.2⟩, h.pos v hv⟩
  show closure (A.pos '' (A.I ∩ Iic u)) = _
  rw [him]
  refine Subset.antisymm (closure_minimal (image_mono Ioc_subset_Icc_self)
    (isCompact_Icc.image_of_continuousOn hc).isClosed) ?_
  have h1 : Γ '' closure (Ioc 0 (τ u)) ⊆ closure (Γ '' Ioc 0 (τ u)) :=
    ContinuousOn.image_closure (by rw [closure_Ioc h0.ne]; exact hc)
  rwa [closure_Ioc h0.ne] at h1

/-- **Two paths at their first contact, with the outer chart `ψ` and the continuation `A` of the first path.** -/
structure Cap (e : Side) (a b : Passage) (Γ Δ : ℝ≥0 → ℂ) (ζ ξ : ℝ≥0∞) (ρ ρ' : ℝ → ℝ≥0) (xa xb : ℝ) (ψ : ℂ → ℂ)
    (α : ℂ → ℝ) (s₀ t₀ : ℝ≥0) (A : Curve) : Prop where
  side : 0 < e.sign * (xb - xa)
  pa : Path a xa Γ ζ ρ
  pb : Path b xb Δ ξ ρ'
  Γb : ∀ s : ℝ≥0, 0 < s → (s : ℝ≥0∞) < ζ → Btw e xa xb (Γ s)
  Δb : ∀ t : ℝ≥0, 0 < t → (t : ℝ≥0∞) < ξ → Btw e xa xb (Δ t)
  outer : Outer ψ (Γ '' Icc 0 s₀ ∪ Δ '' Icc 0 t₀)
  plate : Plate ψ α
  small : ∀ δ > 0, ∃ R : ℝ, ∀ w ∈ QuantumZipper.H, R < ‖w‖ → |α w| < δ
  zero : ψ 0 = Γ s₀
  first : IsFirstContact Γ ζ Δ ξ s₀ t₀
  s0 : (s₀ : ℝ≥0∞) < ζ
  t0 : (t₀ : ℝ≥0∞) < ξ
  cont : ∃ (γ : ℝ≥0 → ℂ) (U : ℝ≥0∞) (c : ℝ≥0 → ℝ≥0), ContinuousOn γ {u | (u : ℝ≥0∞) ≤ U} ∧
    StrictMonoOn c {u | (u : ℝ≥0∞) ≤ U} ∧ c '' {u | (u : ℝ≥0∞) ≤ U} = {s | s₀ ≤ s ∧ (s : ℝ≥0∞) ≤ ζ} ∧
    (∀ u : ℝ≥0, (u : ℝ≥0∞) ≤ U → γ u ∈ Hbar) ∧ (∀ u : ℝ≥0, (u : ℝ≥0∞) ≤ U → Γ (c u) = ψ (γ u)) ∧
    A = completedTrace γ U
  clear : A ∈ Clear e
  miss : ∀ x : ℝ, x ≠ 0 → realPt x ∉ A.trace

variable {e : Side} {a b : Passage} {Γ Δ : ℝ≥0 → ℂ} {ζ ξ : ℝ≥0∞} {ρ ρ' : ℝ → ℝ≥0} {xa xb : ℝ} {ψ : ℂ → ℂ}
  {α : ℂ → ℝ} {s₀ t₀ : ℝ≥0} {A : Curve}

/-- **The first path does not end.** -/
theorem Cap.top (h : Cap e a b Γ Δ ζ ξ ρ ρ' xa xb ψ α s₀ t₀ A) : ζ = ⊤ := by
  obtain ⟨γ, U, c, h1, h2, h3, h4, h5, rfl⟩ := h.cont
  have hle : ∀ u : ℝ≥0, (u : ℝ≥0∞) ≤ U → (c u : ℝ≥0∞) ≤ ζ := fun u hu => by
    have : c u ∈ c '' {u : ℝ≥0 | (u : ℝ≥0∞) ≤ U} := ⟨u, hu, rfl⟩
    rw [h3] at this; exact this.2
  have hi : InjOn γ {u | (u : ℝ≥0∞) ≤ U} := fun u hu v hv huv =>
    h2.injOn hu hv (h.pa.good.1 (hle u hu) (hle v hv) (by rw [h5 u hu, h5 v hv, huv]))
  by_contra hne
  lift ζ to ℝ≥0 using hne with z
  have hz : s₀ < z := ENNReal.coe_lt_coe.1 h.s0
  obtain ⟨u, hu, hu'⟩ : s₀ ∈ c '' {u : ℝ≥0 | (u : ℝ≥0∞) ≤ U} := by rw [h3]; exact ⟨le_rfl, h.s0.le⟩
  obtain ⟨v, hv, hv'⟩ : z ∈ c '' {u : ℝ≥0 | (u : ℝ≥0∞) ≤ U} := by rw [h3]; exact ⟨hz.le, le_rfl⟩
  have huv : u < v := (h2.lt_iff_lt hu hv).1 (by rw [hu', hv']; exact hz)
  have hU : U = ⊤ := top_of_good h1 hi ((ENNReal.coe_pos.2 (bot_le.trans_lt huv)).trans_le hv) h.clear.1
  subst hU
  have h6 : c v < c (v + 1) := h2 hv (show ((v + 1 : ℝ≥0) : ℝ≥0∞) ≤ ⊤ from le_top) (lt_add_one v)
  have h7 : (c (v + 1) : ℝ≥0∞) ≤ z := hle _ le_top
  rw [hv'] at h6
  exact absurd (ENNReal.coe_le_coe.1 h7) (not_le.2 h6)

/-- **The wedge behind the contact.** -/
theorem Cap.wedge (h : Cap e a b Γ Δ ζ ξ ρ ρ' xa xb ψ α s₀ t₀ A) :
    Wedge e Γ Δ xb (ψ ∘ markCoord e A) (fun z => α (markCoord e A z) + markArg e A z) s₀ t₀ ∧ 0 < t₀ ∧ 0 < s₀ := by
  have hζ := h.top
  subst hζ
  have hx : xa ≠ xb := fun h1 => by have := h.side; rw [h1, sub_self, mul_zero] at this; exact lt_irrefl _ this
  have hΓc : Continuous Γ := continuousOn_univ.1 (by simpa using h.pa.reg.1)
  have hΓi : Function.Injective Γ := injOn_univ.1 (by simpa using h.pa.good.1)
  have hΓf : Tendsto (fun t => ‖Γ t‖) atTop atTop := ExtYu.tendsto_norm_atTop_of_pole (h.pa.reg.2 rfl)
  have hΔle : ∀ t ∈ Icc 0 t₀, (t : ℝ≥0∞) ≤ ξ := fun t ht => (ENNReal.coe_le_coe.2 ht.2).trans h.t0.le
  have hΔc : ContinuousOn Δ (Icc 0 t₀) := h.pb.reg.1.mono hΔle
  have hΔi : InjOn Δ (Icc 0 t₀) := h.pb.good.1.mono hΔle
  have hΔu : ∀ t ∈ Ioc 0 t₀, Btw e xa xb (Δ t) := fun t ht =>
    h.Δb t ht.1 ((ENNReal.coe_le_coe.2 ht.2).trans_lt h.t0)
  have hΓu : ∀ s > 0, Btw e xa xb (Γ s) := fun s hs => h.Γb s hs ENNReal.coe_lt_top
  have hm : Γ s₀ = Δ t₀ := h.first.2.2.1
  have hfst : ∀ s, ∀ t ≤ t₀, Γ s = Δ t → s₀ ≤ s ∧ t₀ ≤ t := fun s t ht hst =>
    h.first.2.2.2 s t le_top (hΔle t ⟨bot_le, ht⟩) hst
  have hs0 : 0 < s₀ := by
    rcases eq_or_lt_of_le (bot_le : 0 ≤ s₀) with h1 | h1
    · exfalso
      have h2 := hm
      rw [← h1, show Γ ⊥ = xa from h.pa.start] at h2
      rcases eq_or_lt_of_le (bot_le : 0 ≤ t₀) with h3 | h3
      · rw [← h3, show Δ ⊥ = xb from h.pb.start] at h2
        exact hx (by exact_mod_cast h2)
      · have := (hΔu t₀ ⟨h3, le_rfl⟩).off_a 0 le_rfl
        rw [← h2, mul_zero, add_zero] at this
        exact this rfl
    · exact h1
  have ht0 : 0 < t₀ := by
    rcases eq_or_lt_of_le (bot_le : 0 ≤ t₀) with h3 | h3
    · exfalso
      have h2 := hm
      rw [← h3, show Δ ⊥ = xb from h.pb.start] at h2
      have := (hΓu s₀ hs0).off_b 0 le_rfl
      rw [h2, mul_zero, add_zero] at this
      exact this rfl
    · exact h3
  have hd : ∀ s ≥ s₀, ∀ t ≤ t₀, Γ s = Δ t → s = s₀ ∧ t = t₀ := fun s _ t h1 h2 => by
    have h3 := le_antisymm h1 (hfst s t h1 h2).2
    rw [h3, ← hm] at h2
    exact ⟨hΓi h2, h3⟩
  have hf : ∀ s ≤ s₀, ∀ t ≤ t₀, Γ s = Δ t → s = s₀ ∧ t = t₀ := fun s h1 t h2 h3 =>
    ⟨le_antisymm h1 (hfst s t h2 h3).1, le_antisymm h2 (hfst s t h2 h3).2⟩
  have hB := outer_banked' h.outer h.side h.pa.start h.pb.start hΓc.continuousOn hΔc hΓi.injOn hΔi
    (fun s hs => hΓu s hs.1) hΔu hm hf
  have hV := outer_clock h.outer hB h.pa.start hΓc.continuousOn (h.zero.trans hm) hm
  have hψt : FarTame e ψ α := fun δ hδ => by
    obtain ⟨R, hR⟩ := far_tame h.plate hB h.pa.start h.pb.start hΓc.continuousOn hΔc (h.small δ hδ)
    exact ⟨R, fun t ht => hR _ (by rw [side_abs]; exact ht.trans_le (le_abs_self t))⟩
  have hme : ∀ x ∈ e.ray, realPt x ∉ A.trace := fun x hx => h.miss x fun h1 => by
    have h2 : 0 < e.sign * x := hx
    rw [h1, mul_zero] at h2
    exact lt_irrefl _ h2
  obtain ⟨γ, U, c, g1, g2, g3, g4, g5, rfl⟩ := h.cont
  obtain ⟨A1, A2⟩ := clock_trace g1 g2 g3 g4 g5 hΓf h.outer.near
  exact ⟨wedge_pocket' h.plate hB hV hψt h.zero (pocket_map h.clear hme) (finite_bar h.clear.1.2) A1 A2 hΓc hΓi hΓf
    (fun s hs1 => (hΓu s (hs0.trans_le hs1)).off_b) h.pb.start hΔc hΔi (fun t ht => (hΔu t ht).off_b) hm hd, ht0, hs0⟩

/-- **The room behind the contact.** -/
theorem Cap.room (h : Cap e a b Γ Δ ζ ξ ρ ρ' xa xb ψ α s₀ t₀ A) {t τ : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hτ : τ ∈ Ioo (0 : ℝ) 1) (hs : ρ t = s₀) (hs' : ρ' τ = t₀) :
    N28_2P9.Room (a.earlier 1 ∪ b.earlier τ) e b.pos a.pos τ t (ψ ∘ markCoord e A) := by
  have hcl : closure H = QuantumZipper.Hbar := N27_4Fin.closure_upper
  obtain ⟨hW, ht0, hs0⟩ := h.wedge
  have hζ := h.top
  subst hζ
  have hτ' : τ ∈ Ico (0 : ℝ) 1 := ⟨hτ.1.le, hτ.2⟩
  have ht' : t ∈ Ico (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
  have hm : Γ s₀ = Δ t₀ := h.first.2.2.1
  have hΓf : Tendsto (fun t => ‖Γ t‖) atTop atTop := ExtYu.tendsto_norm_atTop_of_pole (h.pa.reg.2 rfl)
  have eA := earlier_one h.pa.ride hΓf
  have eB : b.earlier τ = Δ '' Icc 0 t₀ := by rw [past_eq' h.pb.ride hτ' (by rw [hs']; exact ht0), hs']
  have hP := hW.plate
  obtain ⟨V, hV0, hV⟩ := hW.clock
  have hVs : V.symm 0 = 0 := by rw [V.symm_apply_eq, hV0]
  have hVc : Tendsto V.symm (𝓝 0) (𝓝 0) := by
    have := V.symm.toHomeomorph.continuous.tendsto 0
    rwa [show V.symm.toHomeomorph 0 = 0 from hVs] at this
  have hray : ∀ u : ℝ, e.sign * (e.sign * u) = u := fun u => by rw [← mul_assoc, side_sq, one_mul]
  refine ⟨isClosed_closure.union isClosed_closure, hP.hol, by rw [hcl]; exact hP.cont,
    by rw [hcl]; exact N27_4Fin.bank_inj hW.bank, by rw [hcl]; exact hP.far, hP.up, fun z hz => ?_, fun x => ?_, ?_, ?_,
    ?_⟩
  · rw [eA, eB]
    rintro (⟨s, h1⟩ | ⟨t, ht, h1⟩)
    · exact hW.avoid z hz s h1.symm
    · refine hW.bank.off z hz ⟨(t₀ : ℝ) - t, ?_⟩
      rw [N27_4Fin.rim_pos hm (sub_nonneg.2 (NNReal.coe_le_coe.2 ht.2)), N27_4Fin.back_time, h1]
  · rw [eA, eB]
    obtain ⟨v, hv⟩ := hW.bank.bd x
    rw [← hv]
    rcases le_total v 0 with h1 | h1
    · rw [N27_4Fin.rim_le h1]; exact Or.inl (Or.inl ⟨_, rfl⟩)
    · rw [N27_4Fin.rim_pos hm h1]
      rcases le_total v t₀ with h2 | h2
      · rw [N27_4Fin.back_le h2]
        exact Or.inl (Or.inr ⟨_, ⟨bot_le, by rw [Real.toNNReal_le_iff_le_coe]; linarith⟩, rfl⟩)
      · rw [N27_4Fin.back_ge h.pb.start h2]; exact Or.inr (Complex.ofReal_im _)
  · have h1 := hV 0
    rw [mul_zero, Complex.ofReal_zero, hV0, rim_pos hm le_rfl, back_zero] at h1
    rw [h1, h.pb.ride.pos τ hτ', hs']
  · refine ⟨fun v => e.sign * V.symm ((t₀ : ℝ) - ρ' v), ?_, ?_⟩
    · have h1 : Tendsto (fun v => (t₀ : ℝ) - ρ' v) (𝓝[<] τ) (𝓝 0) := by
        have h2 : ContinuousAt ρ' τ := h.pb.ride.cont.continuousAt (Ico_mem_nhds hτ.1 hτ.2)
        have h3 := (tendsto_const_nhds (x := (t₀ : ℝ))).sub ((NNReal.continuous_coe.tendsto _).comp h2.tendsto)
        rw [hs', sub_self] at h3
        exact h3.mono_left nhdsWithin_le_nhds
      have h2 := (hVc.comp h1).const_mul e.sign
      rwa [mul_zero] at h2
    · filter_upwards [Ioo_mem_nhdsLT hτ.1] with v hv
      have hv' : v ∈ Ico (0 : ℝ) 1 := ⟨hv.1.le, hv.2.trans hτ.2⟩
      have h2 : (ρ' v : ℝ) < t₀ := by rw [← hs']; exact h.pb.ride.mono hv' hτ' hv.2
      refine ⟨?_, ?_⟩
      · show 0 < e.sign * (e.sign * _)
        rw [hray]
        have h3 := V.symm.strictMono (sub_pos.2 h2)
        rwa [hVs] at h3
      · rw [hV, V.apply_symm_apply, rim_pos hm (sub_pos.2 h2).le, back_time, h.pb.ride.pos v hv']
  · refine ⟨fun r => e.sign * V.symm (-((ρ r : ℝ) - s₀)), ?_, ?_⟩
    · have h1 : Tendsto (fun r => -((ρ r : ℝ) - s₀)) (𝓝[>] t) (𝓝 0) := by
        have h2 : ContinuousAt ρ t := h.pa.ride.cont.continuousAt (Ico_mem_nhds ht.1 ht.2)
        have h3 := (((NNReal.continuous_coe.tendsto _).comp h2.tendsto).sub (tendsto_const_nhds (x := (s₀ : ℝ)))).neg
        rw [hs, sub_self, neg_zero] at h3
        exact h3.mono_left nhdsWithin_le_nhds
      have h2 := (hVc.comp h1).const_mul e.sign
      rwa [mul_zero] at h2
    · filter_upwards [Ioo_mem_nhdsGT ht.2] with r hr
      have hr' : r ∈ Ico (0 : ℝ) 1 := ⟨ht.1.le.trans hr.1.le, hr.2⟩
      have h2 : s₀ < ρ r := by rw [← hs]; exact h.pa.ride.mono ht' hr' hr.1
      have h2' : (s₀ : ℝ) < ρ r := h2
      refine ⟨?_, ?_⟩
      · show 0 < e.opp.sign * (e.sign * _)
        have h3 := V.symm.strictMono (show -((ρ r : ℝ) - s₀) < 0 by linarith)
        rw [hVs] at h3
        have h4 : e.opp.sign * (e.sign * V.symm (-((ρ r : ℝ) - s₀))) = -V.symm (-((ρ r : ℝ) - s₀)) := by
          cases e <;> simp [Side.opp, Side.sign]
        rw [h4]; linarith
      · rw [hV, V.apply_symm_apply, rim_neg _ h2.le, h.pa.ride.pos r hr']

end IGBlueprint.Lib.N28_2P9Low

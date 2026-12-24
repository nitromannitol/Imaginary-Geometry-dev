import IGBlueprint.Lib.N72_7FinAboArc
import IGBlueprint.Lib.N24_3FinTopo

/-!
# Node 72.7, `AbkOld`: the left wall near its start, in the angle coordinate at the time `v`

`lift`: near its start the left wall of the old band is the image under the lifted chart of an arc `c` from `α`, inside the half-plane after its start; the times at which the path from
`v` is on this arc are the times at which the old path is on the wall, and they are late.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N72_7Fin.Abo

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (T Good lg old)
open IGBlueprint.Lib.N72_3Fin.Lap (gm gm_loop Loop wal wal_gm wal_zero wal_mem cl_ne cu_cont cu_inj)
open IGBlueprint.Lib.N23_1 (radialCoverTip radialCoverInv radialCoverInv_spec)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.RadSew (shiftW)
open IGBlueprint.Lib.N28_1Fin (allGen_shift)

variable {p : ConeProfile} {r : Radial} {v : ℝ≥0} {α : ℝ} {W : BankPair}

/-- The lifted path after `v`. -/
theorem Lt.gm_step (h : Lt p r v α) (u : ℝ≥0) : gm p r (((v + u : ℝ≥0) : ℝ) / T p r) = radialCoverInv r.W v (radialCoverTip (shiftW r.W v) u) := by
  have hA := h.gen
  rw [gm_time h.good]
  have h1 := N23_1.radialCoverInv_add hA.cont (s := v) (t := u) (hA.gen0 v) ((allGen_shift hA v).gen0 u) (hA.gen0 _) (z := (r.W (v + u) : ℂ)) (by simp)
  exact h1

/-- The inverse of the lifted chart. -/
def GG (r : Radial) (v : ℝ≥0) : ℂ → ℂ := Function.invFunOn (radialCoverInv r.W v) QuantumZipper.H

theorem gg_left (hA : AllGen r.W) {ζ : ℂ} (hζ : ζ ∈ QuantumZipper.H) : GG r v (radialCoverInv r.W v ζ) = ζ :=
  (radialCoverInv_spec hA.cont (hA.gen0 v)).2.2.2.2.1.leftInvOn_invFunOn hζ

theorem gg_cont (hA : AllGen r.W) : ContinuousOn (GG r v) (EE r v) := by
  obtain ⟨-, s2, -, -, s5, -, -⟩ := radialCoverInv_spec hA.cont (hA.gen0 v)
  intro z hz
  rw [ee_image hA] at hz
  obtain ⟨ζ, hζ, rfl⟩ := hz
  refine ContinuousAt.continuousWithinAt ?_
  rw [ContinuousAt, gg_left hA hζ]
  intro N hN
  obtain ⟨O, h1, h2, h3⟩ := _root_.mem_nhds_iff.1 hN
  have oH : IsOpen QuantumZipper.H := isOpen_lt continuous_const Complex.continuous_im
  have h4 := N24_3Fin.isOpen_image (h2.inter oH) (s2.mono inter_subset_right) (s5.mono inter_subset_right)
  rw [Filter.mem_map]
  refine Filter.mem_of_superset (h4.mem_nhds ⟨ζ, ⟨h3, hζ⟩, rfl⟩) ?_
  rintro _ ⟨ξ, hξ, rfl⟩
  show GG r v _ ∈ N
  rw [gg_left hA hξ.2]; exact h1 hξ.1

theorem gg_right (hA : AllGen r.W) {z : ℂ} (hz : z ∈ EE r v) : GG r v z ∈ QuantumZipper.H ∧ radialCoverInv r.W v (GG r v z) = z := by
  rw [ee_image hA] at hz
  exact ⟨Function.invFunOn_mem hz, Function.invFunOn_eq hz⟩

theorem exp_near {z w : ℂ} (h : Complex.exp (Complex.I * z) = Complex.exp (Complex.I * w)) (h1 : ‖z - w‖ < 2 * π) : z = w := by
  obtain ⟨n, hn⟩ := N23_1.deck_eq_of_cover_exp_eq h
  have h2 : z - w = ((2 * π * n : ℝ) : ℂ) := by rw [hn]; push_cast; ring
  rw [h2, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos Real.two_pi_pos] at h1
  have h3 : |(n : ℝ)| < 1 := by by_contra h3; nlinarith [Real.two_pi_pos, not_lt.1 h3]
  have h4 : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h3)
  rw [hn, h4]; simp

theorem wal_cont (h : Good p r) (hW : W.encloses (old p r)) : ContinuousOn (wal W .left) (Icc 0 1) ∧ InjOn (wal W .left) (Icc 0 1) := by
  obtain ⟨q, L⟩ := gm_loop h
  have hne : ∀ t ∈ Icc (0 : ℝ) 1, (W .left).run t ≠ pt 0 := fun t ht => cl_ne h hW L (wal_mem t ht)
  exact ⟨fun t ht => ((cu_cont (hne t ht)).comp (N17_2Window.continuous_run (W .left)).continuousAt).continuousWithinAt,
    fun t ht t' ht' e => (hW.1.1 .left).1 ht ht' (cu_inj (hne t ht) (hne t' ht') e)⟩

/-- The visits near the start of the wall are late. -/
theorem visits_late (h : Good p r) (hW : W.encloses (old p r)) {t₁ : ℝ} (h1 : t₁ < 1) : ∃ δ > 0, ∀ s ∈ Icc (0 : ℝ) 1, s < δ → ∀ t ∈ Icc (0 : ℝ) 1, gm p r t = wal W .left s → t₁ < t := by
  obtain ⟨q, L⟩ := gm_loop h
  have hK : IsClosed (gm p r '' Icc 0 t₁) := (isCompact_Icc.image L.cont).isClosed
  have h2 : wal W .left 0 ∈ (gm p r '' Icc 0 t₁)ᶜ := by
    rw [wal_zero h hW L]
    rintro ⟨t, ht, e⟩
    exact L.new ⟨ht.1, ht.2.trans_lt h1⟩ e
  obtain ⟨δ, hδ, h3⟩ := Metric.mem_nhdsWithin_iff.1 (((wal_cont h hW).1 0 ⟨le_rfl, zero_le_one⟩) (hK.isOpen_compl.mem_nhds h2))
  refine ⟨δ, hδ, fun s hs hsδ t ht e => ?_⟩
  by_contra! h4
  have h5 := h3 ⟨by rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]; exact hsδ, hs⟩
  exact h5 ⟨t, ⟨ht.1, h4⟩, e⟩

/-- **The left wall near its start.** -/
theorem lift (h : Lt p r v α) (hW : W.encloses (old p r)) (hΓ : radialCoverTip (shiftW r.W v) (T p r - v) = α)
    (hfr : ∃ ε₀ > 0, ∀ u < T p r - v, ∀ x : ℝ, |x - α| < ε₀ → radialTip (shiftW r.W v) u ≠ cis x) {ε : ℝ} (hε : 0 < ε) :
    ∃ σ ∈ Ioo (0 : ℝ) 1, ∃ c : ℝ → ℂ, ContinuousOn c (Icc 0 σ) ∧ c 0 = α ∧ (∀ s ∈ Ioc 0 σ, 0 < (c s).im) ∧
      (∀ s ∈ Icc 0 σ, radialCoverInv r.W v (c s) = wal W .left s ∧ ‖c s - α‖ < ε) ∧
      (∀ s ∈ Icc 0 σ, ∀ u ≤ T p r - v, radialTip (shiftW r.W v) u = Complex.exp (Complex.I * c s) → gm p r (((v + u : ℝ≥0) : ℝ) / T p r) = wal W .left s ∧
        ∀ u' ∈ Icc u (T p r - v), ‖radialCoverTip (shiftW r.W v) u' - α‖ < ε) ∧
      ∀ s ∈ Icc 0 σ, ∀ t ∈ Icc (0 : ℝ) 1, gm p r t = wal W .left s → ∃ u ≤ T p r - v, t = ((v + u : ℝ≥0) : ℝ) / T p r ∧
        radialTip (shiftW r.W v) u = Complex.exp (Complex.I * c s) := by
  have hA := h.gen
  have hg := h.good
  have hT : (0 : ℝ) < T p r := hg.sound.pos
  obtain ⟨q, L⟩ := gm_loop hg
  obtain ⟨-, -, -, -, s5, -, -⟩ := radialCoverInv_spec hA.cont (hA.gen0 v)
  obtain ⟨ε₀, hε₀, hfr⟩ := hfr
  set W' := shiftW r.W v with hW'
  have hA' : AllGen W' := allGen_shift hA v
  set τ := T p r - v with hτ
  have hvτ : v + τ = T p r := add_tsub_cancel_of_le h.lt.le
  have hτ0 : 0 < τ := tsub_pos_of_lt h.lt
  set Γ := radialCoverTip W' with hΓd
  have cΓ : Continuous Γ := N23_1Fin.continuous_coverTip hA'
  have eΓ : ∀ u, Complex.exp (Complex.I * Γ u) = radialTip W' u := N64_1Fin.exp_path hA'
  have iΓ : ∀ u, 0 ≤ (Γ u).im := fun u => by
    have h1 := N49_3Fin.norm_tip hA' u
    rw [← eΓ, Complex.norm_exp, Real.exp_le_one_iff] at h1
    simpa using h1
  have tm : ∀ u ≤ τ, ((v + u : ℝ≥0) : ℝ) / T p r ∈ Icc (0 : ℝ) 1 := fun u hu => ⟨div_nonneg (v + u).2 hT.le, (div_le_one hT).2 (by
    rw [← hvτ]; exact_mod_cast add_le_add_right hu v)⟩
  have w0 := wal_zero hg hW L .left
  have eT : ((v + τ : ℝ≥0) : ℝ) / T p r = 1 := by rw [hvτ, div_self hT.ne']
  -- times after a given late time
  have near : ∀ e > 0, ∃ ω < τ, ∀ u, ω < u → u ≤ τ → ‖Γ u - α‖ < e := fun e he => by
    have h1 : ∀ᶠ u in 𝓝 τ, ‖Γ u - α‖ < e := by
      have := cΓ.continuousAt (x := τ) (ball_mem_nhds _ he)
      filter_upwards [this] with u hu
      rw [mem_preimage, hΓ, mem_ball, dist_eq_norm] at hu; exact hu
    obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1 h1
    refine ⟨τ - δ.toNNReal, tsub_lt_self hτ0 (Real.toNNReal_pos.2 hδ), fun u hu hu' => h2 ?_⟩
    rw [NNReal.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 hu'))]
    by_contra! h3
    refine hu.not_ge (le_tsub_of_add_le_right ?_)
    rw [← NNReal.coe_le_coe, NNReal.coe_add, Real.coe_toNNReal _ hδ.le]; linarith
  -- a visit after `(v + ω) / T`
  have vis : ∀ ω : ℝ≥0, ∀ t ≤ (1 : ℝ), ((v + ω : ℝ≥0) : ℝ) / T p r < t → ∃ u, ω < u ∧ u ≤ τ ∧ t = ((v + u : ℝ≥0) : ℝ) / T p r := fun ω t ht h1 => by
    have h2 := (div_lt_iff₀ hT).1 h1
    have h3 : 0 ≤ t * T p r - v := by have := ω.2; rw [NNReal.coe_add] at h2; linarith
    have h4 := Real.coe_toNNReal _ h3
    refine ⟨(t * T p r - v).toNNReal, ?_, ?_, ?_⟩
    · rw [← NNReal.coe_lt_coe, h4]; rw [NNReal.coe_add] at h2; linarith
    · rw [← NNReal.coe_le_coe, hτ, NNReal.coe_sub h.lt.le, h4]
      have := mul_le_of_le_one_left hT.le ht; linarith
    · rw [eq_div_iff hT.ne', NNReal.coe_add, h4]; ring
  set e₁ := min ε (min ε₀ 1) with he₁
  have he1 : 0 < e₁ := lt_min hε (lt_min hε₀ one_pos)
  obtain ⟨ω, hω, n1⟩ := near e₁ he1
  have hH : ∀ u, ω < u → u < τ → 0 < (Γ u).im := fun u h1 h2 => (iΓ u).lt_of_ne fun h3 => by
    have h4 := n1 u h1 h2.le
    have h5 : Γ u = (((Γ u).re : ℝ) : ℂ) := Complex.ext rfl (by simp [← h3])
    rw [h5, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h4
    refine hfr u h2 _ (h4.trans_le ((min_le_right _ _).trans (min_le_left _ _))) ?_
    rw [← eΓ u, h5, N64_1Fin.cis_I, Complex.ofReal_re]
  have only : ∀ u ≤ τ, radialTip W' u = cis α → u = τ := fun u hu e => by
    by_contra h1
    have h2 : u < τ := lt_of_le_of_ne hu h1
    exact hfr u h2 α (by simpa using hε₀) e
  -- the points of the early path stay away from `α`
  obtain ⟨ω₂, hω₂, hωω, n2⟩ : ∃ ω₂ < τ, ω ≤ ω₂ ∧ ∀ u, ω₂ < u → u ≤ τ → radialTip W' u ∉ radialTip W' '' Icc 0 ω := by
    have hK : IsClosed (radialTip W' '' Icc 0 ω) := (isCompact_Icc.image hA'.tip0).isClosed
    have h1 : radialTip W' τ ∈ (radialTip W' '' Icc 0 ω)ᶜ := by
      rintro ⟨u, hu, e⟩
      rw [h.tip] at e
      have := only u (hu.2.trans hω.le) e
      rw [this] at hu; exact absurd hu.2 (not_le.2 hω)
    have h2 : ∀ᶠ u in 𝓝 τ, radialTip W' u ∈ (radialTip W' '' Icc 0 ω)ᶜ := hA'.tip0.continuousAt.eventually_mem (hK.isOpen_compl.mem_nhds h1)
    obtain ⟨δ, hδ, h3⟩ := Metric.eventually_nhds_iff.1 h2
    refine ⟨max ω (τ - δ.toNNReal), max_lt hω (tsub_lt_self hτ0 (Real.toNNReal_pos.2 hδ)), le_max_left _ _, fun u hu hu' => h3 ?_⟩
    rw [NNReal.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 hu'))]
    by_contra! h4
    refine ((le_max_right _ _).trans_lt hu).not_ge (le_tsub_of_add_le_right ?_)
    rw [← NNReal.coe_le_coe, NNReal.coe_add, Real.coe_toNNReal _ hδ.le]; linarith
  have lt1 : ∀ ω < τ, ((v + ω : ℝ≥0) : ℝ) / T p r < 1 := fun ω hω => (div_lt_one hT).2 (by
    rw [← hvτ]; exact_mod_cast add_lt_add_right hω v)
  obtain ⟨δ, hδ, n3⟩ := visits_late hg hW (lt1 ω₂ hω₂)
  set σ := min (δ / 2) (1 / 2) with hσ
  have σ0 : 0 < σ := lt_min (by linarith) (by norm_num)
  have σ1 : σ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have σδ : σ < δ := (min_le_left _ _).trans_lt (by linarith)
  have hs1 : ∀ s ∈ Icc 0 σ, s ∈ Icc (0 : ℝ) 1 := fun s hs => ⟨hs.1, hs.2.trans σ1.le⟩
  set c : ℝ → ℂ := fun s => if s = 0 then (α : ℂ) else GG r v (wal W .left s) with hc
  have c0 : c 0 = α := ite_eq_left rfl
  have cs : ∀ s, s ≠ 0 → c s = GG r v (wal W .left s) := fun s hs => ite_eq_right hs
  -- a visit of the wall
  have key : ∀ s ∈ Ioc 0 σ, ∀ t ∈ Icc (0 : ℝ) 1, gm p r t = wal W .left s → ∀ ω' : ℝ≥0, ω ≤ ω' → ((v + ω' : ℝ≥0) : ℝ) / T p r < t →
      ∃ u, ω' < u ∧ u < τ ∧ t = ((v + u : ℝ≥0) : ℝ) / T p r ∧ c s = Γ u := fun s hs t ht e ω' hω' h1 => by
    obtain ⟨u, u1, u2, u3⟩ := vis ω' t ht.2 h1
    have hsI := hs1 s ⟨hs.1.le, hs.2⟩
    have u4 : u < τ := lt_of_le_of_ne u2 fun h2 => by
      rw [u3, h2, eT, ← w0] at e
      exact hs.1.ne ((wal_cont hg hW).2 ⟨le_rfl, zero_le_one⟩ hsI e)
    refine ⟨u, u1, u4, u3, ?_⟩
    have h2 : Γ u ∈ QuantumZipper.H := hH u (hω'.trans_lt u1) u4
    rw [cs s hs.1.ne', ← e, u3, h.gm_step u]; exact gg_left hA h2
  have ex : ∀ s ∈ Ioc 0 σ, ∃ t ∈ Icc (0 : ℝ) 1, gm p r t = wal W .left s := fun s hs => by
    obtain ⟨t, ht, e⟩ := wal_gm hg hW L .left (hs1 s ⟨hs.1.le, hs.2⟩); exact ⟨t, ht, e.symm⟩
  have key2 : ∀ s ∈ Ioc 0 σ, ∃ u, ω₂ < u ∧ u < τ ∧ c s = Γ u ∧ gm p r (((v + u : ℝ≥0) : ℝ) / T p r) = wal W .left s := fun s hs => by
    obtain ⟨t, ht, e⟩ := ex s hs
    obtain ⟨u, u1, u2, u3, u4⟩ := key s hs t ht e ω₂ hωω (n3 s (hs1 s ⟨hs.1.le, hs.2⟩) (hs.2.trans_lt σδ) t ht e)
    exact ⟨u, u1, u2, u4, by rw [← u3]; exact e⟩
  have cim : ∀ s ∈ Ioc 0 σ, 0 < (c s).im := fun s hs => by
    obtain ⟨u, u1, u2, u3, -⟩ := key2 s hs
    rw [u3]; exact hH u (hωω.trans_lt u1) u2
  have cF : ∀ s ∈ Icc 0 σ, radialCoverInv r.W v (c s) = wal W .left s := fun s hs => by
    rcases hs.1.eq_or_lt with h1 | h1
    · rw [← h1, c0, w0, ← eT, h.gm_step τ]; exact congrArg _ hΓ.symm
    · obtain ⟨u, -, -, u3, u4⟩ := key2 s ⟨h1, hs.2⟩
      rw [u3, ← u4]; exact (h.gm_step u).symm
  have cn : ∀ s ∈ Icc 0 σ, ‖c s - α‖ < e₁ := fun s hs => by
    rcases hs.1.eq_or_lt with h1 | h1
    · rw [← h1, c0, sub_self, norm_zero]; exact he1
    · obtain ⟨u, u1, u2, u3, -⟩ := key2 s ⟨h1, hs.2⟩
      rw [u3]; exact n1 u (hωω.trans_lt u1) u2.le
  have cc : ContinuousOn c (Icc 0 σ) := fun s hs => by
    rcases hs.1.eq_or_lt with h1 | h1
    · subst h1
      refine Metric.continuousWithinAt_iff.2 fun e he => ?_
      obtain ⟨ω', hω', n4⟩ := near e he
      obtain ⟨δ', hδ', n5⟩ := visits_late hg hW (lt1 (max ω ω') (max_lt hω hω'))
      refine ⟨δ', hδ', fun {s} hs hsd => ?_⟩
      rw [c0, dist_eq_norm]
      rcases hs.1.eq_or_lt with h2 | h2
      · rw [← h2, c0, sub_self, norm_zero]; exact he
      · obtain ⟨t, ht, e2⟩ := ex s ⟨h2, hs.2⟩
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1] at hsd
        obtain ⟨u, u1, u2, -, u4⟩ := key s ⟨h2, hs.2⟩ t ht e2 _ (le_max_left _ _) (n5 s (hs1 s hs) hsd t ht e2)
        rw [u4]; exact n4 u ((le_max_right _ _).trans_lt u1) u2.le
    · have hE : wal W .left s ∈ EE r v := by
        rw [ee_image hA]; exact ⟨c s, cim s ⟨h1, hs.2⟩, cF s hs⟩
      have h2 : ContinuousWithinAt (fun s => GG r v (wal W .left s)) (Icc 0 σ) s :=
        ((gg_cont hA).continuousAt ((ee_open hA).mem_nhds hE)).comp_continuousWithinAt (((wal_cont hg hW).1 s (hs1 s hs)).mono hs1)
      refine h2.congr_of_eventuallyEq ?_ (cs s h1.ne')
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h1)] with s' hs' using cs s' (ne_of_gt hs')
  refine ⟨σ, ⟨σ0, σ1⟩, c, cc, c0, cim, fun s hs => ⟨cF s hs, (cn s hs).trans_le (min_le_left _ _)⟩, fun s hs u hu e => ?_, fun s hs t ht e => ?_⟩
  · rcases hs.1.eq_or_lt with h1 | h1
    · rw [← h1, c0, N64_1Fin.cis_I] at e
      have h2 := only u hu e
      rw [h2, eT, ← h1, w0]
      refine ⟨rfl, fun u' hu' => ?_⟩
      rw [le_antisymm hu'.2 hu'.1]; exact (n1 τ hω le_rfl).trans_le (min_le_left _ _)
    · obtain ⟨u₀, u1, u2, u3, -⟩ := key2 s ⟨h1, hs.2⟩
      have h2 : ω < u := by
        by_contra! h3
        exact n2 u₀ u1 u2.le ⟨u, ⟨zero_le, h3⟩, by rw [e, u3, eΓ]⟩
      have h3 : Γ u = c s := by
        refine exp_near (by rw [eΓ, e]) ?_
        have a1 := n1 u h2 hu
        have a2 := cn s hs
        have a3 : e₁ ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
        rw [show Γ u - c s = (Γ u - α) - (c s - α) by ring]
        exact (norm_sub_le _ _).trans_lt (by linarith [Real.pi_gt_three])
      refine ⟨by rw [h.gm_step u, ← cF s hs, ← h3], fun u' hu' => (n1 u' (h2.trans_le hu'.1) hu'.2).trans_le (min_le_left _ _)⟩
  · rcases hs.1.eq_or_lt with h1 | h1
    · refine ⟨τ, le_rfl, ?_, by rw [h.tip, ← h1, c0, N64_1Fin.cis_I]⟩
      rw [eT]
      by_contra h2
      exact L.new ⟨ht.1, lt_of_le_of_ne ht.2 h2⟩ (by rw [e, ← h1, w0])
    · obtain ⟨u, -, u2, u3, u4⟩ := key s ⟨h1, hs.2⟩ t ht e ω₂ hωω (n3 s (hs1 s hs) (hs.2.trans_lt σδ) t ht e)
      exact ⟨u, u2.le, u3, by rw [u4, eΓ]⟩

end IGBlueprint.Lib.N72_7Fin.Abo

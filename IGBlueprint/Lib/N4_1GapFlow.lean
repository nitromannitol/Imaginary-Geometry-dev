import IGBlueprint.Lib.N4_1GapFlat
import IGBlueprint.Lib.N4_5ZH
import InteractingSLE.Spec.RealContact.TermK2Ends
import InteractingSLE.Spec.Supplement.BHMeanReal
import InteractingSLE.Spec.Exist.StagedLaw3Lim
import QuantumZipper.Proofs.RS.HullBasics
import QuantumZipper.Proofs.Thm18.ASepHopf

/-! # Node 4.1, fact 6 (b): two deterministic facts about the forward flow

* `barrier_right`, `barrier_left`: a point of the half-plane which ends outside of the real flow
  of a mark has been outside of it at all times. So it ends at a height bounded below in terms of
  its first height (`height_right`, `height_left`).
* `height_transfer`: for two stages with one history, a point of the middle cap at a height
  bounded below for one is at a height bounded below for the other, uniformly in time. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal
open QuantumZipper (fwdMap fwdHull IsForwardSol swallowTime)

namespace IGBlueprint.Lib.N4_1Gap

open IGBlueprint IGBlueprint.Lib.N4_1

variable {W : ℝ → ℝ} {T : ℝ}

theorem flow_deriv {z : ℂ} {u : ℝ → ℂ} (hu : IsForwardSol W z T u) {t : ℝ} (ht : t ∈ Ico 0 T) :
    HasDerivWithinAt (fun s => (u s).re + W s) (2 / u t).re (Ici t) t := by
  have h := (QuantumZipper.FwdHolo.hasDerivWithinAt_shift hu ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin
    (mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1))
  have h2 := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t h
  have e : (fun s => (u s).re + W s) = Complex.reCLM ∘ fun s => u s + (W s : ℂ) := by
    funext s
    simp
  rw [e]
  exact h2

theorem flow_cont {z : ℂ} {u : ℝ → ℂ} (hu : IsForwardSol W z T u) :
    ContinuousOn (fun s => (u s).re + W s) (Icc 0 T) := by
  have h : ContinuousOn (fun s => u s + (W s : ℂ)) (Icc 0 T) := fun t ht =>
    (QuantumZipper.FwdHolo.hasDerivWithinAt_shift hu ht).continuousWithinAt
  refine (Complex.continuous_re.comp_continuousOn h).congr fun s _ => ?_
  simp

theorem re_two_div (c y : ℝ) (hc : c ≠ 0) : (2 / (⟨c, y⟩ : ℂ)).re = 2 * c / (c ^ 2 + y ^ 2) := by
  rw [Complex.div_re, Complex.normSq_mk]
  have : c * c + y * y ≠ 0 := by
    have := mul_self_pos.2 hc
    nlinarith [mul_self_nonneg y]
  simp
  field_simp

/-- A point which ends to the right of a real flow on the right of the driver was there before. -/
theorem barrier_right {x z : ℂ} {u v : ℝ → ℂ} (hu : IsForwardSol W x T u) (hv : IsForwardSol W z T v)
    (hur : ∀ s ∈ Icc 0 T, (u s).im = 0 ∧ 0 < (u s).re) (hvi : ∀ s ∈ Icc 0 T, 0 < (v s).im)
    (h : (u T).re < (v T).re) : ∀ s ∈ Icc 0 T, (u s).re < (v s).re := by
  intro s hs
  by_contra hle
  rw [not_lt] at hle
  have hsub : Icc s T ⊆ Icc 0 T := Icc_subset_Icc_left hs.1
  have key := image_le_of_deriv_right_lt_deriv_boundary' (a := s) (b := T)
    (f := fun s => (v s).re + W s) (B := fun s => (u s).re + W s)
    (f' := fun t => (2 / v t).re) (B' := fun t => (2 / u t).re)
    ((flow_cont hv).mono hsub) (fun t ht => flow_deriv hv ⟨hs.1.trans ht.1, ht.2⟩)
    (by linarith) ((flow_cont hu).mono hsub) (fun t ht => flow_deriv hu ⟨hs.1.trans ht.1, ht.2⟩) ?_
    (right_mem_Icc.2 hs.2)
  · linarith
  · intro t ht he
    have ht' : t ∈ Icc 0 T := ⟨hs.1.trans ht.1, ht.2.le⟩
    have hre : (v t).re = (u t).re := by simpa using he
    obtain ⟨h0, hpos⟩ := hur t ht'
    have hi := hvi t ht'
    have e1 : v t = ⟨(u t).re, (v t).im⟩ := Complex.ext hre rfl
    have e2 : u t = ⟨(u t).re, 0⟩ := Complex.ext rfl h0
    show (2 / v t).re < (2 / u t).re
    rw [e1, e2, re_two_div _ _ hpos.ne', re_two_div _ _ hpos.ne']
    show _ < 2 * (u t).re / ((u t).re ^ 2 + 0 ^ 2)
    apply div_lt_div_of_pos_left (by positivity) (by positivity)
    have := pow_pos hi 2
    linarith

theorem barrier_left {x z : ℂ} {u v : ℝ → ℂ} (hu : IsForwardSol W x T u) (hv : IsForwardSol W z T v)
    (hur : ∀ s ∈ Icc 0 T, (u s).im = 0 ∧ (u s).re < 0) (hvi : ∀ s ∈ Icc 0 T, 0 < (v s).im)
    (h : (v T).re < (u T).re) : ∀ s ∈ Icc 0 T, (v s).re < (u s).re := by
  have hu' := InteractingSLE.Certify2426.isForwardSol_neg hu
  have hv' := InteractingSLE.Certify2426.isForwardSol_neg
    (InteractingSLE.isForwardSol_conj hv)
  have key := barrier_right hu' hv' (fun s hs => ?_) (fun s hs => ?_) (by simpa using h)
  · intro s hs
    simpa using key s hs
  · obtain ⟨h1, h2⟩ := hur s hs
    simp [h1, h2]
  · simpa using hvi s hs

section Heights

variable (hW : Continuous W) (hW0 : W 0 = 0) (hT : 0 ≤ T)
include hW hW0 hT

omit hT in
theorem real_flow {x : ℝ} (hx : ∃ u, IsForwardSol W (x : ℂ) T u) {s : ℝ} (hs : s ∈ Icc 0 T) :
    (fwdMap W s x).im = 0 ∧ (0 < x → 0 < (fwdMap W s x).re) ∧ (x < 0 → (fwdMap W s x).re < 0) := by
  obtain ⟨u, hu⟩ := hx
  have hus := QuantumZipper.isForwardSol_restrict hu hs.1 hs.2
  refine ⟨InteractingSLE.Exist.StagedLaw.im_fwdMap_ofReal W hs.1 x,
    N4_5ZH.re_pos_of_alive hW hW0 hs.1 hus, N4_5ZH.re_neg_of_alive hW hW0 hs.1 hus⟩

theorem height_right {x κ : ℝ} (hx : 0 < x) (hal : ∃ u, IsForwardSol W (x : ℂ) T u) (hκ : 0 < κ)
    (hgap : ∀ s ∈ Icc 0 T, κ ≤ (fwdMap W s x).re) {z : ℂ} (hz : z ∈ QuantumZipper.H \ fwdHull W T)
    (h : (fwdMap W T x).re < (fwdMap W T z).re) :
    x < z.re ∧ z.im * Real.exp (-2 * T / κ ^ 2) ≤ (fwdMap W T z).im := by
  obtain ⟨u, hu⟩ := hal
  have hz0 : 0 < z.im := hz.1
  obtain ⟨v, hv⟩ := N4_5ZH.alive_of_not_hull hT hz
  have eu : ∀ s ∈ Icc 0 T, fwdMap W s x = u s := fun s hs => QuantumZipper.ASep.fwdMap_eq_any hu hs
  have ev : ∀ s ∈ Icc 0 T, fwdMap W s z = v s := fun s hs => QuantumZipper.ASep.fwdMap_eq_any hv hs
  have hTT : T ∈ Icc 0 T := ⟨hT, le_rfl⟩
  rw [eu T hTT, ev T hTT] at h
  have hb := barrier_right hu hv (fun s hs => ?_) (QuantumZipper.im_isForwardSol_le hW hz0 hv).2 h
  · refine ⟨?_, QuantumZipper.ASep.im_fwdMap_ge_of_lower hW hz0 hκ ⟨v, hv⟩ (fun s hs => ?_) hTT⟩
    · have h0 := hb 0 ⟨le_rfl, hT⟩
      rw [QuantumZipper.FwdHolo.sol_zero hu hT, QuantumZipper.FwdHolo.sol_zero hv hT, hW0] at h0
      simpa using h0
    · rw [ev s hs]
      refine le_trans ?_ (Complex.re_le_norm _)
      have h1 := hgap s hs
      rw [eu s hs] at h1
      exact h1.trans (hb s hs).le
  · have := real_flow hW hW0 ⟨u, hu⟩ hs
    rw [eu s hs] at this
    exact ⟨this.1, this.2.1 hx⟩

theorem height_left {x κ : ℝ} (hx : x < 0) (hal : ∃ u, IsForwardSol W (x : ℂ) T u) (hκ : 0 < κ)
    (hgap : ∀ s ∈ Icc 0 T, (fwdMap W s x).re ≤ -κ) {z : ℂ}
    (hz : z ∈ QuantumZipper.H \ fwdHull W T)
    (h : (fwdMap W T z).re < (fwdMap W T x).re) :
    z.re < x ∧ z.im * Real.exp (-2 * T / κ ^ 2) ≤ (fwdMap W T z).im := by
  obtain ⟨u, hu⟩ := hal
  have hz0 : 0 < z.im := hz.1
  obtain ⟨v, hv⟩ := N4_5ZH.alive_of_not_hull hT hz
  have eu : ∀ s ∈ Icc 0 T, fwdMap W s x = u s := fun s hs => QuantumZipper.ASep.fwdMap_eq_any hu hs
  have ev : ∀ s ∈ Icc 0 T, fwdMap W s z = v s := fun s hs => QuantumZipper.ASep.fwdMap_eq_any hv hs
  have hTT : T ∈ Icc 0 T := ⟨hT, le_rfl⟩
  rw [eu T hTT, ev T hTT] at h
  have hb := barrier_left hu hv (fun s hs => ?_) (QuantumZipper.im_isForwardSol_le hW hz0 hv).2 h
  · refine ⟨?_, QuantumZipper.ASep.im_fwdMap_ge_of_lower hW hz0 hκ ⟨v, hv⟩ (fun s hs => ?_) hTT⟩
    · have h0 := hb 0 ⟨le_rfl, hT⟩
      rw [QuantumZipper.FwdHolo.sol_zero hu hT, QuantumZipper.FwdHolo.sol_zero hv hT, hW0] at h0
      simpa using h0
    · rw [ev s hs]
      refine le_trans ?_ ((neg_le_abs _).trans (Complex.abs_re_le_norm _))
      have h1 := hgap s hs
      rw [eu s hs] at h1
      linarith [hb s hs]
  · have := real_flow hW hW0 ⟨u, hu⟩ hs
    rw [eu s hs] at this
    exact ⟨this.1, this.2.2 hx⟩

omit hW0 hT in
/-- A limit of points at heights bounded below at times converging to `t` is off the hull. -/
theorem off_hull_of_limit {τ : ℕ → ℝ} {t c : ℝ} (hc : 0 < c) (hτ : Tendsto τ atTop (𝓝 t))
    {z : ℕ → ℂ} {p : ℂ} (hz : Tendsto z atTop (𝓝 p)) (hp : 0 < p.im)
    (hoff : ∀ n, z n ∈ QuantumZipper.H \ fwdHull W (τ n)) (hlow : ∀ n, c ≤ (fwdMap W (τ n) (z n)).im) :
    p ∉ fwdHull W t := by
  intro hK
  obtain ⟨σ, hσt, hσ⟩ := QuantumZipper.FwdClock.swallowTime_eq_of_mem_fwdHull hW hK
  obtain ⟨r, hr0, hrσ, hlt⟩ := QuantumZipper.FwdClock.exists_im_fwdMap_lt_of_swallowTime hW hp hσ hc
  have hpr : p ∈ QuantumZipper.H \ fwdHull W r := by
    refine ⟨hp, fun h => ?_⟩
    have := h.2
    rw [hσ] at this
    exact absurd ((ENNReal.ofReal_le_ofReal_iff hr0).1 this) (not_le.2 hrσ)
  have hcont : Tendsto (fun n => (fwdMap W r (z n)).im) atTop (𝓝 (fwdMap W r p).im) :=
    (Complex.continuous_im.tendsto _).comp
      (((QuantumZipper.FwdHolo.hasDerivAt_fwdMap hW hr0 hpr).continuousAt.tendsto).comp hz)
  obtain ⟨n, h1, h2⟩ := ((hcont.eventually (gt_mem_nhds hlt)).and
    (hτ.eventually (lt_mem_nhds (hrσ.trans_le hσt)))).exists
  have h3 := (QuantumZipper.RS.im_fwdMap_le_of_le hW hr0 h2.le (hoff n)).1
  linarith [hlow n]

omit hW0 in
/-- Heights stay bounded below along a sequence converging to a point off the hull. -/
theorem height_limit {τ : ℕ → ℝ} (hτ : Tendsto τ atTop (𝓝 T)) (hτ0 : ∀ n, 0 ≤ τ n)
    {z : ℕ → ℂ} {p : ℂ} (hz : Tendsto z atTop (𝓝 p)) (hp : p ∈ QuantumZipper.H \ fwdHull W T) :
    ∃ c > 0, ∀ᶠ n in atTop, c ≤ (fwdMap W (τ n) (z n)).im := by
  obtain ⟨hp0, T', hT', u, hu⟩ := (QuantumZipper.FwdHolo.mem_compl_fwdHull_iff hT).1 hp
  set R := (T + T') / 2 with hR
  have hR0 : 0 ≤ R := by linarith
  have hTR : T < R := by linarith
  have hpR : p ∈ QuantumZipper.H \ fwdHull W R :=
    (QuantumZipper.FwdHolo.mem_compl_fwdHull_iff hR0).2 ⟨hp0, T', by linarith, u, hu⟩
  have hpos := (QuantumZipper.RS.im_fwdMap_le_of_le hW hR0 le_rfl hpR).2
  have hcont : Tendsto (fun n => (fwdMap W R (z n)).im) atTop (𝓝 (fwdMap W R p).im) :=
    (Complex.continuous_im.tendsto _).comp
      (((QuantumZipper.FwdHolo.hasDerivAt_fwdMap hW hR0 hpR).continuousAt.tendsto).comp hz)
  refine ⟨(fwdMap W R p).im / 2, by linarith, ?_⟩
  filter_upwards [hcont.eventually (lt_mem_nhds (show (fwdMap W R p).im / 2 < _ by linarith)),
    hτ.eventually (gt_mem_nhds hTR),
    hz.eventually ((QuantumZipper.FwdHolo.isOpen_compl_fwdHull hW hR0).mem_nhds hpR)] with n h1 h2 h3
  exact h1.le.trans (QuantumZipper.RS.im_fwdMap_le_of_le hW (hτ0 n) h2.le h3).1

end Heights

theorem realDriver_continuous {a : Drive} (h : Continuous a.W) : Continuous a.realDriver :=
  h.comp continuous_real_toNNReal

theorem realDriver_zero {a : Drive} (h : a.W 0 = 0) : a.realDriver 0 = 0 := by
  simpa [Drive.realDriver] using h

/-- **Heights are comparable for two stages with one history.** -/
theorem height_transfer {N : Nest} {A B : Launch} (hN : N.valid) (hA : A.valid N) (hB : B.valid N)
    {a b : Stage} {S : ℝ≥0} {s : ℝ≥0 → ℝ≥0} (ha : Continuous a.W) (hb : Continuous b.W)
    (hs : ContinuousOn s (Iic S))
    (hull : ∀ t ≤ S, ∀ z ∈ points N.outer.inside,
      localCoord A.embed z ∈ a.toDrive.hull t ↔ localCoord B.embed z ∈ b.toDrive.hull (s t))
    {c : ℝ} (hc : 0 < c) :
    ∃ c' > 0, ∀ t ≤ S, ∀ z ∈ points N.middle.inside, localCoord A.embed z ∉ a.toDrive.hull t →
      c ≤ (a.toDrive.centered t (localCoord A.embed z)).im →
        c' ≤ (b.toDrive.centered (s t) (localCoord B.embed z)).im := by
  by_contra hcon
  push Not at hcon
  choose t ht z hz hoff hlow hsmall using fun n : ℕ => hcon (1 / ((n : ℝ) + 1)) (by positivity)
  have hWa := realDriver_continuous ha
  have hWb := realDriver_continuous hb
  have hsub := middle_subset_outer hN
  obtain ⟨⟨t₀, p⟩, ⟨ht₀, hp⟩, φ, hφ, hlim⟩ :=
    (isCompact_Icc (a := (0 : ℝ≥0)) (b := S)).prod (isCompact_closure_cap hN.2.1)
      |>.tendsto_subseq (x := fun n => (t n, z n)) fun n => ⟨⟨zero_le, ht n⟩, subset_closure (hz n)⟩
  have hlt : Tendsto (fun n => t (φ n)) atTop (𝓝 t₀) := (continuous_fst.tendsto _).comp hlim
  have hlz : Tendsto (fun n => z (φ n)) atTop (𝓝 p) := (continuous_snd.tendsto _).comp hlim
  have hlz' : Tendsto (fun n => z (φ n)) atTop (𝓝[closure (points N.middle.inside)] p) :=
    tendsto_nhdsWithin_iff.2 ⟨hlz, Eventually.of_forall fun n => subset_closure (hz _)⟩
  have hlA : Tendsto (fun n => localCoord A.embed (z (φ n))) atTop (𝓝 (localCoord A.embed p)) :=
    (continuousOn_local_closure hN hA p hp).tendsto.comp hlz'
  have hlB : Tendsto (fun n => localCoord B.embed (z (φ n))) atTop (𝓝 (localCoord B.embed p)) :=
    (continuousOn_local_closure hN hB p hp).tendsto.comp hlz'
  have hoffA : ∀ n, localCoord A.embed (z n) ∈ QuantumZipper.H \ fwdHull a.toDrive.realDriver (t n) :=
    fun n => ⟨(embed_pt hA (hsub (hz n))).2, hoff n⟩
  have hpA : c ≤ (localCoord A.embed p).im :=
    ge_of_tendsto' ((Complex.continuous_im.tendsto _).comp hlA) fun n =>
      (hlow (φ n)).trans (QuantumZipper.RS.im_fwdMap_le_im hWa (t (φ n)).2 (hoffA _))
  have hpO : p ∈ points N.outer.inside := by
    rcases mem_closure_middle hN hp with h | ⟨x, hx, rfl⟩
    · exact h
    · rw [local_real hA (Ioo_subset_Icc_self (middle_flat hN hx)), Complex.ofReal_im] at hpA
      exact absurd hpA (not_le.2 hc)
  have hKA : localCoord A.embed p ∉ a.toDrive.hull t₀ :=
    off_hull_of_limit hWa hc ((NNReal.continuous_coe.tendsto _).comp hlt) hlA (hc.trans_le hpA)
      (fun n => hoffA (φ n)) fun n => hlow (φ n)
  have hKB : localCoord B.embed p ∉ b.toDrive.hull (s t₀) := fun h =>
    hKA ((hull t₀ ht₀.2 p hpO).2 h)
  have hls : Tendsto (fun n => (s (t (φ n)) : ℝ)) atTop (𝓝 (s t₀ : ℝ)) :=
    (NNReal.continuous_coe.tendsto _).comp ((hs t₀ ht₀.2).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hlt, Eventually.of_forall fun n => ht _⟩))
  obtain ⟨c', hc', hev⟩ := height_limit hWb (s t₀).2 hls (fun n => (s (t (φ n))).2) hlB
    ⟨(embed_pt hB hpO).2, hKB⟩
  have h0 : Tendsto (fun n : ℕ => 1 / ((φ n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  obtain ⟨n, h1, h2⟩ := (hev.and (h0.eventually (gt_mem_nhds hc'))).exists
  exact absurd (h1.trans_lt ((hsmall (φ n)).trans h2)) (lt_irrefl _)

end IGBlueprint.Lib.N4_1Gap

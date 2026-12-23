import IGBlueprint.Lib.ExtZhanFlow
import QuantumZipper.Proofs.Complex.KernelChord
import QuantumZipper.Proofs.Complex.KoebeBasic
import QuantumZipper.Proofs.Thm11.PushTame
import InteractingSLE.Spec.RealContact.TermK2Ends
import InteractingSLE.Foundations.Loewner.RealPoints

/-! # The flow of a point to the right of a chord and the chart of the right side -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function
open QuantumZipper (IsForwardSol fwdMap fwdHull H logDerivFwd)
open QuantumZipper.CA.Kernel
open scoped ComplexConjugate ComplexOrder

namespace IGBlueprint.Lib.ExtZhan

variable {W : ℝ → ℝ}

/-- The slit domain of the points not separated from the right at time `T`. -/
def Dn (W : ℝ → ℝ) (T : ℝ) : Set ℂ := {z | (∃ u, IsForwardSol W z T u) ∧ z ∈ Complex.slitPlane}

/-- The uniformizer onto the slit plane. -/
def Pn (W : ℝ → ℝ) (U T : ℝ) (z : ℂ) : ℂ := (fwdMap W T z - U) / ((X W 1 T - U : ℝ) : ℂ)

theorem alive_iff (h : Alive W) {T : ℝ} (hT : 0 ≤ T) {z : ℂ} (hz : 0 < z.im) :
    (∃ u, IsForwardSol W z T u) ↔ z ∈ H \ fwdHull W T := by
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨hz, InteractingSLE.Ito.notMem_fwdHull_of_isForwardSol h.cont hz hT hu⟩
  · intro hh
    exact (InteractingSLE.YuanCorollary13.not_mem_fwdHull_iff h.cont hT hz).1 hh.2

theorem isOpen_Dn (h : Alive W) {T : ℝ} (hT : 0 ≤ T) : IsOpen (Dn W T) := by
  refine IsOpen.inter (isOpen_iff_mem_nhds.2 fun z hz => ?_) Complex.isOpen_slitPlane
  obtain ⟨r, hr, hh⟩ := InteractingSLE.RealContact.Term.exists_alive_near h.cont hT hz
  exact Filter.mem_of_superset (ball_mem_nhds z hr) hh

theorem deriv_fwd (h : Alive W) {T : ℝ} (hT : 0 ≤ T) {z : ℂ} (hz : ∃ u, IsForwardSol W z T u) :
    HasDerivAt (fwdMap W T) (Complex.exp (logDerivFwd W T z)) z := by
  obtain ⟨u, hu⟩ := hz
  obtain ⟨δ, hδ, hlow, hzz⟩ := InteractingSLE.ZhanGT4.exists_aliveDisc_self hu hT
  exact InteractingSLE.ZhanGT4.hasDerivAt_fwdMap_aliveDisc h.cont hu hδ hlow hzz ⟨hT, le_rfl⟩

theorem fwd_conj (h : Alive W) {T : ℝ} (hT : 0 ≤ T) {z : ℂ} (hz : ∃ u, IsForwardSol W z T u) :
    (∃ u, IsForwardSol W (conj z) T u) ∧ fwdMap W T (conj z) = conj (fwdMap W T z) := by
  obtain ⟨u, hu⟩ := hz
  have h1 := InteractingSLE.isForwardSol_conj hu
  exact ⟨⟨_, h1⟩, by rw [InteractingSLE.fwdMap_eq_of_isForwardSol h.cont h1 ⟨hT, le_rfl⟩,
    InteractingSLE.fwdMap_eq_of_isForwardSol h.cont hu ⟨hT, le_rfl⟩]⟩

theorem fwd_inj (h : Alive W) {T : ℝ} (hT : 0 ≤ T) {z w : ℂ} (hz : ∃ u, IsForwardSol W z T u)
    (hw : ∃ u, IsForwardSol W w T u) (he : fwdMap W T z = fwdMap W T w) : z = w := by
  obtain ⟨u, hu⟩ := hz
  obtain ⟨v, hv⟩ := hw
  have h1 := QuantumZipper.FwdHolo.sol_sub_eq hu hv T ⟨hT, le_rfl⟩
  rw [InteractingSLE.fwdMap_eq_of_isForwardSol h.cont hu ⟨hT, le_rfl⟩,
    InteractingSLE.fwdMap_eq_of_isForwardSol h.cont hv ⟨hT, le_rfl⟩] at he
  rw [he, sub_self] at h1
  exact (sub_eq_zero.1 ((mul_eq_zero.1 h1.symm).resolve_right (Complex.exp_ne_zero _))).symm

/-- `U` is the image of the right side of the origin. -/
structure Tip (W : ℝ → ℝ) (U T : ℝ) : Prop where
  lt : ∀ x, 0 < x → U < X W x T
  le : ∀ x, 0 < x → X W x T ≤ U + x

variable {U T : ℝ}

theorem X_surj (h : Alive W) (hT : 0 ≤ T) (hU : Tip W U T) {y : ℝ} (hy : U < y) :
    ∃ x, 0 < x ∧ X W x T = y := by
  set p := (y - U) / 2 with hp
  have hp0 : 0 < p := by rw [hp]; linarith
  set q := y + W T + 1 + p with hq
  have h1 : X W p T < y := (hU.le p hp0).trans_lt (by rw [hp]; linarith)
  have hq0 : ∃ q, p < q ∧ y < X W q T := by
    refine ⟨max (p + 1) (y + W T + 1), by linarith [le_max_left (p + 1) (y + W T + 1)], ?_⟩
    have hm : 0 < max (p + 1) (y + W T + 1) := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    rw [h.X_eq hm hT]
    have := intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) hT fun s hs =>
      (div_pos two_pos (h.X_pos hm hs.1)).le
    linarith [le_max_right (p + 1) (y + W T + 1)]
  obtain ⟨q, hpq, hq1⟩ := hq0
  have hc : ContinuousOn (fun x => X W x T) (Icc p q) := fun x hx => by
    have hx0 : 0 < x := hp0.trans_le hx.1
    have := (deriv_fwd h hT ⟨_, h.isSol hx0 hT⟩).continuousAt
    exact ((Complex.continuous_re.continuousAt.comp this).comp
      Complex.continuous_ofReal.continuousAt).continuousWithinAt
  obtain ⟨x, hx, he⟩ := intermediate_value_Icc hpq.le hc ⟨h1.le, hq1.le⟩
  exact ⟨x, hp0.trans_le hx.1, he⟩

theorem slit_cases {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    0 < z.im ∨ (∃ x : ℝ, 0 < x ∧ z = x) ∨ 0 < (conj z).im := by
  rcases lt_trichotomy z.im 0 with h | h | h
  · right; right; simpa using h
  · right; left
    rcases Complex.mem_slitPlane_iff.1 hz with h1 | h1
    · exact ⟨z.re, h1, Complex.ext rfl (by simp [h])⟩
    · exact absurd h h1
  · left; exact h

theorem Pn_bij (h : Alive W) (hT : 0 < T) (hU : Tip W U T) :
    BijOn (Pn W U T) (Dn W T) Complex.slitPlane := by
  have hd : 0 < X W 1 T - U := by linarith [hU.lt 1 one_pos]
  have hdc : ((X W 1 T - U : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hd.ne'
  have him : ∀ z : ℂ, ((z - U) / ((X W 1 T - U : ℝ) : ℂ)).im = z.im / (X W 1 T - U) := fun z => by
    rw [Complex.div_ofReal_im]; simp
  have hup : ∀ z, 0 < z.im → (∃ u, IsForwardSol W z T u) → 0 < (fwdMap W T z).im := fun z hz ha =>
    QuantumZipper.FwdHolo.mapsTo_fwdMap h.cont hT.le ((alive_iff h hT.le hz).1 ha)
  refine ⟨fun z hz => ?_, fun z hz w hw he => ?_, fun w hw => ?_⟩
  · rw [Complex.mem_slitPlane_iff]
    rcases slit_cases hz.2 with h1 | ⟨x, hx, rfl⟩ | h1
    · right; rw [Pn, him]; exact (div_pos (hup z h1 hz.1) hd).ne'
    · left
      rw [Pn, h.fwdMap_eq hx hT.le, ← Complex.ofReal_sub, ← Complex.ofReal_div, Complex.ofReal_re]
      exact div_pos (by linarith [hU.lt x hx]) hd
    · right
      obtain ⟨a1, a2⟩ := fwd_conj h hT.le hz.1
      have := hup _ h1 a1
      rw [a2, Complex.conj_im] at this
      rw [Pn, him]; exact (div_neg_of_neg_of_pos (by linarith) hd).ne
  · exact fwd_inj h hT.le hz.1 hw.1 (sub_left_injective ((div_left_inj' hdc).1 he))
  · set v : ℂ := w * ((X W 1 T - U : ℝ) : ℂ) + U with hv
    have hvim : v.im = w.im * (X W 1 T - U) := by rw [hv]; simp [Complex.mul_im]
    have hP : ∀ z, fwdMap W T z = v → Pn W U T z = w := fun z hz => by
      rw [Pn, hz, hv]; field_simp; ring
    rcases slit_cases hw with h1 | ⟨x, hx, rfl⟩ | h1
    · obtain ⟨z, hz, he⟩ := QuantumZipper.PushTame.surjOn_fwdMap h.cont h.zero hT
        (show v ∈ H from (by rw [hvim]; exact mul_pos h1 hd : 0 < v.im))
      exact ⟨z, ⟨(alive_iff h hT.le hz.1).2 hz, Complex.mem_slitPlane_iff.2 (.inr (ne_of_gt hz.1))⟩, hP z he⟩
    · obtain ⟨y, hy, he⟩ := X_surj h hT.le hU (y := x * (X W 1 T - U) + U) (by nlinarith)
      refine ⟨y, ⟨⟨_, h.isSol hy hT.le⟩, Complex.mem_slitPlane_iff.2 (.inl (by simpa using hy))⟩, hP _ ?_⟩
      rw [h.fwdMap_eq hy hT.le, he, hv]; push_cast; ring
    · have h2 : 0 < (conj v).im := by
        rw [Complex.conj_im, hvim]; rw [Complex.conj_im] at h1
        have := mul_pos h1 hd; linarith
      obtain ⟨z, hz, he⟩ := QuantumZipper.PushTame.surjOn_fwdMap h.cont h.zero hT
        (show conj v ∈ H from h2)
      obtain ⟨a1, a2⟩ := fwd_conj h hT.le ((alive_iff h hT.le hz.1).2 hz)
      refine ⟨conj z, ⟨a1, Complex.mem_slitPlane_iff.2 (.inr ?_)⟩, hP _ (by rw [a2, he, Complex.conj_conj])⟩
      rw [Complex.conj_im]; exact neg_ne_zero.2 (ne_of_gt hz.1)

theorem Pn_diff (h : Alive W) (hT : 0 ≤ T) : DifferentiableOn ℂ (Pn W U T) (Dn W T) := fun z hz =>
  (((deriv_fwd h hT hz.1).differentiableAt.sub_const _).div_const _).differentiableWithinAt

theorem Pn_one (h : Alive W) (hT : 0 ≤ T) (hU : Tip W U T) : Pn W U T 1 = 1 := by
  have hd : 0 < X W 1 T - U := by linarith [hU.lt 1 one_pos]
  have := h.fwdMap_eq one_pos hT
  rw [Complex.ofReal_one] at this
  rw [Pn, this, ← Complex.ofReal_sub, div_self (Complex.ofReal_ne_zero.2 hd.ne')]

theorem Pn_deriv (h : Alive W) (hT : 0 ≤ T) (hU : Tip W U T) : 0 < deriv (Pn W U T) 1 := by
  have hd : 0 < X W 1 T - U := by linarith [hU.lt 1 one_pos]
  have hs := h.isSol one_pos hT
  rw [Complex.ofReal_one] at hs
  have h1 := ((deriv_fwd h hT ⟨_, hs⟩).sub_const (U : ℂ)).div_const ((X W 1 T - U : ℝ) : ℂ)
  have h2 : logDerivFwd W T 1 = ((-∫ s in (0 : ℝ)..T, 2 / X W 1 s ^ 2 : ℝ) : ℂ) := by
    rw [logDerivFwd, Complex.ofReal_neg, ← intervalIntegral.integral_ofReal]
    congr 1
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le hT] at hs
    have := h.fwdMap_eq one_pos hs.1
    rw [Complex.ofReal_one] at this
    simp only [this]; push_cast; rfl
  have h3 : deriv (Pn W U T) 1 = _ := h1.deriv
  rw [h3, h2, ← Complex.ofReal_exp, ← Complex.ofReal_div]
  exact Complex.zero_lt_real.2 (div_pos (Real.exp_pos _) hd)

/-- The model map onto the slit plane. -/
def Sm (w : ℂ) : ℂ := -slitDiskMap (-w)

theorem neg_ball : ∀ w : ℂ, w ∈ ball (0 : ℂ) 1 → -w ∈ ball (0 : ℂ) 1 := fun w hw => by
  simpa using hw

theorem Sm_props : DifferentiableOn ℂ Sm (ball 0 1) ∧ InjOn Sm (ball 0 1) ∧
    Sm '' ball 0 1 = Complex.slitPlane ∧ Sm 0 = 1 ∧ 0 < deriv Sm 0 := by
  refine ⟨?_, ?_, ?_, by simp [Sm, slitDiskMap_zero], ?_⟩
  · exact (differentiableOn_slitDiskMap.comp differentiableOn_id.neg neg_ball).neg
  · intro z hz w hw he
    exact neg_injective (injOn_slitDiskMap (neg_ball z hz) (neg_ball w hw) (neg_injective he))
  · ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      have : slitDiskMap (-w) ∈ slitNeg := image_slitDiskMap ▸ mem_image_of_mem _ (neg_ball w hw)
      exact this
    · intro hz
      have : -z ∈ slitNeg := by show -(-z) ∈ Complex.slitPlane; rwa [neg_neg]
      rw [← image_slitDiskMap] at this
      obtain ⟨w, hw, he⟩ := this
      exact ⟨-w, neg_ball w hw, by simp [Sm, he]⟩
  · have h0 : HasDerivAt slitDiskMap 4 0 := by
      have := (differentiableOn_slitDiskMap.differentiableAt
        (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasDerivAt
      rwa [deriv_slitDiskMap_zero] at this
    have h1 : HasDerivAt (fun w : ℂ => -w) (-1) 0 := (hasDerivAt_id (0 : ℂ)).neg
    have h2 : HasDerivAt Sm (-(4 * -1)) 0 := by
      have h0' : HasDerivAt slitDiskMap 4 (-(0 : ℂ)) := by rwa [neg_zero]
      exact (h0'.comp (0 : ℂ) h1).neg
    rw [h2.deriv]; norm_num

/-- **Convergence of the normalised flow to the chart coordinate.** -/
theorem slit_limit (h : Alive W) {U : ℕ → ℝ} (hU : ∀ n : ℕ, Tip W (U n) (n + 1)) {φ : ℂ → ℂ}
    (hφd : DifferentiableOn ℂ φ Complex.slitPlane) (hφi : InjOn φ Complex.slitPlane) (hφ1 : φ 1 = 1)
    (hφ' : 0 < deriv φ 1) (hin : ∀ n : ℕ, φ '' Complex.slitPlane ⊆ Dn W (n + 1))
    (hfr : ∀ w ∈ frontier (φ '' Complex.slitPlane), ∃ N : ℕ, ∀ n ≥ N, w ∉ Dn W (n + 1))
    {F : ℝ → ℝ} (hF : ∀ s, 0 < s → 0 < F s ∧ φ s = F s) (hFm : StrictMonoOn F (Ioi 0)) {s : ℝ}
    (hs : 0 < s) :
    Tendsto (fun n : ℕ => (X W (F s) (n + 1) - U n) / (X W 1 (n + 1) - U n)) atTop (𝓝 s) := by
  have hT : ∀ n : ℕ, (0 : ℝ) < n + 1 := fun n => by positivity
  set O := φ '' Complex.slitPlane with hO
  have hsp := Complex.isOpen_slitPlane
  have h1s : (1 : ℂ) ∈ Complex.slitPlane := Complex.one_mem_slitPlane
  have hOo : IsOpen O := QuantumZipper.CA.Koebe.isOpen_image_of_injOn hsp hφd hφi subset_rfl hsp
  have h1O : (1 : ℂ) ∈ O := ⟨1, h1s, hφ1⟩
  have hinv := hφi.leftInvOn_invFunOn (f := φ)
  set Φ := invFunOn φ Complex.slitPlane with hΦ
  have hbO : BijOn φ Complex.slitPlane O := hφi.bijOn_image
  have hbΦ : BijOn Φ O Complex.slitPlane := hbO.symm hbO.invOn_invFunOn.symm
  have hdΦ : ∀ z ∈ Complex.slitPlane, HasDerivAt Φ (deriv φ z)⁻¹ (φ z) := fun z hz =>
    QuantumZipper.CA.Koebe.hasDerivAt_invFunOn_of_injOn hsp hφd hφi hz
  obtain ⟨S1, S2, S3, S4, S5⟩ := Sm_props
  have hker : KernelConvergesTo (fun n : ℕ => Dn W (n + 1)) O 1 := by
    refine ⟨Or.inr ⟨hOo, ?_, ?_, h1O, fun w hw => ⟨O, hOo.mem_nhds hw, Eventually.of_forall hin⟩⟩,
      fun w hw => ?_⟩
    · exact ((StarConvex.isPathConnected Complex.starConvex_one_slitPlane h1s).isConnected).image φ hφd.continuousOn
    · intro hu
      have : (0 : ℂ) ∈ Dn W ((0 : ℕ) + 1) := hin 0 (hu ▸ mem_univ _)
      exact Complex.zero_notMem_slitPlane this.2
    · obtain ⟨N, hN⟩ := hfr w hw
      have hcl : ∀ n : ℕ, w ∈ closure (Dn W (n + 1)) := fun n => closure_mono (hin n) hw.1
      have h0 : ∀ n : ℕ, (0 : ℂ) ∈ frontier (Dn W (n + 1)) := fun n => by
        rw [(isOpen_Dn h (hT n).le).frontier_eq]
        refine ⟨?_, fun h0 => Complex.zero_notMem_slitPlane h0.2⟩
        rw [Metric.mem_closure_iff]
        intro ε hε
        refine ⟨((ε / 2 : ℝ) : ℂ), ⟨⟨_, h.isSol (half_pos hε) (hT n).le⟩,
          Complex.mem_slitPlane_iff.2 (.inl (by simpa using hε))⟩, ?_⟩
        rw [dist_comm, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
        linarith
      refine ⟨fun n => if N ≤ n then w else 0, fun n => ?_, ?_⟩
      · by_cases hn : N ≤ n
        · simp only [hn, ite_true]
          rw [(isOpen_Dn h (hT n).le).frontier_eq]
          exact ⟨hcl n, hN n hn⟩
        · simp only [hn, ite_false]; exact h0 n
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop N] with n hn
        simp [hn]
  have hlim := kernel_theorem_of_model S1 S2 S3 S4 S5 (fun n => isOpen_Dn h (hT n).le)
    (Φ := fun n => Pn W (U n) (n + 1)) (Φi := Φ)
    (fun n => Pn_diff h (hT n).le) (fun n => Pn_bij h (hT n) (hU n)) (fun n => hin n h1O)
    (fun n => Pn_one h (hT n).le (hU n)) (fun n => Pn_deriv h (hT n).le (hU n)) hOo
    (fun z hz => by
      obtain ⟨w, hw, rfl⟩ := hz
      exact (hdΦ w hw).differentiableAt.differentiableWithinAt) hbΦ h1O
    (by have := hinv h1s; rwa [hφ1] at this)
    (by
      have := (hdΦ 1 h1s).deriv
      rw [hφ1] at this
      rw [this]
      obtain ⟨hr, he⟩ := Complex.pos_iff.1 hφ'
      have h2 : deriv φ 1 = ((deriv φ 1).re : ℂ) := Complex.ext rfl (by simp [← he])
      rw [h2, ← Complex.ofReal_inv]; exact Complex.zero_lt_real.2 (inv_pos.2 hr)) hker
  -- the inverse maps on the positive axis
  have hpt : ∀ q : ℝ, 0 < q → (q : ℂ) ∈ Complex.slitPlane := fun q hq =>
    Complex.mem_slitPlane_iff.2 (.inl (by simpa using hq))
  have hinvΦ : ∀ q : ℝ, 0 < q → invFunOn Φ O (q : ℂ) = F q := fun q hq => by
    have h1 : Φ (φ q) = q := hinv (hpt q hq)
    have h2 := hbΦ.injOn.leftInvOn_invFunOn (mem_image_of_mem φ (hpt q hq))
    rw [h1] at h2
    rw [h2, (hF q hq).2]
  let G : ℕ → ℝ → ℝ := fun n x => (X W x (n + 1) - U n) / (X W 1 (n + 1) - U n)
  have hd : ∀ n : ℕ, 0 < X W 1 (n + 1) - U n := fun n => by linarith [(hU n).lt 1 one_pos]
  have hG : ∀ (n : ℕ) (x : ℝ), 0 < x → Pn W (U n) (n + 1) x = G n x := fun n x hx => by
    rw [Pn, h.fwdMap_eq hx (hT n).le]; simp only [G]; push_cast; rfl
  have hGm : ∀ n x y, 0 < x → 0 < y → G n x ≤ G n y → x ≤ y := fun n x y hx hy hxy => by
    by_contra hlt
    push Not at hlt
    have h1 := h.X_lt hy hlt (hT n).le
    have h2 : G n y < G n x := div_lt_div_of_pos_right (by linarith) (hd n)
    linarith
  have hinvP : ∀ n (q : ℝ), 0 < q → ∃ x, 0 < x ∧ G n x = q ∧
      invFunOn (Pn W (U n) (n + 1)) (Dn W (n + 1)) (q : ℂ) = x := fun n q hq => by
    obtain ⟨x, hx, he⟩ := X_surj h (hT n).le (hU n) (y := q * (X W 1 (n + 1) - U n) + U n)
      (by have := mul_pos hq (hd n); linarith)
    have hGx : G n x = q := by simp only [G]; rw [he, add_sub_cancel_right, mul_div_assoc, div_self (hd n).ne', mul_one]
    refine ⟨x, hx, hGx, ?_⟩
    have h1 := (Pn_bij h (hT n) (hU n)).injOn.leftInvOn_invFunOn
      (show (x : ℂ) ∈ Dn W (n + 1) from ⟨⟨_, h.isSol hx (hT n).le⟩, hpt x hx⟩)
    rwa [hG n x hx, hGx] at h1
  have key : ∀ q : ℝ, 0 < q → Tendsto (fun n : ℕ =>
      (invFunOn (Pn W (U n) (n + 1)) (Dn W (n + 1)) (q : ℂ)).re) atTop (𝓝 (F q)) := fun q hq => by
    have h1 := hlim.tendsto_at (hpt q hq)
    rw [hinvΦ q hq] at h1
    exact (Complex.continuous_re.tendsto _).comp h1
  have hFs := (hF s hs).1
  rw [Metric.tendsto_atTop]
  intro ε hε
  set e := min (ε / 2) (s / 2) with he
  have he0 : 0 < e := lt_min (by linarith) (by linarith)
  have hes : e ≤ s / 2 := min_le_right _ _
  have heε : e ≤ ε / 2 := min_le_left _ _
  have q1 : 0 < s - e := by linarith
  have q2 : 0 < s + e := by linarith
  have k1 := (key _ q1).eventually_lt_const (hFm q1 hs (by linarith))
  have k2 := (key _ q2).eventually_const_lt (hFm hs q2 (by linarith))
  obtain ⟨N, hN⟩ := eventually_atTop.1 (k1.and k2)
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨c1, c2⟩ := hN n hn
  obtain ⟨x1, hx1, hG1, hi1⟩ := hinvP n _ q1
  obtain ⟨x2, hx2, hG2, hi2⟩ := hinvP n _ q2
  rw [hi1, Complex.ofReal_re] at c1
  rw [hi2, Complex.ofReal_re] at c2
  have g1 : s - e < G n (F s) := by
    by_contra hc
    push Not at hc
    exact absurd (hGm n _ _ hFs hx1 (by rw [hG1]; exact hc)) (not_le.2 c1)
  have g2 : G n (F s) < s + e := by
    by_contra hc
    push Not at hc
    exact absurd (hGm n _ _ hx2 hFs (by rw [hG2]; exact hc)) (not_le.2 c2)
  show dist (G n (F s)) s < ε
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end IGBlueprint.Lib.ExtZhan

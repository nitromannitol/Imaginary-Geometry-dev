import IGBlueprint.Lib.N8_1FinBack
import IGBlueprint.Lib.N7_3FinAff
import IGBlueprint.Lib.N7_3FinSeen
import IGBlueprint.Lib.N4_5U
import IGBlueprint.Lib.StrongMarkovConcat
import IGBlueprint.Lib.CurveBorel

/-!
# Node 8.2: charts of the half-plane minus a remote set

`cc_id`: injective charts of the half-plane that fix `0`, `1`, `∞` and cover larger and larger half
disks, the real points by real points, converge to the identity uniformly up to the boundary and at `∞`.
`cc_affine`: the same with other values at `0` and `1`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Classical

namespace IGBlueprint.Lib.N8_2Fin

open IGBlueprint
open IGBlueprint.Lib.N8_1Fin (CC CC.const CC.comp CC.congr)
open IGBlueprint.Lib.N7_3Fin (Emb realPt_mem realPt_inj realPt_zero)
open QuantumZipper (Hbar)

/-- The chart covers the part of radius `r`. -/
structure Covers (f : SphereMap) (r : ℝ) : Prop where
  up : ∀ z ∈ H, ‖z‖ < r → pt z ∈ f '' half
  re : ∀ x : ℝ, |x| < r → ∃ y : ℝ, f (realPt y) = realPt x

/-- The inverse of a chart in coordinates. -/
def bck (f : SphereMap) (z : ℂ) : ℂ := value (InverseOn f (closure half) (pt z))

theorem continuousAt_value_WS {x : Sph} (hx : x ≠ pole) : ContinuousAt value x := by
  rw [← N17_2Chart.pt_value hx]
  show ContinuousAt value ((value x : OnePoint ℂ))
  rw [OnePoint.continuousAt_coe]
  exact continuousAt_id

variable {f : SphereMap} {r : ℝ}

theorem bck_of (hf : Emb f) {p : Sph} (hp : p ∈ closure half) {z : ℂ} (h : f p = pt z) :
    pt (bck f z) = p := by
  have h1 : InverseOn f (closure half) (pt z) ∈ closure half ∧ f (InverseOn f (closure half) (pt z)) = pt z :=
    Classical.epsilon_spec (p := fun x => x ∈ closure half ∧ f x = pt z) ⟨p, hp, h⟩
  have h2 : InverseOn f (closure half) (pt z) = p := hf.inj h1.1 hp (h1.2.trans h.symm)
  have h3 : p ≠ pole := fun e => by
    rw [e, hf.inf] at h
    exact OnePoint.infty_ne_coe z h
  unfold bck
  rw [h2]
  exact N17_2Chart.pt_value h3

theorem Covers.ex (h : Covers f r) {z : ℂ} (hz : z ∈ Hbar) (hr : ‖z‖ < r) :
    ∃ p ∈ closure half, f p = pt z := by
  rcases (show 0 ≤ z.im from hz).eq_or_lt with h0 | h0
  · have hzr : z = (z.re : ℂ) := Complex.ext rfl (by simp [← h0])
    obtain ⟨y, hy⟩ := h.re z.re ((Complex.abs_re_le_norm z).trans_lt hr)
    exact ⟨_, realPt_mem y, by rw [hy]; exact congrArg pt hzr.symm⟩
  · obtain ⟨p, hp, e⟩ := h.up z h0 hr
    exact ⟨p, subset_closure hp, e⟩

theorem Covers.spec (h : Covers f r) (hf : Emb f) {z : ℂ} (hz : z ∈ Hbar) (hr : ‖z‖ < r) :
    pt (bck f z) ∈ closure half ∧ f (pt (bck f z)) = pt z := by
  obtain ⟨p, hp, e⟩ := h.ex hz hr
  rw [bck_of hf hp e]
  exact ⟨hp, e⟩

theorem Covers.memH (h : Covers f r) (hf : Emb f) {z : ℂ} (hz : z ∈ H) (hr : ‖z‖ < r) :
    bck f z ∈ H ∧ localCoord f (bck f z) = z := by
  obtain ⟨p, ⟨w, hw, rfl⟩, e⟩ := h.up z hz hr
  have h1 : bck f z = w := OnePoint.coe_injective (bck_of hf (subset_closure ⟨w, hw, rfl⟩) e)
  rw [h1]
  refine ⟨hw, ?_⟩
  show value (f (pt w)) = z
  rw [e]
  rfl

theorem bck_cont (h : Covers f r) (hf : Emb f) : ContinuousOn (bck f) (Hbar ∩ ball 0 r) := by
  intro z ⟨hz, hzr⟩
  have hzr' : ‖z‖ < r := by simpa using hzr
  have h1 : Tendsto (fun w => pt (bck f w)) (𝓝[Hbar ∩ ball 0 r] z) (𝓝 (pt (bck f z))) := by
    refine tendsto_of_seq_tendsto fun u hu => ?_
    obtain ⟨h2, h3⟩ := tendsto_nhdsWithin_iff.1 hu
    obtain ⟨N, hN⟩ := eventually_atTop.1 h3
    refine (tendsto_add_atTop_iff_nat N).1 ?_
    have h4 : ∀ n, u (n + N) ∈ Hbar ∧ ‖u (n + N)‖ < r := fun n => by
      have := hN (n + N) (Nat.le_add_left _ _)
      exact ⟨this.1, by simpa using this.2⟩
    refine (N8_1Fin.CC.const hf.cont).inv hf.inj (fun n => (h.spec hf (h4 n).1 (h4 n).2).1)
      (h.spec hf hz hzr').1 ?_
    have h5 : ∀ n, f (((fun w => pt (bck f w)) ∘ u) (n + N)) = pt (u (n + N)) := fun n =>
      (h.spec hf (h4 n).1 (h4 n).2).2
    rw [(h.spec hf hz hzr').2]
    refine Tendsto.congr (fun n => (h5 n).symm) ?_
    exact (OnePoint.continuous_coe.tendsto z).comp (h2.comp (tendsto_add_atTop_nat N))
  have h2 : Tendsto value (𝓝 (pt (bck f z))) (𝓝 (bck f z)) := continuousAt_value_WS (OnePoint.coe_ne_infty _)
  have h4 := h2.comp h1
  exact h4

theorem bck_diff (h : Covers f r) (hf : Emb f) : DifferentiableOn ℂ (bck f) (H ∩ ball 0 r) := by
  intro z ⟨hz, hzr⟩
  have hO : IsOpen (H ∩ ball (0 : ℂ) r) := QuantumZipper.isOpen_H.inter isOpen_ball
  have e : ∀ w ∈ H ∩ ball (0 : ℂ) r, bck f w = Function.invFunOn (localCoord f) H w := fun w hw => by
    obtain ⟨h1, h2⟩ := h.memH hf hw.1 (by simpa using hw.2)
    have h3 : ∃ v ∈ H, localCoord f v = w := ⟨_, h1, h2⟩
    exact hf.injH h1 (Function.invFunOn_mem h3) (h2.trans (Function.invFunOn_eq h3).symm)
  obtain ⟨h1, h2⟩ := h.memH hf hz (by simpa using hzr)
  have h3 := QuantumZipper.CA.Koebe.hasDerivAt_invFunOn_of_injOn QuantumZipper.isOpen_H hf.diff hf.injH h1
  rw [h2] at h3
  refine DifferentiableAt.differentiableWithinAt (h3.differentiableAt.congr_of_eventuallyEq ?_)
  filter_upwards [hO.mem_nhds ⟨hz, hzr⟩] with w hw using e w hw

/-- The inverses converge to the identity. -/
theorem bck_tendsto {f : ℕ → SphereMap} (hf : ∀ j, Emb (f j)) (h0 : ∀ j, f j (pt 0) = pt 0)
    (h1 : ∀ j, f j (pt 1) = pt 1) {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) (hc : ∀ j, Covers (f j) (r j))
    (ρ : ℝ) : TendstoUniformlyOn (fun j => bck (f j)) id atTop (Hbar ∩ closedBall 0 ρ) := by
  have hp : ∀ x : ℝ, pt (x : ℂ) ∈ closure half := realPt_mem
  refine (N4_5U.tendsto_id_of_real hr (fun j => bck_diff (hc j) (hf j)) (fun j z hz w hw e => ?_)
    (fun j z hz => ((hc j).memH (hf j) hz.1 (by simpa using hz.2)).1) (fun j => bck_cont (hc j) (hf j))
    (fun j z hz hz0 => ?_) (fun j => ?_) (fun j => ?_) ρ).1
  · rw [← ((hc j).memH (hf j) hz.1 (by simpa using hz.2)).2, e,
      ((hc j).memH (hf j) hw.1 (by simpa using hw.2)).2]
  · have hzr : z = (z.re : ℂ) := Complex.ext rfl (by simp [hz0])
    obtain ⟨y, hy⟩ := (hc j).re z.re ((Complex.abs_re_le_norm z).trans_lt (by simpa using hz))
    have h2 : bck (f j) z = (y : ℂ) := OnePoint.coe_injective (bck_of (hf j) (realPt_mem y) (by
      rw [hy]; exact congrArg pt hzr.symm))
    rw [h2, Complex.ofReal_im]
  · have := bck_of (hf j) (p := pt 0) (z := 0) (by simpa using hp 0) (h0 j)
    exact OnePoint.coe_injective this
  · have := bck_of (hf j) (p := pt 1) (z := 1) (by simpa using hp 1) (h1 j)
    exact OnePoint.coe_injective this

/-- A finite limit of the images gives the limit of the points. -/
theorem back_lim {f : ℕ → SphereMap} (hf : ∀ j, Emb (f j)) (h0 : ∀ j, f j (pt 0) = pt 0)
    (h1 : ∀ j, f j (pt 1) = pt 1) {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) (hc : ∀ j, Covers (f j) (r j))
    {ns : ℕ → ℕ} (hns : Tendsto ns atTop atTop) {p : ℕ → Sph} (hp : ∀ᶠ i in atTop, p i ∈ closure half)
    {w : ℂ} (hl : Tendsto (fun i => f (ns i) (p i)) atTop (𝓝 (pt w))) : Tendsto p atTop (𝓝 (pt w)) := by
  have hv : Tendsto (fun i => value (f (ns i) (p i))) atTop (𝓝 w) :=
    (continuousAt_value_WS (OnePoint.coe_ne_infty w)).tendsto.comp hl
  have hne : ∀ᶠ i in atTop, f (ns i) (p i) ≠ pole :=
    hl.eventually (isOpen_compl_singleton.mem_nhds (OnePoint.coe_ne_infty w))
  have hev : ∀ᶠ i in atTop, value (f (ns i) (p i)) ∈ Hbar ∩ closedBall 0 (‖w‖ + 1) ∧
      p i = pt (bck (f (ns i)) (value (f (ns i) (p i)))) := by
    have h2 : ∀ᶠ i in atTop, ‖value (f (ns i) (p i))‖ < ‖w‖ + 1 := hv.norm.eventually (gt_mem_nhds (by linarith))
    filter_upwards [hne, hp, h2] with i a1 a2 a3
    have a4 : f (ns i) (p i) = pt (value (f (ns i) (p i))) := (N17_2Chart.pt_value a1).symm
    refine ⟨⟨?_, by simpa using a3.le⟩, (bck_of (hf _) a2 a4).symm⟩
    have := (hf (ns i)).maps a2
    rw [a4] at this
    exact N1_1.mem_closure_half this
  have hU := (tendstoUniformlyOn_iff.1 (bck_tendsto hf h0 h1 hr hc (‖w‖ + 1)))
  have h3 : Tendsto (fun i => bck (f (ns i)) (value (f (ns i) (p i)))) atTop (𝓝 w) := by
    have h4 : Tendsto (fun i => bck (f (ns i)) (value (f (ns i) (p i))) - value (f (ns i) (p i)))
        atTop (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [hns.eventually (hU ε hε), hev] with i a1 a2
      have := a1 _ a2.1
      rw [dist_eq_norm] at this
      rw [dist_zero_right, norm_sub_rev]
      exact this
    have := h4.add hv
    simpa using this
  refine ((OnePoint.continuous_coe.tendsto w).comp h3).congr' ?_
  filter_upwards [hev] with i a1 using a1.2.symm

theorem cc_id {f : ℕ → SphereMap} (hf : ∀ j, Emb (f j)) (h0 : ∀ j, f j (pt 0) = pt 0)
    (h1 : ∀ j, f j (pt 1) = pt 1) {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) (hc : ∀ j, Covers (f j) (r j)) :
    CC f id := by
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have := CurveBorel.sph_secondCountable
  intro q hq
  refine tendsto_of_seq_tendsto fun x hx => ?_
  have hn : Tendsto (fun i => (x i).1) atTop atTop := tendsto_fst.comp hx
  obtain ⟨hp, hpm⟩ := tendsto_nhdsWithin_iff.1 (tendsto_snd.comp hx)
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  have hpm' := hns.eventually hpm
  obtain ⟨a, ha, φ, hφ, hlim⟩ := hK.tendsto_subseq' (x := fun i => f (x (ns i)).1 (x (ns i)).2)
    (hpm'.mono fun i hi => (hf _).maps hi).frequently
  refine ⟨φ, ?_⟩
  suffices h : a = q by
    rw [← h]
    exact hlim
  have hn' : Tendsto (fun i => (x (ns (φ i))).1) atTop atTop := hn.comp (hns.comp hφ.tendsto_atTop)
  have hp' : Tendsto (fun i => (x (ns (φ i))).2) atTop (𝓝 q) := hp.comp (hns.comp hφ.tendsto_atTop)
  have hpm2 : ∀ᶠ i in atTop, (x (ns (φ i))).2 ∈ closure half := hφ.tendsto_atTop.eventually hpm'
  induction a using OnePoint.rec with
  | coe w => exact tendsto_nhds_unique (back_lim hf h0 h1 hr hc hn' hpm2 hlim) hp'
  | infty =>
    by_contra hqp
    have hqp : q ≠ pole := fun e => hqp e.symm
    set z := value q with hz
    have hqz : q = pt z := (N17_2Chart.pt_value hqp).symm
    -- the points in coordinates
    have hv : Tendsto (fun i => value (x (ns (φ i))).2) atTop (𝓝 z) :=
      (continuousAt_value_WS hqp).tendsto.comp hp'
    have hfin : ∀ᶠ i in atTop, (x (ns (φ i))).2 ≠ pole := hp'.eventually (isOpen_compl_singleton.mem_nhds hqp)
    have hfar : ∀ᶠ i in atTop, f (x (ns (φ i))).1 (x (ns (φ i))).2 ∉ pt '' closedBall 0 (‖z‖ + 1) := by
      have hcl : IsClosed (pt '' closedBall (0 : ℂ) (‖z‖ + 1)) :=
        ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed
      exact hlim.eventually (hcl.isOpen_compl.mem_nhds fun ⟨w, _, hw⟩ => OnePoint.coe_ne_infty w hw)
    -- a point of the segment whose image is at distance `‖z‖ + 1`
    have hex : ∀ᶠ i in atTop, ∃ τ ∈ Icc (0 : ℝ) 1, pt ((τ : ℂ) * value (x (ns (φ i))).2) ∈ closure half ∧
        ∃ w : ℂ, w ∈ closedBall (0 : ℂ) (‖z‖ + 1) ∧ ‖w‖ = ‖z‖ + 1 ∧
          f (x (ns (φ i))).1 (pt ((τ : ℂ) * value (x (ns (φ i))).2)) = pt w := by
      filter_upwards [hfin, hfar, hpm2] with i a1 a2 a3
      set g := f (x (ns (φ i))).1 with hg
      set v := value (x (ns (φ i))).2 with hv'
      have a4 : (x (ns (φ i))).2 = pt v := (N17_2Chart.pt_value a1).symm
      have him : 0 ≤ v.im := by rw [a4] at a3; exact N1_1.mem_closure_half a3
      have hseg : ∀ τ : ℝ, 0 ≤ τ → pt ((τ : ℂ) * v) ∈ closure half := fun τ hτ => by
        refine StrongMarkov.pt_mem_closure_half' ?_
        simpa using mul_nonneg hτ him
      have hgn : ∀ τ : ℝ, 0 ≤ τ → g (pt ((τ : ℂ) * v)) ≠ pole := fun τ hτ e =>
        OnePoint.coe_ne_infty _ ((hf _).inj (hseg τ hτ) N17_2Chart.pole_mem (e.trans (hf _).inf.symm))
      have hcont : ContinuousOn (fun τ : ℝ => ‖value (g (pt ((τ : ℂ) * v)))‖) (Icc 0 1) := by
        refine ContinuousOn.norm fun τ hτ => ?_
        refine (continuousAt_value_WS (hgn τ hτ.1)).tendsto.comp ?_
        refine ((hf _).cont _ (hseg τ hτ.1)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
        · have : Continuous fun τ : ℝ => pt ((τ : ℂ) * v) :=
            OnePoint.continuous_coe.comp (Complex.continuous_ofReal.mul continuous_const)
          exact (this.tendsto τ).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with τ' hτ' using hseg τ' hτ'.1
      have b0 : ‖value (g (pt (((0 : ℝ) : ℂ) * v)))‖ ≤ ‖z‖ + 1 := by
        rw [Complex.ofReal_zero, zero_mul, hg, h0]
        show ‖(0 : ℂ)‖ ≤ _
        rw [norm_zero]; positivity
      have b1 : ‖z‖ + 1 ≤ ‖value (g (pt (((1 : ℝ) : ℂ) * v)))‖ := by
        rw [Complex.ofReal_one, one_mul, ← a4]
        by_contra hlt
        refine a2 ⟨value (g (x (ns (φ i))).2), ?_, N17_2Chart.pt_value fun e => ?_⟩
        · simpa using (not_le.1 hlt).le
        · have := hgn 1 zero_le_one
          rw [Complex.ofReal_one, one_mul, ← a4] at this
          exact this e
      obtain ⟨τ, hτ, he⟩ := intermediate_value_Icc zero_le_one hcont ⟨b0, b1⟩
      exact ⟨τ, hτ, hseg τ hτ.1, value (g (pt ((τ : ℂ) * v))), by simpa using he.le, he,
        (N17_2Chart.pt_value (hgn τ hτ.1)).symm⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1 hex
    choose! τ hτ hτm w hw hwn hfw using hN
    obtain ⟨b, hb, ψ, hψ, hlw⟩ := (isCompact_closedBall (0 : ℂ) (‖z‖ + 1)).tendsto_subseq
      (x := fun i => w (i + N)) fun i => hw _ (Nat.le_add_left _ _)
    have hbn : ‖b‖ = ‖z‖ + 1 := by
      refine tendsto_nhds_unique hlw.norm ?_
      simp only [Function.comp_apply, hwn _ (Nat.le_add_left N _)]
      exact tendsto_const_nhds
    have hsh : Tendsto (fun i => ψ i + N) atTop atTop := (tendsto_add_atTop_nat N).comp hψ.tendsto_atTop
    have h2 := back_lim hf h0 h1 hr hc (hn'.comp hsh)
      (p := fun i => pt ((τ (ψ i + N) : ℂ) * value (x (ns (φ (ψ i + N)))).2))
      (.of_forall fun i => hτm _ (Nat.le_add_left _ _)) (w := b) (by
        refine ((OnePoint.continuous_coe.tendsto b).comp hlw).congr fun i => ?_
        exact (hfw (ψ i + N) (Nat.le_add_left _ _)).symm)
    have h3 : Tendsto (fun i => (τ (ψ i + N) : ℂ) * value (x (ns (φ (ψ i + N)))).2) atTop (𝓝 b) :=
      (continuousAt_value_WS (OnePoint.coe_ne_infty b)).tendsto.comp h2
    have h4 : ‖b‖ ≤ ‖z‖ := by
      refine le_of_tendsto_of_tendsto' h3.norm ((hv.comp hsh).norm) fun i => ?_
      have := hτ (ψ i + N) (Nat.le_add_left _ _)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg this.1]
      exact mul_le_of_le_one_left (norm_nonneg _) this.2
    linarith

theorem aff_comp {a b : ℝ} (ha : 0 < a) (p : Sph) :
    N17_2Chart.aff a b (N17_2Chart.aff a⁻¹ (-(a⁻¹ * b)) p) = p := by
  have hc : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  induction p using OnePoint.rec with
  | infty => rfl
  | coe z =>
    show pt ((a : ℂ) * (((a⁻¹ : ℝ) : ℂ) * z + ((-(a⁻¹ * b) : ℝ) : ℂ)) + b) = pt z
    congr 1
    push_cast
    field_simp
    ring

/-- **Charts of the half-plane minus a remote set converge to the affine map.** -/
theorem cc_affine {f : ℕ → SphereMap} (hf : ∀ j, Emb (f j)) {a b : ℝ} (ha : 0 < a)
    (h0 : ∀ j, f j (pt 0) = realPt b) (h1 : ∀ j, f j (realPt 1) = realPt (a + b)) {r : ℕ → ℝ}
    (hr : Tendsto r atTop atTop) (hc : ∀ j, Covers (f j) (r j)) : CC f (N17_2Chart.aff a b) := by
  have ha' : 0 < a⁻¹ := inv_pos.2 ha
  set A := N17_2Chart.aff a b with hA
  set A' := N17_2Chart.aff a⁻¹ (-(a⁻¹ * b)) with hA'
  have eA : Emb A := Emb.aff ha b
  have eA' : Emb A' := Emb.aff ha' _
  have hreal : ∀ x : ℝ, A' (realPt x) = realPt (a⁻¹ * (x - b)) := fun x => by
    rw [hA', N7_3Fin.aff_realPt]; congr 1; ring
  have hback : ∀ p, A' (A p) = p := fun p => by
    have h := aff_comp (a := a⁻¹) (b := -(a⁻¹ * b)) ha' p
    rw [inv_inv, show -(a * -(a⁻¹ * b)) = b by field_simp] at h
    exact h
  have hg := cc_id (f := fun j => A' ∘ f j) (fun j => eA'.comp (hf j)) (fun j => ?_) (fun j => ?_)
    (r := fun j => a⁻¹ * (r j - |b|)) ((tendsto_atTop_add_const_right _ (-|b|) hr).const_mul_atTop ha')
    fun j => ⟨fun z hz hzr => ?_, fun x hx => ?_⟩
  · refine ((CC.const eA.cont).comp hg (fun j => (eA'.comp (hf j)).maps) (mapsTo_id _)).congr
      (.of_forall fun j p _ => ?_) fun p _ => rfl
    exact (aff_comp ha _).symm
  · show A' (f j (pt 0)) = pt 0
    rw [h0, hreal, sub_self, mul_zero, realPt_zero]
  · show A' (f j (realPt 1)) = realPt 1
    rw [h1, hreal, add_sub_cancel_right, inv_mul_cancel₀ ha.ne']
  · have h2 : (a : ℂ) * z + b ∈ H := by
      show 0 < ((a : ℂ) * z + b).im
      simpa using mul_pos ha hz
    have h3 : ‖(a : ℂ) * z + b‖ < r j := by
      refine (norm_add_le _ _).trans_lt ?_
      rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ha.le, Real.norm_eq_abs]
      have := mul_lt_mul_of_pos_left hzr ha
      rw [← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul] at this
      linarith
    obtain ⟨p, hp, e⟩ := (hc j).up _ h2 h3
    exact ⟨p, hp, by rw [Function.comp_apply, e]; exact hback (pt z)⟩
  · have h3 : |a * x + b| < r j := by
      refine (abs_add_le _ _).trans_lt ?_
      rw [abs_mul, abs_of_pos ha]
      have := mul_lt_mul_of_pos_left hx ha
      rw [← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul] at this
      linarith
    obtain ⟨y, hy⟩ := (hc j).re _ h3
    refine ⟨y, ?_⟩
    rw [Function.comp_apply, hy, hreal]
    congr 1
    field_simp
    ring

end IGBlueprint.Lib.N8_2Fin

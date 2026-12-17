import IGBlueprint.Lib.N4_5ZG
import QuantumZipper.Proofs.Thm18.ASepCentre
import QuantumZipper.Proofs.Loewner.ForwardFlow
import QuantumZipper.Proofs.Thm11.ForwardTamed
import QuantumZipper.Proofs.Zipper.B5LocF1Assembly
import InteractingSLE.Spec.Sec2.T2426Cert
import InteractingSLE.Spec.ZhanGT4.D9Clear

/-!
# Node 4.5, the jump limits (d): the forward map at an unswallowed point

* `tendsto_fwdMap`: the forward map at time `T` is continuous at a point `z₀` alive up to `T`
  along points alive up to `T` (the Gronwall bound of `ASep`, with a first-exit
  argument for the lower bound).
* `alive_of_not_hull`: points of `ℍ` off the hull at time `T` are alive up to `T`.
* `tendsto_univ_pt`: maps univalent on growing half-discs converge to the identity at real points.
* `re_pos_of_alive`, `re_neg_of_alive`, `right_eq`, `left_eq`: at an unswallowed force point the
  force path is `V - W = Re f_s(x)`, of the sign of `x`.
* `pre`: the radius, the pocket off the hull and the boundary limits at the closing time.
* `jump_of_bval`: a renormalized jump equal to the boundary value at a real point `y` tends to `y`.
* `base_data`: the chart image of a side-ray point is a real point with a half-ball in the pocket.
* **`base_right`, `base_left`**: condition (d) at the base points: the renormalized jump of a force
  point `x = chart(y)` on the base tends to `y`.
-/

set_option autoImplicit false

noncomputable section

open Set Metric Filter Topology Complex
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N4_5ZH

open QuantumZipper (fwdMap fwdHull IsForwardSol)

/-- **The forward flow from a nearby alive point stays near.** -/
theorem near_flow {W : ℝ → ℝ} {z₀ z : ℂ} {T : ℝ} {u v : ℝ → ℂ} (hu : IsForwardSol W z₀ T u)
    (hv : IsForwardSol W z T v) {m : ℝ} (hm : 0 < m) (hum : ∀ t ∈ Icc (0 : ℝ) T, m ≤ ‖u t‖)
    (hz : ‖z₀ - z‖ * Real.exp (4 / m ^ 2 * T) < m / 2) :
    ∀ t ∈ Icc (0 : ℝ) T, ‖u t - v t‖ ≤ ‖z₀ - z‖ * Real.exp (4 / m ^ 2 * t) := by
  have hexp : ∀ t ∈ Icc (0 : ℝ) T, ‖z₀ - z‖ * Real.exp (4 / m ^ 2 * t) < m / 2 := fun t ht =>
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2
      (by positivity))) (norm_nonneg _)) hz
  -- the lower bound `m / 2 < ‖v‖` on `[0, T]`, by first exit
  have hvlow : ∀ t ∈ Icc (0 : ℝ) T, m / 2 < ‖v t‖ := by
    by_contra hne
    simp only [not_forall, not_lt] at hne
    set A : Set ℝ := Icc 0 T ∩ {t | ‖v t‖ ≤ m / 2}
    have hA : A.Nonempty := by obtain ⟨t, ht, h⟩ := hne; exact ⟨t, ht, h⟩
    have hAc : IsClosed A :=
      hv.1.norm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hAb : BddBelow A := ⟨0, fun t ht => ht.1.1⟩
    set t₁ := sInf A
    have ht₁ : t₁ ∈ A := hAc.csInf_mem hA hAb
    have hbefore : ∀ r ∈ Ico (0 : ℝ) t₁, m ≤ ‖u r‖ ∧ m / 2 ≤ ‖v r‖ := by
      intro r hr
      refine ⟨hum r ⟨hr.1, hr.2.le.trans ht₁.1.2⟩, ?_⟩
      by_contra h
      exact absurd (csInf_le hAb ⟨⟨hr.1, hr.2.le.trans ht₁.1.2⟩, (not_le.1 h).le⟩)
        (not_le.2 hr.2)
    have hg := QuantumZipper.ASep.norm_sol_sub_le_gronwall hu hv ht₁.1 hm (by linarith) hbefore
    have e : 2 / (m * (m / 2)) = 4 / m ^ 2 := by field_simp; ring
    rw [e] at hg
    have h1 := hexp t₁ ht₁.1
    have h2 := hum t₁ ht₁.1
    have h3 := norm_sub_norm_le (u t₁) (v t₁)
    have h4 := ht₁.2
    simp only [mem_ofPred_eq] at h4
    linarith
  intro t ht
  have hg := QuantumZipper.ASep.norm_sol_sub_le_gronwall hu hv ht hm (by linarith : 0 < m / 2)
    fun r hr => ⟨hum r ⟨hr.1, hr.2.le.trans ht.2⟩, (hvlow r ⟨hr.1, hr.2.le.trans ht.2⟩).le⟩
  have e : 2 / (m * (m / 2)) = 4 / m ^ 2 := by field_simp; ring
  rwa [e] at hg

/-- **Continuity of the forward map at an alive point, along alive points.** -/
theorem tendsto_fwdMap {W : ℝ → ℝ} {z₀ : ℂ} {T : ℝ} (hT : 0 ≤ T) {u : ℝ → ℂ}
    (hu : IsForwardSol W z₀ T u) {α : Type*} {l : Filter α} {Φ : α → ℂ}
    (hΦ : Tendsto Φ l (𝓝 z₀)) (hal : ∀ᶠ a in l, ∃ v, IsForwardSol W (Φ a) T v) :
    Tendsto (fun a => fwdMap W T (Φ a)) l (𝓝 (fwdMap W T z₀)) := by
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hT)
    (hu.1.norm : ContinuousOn (fun t => ‖u t‖) (Icc 0 T))
  set m := ‖u t₀‖
  have hm : 0 < m := norm_pos_iff.2 (hu.2 t₀ ht₀).1
  have hum : ∀ t ∈ Icc (0 : ℝ) T, m ≤ ‖u t‖ := fun t ht => hmin ht
  set E := Real.exp (4 / m ^ 2 * T)
  have hE : 0 < E := Real.exp_pos _
  rw [QuantumZipper.ASep.fwdMap_eq_any hu ⟨hT, le_rfl⟩]
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hη : 0 < min (m / 2) ε / (2 * E) := by positivity
  filter_upwards [hal, (Metric.tendsto_nhds.1 hΦ) _ hη] with a ha hd
  obtain ⟨v, hv⟩ := ha
  rw [dist_eq_norm] at hd
  have hd' : ‖z₀ - Φ a‖ * E < min (m / 2) ε / 2 := by
    rw [norm_sub_rev]
    calc ‖Φ a - z₀‖ * E < min (m / 2) ε / (2 * E) * E := by gcongr
      _ = min (m / 2) ε / 2 := by field_simp
  have hz : ‖z₀ - Φ a‖ * E < m / 2 := by
    have := min_le_left (m / 2) ε
    linarith
  have h := near_flow hu hv hm hum hz T ⟨hT, le_rfl⟩
  rw [QuantumZipper.ASep.fwdMap_eq_any hv ⟨hT, le_rfl⟩, dist_eq_norm, norm_sub_rev]
  have := min_le_right (m / 2) ε
  linarith

/-- Points of `ℍ` off the hull at time `T` are alive up to `T`. -/
theorem alive_of_not_hull {W : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T) {z : ℂ}
    (hz : z ∈ QuantumZipper.H \ fwdHull W T) : ∃ v, IsForwardSol W z T v :=
  QuantumZipper.exists_isForwardSol_of_not_mem_fwdHull hT hz.1 hz.2

/-! ### Univalent maps converge at real points -/

local notation "QH" => QuantumZipper.H
local notation "QHb" => QuantumZipper.Hbar

/-- **Maps univalent on growing half-discs converge to the identity at each real point.** -/
theorem tendsto_univ_pt {ι : Type*} {l : Filter ι} {ψ : ι → ℂ → ℂ} {r : ι → ℝ}
    (hr : Tendsto r l atTop) (hP : ∀ᶠ i in l, IGBlueprint.Lib.N4_5X.Univ (ψ i) (r i)) (y : ℝ) :
    Tendsto (fun i => ψ i y) l (𝓝 (y : ℂ)) := by
  classical
  set ψ' : ι → ℂ → ℂ := fun i => if IGBlueprint.Lib.N4_5X.Univ (ψ i) (r i) then ψ i else id
  have key : ∀ i, IGBlueprint.Lib.N4_5X.Univ (ψ i) (r i) → ψ' i = ψ i := fun i h => by
    simp only [ψ', ite_eq_left h]
  have hgood : ∀ i, IGBlueprint.Lib.N4_5X.Univ (ψ' i) (r i) := fun i => by
    by_cases h : IGBlueprint.Lib.N4_5X.Univ (ψ i) (r i)
    · rw [key i h]; exact h
    · simp only [ψ', ite_eq_right h]; exact IGBlueprint.Lib.N4_5X.univ_id _
  have hu := (IGBlueprint.Lib.N4_5U.tendsto_id_of_real hr (fun i => (hgood i).1)
    (fun i => (hgood i).2.1) (fun i => (hgood i).2.2.1) (fun i => (hgood i).2.2.2.1)
    (fun i => (hgood i).2.2.2.2.1) (fun i => (hgood i).2.2.2.2.2.1)
    (fun i => (hgood i).2.2.2.2.2.2) |y|).1
  have hy : (y : ℂ) ∈ QHb ∩ closedBall 0 |y| :=
    ⟨by show 0 ≤ (y : ℂ).im; simp, by simp⟩
  refine (hu.tendsto_at hy).congr' ?_
  filter_upwards [hP] with i h
  rw [key i h]

/-! ### The sign of the forward map at a real alive point -/

theorem re_pos_of_alive {W : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0) {x T : ℝ} (hT : 0 ≤ T)
    {v : ℝ → ℂ} (hv : IsForwardSol W (x : ℂ) T v) (hx : 0 < x) : 0 < (fwdMap W T x).re := by
  rw [QuantumZipper.ASep.fwdMap_eq_any hv ⟨hT, le_rfl⟩]
  have him := QuantumZipper.im_isForwardSol_real hW hT hv
  have h0 : (v 0).re = x := by
    have := (hv.2 0 ⟨le_rfl, hT⟩).2
    simp only [hW0, intervalIntegral.integral_same, Complex.ofReal_zero, sub_zero, add_zero] at this
    rw [this]; simp
  by_contra hle
  have hc : ContinuousOn (fun t => (v t).re) (Icc 0 T) :=
    Complex.continuous_re.comp_continuousOn hv.1
  obtain ⟨c, hc1, hc2⟩ := intermediate_value_Icc' hT hc ⟨not_lt.1 hle, by rw [h0]; exact hx.le⟩
  exact (hv.2 c hc1).1 (Complex.ext hc2 (him c hc1))

theorem re_neg_of_alive {W : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0) {x T : ℝ} (hT : 0 ≤ T)
    {v : ℝ → ℂ} (hv : IsForwardSol W (x : ℂ) T v) (hx : x < 0) : (fwdMap W T x).re < 0 := by
  rw [QuantumZipper.ASep.fwdMap_eq_any hv ⟨hT, le_rfl⟩]
  have him := QuantumZipper.im_isForwardSol_real hW hT hv
  have h0 : (v 0).re = x := by
    have := (hv.2 0 ⟨le_rfl, hT⟩).2
    simp only [hW0, intervalIntegral.integral_same, Complex.ofReal_zero, sub_zero, add_zero] at this
    rw [this]; simp
  by_contra hle
  have hc : ContinuousOn (fun t => (v t).re) (Icc 0 T) :=
    Complex.continuous_re.comp_continuousOn hv.1
  obtain ⟨c, hc1, hc2⟩ := intermediate_value_Icc hT hc ⟨by rw [h0]; exact hx.le, not_lt.1 hle⟩
  exact (hv.2 c hc1).1 (Complex.ext hc2 (him c hc1))

/-! ### Force paths at unswallowed force points -/

section Force

open IGBlueprint

theorem stop_agree (a : Stage) (s : ℝ≥0) :
    ∀ r ∈ Icc (0 : ℝ) s, (fun r : ℝ => a.W r.toNNReal) r = (fun r : ℝ => a.stopW s r.toNNReal) r :=
  fun r hr => by
    show a.W r.toNNReal = a.W (min s r.toNNReal)
    rw [min_eq_right]
    rw [← Real.toNNReal_coe (r := s)]; exact Real.toNNReal_le_toNNReal hr.2

/-- **A right force path at an unswallowed point**: `V - W = Re f_s(x)`. -/
theorem right_eq (a : Stage) (w : Word) (htr : a.toDrive.transports w) {s : ℝ≥0}
    (hs : (s : ℝ≥0∞) < a.life) (i : Fin w.right.length)
    (hal : ∃ u, IsForwardSol (fun r : ℝ => a.W r.toNNReal) (w.xR i : ℂ) s u) :
    a.toDrive.right w i s - a.W s = (fwdMap (fun r : ℝ => a.W r.toNNReal) s (w.xR i)).re := by
  obtain ⟨v, hv, heq⟩ := (htr s hs).2 i
  obtain ⟨u, hu⟩ := hal
  have h := InteractingSLE.Certify2426.IsRightForceImage.apply_of_isForwardSol hv
    ⟨u, QuantumZipper.B5.isForwardSol_of_eqOn hu (stop_agree a s)⟩
  have e : fwdMap (fun r : ℝ => a.stopW s r.toNNReal) s (w.xR i) =
      fwdMap (fun r : ℝ => a.W r.toNNReal) s (w.xR i) :=
    InteractingSLE.fwdMap_eq_of_eqOn s.2 fun r hr => (stop_agree a s r hr).symm
  rw [heq ⟨bot_le, le_rfl⟩, h]
  erw [e]
  simp [Drive.stopW]

/-- **A left force path at an unswallowed point**: `V - W = Re f_s(x)`. -/
theorem left_eq (a : Stage) (w : Word) (htr : a.toDrive.transports w) {s : ℝ≥0}
    (hs : (s : ℝ≥0∞) < a.life) (i : Fin w.left.length)
    (hal : ∃ u, IsForwardSol (fun r : ℝ => a.W r.toNNReal) (w.xL i : ℂ) s u) :
    a.toDrive.left w i s - a.W s = (fwdMap (fun r : ℝ => a.W r.toNNReal) s (w.xL i)).re := by
  obtain ⟨v, hv, heq⟩ := (htr s hs).1 i
  obtain ⟨u, hu⟩ := hal
  have h := InteractingSLE.Certify2426.IsLeftForceImage.apply_of_isForwardSol hv
    ⟨u, QuantumZipper.B5.isForwardSol_of_eqOn hu (stop_agree a s)⟩
  have e : fwdMap (fun r : ℝ => a.stopW s r.toNNReal) s (w.xL i) =
      fwdMap (fun r : ℝ => a.W r.toNNReal) s (w.xL i) :=
    InteractingSLE.fwdMap_eq_of_eqOn s.2 fun r hr => (stop_agree a s r hr).symm
  rw [heq ⟨bot_le, le_rfl⟩, h]
  erw [e]
  simp [Drive.stopW]

end Force

/-! ### The prefix of the flow data at the closing time -/

section Pre

open IGBlueprint IGBlueprint.Lib.N4_5W IGBlueprint.Lib.N4_5ZE

variable {a : Stage} {p : Pocket}

/-- The filter of times increasing to the closing time. -/
abbrev lc (a : Stage) (p : Pocket) : Filter ℝ≥0 :=
  Filter.comap (fun s : ℝ≥0 => (s : ℝ≥0∞)) (𝓝[<] closeTime a p)

/-- **The radius, the pocket off the hull and the boundary limits**, at times increasing to the
closing time. -/
theorem pre (hp : p.ofChord a.path) (hgen : a.generated) (hs : IGBlueprint.Lib.N2_8.SimpleStage a)
    (hl : IGBlueprint.Lib.N4_5ZF.Good a p) (hW : Continuous fun r : ℝ => a.W r.toNNReal)
    (hW0 : a.W 0 = 0) :
    ∃ r : ℝ≥0 → ℝ, Tendsto r (lc a p) atTop ∧ ∀ᶠ s : ℝ≥0 in lc a p,
      (∀ z ∈ QH, localCoord p.chart z ∉ fwdHull (fun r : ℝ => a.W r.toNNReal) (s : ℝ)) ∧
      ∀ x : ℝ, |x| < r s → ∃ v : ℝ, Tendsto (fun z =>
        fwdMap (fun r : ℝ => a.W r.toNNReal) (s : ℝ) (localCoord p.chart z))
          (𝓝[QH] (x : ℂ)) (𝓝 (v : ℂ)) := by
  obtain ⟨r, hr, hB⟩ := IGBlueprint.Lib.N4_5ZF.chart_cond hp hgen hl hs
  obtain ⟨x₀, hx₀, y, hφ, Q, hQc, hQcl, hQu, hQR, hyQ, hdis⟩ :=
    gap_ray hp hgen (IGBlueprint.Lib.N4_5ZF.recAt_of_good hp hgen hs hl)
  have hlt : ∀ᶠ s : ℝ≥0 in lc a p, (s : ℝ≥0∞) < closeTime a p :=
    Filter.preimage_mem_comap self_mem_nhdsWithin
  obtain ⟨hφd, hφH, -, -, -⟩ := IGBlueprint.Lib.N4_5J.pocket_facts hp
  refine ⟨r, hr, (hB.and hlt).mono fun s hs => ?_⟩
  obtain ⟨⟨hs0, hxs⟩, hsc⟩ := hs
  have hsl : (s : ℝ≥0∞) < a.life := lt_life hp hgen hsc
  have hoff := (off_hull a p hp hgen s hsl hQc hQcl hQu hQR (hdis s hsc) hyQ hφ
    (dom_disjoint hp hgen s)).1
  refine ⟨hoff, fun x hx => ?_⟩
  obtain ⟨hpole, hq⟩ := hxs x hx
  refine IGBlueprint.Lib.N4_5ZC.fwd_limit hgen hW hW0 hs0 hsl one_pos
    (fun z hz => ⟨hφH hz.1, hoff z hz.1⟩) (hφd.continuousOn.mono inter_subset_left)
    (IGBlueprint.Lib.N4_5ZD.chart_tendsto hp hpole) ?_
  rintro ⟨hqH, hqK⟩
  rcases hq with hq | hq
  · exact absurd hqH (not_lt.2 hq)
  · exact hqK (IGBlueprint.Lib.N4_5ZD.mem_hull_of_trace hgen hsl hq hqH)

/-- **A renormalized jump equal to the boundary value at a fixed real point converges to it.** -/
theorem jump_of_bval (hp : p.ofChord a.path) (hgen : a.generated)
    (hs : IGBlueprint.Lib.N2_8.SimpleStage a) (hl : IGBlueprint.Lib.N4_5ZF.Good a p)
    (hW : Continuous fun r : ℝ => a.W r.toNNReal) (hW0 : a.W 0 = 0) {J : ℝ≥0 → ℝ} {y : ℝ}
    (hJ : ∀ᶠ s : ℝ≥0 in lc a p, J s = bval a p s y) :
    Tendsto (fun s => ((lamF a p s * J s + muF a p s : ℝ) : EReal)) (lc a p) (𝓝 (y : EReal)) := by
  obtain ⟨r, hr, hev⟩ := pre hp hgen hs hl hW hW0
  have key : ∀ s : ℝ≥0, (1 < r s ∧ |y| < r s ∧ (∀ z ∈ QH, localCoord p.chart z ∉
      fwdHull (fun r : ℝ => a.W r.toNNReal) (s : ℝ)) ∧ ∀ x : ℝ, |x| < r s → ∃ v : ℝ,
        Tendsto (fun z => fwdMap (fun r : ℝ => a.W r.toNNReal) (s : ℝ) (localCoord p.chart z))
          (𝓝[QH] (x : ℂ)) (𝓝 (v : ℂ))) →
      ∃ ψ : ℂ → ℂ, 0 < lamF a p s ∧ (∀ z ∈ QH, ψ z = (lamF a p s : ℂ) *
        fwdMap (fun r : ℝ => a.W r.toNNReal) (s : ℝ) (localCoord p.chart z) + muF a p s) ∧
          IGBlueprint.Lib.N4_5X.Univ ψ (r s) :=
    fun s hs => flow_univ a p hp hW s hs.1 hs.2.2.1 hs.2.2.2
  choose! ψ hψ using key
  have hcond := (hr.eventually_gt_atTop 1).and ((hr.eventually_gt_atTop |y|).and hev)
  have hconv := tendsto_univ_pt hr (hcond.mono fun s h => (hψ s h).2.2) y
  have hval : ∀ᶠ s : ℝ≥0 in lc a p, lamF a p s * J s + muF a p s = (ψ s y).re := by
    filter_upwards [hcond, hJ] with s h hJs
    obtain ⟨hpos, heq, hU⟩ := hψ s h
    obtain ⟨v, hv⟩ := h.2.2.2 y h.2.1
    have := IGBlueprint.Lib.N4_5X.nhdsWithin_QH_neBot y
    have hb : bval a p s y = v := by
      simp only [bval]; rw [hv.limUnder_eq]; simp
    have hmem : (y : ℂ) ∈ QHb ∩ ball 0 (r s) :=
      ⟨by show 0 ≤ (y : ℂ).im; simp, by simpa using h.2.1⟩
    have hc : Tendsto (ψ s) (𝓝[QH] (y : ℂ)) (𝓝 (ψ s y)) := by
      refine (hU.2.2.2.1 _ hmem).tendsto.mono_left (nhdsWithin_le_of_mem ?_)
      exact inter_mem (mem_of_superset self_mem_nhdsWithin fun z (hz : 0 < z.im) =>
        (show 0 ≤ z.im from hz.le))
        (mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hmem.2))
    have hc' : Tendsto (ψ s) (𝓝[QH] (y : ℂ)) (𝓝 ((lamF a p s : ℂ) * v + muF a p s)) := by
      refine (((hv.const_mul _).add_const _)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact (heq z hz).symm
    rw [tendsto_nhds_unique hc hc', hJs, hb]
    simp
  refine IGBlueprint.Lib.N4_5ZG.tendsto_of_eq (ψ := fun s => (ψ s y).re) ?_ hval
  have := (Complex.continuous_re.tendsto _).comp hconv
  simpa [Function.comp_def] using this

/-- **The jump of a right force point on the base converges to its chart preimage**, given a
half-ball about the force point inside the pocket. -/
theorem base_jump_right (hp : p.ofChord a.path) (hgen : a.generated)
    (hs : IGBlueprint.Lib.N2_8.SimpleStage a) (hl : IGBlueprint.Lib.N4_5ZF.Good a p)
    (hW : Continuous fun r : ℝ => a.W r.toNNReal) (hW0 : a.W 0 = 0) {w : Word}
    (htr : a.toDrive.transports w) (i : Fin w.right.length) {y : ℝ}
    (hpole : p.chart (pt y) ≠ pole) (hxy : value (p.chart (pt y)) = (w.xR i : ℂ))
    (hpos : 0 < w.xR i) {δ : ℝ} (hδ : 0 < δ)
    (hball : ∀ z ∈ QH, dist z (w.xR i : ℂ) < δ → z ∈ points p.dom) :
    Tendsto (fun s => ((lamF a p s * fjumps w (fun _ : Unit => a) () s (Sum.inr (Sum.inr i)) +
      muF a p s : ℝ) : EReal)) (lc a p) (𝓝 (y : EReal)) := by
  refine jump_of_bval hp hgen hs hl hW hW0 ?_
  obtain ⟨r, hr, hev⟩ := pre hp hgen hs hl hW hW0
  have hlt : ∀ᶠ s : ℝ≥0 in lc a p, (s : ℝ≥0∞) < closeTime a p :=
    Filter.preimage_mem_comap self_mem_nhdsWithin
  obtain ⟨-, hφH, -, hφim, -⟩ := IGBlueprint.Lib.N4_5J.pocket_facts hp
  filter_upwards [hev, hlt] with s hsv hsc
  have hsl : (s : ℝ≥0∞) < a.life := lt_life hp hgen hsc
  have hdisj : Disjoint (ball (w.xR i : ℂ) δ)
      (fwdHull (fun r : ℝ => a.W r.toNNReal) (s : ℝ)) := by
    rw [Set.disjoint_left]
    intro z hz hzK
    have hzD := hball z hzK.1 (mem_ball.1 hz)
    rw [← hφim] at hzD
    obtain ⟨z', hz', rfl⟩ := hzD
    exact hsv.1 z' hz' hzK
  have hW0' : (fun r : ℝ => a.W r.toNNReal) 0 = 0 := by simp [hW0]
  obtain ⟨u, hu⟩ := InteractingSLE.ZhanGT4.exists_isForwardSol_of_disjoint_ball_gen hW
    (by simp only [Real.toNNReal_zero, hW0]; exact hpos.ne') s.2 hδ hdisj
  have hT := tendsto_fwdMap s.2 hu (l := 𝓝[QH] (y : ℂ)) (Φ := localCoord p.chart)
    (by rw [← hxy]; exact IGBlueprint.Lib.N4_5ZD.chart_tendsto hp hpole)
    (by
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact alive_of_not_hull s.2 ⟨hφH hz, hsv.1 z hz⟩)
  have := IGBlueprint.Lib.N4_5X.nhdsWithin_QH_neBot y
  have hb : bval a p s y = (fwdMap (fun r : ℝ => a.W r.toNNReal) s (w.xR i)).re := by
    exact congrArg Complex.re hT.limUnder_eq
  simp only [fjumps, Sum.elim_inr, IGBlueprint.Lib.N2_2Integrand.drvR,
    IGBlueprint.Lib.N2_2Integrand.drvW]
  rw [right_eq a w htr hsl i ⟨u, hu⟩, hb]
  exact max_eq_right (re_pos_of_alive hW hW0' s.2 hu hpos).le

/-- **The jump of a left force point on the base converges to its chart preimage**, given a
half-ball about the force point inside the pocket. -/
theorem base_jump_left (hp : p.ofChord a.path) (hgen : a.generated)
    (hs : IGBlueprint.Lib.N2_8.SimpleStage a) (hl : IGBlueprint.Lib.N4_5ZF.Good a p)
    (hW : Continuous fun r : ℝ => a.W r.toNNReal) (hW0 : a.W 0 = 0) {w : Word}
    (htr : a.toDrive.transports w) (i : Fin w.left.length) {y : ℝ}
    (hpole : p.chart (pt y) ≠ pole) (hxy : value (p.chart (pt y)) = (w.xL i : ℂ))
    (hneg : w.xL i < 0) {δ : ℝ} (hδ : 0 < δ)
    (hball : ∀ z ∈ QH, dist z (w.xL i : ℂ) < δ → z ∈ points p.dom) :
    Tendsto (fun s => ((lamF a p s * fjumps w (fun _ : Unit => a) () s (Sum.inr (Sum.inl i)) +
      muF a p s : ℝ) : EReal)) (lc a p) (𝓝 (y : EReal)) := by
  refine jump_of_bval hp hgen hs hl hW hW0 ?_
  obtain ⟨r, hr, hev⟩ := pre hp hgen hs hl hW hW0
  have hlt : ∀ᶠ s : ℝ≥0 in lc a p, (s : ℝ≥0∞) < closeTime a p :=
    Filter.preimage_mem_comap self_mem_nhdsWithin
  obtain ⟨-, hφH, -, hφim, -⟩ := IGBlueprint.Lib.N4_5J.pocket_facts hp
  filter_upwards [hev, hlt] with s hsv hsc
  have hsl : (s : ℝ≥0∞) < a.life := lt_life hp hgen hsc
  have hdisj : Disjoint (ball (w.xL i : ℂ) δ)
      (fwdHull (fun r : ℝ => a.W r.toNNReal) (s : ℝ)) := by
    rw [Set.disjoint_left]
    intro z hz hzK
    have hzD := hball z hzK.1 (mem_ball.1 hz)
    rw [← hφim] at hzD
    obtain ⟨z', hz', rfl⟩ := hzD
    exact hsv.1 z' hz' hzK
  have hW0' : (fun r : ℝ => a.W r.toNNReal) 0 = 0 := by simp [hW0]
  obtain ⟨u, hu⟩ := InteractingSLE.ZhanGT4.exists_isForwardSol_of_disjoint_ball_gen hW
    (by simp only [Real.toNNReal_zero, hW0]; exact hneg.ne) s.2 hδ hdisj
  have hT := tendsto_fwdMap s.2 hu (l := 𝓝[QH] (y : ℂ)) (Φ := localCoord p.chart)
    (by rw [← hxy]; exact IGBlueprint.Lib.N4_5ZD.chart_tendsto hp hpole)
    (by
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact alive_of_not_hull s.2 ⟨hφH hz, hsv.1 z hz⟩)
  have := IGBlueprint.Lib.N4_5X.nhdsWithin_QH_neBot y
  have hb : bval a p s y = (fwdMap (fun r : ℝ => a.W r.toNNReal) s (w.xL i)).re := by
    exact congrArg Complex.re hT.limUnder_eq
  simp only [fjumps, Sum.elim_inr, Sum.elim_inl, IGBlueprint.Lib.N2_2Integrand.drvL,
    IGBlueprint.Lib.N2_2Integrand.drvW]
  rw [left_eq a w htr hsl i ⟨u, hu⟩, hb]
  exact min_eq_right (re_neg_of_alive hW hW0' s.2 hu hneg).le

/-- **A point of the base**: the chart image of a point of the side ray is a real point of the
side ray, and a half-ball about it lies in the pocket. -/
theorem base_data {c : Curve} (hp : p.ofChord c) {y : ℝ} (hy : y ∈ p.side.ray) :
    ∃ x : ℝ, p.chart (realPt y) = realPt x ∧ x ∈ p.side.ray ∧
      ∃ δ > 0, ∀ z ∈ QH, dist z (x : ℂ) < δ → z ∈ points p.dom := by
  have hq : p.chart (realPt y) ∈ p.base := ⟨realPt y, ⟨y, hy, rfl⟩, rfl⟩
  obtain ⟨x, hx, hxq⟩ := hp.2.2.2.2.2.1 hq
  have hnt : (x : ℂ) ∉ c.finiteTrace := fun h =>
    (Set.disjoint_left.1 hp.2.2.2.2.2.2.1) hq (by rw [← hxq]; exact h)
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.isOpen_iff.1 (IGBlueprint.Lib.N4_5K.isClosed_finiteTrace c).isOpen_compl _ hnt
  refine ⟨x, hxq.symm, hx, δ, hδ, ?_⟩
  obtain ⟨z₁, -, hdom⟩ := hp.2.2.2.1
  obtain ⟨-, hφH, -, hφim, -⟩ := IGBlueprint.Lib.N4_5J.pocket_facts hp
  have hpole : p.chart (pt (y : ℂ)) ≠ pole := by
    show p.chart (realPt y) ≠ pole
    rw [← hxq]; exact OnePoint.coe_ne_infty _
  have ht := IGBlueprint.Lib.N4_5ZD.chart_tendsto hp hpole
  have hv : value (p.chart (pt (y : ℂ))) = (x : ℂ) := by
    show value (p.chart (realPt y)) = _
    rw [← hxq]; rfl
  rw [hv] at ht
  have := IGBlueprint.Lib.N4_5X.nhdsWithin_QH_neBot y
  obtain ⟨z', hz'B, hz'Q⟩ :=
    ((ht.eventually (ball_mem_nhds _ hδ)).and self_mem_nhdsWithin).exists
  have hz₀D : localCoord p.chart z' ∈ points p.dom := hφim ▸ mem_image_of_mem _ hz'Q
  have hz₀H : localCoord p.chart z' ∈ QH := hφH hz'Q
  intro z hz hzd
  have hB : IsPreconnected (QH ∩ ball (x : ℂ) δ) :=
    (IGBlueprint.Lib.N4_5ZB.convex_QH.inter (convex_ball _ _)).isPreconnected
  have hsub : QH ∩ ball (x : ℂ) δ ⊆ H \ c.finiteTrace := fun u hu => ⟨hu.1, hball hu.2⟩
  have h1 := hB.subset_connectedComponentIn ⟨hz₀H, hz'B⟩ hsub
  have h2 : connectedComponentIn (H \ c.finiteTrace) z₁ =
      connectedComponentIn (H \ c.finiteTrace) (localCoord p.chart z') :=
    connectedComponentIn_eq (hdom ▸ hz₀D)
  rw [hdom, h2]
  exact h1 ⟨hz, mem_ball.2 hzd⟩

theorem realPt_injective : Function.Injective realPt := fun _ _ h =>
  Complex.ofReal_injective (OnePoint.coe_injective h)

/-- **(d) at the base points, right**: a right force point that is the chart image of a point `y`
of the side ray has renormalized jump tending to `y`. -/
theorem base_right (hp : p.ofChord a.path) (hgen : a.generated)
    (hs : IGBlueprint.Lib.N2_8.SimpleStage a) (hl : IGBlueprint.Lib.N4_5ZF.Good a p)
    (hW : Continuous fun r : ℝ => a.W r.toNNReal) (hW0 : a.W 0 = 0) {w : Word}
    (htr : a.toDrive.transports w) (i : Fin w.right.length) {y : ℝ} (hy : y ∈ p.side.ray)
    (hxy : p.chart (realPt y) = realPt (w.xR i)) (hpos : 0 < w.xR i) :
    Tendsto (fun s => ((lamF a p s * fjumps w (fun _ : Unit => a) () s (Sum.inr (Sum.inr i)) +
      muF a p s : ℝ) : EReal)) (lc a p) (𝓝 (y : EReal)) := by
  obtain ⟨x, hxq, -, δ, hδ, hball⟩ := base_data hp hy
  have hx : x = w.xR i := realPt_injective (hxq.symm.trans hxy)
  subst hx
  refine base_jump_right hp hgen hs hl hW hW0 htr i (y := y) ?_ ?_ hpos hδ hball
  · show p.chart (realPt y) ≠ pole
    rw [hxq]; exact OnePoint.coe_ne_infty _
  · show value (p.chart (realPt y)) = _
    rw [hxq]; rfl

/-- **(d) at the base points, left.** -/
theorem base_left (hp : p.ofChord a.path) (hgen : a.generated)
    (hs : IGBlueprint.Lib.N2_8.SimpleStage a) (hl : IGBlueprint.Lib.N4_5ZF.Good a p)
    (hW : Continuous fun r : ℝ => a.W r.toNNReal) (hW0 : a.W 0 = 0) {w : Word}
    (htr : a.toDrive.transports w) (i : Fin w.left.length) {y : ℝ} (hy : y ∈ p.side.ray)
    (hxy : p.chart (realPt y) = realPt (w.xL i)) (hneg : w.xL i < 0) :
    Tendsto (fun s => ((lamF a p s * fjumps w (fun _ : Unit => a) () s (Sum.inr (Sum.inl i)) +
      muF a p s : ℝ) : EReal)) (lc a p) (𝓝 (y : EReal)) := by
  obtain ⟨x, hxq, -, δ, hδ, hball⟩ := base_data hp hy
  have hx : x = w.xL i := realPt_injective (hxq.symm.trans hxy)
  subst hx
  refine base_jump_left hp hgen hs hl hW hW0 htr i (y := y) ?_ ?_ hneg hδ hball
  · show p.chart (realPt y) ≠ pole
    rw [hxq]; exact OnePoint.coe_ne_infty _
  · show value (p.chart (realPt y)) = _
    rw [hxq]; rfl

end Pre

end IGBlueprint.Lib.N4_5ZH

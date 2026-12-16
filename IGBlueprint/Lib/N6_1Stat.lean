import IGBlueprint.Lib.N6_1Word
import QuantumZipper.Proofs.Complex.KoebeCovering

/-!
# Node 6.1: the threshold sums at a limit time

The threshold sums of the two words agree at a time `T₀ ≤ ζ` (the lifetime included) as soon as
the trace has not met the closed balls *before* `T₀`: a ball whose center is alive at every earlier
time is swallowed as a whole at `T₀` or not at all.

* `not_alive_chain`: if `y` is alive before `T₀` but not at `T₀`, and the flow is defined on the
  disc of radius `ρ` about `y` before `T₀`, then no point within `ρ / 2` of `y` is alive at `T₀`
  (Koebe covering gives `ρ g'(y) / 48 ≤ g(y) − W`, Koebe distortion `g'(x) ≤ K g'(y)`, and the
  derivative at an alive point is bounded below);
* `thr_msum_eq_le`, `thr_iff_le`: the threshold sums and the threshold condition of the two words
  agree at `T₀`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N6_1

open IGBlueprint InteractingSLE MartChar MartChar.RealFlow
open QuantumZipper (IsForwardSol fwdMap)

/-! ### Swallowed together at a limit time -/

section Chain

variable {w : ℝ → ℝ}

theorem dist_ofReal (x y : ℝ) : dist (x : ℂ) (y : ℂ) = |x - y| := by
  rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

/-- **Swallowed together.** -/
theorem not_alive_chain (hw : Continuous w) {T₀ : ℝ} (hT₀ : 0 < T₀) {y ρ : ℝ} (hρ : 0 < ρ)
    (hyb : ∀ t, 0 ≤ t → t < T₀ → Alive w y t) (hyT : ¬ Alive w y T₀)
    (hdisc : ∀ t, 0 ≤ t → t < T₀ → ∀ z ∈ ball (y : ℂ) ρ, ∃ u, IsForwardSol w z t u)
    {x : ℝ} (hxy : |x - y| ≤ ρ / 2) : ¬ Alive w x T₀ := by
  intro hx
  have hcont := continuousOn_dflow hw hx hT₀.le
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hT₀.le) hcont
  set m := dflow w x t₀ with hm
  have hm0 : 0 < m := dflow_pos x t₀
  have hK0 : 0 < Supp8.GB8.koebeK := Supp8.GB8.koebeK_pos
  have hbound : ∀ t, 0 ≤ t → t < T₀ →
      m * ρ / (48 * Supp8.GB8.koebeK) ≤ cflow w y t := by
    intro t ht0 htT
    have hdiscT := hdisc t ht0 htT
    have hd := Supp8.GB8.differentiableOn_fwdMap_of_alive hw ht0 hdiscT
    have hi := Supp8.GB8.injOn_fwdMap_of_alive hw ht0 hdiscT
    have hyA := hyb t ht0 htT
    have hxA : Alive w x t := hx.mono htT.le
    have hFy : fwdMap w t (y : ℂ) = (cflow w y t : ℂ) := fwdMap_real hw hyA ht0
    have hdy : deriv (fwdMap w t) (y : ℂ) = (dflow w y t : ℂ) := deriv_fwdMap_real hw hyA ht0
    have hdx : deriv (fwdMap w t) (x : ℂ) = (dflow w x t : ℂ) := deriv_fwdMap_real hw hxA ht0
    have h1 := Supp8.GB8.norm_deriv_le_koebeK hρ hd hi
      (show dist (x : ℂ) (y : ℂ) ≤ ρ / 2 by rw [dist_ofReal]; exact hxy)
    rw [hdx, hdy, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (dflow_pos x t), abs_of_pos (dflow_pos y t)] at h1
    have h2 := QuantumZipper.CA.Koebe.koebeCovConst_mul_le_infDist hρ hd hi
    have h0 : (0 : ℂ) ∈ (fwdMap w t '' ball (y : ℂ) ρ)ᶜ := by
      rintro ⟨z, hz, hFz⟩
      obtain ⟨u, hu⟩ := hdiscT z hz
      have he := fwdMap_eq_of_isForwardSol hw hu ⟨ht0, le_rfl⟩
      exact (hu.2 t ⟨ht0, le_rfl⟩).1 (he ▸ hFz)
    have h3 := infDist_le_dist_of_mem h0 (x := fwdMap w t (y : ℂ))
    rw [hFy, dist_zero_right, Complex.norm_real, Real.norm_eq_abs] at h3
    rw [hFy, hdy, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (dflow_pos y t)] at h2
    have hcy : 0 < cflow w y t := hyA.cflow_pos hw ⟨ht0, le_rfl⟩
    rw [abs_of_pos hcy] at h3
    have h4 : m ≤ dflow w x t := hmin ⟨ht0, htT.le⟩
    have hkc : QuantumZipper.CA.Koebe.koebeCovConst = 1 / 48 := rfl
    rw [hkc] at h2
    have h5 : ρ * dflow w y t ≤ 48 * cflow w y t := by linarith
    rw [div_le_iff₀ (by positivity)]
    have h6 : m * ρ ≤ dflow w y t * Supp8.GB8.koebeK * ρ :=
      mul_le_mul_of_nonneg_right (h4.trans h1) hρ.le
    nlinarith
  refine hyT ((hyb 0 le_rfl hT₀).of_forall_le_cflow hw le_rfl
    (c := m * ρ / (48 * Supp8.GB8.koebeK)) (by positivity) fun u hu hyu => ?_)
  rcases eq_or_lt_of_le hu.2 with he | hlt
  · exact absurd (he ▸ hyu) hyT
  · exact hbound u (le_trans le_rfl hu.1) hlt

end Chain

/-! ### Threshold sums at a limit time -/

section Threshold

variable {a : Stage} {n : ℕ} {c r : Fin n → ℝ} {δ : ℝ} {l₁ l₂ : Marks}

open Classical in
/-- **The threshold sums of one side agree at a limit time.** -/
theorem thr_msum_eq_le (h : SideCmp c r δ l₁ l₂) (hg : a.generated) (hW : Continuous a.W)
    (hW0 : a.W 0 = 0) {T₀ : ℝ≥0} (hT0 : 0 < T₀) (hT : (T₀ : ℝ≥0∞) ≤ a.life)
    (hav : ∀ s : ℝ≥0, s < T₀ → ∀ i, a.η s ∉ closedBall (c i : ℂ) (r i)) :
    msum l₁ (fun x => if rightImg a.realDriver x T₀ = a.realDriver T₀ then 1 else 0) =
      msum l₂ (fun x => if rightImg a.realDriver x T₀ = a.realDriver T₀ then 1 else 0) := by
  set g := a.realDriver with hgdef
  have hgc : Continuous g := continuous_realDriver hW
  have hT0r : (0 : ℝ) < T₀ := hT0
  set ψ : ℝ → ℝ := fun x => if rightImg g x T₀ = g T₀ then 1 else 0 with hψ
  -- times before `T₀`
  have hlife : ∀ t : ℝ≥0, t < T₀ → (t : ℝ≥0∞) < a.life := fun t ht =>
    lt_of_lt_of_le (by exact_mod_cast ht) hT
  have havt : ∀ t : ℝ≥0, t < T₀ → Avoids a c r t := fun t ht s hs i =>
    hav s (lt_of_le_of_lt hs ht) i
  -- both alive at `T₀`: both images above the driver
  have both_alive : ∀ {x y : ℝ}, Alive g x T₀ → Alive g y T₀ → ψ x = ψ y := by
    intro x y hx hy
    have e1 := lt_rightImg_of_alive hW T₀.2 hx
    have e2 := lt_rightImg_of_alive hW T₀.2 hy
    have n1 : ¬ rightImg g x T₀ = g T₀ := e1.ne'
    have n2 : ¬ rightImg g y T₀ = g T₀ := e2.ne'
    simp only [hψ, n1, n2, ite_false]
  -- a dead top point: equal images below it
  have dead_top : ∀ {β x y : ℝ}, ¬ Alive g β T₀ → x ∈ Icc 0 β → y ∈ Icc 0 β → ψ x = ψ y := by
    intro β x y hβ hx hy
    have hd : ∀ z, 0 < z → z ≤ β → ¬ Alive g z T₀ := fun z _ hzβ hz =>
      hβ (hz.of_le hgc hzβ T₀.2)
    simp only [hψ, rightImg_eq_of_dead_on (α := 0) (β := β) hd hx hy]
  have key : ∀ p, p ∈ l₁ ∨ p ∈ l₂ → ψ p.1 - ψ (cen c r p.1) = 0 := by
    intro p hp
    rcases cen_cases c r p.1 with ⟨i, hi, hx, he⟩ | he
    · rw [he]
      have hri := h.rpos i
      have hrc : r i < c i := by have := h.rlt i; rwa [abs_of_pos hi] at this
      have hconf := h.conf_of_mem hp hx
      have hpc : |p.1 - c i| ≤ r i / 4 := by nlinarith [h.δ4, h.δ0]
      have hp0 : 0 < p.1 := by
        have := neg_abs_le (p.1 - c i)
        linarith
      by_cases hcd : ∃ t : ℝ≥0, t < T₀ ∧ ¬ Alive g (c i) t
      · -- the center is swallowed before `T₀`: all of `(0, c + r]` is dead at `T₀`
        obtain ⟨t, htT, hct⟩ := hcd
        have hd := dead_of_not_alive hg hW hW0 (hlife t htT) hri hrc ((havt t htT).real i) hct
        have hdT : ¬ Alive g (c i + r i) T₀ := fun hA =>
          hd (c i + r i) (by linarith) le_rfl (hA.mono (by exact_mod_cast htT.le))
        rw [dead_top (x := p.1) (y := c i) hdT ⟨hp0.le, by linarith [(abs_le.1 hpc).2]⟩
          ⟨by linarith, by linarith⟩, sub_self]
      · push Not at hcd
        -- the flow is defined on the disc of radius `r / 2` about `c` before `T₀`
        have hdisc : ∀ t : ℝ, 0 ≤ t → t < T₀ → ∀ z ∈ ball (c i : ℂ) (r i / 2),
            ∃ u, IsForwardSol g z t u := by
          intro t ht0 htT
          have htT' : t.toNNReal < T₀ := by
            rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ ht0]; exact htT
          have := alive_disc hg hW hW0 (hlife _ htT') hri hrc
            (fun s hs => hav s (lt_of_le_of_lt hs htT') i) (hcd _ htT')
          simpa [Real.coe_toNNReal _ ht0] using this
        have halive : ∀ y : ℝ, |y - c i| < r i / 2 → ∀ t : ℝ, 0 ≤ t → t < T₀ → Alive g y t := by
          intro y hy t ht0 htT
          have htT' : t.toNNReal < T₀ := by
            rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ ht0]; exact htT
          have := alive_of_center hg hW hW0 (hlife _ htT') (havt _ htT') hri hrc
            (hcd _ htT') hy
          simpa [Real.coe_toNNReal _ ht0] using this
        have hsub : ∀ {y : ℝ} {ρ : ℝ}, |y - c i| + ρ ≤ r i / 2 → ∀ t : ℝ, 0 ≤ t → t < T₀ →
            ∀ z ∈ ball (y : ℂ) ρ, ∃ u, IsForwardSol g z t u := by
          intro y ρ hyρ t ht0 htT z hz
          refine hdisc t ht0 htT z ?_
          rw [mem_ball] at hz ⊢
          calc dist z (c i : ℂ) ≤ dist z (y : ℂ) + dist (y : ℂ) (c i : ℂ) := dist_triangle _ _ _
            _ < ρ + |y - c i| := by rw [dist_ofReal]; linarith
            _ ≤ r i / 2 := by linarith
        by_cases hcT : Alive g (c i) T₀
        · -- the center survives: so does the mark
          have hpT : Alive g p.1 T₀ := by
            rcases le_or_gt (c i) p.1 with hle | hlt
            · exact hcT.of_le hgc hle T₀.2
            · by_contra hpT
              set y₁ := (p.1 + c i) / 2 with hy₁
              have hy₁c : |y₁ - c i| = |p.1 - c i| / 2 := by
                rw [hy₁, show (p.1 + c i) / 2 - c i = (p.1 - c i) / 2 by ring, abs_div,
                  abs_two]
              have h1 : ¬ Alive g y₁ T₀ := by
                refine not_alive_chain hgc hT0r (y := p.1) (ρ := r i / 4) (by positivity)
                  (halive p.1 (by linarith)) hpT (hsub (by linarith)) ?_
                rw [hy₁, show (p.1 + c i) / 2 - p.1 = -((p.1 - c i) / 2) by ring, abs_neg,
                  abs_div, abs_two]
                linarith
              have h2 : ¬ Alive g (c i) T₀ := by
                refine not_alive_chain hgc hT0r (y := y₁) (ρ := 3 * r i / 8) (by positivity)
                  (halive y₁ (by rw [hy₁c]; linarith)) h1 (hsub (by rw [hy₁c]; linarith)) ?_
                rw [abs_sub_comm, hy₁c]
                linarith
              exact h2 hcT
          rw [both_alive hpT hcT, sub_self]
        · -- the center is swallowed at `T₀`: so is `c + r / 4`
          have htop : ¬ Alive g (c i + r i / 4) T₀ :=
            not_alive_chain hgc hT0r (y := c i) (ρ := r i / 2) (by positivity)
              (halive (c i) (by simp; positivity)) hcT (hsub (by simp)) (by
                rw [show c i + r i / 4 - c i = r i / 4 by ring, abs_of_pos (by positivity)]
                linarith)
          rw [dead_top (x := p.1) (y := c i) htop ⟨hp0.le, by linarith [(abs_le.1 hpc).2]⟩
            ⟨by linarith, by linarith⟩, sub_self]
    · rw [he, sub_self]
  have hd := h.msum_sub_eq_cen ψ
  rw [msum_eq_zero (f := fun x => ψ x - ψ (cen c r x)) fun p hp => key p (Or.inl hp),
    msum_eq_zero (f := fun x => ψ x - ψ (cen c r x)) fun p hp => key p (Or.inr hp),
    sub_zero] at hd
  linarith

end Threshold

/-! ### The threshold condition of the two words at a limit time -/

section Words

variable {L : Boxes} {w v : Word} {δ : ℝ} {a : Stage}

theorem avoid_of_union_lt (hg : a.generated) {T₀ : ℝ≥0} (hT : (T₀ : ℝ≥0∞) ≤ a.life)
    (hU : ∀ s : ℝ≥0, s < T₀ → pt (a.η s) ∉ L.union) :
    ∀ s : ℝ≥0, s < T₀ → ∀ i, a.η s ∉ closedBall (L.x i : ℂ) (L.r i) := by
  intro s hs i hi
  apply hU s hs
  refine ⟨pt_mem_closure_half' (hg.2.1 s ((ENNReal.coe_le_coe.2 hs.le).trans hT)),
    OnePoint.coe_ne_infty _, i, ?_⟩
  rw [value_pt, ← dist_eq_norm]
  exact hi

theorem avoid_refl_lt {n : ℕ} {c r : Fin n → ℝ} {T₀ : ℝ≥0}
    (h : ∀ s : ℝ≥0, s < T₀ → ∀ i, a.η s ∉ closedBall (c i : ℂ) (r i)) :
    ∀ s : ℝ≥0, s < T₀ → ∀ i, (N1_1.reflStage a).η s ∉ closedBall ((-c i : ℝ) : ℂ) (r i) := by
  intro s hs i hi
  apply h s hs i
  have e : (N1_1.reflStage a).η s = -(starRingEnd ℂ) (a.η s) := rfl
  rw [e, mem_closedBall, dist_eq_norm] at hi
  rw [mem_closedBall, dist_eq_norm]
  have : -(starRingEnd ℂ) (a.η s) - ((-c i : ℝ) : ℂ) = -(starRingEnd ℂ) (a.η s - (c i : ℂ)) := by
    simp only [map_sub, Complex.conj_ofReal, Complex.ofReal_neg]
    ring
  rwa [this, norm_neg, Complex.norm_conj] at hi

open Classical in
/-- **The threshold condition of the two words agrees at a limit time** `T₀ ≤ ζ` before which the
trace has not entered the boxes. -/
theorem thr_iff_le (h : L.comparison w v δ) (hg : a.generated) (hW : Continuous a.W)
    (hW0 : a.W 0 = 0) {T₀ : ℝ≥0} (hT0 : 0 < T₀) (hT : (T₀ : ℝ≥0∞) ≤ a.life)
    (hU : ∀ s : ℝ≥0, s < T₀ → pt (a.η s) ∉ L.union) :
    ForceWord.ThresholdCondition v.ρL v.ρR (a.realDriver T₀)
        (fun i => limg a.realDriver (v.xL i) T₀) (fun i => rightImg a.realDriver (v.xR i) T₀) ↔
      ForceWord.ThresholdCondition w.ρL w.ρR (a.realDriver T₀)
        (fun i => limg a.realDriver (w.xL i) T₀) (fun i => rightImg a.realDriver (w.xR i) T₀) := by
  have hav := avoid_of_union_lt hg hT hU
  have hR := thr_msum_eq_le (sideCmp_right h) hg hW hW0 hT0 hT hav
  have hL := thr_msum_eq_le (sideCmp_left h) (N1_1.generated_refl hg) (hW.neg) (by
    show -a.W 0 = 0; rw [hW0, neg_zero]) hT0 hT (avoid_refl_lt hav)
  rw [realDriver_refl] at hL
  unfold ForceWord.ThresholdCondition
  rw [rsum_eq, rsum_eq, lsum_eq, lsum_eq, hR, hL]

end Words

end IGBlueprint.Lib.N6_1

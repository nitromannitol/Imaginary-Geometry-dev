import IGBlueprint.Lib.N18_1FinChart

/-!
# Node 18.1: just before closing, the point only sees its own side of the hull

`ends`: seen from a point about to be swallowed, the part of the boundary beyond the last living real
points has small harmonic measure.
-/

set_option autoImplicit false

noncomputable section

open Complex Set Metric Filter Topology MeasureTheory
open scoped Real ENNReal
open QuantumZipper (H Hbar fwdHull fwdMap fwdMapInv IsForwardSol)
open InteractingSLE InteractingSLE.YuanCharacterisation
open IGBlueprint.Lib.N5_4Fin (Alive)

namespace IGBlueprint.Lib.N18_1Fin

/-- The argument of a holomorphic function with values in the half-plane is harmonic. -/
theorem arg_harm {f : ℂ → ℂ} {ζ : ℂ} (hf : AnalyticAt ℂ f ζ) (h : 0 < (f ζ).im) :
    InnerProductSpace.HarmonicAt (fun v => arg (f v)) ζ := by
  have hs : f ζ ∈ slitPlane := Or.inr h.ne'
  have := (hf.clog hs).harmonicAt_im
  simpa only [log_im] using this

theorem arg_harm_sub (x : ℝ) {ζ : ℂ} (h : ζ ∈ H) : InnerProductSpace.HarmonicAt (fun v => arg (v - x)) ζ :=
  arg_harm (f := fun v => v - x) (by fun_prop) (by have h' : 0 < ζ.im := h; simpa using h')

theorem arg_mem {w : ℂ} (hw : w ∈ H) : 0 < arg w ∧ arg w < π := by
  have hw' : 0 < w.im := hw
  refine ⟨lt_of_le_of_ne (arg_nonneg_iff.2 hw'.le) fun h => ?_, lt_of_le_of_ne (arg_le_pi w) fun h => ?_⟩
  · have := (arg_eq_zero_iff.1 h.symm).2; linarith
  · have := (arg_eq_pi_iff.1 h).2; linarith

theorem sub_mem_H {w : ℂ} (hw : w ∈ H) (x : ℝ) : w - x ∈ H := by
  have hw' : 0 < w.im := hw
  show 0 < (w - x).im
  simpa using hw'

/-- The boundary values of the argument seen from a real point. -/
theorem arg_near {x s : ℝ} (hs : s ≠ x) :
    Tendsto (fun z : ℂ => arg (z - s)) (𝓝[H] (x : ℂ)) (𝓝 (if x < s then π else 0)) := by
  have h1 : Tendsto (fun z : ℂ => z - s) (𝓝[H] (x : ℂ)) (𝓝[{w : ℂ | 0 ≤ w.im}] ((x - s : ℝ) : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun z : ℂ => z - s) (𝓝 (x : ℂ)) (𝓝 ((x : ℂ) - s)) :=
        (continuous_id.sub continuous_const).tendsto _
      rw [← ofReal_sub] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      have : 0 < z.im := hz
      simpa using this.le
  rcases lt_or_gt_of_ne hs with h | h
  · rw [ite_eq_right (not_lt.2 h.le)]
    have h2 : ContinuousAt arg ((x - s : ℝ) : ℂ) := continuousAt_arg (Or.inl (by simpa using h))
    have h3 := h2.tendsto.comp (tendsto_nhds_of_tendsto_nhdsWithin h1)
    rwa [arg_ofReal_of_nonneg (by linarith)] at h3
  · rw [ite_eq_left h]
    have h2 : ContinuousWithinAt arg {w : ℂ | 0 ≤ w.im} ((x - s : ℝ) : ℂ) :=
      continuousWithinAt_arg_of_re_neg_of_im_zero (by simpa using h) (by simp)
    have h3 := h2.tendsto.comp h1
    rwa [arg_ofReal_of_neg (by linarith)] at h3

/-- The argument seen from a real point increases with the real point. -/
theorem arg_mono {w : ℂ} (hw : w ∈ H) {x y : ℝ} (hxy : x ≤ y) : arg (w - x) ≤ arg (w - y) := by
  have hz : 0 < w.im := hw
  have h1 := arg_mem (sub_mem_H hw x)
  have h2 := arg_mem (sub_mem_H hw y)
  have e : ∀ s : ℝ, arg (w - s) = π / 2 - Real.arctan ((w.re - s) / w.im) := fun s => by
    have h := QuantumZipper.RS.arg_eq_pi_div_two_sub_arctan (z := w - s) (by simpa using hz)
    simpa using h
  rw [e, e]
  have := Real.arctan_mono (show (w.re - y) / w.im ≤ (w.re - x) / w.im by gcongr)
  linarith

namespace Pkt

variable {W : ℝ → ℝ} {η : ℝ → ℂ} {T : ℝ} {z : ℂ} (P : Pkt W η T z)
include P

theorem alive_real {q y : ℝ} (hq : 0 ≤ q) (h : Alive W (y : ℂ) q) :
    fwdMap W q y = ((fwdMap W q y).re : ℂ) := by
  obtain ⟨v, hv⟩ := h
  exact Complex.ext (by simp) (by simp [GB7a.im_fwdMap_real_eq_zero P.hW hv ⟨hq, le_rfl⟩])

/-- **The two ends are far** for the point about to be swallowed. -/
theorem ends {ε : ℝ} (hε : 0 < ε) : ∃ q₀, 0 ≤ q₀ ∧ q₀ < T ∧ ∀ q, q₀ ≤ q → q < T →
    (∀ y : ℝ, y < 0 → Alive W (y : ℂ) q → arg (fwdMap W q z - fwdMap W q y) ≤ ε) ∧
    ∀ y : ℝ, 0 < y → Alive W (y : ℂ) q → π - ε ≤ arg (fwdMap W q z - fwdMap W q y) := by
  have hp := Real.pi_pos
  obtain ⟨q₀, h0, hT, hg⟩ := P.gap (ε := ε / π) (by positivity)
  refine ⟨q₀, h0, hT, fun q hq hqT => ?_⟩
  have hq0 := h0.trans hq
  obtain ⟨β, hβ, hβ0, hβz, hβb⟩ := hg q hq hqT
  have hsub := P.chart_sub hq0 hqT
  have hfilt : ∀ x : ℂ, 𝓝[chart W η T z q] x ≤ 𝓝[H] x := fun x => nhdsWithin_mono _ hsub
  have hlb : ∀ y : ℝ, y < 0 → Alive W (y : ℂ) q → (fwdMap W q y).re ≤ lEnd W q := fun y hy hal => by
    refine le_csSup ⟨0, ?_⟩ ⟨y, hy, hal, rfl⟩
    rintro _ ⟨y', hy', ⟨v, hv⟩, rfl⟩
    rw [InteractingSLE.fwdMap_eq_of_isForwardSol P.hW hv ⟨hq0, le_rfl⟩]
    exact (InteractingSLE.re_neg_of_isForwardSol P.hW P.hW0 hy' hv q ⟨hq0, le_rfl⟩).le
  have hrb : ∀ y : ℝ, 0 < y → Alive W (y : ℂ) q → rEnd W q ≤ (fwdMap W q y).re := fun y hy hal => by
    refine csInf_le ⟨0, ?_⟩ ⟨y, hy, hal, rfl⟩
    rintro _ ⟨y', hy', ⟨v, hv⟩, rfl⟩
    rw [InteractingSLE.fwdMap_eq_of_isForwardSol P.hW hv ⟨hq0, le_rfl⟩]
    exact (QuantumZipper.re_pos_isForwardSol_real P.hW hq0 hv (by rw [P.hW0]; exact hy') q ⟨hq0, le_rfl⟩).le
  constructor
  · intro y hy hal
    have hre := P.alive_real hq0 hal
    set x := (fwdMap W q y).re with hx
    rw [hre]
    have key := max_single (P.chart_open hq0 hqT) hsub (P.chart_bounded hq0 hqT) hβ hβ0 (N := ∅) (by simp)
      (u := fun ζ => arg (ζ - x) / π)
      (fun ζ hζ => by
        have := (arg_harm_sub x (hsub hζ)).const_smul (c := π⁻¹)
        refine (InnerProductSpace.harmonicAt_congr_nhds (Eventually.of_forall fun v => ?_)).1 this
        simp [div_eq_inv_mul])
      (fun ζ hζ => (div_le_one hp).2 (arg_le_pi _)) (fun p hp' hpG => ?_) (P.chart_self hq0 hqT)
    · have h1 := key.trans hβz
      rwa [div_le_div_iff_of_pos_right hp] at h1
    · have hgood : bext W q p ∈ η '' Ioc q T →
          ∀ ε : ℝ, 0 < ε → ∀ᶠ ζ in 𝓝[chart W η T z q] p, 1 - ε ≤ β ζ := fun h ε' hε' => by
        filter_upwards [hβb p hp' h] with ζ hζ; linarith
      have hpi : 0 ≤ p.im := P.closure_chart hq0 hqT hp'
      rcases hpi.eq_or_lt with h | h
      · have e : p = (p.re : ℂ) := Complex.ext (by simp) (by simp [← h])
        rw [e] at hp' hgood ⊢
        rcases P.chart_bdry_real hq0 hqT hp' with h1 | h1
        · exact Or.inl (hgood h1)
        · by_cases hpx : p.re = x
          · exact Or.inl (hgood (P.chart_bdry_alive hq0 hqT hal (hre.trans (by rw [hpx])) hp'))
          · right
            refine ⟨p.re, rfl, Or.inr fun ε' hε' => ?_⟩
            have hlt : x < p.re := lt_of_le_of_ne ((hlb y hy hal).trans h1.1) (Ne.symm hpx)
            have h2 := (arg_near hlt.ne).mono_left (hfilt (p.re : ℂ))
            rw [ite_eq_right (not_lt.2 hlt.le)] at h2
            filter_upwards [h2.eventually (gt_mem_nhds (show 0 < ε' * π by positivity))] with ζ hζ
            exact (div_le_iff₀ hp).2 hζ.le
      · exact Or.inl (hgood (P.chart_bdry_H hq0 hqT hp' hpG h))
  · intro y hy hal
    have hre := P.alive_real hq0 hal
    set x := (fwdMap W q y).re with hx
    rw [hre]
    have key := max_single (P.chart_open hq0 hqT) hsub (P.chart_bounded hq0 hqT) hβ hβ0 (N := ∅) (by simp)
      (u := fun ζ => 1 - arg (ζ - x) / π)
      (fun ζ hζ => by
        have := (InnerProductSpace.harmonicAt_const (1 : ℝ)).sub
          ((arg_harm_sub x (hsub hζ)).const_smul (c := π⁻¹))
        refine (InnerProductSpace.harmonicAt_congr_nhds (Eventually.of_forall fun v => ?_)).1 this
        simp [div_eq_inv_mul])
      (fun ζ hζ => by
        have := div_nonneg (arg_mem (sub_mem_H (hsub hζ) x)).1.le hp.le
        show 1 - arg (ζ - x) / π ≤ 1
        linarith) (fun p hp' hpG => ?_) (P.chart_self hq0 hqT)
    · have h1 : 1 - arg (fwdMap W q z - x) / π ≤ ε / π := key.trans hβz
      rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hp] at h1
      linarith
    · have hgood : bext W q p ∈ η '' Ioc q T →
          ∀ ε : ℝ, 0 < ε → ∀ᶠ ζ in 𝓝[chart W η T z q] p, 1 - ε ≤ β ζ := fun h ε' hε' => by
        filter_upwards [hβb p hp' h] with ζ hζ; linarith
      have hpi : 0 ≤ p.im := P.closure_chart hq0 hqT hp'
      rcases hpi.eq_or_lt with h | h
      · have e : p = (p.re : ℂ) := Complex.ext (by simp) (by simp [← h])
        rw [e] at hp' hgood ⊢
        rcases P.chart_bdry_real hq0 hqT hp' with h1 | h1
        · exact Or.inl (hgood h1)
        · by_cases hpx : p.re = x
          · exact Or.inl (hgood (P.chart_bdry_alive hq0 hqT hal (hre.trans (by rw [hpx])) hp'))
          · right
            refine ⟨p.re, rfl, Or.inr fun ε' hε' => ?_⟩
            have hlt : p.re < x := lt_of_le_of_ne (h1.2.trans (hrb y hy hal)) hpx
            have h2 := (arg_near hlt.ne').mono_left (hfilt (p.re : ℂ))
            rw [ite_eq_left hlt] at h2
            filter_upwards [h2.eventually (lt_mem_nhds (show π - ε' * π < π by nlinarith))] with ζ hζ
            show 1 - arg (ζ - x) / π ≤ ε'
            rw [sub_le_comm, le_div_iff₀ hp]
            linarith
      · exact Or.inl (hgood (P.chart_bdry_H hq0 hqT hp' hpG h))

end Pkt

end IGBlueprint.Lib.N18_1Fin

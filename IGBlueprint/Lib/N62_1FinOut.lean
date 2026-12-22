import IGBlueprint.Lib.N62_1FinCor
import IGBlueprint.Lib.N43_3FinRsmLin

/-!
# Node 62.1: the corrected mean on the outer flanks

Outside the corners the hydrodynamic chart is real, and it does not meet the path. There the mean of the field has the wall value, and
the argument of the chart tends to zero.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped NNReal Real unitInterval

namespace IGBlueprint.Lib.N62_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N62_2Fin
open IGBlueprint.Lib.N59_2Fin (hf ext)
open IGBlueprint.Lib.N25_6Fin (Alive)
open IGBlueprint.Lib.N29_8Fin (NearId SecArg)
local notation "QH" => QuantumZipper.H

variable {z : ℂ} {γ : Ray} {c : Curve} {x l r : ℝ}

/-- Outside the corners the chart is real. -/
theorem out_im (h : Hyd z γ c x l r) {t : ℝ} (ht : t < l ∨ r < t) : (hf c t).im = 0 := by
  obtain ⟨l', r', h1, h2, h3, h4⟩ := (pre_of_wlk h.wlk h.hz).exists_corners
  have hl := (h.tip_iff l').1 ((h2 l').2 (Or.inl rfl))
  have hr := (h.tip_iff r').1 ((h2 r').2 (Or.inr rfl))
  have hlr := h.lt
  have : l' = l ∧ r' = r := by
    rcases hl with a | a <;> rcases hr with b | b
    · linarith
    · exact ⟨a, b⟩
    · linarith
    · linarith
  rcases ht with ht | ht
  · exact h3 t (by rw [this.1]; exact ht)
  · exact h4 t (by rw [this.2]; exact ht)

theorem out_notMem (h : Hyd z γ c x l r) {t : ℝ} (ht : t < l ∨ r < t) : hf c t ∉ c.finiteTrace := by
  have h0 := out_im h ht
  rw [h.wlk.mem_finite]
  rintro (h2 | h2 | ⟨u, hu, h2⟩)
  · have hlr := h.lt
    rcases (h.tip_iff t).1 h2 with h3 | h3 <;> rcases ht with ht | ht <;> linarith
  · have h3 : 0 < z.im := h.hz
    rw [← h2, h0] at h3; exact lt_irrefl _ h3
  · have h3 : 0 < (N43_1Fin.pos hWin z γ u).im := (N43_2Fin.path_of_fine h.wlk.fine).maps hu
    rw [← h2, h0] at h3; exact lt_irrefl _ h3

/-- The argument of the chart tends to zero on the outer flanks. -/
theorem out_arg (h : Hyd z γ c x l r) {t : ℝ} (ht : t < l ∨ r < t) : Tendsto c.hydroArg (𝓝[H] (t : ℂ)) (𝓝 0) := by
  obtain ⟨Λ, hΛ⟩ := h.near.exists_secArg
  have hup : MapsTo (hf c) QH QH := fun w hw => (h.bij.mapsTo hw).1
  have key : Tendsto (fun y => Λ (y, y)) (𝓝[QH] (t : ℂ)) (𝓝 0) := by
    rcases ht with ht | ht
    · exact (N43_3Fin.Rst.outer h.near hup hΛ (a := t - 1) (b := l) fun s hs => out_im h (Or.inl hs.2)).2 t ⟨by linarith, ht⟩
    · exact (N43_3Fin.Rst.outer h.near hup hΛ (a := r) (b := t + 1) fun s hs => out_im h (Or.inr hs.1)).2 t ⟨ht, by linarith⟩
  refine key.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact N43_3Fin.Rst.diag_eq hΛ h.lift.1 h.lift.2 y hy

/-- **The corrected mean on the outer flanks.** -/
theorem out_lim (h : Hyd z γ c x l r) {b : Steps} (hb : b.valid) (hx : x ∉ b.changes) {m : ℂ → ℝ} (k θ : ℝ)
    (hm : ∀ y : ℝ, y ∉ b.changes → (y : ℂ) ∉ c.finiteTrace → Tendsto m (𝓝[H] (y : ℂ)) (𝓝 (b.value y))) :
    ∃ δ > 0, ∀ t : ℝ, t ∈ Ioo (l - δ) l ∨ t ∈ Ioo r (r + δ) →
      Tendsto (fun y => m (hf c y) + (θ * chi k - chi k * c.hydroArg y)) (𝓝[H] (t : ℂ)) (𝓝 (b.value x + θ * chi k)) := by
  obtain ⟨ρ, hρ, hd⟩ := Metric.isOpen_iff.1 (b.changes.finite_toSet.isClosed.isOpen_compl) x (by simpa using hx)
  have hd' : Disjoint (ball x ρ) (b.changes : Set ℝ) := disjoint_left.2 fun y hy hy2 => hd hy hy2
  have hcr : Continuous fun t : ℝ => (hf c t).re := Complex.continuous_re.comp
    (h.near.cont.comp_continuous Complex.continuous_ofReal fun t => by simp)
  have hnear : ∀ p : ℝ, hf c p = x → ∃ δ > 0, ∀ t ∈ ball p δ, (hf c t).re ∈ ball x ρ := fun p hp => by
    have h1 := hcr.continuousAt (x := p) |>.preimage_mem_nhds (by
      show ball x ρ ∈ 𝓝 (hf c p).re
      rw [hp]; exact ball_mem_nhds x hρ)
    exact Metric.mem_nhds_iff.1 h1
  obtain ⟨δ₁, hδ₁, h1⟩ := hnear l ((h.tip_iff l).2 (Or.inl rfl))
  obtain ⟨δ₂, hδ₂, h2⟩ := hnear r ((h.tip_iff r).2 (Or.inr rfl))
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ht => ?_⟩
  have m1 := min_le_left δ₁ δ₂
  have m2 := min_le_right δ₁ δ₂
  have ho : t < l ∨ r < t := ht.imp (fun h => h.2) fun h => h.1
  have hre : (hf c t).re ∈ ball x ρ := by
    rcases ht with ht | ht
    · exact h1 t (by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2])
    · exact h2 t (by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2])
  have e : hf c t = (((hf c t).re : ℝ) : ℂ) := Complex.ext (by simp) (by rw [out_im h ho]; simp)
  have h3 := hm (hf c t).re (fun h4 => hd hre h4) (by rw [← e]; exact out_notMem h ho)
  rw [N43_2Fin.value_const hb hd' hre, ← e] at h3
  have h4 : Tendsto (hf c) (𝓝[H] (t : ℂ)) (𝓝[H] (hf c t)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(h.near.cont t (by simp)).tendsto.mono_left (nhdsWithin_mono _ N59_2Fin.H_sub), ?_⟩
    filter_upwards [self_mem_nhdsWithin] with w hw using (h.bij.mapsTo hw).1
  have h5 := (h3.comp h4).add (tendsto_const_nhds (x := θ * chi k) |>.sub ((out_arg h ho).const_mul (chi k)))
  rw [mul_zero, sub_zero] at h5
  exact h5

end IGBlueprint.Lib.N62_1Fin

import IGBlueprint.Lib.N29_4FinFar

/-! # Node 29.4: marks and edges of a valid path

Marks and edges through the boundary values of the mapping-out functions, their size and their
continuity in time. -/

set_option autoImplicit false
noncomputable section

open Set Metric Filter Topology
open scoped NNReal

namespace IGBlueprint.Lib.N29_4Fin

open InteractingSLE
local notation "QH" => QuantumZipper.H

variable {a : HalfPath} {s : Side} {t : ℝ≥0} {M : ℝ}

theorem sign_or (s : Side) : s.sign = 1 ∨ s.sign = -1 := by cases s <;> simp [Side.sign]

theorem abs_sign (s : Side) : |s.sign| = 1 := by cases s <;> simp [Side.sign]

/-- The boundary value of the mapping-out function at a real point. -/
def Bv (a : HalfPath) (t : ℝ≥0) (y : ℝ) : ℝ := (N29_3R.bv (Gf a t) y).re

theorem extent_def (a : HalfPath) (s : Side) (t : ℝ≥0) :
    a.extent s t = sSup (N29_3M.S a.η s.sign t) := rfl

theorem capCont {b : ℝ≥0 → ℝ} (ha : a.valid) (h : a.capContinuous b) : Continuous b := by
  obtain ⟨c, hc, rfl⟩ := h
  exact continuousOn_univ.1 (hc.comp ((n29_3 a ha).2.2.1.continuousOn) fun x _ => mem_range_self x)

section
variable (ha : a.valid)
include ha

theorem cap_cont : Continuous a.cap := (n29_3 a ha).2.2.1
theorem cap_mono : Monotone a.cap := (n29_3 a ha).2.2.2.1
theorem cap_zero : a.cap 0 = 0 := (n29_3 a ha).2.1

theorem edge_cont (s : Side) : Continuous (a.edge s) :=
  capCont ha ((n29_3 a ha).2.2.2.2.2.1 s).2.1

theorem mark_cont {x : ℝ} (hx : 0 ≤ s.sign * x) : Continuous (a.mark s x) :=
  capCont ha (((n29_3 a ha).2.2.2.2.2.1 s).2.2.2 x hx).2.1

theorem edge_mono (s : Side) : Monotone fun t => s.sign * a.edge s t :=
  ((n29_3 a ha).2.2.2.2.2.1 s).2.2.1

theorem mark_mono {x : ℝ} (hx : 0 ≤ s.sign * x) : Monotone fun t => s.sign * a.mark s x t :=
  (((n29_3 a ha).2.2.2.2.2.1 s).2.2.2 x hx).2.2

theorem extent_nonneg (s : Side) (t : ℝ≥0) : 0 ≤ a.extent s t :=
  N29_3M.extent_nonneg ha.1 ha.2.1 (sign_or s) t

theorem free {y : ℝ} (hy : a.extent s t < s.sign * y) :
    ∃ ρ > 0, Disjoint (ball (y : ℂ) ρ) (Kf a t) :=
  N29_3M.free_of_extent ha.1 ha.2.1 (sign_or s) t y hy

theorem surv_eq {y : ℝ} (hy : a.extent s t < s.sign * y) : a.survivingImage t y = Bv a t y := by
  obtain ⟨ρ, hρ, hd⟩ := free ha hy
  unfold HalfPath.survivingImage Bv
  rw [ext_eq ha, N29_3M.limUnder_exterior_eq (hull ha t) (mapOut ha t)
    (fun z hz => g_eq ha t (by rwa [ext_eq ha])) hρ hd]

theorem edge_eq : a.edge s t = limUnder (𝓝[>] (a.extent s t)) (fun r => Bv a t (s.sign * r)) := by
  unfold HalfPath.edge limUnder
  congr 1
  refine Filter.map_congr ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact surv_eq ha (by rw [N29_3M.sign_mul_sign_mul (sign_or s)]; exact hr)

/-- The edge is the limit of the boundary values. -/
theorem tendsto_edge :
    Tendsto (fun r => Bv a t (s.sign * r)) (𝓝[>] (a.extent s t)) (𝓝 (a.edge s t)) := by
  have h := (N29_3M.tendsto_edge (hull ha t) (mapOut ha t) (sign_or s)
    (fun y hy => free ha (s := s) (t := t) hy)).2.2
  have e : a.edge s t = _ := (edge_eq ha).trans h.limUnder_eq
  rw [e]; exact h

variable (hM0 : 0 < M) (hM : ∀ s ≤ t, ‖a.η s‖ ≤ M)
include hM0 hM

theorem extent_le : a.extent s t ≤ M := by
  refine csSup_le ⟨0, N29_3M.zero_mem_S ha.2.1 t⟩ ?_
  rintro r ⟨hr, u, hu, he⟩
  have h1 := hM u hu.2
  rw [he, Complex.norm_real, Real.norm_eq_abs, abs_mul] at h1
  change |s.sign| * |r| ≤ M at h1
  rw [abs_sign, one_mul] at h1
  exact (le_abs_self r).trans h1

theorem Bv_le {y : ℝ} (hy : a.extent s t < s.sign * y) : |Bv a t y| ≤ |y| + 5 * M := by
  obtain ⟨ρ, hρ, hd⟩ := free ha hy
  have ht := N29_3R.tendsto_bv (hull ha t) (mapOut ha t) hρ hd
  have : (𝓝[QH] (y : ℂ)).NeBot := N29_3R.neBot y
  have h1 : Tendsto (fun v : ℂ => ‖v‖ + 5 * M) (𝓝[QH] (y : ℂ)) (𝓝 (‖(y : ℂ)‖ + 5 * M)) :=
    ((continuous_norm.add continuous_const).tendsto _).mono_left nhdsWithin_le_nhds
  have h2 : ‖N29_3R.bv (Gf a t) y‖ ≤ ‖(y : ℂ)‖ + 5 * M := by
    refine le_of_tendsto_of_tendsto ht.norm h1 (?_ : ∀ᶠ v in 𝓝[QH] (y : ℂ), _)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds _ hρ)] with v hv hvb
    have := IsMapOut.norm_sub_center_le (x := 0) (hull ha t) (mapOut ha t) hM0
      (by simpa using Kf_subset hM0.le hM) (v := v) ⟨hv, disjoint_left.1 hd hvb⟩
    simpa using this
  rw [Complex.norm_real, Real.norm_eq_abs] at h2
  exact (Complex.abs_re_le_norm _).trans h2

theorem edge_le : |a.edge s t| ≤ 6 * M := by
  have h1 : Tendsto (fun r => |Bv a t (s.sign * r)|) (𝓝[>] (a.extent s t)) (𝓝 |a.edge s t|) :=
    (tendsto_edge ha).abs
  have h2 : Tendsto (fun r : ℝ => r + 5 * M) (𝓝[>] (a.extent s t)) (𝓝 (a.extent s t + 5 * M)) :=
    ((continuous_id.add continuous_const).tendsto _).mono_left nhdsWithin_le_nhds
  refine (le_of_tendsto_of_tendsto h1 h2 ?_).trans (by linarith [extent_le ha hM0 hM (s := s)])
  filter_upwards [self_mem_nhdsWithin] with r hr
  have h3 := Bv_le ha hM0 hM (s := s) (y := s.sign * r)
    (by rw [N29_3M.sign_mul_sign_mul (sign_or s)]; exact hr)
  rwa [abs_mul, abs_sign, one_mul, abs_of_nonneg ((extent_nonneg ha s t).trans hr.le)] at h3

theorem mark_le {x : ℝ} (hx : 0 ≤ s.sign * x) : |a.mark s x t| ≤ |x| + 6 * M := by
  unfold HalfPath.mark
  split_ifs with h
  · linarith [edge_le ha hM0 hM (s := s), abs_nonneg x]
  · have h1 : a.extent s t < s.sign * x := by
      have : |x| = s.sign * x := by
        rw [← abs_of_nonneg hx, abs_mul, abs_sign, one_mul]
      rw [← this]; exact not_le.1 h
    rw [surv_eq ha h1]
    linarith [Bv_le ha hM0 hM h1]

end

end IGBlueprint.Lib.N29_4Fin

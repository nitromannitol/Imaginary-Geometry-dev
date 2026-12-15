import IGBlueprint.Geometry

/-!
# Helpers for node 1.4

The last clause of 1.4 (countably many points with at least three accesses) follows from the
unlinking clause alone: three accesses of a fiber with angles `t₁ < t₂ < t₃ < t₁ + 2π` are
separated by three rationals, and two distinct fibers giving the same rational triple are
interlaced (the "triangles of distinct fibers have disjoint interiors" step of the printed proof).
-/

set_option autoImplicit false
noncomputable section

open Set Real

namespace IGBlueprint.Lib.N1_4

open IGBlueprint

theorem cpt_add_two_pi (u : ℝ) : cpt (u + 2 * π) = cpt u := by
  unfold cpt cis
  congr 1
  have h : ((u + 2 * π : ℝ) : ℂ) * Complex.I = (u : ℂ) * Complex.I + 2 * π * Complex.I := by
    push_cast; ring
  rw [h]
  exact Complex.exp_periodic _

theorem cpt_arg {z : ℂ} (hz : ‖z‖ = 1) : cpt (Complex.arg z) = pt z := by
  unfold cpt cis
  congr 1
  have h := Complex.norm_mul_exp_arg_mul_I z
  rw [hz, Complex.ofReal_one, one_mul] at h
  exact h

/-- Three distinct reals with a property can be listed in increasing order. -/
theorem sort3 {P : ℝ → Prop} {x y z : ℝ} (hx : P x) (hy : P y) (hz : P z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ∃ a b c : ℝ, a < b ∧ b < c ∧ P a ∧ P b ∧ P c := by
  rcases lt_trichotomy x y with h1 | h1 | h1 <;> rcases lt_trichotomy x z with h2 | h2 | h2 <;>
    rcases lt_trichotomy y z with h3 | h3 | h3
  all_goals first
    | exact absurd h1 hxy
    | exact absurd h2 hxz
    | exact absurd h3 hyz
    | (exfalso; linarith)
    | exact ⟨x, y, z, by linarith, by linarith, hx, hy, hz⟩
    | exact ⟨x, z, y, by linarith, by linarith, hx, hz, hy⟩
    | exact ⟨y, x, z, by linarith, by linarith, hy, hx, hz⟩
    | exact ⟨y, z, x, by linarith, by linarith, hy, hz, hx⟩
    | exact ⟨z, x, y, by linarith, by linarith, hz, hx, hy⟩
    | exact ⟨z, y, x, by linarith, by linarith, hz, hy, hx⟩

/-- A subset of the circle with at least three points has three points at increasing angles
within one turn. -/
theorem exists_three_angles {A : Set Sph} (hA : A ⊆ unitCircle) (h3 : 3 ≤ A.encard) :
    ∃ t₁ t₂ t₃ : ℝ, t₁ < t₂ ∧ t₂ < t₃ ∧ t₃ < t₁ + 2 * π ∧
      cpt t₁ ∈ A ∧ cpt t₂ ∈ A ∧ cpt t₃ ∈ A := by
  have hA' : ∀ u ∈ A, ∃ z : ℂ, ‖z‖ = 1 ∧ u = pt z := by
    intro u hu
    obtain ⟨z, hz, rfl⟩ := hA hu
    have hz' : z ∈ Metric.sphere (0 : ℂ) 1 := hz
    exact ⟨z, mem_sphere_zero_iff_norm.1 hz', rfl⟩
  let g : Sph → ℝ := fun u => Complex.arg (value u)
  have hcg : ∀ u ∈ A, cpt (g u) = u := by
    intro u hu
    obtain ⟨z, hz, rfl⟩ := hA' u hu
    exact cpt_arg hz
  have hinj : InjOn g A := by
    intro u hu v hv huv
    rw [← hcg u hu, ← hcg v hv, huv]
  have hT : 3 ≤ (g '' A).encard := by rwa [hinj.encard_image]
  obtain ⟨T, hTs, hT3⟩ := Set.exists_subset_encard_eq hT
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Set.encard_eq_three.1 hT3
  have hmem : ∀ t ∈ g '' A, cpt t ∈ A ∧ -π < t ∧ t ≤ π := by
    rintro t ⟨u, hu, rfl⟩
    refine ⟨?_, Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
    rw [hcg u hu]
    exact hu
  have hx := hmem x (hTs (by simp))
  have hy := hmem y (hTs (by simp))
  have hz := hmem z (hTs (by simp))
  obtain ⟨a, b, c, hab, hbc, ha, hb, hc⟩ :=
    sort3 (P := fun t => cpt t ∈ A ∧ -π < t ∧ t ≤ π) hx hy hz hxy hxz hyz
  exact ⟨a, b, c, hab, hbc, by linarith [ha.2.1, hc.2.2], ha.1, hb.1, hc.1⟩

/-- Pairwise unlinked fibers: only countably many have at least three accesses. -/
theorem countable_three_of_not_interlaced (f : SphereMap)
    (h : ∀ p q, p ≠ q → ¬ Interlaced (accesses f p) (accesses f q)) :
    {p | 3 ≤ (accesses f p).encard}.Countable := by
  have key : ∀ p ∈ {p | 3 ≤ (accesses f p).encard}, ∃ r : ℚ × ℚ × ℚ, ∃ t₁ t₂ t₃ : ℝ,
      cpt t₁ ∈ accesses f p ∧ cpt t₂ ∈ accesses f p ∧ cpt t₃ ∈ accesses f p ∧
      t₁ < r.1 ∧ (r.1 : ℝ) < t₂ ∧ t₂ < r.2.1 ∧ (r.2.1 : ℝ) < t₃ ∧ t₃ < r.2.2 ∧
      (r.2.2 : ℝ) < t₁ + 2 * π := by
    intro p hp
    obtain ⟨t₁, t₂, t₃, h12, h23, h31, m1, m2, m3⟩ :=
      exists_three_angles (A := accesses f p) (fun u hu => hu.1) hp
    obtain ⟨q₁, hq₁, hq₁'⟩ := exists_rat_btwn h12
    obtain ⟨q₂, hq₂, hq₂'⟩ := exists_rat_btwn h23
    obtain ⟨q₃, hq₃, hq₃'⟩ := exists_rat_btwn h31
    exact ⟨(q₁, q₂, q₃), t₁, t₂, t₃, m1, m2, m3, hq₁, hq₁', hq₂, hq₂', hq₃, hq₃'⟩
  choose! r t₁ t₂ t₃ m1 m2 m3 a1 a2 a3 a4 a5 a6 using key
  refine Set.MapsTo.countable_of_injOn (f := r) (Set.mapsTo_univ _ _) ?_ Set.countable_univ
  intro p hp p' hp' hpp
  by_contra hne
  have e1 : ((r p').1 : ℝ) = (r p).1 := by rw [hpp]
  have e2 : ((r p').2.1 : ℝ) = (r p).2.1 := by rw [hpp]
  have e3 : ((r p').2.2 : ℝ) = (r p).2.2 := by rw [hpp]
  have b1 := a1 p hp; have b2 := a2 p hp; have b3 := a3 p hp
  have b4 := a4 p hp; have b5 := a5 p hp; have b6 := a6 p hp
  have c1 := a1 p' hp'; have c2 := a2 p' hp'; have c3 := a3 p' hp'
  have c4 := a4 p' hp'; have c5 := a5 p' hp'; have c6 := a6 p' hp'
  rcases lt_trichotomy (t₂ p) (t₂ p') with hlt | heq | hgt
  · refine h p p' hne ⟨t₂ p, t₂ p', t₃ p, t₁ p' + 2 * π, hlt, by linarith, by linarith,
      by linarith, m2 p hp, m3 p hp, m2 p' hp', ?_⟩
    rw [cpt_add_two_pi]
    exact m1 p' hp'
  · have hA := (m2 p hp).2
    have hB := (m2 p' hp').2
    rw [heq] at hA
    exact hne (hA.symm.trans hB)
  · refine h p' p (Ne.symm hne) ⟨t₂ p', t₂ p, t₃ p', t₁ p + 2 * π, hgt, by linarith,
      by linarith, by linarith, m2 p' hp', m3 p' hp', m2 p hp, ?_⟩
    rw [cpt_add_two_pi]
    exact m1 p hp

end IGBlueprint.Lib.N1_4

import IGBlueprint.Lib.N36_2FinReaPl

/-!
# Node 36.2, step `RealizeStep`: two curves which run together

`shares`: if a prefix of `a` is represented in `O ⊆ V` by a prefix of `b`, then the two curves run together before they leave `V`.
`stp_prefix`: the stopped curve of a plane ray is a prefix of the whole curve.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N36_2Fin

open IGBlueprint IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N43_1Fin IGBlueprint.Lib.CurveMeas IGBlueprint.Lib.N4_3Rep
  IGBlueprint.Lib.StrongMarkov

local notation "I" => unitInterval

/-- A part of a prefix is a part of the curve. -/
theorem part_prefix (a : Curve) {τ x y : ℝ} (hτ : τ ∈ I) (hx : x ∈ I) (hy : y ∈ I) (hxy : x ≤ y) :
    (a.part 0 τ).part x y = a.part (τ * x) (τ * y) := by
  refine N6_3.ofFun_congr fun r hr => ?_
  have h1 : x + (y - x) * r ∈ I := ⟨by nlinarith [hx.1, hr.1], by nlinarith [hr.2, hy.2]⟩
  show (a.part 0 τ).run (x + (y - x) * r) = a.run (τ * x + (τ * y - τ * x) * r)
  rw [N1_1.part_run a hτ h1]
  congr 1; ring

theorem partOf_partOf (f : RawCurve) {s t x : ℝ} (hx : x ∈ I) : partOf (partOf f s t) 0 x = partOf f s (s + (t - s) * x) := by
  ext u
  have h1 : (0 : ℝ) + (x - 0) * u ∈ I := by rw [zero_add, sub_zero]; exact unitInterval.mul_mem hx u.2
  show ex (partOf f s t) (0 + (x - 0) * u) = ex f (s + (s + (t - s) * x - s) * u)
  rw [ex_partOf _ h1]
  congr 1; ring

/-- **The common piece inside `O`.** -/
theorem common {O : Set Sph} (hO : IsOpen O) {c d : Curve} (h : RepW O c d) : ∃ s u t v : ℝ, 0 < s ∧ s < u ∧ u < 1 ∧ 0 < t ∧ t < v ∧ v < 1 ∧
    (∀ x ∈ Icc 0 u, c.run x ∈ O) ∧ (∀ x ∈ Icc 0 v, d.run x ∈ O) ∧ c.part s u = d.part t v := by
  obtain ⟨s, t, t', W⟩ := h
  set p := partOf c.rep s 1 with hp
  set q := partOf d.rep t t' with hq
  have i0 : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  have i1 : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  have p0 : ex p 0 = ex c.rep s := by rw [hp, ex_partOf _ i0]; congr 1; ring
  have p1 : ex p 1 = ex c.rep 1 := by rw [hp, ex_partOf _ i1]; congr 1; ring
  have q0 : ex q 0 = ex d.rep t := by rw [hq, ex_partOf _ i0]; congr 1; ring
  have q1 : ex q 1 = ex d.rep t' := by rw [hq, ex_partOf _ i1]; congr 1; ring
  have hLp : 0 < Curve.clock p 1 := clock_pos_of_ne (x := 0) (y := 1) (by rw [p0, p1]; exact W.ne1)
  have hLq : 0 < Curve.clock q 1 := clock_pos_of_ne (x := 0) (y := 1) (by rw [q0, q1, ← W.ends.1, ← W.ends.2]; exact W.ne1)
  have hs0 : 0 < s := lt_of_le_of_ne W.hs.1 fun h => W.ne0 (by rw [← h])
  have hs1 : s < 1 := lt_of_le_of_ne W.hs.2 fun h => W.ne1 (by rw [h])
  have ht0 : 0 < t := lt_of_le_of_ne W.ht.1 fun h => W.ne0' (by rw [← h])
  have htt := W.lt
  set e := Curve.ofRaw p with he
  have he' : e = Curve.ofRaw q := W.eq
  -- a short initial piece of the common piece
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ x ∈ Icc 0 ρ, ex e.rep x ∈ O := by
    have h1 : ex e.rep 0 ∈ O := by
      rw [he, ex_rep0 hLp, p0]; exact W.inO ⟨s, ⟨hs0.le, le_rfl⟩, rfl⟩
    have h2 := (continuous_ex e.rep).continuousAt.preimage_mem_nhds (hO.mem_nhds h1)
    obtain ⟨ε, hε, h3⟩ := Metric.mem_nhds_iff.1 h2
    refine ⟨min (ε / 2) (1 / 2), by positivity, (min_le_right _ _).trans_lt (by norm_num), fun x hx => h3 ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hx.1]
    linarith [hx.2.trans (min_le_left _ _)]
  have sj : ∀ {f : RawCurve}, 0 < Curve.clock f 1 → ∃ x, 0 < x ∧ x < 1 ∧ phr f x = ρ := fun {f} hf => by
    obtain ⟨x, hx, h1⟩ := exists_phr hf zero_le_one (y := ρ) (by rw [phr_zero hf, phr_one hf]; exact ⟨hρ0.le, hρ1.le⟩)
    refine ⟨x, lt_of_le_of_ne hx.1 fun h => ?_, lt_of_le_of_ne hx.2 fun h => ?_, h1⟩
    · rw [← h, phr_zero hf] at h1; exact hρ0.ne h1
    · rw [h, phr_one hf] at h1; exact hρ1.ne h1.symm
  obtain ⟨α, a0, a1, ha⟩ := sj hLp
  obtain ⟨β, b0, b1, hb⟩ := sj hLq
  have ia : α ∈ I := ⟨a0.le, a1.le⟩
  have ib : β ∈ I := ⟨b0.le, b1.le⟩
  have eA : Curve.ofRaw (partOf e.rep 0 ρ) = Curve.ofRaw (partOf p 0 α) := by
    have := ofRaw_part hLp i0 ia a0.le
    rwa [phr_zero hLp, ha] at this
  have eB : Curve.ofRaw (partOf e.rep 0 ρ) = Curve.ofRaw (partOf q 0 β) := by
    have := ofRaw_part hLq i0 ib b0.le
    rwa [phr_zero hLq, hb, ← he'] at this
  have pO : ∀ x ∈ Icc 0 α, ex p x ∈ O := fun x hx => by
    have h1 := image_phr hLp (a := 0) a0.le
    rw [phr_zero hLp, ha] at h1
    obtain ⟨y, hy, h2⟩ := h1.ge ⟨x, hx, rfl⟩
    rw [← h2]; exact hρ y hy
  have qO : ∀ x ∈ Icc 0 β, ex q x ∈ O := fun x hx => by
    have h1 := image_phr hLq (a := 0) b0.le
    rw [phr_zero hLq, hb, ← he'] at h1
    obtain ⟨y, hy, h2⟩ := h1.ge ⟨x, hx, rfl⟩
    rw [← h2]; exact hρ y hy
  have run_in : ∀ (f : Curve) {x₀ x₁ γ : ℝ}, x₀ < x₁ → 0 < γ → γ < 1 → (ex f.rep '' Icc 0 x₀ ⊆ O) → (∀ x ∈ Icc 0 γ, ex (partOf f.rep x₀ x₁) x ∈ O) →
      ∀ x ∈ Icc 0 (x₀ + (x₁ - x₀) * γ), f.run x ∈ O := fun f x₀ x₁ γ h01 g0 g1 h1 h2 x hx => by
    rw [run_ex]
    rcases le_total x x₀ with h | h
    · exact h1 ⟨x, ⟨hx.1, h⟩, rfl⟩
    · have hd : 0 < x₁ - x₀ := sub_pos.2 h01
      have h3 : (x - x₀) / (x₁ - x₀) ∈ Icc 0 γ := ⟨div_nonneg (sub_nonneg.2 h) hd.le, (div_le_iff₀ hd).2 (by linarith [hx.2])⟩
      have h4 := h2 _ h3
      rw [ex_partOf _ ⟨h3.1, h3.2.trans g1.le⟩] at h4
      have h5 : x₀ + (x₁ - x₀) * ((x - x₀) / (x₁ - x₀)) = x := by field_simp; ring
      rwa [h5] at h4
  refine ⟨s, s + (1 - s) * α, t, t + (t' - t) * β, hs0, by nlinarith, by nlinarith, ht0, by nlinarith, ?_, run_in c hs1 a0 a1 W.inO pO,
    run_in d htt b0 b1 W.inO' qO, ?_⟩
  · have h1 := W.ht'.2
    nlinarith
  · rw [part_eq_partOf, part_eq_partOf, ← partOf_partOf _ ia, ← partOf_partOf _ ib]
    exact eA.symm.trans eB

/-- **Two curves with a common piece inside `V`.** -/
theorem shares {O V : Set Sph} (hO : IsOpen O) (hOV : O ⊆ V) {a b c d : Curve} (h : RepW O c d) (ha : c.Prefix a) (hb : d.Prefix b) :
    a.sharesEarly b V := by
  obtain ⟨s, u, t, v, s0, su, u1, t0, tv, v1, h1, h2, h3⟩ := common hO h
  obtain ⟨τ, hτ, rfl⟩ := ha
  obtain ⟨σ, hσ, rfl⟩ := hb
  obtain ⟨s', t', t'', W⟩ := h
  have pos : ∀ {f : Curve} {ρ x : ℝ}, ρ ∈ I → x ∈ I → ex (f.part 0 ρ).rep x ≠ ex (f.part 0 ρ).rep 0 → 0 < ρ :=
    fun {f ρ x} hρ hx h => lt_of_le_of_ne hρ.1 fun h0 => h (by
      rw [← run_ex, ← run_ex, N1_1.part_run f hρ hx, N1_1.part_run f hρ ⟨le_rfl, zero_le_one⟩, ← h0, zero_mul, zero_mul])
  have hτ0 := pos hτ W.hs W.ne0
  have hσ0 := pos hσ W.ht W.ne0'
  have tr : ∀ {f : Curve} {ρ y : ℝ}, ρ ∈ I → 0 < ρ → y ∈ I → (∀ x ∈ Icc 0 y, (f.part 0 ρ).run x ∈ O) → (f.part 0 (ρ * y)).trace ⊆ V :=
    fun {f ρ y} hρ h0 hy h => by
      rintro _ ⟨x, hx, rfl⟩
      rw [← N1_1.part_part f hρ hy, N1_1.part_run _ hy hx]
      exact hOV (h _ ⟨mul_nonneg hy.1 hx.1, mul_le_of_le_one_right hy.1 hx.2⟩)
  have iu : u ∈ I := ⟨(s0.trans su).le, u1.le⟩
  have iv : v ∈ I := ⟨(t0.trans tv).le, v1.le⟩
  refine ⟨τ * s, ⟨mul_pos hτ0 s0, by nlinarith [hτ.2]⟩, σ * t, ⟨mul_pos hσ0 t0, by nlinarith [hσ.2]⟩, τ * u,
    ⟨mul_lt_mul_of_pos_left su hτ0, by nlinarith [hτ.2]⟩, σ * v, ⟨mul_lt_mul_of_pos_left tv hσ0, by nlinarith [hσ.2]⟩, ?_, ?_⟩
  · exact union_subset (tr hτ hτ0 iu h1) (tr hσ hσ0 iv h2)
  · rw [← part_prefix a hτ ⟨s0.le, (su.trans u1).le⟩ iu su.le, ← part_prefix b hσ ⟨t0.le, (tv.trans v1).le⟩ iv tv.le]
    exact h3

variable {e : PlaneRay} {z : ℂ} {W : Window}

/-- **The stopped curve is a prefix of the whole curve.** -/
theorem stp_prefix (hn : Nice e) (hW : IsCompact (closure (points W))) : (stp e W z).Prefix (crv (pos e z) z) := by
  have hc : IsCompact (closure (points (around W z))) := (inside_around (z := z) (W := W) (O := ⊤) ⟨hW, subset_univ _⟩).1
  have trk : ∀ T, ∃ h : Trk (pos e z) z T, (e.prefixTo T).map (translate z) = h.crv := fun T => by
    have hg := (hn.full.can.2 T).1
    refine ⟨⟨hg.2.2.1.add continuousOn_const, by
      have h3 := hg.1.add_const z
      rw [zero_add] at h3; exact h3⟩, ?_⟩
    exact N30_1RayPrefix.prefixTo_map_eq_raw hg z
  obtain ⟨n, hN⟩ := hn.exit_unbounded (e.exitTime (around W z))
  obtain ⟨h1, e1⟩ := trk (e.exitTime (around W z))
  obtain ⟨h2, e2⟩ := trk (e.exitTime (exhauster ⊤ n))
  have g1 : Ray.geometry ⊤ z (e.addIndex 0).sequence n = (e.prefixTo (e.exitTime (exhauster ⊤ n))).map (translate z) := by
    show ((((e.addIndex 0).exitRay (exhauster ⊤ n))).exitPath (exhauster (around ⊤ z) n)).map _ = _
    rw [N25_1Fin.around_top rfl, N26_3Fin.exitPath_sequence (hn.leaves n) 0]; rfl
  have g2 := hn.geometry 0 z n
  rw [g1, e2] at g2
  have h3 : (stp e W z).Prefix h2.crv := by
    have h4 : stp e W z = (h2.mono (hN n le_rfl).le).crv := e1
    rw [h4]; exact h2.pre (hN n le_rfl).le
  refine prefix_trans h3 ?_
  rw [g2, crv_eq (hn.ridge z)]
  exact Trk.prefix_of_raw _ (N24_5Ray.sig_mem _)

end IGBlueprint.Lib.N36_2Fin

import IGBlueprint.Lib.N43_2FinDefs
import IGBlueprint.Lib.N31_6FinArm
import IGBlueprint.Lib.N29_12Fin
import IGBlueprint.Lib.N28_2Proof

/-!
# Node 43.2: contacts of two plane rays whose angles differ by a multiple of `π`

`ln_period`: the ray depends on the angle modulo `2π`. `plane_contact`: the ray of angle `θ` stays on one side of the ray of
angle `θ + nπ` near a common point, or it follows this ray for ever.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N43_2Fin

open IGBlueprint IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N31_6Fin
open IGBlueprint.Lib.N28_2Fin (Co Fol neg LocArc moveField_apply)
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)

variable {k : ℝ} {F : WPField (sd k).r → PlaneRay}

theorem ln_period (hk : flowing k) (θ : ℝ) (m : ℤ) (z : ℂ) (h : PlaneField) :
    ln F (θ + m * (2 * π)) z h = ln F θ z h := by
  have e : nf (sd k).r z ((θ + m * (2 * π)) * (sd k).σ) h = nf (sd k).r z (θ * (sd k).σ) h := by
    unfold nf
    rw [← reduce_shift_int (sd k).r (moveField ⊤ z (θ * (sd k).σ) h) m]
    congr 1
    refine N25_2.fld_ext fun φ => ?_
    rw [N25_2Pin.shift_apply, moveField_apply (maps_top z), moveField_apply (maps_top z), sd_r hk, sd_σ]
    ring
  unfold ln ray
  rw [e]

/-- A path on one closed side of a lift of the plane ray stays on one side near a contact. -/
theorem side_of_lift {e : PlaneRay} (he : Nice e) {v : ℂ} {b : ℝ → ℂ} (hb : Continuous b) {i : ℤ} {s t : ℝ}
    (hst : line e i s = b t) (h : range b ⊆ closure (upSet (line e i)) ∨ range b ⊆ closure (downSet (line e i))) :
    ∃ (d : Side) (f : Flattening), f.straight (pass (pos e v)) s ∧ ∀ᶠ u in 𝓝 t, 0 ≤ f.height d (pass (prj v b)) u := by
  have hf := properLine he i
  obtain ⟨G, hG⟩ := exists_flat (locArc_line hf v s)
  obtain ⟨W, hW, hside⟩ := N29_1.oriented_projected_sides
    (a := (⟨univ, line e i, fun _ _ => 0, 0⟩ : Passage)) (z := v) hf hG
  have hn : ∀ᶠ u in 𝓝 t, b u ∈ W := hb.continuousAt.preimage_mem_nhds (hst ▸ hW)
  obtain ⟨hU, hD, hdis, -⟩ := hf.sides
  have hG' : G.straight (pass (pos e v)) s := by rw [← prj_line he i v]; exact hG
  rcases h with h | h
  · refine ⟨.left, G, hG', ?_⟩
    filter_upwards [hn] with u hu
    have h1 : ¬ (G.F (Complex.exp (b u) + v)).im < 0 := fun h2 =>
      disjoint_left.1 (hdis.closure_left hD) (h ⟨u, rfl⟩) ((hside _ hu).2.1 h2)
    show 0 ≤ -(Side.left).sign * (G.F (Complex.exp (b u) + v)).im
    simp only [Side.sign]
    linarith [not_lt.1 h1]
  · refine ⟨.right, G, hG', ?_⟩
    filter_upwards [hn] with u hu
    have h1 : ¬ 0 < (G.F (Complex.exp (b u) + v)).im := fun h2 =>
      disjoint_left.1 (hdis.symm.closure_left hU) (h ⟨u, rfl⟩) ((hside _ hu).1.1 h2)
    show 0 ≤ -(Side.right).sign * (G.F (Complex.exp (b u) + v)).im
    simp only [Side.sign]
    linarith [not_lt.1 h1]

/-- A path which does not cross a plane ray stays on one side near a contact. -/
theorem blocks_of_nr {θ : ℝ} (hk : flowing k) {e : PlaneRay} (he : Nice e) {v u : ℂ} {y : ℝ → ℂ} (hy : Ridge y u)
    (hv : ∀ t, y t ≠ v) (h : ∀ s t, pos e v s = y t → NR k (hd k θ (θ + π)) (pos e v) y s t) {s t : ℝ}
    (hst : pos e v s = y t) : Blocks (pos e v) y s t := by
  obtain ⟨b, hb, hp⟩ := exists_log hy.cont hv
  obtain ⟨i, hi⟩ : ∃ i, line e i s = b t := by
    refine exists_deck (M := line e) (b := b) (z := v) (s := s) (t := t) (fun i t => ?_) ?_
    · unfold line deck; push_cast; ring
    · rw [prj_line he, hp]; exact hst
  have hf := properLine he i
  have hno : ∀ (d : Side) t, ¬ N29_1.Switches b (sd1 (line e i) d) (sd1 (line e i) d.opp) t := by
    intro d t hs
    obtain ⟨s, hst⟩ := N29_1.mem_range_of_switch hf hb (pair_sd _ d) hs
    obtain ⟨G, hG⟩ := exists_flat (locArc_line hf v s)
    have h1 := (switched_iff hf hb hst hG d).2 hs
    have h2 := prj_eq (z := v) hst
    rw [prj_line he] at hG h2
    rw [hp] at h1 h2
    exact not_dir hk d ((h s t h2).dir d G hG h1)
  have hside := N29_1.oneSided_of_no_switch hf hb (fun p q hpq => noRun_of_nr he hy h b hb hp i p q hpq)
    (hno .left) (hno .right)
  have := side_of_lift he (v := v) hb hi hside
  rw [hp] at this
  exact ⟨(h s t hst).out, (h s t hst).rev, this⟩

/-- **Contacts in the plane.** -/
theorem plane_contact (hk : flowing k) (hF : PlaneVersion (sd k) F) (θ : ℝ) (n : ℤ) (z w : ℂ) :
    ∀ᵐ g ∂plaw (sd k), ∀ s t, ln F (θ + n * π) w g s = ln F θ z g t →
      Blocks (ln F (θ + n * π) w g) (ln F θ z g) s t ∨ Mat (ln F (θ + n * π) w g) (ln F θ z g) s t := by
  have h27 : Frozen27_5 := N29_12Fin.frozen27_5
  have h28 : Frozen28_2 := N28_2Proof.n28_2
  rcases Int.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have e : ∀ g, ln F (θ + (2 * m : ℤ) * π) w g = ln F θ w g := fun g => by
      rw [← ln_period hk θ m w g]; congr 1; push_cast; ring
    filter_upwards [ae_contact h27 h28 hk (graph28_3 h27 h28 hk).1 hF θ w z, ae_ray hk hF θ w, ae_ray hk hF θ z]
      with g h1 h2 h3 s t hst
    rw [e] at hst ⊢
    by_cases hc : Co (ln F θ w g) (ln F θ z g) s t
    · exact Or.inr (mat_of_rule (h2.ridge w) (h3.ridge z) (fun s t hst => (h1 s t hst).1) hc)
    · have h4 := (h1 s t hst).1
      exact Or.inl ⟨hc, h4.norev, h4.side.resolve_left hc⟩
  · have e : ∀ g, ln F (θ + (2 * m + 1 : ℤ) * π) w g = ln F (θ - π) w g := fun g => by
      rw [← ln_period hk (θ - π) (m + 1) w g]; congr 1; push_cast; ring
    have hap : Apart (θ - π) θ := fun j hj => by
      have h1 : (1 : ℝ) = j * 2 := mul_right_cancel₀ Real.pi_ne_zero (by linarith)
      have h2 : (1 : ℤ) = j * 2 := by exact_mod_cast h1
      omega
    have hmiss : ∀ᵐ g ∂plaw (sd k), ∀ t, ln F θ z g t ≠ w := by
      by_cases hzw : z = w
      · subst hzw
        filter_upwards [ae_ray hk hF θ z] with g h1 using h1.ne_seed
      · exact ae_ne hk hF θ hzw
    filter_upwards [ae_nr h27 h28 hk hF hap w z, ae_ray hk hF (θ - π) w, ae_ray hk hF θ z, hmiss]
      with g h1 h2 h3 h4 s t hst
    rw [e] at hst ⊢
    refine Or.inl (blocks_of_nr (θ := θ - π) hk h2 (h3.ridge z) h4 (fun s t hst => ?_) hst)
    rw [sub_add_cancel]
    exact h1 s t hst

end IGBlueprint.Lib.N43_2Fin

import IGBlueprint.Lib.N11_4SdmMu

/-! # Node 11.4, the middle of a walk: the laws along a good path

`fst_spec`: the first stroke of a good path. `mu_first`, `mu_after`, `mu_zero`, `mu_idle`: the law in a gate at each state of a good path.
`Pick.step`: `Works.tilt`; `Pick.still`: `Works.idle`. `Pick.desc`: for each good arc and gate a first and a last state with the strokes. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Sdm
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Geo IGBlueprint.Lib.N11_4Rdd2 IGBlueprint.Lib.N11_4Rdm2
open IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda
open IGBlueprint.Lib.N11_1FinAff (af)
open IGBlueprint.Lib.Wid (Tall Hh)

variable {A : Scheme}

namespace Pick
variable [Tall] {Φ : Strand A} {N₀ : ℕ} {B₀ : ℝ} {N : ℕ} {B δ H : ℝ} {C : Fin 3 → Pt → Comparison 1} {T : Fin 4 → Pt → Measure Curve}
  {Rf : Kernel (Ref × Curve) Curve} {r : Rule Ref} {b : Back r} {St : Kernel (Env × Curve) Curve} {E : Set Env}
  {V : Set (Env × Curve)} {Gs : Set ((Env × Curve) × Curve)} {S : Env × Curve → Pt} {n₀ : ℕ} {F : Set (Ref × Curve)}
  {I : Env → Pt} {γ : Fin 3 → (Env × Curve) × Curve → ℝ} {G : Set ((Env × Curve) × Curve)}
  (h : Pick Φ N₀ B₀ N B δ H C T Rf r b St E V Gs S n₀ F I γ G)
include h

/-- The path after a stroke. -/
theorem fol {n : ℕ} {w : Env × Curve} (hw : w ∈ Gd r b see V G (n + 1)) :
    Ready Φ N₀ B₀ (S (lst r b see w).1) ∧ (S (lst r b see w).1).μ ≠ .idle ∧ (S (lst r b see w).1).m = (lst r b see w).1.2 ∧
      Stroke Φ (S (lst r b see w).1) (lst r b see w).2 ∧ Follow Φ (S (lst r b see w).1) (lst r b see w).2 w.2 := by
  obtain ⟨-, -, hv, hg, e, -⟩ := hw
  obtain ⟨-, -, a, b', -, c⟩ := h.set.chn.ready _ hv
  have hs := (h.stk hg).2
  refine ⟨a, b', c, hs, ?_⟩
  have := h.set.chn.follow _ hv _ hs
  rw [← e]
  exact this

/-- **The first stroke of a good path.** -/
theorem fst_spec (n : ℕ) : ∀ w : Env × Curve, w ∈ Gd r b see V G (n + 1) →
    (fst r b n w).1 = (w.1, r.ini (see w.1)) ∧ (fst r b n w).1 ∈ V ∧ fst r b n w ∈ G ∧
      (r.nx ((see w.1, r.ini (see w.1)), (fst r b n w).2)).Prefix w.2 := by
  induction n with
  | zero =>
    rintro w ⟨h1, -, h3, h4, h5, -⟩
    have e : (lst r b see w).1.2 = r.ini (see w.1) := h1
    refine ⟨Prod.ext rfl e, h3, h4, ?_⟩
    show (r.nx ((see w.1, r.ini (see w.1)), (lst r b see w).2)).Prefix w.2
    rw [← e, h5]
    exact N10_6.prefix_refl _
  | succ n ih =>
    intro w hw
    obtain ⟨a, b', c, d⟩ := ih _ hw.1
    obtain ⟨f1, f2, f3, f4, f5⟩ := h.fol hw
    exact ⟨a, b', c, StrongMarkov.prefix_trans d (f3 ▸ f5.pre f1 f2 f4)⟩

/-- The first path is a part of a good path. -/
theorem ini_pre (n : ℕ) : ∀ w : Env × Curve, w ∈ Gd r b see V G n → (r.ini (see w.1)).Prefix w.2 := by
  induction n with
  | zero => intro w hw; rw [show w.2 = r.ini (see w.1) from hw]; exact N10_6.prefix_refl _
  | succ n ih =>
    intro w hw
    obtain ⟨f1, f2, f3, f4, f5⟩ := h.fol hw
    have h1 := ih _ hw.1
    have h2 := f5.pre f1 f2 f4
    rw [f3] at h2
    exact StrongMarkov.prefix_trans h1 h2

/-! ### The laws at the states -/

omit h [Tall] in
theorem used_ne {j : Fin 3} (hj : j ≠ 0) (w : Env × Curve) : w ∈ Setup.used Φ r j := fun h => absurd h hj

omit h [Tall] in
theorem act_ne {j : Fin 3} (hj : j ≠ 0) (z : Pt) : Act j z := fun h => absurd h hj

theorem mu_first {w : Env × Curve} (hv : w ∈ V) {j : Fin 3} (hu : w ∈ Setup.used Φ r j) (t : Bool) : muOf Φ δ C r b V S I γ j t w = bef Φ δ C j t (S w) := by
  have e : raw Φ δ C r b V S I γ j t w = bef Φ δ C j t (S w) := by
    unfold raw
    by_cases hj : j = 0
    · obtain ⟨h1, h2⟩ := hu hj
      rw [ite_eq_left hj, ite_eq_left h1, h2, ite_eq_left (b.zero _)]
    · rw [ite_eq_right hj, ite_eq_left hv]
  unfold muOf
  rw [e]
  exact prb_eq (h.prob_bef (h.rdy hv) ((h.set.act_iff hv j).2 hu) t)

/-- After a stroke, for the gates which are always used. -/
theorem mu_after {n : ℕ} {w : Env × Curve} (hw : w ∈ Gd r b see V G (n + 1)) {j : Fin 3} (hj : j ≠ 0) (t : Bool) :
    muOf Φ δ C r b V S I γ j t w = aft Φ δ C S γ j t (lst r b see w) := by
  by_cases hv : w ∈ V
  · rw [h.mu_first hv (used_ne hj w) t]
    exact (h.carry hw.2.2.2.1 hv rfl hw.2.2.2.2.1.symm hj t).symm
  · have e : raw Φ δ C r b V S I γ j t w = aft Φ δ C S γ j t (lst r b see w) := by
      unfold raw
      rw [ite_eq_right hj, ite_eq_right hv, Gd.cnt hw, ite_eq_right (Nat.succ_ne_zero n)]
    unfold muOf
    rw [e]
    exact prb_eq (h.prob_aft hw.2.2.2.1 (used_ne hj _) t)

/-- After the first stroke, for the gate beside the box. -/
theorem mu_zero {n : ℕ} {w : Env × Curve} (hw : w ∈ Gd r b see V G (n + 1)) (hB : Boxed Φ.i Φ.a Φ.u) (t : Bool) :
    muOf Φ δ C r b V S I γ 0 t w = aft Φ δ C S γ 0 t (fst r b n w) := by
  obtain ⟨a, -, c, -⟩ := h.fst_spec n w hw
  have e : raw Φ δ C r b V S I γ 0 t w = aft Φ δ C S γ 0 t (fst r b n w) := by
    unfold raw
    rw [ite_eq_left rfl, ite_eq_left hB, Gd.cnt hw, ite_eq_right (Nat.succ_ne_zero n), Nat.add_sub_cancel]
  unfold muOf
  rw [e]
  exact prb_eq (h.prob_aft c (fun _ => ⟨hB, by rw [a]⟩) t)

omit h in
/-- The gate beside the box is not used without a box. -/
theorem mu_none (hB : ¬Boxed Φ.i Φ.a Φ.u) (t : Bool) (w : Env × Curve) : muOf Φ δ C r b V S I γ 0 t w = prb 0 := by
  unfold muOf raw
  rw [ite_eq_left rfl, ite_eq_right hB]

theorem mu_idle {y : Env} (hy : y ∈ E) (hF : (see y, r.ini (see y)) ∈ F) {j : Fin 3} (hj : j ≠ 0) (t : Bool) :
    muOf Φ δ C r b V S I γ j t (y, r.ini (see y)) = bef Φ δ C j t (I y) := by
  have hv : (y, r.ini (see y)) ∉ V := fun hv => h.set.chn.disj _ hF (h.set.chn.ready _ hv).2.1
  have e : raw Φ δ C r b V S I γ j t (y, r.ini (see y)) = bef Φ δ C j t (I y) := by
    unfold raw
    rw [ite_eq_right hj, ite_eq_right hv, ite_eq_left (b.zero _)]
  unfold muOf
  rw [e]
  exact prb_eq (h.prob_bef (h.idle y hy hF).1 (act_ne hj _) t)

/-- **One stroke**, in all gates. -/
theorem step {y : Env} {m σ : Curve} (hg : ∃ n, (y, m) ∈ Gd r b see V G n) (hv : (y, m) ∈ V) (hl : (see y, m) ∈ r.Lv) (hs : ((y, m), σ) ∈ G) (j : Fin 3) :
    Tilt (muOf Φ δ C r b V S I γ j false (y, m)) (muOf Φ δ C r b V S I γ j true (y, m)) (muOf Φ δ C r b V S I γ j false (y, r.nx ((see y, m), σ)))
      (muOf Φ δ C r b V S I γ j true (y, r.nx ((see y, m), σ))) (γ j ((y, m), σ)) := by
  obtain ⟨n, hn⟩ := hg
  obtain ⟨p1, p2⟩ := h.reads y m σ hs hv hl
  have el : lst r b see (y, r.nx ((see y, m), σ)) = ((y, m), σ) := by unfold lst; rw [p1]
  have hw : (y, r.nx ((see y, m), σ)) ∈ Gd r b see V G (n + 1) := by
    show (lst r b see (y, _)).1 ∈ _ ∧ (see y, (lst r b see (y, _)).1.2) ∈ _ ∧ _
    rw [el]
    exact ⟨hn, hl, hv, hs, rfl, p2⟩
  by_cases hj : j = 0
  · subst hj
    by_cases hB : Boxed Φ.i Φ.a Φ.u
    · rw [h.mu_zero hw hB, h.mu_zero hw hB]
      cases n with
      | zero =>
        have hu : (y, m) ∈ Setup.used Φ r 0 := fun _ => ⟨hB, hn⟩
        rw [h.mu_first hv hu, h.mu_first hv hu, show fst r b 0 (y, r.nx ((see y, m), σ)) = ((y, m), σ) from el]
        exact h.tilt_one hs hu
      | succ n =>
        have hu : (y, m) ∉ Setup.used Φ r 0 := fun hu => by
          have h1 := Gd.cnt hn
          rw [show ((y, m) : Env × Curve).2 = r.ini (see y) from (hu rfl).2, b.zero] at h1
          exact absurd h1.symm (Nat.succ_ne_zero n)
        have e : fst r b (n + 1) (y, r.nx ((see y, m), σ)) = fst r b n (y, m) := by
          show fst r b n (lst r b see _).1 = _
          rw [el]
        rw [h.mu_zero hn hB, h.mu_zero hn hB, e, h.zero 0 _ hu]
        obtain ⟨a, -, c, -⟩ := h.fst_spec n _ hn
        exact (h.tilt_one c fun _ => ⟨hB, by rw [a]⟩).last
    · rw [mu_none hB, mu_none hB, mu_none hB, mu_none hB, h.zero 0 _ fun hu => hB (hu rfl).1]
      exact Tilt.refl'
  · rw [h.mu_after hw hj, h.mu_after hw hj, h.mu_first hv (used_ne hj _), h.mu_first hv (used_ne hj _), el]
    exact h.tilt_one hs (used_ne hj _)

/-- A walk which only follows the flank. -/
theorem still {c : ℝ} (hc : PairAt Φ.k δ B N c) {y : Env} (hy : y ∈ E) (hF : (see y, r.ini (see y)) ∈ F) (j : Fin 3) :
    Tilt (muOf Φ δ C r b V S I γ j false (y, r.ini (see y))) (muOf Φ δ C r b V S I γ j true (y, r.ini (see y)))
      (muOf Φ δ C r b V S I γ j false (y, r.ini (see y))) (muOf Φ δ C r b V S I γ j true (y, r.ini (see y))) 0 := by
  obtain ⟨rd, hi, -⟩ := h.idle y hy hF
  by_cases hj : j = 0
  · subst hj
    have hB := (rd.idle hi).1
    rw [mu_none hB, mu_none hB]
    exact Tilt.refl'
  · rw [h.mu_idle hy hF hj, h.mu_idle hy hF hj]
    have p1 := h.prob_bef rd (act_ne hj _) false
    have p2 := h.prob_bef rd (act_ne hj _) true
    obtain ⟨K, e, hK⟩ := h.rk_bef rd (act_ne hj (I y)) false
    obtain ⟨K', e', hK'⟩ := h.rk_bef rd (act_ne hj (I y)) true
    refine Tilt.of_equiv ?_
    rw [e, e']
    exact (low_rk h.set.cap hc rd rd rfl (act_ne hj _) (act_ne hj _) hK hK').1

end Pick

end IGBlueprint.Lib.N11_4Sdm

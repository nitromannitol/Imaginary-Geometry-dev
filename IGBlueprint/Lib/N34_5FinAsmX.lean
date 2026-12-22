import IGBlueprint.Lib.N34_5FinAsmV
import IGBlueprint.Lib.N28_3RayKernel

/-!
# Node 34.5, assembly: the ray and the conclusion on the space of fields

`same_all`: the contour determines the chain (from `SameStep` at all marks). `ray_eq`: the chain determines the ray. `canon`: the
second clause of the frozen statement for the canonical sample and one target.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_5Fin

open IGBlueprint IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N32_1Fin
open IGBlueprint.Lib.N32_2Fin (Full)
open IGBlueprint.Lib.N32_3Fin (ctr)
open IGBlueprint.Lib.N30_4Fin (Recovers.trans Recovers.pair)

variable {k : ℝ} {u : ℂ} {q : ℕ → ℂ} {L R : ℕ → PlaneField → Ray} {e : PlaneField → Inward} {g : ℕ → PlaneField → ℤ} {m : ℤ}

section Det

variable {h h' : PlaneField}

/-- A mark before the target after a time. -/
theorem Ok.mark_after (o : Ok k u q L R e h) {t : ℝ} (ht : t ∈ (e h).I) : ∃ j, h ∈ act k u q j ∧ t < tm k q j h := by
  obtain ⟨_, _, _, G, _, _⟩ := o.geo.world
  rw [o.I_eq] at ht
  obtain ⟨_, ⟨_, ⟨j, rfl⟩, rfl⟩, h2⟩ := G.thru.dense.exists_between ht
  exact ⟨j, h2.2, h2.1⟩

/-- A mark before the target above a level. -/
theorem Ok.mark_above (o : Ok k u q L R e h) (s : ℝ) : ∃ j, h ∈ act k u q j ∧ s ≤ lev k q e j h := by
  have hp := o.fine.contour.2.2.1
  obtain ⟨t, ht, hts⟩ : s ∈ (e h).A '' (e h).I := by rw [hp.2.2.2.2.2.2.1]; trivial
  obtain ⟨j, hj, hj'⟩ := o.mark_after ht
  refine ⟨j, hj, ?_⟩
  rw [← hts]
  exact hp.2.2.2.2.2.1 ht (o.mem_I.2 hj) hj'.le

/-- **The contour determines the chain.** -/
theorem same_all (s2 : SameStep) (o : Ok k u q L R e h) (o' : Ok k u q L R e h') (hc : ctr k h = ctr k h') :
    (∀ s, (e h').U s = (e h).U s ∧ (e h').w s = (e h).w s ∧ (e h').v s = (e h).v s) ∧
      ∀ t ∈ (e h).I, (e h').A t = (e h).A t := by
  have ha : ∀ j, h ∈ act k u q j → h' ∈ act k u q j := fun j hj => by
    show (ctr k h').through _ < (ctr k h').through u
    rw [← hc]; exact hj
  have key : ∀ j, h ∈ act k u q j → ∃ m : ℤ, (∀ t ≤ tm k q j h, (e h').A t = (e h).A t) ∧
      ∀ s ≤ lev k q e j h, (e h').U s = (e h).U s ∧ (e h').w s = (e h).w s + m * fullTurn ∧
        (e h').v s = (e h).v s + m * fullTurn := fun j hj => by
    obtain ⟨a, m, h1, h2, h3, -⟩ := s2 k u q _ _ _ _ _ _ _ _ o.flow o.sites o.geo o'.geo o.fine o'.fine j hj (ha j hj) (by rw [hc])
    have h4 : a = 0 := by
      rw [← hc] at h2
      linarith
    subst h4
    exact ⟨m, fun t ht => by simpa using (h1 t ht).2, h3⟩
  have key' : ∀ j, h ∈ act k u q j → 0 ≤ lev k q e j h → ∀ s ≤ lev k q e j h,
      (e h').U s = (e h).U s ∧ (e h').w s = (e h).w s ∧ (e h').v s = (e h).v s := fun j hj h0 => by
    obtain ⟨m, -, h3⟩ := key j hj
    have h5 := o.fine.base
    have h6 := o'.fine.base
    rw [(h3 0 h0).2.1] at h6
    have hf : 0 < fullTurn := by unfold fullTurn; positivity
    have h7 : m = 0 := by
      have h8 : (m : ℝ) < 1 := by nlinarith [h5.1, h6.2]
      have h9 : (-1 : ℝ) < m := by nlinarith [h5.2, h6.1]
      have h8' : m < 1 := by exact_mod_cast h8
      have h9' : -1 < m := by exact_mod_cast h9
      omega
    subst h7
    simpa using h3
  refine ⟨fun s => ?_, fun t ht => ?_⟩
  · obtain ⟨j, hj, h1⟩ := o.mark_above (max s 0)
    exact key' j hj ((le_max_right _ _).trans h1) s ((le_max_left _ _).trans h1)
  · obtain ⟨j, hj, h1⟩ := o.mark_after ht
    obtain ⟨_, h2, -⟩ := key j hj
    exact h2 t h1.le

/-- Each level has a time of increase. -/
theorem exists_inc {e : Inward} (he : e.physical) (s : ℝ) : ∃ t, e.increasingAt t ∧ e.A t = s := by
  obtain ⟨h1, h2, -, -, h5, h6, h7, -⟩ := he
  obtain ⟨t', ht', hs'⟩ : s + 1 ∈ e.A '' e.I := by rw [h7]; trivial
  obtain ⟨t₁, ht₁, hs₁⟩ : s ∈ e.A '' e.I := by rw [h7]; trivial
  set S := {t ∈ e.I | e.A t = s} with hS
  have hb : ∀ t ∈ S, t ≤ t' := fun t ht => le_of_not_gt fun h => by
    have := h6 ht' ht.1 h.le
    rw [ht.2, hs'] at this
    linarith
  have hBd : BddAbove S := ⟨t', hb⟩
  have hne : S.Nonempty := ⟨t₁, ht₁, hs₁⟩
  have hI : sSup S ∈ e.I := h2 t' ht' (csSup_le hne hb)
  have hA : e.A (sSup S) = s := by
    have hcl := csSup_mem_closure hne hBd
    have hc : ContinuousWithinAt e.A S (sSup S) := (h5 _ hI).mono fun _ h => h.1
    have := hc.mem_closure_image hcl
    have h8 : closure (e.A '' S) ⊆ {s} := closure_minimal (by rintro _ ⟨t, ht, rfl⟩; exact ht.2) isClosed_singleton
    exact h8 this
  refine ⟨_, ⟨hI, ?_⟩, hA⟩
  rintro ⟨a, ha, b, hb', hab, hbb, he⟩
  have h8 := h6 ha hI hab.le
  have h9 := h6 hI hb' hbb.le
  have h10 : b ∈ S := ⟨hb', by linarith⟩
  exact absurd (le_csSup hBd h10) (not_le.2 hbb)

/-- **The chain determines the ray.** -/
theorem ray_eq {e e' : Inward} (he : e.physical) (hw : ∀ s, e'.w s = e.w s ∧ e'.v s = e.v s) (hI : e'.I = e.I)
    (hη : ∀ t ∈ e.I, e'.η t = e.η t) (hA : ∀ t ∈ e.I, e'.A t = e.A t) {x x' : PlaneRay} (h : e.projects x) (h' : e'.projects x') :
    x = x' := by
  obtain ⟨⟨h1, ⟨i, h2⟩, -⟩, h3⟩ := h
  obtain ⟨⟨h1', ⟨i', h2'⟩, -⟩, h3'⟩ := h'
  have h0 : x.U 0 = x'.U 0 := by
    unfold PlaneRay.normalized at h1 h1'
    rw [h1, h1']
    unfold fracTurn
    congr 1
    rw [(h2 0).1, (h2' 0).1, (hw 0).1]
    have hc : ∀ (a : ℝ) (n : ℤ), cis (a + n * fullTurn) = cis a := fun a n => by
      unfold cis fullTurn
      have : ((a + n * (2 * π) : ℝ) : ℂ) * Complex.I = a * Complex.I + n * (2 * π * Complex.I) := by push_cast; ring
      rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hc, hc]
  have hii : (i : ℝ) * fullTurn = i' * fullTurn := by
    rw [(h2 0).1, (h2' 0).1, (hw 0).1] at h0
    linarith
  have eU : x.U = x'.U := funext fun s => by rw [(h2 s).1, (h2' s).1, (hw s).1, hii]
  have eX : x.X = x'.X := funext fun s => by rw [(h2 s).2, (h2' s).2, (hw s).1, (hw s).2]
  have eη : x.η = x'.η := funext fun s => by
    obtain ⟨t, ht, rfl⟩ := exists_inc he s
    have ht' : e'.increasingAt t := by
      refine ⟨hI ▸ ht.1, ?_⟩
      rintro ⟨a, ha, b, hb, hab, hbb, he'⟩
      rw [hI] at ha hb
      rw [hA a ha, hA b hb] at he'
      exact ht.2 ⟨a, ha, b, hb, hab, hbb, he'⟩
    have h4 := h3 t ht
    have h5 := h3' t ht'
    rw [hη t ht.1, hA t ht.1] at h5
    exact OnePoint.coe_injective (h4.symm.trans h5)
  cases x; cases x'
  simp only at eU eX eη
  subst eU eX eη
  rfl

end Det

end IGBlueprint.Lib.N34_5Fin

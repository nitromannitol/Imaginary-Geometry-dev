import IGBlueprint.Lib.N27_1FinRdB
import IGBlueprint.Lib.N42_1FinNull

/-!
# Node 27.1: projections of Borel sets over almost standard laws

`proj_null`: the projection of a Borel set along a standard Borel space is measurable for the
completion of every finite law which is almost standard. `forall_null`: the dual statement.
`Fam`: a family of passages with jointly Borel readings.
-/

set_option autoImplicit false
noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped Real

namespace IGBlueprint.Lib.N27_1Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin
open IGBlueprint.Lib.N25_6Fin (Alive posAt)
open IGBlueprint.Lib.N22_1Fin (StdAe)

section Lusin

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace Y] {Q : Measure X}
  [IsFiniteMeasure Q]

theorem proj_null (hQ : StdAe Q) {R : Set (X × Y)} (hR : MeasurableSet R) :
    NullMeasurableSet {x | ∃ y, (x, y) ∈ R} Q := by
  obtain ⟨S, _, _, c, d, hc, hd, he⟩ := hQ
  letI := upgradeStandardBorel S
  let A : Set S := Prod.fst '' {p : S × Y | (d p.1, p.2) ∈ R}
  have hA : AnalyticSet A :=
    (((hd.comp measurable_fst).prodMk measurable_snd) hR).analyticSet_image measurable_fst
  have h1 : NullMeasurableSet A (Q.map c) :=
    QuantumZipper.Thm18Asm.G4Core.analyticSet_nullMeasurableSet hA (Q.map c)
  refine (h1.preimage ⟨hc, Measure.AbsolutelyContinuous.rfl⟩).congr ?_
  filter_upwards [he] with x hx
  refine propext ⟨?_, ?_⟩
  · rintro ⟨⟨s, y⟩, h2, h3⟩
    have h3 : s = c x := h3
    have h2 : (d s, y) ∈ R := h2
    rw [h3, hx] at h2
    exact ⟨y, h2⟩
  · rintro ⟨y, hy⟩
    exact ⟨(c x, y), by show (d (c x), y) ∈ R; rwa [hx], rfl⟩

theorem forall_null (hQ : StdAe Q) {R : Set (X × Y)} (hR : MeasurableSet R) :
    NullMeasurableSet {x | ∀ y, (x, y) ∈ R} Q := by
  have h := (proj_null hQ hR.compl).compl
  convert h using 1
  ext x
  simp

end Lusin

/-- A family of passages with jointly Borel live times, positions and secant arguments. -/
structure Fam {X : Type} [MeasurableSpace X] (S : Set X) (a : X → Passage) (L : Set (X × ℝ))
    (p : X × ℝ → ℂ) (A : X × ℝ × ℝ → ℝ) : Prop where
  mL : MeasurableSet L
  mp : Measurable p
  mA : Measurable A
  eL : ∀ x ∈ S, ∀ t, (x, t) ∈ L ↔ t ∈ (a x).I
  ep : ∀ x ∈ S, ∀ t ∈ (a x).I, p (x, t) = (a x).pos t
  eA : ∀ x ∈ S, ∀ t ∈ (a x).I, ∀ s < t, A (x, s, t) = (a x).arg s t

theorem Fam.comp {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {S : Set X} {a : X → Passage}
    {L : Set (X × ℝ)} {p : X × ℝ → ℂ} {A : X × ℝ × ℝ → ℝ} (h : Fam S a L p A) {f : Y → X}
    (hf : Measurable f) : Fam (f ⁻¹' S) (a ∘ f) ((Prod.map f id) ⁻¹' L) (fun y => p (f y.1, y.2))
      (fun y => A (f y.1, y.2)) where
  mL := (hf.prodMap measurable_id) h.mL
  mp := h.mp.comp ((hf.comp measurable_fst).prodMk measurable_snd)
  mA := h.mA.comp ((hf.comp measurable_fst).prodMk measurable_snd)
  eL := fun y hy t => h.eL (f y) hy t
  ep := fun y hy t ht => h.ep (f y) hy t ht
  eA := fun y hy t ht s hst => h.eA (f y) hy t ht s hst

theorem measurable_expTurn : Measurable fun p : ℂ × ℂ => expTurn p.1 p.2 := by
  unfold expTurn
  refine (Complex.measurable_im.comp measurable_fst).add (Measurable.ite
    (measurableSet_eq_fun measurable_fst measurable_snd) measurable_const ?_)
  exact Complex.measurable_arg.comp ((((Complex.measurable_exp.comp
    (measurable_snd.sub measurable_fst)).sub_const 1)).div (measurable_snd.sub measurable_fst))

/-- **The passages of a maximal ray are jointly Borel.** -/
theorem exists_fam (U : Window) (z : ℂ) (k θ : ℝ) :
    ∃ L p A, Fam {γ | Nice (around U z) γ} (fun γ => Passage.ray U z γ k θ) L p A := by
  obtain ⟨L, P, A, h⟩ := exists_read (around U z)
  have hd : ∀ γ, deck 0 ∘ Ray.logPath (around U z) γ = Ray.logPath (around U z) γ := fun γ =>
    funext fun t => by simp [deck]
  refine ⟨L, fun x => Complex.exp (P x) + z,
    fun x => A x + expTurn (P (x.1, x.2.1)) (P (x.1, x.2.2)), h.mL,
    (Complex.measurable_exp.comp h.mP).add_const _, h.mA.add (measurable_expTurn.comp
      ((h.mP.comp (measurable_fst.prodMk measurable_snd.fst)).prodMk
        (h.mP.comp (measurable_fst.prodMk measurable_snd.snd)))), h.eL, ?_, ?_⟩
  · intro γ hγ t ht
    show Complex.exp (P (γ, t)) + z = Complex.exp ((deck 0 ∘ Ray.logPath (around U z) γ) t) + z
    rw [hd, h.eP γ hγ t ht]
  · intro γ hγ t ht s hst
    show A (γ, s, t) + expTurn (P (γ, s)) (P (γ, t)) =
      logSecants (Alive (around U z) γ) (deck 0 ∘ Ray.logPath (around U z) γ) s t +
        expTurn ((deck 0 ∘ Ray.logPath (around U z) γ) s) ((deck 0 ∘ Ray.logPath (around U z) γ) t)
    rw [hd, h.eP γ hγ t ht, h.eP γ hγ s (low_alive ht hst.le), h.eA γ hγ t ht s hst]

/-- Eventually along the end of an open initial interval. -/
theorem late_iff {I : Set ℝ} (ho : IsOpen I) (hl : ∀ t ∈ I, Iic t ⊆ I) (hne : I.Nonempty) {q : ℝ → Prop} :
    (∀ᶠ t in late I, q t) ↔ ∃ c : ℚ, (c : ℝ) ∈ I ∧ ∀ t ∈ I, (c : ℝ) < t → q t := by
  constructor
  · intro h
    have hb : (late I).HasBasis (fun s => s ∈ I) fun s => I ∩ Ioi s := by
      refine Filter.hasBasis_biInf_principal ?_ hne
      intro x hx y hy
      exact ⟨max x y, by rcases max_choice x y with h | h <;> simp [h, hx, hy],
        fun t ht => ⟨ht.1, lt_of_le_of_lt (le_max_left x y) ht.2⟩,
        fun t ht => ⟨ht.1, lt_of_le_of_lt (le_max_right x y) ht.2⟩⟩
    obtain ⟨s, hs, h1⟩ := hb.eventually_iff.1 h
    obtain ⟨u, hu, h2⟩ := exists_Ico_subset_of_mem_nhds (ho.mem_nhds hs) ⟨s + 1, by linarith⟩
    obtain ⟨c, hc1, hc2⟩ := exists_rat_btwn hu
    exact ⟨c, h2 ⟨hc1.le, hc2⟩, fun t ht hct => h1 ⟨ht, hc1.trans hct⟩⟩
  · rintro ⟨c, hc, h⟩
    exact mem_of_superset (N25_6Fin.late_mem hc) fun t ht => h t ht.1 ht.2

end IGBlueprint.Lib.N27_1Fin

import IGBlueprint.Lib.N34_5FinEdgBase
import IGBlueprint.Lib.N34_5FinDskLns

/-!
# Node 34.5, step `ReadStep`: reading a path from the past

`recovers_fun`: a path of a random variable, measurable in the sample and the time together, which is determined by another variable
outside a null set, is read from it, at all times at once. `Gset`: the good fields at a mark. `same_at`: two good fields with the same past at a mark.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_5Fin.Rea

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N32_1Fin
open IGBlueprint.Lib.N32_2Fin (Full)
open IGBlueprint.Lib.N32_3Fin (ctr)
open IGBlueprint.Lib.N22_1Fin (StdAe)
open IGBlueprint.Lib.N34_5FinPrj

section Joint

variable {Ω C T Y S : Type} [MeasurableSpace Ω] [MeasurableSpace C] [StandardBorelSpace C] [MeasurableSpace T] [StandardBorelSpace T]
  [MeasurableSpace Y] [MeasurableSpace S] [StandardBorelSpace S] {P : Measure Ω}

/-- **Reading a path at all times at once.** -/
theorem recovers_fun [Nonempty Y] {a : Y → S} {b : S → Y} (ha : Measurable a) (hb : Measurable b) (hba : ∀ y, b (a y) = y)
    (hP : StdAe P) {F : Ω → C} (hF : AEMeasurable F P) {G : Ω → T → Y} {G' : Ω × T → Y} (hG : Measurable G')
    (hGe : ∀ᵐ x ∂P, ∀ t, G x t = G' (x, t)) {D : Set Ω} (hD : ∀ᵐ x ∂P, x ∈ D)
    (h : ∀ x ∈ D, ∀ y ∈ D, F x = F y → ∀ t, G x t = G y t) : Recovers P F G := by
  have hSn : Nonempty S := ⟨a (Classical.arbitrary Y)⟩
  obtain ⟨S', _, _, c, d, hc, hd, hdc⟩ := hP
  set N : Set Ω := toMeasurable P {x | ¬ (x ∈ D ∧ F x = hF.mk F x ∧ (∀ t, G x t = G' (x, t)) ∧ d (c x) = x)} with hN
  have hN0 : P N = 0 := by
    rw [hN, measure_toMeasurable]
    exact ae_iff.1 (hD.and (hF.ae_eq_mk.and (hGe.and hdc)))
  have hN1 : ∀ x ∉ N, x ∈ D ∧ F x = hF.mk F x ∧ (∀ t, G x t = G' (x, t)) ∧ d (c x) = x := fun x hx => by
    by_contra h1; exact hx (subset_toMeasurable _ _ h1)
  have hE : MeasurableSet {p : S' × T | d p.1 ∉ N} := (hd.comp measurable_fst) (measurableSet_toMeasurable _ _).compl
  let ψ : C × T → S := fun z => if h : ∃ x, x ∉ N ∧ hF.mk F x = z.1 then a (G' (h.choose, z.2)) else hSn.some
  have m1 : Measurable fun p : S' × T => (hF.mk F (d p.1), p.2) := (hF.measurable_mk.comp (hd.comp measurable_fst)).prodMk measurable_snd
  have m2 : Measurable fun p : S' × T => a (G' (d p.1, p.2)) := ha.comp (hG.comp ((hd.comp measurable_fst).prodMk measurable_snd))
  obtain ⟨g, hg, hge⟩ := AeFactor.exists_factor m1 m2 hE (ψ := ψ) (by
      rintro ⟨s, t⟩ hs
      have h2 : ∃ x, x ∉ N ∧ hF.mk F x = hF.mk F (d s) := ⟨d s, hs, rfl⟩
      show _ = dite _ _ _
      rw [dite_eq_left h2]
      obtain ⟨h3, h4⟩ := h2.choose_spec
      have k1 := hN1 _ hs
      have k2 := hN1 _ h3
      have h5 := h _ k1.1 _ k2.1 (k1.2.1.trans (h4.symm.trans k2.2.1.symm)) t
      exact congrArg a ((k1.2.2.1 t).symm.trans (h5.trans (k2.2.2.1 t))))
  refine ⟨hF, fun z t => b (g (z, t)), measurable_pi_iff.2 fun t => hb.comp (hg.comp (measurable_id.prodMk measurable_const)), ?_⟩
  have h6 : ∀ᵐ x ∂P, x ∉ N := measure_eq_zero_iff_ae_notMem.1 hN0
  filter_upwards [h6] with x hx
  obtain ⟨-, k2, k3, k4⟩ := hN1 x hx
  funext t
  have h7 : a (G' (d (c x), t)) = g (hF.mk F (d (c x)), t) := hge (c x, t) (show d (c x) ∉ N by rwa [k4])
  rw [k4] at h7
  show b (g (F x, t)) = _
  rw [k2, ← h7, hba, k3]

omit [StandardBorelSpace C] [MeasurableSpace T] [StandardBorelSpace T] [StandardBorelSpace S] in
theorem rec_comp {X : Type} [MeasurableSpace X] {F : Ω → C} {G : Ω → X} {f : X → Y} (h : Recovers P F G) (hf : Measurable f) :
    Recovers P F fun x => f (G x) := by
  obtain ⟨h1, a, ha, he⟩ := h
  exact ⟨h1, fun x => f (a x), hf.comp ha, he.mono fun x h => congrArg f h⟩

end Joint

section Same

variable {k : ℝ} {u : ℂ} {q : ℕ → ℂ} {L R : ℕ → PlaneField → Ray} {e : PlaneField → Inward} {g : ℕ → PlaneField → ℤ}

/-- **The turn is unique.** -/
theorem turn_uniq {l : Lens} {z : ℂ} {v v' : ℝ} {i i' : ℤ} (hv : l.valid) (hi : InjOn l.project H) (h : TurnOf l z u v i)
    (h' : TurnOf l z u v' i') : v + i * fullTurn = v' + i' * fullTurn := by
  obtain ⟨ζ, hζ, h1, h2⟩ := h
  obtain ⟨ζ', hζ', h1', h2'⟩ := h'
  rw [chartAt_pt hv z hζ] at h1
  rw [chartAt_pt hv z hζ'] at h1'
  have h3 := hi hζ hζ' (add_right_cancel (OnePoint.coe_injective (h1.trans h1'.symm)))
  rw [h2, h2', h3]

/-- The good fields at a mark. -/
structure Good (k : ℝ) (u : ℂ) (q : ℕ → ℂ) (L R : ℕ → PlaneField → Ray) (e : PlaneField → Inward) (g : ℕ → PlaneField → ℤ) (j : ℕ)
    (h : PlaneField) : Prop where
  act : h ∈ act k u q j
  geo : Geo k q (L · h) (R · h) (ctr k h)
  fine : Fine k u q (L · h) (R · h) (ctr k h) (e h)
  turn : ∀ i, h ∈ N34_5Fin.act k u q i → TurnOf (len k u q L R i h) (q i) u ((e h).v (lev k q e i h)) (g i h)

theorem good_ae (S : Setup k u q L R e g) (j : ℕ) : ∀ᵐ h ∂lawAt k u q j, Good k u q L R e g j h := by
  filter_upwards [mem_act_ae S.toBase j, (law_ac j).ae_le S.geo, (law_ac j).ae_le S.fine, (law_ac j).ae_le S.turn] with h h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

/-- An earlier mark is before the target. -/
theorem Good.early {j i : ℕ} {h : PlaneField} (H : Good k u q L R e g j h) (hi : tm k q i h ≤ tm k q j h) : h ∈ N34_5Fin.act k u q i :=
  lt_of_le_of_lt hi H.act

/-- What two good fields with the same past at the mark `j` have in common. -/
structure Twin (k : ℝ) (u : ℂ) (q : ℕ → ℂ) (L R : ℕ → PlaneField → Ray) (e : PlaneField → Inward) (g : ℕ → PlaneField → ℤ) (j : ℕ)
    (h h' : PlaneField) (a : ℝ) (m : ℤ) : Prop where
  path : ∀ t ≤ tm k q j h, (ctr k h').η (t + a) = (ctr k h).η t ∧ (e h').A (t + a) = (e h).A t
  time : tm k q j h' = tm k q j h + a
  chain : ∀ s ≤ lev k q e j h, (e h').U s = (e h).U s ∧ (e h').w s = (e h).w s + m * fullTurn ∧ (e h').v s = (e h).v s + m * fullTurn
  marks : ∀ i, tm k q i h ≤ tm k q j h → tm k q i h' = tm k q i h + a ∧ wal L R i h' = wal L R i h ∧ pst k q i h' = pst k q i h ∧
    g i h = g i h' + m

theorem Twin.lev {j : ℕ} {h h' : PlaneField} {a : ℝ} {m : ℤ} (T : Twin k u q L R e g j h h' a m) : lev k q e j h' = lev k q e j h := by
  show (e h').A (tm k q j h') = _
  rw [T.time]; exact (T.path _ le_rfl).2

theorem same_at (hs : SameStep) (S : Setup k u q L R e g) {j : ℕ} {h h' : PlaneField} (H : Good k u q L R e g j h) (H' : Good k u q L R e g j h')
    (he : pst k q j h = pst k q j h') : ∃ a m, Twin k u q L R e g j h h' a m := by
  obtain ⟨a, m, h1, h2, h3, h4⟩ := hs k u q _ _ _ _ _ _ _ _ S.flow S.sites H.geo H'.geo H.fine H'.fine j H.act H'.act he
  refine ⟨a, m, h1, h2, h3, fun i hi => ?_⟩
  obtain ⟨k1, k2, k3⟩ := h4 i hi
  refine ⟨k1, k2, k3, ?_⟩
  have a1 := H.early hi
  have a2 : h' ∈ act k u q i := H'.early (by
    show (ctr k h').through (q i) ≤ (ctr k h').through (q j)
    rw [k1, h2]; exact add_le_add_left (show (ctr k h).through (q i) ≤ (ctr k h).through (q j) from hi) a)
  have hl : len k u q L R i h' = len k u q L R i h := by
    show diskAt k (wal L R i h') _ _ = diskAt k (wal L R i h) _ _
    rw [show wal L R i h' = wal L R i h from k2]
  have t1 := H.turn i a1
  have t2 := H'.turn i a2
  rw [hl] at t2
  have hle : lev k q e i h ≤ lev k q e j h := by
    have hI : ∀ {t}, t < (ctr k h).through u → t ∈ (e h).I := fun ht => by rw [H.fine.contour.1]; exact ht
    exact H.fine.contour.2.2.1.2.2.2.2.2.1 (hI a1) (hI H.act) hi
  have hv : (e h').v (lev k q e i h') = (e h).v (lev k q e i h) + m * fullTurn := by
    have h5 : lev k q e i h' = lev k q e i h := by
      show (e h').A ((ctr k h').through (q i)) = _
      rw [k1]; exact (h1 _ hi).2
    rw [h5]; exact (h3 _ hle).2.2
  rw [hv] at t2
  obtain ⟨ζ, hζ, h8, h9⟩ := t1
  have hv1 := (H.fine.ident i a1).1.1.1
  have hinj := (N34_5FinDsk.det_facts hv1 (H.fine.contour.2.2.2.2.2.1 _) (H.fine.ident i a1).2.2 hζ h8 rfl).1
  have h6 := turn_uniq hv1 hinj ⟨ζ, hζ, h8, h9⟩ t2
  have h7 : ((g i h : ℤ) : ℝ) * fullTurn = ((g i h' + m : ℤ) : ℝ) * fullTurn := by push_cast; linarith
  exact_mod_cast mul_right_cancel₀ turn_pos.ne' h7

end Same

end IGBlueprint.Lib.N34_5Fin.Rea

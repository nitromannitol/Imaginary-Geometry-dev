import IGBlueprint.Lib.N79_1Standard
import MoT.S05M5C
import MoT.S13R1B
import MoT.S13GA
import MoT.Sk13Def

/-!
# 13.G, part B: a key for regular chains of beads

The normal form `nn` and the area `ar` of `S13R1` depend only on the bead. With them the record `recd` of `S05M5` is a Borel map on chains of beads, with
values in a standard Borel space, and it is injective on the chains with positive areas, finite initial areas and different labels. So the law of the chain
of beads of a random regular chain is `Keyed`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter IGBlueprint
open scoped ENNReal

namespace MoT.S13G

open MoT.Anc MoT.Sk13 S05M5

variable {γ : ℝ}

/-- The area of a bead. -/
def beadArea (γ : ℝ) : Bead γ → ℝ≥0∞ := Quot.lift (fun p : Dec hWin 0 => S13R1.ar γ p.1) (by
  rintro p _ ⟨a, ha, rfl⟩; exact (S13R1.ar_dl p.1 ha).symm)

/-- The field of a bead in its normal chart. -/
def beadField (γ : ℝ) : Bead γ → HField := Quot.lift (fun p : Dec hWin 0 => S13R1.nn γ p.1) (by
  rintro p _ ⟨a, ha, rfl⟩; exact (S13R1.nn_dl p.1 ha).symm)

theorem measurable_beadArea : Measurable (beadArea γ) := fun _ hs => ((S13R1.measurable_ar γ).comp measurable_fst) hs
theorem measurable_beadField : Measurable (beadField γ) := fun _ hs => ((S13R1.measurable_nn γ).comp measurable_fst) hs

theorem beadField_inj {b c : Bead γ} (hb : 0 < beadArea γ b) (hc : 0 < beadArea γ c) (h : beadField γ b = beadField γ c) : b = c := by
  induction b using Quot.ind with
  | _ p =>
  induction c using Quot.ind with
  | _ q =>
    have h1 : 0 < S13R1.sc γ p.1 := S13R1.sc_of_ar hb
    have h2 : 0 < S13R1.sc γ q.1 := S13R1.sc_of_ar hc
    have h3 : S13R1.nn γ p.1 = S13R1.nn γ q.1 := h
    unfold S13R1.nn at h3
    rw [ite_eq_left h1, ite_eq_left h2] at h3
    have h4 := congrArg (S13R1.dl γ (S13R1.sc γ q.1)⁻¹) h3
    rw [S13R1.dl_dl (inv_pos.2 h2) h1, S13R1.dl_dl (inv_pos.2 h2) h2, mul_inv_cancel₀ h2.ne', S13R1.dl_one] at h4
    exact Quot.sound ⟨_, mul_pos h1 (inv_pos.2 h2), Prod.ext h4.symm (funext fun i => i.elim0)⟩

/-- Two tidy collections with the same record are the same chain. -/
theorem same_of_recd {X Z : Type} {L : X → ℝ≥0∞} {N : X → Z} {r s : RawChain X} (hr : Tidy L r) (hs : Tidy L s)
    (hN : ∀ i j, N (ob r i) = N (ob s j) → ob r i = ob s j) (h : recd L N r = recd L N s) : SameChain r s := by
  have h1 := exists_recd_iso (N := N) hr
  have h2 := exists_recd_iso (N := N) hs
  rw [h] at h1
  generalize recd L N s = t at h1 h2
  obtain ⟨e, he⟩ := h1
  obtain ⟨f, hf⟩ := h2
  have hk : ∀ i, f (f.symm (e i)) = e i := fun i => f.apply_symm_apply _
  refine sameChain_of_iso (e.trans f.symm) (fun i => hN _ _ ?_) fun i j => ?_
  · rw [← (he i).1, Equiv.trans_apply, ← (hf _).1, hk]
  · rw [← pre_lt_iff hr, ← pre_lt_iff hs, ← ENNReal.toReal_lt_toReal (hr.fin i).ne (hr.fin j).ne,
      ← ENNReal.toReal_lt_toReal (hs.fin _).ne (hs.fin _).ne, ← (he i).2.1, ← (he j).2.1, ← (hf _).2.1, ← (hf _).2.1,
      Equiv.trans_apply, Equiv.trans_apply, hk, hk]

/-- The key of a chain of beads. -/
def key (γ : ℝ) : Chain (Bead γ) → RawChain HField := Quotient.lift (recd (beadArea γ) (beadField γ)) fun _ _ h => recd_congr h

theorem measurable_key : Measurable (key γ) := fun _ hs => measurable_recd measurable_beadArea measurable_beadField hs

/-- The chains on which the key is injective. -/
def Clear (γ : ℝ) : Set (Chain (Bead γ)) :=
  {c | Quotient.lift (fun r : RawChain (Bead γ) => Tidy (beadArea γ) r) (fun r s h => propext (by
    obtain ⟨e, h1, h2⟩ := exists_iso h
    obtain ⟨e', h1', h2'⟩ := exists_iso (SameChain.symm h)
    exact ⟨tidy_iso e (fun j => by rw [h1]) h2, tidy_iso e' (fun j => by rw [h1']) h2'⟩)) c}

theorem measurableSet_clear : MeasurableSet (Clear γ) := by
  have h := measurableSet_tidy (X := Bead γ) measurable_beadArea MeasurableSet.univ
  show MeasurableSet {r : RawChain (Bead γ) | Tidy (beadArea γ) r}
  convert h using 2
  simp

theorem key_inj : InjOn (key γ) (Clear γ) := by
  intro b hb c hc h
  induction b using Quotient.ind with
  | _ r =>
  induction c using Quotient.ind with
  | _ s =>
    have hr : Tidy (beadArea γ) r := hb
    have hs : Tidy (beadArea γ) s := hc
    exact Quotient.sound (same_of_recd hr hs (fun i j => beadField_inj (hr.pos i) (hs.pos j)) h)

theorem clear_of_reg {r : RawChain HField} (h : RegChain γ r) : plainBeads γ r ∈ Clear γ := by
  show Tidy (beadArea γ) (r.map (Bead.of γ))
  have h0 : ∀ j : Occ r, qArea γ (ob r j) univ = beadArea γ (Bead.of γ (ob r j)) ∧ 0 < qArea γ (ob r j) univ := fun j =>
    have H := h.area j _ _ (eq_some r j)
    ⟨(S13R1.ar_eq H.1 H.2).symm, S13R1.area_pos H.1⟩
  refine tidy_map (L := fun g => qArea γ g univ) (Bead.of γ) r (fun j => (h0 j).1) ⟨fun j => (h0 j).2, fun j => ?_, fun i j hij => ?_⟩
  · have := h.prefix_area j j.2
    convert this using 1
    unfold pre
    refine tsum_congr fun k => ?_
    by_cases hk : (r k).isSome
    · rw [len_occ _ r ⟨k, hk⟩, ← fieldAt_occ r ⟨k, hk⟩]
    · rw [ite_eq_right fun h => hk h.1, ite_eq_right fun h => hk h.1]
  · exact Subtype.ext (h.labels i j i.2 j.2 hij)

/-- **The law of a random regular chain is keyed.** -/
theorem keyed_of_reg {ρ : Measure (RawChain HField)} {μ : Measure (Chain (Bead γ))} (h : HasLawOn ρ (plainBeads γ) μ)
    (hr : ∀ᵐ r ∂ρ, RegChain γ r) : Keyed μ := by
  have : StandardBorelSpace (Option (ℝ × HField)) := Lib.N79_1Std.option_standard
  refine ⟨RawChain HField, inferInstance, inferInstance, key γ, Clear γ, measurable_key, measurableSet_clear, ?_, key_inj⟩
  rw [← h.2]
  exact (ae_map_iff h.1 measurableSet_clear).2 (hr.mono fun r h => clear_of_reg h)

end MoT.S13G

import IGBlueprint.Lib.N69_2FinMea
import IGBlueprint.Lib.N69_2FinRdm
import IGBlueprint.Lib.N69_2FinSht
import IGBlueprint.Lib.N62_5Fin

/-!
# Node 69.2: the own banks of a copy

**`ownStep`**: almost surely, at a genuine first landing, for each copy the two extreme walks of its outward field and its chord satisfy the conditions of
node 47.2. **`chordStep : ChordStep`** follows.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N69_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (TriAt tipPlan)
open IGBlueprint.Lib.N62_5Fin (known_ae lawStep seamStep exists_id const_ae law_ae)

variable {K : ℝ} {w : Word} {u : ℂ}

/-- The event of a regular landing. -/
def Reg (K : ℝ) (w : Word) (u : ℂ) : Set HField := {g | (low K w u g).regularHit}

/-- The data of a copy, for each number of the copy. -/
def cpyN (a : Arrival) (i : ℕ) : ℕ := min i a.index.natAbs

/-- **The copies as random boundary data.** -/
theorem low_rdm (hK : narrow K) (hu : u ∈ H) (i : ℕ) :
    NullMeasurableSet (Reg K w u) (w.field K) ∧ (∀ᵐ g ∂(w.field K).restrict (Reg K w u), N62_5Fin.Known (low K w u g)) ∧
    ∃ κ, Rdm ((w.field K).restrict (Reg K w u)) (dual K) (Arrival.record ∘ low K w u) κ
      (fun g => stp (low K w u g) (cpyN (low K w u g) i)) fun g => ofV (low K w u g) (cpyN (low K w u g) i) := by
  have hk : flowing (dual K) := N56_9Fin.flowing_dual hK.1
  have hk2 : dual K ≠ 2 := by
    have h1 : 2 < 16 / K := by rw [lt_div_iff₀ (by linarith [hK.1])]; linarith [hK.2]
    exact h1.ne'
  have hb : (w.outerSteps K).valid := N47_2Fin.outerSteps_valid K w
  have hz := N62_7Fin.seed_mem hu
  have hlaw := N56_9Fin.out_law K w
  have hm : Measurable (centeredOut (dual K)) := N56_9Fin.meas_out _
  have hprob : IsProbabilityMeasure (w.field K) := N7_1F.isProb_word K w
  have hkn := known_ae N62_1Fin.statement seamStep (θ := Side.right.θ+π-π) hK hb hz
  obtain ⟨hN, hG0⟩ := lawStep (dual K) (Side.right.θ+π-π) (w.outerSteps K) (-u⁻¹) hk hk2 hb hz hkn
  set A := low K w u with hA
  set P := (w.field K).restrict (Reg K w u) with hP
  rw [← hlaw] at hN hG0 hkn
  have hPm := N62_5Fin.map_restrict_null hm hN
  have hGu : Given P (Arrival.record ∘ A) (fun g => (A g).unzipped) fun r => (N62_5Fin.slitC (dual K) (Side.right.θ+π-π) (w.outerSteps K) r).law :=
    N73_1Fin.given_pull hm.aemeasurable (hPm ▸ hG0)
  have hNA : NullMeasurableSet (Reg K w u) (w.field K) := hN.preimage ⟨hm, Measure.AbsolutelyContinuous.rfl⟩
  have hrm : AEMeasurable (Arrival.record ∘ A) P := hGu.1
  have hkA : ∀ᵐ g ∂P, N62_5Fin.Known (A g) := by
    refine (ae_restrict_iff'₀ hNA).2 ?_
    filter_upwards [ae_of_ae_map hm.aemeasurable hkn] with g h hg using h hg
  obtain ⟨κ, hG⟩ := exists_id hrm
  have hcon := const_ae hG
  have hlu := law_ae hG hGu
  have hS : ∀ᵐ g ∂P, N62_7Fin.Slit (A g).stem (A g).z (A g).x (A g).port (A g).seam := hkA.mono fun g h => h.slit
  obtain ⟨m1, m2⟩ := copy_meas (P := P) (k := dual K) (θ := Side.right.θ+π-π) (z := -u⁻¹) (h := centeredOut (dual K)) hb hrm hGu.2.1 hS
    (fun m => min i m.natAbs) (dual K)
  have hsame : ∀ g g', (Arrival.record ∘ A) g' = (Arrival.record ∘ A) g → SameRecord.sameSetting (A g') (A g) := fun g g' h => ⟨rfl, rfl, rfl, h⟩
  have hc : ∀ g g', (Arrival.record ∘ A) g' = (Arrival.record ∘ A) g → cpyN (A g') i = cpyN (A g) i := fun g g' h => by
    unfold cpyN; rw [SameRecord.index_eq (hsame g g' h)]
  refine ⟨hNA, hkA, κ, hG, hS.mono fun g h => stp_valid h hb (gap_ne h.mid), m1, m2, ?_, ?_⟩
  · filter_upwards [hcon] with g a1
    filter_upwards [a1] with g' b1
    show stp (A g') (cpyN (A g') i) = stp (A g) (cpyN (A g) i)
    rw [hc g g' b1, stp_same (hsame g g' b1)]
  · filter_upwards [hcon, hlu, hS] with g a1 a2 a3
    have h1 := cop_law (i := cpyN (A g) i) a3 hb (gap_ne a3.mid)
    have h2 : HasLawOn (κ ((Arrival.record ∘ A) g)) (fun g' => ofU (A g) (cpyN (A g) i) (A g').unzipped) (stp (A g) (cpyN (A g) i)).law := by
      have h3 : (κ ((Arrival.record ∘ A) g)).map (fun g' => (A g').unzipped) = (A g).slitData.law := a2.2
      rw [← h3] at h1
      exact ⟨h1.1.comp_aemeasurable a2.1, (AEMeasurable.map_map_of_aemeasurable h1.1 a2.1).symm.trans h1.2⟩
    have h4 : (fun g' => ofV (A g') (cpyN (A g') i)) =ᵐ[κ ((Arrival.record ∘ A) g)] fun g' => ofU (A g) (cpyN (A g) i) (A g').unzipped := by
      filter_upwards [a1] with g' b1
      show ofU (A g') (cpyN (A g') i) _ = _
      rw [hc g g' b1, ofU_same (hsame g g' b1)]
    exact ⟨h2.1.congr h4.symm, (Measure.map_congr h4).trans h2.2⟩

theorem low_window (hK : narrow K) (hw : w.branching K) (g : HField) : ∀ y ∉ (low K w u g).b.changes, (low K w u g).b.value y +
    (low K w u g).θ * chi (low K w u g).k ∈ Ioo (-lam (low K w u g).k - period (low K w u g).k / 2) (lam (low K w u g).k) := fun y hy => by
  have h := gen_br hK hw hy
  have e : (low K w u g).θ = Side.right.θ := by show Side.right.θ + π - π = _; ring
  rw [e]; exact h

/-- **The own banks of the copies.** -/
theorem ownStep (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) : ∀ᵐ g ∂w.field K, (low K w u g).regularHit →
    ∀ i ≤ (low K w u g).index.natAbs, TriAt K (stp (low K w u g) i) (ofV (low K w u g) i) := by
  have hprob : IsProbabilityMeasure (w.field K) := N7_1F.isProb_word K w
  have key : ∀ i, ∀ᵐ g ∂w.field K, g ∈ Reg K w u →
      TriAt K (stp (low K w u g) (cpyN (low K w u g) i)) (ofV (low K w u g) (cpyN (low K w u g) i)) := fun i => by
    obtain ⟨h1, h2, κ, h3⟩ := low_rdm hK hu i
    refine (ae_restrict_iff'₀ h1).1 (h3.tri hK.1 (h2.mono fun g h => ?_))
    exact stp_permits hK rfl (by show Side.right.θ + π - π = _; ring) h.slit (min_le_right _ _) (gap_ne h.slit.mid) (low_window hK hw g)
  filter_upwards [ae_all_iff.2 key] with g h hr i hi
  have h1 := h i hr
  rwa [show cpyN (low K w u g) i = i from min_eq_left hi] at h1

/-- **The end points of the chords.** -/
theorem chordStep : ChordStep := by
  intro K w u hK hw hu
  filter_upwards [ownStep hK hw hu] with g h S l hS i hi
  obtain ⟨a, h1, h2⟩ := (h hS.hit i hi).nice
  have h3 := h1.halfChord
  rw [h2] at h3
  exact ⟨h3.1, h3.2.1, h3.2.2⟩

end IGBlueprint.Lib.N69_2Fin

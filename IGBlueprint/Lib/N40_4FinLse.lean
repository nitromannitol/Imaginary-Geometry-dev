import IGBlueprint.Lib.N40_4FinLsr
import IGBlueprint.Lib.N40_3FinRecEnd

/-!
# Node 40.4: the law of the state of a run after its last change

`Endl`: a stage, a pair and an event on which the field in the disk has, given the state, the law of the word of the state.
`ends_law`: countably many of these describe a run at its last change, on the event that all changes occur.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N40_2Cor IGBlueprint.Lib.N40_2Rep
open IGBlueprint.Lib.N40_3Fin (turnSum turnSum_turn Lst)
open IGBlueprint.Lib.N21_2Fin (radC radC_of_mem)

variable {F : CircleWord → DiskField → Radial} {p : Seed} {K : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- One possible end of a run with its conditional law. -/
structure Endl (p : Seed) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) where
  S : List (ℝ × ℤ)
  j : ℕ
  θ : ℝ
  X : Ω → St × DiskField
  E : Set Ω
  stage : N40_2Rep.Stage p S j θ
  sum : turnSum S = p.ρ
  mE : MeasurableSet E
  law : Lw p S j (P.restrict E) X

/-- The cut off time is below the cut only at a stop. -/
theorem stop_of_lt {S : List (ℝ × ℤ)} {j n : ℕ} {T : PlaneStop} {h : Instructions × Crd → ℝ} {D : Set (Instructions × Crd)}
    (hR : Reads T h D) {y : St} {e : PlaneRay} {d : Radial} (hy : N40_2Rep.Held S j y e) (hj : j < S.length)
    (hd : From S j y.2.2.2.2 d) (hlt : stopT h D j n y d < n) :
    ∃ t, T y.2.2.2.1 (glued j e y.2.2.1 d) = some t ∧ y.2.2.1 < t ∧ t ≤ y.2.2.1 + n ∧
      y.2.2.1 + (stopT h D j n y d : ℝ) = t := by
  have hc := hy.glued_cont hj hd
  have h0 : ((y.2.2.2.1, extC j y d) ∈ D ∧ y.2.2.1 < h (y.2.2.2.1, extC j y d) ∧
      h (y.2.2.2.1, extC j y d) ≤ y.2.2.1 + n) := by
    by_contra hn
    unfold stopT at hlt
    dsimp only at hlt
    rw [ite_eq_right hn] at hlt
    exact lt_irrefl _ hlt
  have h1 : T y.2.2.2.1 (glued j e y.2.2.1 d) = some (h (y.2.2.2.1, extC j y d)) := by
    refine (hR.read _ _ hc _).2 ?_
    rw [← hy.extC_eq hd]; exact ⟨h0.1, rfl⟩
  exact ⟨_, h1, h0.2.1, h0.2.2, stopT_eq hR hy hj hd h1 h0.2.1 h0.2.2⟩

/-- The times of two states between `m` and `m+1` apart. -/
def gapC (m : ℕ) : Set (ℝ × ℝ) := {x | (m : ℝ) ≤ x.2 - x.1 ∧ x.2 - x.1 < m + 1}

theorem measurableSet_gapC (m : ℕ) : MeasurableSet (gapC m) :=
  (measurableSet_le measurable_const (measurable_snd.sub measurable_fst)).inter
    (measurableSet_lt (measurable_snd.sub measurable_fst) measurable_const)

theorem ends_law [IsFiniteMeasure P] (hF : Choice p F) (hp : p.sector K) (L : List Chg) :
    ∀ (S : List (ℝ × ℤ)) (j : ℕ) (θ : ℝ) (X : Ω → St × DiskField) (E : Set Ω), N40_2Rep.Stage p S j θ → turnSum S = p.ρ →
      MeasurableSet E → Lw p S j (P.restrict E) X →
      ∃ (κ : Type) (_ : Countable κ) (W : κ → Endl p P), (∀ k, (W k).E ⊆ E) ∧
        ∀ᵐ ω ∂P, ω ∈ E → ∀ g c, Inv F p g S j θ c (X ω) → Lst (X ω).1 → c.done = false →
          ((∀ i ∈ L.head?, ∀ t, i.1.1 c.stages c.e = some t → (X ω).1.2.2.1 < t) → (runL F p g L c).done = false →
            ∃ k, ω ∈ (W k).E) ∧
          ∀ k, ω ∈ (W k).E → (runL F p g L c).done = false ∧
            Inv F p g (W k).S (W k).j (W k).θ (runL F p g L c) ((W k).X ω) ∧ Lst ((W k).X ω).1 := by
  have hq : 0 < p.q := hp.2.2.1.1
  induction L with
  | nil =>
    intro S j θ X E hs hsum hE hX
    exact ⟨Unit, inferInstance, fun _ => ⟨S, j, θ, X, E, hs, hsum, hE, hX⟩, fun _ => subset_rfl,
      ae_of_all _ fun ω hω g c h hl hd => ⟨fun _ _ => ⟨(), hω⟩, fun _ _ => ⟨hd, h, hl⟩⟩⟩
  | cons i L ih =>
    intro S j θ X E hs hsum hE hX
    have hr := reads _ i.2.1
    let X' : ℕ → Ω → St × DiskField := fun m ω => nxP F p S j θ i (m + 1) (X ω)
    let E' : ℕ → Set Ω := fun m => {ω | ((X ω).1.2.2.1, (X' m ω).1.2.2.1) ∈ gapC m} ∩ E
    have hX' (m : ℕ) : Lw p (turnS S (dlt p θ i.1.2)) (j + 1) (P.restrict (E' m)) (X' m) := by
      have h1 := hX.step i.2.1 hr hF hp hs i.1.2 (m + 1) (measurableSet_gapC m)
      rwa [Measure.restrict_restrict] at h1
      exact (hX.meas.fst.snd.snd.fst.prodMk ((measurable_nxS hF hr (m+1) θ i.1.2).comp hX.meas).snd.snd.fst)
        (measurableSet_gapC m)
    have mE' (m : ℕ) : MeasurableSet (E' m) :=
      ((hX.meas.fst.snd.snd.fst.prodMk (hX' m).meas.fst.snd.snd.fst) (measurableSet_gapC m)).inter hE
    choose κ hκ W hW h0 using fun m => ih _ _ _ (X' m) (E' m) (hs.next i.2.2) ((turnSum_turn _ _).trans hsum) (mE' m) (hX' m)
    refine ⟨Σ m, κ m, inferInstance, fun k => W k.1 k.2, fun k => (hW k.1 k.2).trans inter_subset_right, ?_⟩
    have hbad : ∀ᵐ ω ∂P, ∀ m, ω ∈ E' m → X' m ω ∉ badF F (turnS S (dlt p θ i.1.2)) (j + 1) ∪ fillN p :=
      ae_all_iff.2 fun m => (ae_restrict_iff' (mE' m)).1 ((hX' m).null hq (nul_ok hp hF _ _ _ (hs.next i.2.2)))
    filter_upwards [hbad, ae_all_iff.2 h0] with ω b1 b2 hω g c h hl hd
    have hpth : pth F (X ω) = rd F (X ω) := radC_of_mem h.ok.frm.reg.cont
    -- the state after a change with the time `t`
    have hchg : ∀ m, ω ∈ E' m → ∀ t, i.1.1 c.stages c.e = some t → (X ω).1.2.2.1 < t → t ≤ (X ω).1.2.2.1 + (m + 1 : ℕ) →
        Inv F p g (turnS S (dlt p θ i.1.2)) (j + 1) i.1.2 (changeF F c p g t i.1.2) (X' m ω) ∧ Lst (X' m ω).1 ∧
        (∀ k ∈ L.head?, ∀ s, k.1.1 (changeF F c p g t i.1.2).stages (changeF F c p g t i.1.2).e = some s →
          (X' m ω).1.2.2.1 < s) := by
      intro m hm t ht h1 h2
      obtain ⟨v, hv, e1, -, h3⟩ := h.change (B := fun S j => badF F S j ∪ fillN p) hs i ht h1 h2 (fun _ _ => subset_rfl) (b1 m hm)
      have hsv : (X' m ω).1.2.2.1 = t := by
        show (nxP F p S j θ i (m+1) (X ω)).1.2.2.1 = t
        rw [e1]; exact hv
      have hmem : (θ, (X' m ω).1.2.2.1) ∈ (X' m ω).1.2.2.2.1 := by
        rw [hsv]
        show _ ∈ (nxP F p S j θ i (m+1) (X ω)).1.2.2.2.1
        rw [e1, ← hv]
        exact List.mem_append_right _ (List.mem_singleton.2 rfl)
      exact ⟨h3, fun _ => ⟨_, hmem, rfl⟩, fun k _ s hks => k.2.1.2.1 _ _ _ hks (θ, (X' m ω).1.2.2.1) (by rw [h3.stages]; exact hmem)⟩
    have htm : ∀ m, (X' m ω).1.2.2.1 = (X ω).1.2.2.1 +
        (stopT (rdH i.1.1 i.2.1) (rdE i.1.1 i.2.1) j (m+1) (X ω).1 (rd F (X ω)) : ℝ) := fun m => by
      show (X ω).1.2.2.1 + ((stopT _ _ j (m+1) (X ω).1 (pth F (X ω)) : ℝ≥0) : ℝ) = _
      rw [hpth]
    have hglue : glued j c.e (X ω).1.2.2.1 (rd F (X ω)) = c.e := h.ext
    constructor
    · intro hlt hdone
      rw [runL_cons] at hdone
      rcases e : i.1.1 c.stages c.e with _ | t
      · rw [step_none i hd e, runL_done L rfl] at hdone
        exact absurd hdone (by simp)
      have h1 := hlt i rfl t e
      set m := ⌊t - (X ω).1.2.2.1⌋₊ with hm
      have h2 : (m : ℝ) ≤ t - (X ω).1.2.2.1 := Nat.floor_le (by linarith)
      have h3 : t - (X ω).1.2.2.1 < m + 1 := Nat.lt_floor_add_one _
      have h4 : t ≤ (X ω).1.2.2.1 + (m + 1 : ℕ) := by push_cast; linarith
      have h5 := stopT_eq hr h.held hs.shp.lt h.ok.frm (n := m + 1) (t := t) (by rw [h.ext, ← h.stages]; exact e) h1 h4
      have hmE : ω ∈ E' m := by
        refine ⟨?_, hω⟩
        show ((X ω).1.2.2.1, (X' m ω).1.2.2.1) ∈ gapC m
        rw [htm m, h5]; exact ⟨h2, h3⟩
      rw [step_some i hd e] at hdone
      obtain ⟨a1, a2, a3⟩ := hchg m hmE t e h1 h4
      obtain ⟨k, hk⟩ := (b2 m hmE g _ a1 a2 rfl).1 a3 hdone
      exact ⟨⟨m, k⟩, hk⟩
    · rintro ⟨m, k⟩ hk
      have hmE : ω ∈ E' m := hW m k hk
      have h1 : ((X ω).1.2.2.1, (X' m ω).1.2.2.1) ∈ gapC m := hmE.1
      rw [htm m] at h1
      have h2 : stopT (rdH i.1.1 i.2.1) (rdE i.1.1 i.2.1) j (m+1) (X ω).1 (rd F (X ω)) < (m + 1 : ℕ) := by
        have h3 := h1.2
        rw [add_sub_cancel_left] at h3
        exact_mod_cast h3
      obtain ⟨t, c1, c2, c3, -⟩ := stop_of_lt hr h.held hs.shp.lt h.ok.frm h2
      rw [h.ext, ← h.stages] at c1
      obtain ⟨a1, a2, a3⟩ := hchg m hmE t c1 c2 c3
      have := (b2 m hmE g _ a1 a2 rfl).2 k hk
      rw [runL_cons, step_some i hd c1]
      exact this

end IGBlueprint.Lib.N40_4Fin

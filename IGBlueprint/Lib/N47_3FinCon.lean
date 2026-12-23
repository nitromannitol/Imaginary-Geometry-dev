import IGBlueprint.Lib.N47_3FinAim
import IGBlueprint.Lib.N59_1FinFlw

/-!
# Node 47.3, `ContStep`

`ae_goodPath`: almost surely the path of a program from the tip of a slit is a good path. `contStep`: two such paths with a common piece before the first test
agree from there on.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N47_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin IGBlueprint.Lib.N47_2Fin IGBlueprint.Lib.N47_2Fin.Pie
open IGBlueprint.Lib.N62_8Fin (Sample Carrier)
open IGBlueprint.Lib.N59_1Fin (clean clean_valid clean_jump flowStep exists_loaded Restart arc_run arc_image)

local notation "𝕀" => unitInterval

theorem hold_valid (i : BoundaryTurn) : (hold i).valid :=
  ⟨measurable_const, measurable_const, fun _ _ _ _ _ => Iff.rfl⟩

theorem hat_valid {V : BoundaryPlan} (hV : V.valid) {j : ℕ} {i : BoundaryTurn} (hi : i ∈ V) : (hat V j i).valid := by
  have key : ∀ a ∈ hat V j i, a.valid ∧ ∃ a' ∈ V, a.θ = a'.θ := fun a ha => by
    rcases hat_mem ha with h | rfl
    · exact ⟨hV.2.1 a h, a, h, rfl⟩
    · exact ⟨hold_valid i, i, hi, rfl⟩
  refine ⟨by unfold hat; simp, fun a ha => (key a ha).1, fun a ha a' ha' => ?_⟩
  obtain ⟨-, e, he, h1⟩ := key a ha
  obtain ⟨-, e', he', h2⟩ := key a' ha'
  rw [h1, h2]; exact hV.2.2 e he e' he'

/-- The targets of a program in the common half-plane. -/
def aims (p : HitProgram) (D : HitBook) (u : ℂ) (j : ℕ) : Set Sph := {q | roundOut u q ∈ p.aim D j}

variable {D : HitBook} {K : ℝ} {w : Word} {u : ℂ} {p : HitProgram} {d : Candidate} {C : Set Sample} {z : ℕ → ℂ}

theorem ae_goodPath (hC : Carrier (dual K) C) (hz : denseList hWin z) (hc : Case D K w u p) (hd : d.valid K w) :
    ∀ᵐ g ∂w.field K, d.available K w g → ∀ N, (runOf (dual K) (after (PV p D d u) (d.slit K w g).log) (d.slit K w g) N).ended
        (after (PV p D d u) (d.slit K w g).log) →
      (runOf (dual K) (after (PV p D d u) (d.slit K w g).log) (d.slit K w g) N).state.past.Nontrivial →
      Good (dual K) C (clean (w.outerSteps K)) (w.outerSteps K) (PV p D d u) (root d) (d.slit K w g) (centeredOut (dual K) g) z N (aims p D u) := by
  have hK : 4 < K := by linarith [hc.hK]
  have hV := PV_valid hc hd
  have hVa := PV_angles (d := d) hc
  obtain ⟨hPc, -, -, -⟩ := placeStep d u hc.hu hd.1 hd.2.1
  have hats : ∀ᵐ g ∂w.field K, ∀ j : ℕ, ∀ i, (PV p D d u)[j]? = some i → d.available K w g →
      Prg (dual K) C (clean (w.outerSteps K)) (root d) (after (hat (PV p D d u) j i) (d.slit K w g).log) (d.slit K w g) (centeredOut (dual K) g) ∧
        Rides (dual K) (w.outerSteps K) (hat (PV p D d u) j i) (hold i) (root d) (d.slit K w g) z (centeredOut (dual K) g) := by
    refine ae_all_iff.2 fun j => ?_
    rcases hj : (PV p D d u)[j]? with _ | i
    · exact ae_of_all _ fun g i h => absurd h (by simp)
    · have hi : i ∈ PV p D d u := List.mem_of_getElem? hj
      have h1 := hat_valid hV (j := j) hi
      have h2 : ∀ a ∈ hat (PV p D d u) j i, |a.θ| ≤ π / 2 := fun a ha => by
        rcases hat_mem ha with h | rfl
        · exact hVa a h
        · exact hVa i hi
      filter_upwards [ae_prg hK hC hc.hw hd h1 h2, ae_rides (i := hold i) hK hC hc.hw hd h1 h2 hz] with g f1 f2 i' hi' ha
      obtain rfl := Option.some.inj hi'
      exact ⟨f1 ha, f2 ha⟩
  filter_upwards [ae_prg hK hC hc.hw hd hV hVa, hats, ae_fine hc hd] with g f1 f2 f3 ha N hN hne
  exact ⟨f1 ha, fun j i h => f2 j i h ha, (f3 ha).tip, hN, hne,
    aimed_of hPc (fun q => congrFun (place_eq u hd.1 hd.2.1) q) (f3 ha).mv (f1 ha)⟩

theorem flowOn_mono {C C' : Set Sample} {k : ℝ} (h : C' ⊆ C) (hF : FlowOn C k) : FlowOn C' k := by
  have mono : ∀ {b : Steps} {g : HField} {r : ℝ} {S A : Curve} {σ : Side} {t y q : ℝ}, Restart C' k b g r S A σ t y q → Restart C k b g r S A σ t y q := by
    rintro b g r S A σ t y q ⟨f, θ, w, c, X, F, h1, h2, h3⟩
    exact ⟨f, θ, w, c, X, F, h1, h h2, h3⟩
  intro b g r r' S S' A B hA hB t ht v hv h1 h2 hm y hy σ h3 h4 q hq p hp h5
  refine hF b g r r' S S' A B hA hB t ht v hv h1 h2 hm y hy σ h3 h4 q hq p hp fun a ha => ?_
  obtain ⟨u, hu, e, he, x, h6, h7, h8, h9⟩ := h5 a ha
  exact ⟨u, hu, e, he, x, h6, h7, mono h8, mono h9⟩

/-- One set of samples for the flow step and for the comparison at interior tips. -/
theorem exists_samples {k : ℝ} (hk : flowing k) : ∃ C C₀ : Set Sample, Carrier k C ∧ C ⊆ C₀ ∧ FlowOn C k ∧
    ∃ G Q E, N59_1Fin.Loaded k C₀ G Q E := by
  obtain ⟨C₁, h1, h2⟩ := flowStep hk
  obtain ⟨C₂, h3, G, Q, E, h4⟩ := exists_loaded hk.1
  refine ⟨C₁ ∩ C₂, C₂, ⟨h1.1.inter h3.1, fun p hp => h1.2.1 p hp.1, fun w hw => ?_⟩, inter_subset_right, flowOn_mono inter_subset_left h2, G, Q, E, h4⟩
  filter_upwards [h1.2.2 w hw, h3.2.2 w hw] with z hz hz'
  exact ⟨hz, hz'⟩

theorem roundOut_cont (hu : u ∈ H) : ContinuousOn (roundOut u) (closure half) :=
  (continuousOn_roundIn hu).comp N17_2Rev.continuous_exchange.continuousOn N17_2Raw.mapsTo_exchange

theorem roundOut_inj (hu : u ∈ H) : InjOn (roundOut u) (closure half) :=
  (injOn_roundIn hu).comp N7_1C.exchange_injective.injOn N17_2Raw.mapsTo_exchange

theorem roundOut_half (hu : u ∈ H) {x : Sph} (hx : x ∈ closure half) (h : roundOut u x ∈ disc) : x ∈ half := by
  obtain ⟨y, hy, e⟩ := (bijOn_roundIn hu).surjOn h
  have h3 : y = exchange x := injOn_roundIn hu (subset_closure hy) (N17_2Raw.mapsTo_exchange hx) e
  have h4 := N17_2Raw.mapsTo_exchange_half (h3 ▸ hy)
  rwa [N3_2.exchange_exchange] at h4

end IGBlueprint.Lib.N47_3Fin

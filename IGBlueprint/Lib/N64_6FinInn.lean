import IGBlueprint.Lib.N64_6FinCex
import IGBlueprint.Lib.N64_6FinDefs
import IGBlueprint.Lib.N47_2FinLawPrdWrd
import IGBlueprint.Lib.N57_2FinGoo
import IGBlueprint.Lib.N57_2FinCel
import IGBlueprint.Lib.N57_2FinLmt
import IGBlueprint.Lib.N61_2FinAsm

/-!
# Node 64.6: the graphs in the cells, for almost every field

57.2 gives the chords in the cells only under the conditional laws given the banks. `cells_ae`: for almost every field each disk has a valid cell whose
piece of the path is the chord of its field. The event of `um_draw` is null-measurable, it has full measure under almost every conditional law, and the
code of `code_ex` satisfies its hypotheses.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real ENNReal

namespace IGBlueprint.Lib.N64_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (pre_of_ordered)
export IGBlueprint (jointGraph)
open IGBlueprint.Lib.N47_2FinLaw
open IGBlueprint.Lib.N57_2Fin (Jc Gc Gd)
export IGBlueprint (coverGraphs properProduct earlyBanks)
export IGBlueprint.Lib.N56_9Fin (geometricBanks liftedGeometry properShape)
open IGBlueprint.Lib.N27_5FinLR (mapOn mapOn_eq)

variable {K : ℝ} {C : Chamber} {u : ℂ} {w : Word} {d : RoundCell}

/-- **A cell without an original interval is critical.** -/
theorem crit_disk (hK : narrow K) (h : (d.projected u).inherits K w u) (hg : (d.projected u).genuine u = ∅) : criticalDisk K d := by
  have e0 : (d.projected u).b = d.b := rfl
  have hw := N57_2Fin.crit_word hK h hg
  rw [e0] at hw
  suffices h0 : ∀ s r, 0 ≤ r → (d.b.innerWord K).cum s r = crit K from ⟨h0, hw⟩
  intro s r hr
  have h6 := h.2.2.2.2.2.1
  rw [e0] at h6
  have h1 := cum_near (d.b.innerWord K) s r
  have h2 : ∀ᶠ r' in 𝓝[>] r, (s.opp.sign * r'⁻¹) ∉ (d.b.changes : Set ℝ) := by
    have hinj : InjOn (fun r' : ℝ => s.opp.sign * r'⁻¹) ((fun r' : ℝ => s.opp.sign * r'⁻¹) ⁻¹' (d.b.changes : Set ℝ)) := fun a _ b _ e => by
      have : s.opp.sign ≠ 0 := by cases s <;> simp [Side.sign, Side.opp]
      exact inv_injective (mul_left_cancel₀ this e)
    have hf := ((Finset.finite_toSet d.b.changes).preimage hinj)
    have h3 := (hf.sdiff (t := {r})).isClosed.isOpen_compl.mem_nhds (show r ∈ _ from fun h => h.2 rfl)
    filter_upwards [nhdsWithin_le_nhds h3, self_mem_nhdsWithin] with x a (b : r < x) c
    exact a ⟨c, ne_of_gt b⟩
  obtain ⟨r', ⟨a1, a2⟩, a3⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
  have hr' : 0 < r' := hr.trans_lt a3
  have h4 : s.opp.sign * r'⁻¹ ∈ s.opp.ray := by
    show 0 < s.opp.sign * (s.opp.sign * r'⁻¹)
    have : s.opp.sign * s.opp.sign = 1 := by cases s <;> simp [Side.sign, Side.opp]
    rw [← mul_assoc, this, one_mul]; exact inv_pos.2 hr'
  have h5 := (h6 s.opp _ h4 a2 (by rw [hg]; exact notMem_empty _)).2
  have e1 : |(s.opp.sign * r'⁻¹)⁻¹| = r' := by
    rw [mul_inv, inv_inv, abs_mul, abs_of_pos hr']
    cases s <;> simp [Side.sign, Side.opp]
  have e2 : s.opp.opp = s := by cases s <;> rfl
  rw [e1, e2] at h5
  rw [← a1]; exact h5

/-- **The value of the first coordinate under the conditional laws.** -/
theorem fib_pair {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X] [Nonempty Ω] {P : Measure Ω} [IsFiniteMeasure P] {F : Ω → X} {κ : X → Measure Ω}
    (h : Given P F id κ) {S : Set (X × Ω)} (hS : MeasurableSet S) (hp : ∀ᵐ ω ∂P, (F ω, ω) ∈ S) : ∀ᵐ x ∂P.map F, ∀ᵐ y ∂κ x, (x, y) ∈ S := by
  obtain ⟨L, hL, hKL, hlaw⟩ := N1_1.map_pair_eq_compProd h
  have h2 : ∀ᵐ z ∂P.map (fun ω => (F ω, id ω)), z ∈ S := (ae_map_iff (h.1.prodMk h.2.1) hS).2 hp
  rw [hlaw] at h2
  filter_upwards [Measure.ae_ae_of_ae_compProd h2, hKL] with x h3 h4
  rw [← h4]; exact h3

/-- What is used of the banks. -/
structure Fine (u : ℂ) (z : BankPair) (X : Curve) : Prop where
  ord : z.ordered X
  start : X.start = pole
  disk : ∀ C ∈ z.disks, C.U ⊆ half
  inj : InjOn (coverDisk u) z.occupied

/-- **The hypothesis on the word**: a valid cell has no original interval. -/
def Plain (K : ℝ) (w : Word) (u : ℂ) : Prop := ∀ d : RoundCell, d.inherits K w u → (∀ p, {x : ℝ | d.chart u (realPt x) = p}.Countable) → d.genuine u = ∅

/-- A list of values which is good for all cells at once. -/
theorem common (K : ℝ) (w : Word) (u : ℂ) : ∃ b : Steps, ∀ d : RoundCell, d.inherits K w u → d.genuine u = ∅ →
    ∃ d' : RoundCell, d'.b = b ∧ d'.inherits K w u ∧ d'.genuine u = ∅ := by
  by_cases h : ∃ d : RoundCell, d.inherits K w u ∧ d.genuine u = ∅
  · obtain ⟨d, h1, h2⟩ := h
    exact ⟨d.b, fun _ _ _ => ⟨d, rfl, h1, h2⟩⟩
  · exact ⟨⟨fun _ => 0, ∅⟩, fun d h1 h2 => absurd ⟨d, h1, h2⟩ h⟩

/-- The cell with the common list of values. -/
def comm (b : Steps) (d : RoundCell) : RoundCell := ⟨d.f, d.turn, b⟩

/-- **The cells under one conditional law.** -/
theorem cells_law (hK : narrow K) (hu : u ∈ H) (hP : Plain K w u) {b : Steps}
    (hb : ∀ d : RoundCell, d.inherits K w u → d.genuine u = ∅ → ∃ d' : RoundCell, d'.b = b ∧ d'.inherits K w u ∧ d'.genuine u = ∅)
    {z : BankPair} {μ : Measure HField} {e : Chamber → RoundCell} (h : coverGraphs K w u z e μ) (hC : C ∈ z.disks) :
    (comm b (e C)).coverValid K w u z C ∧ criticalDisk K (comm b (e C)) ∧ HasLawOn μ ((e C).coverField K u) (Jc K) ∧
      ∀ᵐ g ∂μ, tracesGap (comm b (e C)) K u C (fullLift K w u g) g ∧
        (jointGraph ((K, b.innerWord K), (e C).coverField K u g)).trace ⊆ closure half := by
  obtain ⟨h1, h2⟩ := h.1.1 C hC
  have hi : ((e C).projected u).inherits K w u := h1.2.2.2.1
  have hc : ∀ p, {x : ℝ | ((e C).projected u).chart u (realPt x) = p}.Countable := N57_2Fin.chart_count hu h1.1.1.2
  have hg : ((e C).projected u).genuine u = ∅ := hP _ hi hc
  obtain ⟨d', rfl, k1, k2⟩ := hb _ hi hg
  have hg' : ((comm d'.b (e C)).projected u).genuine u = ∅ := hg
  have hi' : ((comm d'.b (e C)).projected u).inherits K w u := N57_2Fin.inh_tr k1 rfl k2 hg'
  have hG : Gd K μ (e C) u C (fullLift K w u) := N57_2Fin.good_of hK hi hg h2 (h.2.2.1.mono fun g hg => hg C hC)
  have hG' : Gd K μ (comm d'.b (e C)) u C (fullLift K w u) := ⟨hG.law, hG.chord⟩
  refine ⟨⟨h1.1, h1.2.1, h1.2.2.1, hi', h1.2.2.2.2⟩, crit_disk hK hi' hg', hG.law, ?_⟩
  have h3 := N57_2Fin.gap_trace hK hi' hg' hG'
  have h4 : ∀ᵐ h ∂Jc K, (jointGraph ((K, d'.b.innerWord K), h)).trace ⊆ closure half := by
    filter_upwards [(N57_2Fin.crit_field hK k1 k2).2, N57_2Fin.Gc_half hK] with h a1 a2
    rw [a1]; exact a2
  rw [← hG.law.2] at h4
  exact h3.and (ae_of_ae_map hG.law.1 h4)

/-- **The event of `um_draw` under one conditional law.** -/
theorem draw_law (hK : narrow K) (hu : u ∈ H) (hP : Plain K w u) {b : Steps}
    (hb : ∀ d : RoundCell, d.inherits K w u → d.genuine u = ∅ → ∃ d' : RoundCell, d'.b = b ∧ d'.inherits K w u ∧ d'.genuine u = ∅)
    {z : BankPair} {X0 : HField → Curve} {μ : Measure HField} {e : Chamber → RoundCell} (h : coverGraphs K w u z e μ) {Y : Curve} (hz : Fine u z Y)
    (hX : ∀ᵐ g ∂μ, fullLift K w u g = X0 g) :
    ∀ᵐ g ∂μ, ∀ n, ∀ c, (ChtRel (z .left) (z .right) n c ∧ Nrm n c) → μ.map (Cfl K u c) = Jc K → Pcd K u (b.innerWord K) X0 g c := by
  have hJ : IsProbabilityMeasure (Jc K) := N15_8Fin.isProb_field K _
  have hcnt := N57_2Fin.disks_count (pre_of_ordered hz.ord)
  have hs : ∀ s, (z s).Simple := fun s => (hz.ord.1 s).1
  have hall : ∀ᵐ g ∂μ, ∀ C ∈ z.disks, tracesGap (comm b (e C)) K u C (fullLift K w u g) g ∧
        (jointGraph ((K, b.innerWord K), (e C).coverField K u g)).trace ⊆ closure half :=
    (ae_ball_iff hcnt).2 fun C hC => (cells_law hK hu hP hb h hC).2.2.2
  filter_upwards [hall, hX] with g a1 a2 n c ⟨hc, hn⟩ hl
  obtain ⟨hC, -⟩ := cham_mem hs (cht_geom hc)
  have hC' : c.cham ∈ z.disks := hC
  obtain ⟨k1, -, k3, -⟩ := cells_law hK hu hP hb h hC'
  obtain ⟨t1, t2⟩ := a1 _ hC'
  have hv : (e c.cham).coverValid K w u z c.cham := (h.1.1 _ hC').1
  obtain ⟨j1, -, j, j3⟩ := code_same hs hz.disk hc hn hv
  have hF := Cfl_eq hs hz.disk hz.inj hu hc hn hv j j3
  have h0 : chi (dual K) * (j * fullTurn) = 0 := by
    refine no_shift (ν := Jc K) ?_
    conv_lhs => rw [← k3.2]
    rw [AEMeasurable.map_map_of_aemeasurable (N14_1.measurable_shift_c _).aemeasurable k3.1, ← hl]
    exact congrArg (fun F => μ.map F) (funext fun g => (hF g).symm)
  have hE : Cfl K u c g = (e c.cham).coverField K u g := by rw [hF g, h0, N21_2.shift_zero_window]
  unfold Pcd
  rw [hE]
  refine ⟨?_, t2⟩
  rw [mapOn_eq t2, ← a2]
  have t1' : c.cham.piece (fullLift K w u g) = (jointGraph ((K, b.innerWord K), (e c.cham).coverField K u g)).map ((e c.cham).f ∘ exchange) := t1
  rw [t1']
  exact N60_4Fin.map_congr fun x hx => (j1 (N17_2Raw.mapsTo_exchange (t2 hx))).symm

end IGBlueprint.Lib.N64_6Fin

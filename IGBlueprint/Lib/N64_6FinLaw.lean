import IGBlueprint.Lib.N64_6FinEvt
import IGBlueprint.Lib.N64_6FinNor

/-!
# Node 64.6: the events under the conditional law of the bands

`evt_law`: under a conditional law which has the cells of 47.2, the event of the class of a disk has full measure. `cell_draw`: if the event of the class
of a disk occurs, its cell draws the piece of the path.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real ENNReal

namespace IGBlueprint.Lib.N64_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint (jointGraph componentGraphs)
open IGBlueprint.Lib.N47_2Fin (pre_of_ordered exists_seen trace_closed)
open IGBlueprint.Lib.N47_2Fin.Wal (norms)
open IGBlueprint.Lib.N47_2FinLaw
open IGBlueprint.Lib.N27_5FinLR (mapOn mapOn_eq)

variable {K : ℝ} {u : ℂ} {w : Word} {Z : BankPair} {X : HField → Curve} {Y : Curve} {B : Chamber} {e : RoundCell} {μ : Measure HField}

/-- An injective map of the sphere is cancelled. -/
theorem map_cancel {Φ : SphereMap} (hc : Continuous Φ) (hi : Function.Injective Φ) {A A' : Curve} (h : A.map Φ = A'.map Φ) : A = A' := by
  have hJ : ContinuousOn (InverseOn Φ univ) (Φ '' univ) := N14_1.continuousOn_inverseOn isCompact_univ hc.continuousOn hi.injOn
  have key : ∀ A : Curve, (A.map Φ).map (InverseOn Φ univ) = A := fun A => by
    rw [N60_4Fin.map_comp hc.continuousOn (hJ.mono (image_mono (subset_univ _)))]
    exact N60_4Fin.map_self fun x _ => N6_4Fin.inverseOn_eq hi.injOn (mem_univ x)
  rw [← key A, h, key]

/-- The class of the lift of the derivative. -/
def cls (e : RoundCell) : ℤ := ⌊e.arg Complex.I / fullTurn⌋

theorem turn_pos : (0 : ℝ) < fullTurn := by unfold fullTurn; positivity

theorem cls_mem (e : RoundCell) : e.arg Complex.I ∈ Ico (cls e * fullTurn) ((cls e + 1) * fullTurn) :=
  ⟨(le_div_iff₀ turn_pos).1 (Int.floor_le _), (div_lt_iff₀ turn_pos).1 (Int.lt_floor_add_one _)⟩

/-- The word of a valid cell is normal. -/
theorem inner_norm (hK : 0 < K) (b : Steps) (hb : b.valid) : b.innerWord K ∈ norms K := by
  rw [N47_2Fin.Wal.inner_eq]
  exact ⟨N5_2.word_ordered _ _ _ _, N47_2Fin.Wal.fw_word hK (N19_1Cor.retS_valid hb)⟩

/-- **A code of the class of a disk is the chart of its cell.** -/
theorem code_cell (hu : u ∈ H) (h : Dsc u Z Y) (hB : B ∈ Z.disks) (hv : e.valid K w u Z B) {c : Cod}
    (hc : Cls K u (outB u Z) (lab (B.image (toOut u))) (lab B) (cls e) c) :
    c.cham = B.image (toOut u) ∧ EqOn c.sp (toOut u ∘ e.f) (closure half) ∧ ∀ g, Afl K c g = e.field K u g := by
  obtain ⟨f1, f2, f3⟩ := h.cell hu hB hv
  have hC' : B.image (toOut u) ∈ (outB u Z).disks := by rw [h.disks hu]; exact mem_image_of_mem _ hB
  obtain ⟨hC, -⟩ := cham_mem (h.simple hu) (cht_geom hc.rel)
  have hC : c.cham ∈ (outB u Z).disks := hC
  have hp : pt (planeList (lab (B.image (toOut u)))) ∈ (B.image (toOut u)).U :=
    first_mem f1.1.1.1.1.2.1.1 f1.1.1.1.1.2.1.2.nonempty fun h' => N17_2Comp.pole_not_mem_half (h.half hu hC' h')
  have hp' : pt (planeList (lab (B.image (toOut u)))) ∈ c.cham.U := by
    obtain ⟨z, hz, e⟩ := hc.rel.base
    exact ⟨_, ⟨z, hz, e⟩, rfl⟩
  have hch : c.cham = B.image (toOut u) := h.same hu hC hC' hp' hp
  obtain ⟨g1, g2, j, g3⟩ := code_gen (d := outC u e) (h.simple hu) (fun C hC => h.half hu hC) hc.rel hc.hit (by rw [hch]; exact f1) f2 f3
  have hj : j = 0 := by
    have h1 := hc.arg
    rw [g3 _ I_mem] at h1
    have h2 := cls_mem e
    have h3 : (outC u e).arg Complex.I = e.arg Complex.I := rfl
    rw [h3] at h1
    have ht := turn_pos
    have a1 : (j : ℝ) * fullTurn < 1 * fullTurn := by linarith [h1.2, h2.1]
    have a2 : (-1 : ℝ) * fullTurn < j * fullTurn := by linarith [h1.1, h2.2]
    have b1 : (j : ℝ) < 1 := lt_of_mul_lt_mul_right a1 ht.le
    have b2 : (-1 : ℝ) < j := lt_of_mul_lt_mul_right a2 ht.le
    have b1' : j < 1 := by exact_mod_cast b1
    have b2' : -1 < j := by exact_mod_cast b2
    omega
  refine ⟨hch, g1, field_act (g2.mono subset_closure) fun z hz => ?_⟩
  rw [g3 z hz, hj]; simp

/-- The piece in the half-plane. -/
theorem piece_out (hu : u ∈ H) (h : Dsc u Z Y) (hB : B ∈ Z.disks) :
    (B.image (toOut u)).piece (Y.map (toOut u)) = (B.piece Y).map (toOut u) := by
  obtain ⟨σ, hσ⟩ := exists_seen (c := Y) (Φ := toOut u) (out_cont hu).continuousOn (out_injective hu).injOn
  have h1 := ((pre_of_ordered h.ord).tiled.1 _ hB).2
  exact hσ.between ⟨h1.1, h1.2.1, h1.2.2.1.le⟩

theorem field_law (hK : 0 < K) (b : Steps) {C : Chamber} (h : HasLawOn μ (fun g => e.actual K u C (X g) g) (paired K (b.innerWord K))) :
    HasLawOn μ (e.field K u) ((b.innerWord K).field K) := by
  have h1 : AEMeasurable (fun g => (e.actual K u C (X g) g).2) μ := measurable_snd.comp_aemeasurable h.1
  refine ⟨h1, ?_⟩
  rw [← N37_3.paired_snd hK (N47_2Fin.Wal.inner_ordered b), ← h.2, AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable h.1]
  rfl

/-- A piece drawn in the disc is drawn in the half-plane, and conversely. -/
theorem draw_iff (hu : u ∈ H) (h : Dsc u Z Y) (hB : B ∈ Z.disks) (hf : ContinuousOn e.f (closure half)) {G : Curve} (hG : G.trace ⊆ closure half) :
    B.piece Y = G.map (e.f ∘ exchange) ↔ (B.image (toOut u)).piece (Y.map (toOut u)) = G.map ((toOut u ∘ e.f) ∘ exchange) := by
  have h1 : (G.map (e.f ∘ exchange)).map (toOut u) = G.map ((toOut u ∘ e.f) ∘ exchange) :=
    N60_4Fin.map_comp (hf.comp N17_2Rev.continuous_exchange.continuousOn fun x hx => N17_2Raw.mapsTo_exchange (hG hx)) (out_cont hu).continuousOn
  rw [piece_out hu h hB, ← h1]
  exact ⟨fun h => by rw [h], map_cancel (out_cont hu) (out_injective hu)⟩

variable {I : Type} {L : I × BankPair → Measure HField} {F : HField → I × BankPair} {X0 : HField → Curve} {x : I × BankPair}

/-- **The event has full measure under the conditional law.** -/
theorem evt_law (hK : 0 < K) (hu : u ∈ H) (hd : ∀ᵐ g ∂μ, Dsc u x.2 (X g)) (hF : ∀ᵐ g ∂μ, (F g).2 = x.2 ∧ L (F g) = μ)
    (hX : ∀ᵐ g ∂μ, X0 g = (X g).map (toOut u)) (hB : B ∈ x.2.disks) (hv : e.valid K w u x.2 B)
    (hl : HasLawOn μ (fun g => e.actual K u B (X g) g) (paired K (e.b.innerWord K))) (hdr : ∀ᵐ g ∂μ, N47_2Fin.drawn e K u B (X g) g) :
    ∀ᵐ g ∂μ, g ∈ Evt K u L F X0 (lab (B.image (toOut u)), lab B, cls e) := by
  have hfl := field_law hK e.b hl
  have hleg : (e.b.innerWord K).legal := hv.2.2.2.2.1
  have hh : ∀ᵐ g ∂μ, (jointGraph ((K, e.b.innerWord K), e.field K u g)).trace ⊆ closure half := by
    have h1 := graph_half hK hleg
    rw [← hfl.2] at h1
    exact ae_of_ae_map hfl.1 h1
  filter_upwards [hd, hF, hX, hdr, hh] with g a1 ⟨a2, a2'⟩ a3 a4 a5 c hc hlaw
  rw [a2] at hc
  rw [a2'] at hlaw
  obtain ⟨h1, h2, h3⟩ := code_cell hu a1 hB hv hc
  have hw : c.v = e.b.innerWord K := by
    refine norms_inj hK hc.word (inner_norm hK _ hv.2.2.2.1) ?_
    rw [← hlaw, show Afl K c = e.field K u from funext h3, hfl.2]
  unfold Pce
  rw [hw, h3 g]
  refine ⟨?_, a5⟩
  rw [mapOn_eq a5, h1, a3, (draw_iff hu a1 hB hv.1.1.1.1.2 a5).1 a4.1]
  exact N60_4Fin.map_congr fun x hx => (h2 (N17_2Raw.mapsTo_exchange (a5 hx))).symm

/-- **The cell draws the piece if the event of its class occurs.** -/
theorem cell_draw (hK : 0 < K) (hK8 : K < 8) (hu : u ∈ H) {g : HField} (hd : Dsc u Z (X g)) (hF : (F g).2 = Z) (hL : L (F g) = μ)
    (hX : X0 g = (X g).map (toOut u)) (hB : B ∈ Z.disks) (hv : e.valid K w u Z B) (hl : HasLawOn μ (e.field K u) ((e.b.innerWord K).field K))
    (hg : g ∈ Evt K u L F X0 (lab (B.image (toOut u)), lab B, cls e)) : N47_2Fin.drawn e K u B (X g) g := by
  obtain ⟨f1, f2, f3⟩ := hd.cell hu hB hv
  have hC' : B.image (toOut u) ∈ (outB u Z).disks := by rw [hd.disks hu]; exact mem_image_of_mem _ hB
  obtain ⟨c, h1, h2, h3, h4, h5⟩ := code_ex_gen (d := outC u e) (hd.simple hu) (hd.run_one hu) (hd.off_rim hu hB) (hd.half hu hC') hC' f1 f2 f3 (e.b.innerWord K)
  have hc : Cls K u (outB u Z) (lab (B.image (toOut u))) (lab B) (cls e) c :=
    ⟨h1, h2, by rw [h5]; exact inner_norm hK _ hv.2.2.2.1, by rw [h4 _ I_mem]; exact cls_mem e⟩
  obtain ⟨k1, k2, k3⟩ := code_cell hu hd hB hv hc
  obtain ⟨p1, p2⟩ := hg c (by rw [hF]; exact hc) (by rw [hL, show Afl K c = e.field K u from funext k3, h5, hl.2])
  rw [h5, k3 g] at p2
  rw [h5, k3 g, mapOn_eq p2, k1, hX] at p1
  refine ⟨(draw_iff hu hd hB hv.1.1.1.1.2 p2).2 (p1.trans ?_), fun h => absurd hK8 (not_lt.2 h)⟩
  exact N60_4Fin.map_congr fun x hx => k2 (N17_2Raw.mapsTo_exchange (p2 hx))

end IGBlueprint.Lib.N64_6Fin

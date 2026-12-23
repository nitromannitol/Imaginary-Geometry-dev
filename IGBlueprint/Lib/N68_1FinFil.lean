import IGBlueprint.Lib.N68_1FinDefs
import IGBlueprint.Lib.N68_1FinFrm
import IGBlueprint.Lib.N64_2FinRef
import IGBlueprint.Lib.N49_4FinBra
import IGBlueprint.Lib.N56_9FinCode

/-!
# Node 68.1: a frame with a filling word has no cell data

The chord of a filling word visits the whole real line. So the walks of the frame are the two shores (`walls_real`), and the pins of a chart, which need a part of
a walk in the open half-plane, do not exist (`no_pins`, `fill_ae`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N68_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N64_2Fin (wordAt I_mem)

local notation "I" => unitInterval

/-- A simple curve which contains a connected closed set with both its ends is this set. -/
theorem arc_sub {c : Curve} (hs : c.Simple) {A : Set Sph} (hA : IsPreconnected A) (hAc : A ⊆ c.trace) (h0 : c.start ∈ A) (h1 : c.finish ∈ A) :
    c.trace ⊆ A := by
  have hf : Continuous fun t : I => c.run t := (N59_2Fin.continuous_run c).comp continuous_subtype_val
  have hi : Function.Injective fun t : I => c.run t := fun a b e => Subtype.ext (hs a.2 b.2 e)
  have h2 := hA.preimage_of_isClosedMap hi hf.isClosedMap fun x hx => by
    obtain ⟨t, ht, e⟩ := hAc hx; exact ⟨⟨t, ht⟩, e⟩
  rintro _ ⟨t, ht, rfl⟩
  have h3 := h2.Icc_subset (a := (0 : I)) (b := 1) h0 h1 ⟨(show (0 : I) ≤ ⟨t, ht⟩ from ht.1), (show (⟨t, ht⟩ : I) ≤ 1 from ht.2)⟩
  exact h3

/-- **The walks of a filling chord are the shores.** -/
theorem walls_real {L R c : Curve} (h : frontierOrder L R c) (hc : frontier half ⊆ c.trace) : L.trace ⊆ frontier half ∧ R.trace ⊆ frontier half := by
  have hw := N47_2Fin.walls h
  have hrim : ∀ x : ℝ, realPt x ∈ L.trace ∨ realPt x ∈ R.trace := fun x => by
    by_contra hn
    push Not at hn
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hin⟩ := id h
    obtain ⟨C, ⟨hC, h1, -⟩, -⟩ := hin (realPt x) ⟨hc ((N47_2Fin.realPt_front x)), fun h2 => hn.1 h2.1⟩
    have hU : C.U ⊆ half := by
      obtain ⟨-, ⟨V, ⟨z, -, -, -, rfl⟩, hU⟩, -⟩ := hC
      rw [hU]
      rintro _ ⟨w, hw, rfl⟩; exact ⟨w, (connectedComponentIn_subset _ _ hw).1, rfl⟩
    have h2 : realPt x ∈ frontier C.U := ⟨h1, fun h3 => N7_3Fin.realPt_not_half x (hU (interior_subset h3))⟩
    rw [hC.2.2.2.2.1] at h2
    exact h2.elim (fun h3 => hn.1 (N15_8Fin.between_sub hC.2.2.1 h3)) fun h3 => hn.2 (N15_8Fin.between_sub hC.2.2.2.1 h3)
  obtain ⟨hL, hR, cL, cR, -⟩ := id h
  have key : ∀ (s : Side) (b : Curve), b.Simple → halfChord b → (∀ x ∈ s.ray, realPt x ∈ b.trace) → b.trace ⊆ frontier half := fun s b h1 h2 h3 => by
    have hray : closure s.physicalRay ⊆ frontier half := closure_minimal (by
      rintro _ ⟨x, -, rfl⟩; exact N47_2Fin.realPt_front x) isClosed_frontier
    refine (arc_sub h1 (A := closure s.physicalRay) ?_ (closure_minimal (by rintro _ ⟨x, hx, rfl⟩; exact h3 x hx) (N9_8.isClosed_trace b))
      (by rw [h2.1]; exact ChartChoice.zero_mem_closure_ray s) (by rw [h2.2.1]; exact ChartChoice.pole_mem_closure_ray s)).trans hray
    have h4 : Convex ℝ s.ray := by
      cases s
      · have : Side.left.ray = Iio 0 := by ext x; show 0 < Side.left.sign * x ↔ x < 0; simp [Side.sign]
        rw [this]; exact convex_Iio 0
      · have : Side.right.ray = Ioi 0 := by ext x; show 0 < Side.right.sign * x ↔ 0 < x; simp [Side.sign]
        rw [this]; exact convex_Ioi 0
    exact (h4.isPreconnected.image _ ChartChoice.continuous_realPt.continuousOn).closure
  constructor
  · refine key .left L hL cL fun x hx => ?_
    have hx' : x < 0 := by have : 0 < Side.left.sign * x := hx; simpa [Side.sign] using this
    by_contra hn
    exact hw.neg x hx' hn ((hrim x).resolve_left hn)
  · refine key .right R hR cR fun x hx => ?_
    have hx' : 0 < x := by have : 0 < Side.right.sign * x := hx; simpa [Side.sign] using this
    by_contra hn
    exact hw.pos x hx' hn ((hrim x).resolve_right hn)

/-- **No pins** if the walks are in the real line. -/
theorem no_pins {d : TargetFrame} (hW : ∀ s, (d.walks s).trace ⊆ frontier half) (C : Chamber) (D₀ : RoundCell) : ¬ d.data C D₀ := by
  have hcl : ∀ s, (d.walks s).trace ⊆ closure half := fun s => (hW s).trans frontier_subset_closure
  have hoff : ∀ s, ∀ x ∈ (d.walks s).trace, x ∉ half := fun s x hx h => by
    have h1 := hW s hx
    rw [N1_1.isOpen_half.frontier_eq] at h1; exact h1.2 h
  have hrc : ContinuousOn (roundOut Complex.I) (closure half) :=
    (N47_2Fin.strip_roundIn I_mem).1.1.2.comp N17_2Rev.continuous_exchange.continuousOn N17_2Raw.mapsTo_exchange
  have hback : ∀ x ∈ closure half, toOut Complex.I (roundOut Complex.I x) = x := fun x hx => by
    show exchange (diskToHalf _ (roundIn _ (exchange x))) = x
    rw [(N47_2Fin.dth_roundIn I_mem (N17_2Raw.mapsTo_exchange hx)).2, N3_2.exchange_exchange]
  have hZ : ∀ s, (d.Z s).trace = roundOut Complex.I '' (d.walks s).trace := fun s => N19_2.trace_map_eq (hcl s) hrc
  rintro ⟨-, -, ⟨-, -, s, t, ht, v, hv', x, -, y, -, h4, -⟩, -⟩
  have hWs : ((d.Z s).map (toOut Complex.I)).trace ⊆ (d.walks s).trace := by
    have hc1 : ContinuousOn (toOut Complex.I) (d.Z s).trace :=
      (N17_2Rev.continuous_exchange.comp (N59_2Fin.continuous_diskToHalf _ I_mem)).continuousOn
    have hi1 : InjOn (toOut Complex.I) (d.Z s).trace := by
      rw [hZ]
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ e
      rw [hback _ (hcl s ha), hback _ (hcl s hb)] at e
      rw [e]
    obtain ⟨σ, hσ⟩ := N47_2Fin.exists_seen hc1 hi1
    rw [hσ.trace, hZ]
    rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    rw [hback _ (hcl s ha)]; exact ha
  have h5 : ((d.Z s).map (toOut Complex.I)).run t ∈ (((d.Z s).map (toOut Complex.I)).part t v).trace := by
    rw [N15_1.trace_part _ ht.1 hv'.1.le hv'.2.le]
    exact mem_image_of_mem _ ⟨le_rfl, hv'.1.le⟩
  exact hoff s _ (hWs (N47_2Fin.run_mem _ ⟨ht.1, ht.2.le⟩)) (h4 h5)

/-- **A frame with a filling word has no cell data.** -/
theorem fill_ae {K : ℝ} {w : Word} {e : Sph} (hK : narrow K) (hw : w.branching K) (he : e ∈ frontier half) (h0 : e ≠ pt 0)
    (hf : (wordAt K w e).filling K) : ∀ᵐ g ∂w.field K, ∀ C D₀, ¬ (TargetFrame.mk K w e g).data C D₀ := by
  have hK0 : 0 < K := by linarith [hK.1]
  obtain ⟨m1, m2⟩ := N64_2Fin.frame_law (K := K) hK0 hw.1.1 he h0
  have h1 := N49_4Fin.chd_ae hK hf
  rw [← m2] at h1
  filter_upwards [frameStep K w e hK hw he h0, ae_of_ae_map m1 h1] with g h2 h3
  have h4 : frontier half ⊆ ((graphPath K (TargetFrame.v ⟨K, w, e, g⟩) (TargetFrame.h ⟨K, w, e, g⟩)).map exchange).trace := by
    rw [N19_2.trace_map_eq h2.chord.2.2 N17_2Rev.continuous_exchange.continuousOn]
    intro x hx
    exact ⟨exchange x, h3.bd (N56_9Fin.exch_front.1 hx), N3_2.exchange_exchange x⟩
  obtain ⟨h5, h6⟩ := walls_real h2.ord h4
  exact no_pins fun s => by cases s; exacts [h5, h6]

end IGBlueprint.Lib.N68_1Fin

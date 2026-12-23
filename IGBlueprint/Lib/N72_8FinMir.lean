import IGBlueprint.Lib.N72_8FinDefs
import IGBlueprint.Lib.N72_8FinMirTst
import IGBlueprint.Lib.N72_8FinMirGeo

/-!
# Node 72.8, `MirStep`: walks of the reflected pair are walks of the pair

`mirStep`: the mirrored tests `mS S (dual K)` do it. The chart, its argument, the data, the program, the open set, the window and the field are the mirrored ones; the walks
of the program and of its first part are the mirrored walks by the tests.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N8_4Fin (mir)
open IGBlueprint.Lib.N43_3Fin (flip)
open IGBlueprint.Lib.N63_6Fin (mst mst_valid)
open IGBlueprint.Lib.N72_3Fin (Fit reflected reverseDriver)
open IGBlueprint.Lib.N72_5Fin (Reflects WalkTests Full Passes passageField Calibrated)
open IGBlueprint.Lib.N72_6Fin (Clear)

namespace Mi

theorem opp_angle (s : Side) : s.opp.θ = -s.θ := by cases s <;> simp [Side.θ, Side.opp, Side.sign] <;> ring

theorem part_mir (c : Curve) (a b : ℝ) : (mir c).part a b = mir (c.part a b) := ExtYu.mc_part c a b

variable {p : ConeProfile} {x : DiskPair} {g : DiskField} {S : WalkTests} {X : Curve} {s : Side} {l r : ℝ}

/-- `Clear`, with a condition `W` on the chart and the open set in place of the clause on the real points. -/
def Pas (W : SphereMap → Region → Prop) (p : ConeProfile) (T : WalkTests) (x : DiskPair) (θ : ℝ) (B : Curve) (l r : ℝ) : Prop :=
  ∃ (U : Region) (f : SphereMap) (a : ℂ → ℝ) (b : Steps) (u : BoundaryPlan)
    (O : Region) (V : Window) (G : HField),
    ChordChart f U (f (pt 0)) (f pole) ∧ U ⊆ half ∧ InjOn coneProjection U ∧
    Lift H (localCoord f) a ∧ b.valid ∧ u.valid ∧ b.permits (dual p.K) u ∧
    (∀ y ∉ b.changes, ∀ t : ℝ, f (realPt y) = realPt t → ¬p.realMark t →
      Tendsto a (𝓝[H] (y : ℂ)) (𝓝 (a y)) ∧ b.value y = p.coverHeight t-chi (dual p.K)*a y) ∧
    (∀ y t : ℝ, f (realPt y) = realPt t → p.realMark t → y ∈ b.changes) ∧
    W f O ∧
    IsOpen O ∧ onSphere V = O ∩ half ∧ G ∈ T b u ∧
    restrictField V G = restrictField V (passageField p x f a) ∧
    ∃ n < u.length, (∀ i ∈ u.drop n, i.θ = θ-π) ∧
      let R := (Outward.result (dual p.K) b u G).state.past
      let C := (Outward.result (dual p.K) b (u.take n) G).state.past
      ∃ c ∈ unitInterval, ∃ q ∈ Icc c 1, ∃ w ∈ Icc q 1, R.part 0 c = C ∧
        (R.part q w).trace ⊆ O ∧ (R.part q w).map f = B.part l r ∧
        Calibrated f a B R (Ioo l r) (Ioo q w)

theorem pas_mir (hp : p.good) (hg : Reflects p x g) {W : SphereMap → Region → Prop} (hW : ∀ f O, W f O → W (fM f) (mirror ⁻¹' O))
    (h : Pas W (reflected p) (mS S (dual p.K)) (reverseDriver p x.1, g) (s.opp.θ+π) (X.map mirror) l r) : Pas W p S x (s.θ+π) X l r := by
  obtain ⟨U, f, a, b, u, O, V, G, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, n, hn, h15, c, hc, q, hq, w, hw, h16, h17, h18, h19⟩ := h
  have hU' : mirror '' U ⊆ half := by rintro _ ⟨z, hz, rfl⟩; exact (N5_4.mirror_mem_half_iff z).2 (h2 hz)
  have hch := chord_mir h1 fun h => pole_half (h2 h)
  have k1 := wk_of h1 h2 h3
  have k2 := wk_of hch hU' (inj_mir h3)
  have hA : Lift H (localCoord (fM f)) (aM a) := by
    have e : localCoord (fM f) = fun w => -star (localCoord f (-star w)) := funext (lc_fM f)
    rw [e]; exact N44_2Fin.lift_mir h4
  obtain ⟨t1, t2, t3⟩ := h13
  have hR := t3 u.length
  rw [List.take_length] at hR
  have hV : V ≤ hWin := fun z hz => by
    have h : pt z ∈ O ∩ half := h12 ▸ (⟨z, hz, rfl⟩ : pt z ∈ onSphere V)
    exact N17_2Chart.mem_half.1 h.2
  have hO : onSphere (rd V) = mirror ⁻¹' O ∩ half := by
    rw [rd_sphere, h12]
    ext z
    exact and_congr_right fun _ => N5_4.mirror_mem_half_iff z
  have hw0 : ((Outward.result (dual p.K) b u G).state.past.part q w).trace ⊆ closure half :=
    (N6_4Fin.trace_part_sub (hc.1.trans hq.1) hw.1 hw.2).trans t2
  refine ⟨mirror '' U, fM f, aM a, mst b, mP u, mirror ⁻¹' O, rd V, flip G, hch, hU', inj_mir h3, hA, mst_valid h5, mP_valid h6, mP_permits h7,
    fun y hy t ht hm => ?_, fun y t ht hm => ?_, hW f O h10, h11.preimage N3_2.continuous_mirror, hO, t1, ?_, n, by rwa [mP_len], fun i hi => ?_,
    c, hc, q, hq, w, hw, ?_, ?_, ?_, ?_⟩
  · obtain ⟨m1, m2⟩ := h8 (-y) (fun h => hy (N63_6Fin.mem_mst.2 h)) (-t) (fM_eq ht) fun h => hm (N72_6Fin.Cel.mark_mir h)
    have e : aM a (y : ℂ) = -a ((-y : ℝ) : ℂ) := by
      unfold aM; congr 2
      rw [show star (y : ℂ) = y from Complex.conj_ofReal y]; push_cast; rfl
    rw [e]
    refine ⟨(m1.comp (N43_3Fin.tendsto_sigma y)).neg, ?_⟩
    show -b.value (-y) = _
    rw [m2, N72_6Fin.Cel.cover_mir hp hm]
    show -(-p.coverHeight t - chi (dual p.K) * a ((-y : ℝ) : ℂ)) = _
    ring
  · exact N63_6Fin.mem_mst.2 (h9 (-y) (-t) (fM_eq ht) (mark_mir' hm))
  · rw [passage_mir hg k1 k2 h4.1 hA.1]
    exact restr_flip hV h14
  · rw [mP, ← List.map_drop] at hi
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hi
    show -m.θ = _
    rw [h15 m hm, opp_angle]; ring
  · show (Outward.result (dual p.K) (mst b) (mP u) (flip G)).state.past.part 0 c = (Outward.result (dual p.K) (mst b) ((mP u).take n) (flip G)).state.past
    rw [← mP_take, t3 n, hR, part_mir]
    exact congrArg mir h16
  · show ((Outward.result (dual p.K) (mst b) (mP u) (flip G)).state.past.part q w).trace ⊆ _
    rw [hR, part_mir, N9_4Fin.mir_trace, img_pre]
    exact preimage_mono h17
  · show ((Outward.result (dual p.K) (mst b) (mP u) (flip G)).state.past.part q w).map (fM f) = _
    rw [hR, part_mir]
    refine (N9_4Fin.mir_map hw0 h1.1.2).trans ?_
    refine (congrArg mir h18).trans ?_
    rw [mir_eq, part_mir, N8_4Fin.mir_mir]
  · show Calibrated (fM f) (aM a) X (Outward.result (dual p.K) (mst b) (mP u) (flip G)).state.past _ _
    rw [hR]
    rw [mir_eq] at h19
    exact cal_mir h19

end Mi

open Mi

/-- **Walks of the reflected pair are walks of the pair**, clear walks and those of the text. -/
theorem mirStep : MirStep := by
  intro p hp _ S hS
  have hk : flowing (dual p.K) := N47_2Fin.dual_flowing hp.1.1
  refine ⟨mS S (dual p.K), full_mS hk hS, fun x g hg s X _ _ l _ r _ => ⟨fun h => ?_, fun h => ?_⟩⟩
  · refine pas_mir (W := fun f O => ∀ y : ℝ, realPt y ∈ O → f (realPt y) ∈ frontier half) hp.1 hg (fun f O h y hy => ?_) h
    rw [fM_real]
    refine front_mir (h (-y) ?_)
    have h1 : mirror (realPt y) ∈ O := hy
    rwa [N8_4Fin.mirror_real] at h1
  · obtain ⟨U, f, a, b, u, O, V, G, h1, h2, h3, h4, h5, h6, h7, h8, h9, h⟩ := h
    obtain ⟨U, f, a, b, u, O, V, G, h1, h2, h3, h4, h5, h6, h7, h8, h9, -, h⟩ :=
      pas_mir (W := fun _ _ => True) hp.1 hg (fun _ _ _ => trivial) ⟨U, f, a, b, u, O, V, G, h1, h2, h3, h4, h5, h6, h7, h8, h9, trivial, h⟩
    exact ⟨U, f, a, b, u, O, V, G, h1, h2, h3, h4, h5, h6, h7, h8, h9, h⟩

end IGBlueprint.Lib.N72_8Fin

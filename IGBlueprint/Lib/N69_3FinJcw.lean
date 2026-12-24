import IGBlueprint.Lib.N69_3FinJty
import IGBlueprint.Lib.N69_3FinJmi
import IGBlueprint.Lib.N9_4FinMirB

/-!
# Node 69.3, `JunctStep`: from the local witness to the witness

**`carry_witness`**: a local witness for the last strand of the copy `i` and the first strand of the copy `i+1`, seen from the side of the joints, is a witness for the
two outward paths.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N69_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin (Geo)
open IGBlueprint.Lib.N69_2Fin (gapV gap_ne)
open IGBlueprint.Lib.N62_6Fin (localWitness witness)
open IGBlueprint.Lib.N62_6Fin.QC (chF)

theorem map_run_right (s : Side) (c : Curve) (t : ℝ) : (c.map s.toRight).run t = s.toRight (c.run t) := by
  cases s
  · show (c.map mirror).run t = mirror _
    rw [N1_1.map_eq_cmap N1_1.iso_mirror]; exact N1_3.run_cmap N1_1.iso_mirror c t
  · show (c.map id).run t = _; rw [N1_1.map_id]; rfl

theorem cont_right (s : Side) : Continuous s.toRight := by
  cases s
  exacts [N3_2.continuous_mirror, continuous_id]

theorem part_right (s : Side) (c : Curve) {t v : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ v) (h2 : v ≤ 1) : (c.map s.toRight).part t v = (c.part t v).map s.toRight := by
  rw [N60_4Fin.part_map h0 h1 h2 (cont_right s).continuousOn]
  exact N1_2.ofFun_congr fun u _ => map_run_right s c _

variable {a : Arrival} {i : ℕ} {C : SphereMap} {q S S' W W' : Curve}

/-- **From the local witness to the witness.** -/
theorem carry_witness (hz : N62_7Fin.Slit a.stem a.z a.x a.port a.seam) (hi : i ≠ a.index.natAbs) {A B : HeldStage} {F : EndChart} {r b : ℝ}
    (hC : Geo C q) (hS0 : S.start = pt 0) (hS : S.trace ⊆ closure half) (hS1 : S.finish = pole) (hSs : S.Simple)
    (hW : W = q.join (S.map C)) (hWs : W.Simple) (hWc : W.trace ⊆ closure half) (hWf : W.finish = pole)
    (hS0' : S'.start = pt 0) (hS' : S'.trace ⊆ closure half) (hSs' : S'.Simple) (hWs' : W'.Simple) (hWc' : W'.trace ⊆ closure half) (hW0' : W'.start = pt 0)
    {p v : ℝ} (hp : p ∈ Ioc (0:ℝ) 1) (hv : v ∈ Ioc (0:ℝ) 1) (e : W'.part 0 p = S'.part 0 v)
    (hA : A.X.path = S.map (jS a).toRight) (hB : B.X.path = S'.map (jS a).toRight)
    (hF : ∀ x ∈ EndChart.base r, (jS a).toRight (C ((jS a).toRight (F.f x))) = (chF (gp a i)).f x)
    (h : localWitness a (jS a) b r A B F (chQ a i)) : witness a (jS a) b (W.map (toO a i)) (W'.map (toO a (i+1))) := by
  obtain ⟨t, ht, s, hs, ⟨hX, -⟩, ⟨hY, -⟩, hw⟩ := h
  have hr : ∀ c : Curve, ContinuousOn (jS a).toRight c.trace := fun c => (cont_right _).continuousOn
  have htr : ∀ {c : Curve} {x : Sph}, c.trace ⊆ closure half → x ∈ c.trace → (jS a).toRight x ∈ closure half := fun h1 h2 => by
    cases jS a
    exacts [N3_2.mapsTo_mirror (h1 h2), h1 h2]
  -- the end
  have eX : (A.X.path.part t 1).map (a.place (jS a) ∘ translate (-a.width) ∘ F.inv r) = (S.part t 1).map (toO a i ∘ C) := by
    rw [hA, part_right _ _ ht.1.le ht.2.le le_rfl] at hX ⊢
    have hsub : (S.part t 1).trace ⊆ closure half := (N67_1Fin.part_sub ht.1.le ht.2.le le_rfl).trans hS
    have h1 : ((S.part t 1).map (jS a).toRight).map (toO a i ∘ C ∘ (jS a).toRight) = (S.part t 1).map (toO a i ∘ C) := by
      rw [N67_1Fin.map_map' (hr _) ?_]
      · refine N60_4Fin.map_congr fun x _ => ?_
        show toO a i (C ((jS a).toRight ((jS a).toRight x))) = _
        rw [right_right]; rfl
      · refine (toO_cont hz (gap_ne hz.mid)).comp (hC.cont.comp (cont_right _).continuousOn ?_) ?_
        · rintro _ ⟨x, hx, rfl⟩; rw [right_right]; exact hsub hx
        · rintro _ ⟨x, hx, rfl⟩
          show C ((jS a).toRight ((jS a).toRight x)) ∈ _
          rw [right_right]; exact hC.maps (hsub hx)
    rw [← h1]
    refine N60_4Fin.map_congr fun x hx => ?_
    have h2 := hX hx
    obtain ⟨y, hy, h3⟩ := h2
    obtain ⟨h4, h5⟩ := Classical.epsilon_spec (p := fun y => y ∈ EndChart.base r ∧ F.f y = x) ⟨y, hy, h3⟩
    show a.place (jS a) (translate (-(a.width:ℂ)) (F.inv r x)) = toO a i (C ((jS a).toRight x))
    have h6 := end_place hz.mid hi (F.inv r x)
    rw [Complex.ofReal_neg] at h6
    rw [h6]
    have h7 := hF _ (show F.inv r x ∈ EndChart.base r from h4)
    rw [show F.f (F.inv r x) = x from h5] at h7
    rw [show (chF (-((jS a).sign * gapV a i))).f (F.inv r x) = (chF (gp a i)).f (F.inv r x) from rfl, ← h7, right_right]
  -- the beginning
  have eY : (B.X.path.part 0 s).map (a.place (jS a) ∘ (chQ a i).inv r) = (S'.part 0 s).map (toO a (i+1)) := by
    rw [hB, part_right _ _ le_rfl hs.1.le hs.2.le] at hY ⊢
    have hsub : (S'.part 0 s).trace ⊆ closure half := (N67_1Fin.part_sub le_rfl hs.1.le hs.2.le).trans hS'
    have h1 : ((S'.part 0 s).map (jS a).toRight).map (toO a (i+1) ∘ (jS a).toRight) = (S'.part 0 s).map (toO a (i+1)) := by
      rw [N67_1Fin.map_map' (hr _) ?_]
      · refine N60_4Fin.map_congr fun x _ => ?_
        show toO a (i+1) ((jS a).toRight ((jS a).toRight x)) = _
        rw [right_right]
      · refine (toO_cont hz (gap_ne hz.mid)).comp (cont_right _).continuousOn ?_
        rintro _ ⟨x, hx, rfl⟩; rw [right_right]; exact hsub hx
    rw [← h1]
    refine N60_4Fin.map_congr fun x hx => ?_
    show a.place (jS a) ((chQ a i).inv r x) = toO a (i+1) ((jS a).toRight x)
    rw [start_place hz.mid, N62_6Fin.QC.inv_right (hY hx)]
  obtain ⟨r1, hr1, e1⟩ := way_tail hz hi hC hS0 hS hS1 hSs hW hWs hWc ⟨ht.1.le, ht.2⟩
  obtain ⟨⟨p', hp', s', hs', e2⟩, h2⟩ := way_head hz (Nat.succ_ne_zero i) hS0' hS' hSs' hWs' hWc' hp hv e
  obtain ⟨t', ht', e3⟩ := h2 s ⟨hs.1, hs.2.le⟩
  have hend : (W.map (toO a i)).finish = (W'.map (toO a (i+1))).start := by
    rw [N6_4Fin.finish_map_on hWc (toO_cont hz (gap_ne hz.mid)), N6_4Fin.start_map_on hWc' (toO_cont hz (gap_ne hz.mid)), hWf, hW0', toO_pole hz hi,
      toO_zero hz (Nat.succ_ne_zero i)]
  intro ε hε
  obtain ⟨y, h3, h4, h5⟩ := hw ε hε
  rw [eX, eY] at h5
  exact ⟨y, h3, h4, through_ends h5 hend hr1 e1 ht' e3 hp' hs' e2⟩

end IGBlueprint.Lib.N69_3Fin

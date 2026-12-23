import IGBlueprint.Lib.N63_1FinCar
import IGBlueprint.Lib.N63_1FinCap

/-!
# Node 63.1: the visits of the old shores

`oldStep`: at each visit of an old shore the arc of the side `s` follows an arm of the side `s` through this visit.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N63_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N50_2Fin (Inp Rays Cln Every hst lst)
open IGBlueprint.Lib.N28_4Fin (Nice crv)
open IGBlueprint.Lib.N62_8Fin (Sample Carrier Rigid Reads StageGoodD)

variable {d : Host} {s : Side}

theorem trl_real {P x : ℝ} {p : Sph} (h : translate (P : ℂ) p = realPt x) : p = realPt (x - P) :=
  trl_inj P (by rw [N7_3Fin.translate_realPt, h, sub_add_cancel])

theorem map_time {F : SphereMap} (hF : Continuous F) {c : Curve} {T : ℝ} (hT : T ∈ Ioo (0 : ℝ) 1) :
    ∃ T' ∈ Ioo (0 : ℝ) 1, (c.map F).run T = F (c.run T') := by
  obtain ⟨φ, h⟩ : ∃ φ, N17_3Fin.Clocked (c.map F) (F ∘ c.run) φ :=
    N17_3Fin.clocked_fun (hF.comp (N17_2Window.continuous_run c)).continuousOn
  have z0 : (0 : ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
  have z1 : (1 : ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
  obtain ⟨T', h1, h2⟩ := h.surj ⟨hT.1.le, hT.2.le⟩
  obtain ⟨u, hu, eu⟩ := h.surj z0
  obtain ⟨v, hv, ev⟩ := h.surj z1
  have e0 : φ 0 = 0 := le_antisymm ((h.mono z0 hu hu.1).trans eu.le) (h.maps z0).1
  have e1 : φ 1 = 1 := le_antisymm (h.maps z1).2 (ev.symm.le.trans (h.mono hv z1 hv.2))
  refine ⟨T', ⟨lt_of_le_of_ne h1.1 fun e => ?_, lt_of_le_of_ne h1.2 fun e => ?_⟩, by rw [← h2]; exact h.run T' h1⟩
  · rw [← e, e0] at h2; exact hT.1.ne h2
  · rw [e, e1] at h2; exact hT.2.ne' h2

/-- The map of the half-plane to the plane is conformal in the open half-plane. -/
theorem Fo_inj (S : N50_2Fin.Site d) (R : resolved d) (X : Sit d) (s : Side) : InjOn (localCoord (Fo d s)) H := by
  have hI := inc_shift (phi_inc S R) (pos (depth d) s)
  intro z hz w hw e
  have h1 : ∀ {z : ℂ}, z ∈ H → Fo d s (pt z) = pt (localCoord (Fo d s) z) := fun {z} hz => by
    obtain ⟨v, -, e⟩ := X.extV.1.2.2.1.mapsTo (hI.up (show pt z ∈ half from ⟨z, hz, rfl⟩))
    show _ = pt (value (Fo d s (pt z)))
    rw [show Fo d s (pt z) = d.V.chartAt d.u ((Phi d ∘ translate (pos (depth d) s : ℂ)) (pt z)) from rfl, ← e]; rfl
  have h2 : Fo d s (pt z) = Fo d s (pt w) := by rw [h1 hz, h1 hw, e]
  exact OnePoint.coe_injective (hI.inj ⟨z, hz, rfl⟩ ⟨w, hw, rfl⟩ (X.extV.1.2.2.1.injOn (hI.up ⟨z, hz, rfl⟩) (hI.up ⟨w, hw, rfl⟩) h2))

/-- **A visit of an old shore**, for one host. -/
theorem old_det {S : Set Sample} (hK : narrow d.K) (hRg : Rigid (dual d.K) S) (hRd : ∀ p ∈ S, Reads (dual d.K) p.1 p.2.2) (St : N50_2Fin.Site d)
    (R : resolved d) (X : Sit d) (hRy : Rys d) (hP : ∀ i i' s s', PairOk (dual d.K) S d.b.h (Pw d i s) (Pw d i' s'))
    (hF : ∃ arg, Lift H (localCoord (Fo d s)) arg ∧
      Fs d.K (depth d) s (field d) = coordField hWin (localCoord (Fo d s)) arg (chi (dual d.K)) (shift d.b.h (s.opp.θ * chi (dual d.K))))
    (hG : Sg d.K S s (depth d, field d)) (hC : Cvd (finalArc d s) (outD d) fun i => d.b.arm i s) (hs : active d s) {T : ℝ} (hT : T ∈ Ioo (0 : ℝ) 1)
    {e : Side} (he : (finalArc d s).run T ∈ old d e) : ∃ i, (finalArc d s).throughVisit T (outD d) (d.b.arm i s) := by
  have hk := dual_flow hK
  have hd := depths R
  have hs' : ft (depth d) s ≠ pole := hs
  obtain ⟨Xs, G, hXs⟩ := hG
  have G : StageGoodD (dual d.K) S (lau d.K (depth d) s) Xs (Fs d.K (depth d) s (field d)) := G
  have hXs : Xs.path = pre d.K (depth d) (field d) s := hXs
  set P := pos (depth d) s with hPd
  have hA : finalArc d s = Xs.path.map (translate (P : ℂ)) := by
    rw [finalArc_eq, hXs]; unfold arc; exact ite_eq_left hs'
  obtain ⟨x₀, hx₀, o1, o2⟩ := old_real hd (show (finalArc d s).run T ∈ (olS (depth d) e).openTrace from he)
  -- the time of the stage
  obtain ⟨T', hT', hT''⟩ : ∃ T' ∈ Ioo (0 : ℝ) 1, Xs.path.run T' = realPt (x₀ - P) := by
    obtain ⟨T', h1, h2⟩ := map_time (F := translate (P : ℂ)) (trl_cont P) (c := Xs.path) hT
    exact ⟨T', h1, trl_real (h2.symm.trans (by rw [← hA]; exact hx₀.symm))⟩
  have hpos := pos_ray hd hs'
  have hee : e = s ∨ e = s.opp := by cases e <;> cases s <;> simp [Side.opp]
  rcases hee with rfl | rfl
  · -- the old shore of its own side is not visited
    exfalso
    let J : Set ℝ := {y | 0 < e.opp.sign * y ∧ 0 < e.sign * (y + P)}
    have hso := sign_opp e
    have m0 : x₀ - P ∈ J := ⟨by have := o2 hs'; rw [hso]; linarith, by rw [sub_add_cancel]; exact o1⟩
    refine G.misses e.opp J 0 ⟨?_, ⟨⟨_, m0⟩, ?_⟩, fun y hy => hy.1, fun y hy => cum_self hK hd hs' hy.1 hy.2⟩ ?_ T' hT' ⟨_, m0, hT''.symm⟩
    · have c1 : Continuous fun y : ℝ => e.opp.sign * y := by fun_prop
      have c2 : Continuous fun y : ℝ => e.sign * (y + P) := by fun_prop
      exact (isOpen_lt continuous_const c1).inter (isOpen_lt continuous_const c2)
    · refine OrdConnected.isPreconnected ⟨fun a ha b hb c hc => ?_⟩
      obtain ⟨a1, a2⟩ := ha
      obtain ⟨b1, b2⟩ := hb
      obtain ⟨c1, c2⟩ := hc
      cases e <;> simp only [Side.sign, Side.opp] at a1 a2 b1 b2 <;> constructor <;> simp only [Side.sign, Side.opp] <;> linarith
    · unfold avoid; linarith [hk.2]
  · -- a contact with the wall
    obtain ⟨E, hE, hCR⟩ := hRy
    obtain ⟨arg, hL, hfld⟩ := hF
    obtain ⟨D, c1, c2, c3, c4, c5, c6⟩ := cap_old hK St R X (hE d.j) hs' o1 o2 hL
    have hlc : ∀ i, d.b.arm i s = crv (N28_4Fin.pos (E i s) (d.b.label i)) (d.b.label i) := fun i => by
      obtain ⟨nE, n, hn⟩ := hE i s
      show planeBranch _ (d.b.ray i s) = _
      rw [hn]; exact N48_1Fin.branch_eq nE n
    have hlc' : (fun i => d.b.arm i s) = fun i => crv (N28_4Fin.pos (E i s) (d.b.label i)) (d.b.label i) := funext hlc
    rw [hlc'] at hC
    have htr : D.transports (U := ⊤) (dual d.K) s.opp.θ d.b.h ⟨lau d.K (depth d) s, 0, Fs d.K (depth d) s (field d), Xs⟩ := by
      refine ⟨c6, ?_⟩
      show restrictField D.cap (Fs d.K (depth d) s (field d)) = _
      rw [c1, c2, hfld]
      exact N21_2.restrictField_pullAdd (U := ⊤) (V := hWin) c4 (fun z hz => (differentiableAt_of_deriv_ne_zero (hL.2 z hz).1).differentiableWithinAt)
        (Fo_inj St R X s) (fun _ _ => mem_univ _) (continuousOn_const.mul hL.1) _
    obtain ⟨i, hi⟩ := arc_thr hk hRg hRd G (a := Pw d d.j s.opp) (b := fun i => Pw d i s) (θ := s.opp.θ) (h := d.b.h)
      (fun i => by obtain ⟨nE, n, hn⟩ := hE i s; exact Pw_facts nE hn) (fun i => hP d.j i s.opp s) (fun i => (hE i s).1.ridge _)
      (fun i i' a b hab => hCR i i' s a b hab) (by linarith [hk.2]) c5 htr (P := P) (Ψ := outD d) (by rw [c1]; rfl) hA hC hT c3
      (by rw [sub_add_cancel]; exact hx₀.symm)
    exact ⟨i, by rw [hlc i]; exact hi⟩

/-- **Step `OldStep`.** -/
theorem oldStep : OldStep := by
  intro I K z L R hK hR
  have h0 : ∀ K, ∃ S : Set Sample, narrow K → Carrier (dual K) S ∧ Rigid (dual K) S ∧ ∀ p ∈ S, Reads (dual K) p.1 p.2.2 := fun K => by
    by_cases h : narrow K
    · obtain ⟨S, h1⟩ := N62_8Fin.rigidStep (dual_flow h); exact ⟨S, fun _ => h1⟩
    · exact ⟨∅, fun h' => absurd h' h⟩
  choose S hS using h0
  filter_upwards [host_cvd I K z L R hK hR, stg_host I (S := S) (fun K hK => (hS K hK).1) K z L R hK hR, fld_host I K z L R hK hR, rys_host K z L R hK hR,
    pair_host (S := S) (fun K hK => (hS K hK).1) K z L R hK hR, N50_2Fin.siteStep I K z L R hK hR, sitStep I K z L R hK hR,
    N50_2Fin.resStep I K z L R hK hR] with h a1 a2 a3 a4 a5 a6 a7 a8 i j hc s hs T hT e he
  have b1 : N50_2Fin.Site (hst K z L R h i j) := a6 i j hc
  have b2 : resolved (hst K z L R h i j) := a8 i j hc
  have b3 : Sit (hst K z L R h i j) := a7 i j hc
  have b4 : Rys (hst K z L R h i j) := a4 i j hc
  have b5 := a5 i j hc
  have b6 := a3 i j hc s
  have b7 := a2 i j hc s hs
  have b8 := a1 i j hc s
  have b9 := hS K hK
  exact old_det (d := hst K z L R h i j) (s := s) (S := S K) hK b9.2.1 b9.2.2 b1 b2 b3 b4 b5 b6 b7 b8 hs hT he

end IGBlueprint.Lib.N63_1Fin

import IGBlueprint.Lib.N48_1FinDefs
import IGBlueprint.Lib.N48_1FinTurn
import IGBlueprint.Lib.N48_1FinSame

/-!
# Node 48.1: the block in a disk of the past

A disk of the past of `h` is a disk of the future of `swp k h` on another sheet. `unsigned_dl`: the field of the lens on another sheet.
`lensEq_of`: the filling is the contour in each disk of the future. `blockStep`: the first clause.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N48_1Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N32_3Fin (ctr Smp id_law)
open IGBlueprint.Lib.N34_5Fin (wls Geo Sites Open34_4)
open IGBlueprint.Lib.N36_2Fin (dl swp law_swp measurable_swp Fit fld trv LensEq project_dl physical_dl chartAt_dl scaled_dl liftMap_dl)

variable {k : ℝ} {z : ℂ} {l : Lens}

theorem window_dl (l : Lens) (j : ℤ) (z : ℂ) : (dl l j).window z = l.window z := by
  unfold Lens.window; rw [physical_dl]

theorem traversal_dl (l : Lens) (j : ℤ) (z : ℂ) (a : Curve) : (dl l j).traversalOf z a = l.traversalOf z a := by
  unfold Lens.traversalOf Lens.inCoordinates Lens.block Lens.hits
  rw [window_dl, chartAt_dl]

/-- The additive term of the field of a lens. -/
theorem corr_cont (hv : l.valid) (p : Seed) : ContinuousOn (fun z => 0 * p.σ - (p.A + p.σ) * (l.liftMap z).im -
    p.b * (l.liftMap z).re - p.σ * l.argument z) H := by
  have h1 := (N34_5FinDsk.lift_conf hv).1.continuousOn
  exact ((continuousOn_const.sub (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn h1))).sub
    (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn h1))).sub
      (continuousOn_const.mul (N34_5FinDsk.arg_lens hv).1)

/-- **The field of the lens on another sheet.** -/
theorem unsigned_dl (hk : flowing k) (hv : l.valid) (hL : N29_7Fin.LiftOK l) (hi : InjOn l.project H) (j : ℤ) (h : PlaneField) (c : ℝ) :
    (dl l j).unsigned k z (shift h (c + j * (sd k).r)) = shift (l.unsigned k z h) c := by
  have hd : DifferentiableOn ℂ l.project H := (N34_5FinDsk.lift_conf hv).1.cexp
  have harg : ∀ y ∈ H, (dl l j).argument y = l.argument y := fun y _ => rfl
  obtain ⟨e1, e2, e3⟩ := N34_5FinDsk.seed_flow k hk.1
  have hm : moveField ⊤ z 0 (shift h (c + j * (sd k).r)) = shift (moveField ⊤ z 0 h) (c + j * (sd k).r) := by
    refine N25_2.fld_ext fun φ => ?_
    rw [N28_2Fin.moveField_apply (maps_top z), N25_2Pin.shift_apply, N25_2Pin.shift_apply, N28_2Fin.moveField_apply (maps_top z),
      N28_2Fin.mass_bk]
    ring
  unfold Lens.unsigned Lens.field
  rw [hm, project_dl]
  have h1 := PlaneTurn.pullAdd_shift (U := ⊤) (V := hWin) hd hi (fun _ _ => mem_univ _) (corr_cont hv (sd k)) (c + j * (sd k).r)
    (j * (sd k).r) (g' := fun y => 0 * (sd k).σ - ((sd k).A + (sd k).σ) * ((dl l j).liftMap y).im -
      (sd k).b * ((dl l j).liftMap y).re - (sd k).σ * (dl l j).argument y) (fun y hy => ?_) (moveField ⊤ z 0 h)
  · rw [add_sub_cancel_right] at h1
    exact h1
  · show _ = _ - _
    have e4 : ((dl l j).liftMap y).im = (l.liftMap y).im + j * (2 * π) := by
      rw [liftMap_dl hL (N29_7Fin.H_sub hy)]
      unfold deck
      rw [Complex.add_im]
      congr 1
      rw [show (fullTurn : ℂ) * (j : ℂ) * Complex.I = ((fullTurn * j : ℝ) : ℂ) * Complex.I by push_cast; rfl, Complex.im_ofReal_mul,
        Complex.I_im]
      show 2 * π * _ * 1 = _; ring
    beta_reduce
    rw [e4, harg y hy, e1, e2, e3, sd_r hk]
    ring

/-- A list for the half-plane (the proof is the one of `N36_2FinAsm`, which this file does not import). -/
theorem exists_inHalf : ∃ q : SeedList, inHalf q := by
  obtain ⟨z, hz, -⟩ := N34_5Fin.exists_sites (fun _ => 0) 0
  set A : Set ℂ := H ∩ range z with hA
  have hd : H ⊆ closure A := hz.dense.1.open_subset_closure_inter N29_7Fin.H_open
  have hc : A.Countable := (countable_range z).mono inter_subset_right
  have hi : A.Infinite := fun hf => by
    rw [hf.isClosed.closure_eq] at hd
    refine (infinite_range_of_injective (f := fun n : ℕ => ((n : ℂ) + 1) * Complex.I) fun a b h => ?_) (hf.subset ?_)
    · simpa using h
    · rintro _ ⟨n, rfl⟩
      refine hd ?_
      show 0 < (((n : ℂ) + 1) * Complex.I).im
      simp; positivity
  have := hc.to_subtype
  have := hi.to_subtype
  obtain ⟨e⟩ := nonempty_equiv_of_countable (α := ℕ) (β := A)
  have hr : range (fun n => (e n : ℂ)) = A := by
    rw [show (fun n => (e n : ℂ)) = Subtype.val ∘ e from rfl, e.surjective.range_comp, Subtype.range_coe]
  exact ⟨fun n => e n, ⟨by rw [hr]; exact inter_subset_left, by rw [hr]; exact hd⟩, Subtype.val_injective.comp e.injective⟩

/-- **The filling is the contour in each disk of the future.** -/
theorem lensEq_of {K : ℝ} (hK : 4 < K) {G : HGraph} (hG : continuedOrder K G) : LensEq K G := by
  intro z L R h
  have hk := N36_2Fin.flw hK
  obtain ⟨q, L', R', i, hq, hT, rfl, rfl, rfl⟩ := N36_2Fin.exists_list hk h
  obtain ⟨p, hp⟩ := exists_inHalf
  have W : WholeTrees (dual K) (plaw (sd (dual K))) q id (fun x i => L' i x) (fun x i => R' i x) :=
    ⟨hq.dense, ⟨hk, (hT 0).1.1, isProb_plaw (good hk), by rw [N36_2Fin.per hk]; exact id_law _, fun i => (hT i).1.2.2⟩,
      ⟨hk, (hT 0).1.1, isProb_plaw (good hk), by rw [N36_2Fin.per hk]; exact id_law _, fun i => (hT i).2.2.2⟩⟩
  filter_upwards [hG _ q id _ _ W i p hp] with x h2 l hl
  exact (h2 l hl.1 hl.2).1

theorem dual_wide {K : ℝ} (hK : narrow K) : 2 < dual K := by
  unfold dual
  rw [lt_div_iff₀ (by linarith [hK.1])]; linarith [hK.2]

/-- What the first clause and the conditional law need at a field: the disks of the past of `h` are disks of the future of `swp k h`. -/
structure Past (K : ℝ) (G : HGraph) (z : ℂ) (L R : PlaneField → Ray) (h : PlaneField) : Prop where
  turn : Turn (dual K) z L R h
  disks : ∀ e, (ctr (dual K) h).onDisks (dual K) (wls (L h) (R h)) z e
  disks' : ∀ e, (ctr (dual K) (swp (dual K) h)).onDisks (dual K) (wls (L (swp (dual K) h)) (R (swp (dual K) h))) z e
  eq : ∀ l, Fit (dual K) (L (swp (dual K) h)) (R (swp (dual K) h)) l →
    trv (dual K) z l (swp (dual K) h) = G (fld (dual K) z L l (swp (dual K) h))

theorem past_ae (h4 : Open34_4) {K : ℝ} (hK : narrow K) {G : HGraph} (hG : continuedOrder K G) {L R : PlaneField → Ray}
    (h : N36_2Fin.Two (dual K) z L R) : ∀ᵐ x ∂plaw (sd (dual K)), Past K G z L R x := by
  have hk := N36_2Fin.flw hK.1
  have h1 := (h4 _ (plaw (sd (dual K))) z id L R (dual_wide hK) hk.2 (isProb_plaw (good hk)) h.1 h.2).1
  have h2 := h1.and (lensEq_of hK.1 hG z L R h)
  rw [← law_swp hk] at h2
  filter_upwards [turn_ae hk h.1 h.2, h1, ae_of_ae_map (measurable_swp hk).aemeasurable h2] with x a b c
  exact ⟨a, b.2, c.1.2, c.2⟩

/-- **One disk of the past**: on another sheet it is a disk of the future of the field with the exchanged colors. The sheet and the
constant of the section depend on the walls only. -/
theorem Past.lens {K : ℝ} (hK : narrow K) {G : HGraph} {L R : PlaneField → Ray} {h : PlaneField} (p : Past K G z L R h) :
    ∃ N : ℤ, (wls (L h) (R h)).2.groundIndex = -N ∧
      wallSection (dual K) L id (swp (dual K) h) = shift (wallSection (dual K) L id h) (π * chi (dual K) + ((-N - 1 : ℤ) : ℝ) * (sd (dual K)).r) ∧
      wls (L (swp (dual K) h)) (R (swp (dual K) h)) = N36_2Fin.flp (wls (L h) (R h)) ∧
      wls (L h) (R h) = N36_2Fin.flp (wls (L (swp (dual K) h)) (R (swp (dual K) h))) ∧
      ∀ l : Lens, l.atWalls (dual K) (wls (L h) (R h)) .left → l.scaled →
        Fit (dual K) (L (swp (dual K) h)) (R (swp (dual K) h)) (dl l (-N - 1)) ∧
          l.lowerField (dual K) z (wallSection (dual K) L id h) =
            signedIn (dual K) ((dl l (-N - 1)).unsigned (dual K) z (wallSection (dual K) L id (swp (dual K) h))) ∧
          l.lowerBlock z (ctr (dual K) h) = pairG K G (l.lowerField (dual K) z (wallSection (dual K) L id h)) := by
  have hk := N36_2Fin.flw hK.1
  obtain ⟨A, B, N, nA, nB, w1, w2, sec⟩ := p.turn.walls
  refine ⟨N, by rw [w1]; exact N29_7Fin.groundIndex_sequence nB N, sec, ?_, ?_, fun l hl hs => ?_⟩
  · rw [w1, w2]
    refine Prod.ext (N29_7Fin.ground_sequence nB N).symm ?_
    show _ = Ray.addIndex A.sequence (Ray.groundIndex _ - 1)
    rw [N29_7Fin.groundIndex_sequence nB, PlaneTurn.sequence_addIndex]
  · rw [w1, w2]
    refine Prod.ext (N29_7Fin.ground_sequence nA (-N - 1)).symm ?_
    show _ = Ray.addIndex B.sequence (Ray.groundIndex _ - 1)
    rw [N29_7Fin.groundIndex_sequence nA, PlaneTurn.sequence_addIndex, show -(-N - 1) - 1 = N by ring]
  have hl' : (dl l (-N - 1)).atWalls (dual K) (wls (L (swp (dual K) h)) (R (swp (dual K) h))) .right := by
    rw [w2]
    refine N36_2Fin.right_of_left (d := -N) nA nB ?_
    rw [neg_neg, ← w1]; exact hl
  have hF : Fit (dual K) (L (swp (dual K) h)) (R (swp (dual K) h)) (dl l (-N - 1)) := ⟨hl', scaled_dl.2 hs⟩
  -- the lens itself
  have hinc := hl.1
  have ax : ∀ {E : PlaneRay} (hE : Nice E) (θ : ℝ) (n i : ℤ), N29_1.ProperLine (sheets (sd (dual K)) θ (E.addIndex n).sequence i).pos :=
    fun hE θ n i => by rw [N34_5Fin.sheet_pos hE]; exact properLine hE _
  have hLO : N29_7Fin.LiftOK l := by
    have h1 := hinc
    rw [w1, show A.sequence = (A.addIndex 0).sequence by rw [N26_1Fin.addIndex_zero]] at h1
    exact (N29_7Fin.exists_walls (ax nA _ _ _) (ax nB _ _ _) h1.1 h1.2.2).1
  have hin : InjOn l.project H := by
    have h1 := (p.disks .left).1.injOn
    intro x hx y hy hxy
    have sub : points l.dom ⊆ (incidentPair (dual K) (wls (L h) (R h)) .left).1.gapRegion
        (incidentPair (dual K) (wls (L h) (R h)) .left).2 := by
      obtain ⟨v, -, e⟩ := hinc.2.1
      rw [e]; exact connectedComponentIn_subset _ _
    refine hLO.inj (N29_7Fin.H_sub hx) (N29_7Fin.H_sub hy) (h1 (sub (hLO.maps hx)) (sub (hLO.maps hy)) ?_)
    show Complex.exp (l.liftMap x) + z = Complex.exp (l.liftMap y) + z
    rw [show Complex.exp (l.liftMap x) = Complex.exp (l.liftMap y) from hxy]
  have hfld : l.lowerField (dual K) z (wallSection (dual K) L id h) =
      signedIn (dual K) ((dl l (-N - 1)).unsigned (dual K) z (wallSection (dual K) L id (swp (dual K) h))) := by
    rw [sec, unsigned_dl hk hinc.1 hLO hin]; rfl
  refine ⟨hF, hfld, ?_⟩
  rw [hfld, pair_in, rev_exchange]
  have h5 := p.eq _ hF
  unfold trv at h5
  rw [traversal_dl, p.turn.left] at h5
  show ((l.traversalOf z ((ctr (dual K) h).side z .left).rev).rev).map exchange = _
  rw [h5]; rfl

/-- **The first clause.** -/
theorem blockStep : BlockStep := by
  intro h4 K G hK hG z L R h
  filter_upwards [past_ae h4 hK hG.2.2 h] with x p l hl hs
  obtain ⟨N, -, -, -, -, H⟩ := p.lens hK
  exact ⟨((p.disks .left).2.2 l hl).2.2.2, (H l hl hs).2.2⟩

end IGBlueprint.Lib.N48_1Fin

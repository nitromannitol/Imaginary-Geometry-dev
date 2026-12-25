import IGBlueprint.Lib.N72_8FinMirGeo
import MoT.S13XA
import MoT.S13C0
import MoT.S12GB

/-!
# 13.X, part B: walls, pieces and lists of pieces in the mirror

`mP`: the mirrored piece, with the two banks exchanged. `mD_of`: the mirrored list is a list of the pieces of the mirrored chain on the other side.
The order of a list is read on the left wall; `order_iff` says that it is the same on the right wall.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S13X

open MoT.Anc MoT.S13C0
open IGBlueprint.Lib.N72_8Fin.Mi (fM lc_fM)
open IGBlueprint.Lib.N5_3Fin (Good)

variable {γ : ℝ}

/-! ## Curves -/

theorem opp_opp (s : Side) : s.opp.opp = s := by cases s <;> rfl
theorem sign_opp (s : Side) : s.opp.sign = -s.sign := by cases s <;> simp [Side.opp, Side.sign]
theorem mir_mir (c : Curve) : (c.map mirror).map mirror = c := N15_5.mirror_invol_curve c
theorem mir_run (c : Curve) (t : ℝ) : (c.map mirror).run t = mirror (c.run t) := by
  rw [N1_1.map_eq_cmap N1_1.iso_mirror]; exact N1_3.run_cmap N1_1.iso_mirror c t
theorem mir_good {c : Curve} (h : Good c) : Good (c.map mirror) := ⟨N15_5.mirror_simple h.1, N15_5.mirror_halfChord h.2⟩
theorem mir_real (x : ℝ) : mirror (realPt x) = realPt (-x) := N5_4.mirror_realPt x
theorem mir_inj {x y : Sph} : mirror x = mirror y ↔ x = y := N72_8Fin.Mi.mirror_inj.eq_iff
theorem fM_fM (F : SphereMap) : fM (fM F) = F := by
  funext x
  show mirror (mirror (F (mirror (mirror x)))) = F x
  rw [N1_1.mirror_mirror, N1_1.mirror_mirror]

theorem ray_mir (s : Side) : (rayCurve s).map mirror = rayCurve s.opp := by
  rw [rayCurve_ofFun, rayCurve_ofFun, N1_1.map_eq_cmap N1_1.iso_mirror, ← N1_1.ofFun_comp N1_1.iso_mirror (N14_1.continuousOn_rayFun s)]
  congr 1
  funext t
  simp only [Function.comp, N14_1.rayFun]
  split_ifs
  · rw [mir_real, sign_opp]; congr 1; ring
  · exact N1_1.mirror_pole

/-- The mirrored curves of a bead. -/
def mF {n : ℕ} (c : Fin n → Curve) : Fin n → Curve := fun i => (c i).map mirror

theorem mF_mF {n : ℕ} (c : Fin n → Curve) : mF (mF c) = c := funext fun i => mir_mir (c i)

theorem walls_mir (s t : Side) (c : Fin 1 → Curve) : walls (sideOf s.opp) (mF c) t.opp = (walls (sideOf s) c t).map mirror := by
  cases s <;> cases t
  · exact (ray_mir .left).symm
  · rfl
  · rfl
  · exact (ray_mir .right).symm

/-! ## Pieces -/

/-- The mirrored piece. -/
def mP (p : Piece) : Piece := ⟨mirror '' p.U, fM p.F, fun s => p.a s.opp, fun s => p.b s.opp, fun s => p.u s.opp⟩

theorem mirror_image_image (U : Region) : mirror '' (mirror '' U) = U := by
  rw [image_image]; simp only [N1_1.mirror_mirror, image_id']

theorem mP_mP (p : Piece) : mP (mP p) = p := by
  obtain ⟨U, F, a, b, u⟩ := p
  simp only [mP, mirror_image_image, fM_fM, opp_opp]

theorem comp_mir {A : Region} {U : Region} (h : IsComp A U) : IsComp (mirror '' A) (mirror '' U) := by
  obtain ⟨z, hz, rfl⟩ := h
  exact ⟨mirror z, mem_image_of_mem _ hz, N5_4.mirrorHomeo.image_connectedComponentIn hz⟩

theorem sub_half {A : Side → Curve} {p : Piece} (hp : IsPiece half A p) : p.U ⊆ half := by
  obtain ⟨z, -, e⟩ := hp.1
  rw [e]; exact (connectedComponentIn_subset _ _).trans sdiff_subset

theorem pole_notMem {A : Side → Curve} {p : Piece} (hp : IsPiece half A p) : pole ∉ p.U :=
  fun h => N72_8Fin.Mi.pole_half (sub_half hp h)

theorem piece_mir {A A' : Side → Curve} (hA : ∀ t : Side, A' t.opp = (A t).map mirror) {p : Piece} (hp : IsPiece half A p) :
    IsPiece half A' (mP p) := by
  have hA' : ∀ t, A' t = (A t.opp).map mirror := fun t => by rw [← hA, opp_opp]
  refine ⟨?_, fun s => ?_⟩
  · have h := comp_mir hp.1
    have e : mirror '' (half \ ((A .left).trace ∪ (A .right).trace)) = half \ ((A' .left).trace ∪ (A' .right).trace) := by
      have e1 : mirror '' half = half := by rw [N72_8Fin.Mi.img_pre]; exact N5_4.preimage_mirror_half
      rw [image_sdiff N72_8Fin.Mi.mirror_inj, image_union, e1, hA', hA', N15_5.trace_mirror, N15_5.trace_mirror, union_comm]
      rfl
    rwa [e] at h
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hp.2 s.opp
    have h1' : ChordChart p.F p.U (p.F (pt 0)) (p.F pole) := ⟨h1.1, rfl, rfl⟩
    have h9 := N72_8Fin.Mi.chord_mir h1' (pole_notMem hp)
    refine ⟨⟨h9.1, ?_, ?_⟩, h2, h3, h4, h5, h6, h7, fun x hx => ?_⟩
    · show mirror (p.F (mirror (pt 0))) = _
      rw [N15_5.mirror_zero, h1.2.1, hA', mir_run]; rfl
    · show mirror (p.F (mirror pole)) = _
      rw [N1_1.mirror_pole, h1.2.2, hA', mir_run]; rfl
    · show mirror (p.F (mirror (realPt (s.sign * x)))) = _
      rw [mir_real, show -(s.sign * x) = s.opp.sign * x by rw [sign_opp]; ring, h8 x hx, hA', mir_run]; rfl

/-- The chart of a piece, in the plane. -/
theorem piece_conf {A : Side → Curve} {p : Piece} (hp : IsPiece half A p) : Conf (localCoord p.F) hWin hWin := by
  obtain ⟨-, d1, b1⟩ := chart_fin (hp.2 .left).1 (pole_notMem hp)
  exact ⟨d1, b1.injOn, fun z hz => by
    obtain ⟨w, hw, e⟩ := sub_half hp (b1.mapsTo hz)
    exact OnePoint.coe_injective e ▸ hw⟩

theorem lc_mir (F : SphereMap) : localCoord (fM F) = mC (localCoord F) := funext fun z => lc_fM F z

/-- The field of the mirrored piece. -/
theorem field_mir {F : SphereMap} (hF : Conf (localCoord F) hWin hWin) (h : HField) :
    chg γ hWin (localCoord (fM F)) (flip h) = flip (chg γ hWin (localCoord F) h) := by
  refine Mir.ext mi_half ?_ (mir_flip _)
  have h1 := Mir.chg (γ := γ) mi_half mi_half (mir_flip h) (mC_conf mi_half mi_half hF)
  have e : mC (mC (localCoord F)) = localCoord F := by funext z; simp only [mC, sg_sg]
  rwa [e, ← lc_mir] at h1

/-! ## The order on the two walls -/

theorem run_zero_ray (s : Side) : (rayCurve s).run 0 = pt 0 := by
  obtain ⟨ψ, hψ, h⟩ := N29_7Fin.run_ofFun (N14_1.continuousOn_rayFun s) (rayFun_inj s)
  have e : (rayCurve s).start = pt 0 := by
    rw [rayCurve_ofFun, N1_1.ofFun_eq_rawOf (N14_1.continuousOn_rayFun s), N4_3Rep.start_ofRaw]
    show N14_1.rayFun s 0 = pt 0
    simp [N14_1.rayFun, realPt]
  exact e

/-- On a ray the points are at the distances `y t`, strictly increasing from `0`. -/
theorem ray_dist (s : Side) : ∃ y : ℝ → ℝ, StrictMonoOn y (Ico 0 1) ∧ ∀ t ∈ Ico (0 : ℝ) 1, 0 ≤ y t ∧ (rayCurve s).run t = realPt (s.sign * y t) := by
  obtain ⟨y, my, hy⟩ := ray_run s
  refine ⟨fun t => if t = 0 then 0 else y t, fun t ht u hu htu => ?_, fun t ht => ?_⟩
  · have hu0 : 0 < u := ht.1.trans_lt htu
    by_cases h : t = 0
    · simp only [h, ite_true, hu0.ne', ite_false]; exact (hy u ⟨hu0, hu.2⟩).1
    · simp only [h, hu0.ne', ite_false]
      exact my ⟨lt_of_le_of_ne ht.1 (Ne.symm h), ht.2⟩ ⟨hu0, hu.2⟩ htu
  · by_cases h : t = 0
    · simp only [h, ite_true, mul_zero]; exact ⟨le_rfl, run_zero_ray s⟩
    · simp only [h, ite_false]
      have := hy t ⟨lt_of_le_of_ne ht.1 (Ne.symm h), ht.2⟩
      exact ⟨this.1.le, this.2⟩

/-- A chord meets the points at the distances `Y`, `Y'` on one ray in the order of the distances; the root is included. -/
theorem chord_dist {c : Curve} (hc : Good c) {s : Side} {Y Y' u u' : ℝ} (hY : 0 ≤ Y) (hY' : 0 ≤ Y') (hu : u ∈ Icc (0 : ℝ) 1) (hu' : u' ∈ Icc (0 : ℝ) 1)
    (e : c.run u = realPt (s.sign * Y)) (e' : c.run u' = realPt (s.sign * Y')) : u < u' ↔ Y < Y' := by
  have h0 : c.run 0 = pt 0 := hc.2.1
  have key : ∀ {Y u : ℝ}, u ∈ Icc (0 : ℝ) 1 → c.run u = realPt (s.sign * Y) → (u = 0 ↔ Y = 0) := by
    intro Y u hu e
    constructor
    · rintro rfl
      rw [h0] at e
      have h1 : (0 : ℂ) = ((s.sign * Y : ℝ) : ℂ) := OnePoint.coe_injective e
      have h2 : s.sign * Y = 0 := by exact_mod_cast h1.symm
      cases s <;> simpa [Side.sign] using h2
    · rintro rfl
      refine hc.1 hu ⟨le_rfl, zero_le_one⟩ ?_
      show c.run u = c.run 0
      rw [e, h0, mul_zero]; rfl
  rcases hY.eq_or_lt with h | h
  · have hu0 : u = 0 := (key hu e).2 h.symm
    rw [hu0, ← h, hu'.1.lt_iff_ne, hY'.lt_iff_ne]
    exact not_congr ⟨fun k => ((key hu' e').1 k.symm).symm, fun k => ((key hu' e').2 k.symm).symm⟩
  rcases hY'.eq_or_lt with h' | h'
  · have hu0 : u' = 0 := (key hu' e').2 h'.symm
    rw [hu0, ← h']
    exact iff_of_false (not_lt.2 hu.1) (not_lt.2 hY)
  · have a1 := ray_mem s h
    have a2 := ray_mem s h'
    rw [S12G.order_contacts hc s _ a1.1 _ a2.1 u hu u' hu' e e', a1.2, a2.2]

theorem time_mem {A : Side → Curve} {p : Piece} (hp : IsPiece half A p) (s : Side) : p.a s ∈ Ico (0 : ℝ) 1 :=
  ⟨(hp.2 s).2.1, (hp.2 s).2.2.1.trans_le (hp.2 s).2.2.2.1⟩

/-- **The order of two pieces is the same on the two walls.** -/
theorem order_iff {c : Fin 1 → Curve} (hc : Good (c 0)) {s : Side} {p q : Piece} (hp : IsPiece half (walls (sideOf s) c) p)
    (hq : IsPiece half (walls (sideOf s) c) q) : p.a .left < q.a .left ↔ p.a .right < q.a .right := by
  obtain ⟨y, my, hy⟩ := ray_dist s
  have h1 : walls (sideOf s) c s = rayCurve s := by cases s <;> rfl
  have h2 : walls (sideOf s) c s.opp = c 0 := by cases s <;> rfl
  have hm : ∀ {p : Piece}, IsPiece half (walls (sideOf s) c) p → (c 0).run (p.a s.opp) = realPt (s.sign * y (p.a s)) := fun {p} hp => by
    rw [← (hy _ (time_mem hp s)).2, ← h1, ← h2]
    exact (hp.2 s.opp).1.2.1.symm.trans (hp.2 s).1.2.1
  have key : p.a s < q.a s ↔ p.a s.opp < q.a s.opp := by
    rw [chord_dist hc (hy _ (time_mem hp s)).1 (hy _ (time_mem hq s)).1 (Ico_subset_Icc_self (time_mem hp _))
      (Ico_subset_Icc_self (time_mem hq _)) (hm hp) (hm hq), my.lt_iff_lt (time_mem hp s) (time_mem hq s)]
  cases s
  · exact key
  · exact key.symm

/-! ## Lists -/

/-- The mirrored chain with one curve in each bead. -/
def mQ (p : Dec hWin 1) : Dec hWin 1 := (flip p.1, mF p.2)
def mR (r : RawChain (Dec hWin 1)) : RawChain (Dec hWin 1) := r.map mQ

/-- The mirrored list. -/
def mD (d : CutData) : CutData := ⟨d.idx, fun m => mP (d.piece m), d.out.map flip⟩

theorem map_some {X Y : Type} {f : X → Y} {r : RawChain X} {i : ℕ} {l : ℝ} {y : Y} (h : r.map f i = some (l, y)) :
    ∃ x, r i = some (l, x) ∧ f x = y := by
  simp only [RawChain.map, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨⟨l', x⟩, h1, rfl, h2⟩ := h
  exact ⟨x, h1, h2⟩

theorem map_isSome {X Y : Type} (f : X → Y) (r : RawChain X) (i : ℕ) : (r.map f i).isSome = (r i).isSome := by simp [RawChain.map]

theorem map_lab {X Y : Type} (f : X → Y) (r : RawChain X) (i : ℕ) : lab (r.map f) i = lab r i := by
  show (((r i).map _).map _).getD 0 = ((r i).map _).getD 0
  cases r i <;> rfl

theorem map_invol {X : Type} {f : X → X} (hf : ∀ x, f (f x) = x) (r : RawChain X) : (r.map f).map f = r := by
  funext i
  show ((r i).map _).map _ = r i
  rcases r i with _ | ⟨l, x⟩
  · rfl
  · simp [hf]

theorem mQ_mQ (p : Dec hWin 1) : mQ (mQ p) = p := Prod.ext (flip_flip _) (mF_mF _)
theorem mR_mR (r : RawChain (Dec hWin 1)) : mR (mR r) = r := map_invol mQ_mQ r
theorem mD_mD (d : CutData) : mD (mD d) = d := by
  obtain ⟨i, p, o⟩ := d
  simp only [mD, mP_mP, map_invol flip_flip]

/-- The curves of all beads are simple chords. -/
def GoodC (r : RawChain (Dec hWin 1)) : Prop := ∀ i l h c, r i = some (l, h, c) → Good (c 0)

theorem goodC_mir {r : RawChain (Dec hWin 1)} (h : GoodC r) : GoodC (mR r) := fun i l h' c e => by
  obtain ⟨⟨h0, c0⟩, h1, h2⟩ := map_some e
  obtain ⟨-, rfl⟩ := Prod.mk.inj h2
  exact mir_good (h i l h0 c0 h1)

/-- **Lists of pieces go to lists of pieces**, on the other side. -/
theorem mD_of {r : RawChain (Dec hWin 1)} (hr : GoodC r) {s : Side} {d : CutData} (hd : d.Of γ half (walls (sideOf s)) r) :
    (mD d).Of γ half (walls (sideOf s.opp)) (mR r) := by
  obtain ⟨h1, h2, h3, h4⟩ := hd
  have hs : ∀ m, ((mD d).out m).isSome → (d.out m).isSome := fun m hm => by rwa [← map_isSome flip d.out m]
  refine ⟨fun m l' g hm => ?_, fun m m' hm hm' hi hU => ?_, fun i l h c hi p hp => ?_, fun m m' hm hm' => ?_⟩
  · obtain ⟨g0, h5, rfl⟩ := map_some hm
    obtain ⟨l, h, c, h6, h7, rfl⟩ := h1 m l' g0 h5
    refine ⟨l, flip h, mF c, ?_, piece_mir (fun t => walls_mir s t c) h7, (field_mir (piece_conf h7) h).symm⟩
    show (r (d.idx m)).map _ = _
    rw [h6]; rfl
  · exact h2 m m' (hs m hm) (hs m' hm') hi (N72_8Fin.Mi.mirror_inj.image_injective hU)
  · obtain ⟨⟨h0, c0⟩, h5, h6⟩ := map_some hi
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h6
    have hp' : IsPiece half (walls (sideOf s) c0) (mP p) := by
      have := piece_mir (fun t => walls_mir s.opp t (mF c0)) hp
      rwa [opp_opp, mF_mF] at this
    obtain ⟨m, hm, h7, h8⟩ := h3 i l h0 c0 h5 _ hp'
    refine ⟨m, by rwa [← map_isSome flip d.out m] at hm, h7, ?_⟩
    show mirror '' (d.piece m).U = p.U
    rw [h8]; exact mirror_image_image _
  · have e := h4 m m' (hs m hm) (hs m' hm')
    show lab (d.out.map flip) m < lab (d.out.map flip) m' ↔ lab (r.map mQ) (d.idx m) < lab (r.map mQ) (d.idx m') ∨ _
    rw [map_lab, map_lab, map_lab, map_lab, e]
    refine or_congr Iff.rfl (and_congr_right fun hi => ?_)
    obtain ⟨⟨l1, g1⟩, hg1⟩ := Option.isSome_iff_exists.1 (hs m hm)
    obtain ⟨⟨l2, g2⟩, hg2⟩ := Option.isSome_iff_exists.1 (hs m' hm')
    obtain ⟨l, h, c, a1, a2, -⟩ := h1 m l1 g1 hg1
    obtain ⟨l', h', c', b1, b2, -⟩ := h1 m' l2 g2 hg2
    rw [hi, b1] at a1
    obtain ⟨-, -, rfl⟩ : l' = l ∧ h' = h ∧ c' = c := by simpa using a1
    exact order_iff (hr _ _ _ _ b1) a2 b2

theorem isCut_mir {r : RawChain (Dec hWin 1)} (hr : GoodC r) {d : Side → CutData} (hd : IsCut γ r d) :
    IsCut γ (mR r) fun s => mD (d s.opp) := fun s => by
  have := mD_of hr (hd s.opp)
  rwa [opp_opp] at this

/-! ## The sectors -/

theorem good_walls {r : RawChain (Dec hWin 1)} (hr : GoodC r) (i : Fin 2) : ∀ j l h c, r j = some (l, h, c) → GoodWalls (walls i c) :=
  fun j l h c e => goodWalls_chord (hr j l h c e).1 (fun s => S12G.order_contacts (hr j l h c e) s) i

theorem labelled_mir {r : RawChain (Dec hWin 1)} (h : Labelled r) : Labelled (mR r) := fun i j hi hj e => by
  unfold mR at hi hj e
  rw [map_isSome] at hi hj
  rw [map_lab, map_lab] at e
  exact h i j hi hj e

/-- **The two sides are exchanged and mirrored.** -/
theorem sector_mir {r : RawChain (Dec hWin 1)} (hl : Labelled r) (hr : GoodC r) (s : Side) :
    ∃ d : CutData, sector γ (sideOf s) r = plainBeads γ d.out ∧ sector γ (sideOf s.opp) (mR r) = plainBeads γ (d.out.map flip) := by
  obtain ⟨⟨d, hd⟩, h⟩ := sector_chain (γ := γ) hl (sideOf s) (good_walls hr _)
  exact ⟨d, h d hd, (sector_chain (γ := γ) (labelled_mir hl) (sideOf s.opp) (good_walls (goodC_mir hr) _)).2 _ (mD_of hr hd)⟩

end MoT.S13X

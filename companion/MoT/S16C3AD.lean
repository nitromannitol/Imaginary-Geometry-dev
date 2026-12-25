import MoT.S16C3AC
import MoT.S28C3B
import MoT.S12E1B

/-!
# Piece 16.C3a, part D: a piece of a bead, seen in the plane

The bead `p` lies between the two passages of the first curve `A`; the chord `c` is the part of the second curve `B` in it. A piece `w` of the half-plane cut
along `c`, on the side `s`, gives the piece `glue p w` of the plane cut along both curves, with the walls `AB s A B`: `A` on the bank `s`, `B` on the other.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint MoT.Anc
open IGBlueprint.Lib.N5_3Fin (Good)

namespace MoT.S16C3A

variable {A B c : Curve} {p w : Piece} {F G : SphereMap} {U V : Region} {x y x' y' : Sph} {s : Side}

/-- The chart has a continuous inverse on its domain. -/
theorem chart_back (hF : ChordChart F U x y) (hU : pole ∉ U) :
    ∃ g : SphereMap, ContinuousOn g U ∧ MapsTo g U half ∧ (∀ z ∈ half, g (F z) = z) ∧ ∀ y ∈ U, F (g y) = y := by
  obtain ⟨h1, h2, h3⟩ := S13C0.chart_fin hF hU
  let k : ℂ → ℂ := Function.invFunOn (localCoord F) H
  have hk : ContinuousOn k (localCoord F '' H) :=
    (IGBlueprint.Lib.N79_1Ring.differentiableOn_invFunOn QuantumZipper.isOpen_H h2 h3.injOn).continuousOn
  have hk1 : ∀ z ∈ H, k (localCoord F z) = z := fun z hz => h3.injOn.leftInvOn_invFunOn hz
  have back : ∀ z ∈ half, pt (k (value (F z))) = z := by
    rintro _ ⟨z, hz, rfl⟩
    exact congrArg pt (hk1 z hz)
  have hb := hF.1.1.2.2.1
  refine ⟨fun z => pt (k (value z)), ?_, fun z hz => ?_, back, fun z hz => ?_⟩
  · refine OnePoint.continuous_coe.comp_continuousOn (hk.comp (S08S1.continuousOn_value hU) fun z hz => ?_)
    obtain ⟨_, ⟨w, hw, rfl⟩, rfl⟩ := hb.surjOn hz
    exact ⟨w, hw, rfl⟩
  · obtain ⟨w, hw, rfl⟩ := hb.surjOn hz
    show pt (k (value (F w))) ∈ half
    rw [back w hw]; exact hw
  · obtain ⟨w, hw, rfl⟩ := hb.surjOn hz
    show F (pt (k (value (F w)))) = F w
    rw [back w hw]

/-- Charts are composed. -/
theorem chart_comp (hF : ChordChart F U x y) (hU : pole ∉ U) (hG : ChordChart G V x' y') (hV : V ⊆ half) :
    ChordChart (F ∘ G) (F '' V) (F x') (F y') := by
  obtain ⟨g, g1, g2, g3, g4⟩ := chart_back hF hU
  obtain ⟨-, f2, -⟩ := S13C0.chart_fin hF hU
  have hpV : pole ∉ V := fun h => by obtain ⟨z, -, e⟩ := hV h; exact OnePoint.coe_ne_infty z e
  obtain ⟨k1, k2, k3⟩ := S13C0.chart_fin hG hpV
  have hb := hF.1.1.2.2.1
  have hVr := hG.1.1.2.1
  have hcl : MapsTo G (closure half) (closure half) := fun z hz => closure_mono hV (S12E1.closure_chart hG hz)
  refine ⟨⟨⟨hF.1.1.1, ⟨?_, hVr.2.image _ (hF.1.1.2.2.2.1.mono hV)⟩, ?_, ?_, fun z hz _ => ?_⟩, hF.1.2.comp hG.1.2 hcl⟩, ?_, ?_⟩
  · have e : F '' V = U ∩ g ⁻¹' V := by
      ext z
      constructor
      · rintro ⟨v, hv, rfl⟩; exact ⟨hb.mapsTo (hV hv), by rw [mem_preimage, g3 v (hV hv)]; exact hv⟩
      · rintro ⟨hz, hz'⟩; exact ⟨g z, hz', g4 z hz⟩
    rw [e]; exact g1.isOpen_inter_preimage hF.1.1.2.1.1 hVr.1
  · exact (hb.injOn.mono hV).bijOn_image.comp hG.1.1.2.2.1
  · exact hF.1.1.2.2.2.1.comp hG.1.1.2.2.2.1 fun z hz => hV (hG.1.1.2.2.1.mapsTo hz)
  · obtain ⟨z', hz', e⟩ := hz
    obtain rfl := OnePoint.coe_injective e
    have hm : MapsTo (localCoord G) H H := fun v hv => by
      obtain ⟨u, hu, e⟩ := hV (show pt (localCoord G v) ∈ V from k3.mapsTo hv)
      exact OnePoint.coe_injective e ▸ hu
    refine ((f2.comp k2 hm).congr fun v hv => ?_).differentiableAt (QuantumZipper.isOpen_H.mem_nhds hz')
    show value (F (G (pt v))) = value (F (pt (localCoord G v)))
    rw [k1 v hv]
  · exact congrArg F hG.2.1
  · exact congrArg F hG.2.2

theorem runs_comp {C D : Curve} {σ : Side} {a b : ℝ} {u κ : ℝ → ℝ} (h : RunsAlong G σ C a b u) (K : Tm F C D κ) :
    RunsAlong (F ∘ G) σ D (κ a) (κ b) (κ ∘ u) := by
  obtain ⟨l0, l1, l2, uc, um, ui, uf⟩ := h
  have hI : Icc a b ⊆ Icc 0 1 := Icc_subset_Icc l0 l2
  have hu : MapsTo u (Ioi 0) (Ioo a b) := ui ▸ mapsTo_image _ _
  have hu' : MapsTo u (Ioi 0) (Icc 0 1) := fun x hx => hI (Ioo_subset_Icc_self (hu hx))
  have ha : a ∈ Icc (0 : ℝ) 1 := ⟨l0, l1.le.trans l2⟩
  have hb : b ∈ Icc (0 : ℝ) 1 := ⟨l0.trans l1.le, l2⟩
  refine ⟨(K.maps ha).1, K.mono ha hb l1, (K.maps hb).2, K.cont.comp uc hu', fun x hx y hy hxy => K.mono (hu' hx) (hu' hy) (um hx hy hxy), ?_,
    fun x hx => ?_⟩
  · rw [image_comp, ui]
    refine Subset.antisymm ?_ (intermediate_value_Ioo l1.le (K.cont.mono hI))
    rintro _ ⟨t, ht, rfl⟩
    have h1 := hI (Ioo_subset_Icc_self ht)
    exact ⟨K.mono ha h1 ht.1, K.mono h1 hb ht.2⟩
  · show F (G _) = _
    rw [uf x hx]; exact K.run _ (hu' hx)

/-! ## Components -/

/-- The plane without the two curves. -/
def cutPlane (A B : Curve) : Region := planeRegion \ (A.trace ∪ B.trace)

theorem cutPlane_comm (A B : Curve) : cutPlane A B = cutPlane B A := by unfold cutPlane; rw [union_comm]

theorem bead_sub (hp : IsPiece planeRegion (fun _ => A) p) : p.U ⊆ planeRegion \ A.trace := by
  obtain ⟨z, -, e⟩ := hp.1
  rw [e]; exact (connectedComponentIn_subset _ _).trans fun z hz => ⟨hz.1, fun h => hz.2 (Or.inl h)⟩

theorem bead_pole (hp : IsPiece planeRegion (fun _ => A) p) : pole ∉ p.U := fun h => by
  obtain ⟨z, -, e⟩ := (bead_sub hp h).1; exact OnePoint.coe_ne_infty z e

/-- A point of the bead, read in the chart, is on the chord exactly when it is on the second curve. -/
theorem chord_iff (hp : IsPiece planeRegion (fun _ => A) p) (hc : Good c) (hx : S28K1.IsCrossing p B c) {z : Sph} (hz : z ∈ half) :
    z ∈ c.trace ↔ p.F z ∈ B.trace := by
  have hF : ContinuousOn p.F (closure half) := (hp.2 .left).1.1.2
  have hF1 : ContinuousOn p.F c.trace := hF.mono hc.2.2.2
  have h1 : p.F '' c.trace = (B.inBlock p.U).trace := by rw [← hx.2, Lib.N61_3Fin.map_trace hF1]
  have h2 : (B.inBlock p.U).trace = (fun s => B.run (B.firstIn p.U + (B.lastIn p.U - B.firstIn p.U) * s)) '' unitInterval :=
    Lib.N5_2.trace_ofFun (f := fun s => B.run (B.firstIn p.U + (B.lastIn p.U - B.firstIn p.U) * s))
      ((Lib.N17_2Window.continuous_run B).comp (g := B.run) (f := fun s => B.firstIn p.U + (B.lastIn p.U - B.firstIn p.U) * s)
        (by fun_prop)).continuousOn
  have hbij := (hp.2 .left).1.1.1.2.2.1
  constructor
  · intro h
    have h3 := mem_image_of_mem p.F h
    rw [h1, h2] at h3
    obtain ⟨t, -, e⟩ := h3
    rw [← e]; exact Lib.N9_8.run_mem_trace B _
  · rintro ⟨t, ht, e⟩
    have hU : p.F z ∈ p.U := hbij.mapsTo hz
    have hin : t ∈ B.inRegion p.U := ⟨ht, by rw [e]; exact hU⟩
    have b1 : BddBelow (B.inRegion p.U) := ⟨0, fun t ht => ht.1.1⟩
    have b2 : BddAbove (B.inRegion p.U) := ⟨1, fun t ht => ht.1.2⟩
    have i1 : B.firstIn p.U ≤ t := csInf_le b1 hin
    have i2 : t ≤ B.lastIn p.U := le_csSup b2 hin
    have h3 : p.F z ∈ p.F '' c.trace := by
      rw [h1, h2]
      rcases (i1.trans i2).eq_or_lt with h | h
      · exact ⟨0, by simp, by show B.run _ = _; rw [mul_zero, add_zero, ← e]; congr 1; linarith⟩
      · have hd : 0 < B.lastIn p.U - B.firstIn p.U := sub_pos.2 h
        refine ⟨(t - B.firstIn p.U) / (B.lastIn p.U - B.firstIn p.U), ⟨div_nonneg (by linarith) hd.le, by rw [div_le_one hd]; linarith⟩, ?_⟩
        show B.run _ = _
        rw [← e]; congr 1; field_simp; ring
    obtain ⟨z', hz', e'⟩ := h3
    have hz2 : z' ∈ half := by
      by_contra hn
      have := chart_out hp (hc.2.2.2 hz') hn
      rw [e'] at this
      exact (bead_sub hp hU).2 (by simpa using this)
    exact hbij.injOn hz2 hz e' ▸ hz'

/-- **Components of the bead without the chord are components of the plane without both curves.** -/
theorem comp_image (hp : IsPiece planeRegion (fun _ => A) p) (hc : Good c) (hx : S28K1.IsCrossing p B c) {z : Sph} (hz : z ∈ half \ c.trace) :
    p.F '' connectedComponentIn (half \ c.trace) z = connectedComponentIn (cutPlane A B) (p.F z) := by
  obtain ⟨g, g1, g2, g3, g4⟩ := chart_back (hp.2 .left).1 (bead_pole hp)
  have hbij := (hp.2 .left).1.1.1.2.2.1
  have hsub := bead_sub hp
  have e1 : p.F '' connectedComponentIn (half \ c.trace) z = connectedComponentIn (p.U \ B.trace) (p.F z) := by
    refine S28C3.comp_move (g := g) ((hp.2 .left).1.1.1.2.2.2.1.mono sdiff_subset) (g1.mono sdiff_subset) (fun v hv => ⟨hbij.mapsTo hv.1, fun h =>
      hv.2 ((chord_iff hp hc hx hv.1).2 h)⟩) (fun v hv => ⟨g2 hv.1, fun h => hv.2 ?_⟩) (fun v hv => g3 v hv.1) (fun v hv => g4 v hv.1) hz
    have := (chord_iff hp hc hx (g2 hv.1)).1 h
    rwa [g4 v hv.1] at this
  have hU : p.F z ∈ p.U := hbij.mapsTo hz.1
  have hq : p.F z ∈ p.U \ B.trace := ⟨hU, fun h => hz.2 ((chord_iff hp hc hx hz.1).2 h)⟩
  have hs : p.U \ B.trace ⊆ cutPlane A B := fun v hv => ⟨(hsub hv.1).1, fun h => h.elim (hsub hv.1).2 hv.2⟩
  rw [e1]
  refine Subset.antisymm (connectedComponentIn_mono _ hs) ?_
  refine isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn (hs hq)) fun v hv => ?_
  refine ⟨?_, fun h => (connectedComponentIn_subset _ _ hv).2 (Or.inr h)⟩
  obtain ⟨q, hq', e⟩ := hp.1
  have h1 : p.U = connectedComponentIn (planeRegion \ (A.trace ∪ A.trace)) (p.F z) := by
    have h2 := hU
    rw [e] at h2 ⊢
    exact connectedComponentIn_eq h2
  have h2 : cutPlane A B ⊆ planeRegion \ (A.trace ∪ A.trace) := fun u hu => ⟨hu.1, fun h => hu.2 (Or.inl (by simpa using h))⟩
  rw [h1]
  exact connectedComponentIn_mono _ h2 hv

theorem comp_up (hp : IsPiece planeRegion (fun _ => A) p) (hc : Good c) (hx : S28K1.IsCrossing p B c) {D : Region} (hD : IsComp (half \ c.trace) D) :
    IsComp (cutPlane A B) (p.F '' D) := by
  obtain ⟨z, hz, rfl⟩ := hD
  have hbij := (hp.2 .left).1.1.1.2.2.1
  have h1 := bead_sub hp (hbij.mapsTo hz.1)
  exact ⟨p.F z, ⟨h1.1, fun h => h.elim h1.2 fun h => hz.2 ((chord_iff hp hc hx hz.1).2 h)⟩, comp_image hp hc hx hz⟩

theorem comp_down (hp : IsPiece planeRegion (fun _ => A) p) (hc : Good c) (hx : S28K1.IsCrossing p B c) (hV : IsComp (cutPlane A B) V) {q : Sph}
    (hq : q ∈ V) (hqU : q ∈ p.U) : ∃ D, IsComp (half \ c.trace) D ∧ p.F '' D = V := by
  have hbij := (hp.2 .left).1.1.1.2.2.1
  obtain ⟨z, hz, rfl⟩ := hbij.surjOn hqU
  obtain ⟨r, hr, rfl⟩ := hV
  have h1 := connectedComponentIn_subset _ _ hq
  have hz' : z ∈ half \ c.trace := ⟨hz, fun h => h1.2 (Or.inr ((chord_iff hp hc hx hz).1 h))⟩
  exact ⟨_, ⟨z, hz', rfl⟩, by rw [comp_image hp hc hx hz', ← connectedComponentIn_eq hq]⟩

/-! ## The composite piece -/

/-- The walls: `A` on the bank `s`, `B` on the other. -/
def AB (s : Side) (A B : Curve) : Side → Curve := fun t => if t = s then A else B

theorem AB_self (s : Side) (A B : Curve) : AB s A B s = A := ite_eq_left rfl
theorem AB_opp (s : Side) (A B : Curve) : AB s A B s.opp = B := ite_eq_right (by cases s <;> simp [Side.opp])

theorem AB_flip (s : Side) (A B : Curve) : AB s.opp A B = AB s B A := funext fun t => by cases s <;> cases t <;> simp [AB, Side.opp]

theorem AB_union (s : Side) (A B : Curve) : planeRegion \ ((AB s A B .left).trace ∪ (AB s A B .right).trace) = cutPlane A B := by
  cases s
  · simp [AB, cutPlane]
  · simp [AB, cutPlane, union_comm]

/-- The piece `w` of the bead `p`, seen in the plane; `κ`, `θ` are the times of the ray and of the chord on the two curves. -/
def glue (p w : Piece) (s : Side) (κ θ : ℝ → ℝ) : Piece where
  U := p.F '' w.U
  F := p.F ∘ w.F
  a t := (if t = s then κ else θ) (w.a t)
  b t := (if t = s then κ else θ) (w.b t)
  u t := (if t = s then κ else θ) ∘ w.u t

theorem glue_piece {κ θ : ℝ → ℝ} (hp : IsPiece planeRegion (fun _ => A) p) (hc : Good c) (hx : S28K1.IsCrossing p B c)
    (hw : IsPiece half (walls (sideOf s) fun _ : Fin 1 => c) w) (K : Tm p.F (rayCurve s) A κ) (T : Tm p.F c B θ) :
    IsPiece planeRegion (AB s A B) (glue p w s κ θ) := by
  have hw1 := hw.1
  rw [S12E1.half_walls] at hw1
  have hV : w.U ⊆ half := by
    obtain ⟨z, -, e⟩ := hw1; rw [e]; exact (connectedComponentIn_subset _ _).trans sdiff_subset
  refine ⟨by rw [AB_union]; exact comp_up hp hc hx hw1, fun t => ?_⟩
  obtain ⟨h1, h2⟩ := hw.2 t
  have h3 := chart_comp (hp.2 .left).1 (bead_pole hp) h1 hV
  have ha : w.a t ∈ Icc (0 : ℝ) 1 := ⟨h2.1, h2.2.1.le.trans h2.2.2.1⟩
  have hb : w.b t ∈ Icc (0 : ℝ) 1 := ⟨h2.1.trans h2.2.1.le, h2.2.2.1⟩
  have key : ∀ (C D : Curve) (φ : ℝ → ℝ), walls (sideOf s) (fun _ : Fin 1 => c) t = C → AB s A B t = D → (if t = s then κ else θ) = φ → Tm p.F C D φ →
      ChordChart (glue p w s κ θ).F (glue p w s κ θ).U ((AB s A B t).run ((glue p w s κ θ).a t)) ((AB s A B t).run ((glue p w s κ θ).b t)) ∧
        RunsAlong (glue p w s κ θ).F t (AB s A B t) ((glue p w s κ θ).a t) ((glue p w s κ θ).b t) ((glue p w s κ θ).u t) := by
    intro C D φ e1 e2 e3 hφ
    rw [e1] at h2 h3
    rw [hφ.run _ ha, hφ.run _ hb] at h3
    rw [e2]
    unfold glue
    simp only [e3]
    exact ⟨h3, runs_comp h2 hφ⟩
  by_cases ht : t = s
  · subst ht
    exact key _ _ κ (S12E1.wall_out t c) (AB_self t A B) (ite_eq_left rfl) K
  · obtain rfl : t = s.opp := by cases t <;> cases s <;> simp_all [Side.opp]
    exact key _ _ θ (S12E1.wall_in s c) (AB_opp s A B) (ite_eq_right ht) T

end MoT.S16C3A

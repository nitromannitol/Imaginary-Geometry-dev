import IGBlueprint.Lib.N11_4TfrLft

/-! # Node 11.4, the middle comparison: the common part of the three gates

`Cfg`: the domain `R` of the chord, the chart `f` of the alternative one, the two first gates (`P` in the plane, `g` in the alternative chart), the third gate
`G`, the traces `S`, the hull `H` of the end and its window `W`. The third gate lies in the first part (`Cfg.gate_part`), its rails outside the alternative
domain (`Cfg.rail_out`), and all that lies before the three arcs is connected (`Cfg.near_part`). -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Tfr
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Tfg

/-- A chart into the half plane sends the boundary off its image. -/
theorem chart_out {f : SphereMap} {R : Set Sph} (hf : Extended f half R) (hR : R ⊆ half) {u : Sph} (hu : u ∈ closure half) (h : f u ∈ R) : u ∈ half := by
  have hRo : IsOpen R := by
    have := chart_open hf hR Subset.rfl N17_2Far.isOpen_half
    rwa [hf.1.2.2.1.image_eq] at this
  have : (𝓝[half] u).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hu
  have h1 : Tendsto f (𝓝[half] u) (𝓝 (f u)) := (hf.2 u hu).mono subset_closure
  have h2 := (((ret_cont hf hR) _ h).continuousAt (hRo.mem_nhds h)).tendsto.comp h1
  have h3 : Tendsto (ret f ∘ f) (𝓝[half] u) (𝓝 u) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).congr' (mem_of_superset self_mem_nhdsWithin fun v hv => (ret_left hf hv).symm)
  rw [tendsto_nhds_unique h3 h2]
  exact ret_mem hf h

/-- The two first arcs. -/
def arcs (P : Fin 2 → Gate) : Set Sph := ⋃ i, P i '' transverse
/-- The point before the first arc. -/
def bas (P : Fin 2 → Gate) : Sph := P 0 ⟨-2, 1/2⟩
/-- What the two first arcs leave of the domain. -/
def fore (R : Set Sph) (P : Fin 2 → Gate) : Set Sph := connectedComponentIn (R \ arcs P) (bas P)
/-- What they leave when the hull of the end is cut off, too. -/
def prt (R : Set Sph) (P : Fin 2 → Gate) (H : Set Sph) : Set Sph := connectedComponentIn (R \ (arcs P ∪ H)) (bas P)

structure Cfg (R R' : Set Sph) (f : SphereMap) (P g : Fin 2 → Gate) (G : Gate) (S H W : Set Sph) : Prop where
  Ro : IsOpen R
  Rc : IsPreconnected R
  RS : R ⊆ half \ S
  Gc : ContinuousOn G withRails
  Gi : InjOn G withRails
  Gin : MapsTo G rect R
  Grail : ∀ w ∈ withRails \ rect, G w ∉ R
  GW : ∀ w ∈ withRails, G w ∈ W
  GH : ∀ w ∈ withRails, G w ∉ H
  away : ∀ i, ∀ w ∈ withRails, P i w ∉ W
  Hc : IsClosed H
  closes : Disjoint (connectedComponentIn (half \ (S ∪ G '' transverse)) (G ⟨-2, 1/2⟩)) H
  cap : connectedComponentIn (half \ (S ∪ G '' transverse)) (G ⟨2, 1/2⟩) ⊆ W
  far : ∃ p ∈ H, p ∈ fore R P
  hf : Extended f half R'
  hR' : R' ⊆ half
  gc : ∀ i, ContinuousOn (g i) withRails
  gi : ∀ i, InjOn (g i) withRails
  gm : ∀ i, MapsTo (g i) rect half
  gr : ∀ i, ∀ z ∈ withRails \ rect, ∃ s : Side, ∃ y ∈ s.ray, g i z = realPt y
  gd : ∀ i j, i ≠ j → Disjoint (g i '' withRails) (g j '' withRails)
  place : ∀ i, EqOn (f ∘ g i) (P i) withRails
  pU : ∀ i, ∀ w ∈ rect, P i w ∈ fore R P ↔ w.re < 0
  pV : ∀ i, ∀ w ∈ rect, P i w ∈ fore R' P ↔ w.re < 0
  same : prt R' P H = prt R P H
  near : ∀ᶠ w in 𝓝[half] (pt 0), f w ∈ prt R P H
  tip : f (pt 0) ∉ closure W
  goal : f pole ∈ H

namespace Cfg
variable {R R' : Set Sph} {f : SphereMap} {P g : Fin 2 → Gate} {G : Gate} {S H W : Set Sph}

theorem Rh (C : Cfg R R' f P g G S H W) : R ⊆ half := fun _ h => (C.RS h).1

theorem Go (C : Cfg R R' f P g G S H W) : IsOpen (G '' rect) :=
  open_img rect_open (C.Gc.mono rect_sub) (C.Gi.mono rect_sub) fun _ hz => C.Rh (C.Gin hz)

theorem cl_side (C : Cfg R R' f P g G S H W) (i : Fin 2) : g i '' withRails ⊆ closure half := by
  rintro _ ⟨z, hz, rfl⟩
  exact ((C.gc i z hz).mono rect_sub).mem_closure (rails_closure hz) (C.gm i)

theorem Pc (C : Cfg R R' f P g G S H W) (i : Fin 2) : ContinuousOn (P i) withRails :=
  (C.hf.2.comp (C.gc i) fun _ hz => C.cl_side i ⟨_, hz, rfl⟩).congr fun _ hz => (C.place i hz).symm

theorem Prect (C : Cfg R R' f P g G S H W) (i : Fin 2) : MapsTo (P i) rect R' := fun z hz => by
  rw [← C.place i (rect_sub hz)]; exact C.hf.1.2.2.1.mapsTo (C.gm i hz)

theorem Prail (C : Cfg R R' f P g G S H W) (i : Fin 2) {z : ℂ} (hz : z ∈ withRails \ rect) : P i z ∉ R' := fun h => by
  rw [← C.place i hz.1] at h
  have := chart_out C.hf C.hR' (C.cl_side i ⟨z, hz.1, rfl⟩) h
  obtain ⟨_, y, _, e⟩ := C.gr i z hz
  rw [e] at this; exact real_off y this

theorem arcs_closed (C : Cfg R R' f P g G S H W) : IsClosed (arcs P) := isClosed_iUnion_of_finite fun i => arc_closed (C.Pc i)

theorem arcs_W (C : Cfg R R' f P g G S H W) : Disjoint (arcs P) W := by
  rw [disjoint_left]
  rintro p hp hW
  obtain ⟨i, w, hw, rfl⟩ := mem_iUnion.1 hp
  exact C.away i w (trans_sub hw) hW

theorem bas_W (C : Cfg R R' f P g G S H W) : bas P ∉ W := C.away 0 _ (rect_sub mid_lo.1)

theorem bas_mem (C : Cfg R R' f P g G S H W) : bas P ∈ fore R P := (C.pU 0 _ mid_lo.1).2 mid_lo.2

theorem Goff (C : Cfg R R' f P g G S H W) {z : ℂ} (hz : z ∈ rect) (h : z.re ≠ 0) : G z ∉ G '' transverse := lo_off C.Gi hz h

theorem lo_img (C : Cfg R R' f P g G S H W) : IsPreconnected (G '' Lo) := lo_conn.image _ (C.Gc.mono (lo_sub.trans rect_sub))

theorem big (C : Cfg R R' f P g G S H W) {A : Set Sph} (hA : A ⊆ R) (q : Sph) :
    connectedComponentIn (A \ G '' transverse) q ⊆ half \ (S ∪ G '' transverse) := fun p hp => by
  have h := connectedComponentIn_subset _ _ hp
  exact ⟨C.Rh (hA h.1), fun k => k.elim (C.RS (hA h.1)).2 h.2⟩

theorem to_big (C : Cfg R R' f P g G S H W) {A : Set Sph} (hA : A ⊆ R) {p q : Sph} (h : p ∈ connectedComponentIn (A \ G '' transverse) q) :
    connectedComponentIn (A \ G '' transverse) q ⊆ connectedComponentIn (half \ (S ∪ G '' transverse)) p :=
  isPreconnected_connectedComponentIn.subset_connectedComponentIn h (C.big hA q)

/-- **The third gate lies in the part which the two first arcs leave.** -/
theorem gate_fore (C : Cfg R R' f P g G S H W) : G '' rect ⊆ fore R P := by
  obtain ⟨p, hpH, hp⟩ := C.far
  have hpR := connectedComponentIn_subset _ _ hp
  have hpT : p ∉ G '' transverse := by
    rintro ⟨w, hw, rfl⟩; exact C.GH w (trans_sub hw) hpH
  have key : G '' Hi ⊆ connectedComponentIn (R \ G '' transverse) p := by
    refine (side_or C.Ro C.Rc C.Gc C.Gi C.Go (image_subset_iff.2 C.Gin) C.Grail ⟨hpR.1, hpT⟩).resolve_left fun h => ?_
    have h1 := C.to_big Subset.rfl (h ⟨_, mid_lo, rfl⟩)
    exact disjoint_left.1 C.closes (h1 (mem_connectedComponentIn ⟨hpR.1, hpT⟩)) hpH
  have h1 := (C.to_big Subset.rfl (key ⟨_, mid_hi, rfl⟩)).trans C.cap
  have h2 : connectedComponentIn (R \ G '' transverse) p ⊆ fore R P := by
    rw [fore, connectedComponentIn_eq hp]
    refine isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn ⟨hpR.1, hpT⟩) fun q hq => ?_
    exact ⟨(connectedComponentIn_subset _ _ hq).1, fun k => disjoint_left.1 C.arcs_W k (h1 hq)⟩
  have h3 := h2 (key ⟨_, mid_hi, rfl⟩)
  rw [fore, connectedComponentIn_eq h3]
  refine (rect_conv.isPreconnected.image _ (C.Gc.mono rect_sub)).subset_connectedComponentIn ⟨_, mid_hi.1, rfl⟩ ?_
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨C.Gin hz, fun k => disjoint_left.1 C.arcs_W k (C.GW z (rect_sub hz))⟩

/-- What lies before the three arcs. -/
def bef (R : Set Sph) (P : Fin 2 → Gate) (G : Gate) : Set Sph := connectedComponentIn (fore R P \ G '' transverse) (G ⟨-2, 1/2⟩)

theorem fore_sub (R : Set Sph) (P : Fin 2 → Gate) : fore R P ⊆ R \ arcs P := connectedComponentIn_subset _ _

theorem fore_open (C : Cfg R R' f P g G S H W) : IsOpen (fore R P) := by
  have : LocallyConnectedSpace Sph := inferInstance
  exact (C.Ro.sdiff C.arcs_closed).connectedComponentIn

/-- **Everything of this part off the window lies before the three arcs.** -/
theorem off_bef (C : Cfg R R' f P g G S H W) {q : Sph} (hq : q ∈ fore R P) (hW : q ∉ W) : q ∈ bef R P G := by
  have hs : fore R P ⊆ R := fun p hp => (fore_sub R P hp).1
  have hT : q ∉ G '' transverse := by
    rintro ⟨w, hw, rfl⟩; exact hW (C.GW w (trans_sub hw))
  rcases side_or C.fore_open isPreconnected_connectedComponentIn C.Gc C.Gi C.Go C.gate_fore (fun z hz h => C.Grail z hz (hs h)) ⟨hq, hT⟩ with h | h
  · have h1 := h ⟨_, mid_lo, rfl⟩
    rw [bef, ← connectedComponentIn_eq h1]
    exact mem_connectedComponentIn ⟨hq, hT⟩
  · exact absurd (C.cap (C.to_big hs (h ⟨_, mid_hi, rfl⟩) (mem_connectedComponentIn ⟨hq, hT⟩))) hW

theorem bef_H (C : Cfg R R' f P g G S H W) : Disjoint (bef R P G) H := by
  have hs : fore R P ⊆ R := fun p hp => (fore_sub R P hp).1
  refine C.closes.mono_left (C.to_big hs (mem_connectedComponentIn ⟨C.gate_fore ⟨_, mid_lo.1, rfl⟩, C.Goff mid_lo.1 mid_lo.2.ne⟩))

theorem bas_bef (C : Cfg R R' f P g G S H W) : bas P ∈ bef R P G := C.off_bef C.bas_mem C.bas_W

theorem bef_prt (C : Cfg R R' f P g G S H W) : bef R P G ⊆ prt R P H := by
  refine isPreconnected_connectedComponentIn.subset_connectedComponentIn C.bas_bef fun p hp => ?_
  have h := fore_sub R P (connectedComponentIn_subset _ _ hp).1
  exact ⟨h.1, fun k => k.elim h.2 (disjoint_left.1 C.bef_H hp)⟩

theorem lo_bef (C : Cfg R R' f P g G S H W) : G '' Lo ⊆ bef R P G := by
  refine C.lo_img.subset_connectedComponentIn ⟨_, mid_lo, rfl⟩ ?_
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨C.gate_fore ⟨z, hz.1, rfl⟩, C.Goff hz.1 hz.2.ne⟩

theorem first_bef (C : Cfg R R' f P g G S H W) (i : Fin 2) : P i '' Lo ⊆ bef R P G := by
  rintro _ ⟨z, hz, rfl⟩
  exact C.off_bef ((C.pU i z hz.1).2 hz.2) (C.away i z (rect_sub hz.1))

/-- **The third gate lies in the first part.** -/
theorem gate_part (C : Cfg R R' f P g G S H W) : G '' rect ⊆ prt R P H := by
  have h0 := C.bef_prt (C.lo_bef ⟨_, mid_lo, rfl⟩)
  rw [prt, connectedComponentIn_eq h0]
  refine (rect_conv.isPreconnected.image _ (C.Gc.mono rect_sub)).subset_connectedComponentIn ⟨_, mid_lo.1, rfl⟩ ?_
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨C.Gin hz, fun k => k.elim (fun k => disjoint_left.1 C.arcs_W k (C.GW z (rect_sub hz))) (C.GH z (rect_sub hz))⟩

theorem prt_R' (C : Cfg R R' f P g G S H W) : prt R P H ⊆ R' := by
  rw [← C.same]; exact fun p hp => (connectedComponentIn_subset _ _ hp).1

theorem prt_fore (C : Cfg R R' f P g G S H W) : prt R P H ⊆ fore R P :=
  isPreconnected_connectedComponentIn.subset_connectedComponentIn (C.bef_prt C.bas_bef) fun p hp => by
    have h := connectedComponentIn_subset _ _ hp
    exact ⟨h.1, fun k => h.2 (Or.inl k)⟩

/-- **The third gate lies in the alternative domain.** -/
theorem gate_in (C : Cfg R R' f P g G S H W) : MapsTo G rect R' := fun z hz => C.prt_R' (C.gate_part ⟨z, hz, rfl⟩)

theorem R'o (C : Cfg R R' f P g G S H W) : IsOpen R' := by
  have := chart_open C.hf C.hR' Subset.rfl N17_2Far.isOpen_half
  rwa [C.hf.1.2.2.1.image_eq] at this

/-- **The rails of the third gate lie outside the alternative domain.** -/
theorem rail_out (C : Cfg R R' f P g G S H W) {w : ℂ} (hw : w ∈ withRails \ rect) : G w ∉ R' := fun h => by
  have : LocallyConnectedSpace Sph := inferInstance
  have hA : IsOpen (R' \ (arcs P ∪ H)) := C.R'o.sdiff (C.arcs_closed.union C.Hc)
  have h1 : G w ∈ R' \ (arcs P ∪ H) := ⟨h, fun k => k.elim (fun k => disjoint_left.1 C.arcs_W k (C.GW w hw.1)) (C.GH w hw.1)⟩
  have h2 : G w ∈ closure (G '' rect) := ((C.Gc w hw.1).mono rect_sub).mem_closure (rails_closure hw.1) fun z hz => ⟨z, hz, rfl⟩
  obtain ⟨q, hq, hq'⟩ := mem_closure_iff.1 h2 _ hA.connectedComponentIn (mem_connectedComponentIn h1)
  have h3 : q ∈ prt R' P H := C.same ▸ C.gate_part hq'
  have h4 : G w ∈ prt R' P H := by
    rw [prt, connectedComponentIn_eq h3, ← connectedComponentIn_eq hq]; exact mem_connectedComponentIn h1
  rw [C.same] at h4
  exact C.Grail w hw (connectedComponentIn_subset _ _ h4).1

end Cfg
end IGBlueprint.Lib.N11_4Tfr

import IGBlueprint.Lib.N11_4SrmX

/-! # Node 11.4, the middle of a walk: `ReadYStep`, the flank where the first walk uses the label

`edge_pc`: the times of the first walk at the end `b`. `rdY_rec`: its piece is that of the record. `readY_twin`: the clauses of `ReadY`. -/

set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Srm

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdn IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda
open IGBlueprint.Lib.N11_4Sdm IGBlueprint.Lib.N11_4Scw IGBlueprint.Lib.N11_4Sqg IGBlueprint.Lib.N11_4Sqm IGBlueprint.Lib.N11_4Srb
open IGBlueprint.Lib.N11_4Sdj (oth dir dir_cont dir_inj dir_ends mem_I zcont zinj zoom_outward level_closed)
open Strand (Based)

local notation "I" => unitInterval

variable {S : Scheme} {Φ : Strand S} {x y : Curve} {N C : Set Sph} {K₁ K₂ : Set Curve}

/-- The arc of the family lies in the closed half plane. -/
theorem pc_half {A : ArcLabel} {e : End} {L d t κ σ τ η : ℝ} {K : Set Curve} {F : ℝ → Sph} (P : Pc A e L K F d t κ σ τ η) :
    Pc A e L {c ∈ K | c.trace ⊆ closure half} F d t κ σ τ η := by
  refine { P with arc := ⟨P.arc, ?_⟩ }
  have hη : η ∈ I := ⟨P.σ0.le.trans (P.στ.le.trans P.τη), P.η1⟩
  intro q hq
  obtain ⟨u, hu, rfl⟩ := (seg_mem (zcont e (d + t) P.cont) P.las.mem hη (P.στ.le.trans P.τη)).1 hq
  exact N6_5.dilation_mapsTo_closure_half (Real.exp_pos _) (P.half u (mem_I P.las.mem hη hu))

theorem moved_zero (e : End) (c : Curve) : movedTo e 0 c = c := by rw [moved_eq, neg_zero, zoom_zero]

theorem wall_ne (E : N11_4Srl.At Φ N C K₁ K₂) (ht : N11_4Sde.Twin Φ.i Φ.b Φ.u) : Φ.J₁.e.wallValue (Φ.J₁.p.wall Φ.s) ≠ 0 := by
  rw [E.based.at_, E.based.prof]; exact ht.2.ne'

theorem flk_twin (ht : N11_4Sde.Twin Φ.i Φ.b Φ.u) (x y : Curve) : flk Φ x y Φ.s = y := by
  unfold flk; rw [ite_eq_left rfl, ht.1]; rfl

theorem edge_fits (E : N11_4Srl.At Φ N C K₁ K₂) (ht : N11_4Sde.Twin Φ.i Φ.b Φ.u) (hy : y ∈ FirstTest Φ.C Φ.p Φ.L Φ.D Φ.s) :
    (Φ.J₁.A.edge Φ.J₁.h Φ.s).fits Φ.b (Φ.h Φ.b + 0) false y := by
  rw [add_zero, ← E.ok.tied₁.edges]
  exact (hy.2.2.2 Φ.b ht.2).1

/-- **The times of the first walk.** -/
theorem edge_pc (E : N11_4Srl.At Φ N C K₁ K₂) (ht : N11_4Sde.Twin Φ.i Φ.b Φ.u) (hy : y ∈ FirstTest Φ.C Φ.p Φ.L Φ.D Φ.s) : ∃ σ τ η,
    Pc (Φ.J₁.A.edge Φ.J₁.h Φ.s) Φ.b Φ.L (Φ.J₁.edgeK Φ.J₁.h Φ.s) (dir true Φ.b y.run) (Φ.h Φ.b) 0 (8 * Φ.L) σ τ η := by
  have ok := E.based.ok
  have L0 := E.geo.pos
  have hu := edge_fits E ht hy
  have hw := wall_ne E ht
  have v := ok.valid.2.1 Φ.J₁.h Φ.s hw
  have hT := ok.models.edgeThrough Φ.J₁.h Φ.s hw
  have hK : ∀ c ∈ Φ.J₁.edgeK Φ.J₁.h Φ.s, Staged Φ.J₁.e Φ.J₁.L c := fun c hc => ((ok.central.edgeCompact Φ.J₁.h Φ.s hw).2 c hc).2.2.2.1
  have hc := ok.central.edgeArc Φ.J₁.h Φ.s hw (zoomEnd Φ.b (Φ.h Φ.b + 0) y)
    ⟨N11_4.half_zoom hy.2.1 _ _, N11_4.simple_zoom hy.2.1 hy.1 _ _, by rw [E.based.at_]; exact hu⟩
  rw [E.based.at_, E.based.len] at v hT hK hc
  have h80 := E.geo.deep Φ.b
  exact pc_of v L0 hy.1 hy.2.1 hu hT hK hc (by linarith) le_rfl (by linarith) (by linarith) (by linarith)

theorem rdY_seg (E : N11_4Srl.At Φ N C K₁ K₂) (ht : N11_4Sde.Twin Φ.i Φ.b Φ.u) {σ τ η : ℝ}
    (P : Pc (Φ.J₁.A.edge Φ.J₁.h Φ.s) Φ.b Φ.L (Φ.J₁.edgeK Φ.J₁.h Φ.s) (dir true Φ.b y.run) (Φ.h Φ.b) 0 (8 * Φ.L) σ τ η) :
    pcY Φ x y = seg (fun u => zm Φ.b (Φ.h Φ.b) (dir true Φ.b y.run u)) σ τ := by
  rw [← P.key, neg_zero, zoom_zero, zoom_zero]
  unfold pcY rdY
  rw [ite_eq_left ht, flk_twin ht, nk_eq E, zoom_outward, out_run, E.based.at_, E.based.len]

theorem seen_eq (hi : Φ.i = false) (y : Curve) : (Φ.seen y).1 = N14_1.centralRecordRead (Φ.C.wCut Φ.p Φ.L Φ.D Φ.s true) y := by
  unfold Strand.seen; rw [hi]; rfl

/-- The cuts of the first walk. -/
theorem walk_las (E : N11_4Srl.At Φ N C K₁ K₂) (hy : y ∈ FirstTest Φ.C Φ.p Φ.L Φ.D Φ.s) (e : End) :
    ∃ σ, Las e (Φ.C.wCut Φ.p Φ.L Φ.D Φ.s true e) (dir true e y.run) σ ∧ (¬0 < e.wallValue Φ.u →
      dir true e y.run σ ∈ extendedLevel e (Φ.h e) ∧ ∀ u ∈ Icc 0 σ, dir true e y.run u ∈ closure Φ.s.physicalRay) := by
  obtain ⟨t, w, h1, -, -⟩ := N11_4Sdj.all_times E.geo.first N11_4Sdj.first_before (N11_4Sdj.first_test hy)
  have T := (h1 e).at_
  refine ⟨t e, ⟨T.memθ, T.at_v, T.v_off, fun u hu => ?_⟩, fun hw => ⟨?_, fun u hu => ?_⟩⟩
  · have k := T.near u ⟨hu.1, hu.2.trans T.le.2⟩
    refine N10_9Fin.near_mono ?_ k
    have := E.geo.first.deep e
    have := E.geo.first.pos
    linarith
  · have h2 := T.at_v
    rw [(N11_4Sdj.V_flat (Φ := N11_4Sdj.fst₁ Φ) (e := e) (show ¬ 0 < e.wallValue Φ.u from hw)).1] at h2
    exact h2
  · exact (h1 e).flat (show e.wallValue Φ.u ≤ 0 from not_lt.1 hw) u ⟨hu.1, hu.2.trans T.le.2⟩

/-- **The piece is that of the record.** -/
theorem rdY_rec (E : N11_4Srl.At Φ N C K₁ K₂) (ht : N11_4Sde.Twin Φ.i Φ.b Φ.u) (hy : y ∈ FirstTest Φ.C Φ.p Φ.L Φ.D Φ.s) :
    pcY Φ x y = (zoomEnd Φ.b (Φ.h Φ.b) (Φ.b.outward (Φ.seen y).1)).through (extendedLevel Φ.b (-(8 * Φ.L))) ∧
      up Φ Φ.b '' (pcY Φ x y).trace ⊆ (Φ.seen y).1.trace := by
  obtain ⟨σ, τ, η, P⟩ := edge_pc E ht hy
  obtain ⟨σ', l, -⟩ := walk_las E hy (oth Φ.b)
  have he : Φ.C.wCut Φ.p Φ.L Φ.D Φ.s true Φ.b = (Φ.J₁.A.edge Φ.J₁.h Φ.s).gate Φ.b (Φ.h Φ.b + 0) := by
    rw [add_zero, ← E.ok.tied₁.edges]
    exact ite_eq_left ht.2
  have r := pc_rec (g := Φ.C.wCut Φ.p Φ.L Φ.D Φ.s true) P hy.1 (by linarith [E.geo.deep Φ.b, E.geo.pos]) (fun e => E.geo.first.V_closed e) he l
  rw [← seen_eq ht.1, ← rdY_seg (x := x) E ht P] at r
  exact r

theorem readY_twin (E : N11_4Srl.At Φ N C K₁ K₂) (ht : N11_4Sde.Twin Φ.i Φ.b Φ.u) (hy : y ∈ FirstTest Φ.C Φ.p Φ.L Φ.D Φ.s) :
    ReadY Φ N C K₂ y (flk Φ x y Φ.s) (pcY Φ x y) := by
  obtain ⟨σ, τ, η, P⟩ := edge_pc E ht hy
  have L0 := E.geo.pos
  have hN := E.nest.edge ht (zoomEnd Φ.b (Φ.h Φ.b + 0) y)
    ⟨N11_4.half_zoom hy.2.1 _ _, N11_4.simple_zoom hy.2.1 hy.1 _ _, by rw [E.based.at_]; exact edge_fits E ht hy⟩
  have hC := E.nest.low
  rw [E.based.at_] at hN hC
  rw [E.based.len] at hC
  rw [← moved_zero Φ.b (EndBox.toV _ _)] at hN
  obtain ⟨⟨a, b, T, near⟩, st⟩ := pc_slab P le_rfl (by linarith) hN hC
  have hi := pc_ini (pc_half P)
  rw [← rdY_seg (x := x) E ht P] at T hi
  have nb : ¬N11_4Sde.Boxed Φ.i Φ.b Φ.u := fun h => by
    unfold N11_4Sde.Boxed at h; rw [ht.1] at h
    exact absurd ht.2 (not_lt.2 (le_of_lt h))
  rw [flk_twin ht]
  refine ⟨⟨a, b, T, ?_⟩, st, ini_mono ?_ hi, ?_⟩
  · rw [ite_eq_right nb]; exact near
  · rintro _ ⟨c, hc, rfl⟩
    rw [moved_zero]; exact E.nest.mem₂.1 ht hc
  · rw [ht.1]
    exact ((image_mono sdiff_subset).trans (rdY_rec E ht hy).2).trans subset_union_left

end IGBlueprint.Lib.N11_4Srm

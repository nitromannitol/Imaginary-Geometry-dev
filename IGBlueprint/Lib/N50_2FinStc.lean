import IGBlueprint.Lib.N50_2FinStb

/-!
# Node 50.2: the image of the late part of a strip path is a band

`Pct`: a map of the late part which is injective and is conformal in the lenses. `Pct.band`: the images of the two walls, of the late lenses and of
the late path have all properties `N47_2Fin.Pre` of a band.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Function

namespace IGBlueprint.Lib.N50_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_2
open IGBlueprint.Lib.N48_4Fin (stp sig_mem i0 i1)
open IGBlueprint.Lib.N47_2Fin (Pre)
open IGBlueprint.Lib.N29_5Fin hiding exists_incident cell_of_incident Below.refl

local notation "I" => unitInterval

/-- The disk of a lens in the image. -/
def cham (Φ : SphereMap) (l : Lens) : Chamber := ⟨Φ '' l.room, Φ l.exit, Φ l.entry⟩

/-- The lenses which are visited after `V`. -/
def lateT (T : Set Lens) (φ : Lens → ℝ → ℝ) (V : Lens) : Set Lens := {l ∈ T | φ V 1 ≤ φ l 0}

variable {a c : Passage} {T : Set Lens} {B : Lens → Curve} {φ : Lens → ℝ → ℝ} {S : ℝ → ℂ} {Z : Side → Set ℝ} {u w : Side → Lens → ℝ}
    {P : Side → ℝ → ℝ}

/-- **A map of the late part.** -/
structure Pct (Φ : SphereMap) (H : Wls a c T B φ S Z u w P) (V : Lens) : Prop where
  mem : V ∈ T
  cont : ContinuousOn Φ (H.lateK V)
  inj : InjOn Φ (H.lateK V)
  strip : ∀ l ∈ lateT T φ V, StripChart (Φ ∘ l.chart) (Φ '' l.room) (Φ l.entry) (Φ l.exit)

/-- The point of a wall in the image. -/
def gw (Φ : SphereMap) (a c : Passage) (s : Side) (y : ℝ) : Sph := Φ (pt (lineArc (wl a c s).pos y))
/-- The point of the path in the image. -/
def gs (Φ : SphereMap) (S : ℝ → ℂ) (r : ℝ) : Sph := Φ (pt (stp S r))

namespace Pct
variable {Φ : SphereMap} {H : Wls a c T B φ S Z u w P} {V l l' : Lens} (M : Pct Φ H V) {s s' : Side} {r r' y y' : ℝ}
include M

theorem gw_eq (hy : y ∈ Icc 0 (u s V)) (hy' : y' ∈ Icc 0 (u s' V)) :
    gw Φ a c s y = gw Φ a c s' y' ↔ lineArc (wl a c s).pos y = lineArc (wl a c s').pos y' :=
  ⟨fun e => OnePoint.coe_injective (M.inj (H.late_wall hy) (H.late_wall hy') e), fun e => congrArg (fun z => Φ (pt z)) e⟩

theorem gs_eq (hr : r ∈ Icc (Real.sigmoid (φ V 1)) 1) (hr' : r' ∈ Icc (Real.sigmoid (φ V 1)) 1) : gs Φ S r = gs Φ S r' ↔ stp S r = stp S r' :=
  ⟨fun e => OnePoint.coe_injective (M.inj (H.late_path M.mem hr) (H.late_path M.mem hr') e), fun e => congrArg (fun z => Φ (pt z)) e⟩

theorem gsw_eq (hr : r ∈ Icc (Real.sigmoid (φ V 1)) 1) (hy : y ∈ Icc 0 (u s V)) : gs Φ S r = gw Φ a c s y ↔ stp S r = lineArc (wl a c s).pos y :=
  ⟨fun e => OnePoint.coe_injective (M.inj (H.late_path M.mem hr) (H.late_wall hy) e), fun e => congrArg (fun z => Φ (pt z)) e⟩

theorem subI (s : Side) : Icc 0 (u s V) ⊆ I := Icc_subset_Icc_right (H.uI M.mem s).2
theorem subS : Icc (Real.sigmoid (φ V 1)) 1 ⊆ I := Icc_subset_Icc_left (Real.sigmoid_nonneg _)

theorem gw_inj (s : Side) : InjOn (gw Φ a c s) (Icc 0 (u s V)) := fun _ hx _ hy e =>
  lineArc_injOn (H.wal s).line (M.subI s hx) (M.subI s hy) ((M.gw_eq hx hy).1 e)

theorem gw_cont (s : Side) : ContinuousOn (gw Φ a c s) (Icc 0 (u s V)) :=
  M.cont.comp (OnePoint.continuous_coe.comp_continuousOn ((lineArc_continuousOn (H.wal s).line).mono (M.subI s))) fun _ hy => H.late_wall hy

theorem gs_cont : ContinuousOn (gs Φ S) (Icc (Real.sigmoid (φ V 1)) 1) :=
  M.cont.comp (H.run.cF.mono M.subS) fun _ hr => H.late_path M.mem hr

/-- The path is at a contact once. -/
theorem once (hr : r ∈ Icc (Real.sigmoid (φ V 1)) 1) (hr' : r' ∈ Icc (Real.sigmoid (φ V 1)) 1) (hy : y ∈ Z s)
    (e : stp S r = lineArc (wl a c s).pos y) (e' : gs Φ S r' = gs Φ S r) : r' = r :=
  (H.pst s).once hy (M.subS hr') (M.subS hr) (((M.gs_eq hr' hr).1 e').trans e) e

/-- The times of a late lens. -/
theorem late_time (hl : l ∈ lateT T φ V) {v : ℝ} (hv : v ∈ I) : Real.sigmoid (φ l v) ∈ Icc (Real.sigmoid (φ V 1)) 1 :=
  ⟨Real.sigmoid_monotone (hl.2.trans ((H.run.mono l hl.1).monotoneOn i0 hv hv.1)), (Real.sigmoid_lt_one _).le⟩

theorem late_u (hl : l ∈ lateT T φ V) (s : Side) : u s l ∈ Icc 0 (u s V) ∧ w s l ∈ Icc 0 (u s V) := by
  have h1 := (H.late_iff M.mem hl.1 s).1 hl.2
  exact ⟨⟨(H.uI hl.1 s).1, ((H.wal s).uw l hl.1).le.trans h1⟩, (H.wI hl.1 s).1, h1⟩

theorem ex_w (hl : l ∈ T) (s : Side) : Φ l.exit = gw Φ a c s (w s l) := congrArg Φ ((H.wal s).ex l hl)
theorem en_w (hl : l ∈ T) (s : Side) : Φ l.entry = gw Φ a c s (u s l) := congrArg Φ ((H.wal s).en l hl)
theorem ex_s (hl : l ∈ T) : Φ l.exit = gs Φ S (Real.sigmoid (φ l 0)) := congrArg Φ (H.run.stp_exit hl).symm
theorem en_s (hl : l ∈ T) : Φ l.entry = gs Φ S (Real.sigmoid (φ l 1)) := congrArg Φ (H.run.stp_entry hl).symm

theorem cl_img (hl : l ∈ lateT T φ V) : closure (Φ '' l.room) = Φ '' closure l.room := by
  rw [(N38_1Fin.frontier_strip (M.strip l hl)).2.1, image_comp, (H.run.inc l hl.1).1.2.2.2.1.image_eq]

theorem one_lens (hl : l ∈ T) (hl' : l' ∈ T) {p : Sph} (hp : p ∈ closure l.room) (hp' : p ∈ closure l'.room)
    (hn : p ∉ a.packedLine.trace ∩ c.packedLine.trace) : l = l' :=
  H.run.one l hl l' hl' (H.run.str.meet (H.run.inc l hl) (H.run.inc l' hl') hp hp' hn)

/-- Open lenses do not meet the walls. -/
theorem room_off (hl : l ∈ T) {p : Sph} (hp : p ∈ l.room) : p ∉ a.packedLine.trace ∩ c.packedLine.trace := by
  rintro ⟨h1, -⟩
  obtain ⟨y, hy, rfl⟩ := N29_5Fin.packed_point H.run.str.la h1
  obtain ⟨x, hx, e⟩ := hp
  have e : pk x = lineArc a.pos y := OnePoint.coe_injective e
  have hy' : y ∈ Ioo (0:ℝ) 1 := mem_Ioo_of_Diam hy (e ▸ pk_mem x)
  rw [lineArc_mid hy'] at e
  have h3 := pk_injective e
  obtain ⟨z₀, -, h1⟩ := (H.run.inc l hl).2.1
  have h2 : x ∈ upSet a.pos ∩ downSet c.pos := connectedComponentIn_subset _ _ (h1 ▸ hx)
  exact (range_notMem_sides H.run.str.la _).1 (h3 ▸ h2.1)

end Pct

end IGBlueprint.Lib.N50_2Fin

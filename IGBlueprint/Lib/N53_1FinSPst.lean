import IGBlueprint.Lib.N53_1FinSGap
import IGBlueprint.Lib.N53_1FinSDefs
import IGBlueprint.Lib.N53_1FinCRun
import IGBlueprint.Lib.N53_1FinECel

/-!
# Node 53.1, `SideStep`: the past of a label in the cells and on the walls

`Loc`: a path through its cells and a label in the open band, visited at the time `s₀` of the cell `l`. `ps`: the past in the logarithmic plane. In the cell `l` it is the
past of the curve of the cell (`Loc.of_run`, `Loc.to_run`), another cell is in the past or off it (`Loc.whole`), on a wall it is closed upwards (`Loc.up`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N48_4Fin
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_5Fin hiding exists_incident cell_of_incident Below.refl
open IGBlueprint.Lib.N29_7Fin (LiftOK mem_clH)

variable {p : Seed} {d : Walls} {T : Set Lens} {B : Lens → Curve} {φ : Lens → ℝ → ℝ} {S : ℝ → ℂ} {l l' : Lens} {s₀ : ℝ}

/-- The past in the logarithmic plane at the time `τ`. -/
def ps (S : ℝ → ℂ) (τ : ℝ) : Set ℂ := S '' Iic τ

/-- A path through its cells and a label. -/
structure Loc (p : Seed) (d : Walls) (T : Set Lens) (B : Lens → Curve) (φ : Lens → ℝ → ℝ) (S : ℝ → ℂ) (l : Lens) (s₀ : ℝ) : Prop where
  R : Run (wallLines p d).1 (wallLines p d).2 T B φ S
  hl : l ∈ T
  full : ∀ l ∈ T, (B l).trace = closure half
  hits : ∀ l ∈ T, ∀ a b : unitInterval, a < b → ∃ t, a < t ∧ t < b ∧ (B l).run t ∈ half
  s0 : s₀ ∈ Ioo (0:ℝ) 1
  band : S (φ l s₀) ∈ sectorInterior p d

theorem run_ok (R : Run (wallLines p d).1 (wallLines p d).2 T B φ S) (hl : l ∈ T) : LiftOK l := lens_ok R.str.la R.str.lc (R.inc l hl)

theorem lens_inj (R : Run (wallLines p d).1 (wallLines p d).2 T B φ S) (hl : l ∈ T) : InjOn (fun ζ => unpack (l.chart (exchange ζ))) (closure half) := by
  intro x hx y hy e
  have h1 := (lens_point (R.inc l hl).1 (R.cpt l hl) (exch_closure hx)).1
  have h2 := (lens_point (R.inc l hl).1 (R.cpt l hl) (exch_closure hy)).1
  have h3 : l.chart (exchange x) = l.chart (exchange y) := by
    rw [← h1, ← h2]; exact congrArg packed e
  have h4 := (R.inc l hl).1.2.2.2.1.injOn (exch_closure hx) (exch_closure hy) h3
  rw [← N3_2.exchange_exchange x, h4, N3_2.exchange_exchange]

/-- The point of the path over a point of the half-plane. -/
theorem run_lift (R : Run (wallLines p d).1 (wallLines p d).2 T B φ S) (hl : l ∈ T) {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) {w : ℂ} (e : (B l).run r = exchange (pt w)) :
    S (φ l r) = l.liftMap w := by
  rw [R.path l hl r hr]
  show unpack (l.chart (exchange ((B l).run r))) = _
  rw [e, N3_2.exchange_exchange]; rfl

/-- A point of the closed band is in the open band or on a wall. -/
theorem closed_cases (la : ProperLine (wallLines p d).1.pos) (lc : ProperLine (wallLines p d).2.pos) {z : ℂ} (hz : z ∈ sectorClosed p d) :
    z ∈ sectorInterior p d ∨ ∃ e, z ∈ range (wlin p d e) := by
  have h1 := (mem_closure_upSet la).1 hz.1
  have h2 := (mem_closure_downSet lc).1 hz.2
  by_cases h3 : z ∈ upSet (wallLines p d).1.pos
  · by_cases h4 : z ∈ downSet (wallLines p d).2.pos
    · exact .inl ⟨h3, h4⟩
    · exact .inr ⟨.left, mem_range_of_notMem lc h2 h4⟩
  · exact .inr ⟨.right, mem_range_of_notMem la h3 h1⟩

/-- A point of the open band is on no wall. -/
theorem band_off (la : ProperLine (wallLines p d).1.pos) (lc : ProperLine (wallLines p d).2.pos) {z : ℂ} (hz : z ∈ sectorInterior p d) (e : Side) : z ∉ range (wlin p d e) := by
  rintro ⟨t, rfl⟩
  cases e
  · exact (range_notMem_sides lc t).2 hz.2
  · exact (range_notMem_sides la t).1 hz.1

/-- The time of a point of the open band is in a cell. -/
theorem on_band (R : Run (wallLines p d).1 (wallLines p d).2 T B φ S) {s : ℝ} (hs : S s ∈ sectorInterior p d) : ∃ l ∈ T, ∃ r ∈ Ioo (0:ℝ) 1, φ l r = s ∧ S s ∈ points l.dom := by
  rcases R.cov s with ⟨l, hl, r, hr, rfl⟩ | h
  · exact ⟨l, hl, r, hr, rfl, (run_at_cell R hl (Ioo_subset_Icc_self hr) hs).1⟩
  · exact absurd h.1 (band_off R.str.la R.str.lc hs .right)

namespace Loc

variable (L : Loc p d T B φ S l s₀)
include L

theorem s0I : s₀ ∈ Icc (0:ℝ) 1 := Ioo_subset_Icc_self L.s0
theorem ok : LiftOK l := run_ok L.R L.hl
theorem la : ProperLine (wallLines p d).1.pos := L.R.str.la
theorem lc : ProperLine (wallLines p d).2.pos := L.R.str.lc
theorem line (e : Side) : ProperLine (wlin p d e) := by cases e; exacts [L.lc, L.la]

theorem dom_band (hl' : l' ∈ T) : points l'.dom ⊆ sectorInterior p d := Run.dom_gap L.R hl'

/-- The past is closed. -/
theorem closed : IsClosed (ps S (φ l s₀)) := by
  refine isClosed_of_closure_subset fun z hz => ?_
  have h1 : z ∈ closure (ps S (φ l s₀) ∩ {w | w.re ≤ z.re + 1}) := by
    rw [mem_closure_iff_nhds] at hz ⊢
    intro N hN
    obtain ⟨w, hw, hw'⟩ := hz _ (inter_mem hN ((isOpen_Iio (a := z.re + 1)).preimage Complex.continuous_re |>.mem_nhds (by show z.re < z.re + 1; linarith)))
    exact ⟨w, hw.1, hw', (show w.re < z.re + 1 from hw.2).le⟩
  have h2 := (Run.past_cpt L.R (φ l s₀) (z.re + 1)).isClosed
  exact (h2.closure_eq ▸ h1 : z ∈ S '' Iic (φ l s₀) ∩ _).1

/-- The past is in the closed band. -/
theorem sub_closed : ps S (φ l s₀) ⊆ sectorClosed p d := by
  rintro _ ⟨s, -, rfl⟩; exact run_in_closed L.R s

theorem label : S (φ l s₀) ∈ ps S (φ l s₀) := ⟨_, self_mem_Iic, rfl⟩

/-- **The past of the curve of the cell is in the past.** -/
theorem of_run {w : ℂ} (h : exchange (pt w) ∈ (B l).run '' Icc 0 s₀) : l.liftMap w ∈ ps S (φ l s₀) := by
  obtain ⟨r, hr, e⟩ := h
  have hrI : r ∈ Icc (0:ℝ) 1 := ⟨hr.1, hr.2.trans L.s0.2.le⟩
  exact ⟨φ l r, (L.R.mono l L.hl).monotoneOn hrI L.s0I hr.2, run_lift L.R L.hl hrI e⟩

/-- A point of the closed cell which is not on both walls. -/
theorem same_cell (hl' : l' ∈ T) {w : ℂ} (hw : w ∈ closure H \ {0}) (hn : ¬ (l.liftMap w ∈ range (wallLines p d).1.pos ∧ l.liftMap w ∈ range (wallLines p d).2.pos))
    (h : l.liftMap w ∈ closure (points l'.dom)) : l' = l := by
  have hpk : Continuous fun z : ℂ => packed z := OnePoint.continuous_coe.comp continuous_pk
  have h1 : packed (l.liftMap w) ∈ closure l'.room := (image_closure_subset_closure_image hpk) (mem_image_of_mem _ h)
  have h2 : packed (l.liftMap w) ∈ closure l.room := by
    have := (L.R.inc l L.hl).1.2.2.2.1.mapsTo (N4_5.pt_mem_closure_half (mem_clH.1 hw.1))
    rwa [L.ok.chart w hw] at this
  refine (L.R.one l L.hl l' hl' (L.R.str.meet (L.R.inc l L.hl) (L.R.inc l' hl') h2 h1 fun h3 => hn ?_)).symm
  have key : ∀ {a : Passage}, ProperLine a.pos → packed (l.liftMap w) ∈ a.packedLine.trace → l.liftMap w ∈ range a.pos := fun {a} ha h => by
    obtain ⟨s, hs, e⟩ := packed_point ha h
    have e : pk (l.liftMap w) = lineArc a.pos s := OnePoint.coe_injective e
    have h5 : pk (l.liftMap w) ∈ Diam := pk_mem _
    rcases Icc_cases hs with rfl | rfl | h4
    · rw [e, lineArc_zero] at h5; exact absurd h5 neg_one_notMem_Diam
    · rw [e, lineArc_one] at h5; exact absurd h5 one_notMem_Diam
    · rw [lineArc_mid h4] at e; exact ⟨_, (pk_injective e).symm⟩
  exact ⟨key L.la h3.1, key L.lc h3.2⟩

/-- **A point of the cell in the past is in the past of the curve of the cell.** -/
theorem to_run {w : ℂ} (hw : w ∈ closure H \ {0}) (hn : ¬ (l.liftMap w ∈ range (wallLines p d).1.pos ∧ l.liftMap w ∈ range (wallLines p d).2.pos))
    (h : l.liftMap w ∈ ps S (φ l s₀)) : exchange (pt w) ∈ (B l).run '' Icc 0 s₀ := by
  obtain ⟨s, hs, e⟩ := h
  rcases L.R.cov s with ⟨l', hl', r, hr, rfl⟩ | h1
  · have hrI := Ioo_subset_Icc_self hr
    have h2 := Run.mem_cl L.R hl' hrI
    rw [e] at h2
    obtain rfl := L.same_cell hl' hw hn h2
    refine ⟨r, ⟨hr.1.le, ((L.R.mono l' L.hl).le_iff_le hrI L.s0I).1 hs⟩, ?_⟩
    have hc : exchange (pt w) ∈ closure half := exch_closure (N4_5.pt_mem_closure_half (mem_clH.1 hw.1))
    refine lens_inj L.R L.hl ((L.R.ch l' L.hl).sub ⟨r, hrI, rfl⟩) hc ?_
    rw [L.R.path l' L.hl r hrI] at e
    refine Eq.trans e ?_
    show unpack (l'.chart (pt w)) = unpack (l'.chart (exchange (exchange (pt w))))
    rw [N3_2.exchange_exchange]
  · rw [e] at h1; exact absurd h1 hn

theorem to_run' {w : ℂ} (hw : w ∈ H) (h : l.liftMap w ∈ ps S (φ l s₀)) : exchange (pt w) ∈ (B l).run '' Icc 0 s₀ :=
  L.to_run (H_cl hw) (fun h1 => band_off L.la L.lc (L.dom_band L.hl (L.ok.maps hw)) .right h1.1) h

/-- **Another cell with a point of the past is in the past.** -/
theorem whole (hl' : l' ∈ T) (hne : l' ≠ l) {z : ℂ} (hz : z ∈ points l'.dom) (h : z ∈ ps S (φ l s₀)) : points l'.dom ⊆ ps S (φ l s₀) := by
  obtain ⟨s, hs, rfl⟩ := h
  obtain ⟨r, hr, rfl⟩ := Run.time_lens L.R hl' hz
  have h0 := L.R.mono l' hl'
  -- the whole time of the cell is before the label
  have h1 : φ l' 1 ≤ φ l s₀ := by
    by_contra hn
    obtain ⟨r', hr', e⟩ := intermediate_value_Icc hr.2.le ((L.R.cont l' hl').mono (Icc_subset_Icc_left hr.1.le)) ⟨hs, (not_le.1 hn).le⟩
    have h3 : r' < 1 := lt_of_le_of_ne hr'.2 fun h => by
      rw [h] at e; exact hn e.le
    exact hne (L.R.disj l' hl' l L.hl ⟨φ l s₀, ⟨r', ⟨hr.1.trans_le hr'.1, h3⟩, e⟩, s₀, L.s0, rfl⟩)
  intro y hy
  obtain ⟨w, hw, rfl⟩ := (run_ok L.R hl').surj hy
  have h2 : exchange (pt w) ∈ (B l').trace := by rw [L.full l' hl']; exact exch_closure (subset_closure ⟨w, hw, rfl⟩)
  obtain ⟨r', hr', e⟩ := h2
  exact ⟨φ l' r', (h0.monotoneOn hr' i1 hr'.2).trans h1, run_lift L.R hl' hr' e⟩

/-- **On a wall the past is closed upwards.** -/
theorem up (e : Side) {x x' : ℝ} (h : x < x') (hx : wlin p d e x ∈ ps S (φ l s₀)) : wlin p d e x' ∈ ps S (φ l s₀) := by
  obtain ⟨u, w, t, t', P, P', W⟩ := Run.walls2 L.R
  obtain ⟨s, hs, e1⟩ := hx
  have key : ∀ {f : ℝ → ℂ} {Z : Set ℝ} {u w : Lens → ℝ} {P : ℝ → ℝ}, Wal (wallLines p d).1 (wallLines p d).2 T f Z u w → Pst T φ S f Z u w P → S s = f x →
      f x' ∈ ps S (φ l s₀) := fun W hP e1 => by
    obtain ⟨r, hr, h2, h3⟩ := L.R.order W hP (sI x).1 (Real.sigmoid_lt h) (sI x').2 (sI s) (by rw [stp_sig, arc_sig, e1])
    rw [arc_sig] at h3
    rcases Icc_cases hr with rfl | rfl | h4
    · rw [stp_zero] at h3; exact absurd (h3 ▸ pk_mem _) one_notMem_Diam
    · rw [stp_one] at h3; exact absurd (h3 ▸ pk_mem _) neg_one_notMem_Diam
    · rw [stp_mid S h4] at h3
      refine ⟨lt r, ?_, pk_injective h3⟩
      rw [← sig_lt h4] at h2
      exact (Real.sigmoid_lt_iff.1 h2).le.trans hs
  cases e
  · exact key W.W' W.p' e1
  · exact key W.W W.p e1

end Loc

end IGBlueprint.Lib.N53_1Fin

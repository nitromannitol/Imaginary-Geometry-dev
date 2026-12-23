import IGBlueprint.Lib.N53_1FinConPln
import IGBlueprint.Lib.N53_1FinConCht
import IGBlueprint.Lib.N53_1FinConTal
import IGBlueprint.Lib.N29_13FinPas

/-!
# Node 53.1: the arms of a label in a cell, for one sample

`Smp`: the walls, the arms and the good plane fields of the disks of the cone. The arm of the side `e` and the wall of the side `e` have the angle `aa e`.
`no_co`: an arm and the wall of the other side have no common piece. `Smp.merge`: the first time from which the arm runs along its own wall.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine)
open IGBlueprint.Lib.N28_2Fin (Co neg LocArc)
open IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N29_5Fin
open IGBlueprint.Lib.N29_7Fin (LiftOK mem_clH)
open IGBlueprint.Lib.N29_12Fin (Lab Fits Gd Fl rs)
open IGBlueprint.Lib.N29_13Fin (On)
open IGBlueprint.Lib.N62_8Fin (Sample)
open IGBlueprint.Lib.N36_2Fin (ang)

/-- The angle of the wall and of the arm of the side `e`. -/
def aa (e : Side) : ℝ := ang e + π

/-- A plane field which is good for both angles. -/
structure Pg {k : ℝ} (hk : flowing k) (hG : PlaneGraph (sd k)) (F : WPField (sd k).r → PlaneRay) (w : ℂ) (S : Set Sample) (g : PlaneField) : Prop where
  gp : ∀ e e', Gp hk hG F (aa e) (aa e') w S g
  off : ∀ e e', e ≠ e' → ∀ i j s t, ln F (aa e) (rs i) g s = ln F (aa e') (rs j) g t →
    ¬ Co (ln F (aa e) (rs i) g) (ln F (aa e') (rs j) g) s t ∧ ¬ Co (ln F (aa e) (rs i) g) (neg (ln F (aa e') (rs j) g)) s (-t)

variable {p : Seed} {d : Walls} {l : Lens} {hk : flowing p.q} {hG : PlaneGraph (sd p.q)} {F : WPField (sd p.q).r → PlaneRay} {w u : ℂ} {S : Set Sample}
  {g : PlaneField} {c : Side → ℝ → ℂ}

/-- **The arms, the walls and the plane fields of a sample.** -/
structure Smp (p : Seed) (d : Walls) (l : Lens) (hk : flowing p.q) (hG : PlaneGraph (sd p.q)) (F : WPField (sd p.q).r → PlaneRay) (w u : ℂ) (S : Set Sample)
    (g : PlaneField) (c : Side → ℝ → ℂ) : Prop where
  gd : N42_4Fin.Gd p d
  occ : l.occupied p d
  wal : ∀ e t, Fl (U := ⊤) hk hG F (aa e) w p g (wlin p d e) t
  arm : ∀ e, ∀ t > 0, Fl (U := ⊤) hk hG F (aa e) w p g (c e) t
  cont : ∀ e, Continuous (c e)
  zero : ∀ e, ∀ t ≤ 0, c e t = u
  disk : ∀ L : Lab, L.ok ⊤ → ∃ g', Pg hk hG F w S g' ∧ Fits p.q p g L g'
  mem : u ∈ points l.dom
  runs : ∀ e, ∃ t ≥ 0, Runs (c e) (wlin p d e) t

namespace Smp
variable (M : Smp p d l hk hG F w u S g c)
include M

theorem lok : LiftOK l := M.gd.lift M.occ
theorem val : l.valid := M.occ.1.1
theorem line (e : Side) : ProperLine (wlin p d e) := wlin_line M.gd e

/-- A point of the cell is on no wall. -/
theorem dom_off {z : ℂ} (hz : z ∈ points l.dom) (e : Side) : z ∉ range (wlin p d e) := by
  rintro ⟨t, rfl⟩
  have h6 : wlin p d e t ∈ Gap (wallLines p d).1.pos (wallLines p d).2.pos := by
    obtain ⟨q, -, hq⟩ := M.occ.1.2.1
    exact connectedComponentIn_subset _ _ (hq ▸ hz)
  have h7 := gap_out M.gd.two h6 t
  cases e
  exacts [h7.2 rfl, h7.1 rfl]

/-- An arm and the wall of the other side have no common piece, in no direction. -/
theorem no_co' {e s : Side} (h : e ≠ s) {t : ℝ} (ht : 0 < t) {τ : ℝ} (h0 : c e t = wlin p d s τ) :
    ¬ Co (c e) (wlin p d s) t τ ∧ ¬ Co (c e) (neg (wlin p d s)) t (-τ) := by
  obtain ⟨L, x, hL, -, -, hx, -⟩ := N29_13Fin.exists_lab (c e t)
  obtain ⟨g', hg, hf⟩ := M.disk L hL
  obtain ⟨i, v, v', -, -, h1, -⟩ := (M.arm e t ht).chart hL (hg.gp e e).fst hf hx.1 hx.2 one_pos
  obtain ⟨j, y, y', -, -, h2, -⟩ := (M.wal s τ).chart hL (hg.gp s s).fst hf (h0 ▸ hx.1) (h0 ▸ hx.2) one_pos
  obtain ⟨h3, h4⟩ := hg.off e s h i j v y (by rw [h1.pos, h2.pos, h0])
  refine ⟨fun hco => h3 (h1.co.symm.trans ((N29_12Fin.Co.exp hco).trans h2.co)), fun hco => h4 (h1.co.symm.trans (Co.trans ?_ h2.co_neg))⟩
  exact N29_12Fin.Co.exp (y := neg (wlin p d s)) hco

theorem no_co {e s : Side} (h : e ≠ s) {t : ℝ} (ht : 0 < t) {τ : ℝ} (h0 : c e t = wlin p d s τ) : ¬ Co (c e) (wlin p d s) t τ := (M.no_co' h ht h0).1

/-- **An arm which has a common piece with its wall runs along it for ever.** -/
theorem stay {e : Side} {t : ℝ} (ht : 0 < t) {τ : ℝ} (h : Co (c e) (wlin p d e) t τ) : Runs (c e) (wlin p d e) t :=
  run_of_co (M.line e) (M.cont e) (fun s hs τ' h0 => (M.arm e s (ht.trans_le hs)).cr (M.wal e τ') h0) h

/-- **The merging time.** -/
theorem merge (e : Side) : ∃ T > 0, Runs (c e) (wlin p d e) T ∧ ∀ t > 0, Runs (c e) (wlin p d e) t → T ≤ t :=
  first_run (M.line e) (M.cont e) (by rw [M.zero e 0 le_rfl]; exact M.dom_off M.mem e) (M.runs e)

end Smp

/-! ### The path in the half-plane -/

/-- The point of the closed half-plane over a point of the band. -/
def bk (l : Lens) : ℂ → ℂ := Function.invFunOn l.liftMap (closure H \ {0})

/-- The points of the band over the closed half-plane. -/
def Cl (l : Lens) : Set ℂ := l.liftMap '' (closure H \ {0})

theorem bk_lift (hL : LiftOK l) {z : ℂ} (hz : z ∈ closure H \ {0}) : bk l (l.liftMap z) = z := hL.inj.leftInvOn_invFunOn hz

theorem bk_mem {z : ℂ} (hz : z ∈ Cl l) : bk l z ∈ closure H \ {0} ∧ l.liftMap (bk l z) = z := ⟨Function.invFunOn_mem hz, Function.invFunOn_eq hz⟩

theorem dom_cl (hL : LiftOK l) : points l.dom ⊆ Cl l := fun z hz => by
  obtain ⟨y, hy, rfl⟩ := hL.surj hz
  exact ⟨y, H_cl hy, rfl⟩

theorem dom_iff (hL : LiftOK l) {z : ℂ} (hz : z ∈ Cl l) : bk l z ∈ H ↔ z ∈ points l.dom := by
  refine ⟨fun h => (bk_mem hz).2 ▸ hL.maps h, fun h => ?_⟩
  obtain ⟨y, hy, rfl⟩ := hL.surj h
  rwa [bk_lift hL (H_cl hy)]

/-- A path in the band gives a path in the closed half-plane. -/
theorem bk_cont (hL : LiftOK l) (hv : l.valid) {b : ℝ → ℂ} {I : Set ℝ} (hb : ContinuousOn b I) (hm : ∀ r ∈ I, b r ∈ Cl l) : ContinuousOn (fun r => bk l (b r)) I := by
  refine inv_cont' hv.2.2.1 hv.2.2.2.1.injOn isClosed_closure.isCompact (fun r hr => N4_5.pt_mem_closure_half (mem_clH.1 (bk_mem (hm r hr)).1.1)) ?_
  refine ((OnePoint.continuous_coe.comp continuous_pk).comp_continuousOn hb).congr fun r hr => ?_
  show l.chart (pt _) = pt (pk (b r))
  rw [hL.chart _ (bk_mem (hm r hr)).1, (bk_mem (hm r hr)).2]

/-- A point of the band off the cell is over a real point. -/
theorem real_of (hL : LiftOK l) {z : ℂ} (hz : z ∈ Cl l) (h : z ∉ points l.dom) : ∃ (s : Side) (y : ℝ), y ∈ s.ray ∧ bk l z = y ∧ z = l.liftMap y := by
  have h1 := bk_mem hz
  have h2 : (bk l z).im = 0 := le_antisymm (not_lt.1 fun h3 => h ((dom_iff hL hz).1 h3)) (mem_clH.1 h1.1.1)
  have h3 : bk l z = ((bk l z).re : ℂ) := Complex.ext rfl (by simp [h2])
  have h4 : (bk l z).re ≠ 0 := fun h => h1.1.2 (by show bk l z = 0; rw [h3, h]; rfl)
  rcases h4.lt_or_gt with h | h
  · exact ⟨.left, _, by simp [Side.ray, Side.sign, h], h3, by rw [← h3]; exact h1.2.symm⟩
  · exact ⟨.right, _, by simpa [Side.ray, Side.sign] using h, h3, by rw [← h3]; exact h1.2.symm⟩

end IGBlueprint.Lib.N53_1Fin

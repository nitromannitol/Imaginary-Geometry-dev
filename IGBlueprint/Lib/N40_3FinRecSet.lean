import IGBlueprint.Lib.N40_3FinRecCnt
import IGBlueprint.Lib.N40_3FinRecLaw

/-!
# Node 40.3: arcs after a fixed time, at a fixed state

`Arcs p L V w q r v b h`: the arc of the ray `b` on the times `[r, v]`, new after the time `q` and in the labelled disc `L`,
is represented for the field `h`. `null_bad`: at every good state of the time `q` without marks at the tip almost every
disk pair of the state has represented arcs in every continuation.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_3Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N40_2Cor IGBlueprint.Lib.N40_2Rep IGBlueprint.Lib.N27_3Fin
open IGBlueprint.Lib.N22_1Fin (SamePast Adm Leaves)
open IGBlueprint.Lib.N43_1Fin (Basis)
open IGBlueprint.Lib.N28_2Fin (arc)
open IGBlueprint.Lib.N27_5Fin (HitsK sheetF)
open IGBlueprint.Lib.N29_12Fin (Lab rs)

variable {p : Seed} {S : List (ℝ × ℤ)} {j : ℕ} {θ K : ℝ} {L : Lab} {V : Window} {ι : Type} {w : ι → Window × Window}
  {q r v : ℝ} {b : PlaneRay} {h : PlaneField}

/-- The disc of a label. -/
abbrev bl (L : Lab) : Set ℂ := ball (N28_2Fin.ratC L.q) L.ρ

/-- The arc on `[r, v]` is represented, if it is new after `q` and in the disc. -/
def Arcs (p : Seed) (L : Lab) (V : Window) (w : ι → Window × Window) (q r v : ℝ) (b : PlaneRay) (h : PlaneField) : Prop :=
  v ≤ b.exitTime V → (∀ y ∈ Ioc q v, b.η y ∈ ball (N28_2Fin.ratC L.q - L.sh.z) L.ρ ∧ b.η y ∉ b.trace q) →
    b.η r + L.sh.z ∈ bl L → (∀ y ∈ Icc r v, b.η y + L.sh.z ∈ bl L) →
      HitsK (.flow p.q 0 0) 0 rs w (sheetF p L.sh 0 (ballWin (N28_2Fin.ratC L.q) L.ρ) h) (bl L) (bl L)
        (arc (fun y => b.η y + L.sh.z) r v)

theorem arcs_congr {b' : PlaneRay} (hs : SamePast b' b (b.exitTime V)) (he : b'.exitTime V = b.exitTime V) (hqr : q < r)
    (hrv : r < v) : Arcs p L V w q r v b h → Arcs p L V w q r v b' h := fun H h1 h2 h3 h4 => by
  rw [he] at h1
  have hη : ∀ y ≤ v, b'.η y = b.η y := fun y hy => hs.η (hy.trans h1)
  have ht : b'.trace q = b.trace q := hs.trace (by linarith)
  rw [N43_1Fin.arc_congr hrv.le (β := fun y => b.η y + L.sh.z) fun y hy => by simp only [hη y hy.2]]
  refine H h1 (fun y hy => ?_) (by rw [← hη r hrv.le]; exact h3) fun y hy => by rw [← hη y hy.2]; exact h4 y hy
  have := h2 y hy
  rwa [hη y hy.2, ht] at this

theorem arcs_exit (hl : Leaves V b) (hqr : q < r) (hrv : r < v) :
    Arcs p L V w q r v (b.exitRay V) h ↔ Arcs p L V w q r v b h := by
  have hsp : SamePast b (b.exitRay V) (b.exitTime V) := SamePast.absolute b _
  have hT : (b.exitRay V).exitTime V = b.exitTime V := N22_1Fin.exitTime_congr hsp hl le_rfl
  exact ⟨arcs_congr (hT.symm ▸ hsp) hT.symm hqr hrv, arcs_congr hsp.symm hT hqr hrv⟩

/-- The tip of `b` at the time `q` is new and in the disc, with the logarithm of the disc. -/
structure Tip (L : Lab) (q : ℝ) (b : PlaneRay) : Prop where
  new : New b q
  mem : b.η q ∈ bl L
  log : L.sh.log (b.η q) = b.tipLog q

theorem Tip.congr {b' : PlaneRay} (hs : SamePast b' b q) (h : Tip L q b) : Tip L q b' :=
  ⟨new_congr (fun _ hu => hs.η hu) (fun _ hu => hs.X hu) (fun _ hu => congrArg cis (hs.U hu)) le_rfl h.new,
    by rw [hs.η (mem_Iic.2 le_rfl)]; exact h.mem,
    by rw [hs.η (mem_Iic.2 le_rfl), h.log]; exact (N29_1.tipLog_congr (hs.U (mem_Iic.2 le_rfl)) (hs.trace le_rfl)).symm⟩

/-- A state at the time `q` and a disk pair, with a continuation whose arc is not represented. -/
def badZ (p : Seed) (S : List (ℝ × ℤ)) (j : ℕ) (L : Lab) (V : Window) (w : ι → Window × Window) (q r v : ℝ) :
    Set (St × DiskPair) :=
  {x | ∃ b h, (∀ e, Held S j x.1 e → Cnt p e q x.2 b h) ∧ Held S j x.1 b ∧ x.1.2.2.1 = q ∧ Off x.1.2.2.2.2 ∧ Tip L q b ∧
    Leaves V b ∧ Adm p V (b.exitRay V) ∧ ¬ Arcs p L V w q r v b h}

/-- **At a fixed state** almost every disk pair has represented arcs. -/
theorem null_bad [Countable ι] (hp : p.sector K) (hk : flowing p.q) (hs : N40_2Rep.Stage p S j θ) (hsum : turnSum S = p.ρ)
    (hL : L.ok ⊤) (hw : Basis (points ⊤) w) (hV : closure (bl L) ⊆ points V) (hqr : q < r) (hrv : r < v) {y : St}
    (_hy : GoodSt S j y) : ∀ᵐ x ∂dlaw p y.2.2.2.2, (y, x) ∉ badZ p S j L V w q r v := by
  by_cases H : ∃ e, Held S j y e ∧ y.2.2.1 = q ∧ Off y.2.2.2.2 ∧ Tip L q e
  swap
  · refine ae_of_all _ fun x hx => ?_
    obtain ⟨b, h, -, h1, h2, h3, h4, -⟩ := hx
    exact H ⟨b, h1, h2, h3, h4⟩
  obtain ⟨e, he, rfl, hoff, ht⟩ := H
  have hz : L.sh.z = 0 := rfl
  have h1 := core (p := p) (e := e) (s := y.2.2.1) (V := V) (N := ⊤) (l := L.sh) (c := N28_2Fin.ratC L.q) (ρ := L.ρ)
    (q := rs) (w := w) hp.2.2.1 hk (RepDisk.diskKernels_diskK (b := p.b) (C := p.C) hp.2.2.1.1)
    (sums_of hs hp hsum he.shp he.ord) hoff he.gen ht.new he.w N29_12Fin.rs_denseList hw 0 (fun _ _ => trivial)
    (by rw [hz, sub_zero]; exact hV) (by rw [hz, sub_zero]; exact hL.notMem) hL.over (by rw [hz, sub_zero]; exact ht.mem)
    (by rw [hz, add_zero, ht.log]; simp [deck])
  filter_upwards [h1] with x hx
  rintro ⟨b, h, g1, -, -, -, -, g2, g3, g4⟩
  exact g4 fun a1 a2 a3 a4 => hx b h (g1 e he) g2 g3 r v hqr hrv a1 a2 _ _ isOpen_ball isOpen_ball a3 a4

end IGBlueprint.Lib.N40_3Fin

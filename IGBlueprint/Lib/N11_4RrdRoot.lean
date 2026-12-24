import IGBlueprint.Lib.N11_4RrdChd
import IGBlueprint.Lib.N11_4Rot

/-!
# Node 11.4: `ReadStep`, and the room lemma

The two pairs of closed sets of `ReadStep` are chosen by the physical side: at a wall two half planes, at a label the sets `tHi`, `tLo`
of its broad tube (`N11_4RrdTub`). Beside a walk the middle has its longer tube (`LongFlanks`). `Models.clear` separates two shields.
With `trackStep` (`N11_4Rot`) this gives `RoomStmt`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.R11w.Rrd

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdn IGBlueprint.Lib.N11_4Rfl
open IGBlueprint.R11w.Rom IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Fix

variable {J : Junction} {κ : Shape} {r : Side → ℝ} {N₀ : ℕ} {B₀ : ℝ}

theorem arrive_opp' (e : End) (s : Side) : arriveSide e s.opp = (arriveSide e s).opp := by
  cases e <;> cases s <;> rfl

/-- The two sets of a wall. -/
def wHi (e : End) (L n : ℝ) : Set Sph := (bey e ((n + 21 / 16) * L))ᶜ
def wLo (e : End) (L n : ℝ) : Set Sph := (e.near ((n + 11 / 16) * L))ᶜ

theorem wHi_closed (e : End) (L n : ℝ) : IsClosed (wHi e L n) := (isOpen_bey e _).isClosed_compl
theorem wLo_closed (e : End) (L n : ℝ) : IsClosed (wLo e L n) := (N10_9Fin.isOpen_near e _).isClosed_compl

theorem wall_tube {e : End} {L n k : ℝ} {T : Tube} (hL : 0 < L) : Disjoint (wHi e L n) (tLo e L n k T) :=
  disjoint_left.2 fun _ h h' => h'.1 (near_of_not_bey (by nlinarith) h)

theorem tube_wall {e : End} {L n m k : ℝ} {T : Tube} (hL : 0 < L) : Disjoint (tHi e L n m k T) (wLo e L n) :=
  disjoint_left.2 fun _ h h' => h' (near_of_not_bey (by nlinarith) h.1)

/-- Two shields at the offset `t`, beside a box at the offset `s`. -/
theorem tube_tube {e : End} {L s t : ℝ} {S T : Tube} (hL : 0 < L) (h0 : 0 ≤ t - s) (h1 : t - s ≤ L) (hc : Clear e t t (t + 11 * L) S T) :
    Disjoint (tHi e L 8 12 (t - s) S) (tLo e L 8 (t - s) T) := by
  refine disjoint_left.2 fun q h h' => ?_
  have k1 : q ∈ e.near ((8 + 11 / 16) * L) := near_of_not_bey (by nlinarith) h.1
  have k2 : zm e (t - s) q ∈ e.near (5 * L) := zm_near.2 (N10_9Fin.near_mono (by nlinarith) k1)
  have k3 : zm e (t - s) q ∈ body T := by
    rcases h'.2 with (h2 | h2) | h2
    · exact h2
    · exact (h2 k2).elim
    · exact (h2 (N10_9Fin.near_mono (by nlinarith) k1)).elim
  rcases h.2 with h2 | h2
  · obtain ⟨i, hi, h4⟩ := mem_iUnion₂.1 h2
    obtain ⟨l, hl, h5⟩ := mem_iUnion₂.1 k3
    have up : ∀ (T : Tube) (i : ℕ), zm e (t - s) q ∈ closure (T.patch i) →
        dilation (Real.exp (e.sign * t)) (zm e (t - s) q) ∈ closure (patchAt e t T i) := fun T i h =>
      image_closure_subset_closure_image (N17_2Rev.continuous_dilation (Real.exp_pos _)) (mem_image_of_mem _ h)
    refine disjoint_left.1 (hc i l hi hl) ⟨up S i h4, fun h6 => h'.1 ?_⟩ (up T l h5)
    have e1 : dilation (Real.exp (e.sign * t)) (zm e (t - s) q) = zm e (-t) (zm e (t - s) q) := by
      show _ = dilation (Real.exp (-(e.sign * -t))) _
      congr 2; ring
    rw [e1, zm_near, zm_near] at h6
    exact N10_9Fin.near_mono (by nlinarith) h6
  · have h3 : zm e (t - s) q ∈ e.near (10 * L) := near_of_not_bey (by nlinarith) h2
    exact h'.1 (N10_9Fin.near_mono (by nlinarith) (zm_near.1 h3))

/-- The two banks give the readings. -/
theorem reads_of_sides (hL : 0 < J.L) {n : ℝ} (hn : 8 ≤ n) {HiT LoT : Side → Set Sph} (h1 : ∀ t, IsClosed (HiT t)) (h2 : ∀ t, IsClosed (LoT t))
    (h3 : ∀ t : Side, Disjoint (HiT t) (LoT t.opp))
    (h : ∀ x : ArrChord, x.OK J κ r N₀ B₀ → LongFlanks J κ x → ∀ s, Side1 J κ x n s (HiT (arriveSide J.e s)) (LoT (arriveSide J.e s))) :
    ∃ Hi Lo : Side → Set Sph, (∀ s, IsClosed (Hi s)) ∧ (∀ s, IsClosed (Lo s)) ∧ (∀ s : Side, Disjoint (Hi s) (Lo s.opp)) ∧
      ∀ x : ArrChord, x.OK J κ r N₀ B₀ → LongFlanks J κ x → ∃ y z : Side → ℝ, Reads J.e J.L n Hi Lo (x.zoomed J κ) r y z := by
  refine ⟨fun s => HiT (arriveSide J.e s), fun s => LoT (arriveSide J.e s), fun s => h1 _, fun s => h2 _, fun s => ?_, fun x ok hl => ?_⟩
  · show Disjoint _ (LoT (arriveSide J.e s.opp))
    rw [arrive_opp']; exact h3 _
  · choose P F c₁ c₂ B S sub using h x ok hl
    refine reads_of_shores hL B S fun s u hu hnear hP => ?_
    have hs : s.sign * u ∈ s.ray := by
      show 0 < s.sign * (s.sign * u)
      cases s <;> simp [Side.sign, hu]
    have ha : |s.sign * u| = u := by cases s <;> simp [Side.sign, abs_of_pos hu]
    have h4 := (ok.readings s _ hs (N10_9Fin.near_mono (by nlinarith) hnear)).1 fun h5 => hP (sub s (mem_image_of_mem (arrShift J κ x) h5))
    rwa [ha] at h4

theorem offs (hJ : J.OK) : 0 ≤ ((max J.a J.b : ℕ) : ℝ) * J.L - J.a * J.L ∧ ((max J.a J.b : ℕ) : ℝ) * J.L - J.a * J.L ≤ J.L := by
  have hL := hJ.pos
  have h1 : (J.a : ℝ) ≤ ((max J.a J.b : ℕ) : ℝ) := by exact_mod_cast le_max_left _ _
  have h2 : ((max J.a J.b : ℕ) : ℝ) ≤ 1 := by exact_mod_cast max_le hJ.small.1 hJ.small.2.1
  have h3 : (0 : ℝ) ≤ J.a := Nat.cast_nonneg _
  constructor <;> nlinarith

/-- **`ReadStep`.** -/
theorem readStep : ReadStep := by
  intro J κ hL64 hS r N₀ B₀
  have hJ := hS.ok
  have hL : 0 < J.L := hJ.pos
  obtain ⟨o1, o2⟩ := offs hJ
  classical
  cases κ with
  | free => exact (hS.shape rfl).elim
  | redraw =>
    set k := ((max J.a J.b : ℕ) : ℝ) * J.L - J.a * J.L with hk
    let act : Side → Prop := fun t => J.e.wallValue (J.p.wall t) ≠ 0
    refine reads_of_sides (n := 8) hL le_rfl (HiT := fun t => if act t then tHi J.e J.L 8 12 k (J.A.edge J.h t).broad else wHi J.e J.L 8)
      (LoT := fun t => if act t then tLo J.e J.L 8 k (J.A.edge J.h t).broad else wLo J.e J.L 8) (fun t => ?_) (fun t => ?_) (fun t => ?_)
      fun x ok hlong s => ?_
    · split_ifs
      exacts [tHi_closed _ _ _ _ _ _, wHi_closed _ _ _]
    · split_ifs
      exacts [tLo_closed _ _ _ _ _, wLo_closed _ _ _]
    · by_cases h1 : act t <;> by_cases h2 : act t.opp
      · rw [ite_eq_left h1, ite_eq_left h2]
        exact tube_tube hL o1 o2 ((hJ.models.clear _ _ _ _ _ hJ.fits t h1).2.2 t.opp (by cases t <;> simp [Side.opp]) h2)
      · rw [ite_eq_left h1, ite_eq_right h2]; exact tube_wall hL
      · rw [ite_eq_right h1, ite_eq_left h2]; exact wall_tube hL
      · exfalso
        obtain ⟨s, hs⟩ := hS.active
        cases s <;> cases t <;> first | exact h1 hs | exact h2 hs
    · have hK : ∀ y ∈ (J.box .redraw).K, Staged J.e J.L y := fun y hy => ((hJ.central.midCompact J.i).2 y hy).2.2.2.2.1
      have hfl := ok.flanks (arriveSide J.e s)
      generalize ht : arriveSide J.e s = t at hfl ⊢
      by_cases h1 : act t
      · rw [ite_eq_left h1, ite_eq_left h1]
        have hfl' : J.flankOK (some (J.edgePiece t)) t x.D (x.height J .redraw) (x.c t) := by
          have e1 : J.flank .redraw t = some (J.edgePiece t) := ite_eq_left h1
          rwa [e1] at hfl
        subst ht
        exact bank_tube hL ok hK le_rfl (abs_le.2 ⟨by linarith, o2⟩) (by nlinarith)
          ((hJ.models.edgeBox J.h _ h1).box ▸ (hJ.models.edgeBox J.h _ h1).valid.1) (hJ.models.edgeThrough J.h _ h1)
          (fun y hy => ((hJ.central.edgeCompact J.h _ h1).2 y hy).2.2.2.1) rfl hfl'.1 hfl'.2
          (hS.guard.redraw J.i J.h J.j J.a J.b hJ.fits _ h1).rise
      · rw [ite_eq_right h1, ite_eq_right h1]
        have hfl' : J.flankOK none t x.D (x.height J .redraw) (x.c t) := by
          have e1 : J.flank .redraw t = none := ite_eq_right h1
          rwa [e1] at hfl
        subst ht
        exact bank_wall hL ok hK le_rfl hfl'
  | walk s₀ =>
    have ha : J.e.wallValue (J.p.wall s₀) ≠ 0 := hS.allows
    set k := J.a * J.L - ((max J.a J.b : ℕ) : ℝ) * J.L with hk
    refine reads_of_sides (n := 12) hL (by norm_num) (HiT := fun t => if t = s₀ then wHi J.e J.L 12 else tHi J.e J.L 12 16 k (J.A.mid J.i).longer)
      (LoT := fun t => if t = s₀ then wLo J.e J.L 12 else tLo J.e J.L 12 k (J.A.mid J.i).longer) (fun t => ?_) (fun t => ?_) (fun t => ?_)
      fun x ok hlong s => ?_
    · split_ifs
      exacts [wHi_closed _ _ _, tHi_closed _ _ _ _ _ _]
    · split_ifs
      exacts [wLo_closed _ _ _, tLo_closed _ _ _ _ _]
    · by_cases h1 : t = s₀
      · rw [ite_eq_left h1, ite_eq_right (by subst h1; cases t <;> simp [Side.opp])]; exact wall_tube hL
      · rw [ite_eq_right h1, ite_eq_left (by cases t <;> cases s₀ <;> simp_all [Side.opp])]; exact tube_wall hL
    · have hK : ∀ y ∈ (J.box (.walk s₀)).K, Staged J.e J.L y := fun y hy => ((hJ.central.edgeCompact J.h s₀ ha).2 y hy).2.2.2.1
      have hfl := ok.flanks (arriveSide J.e s)
      have hlg := hlong s₀ (arriveSide J.e s) rfl
      generalize ht : arriveSide J.e s = t at hfl hlg ⊢
      by_cases h1 : t = s₀
      · rw [ite_eq_left h1, ite_eq_left h1]
        have hfl' : J.flankOK none t x.D (x.height J (.walk s₀)) (x.c t) := by
          have e1 : J.flank (.walk s₀) t = none := ite_eq_left h1
          rwa [e1] at hfl
        subst ht
        exact bank_wall hL ok hK (by norm_num) hfl'
      · rw [ite_eq_right h1, ite_eq_right h1]
        have hfl' : J.flankOK (some J.midPiece) t x.D (x.height J (.walk s₀)) (x.c t) := by
          have e1 : J.flank (.walk s₀) t = some J.midPiece := ite_eq_right h1
          rwa [e1] at hfl
        subst ht
        exact bank_tube (A := { J.A.mid J.i with broad := (J.A.mid J.i).longer }) hL ok hK (by norm_num) (abs_le.2 ⟨by linarith, by linarith⟩)
          (by nlinarith) ((hJ.models.midBox J.i).box ▸ (hJ.models.midBox J.i).valid.1) (hJ.models.midThrough J.i).2
          (fun y hy => ((hJ.central.midCompact J.i).2 y hy).2.2.2.2.1) rfl ⟨hfl'.1.1, hfl'.1.2.1, hlg h1⟩ hfl'.2
          (hS.guard.side J.i J.h J.j J.a J.b hJ.fits s₀ ha).rise

/-- **The room lemma.** -/
theorem roomStmt : RoomStmt := room_of_steps N11_4Rot.trackStep readStep

end IGBlueprint.R11w.Rrd

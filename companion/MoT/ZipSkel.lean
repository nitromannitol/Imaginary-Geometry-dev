import MoT.ZipDisk

/-!
# The zipper, part 4: one side of the figure as a glued space, its contour, its disks

Text, Section 35: "each side by itself, with the mating undone, is a doubly forested wedge of weight `k-2` … Let `P(t)` on this single
side be the outward forest contour of `X` for `t ≥ 0` and the contour of `X^-` at `-t` for `t ≤ 0`."
The glued space is `For.pts`: the exterior chain with a forest on each of its two banks, as a set of points `For.Pos`.
On side `e` the forest of the chord sits on the bank `e.opp` of the exterior, the added forest on the real bank `e`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Zip

variable {γ : ℝ} {e : Side}

/-- `d` lists the exterior beads of side `e` of the chord, in order. -/
def IsExtList (γ : ℝ) (x : HField × Curve) (e : Side) (d : CutData) : Prop := d.Of γ half (For.extWalls e) (one x)

/-- The two forests of one side of the figure, named by their placement. -/
def twoForests : (e : Side) → For.Forest γ e → For.Forest γ e.opp → For.Forests γ
  | .left, F, G => fun | .left => some F | .right => some G
  | .right, F, G => fun | .left => some G | .right => some F

/-- The doubly forested side as a space. -/
def sideSpace (γ : ℝ) (ch : RawChain HField) (F : For.Forest γ e) (G : For.Forest γ e.opp) : Set For.Pos :=
  For.pts γ ch (twoForests e F G)

def skel (γ : ℝ) (ch : RawChain HField) (F : For.Forest γ e) (G : For.Forest γ e.opp) (t : ℝ) : For.Pos :=
  if 0 ≤ t then For.contourPt γ ch F t.toNNReal else For.contourPt γ ch G (-t).toNNReal

/-- The boundary point with coordinate `z`: length `z` from the root in the direction of the sweep of side `e`, counterclockwise on the
left, clockwise on the right. "Use the same coordinate direction on disks at `r < 0` as on this side at `r > 0`." -/
def zPt (γ : ℝ) (e : Side) (g : HField) (z : ℝ) : Sph := For.bdryPt γ g (e.select z (perim γ g - z))

/-- The length of the glued bank of the exterior up to the closing mark of the bead `i`: `A` of Section 29. -/
def gluedEnd (γ : ℝ) (e : Side) (ch : RawChain HField) (i : ℕ) : ℝ := (⨆ x : ℝ, bankPos γ ch e.opp i x).toReal

/-- **The disk of the time `r`** on one side: its closed disk `φ : closure ℍ → side` with the root at `∞`, and its field. Below: the disks
of the added forest, at the time of first encounter with a minus sign. Above: the disks at their disconnection, that is at `τ_v(0)` for a
circle disk and at `τ_A` for an exterior bead (Lemma 29.1). -/
inductive DiskAt (γ : ℝ) (ch : RawChain HField) (F : For.Forest γ e) (G : For.Forest γ e.opp) : ℝ → (Sph → For.Pos) → HField → Prop
  | below (v : ℝ≥0) (hv : v ∈ Lev.jumps G.path) : DiskAt γ ch F G (-(v : ℝ)) (For.diskPt γ ch G v) (G.disk v).rep
  | circle (v : ℝ≥0) (hv : v ∈ Lev.jumps F.path) :
      DiskAt γ ch F G (Lev.circleTime F.path v 0 : ℝ≥0) (For.diskPt γ ch F v) (F.disk v).rep
  | bead (i : ℕ) (hi : (ch i).isSome) :
      DiskAt γ ch F G (Lev.lineTime F.path (gluedEnd γ e ch i) : ℝ≥0) (For.beadPt ch i) (fieldAt ch i)

/-! ## Tests -/

theorem mem_contour (ch : RawChain HField) {s : Side} {G : For.Forest γ s} {Fs : For.Forests γ} (h : Fs s = some G) (t : ℝ≥0) :
    For.contourPt γ ch G t ∈ For.pts γ ch Fs := Or.inr (Or.inl (Or.inr ⟨s, G, t, h, rfl⟩))

theorem twoForests_self (F : For.Forest γ e) (G : For.Forest γ e.opp) : twoForests e F G e = some F := by cases e <;> rfl
theorem twoForests_opp (F : For.Forest γ e) (G : For.Forest γ e.opp) : twoForests e F G e.opp = some G := by cases e <;> rfl

theorem skel_mem (ch : RawChain HField) (F : For.Forest γ e) (G : For.Forest γ e.opp) (t : ℝ) :
    skel γ ch F G t ∈ sideSpace γ ch F G := by
  unfold skel sideSpace
  split_ifs
  · exact mem_contour ch (twoForests_self F G) _
  · exact mem_contour ch (twoForests_opp F G) _

/-- "At zero the opening points are identified": both contours start at the initial point. (The perimeters of the disks are the sizes of
the jumps, almost surely; an inequality is enough.) -/
theorem contour_zero (ch : RawChain HField) {s : Side} {G : For.Forest γ s} (hG : Lev.IsGoodPath G.path)
    (hs : ∀ r ∈ Lev.jumps G.path, For.rootLen γ (G.disk r).rep univ ≤ ENNReal.ofReal (Lev.jump G.path r)) :
    For.contourPt γ ch G 0 = For.origin := by
  have hl : Lev.lineCoord G.path 0 = 0 := by simp [Lev.lineCoord, Lev.infOn, hG.zero]
  have hb : For.onBank γ ch s.opp 0 = (0, fun _ => pt 0) := by
    unfold For.onBank For.bankVec; simp
  have hv : G.vec 0 = fun _ => pole := by
    funext r
    unfold For.Forest.vec For.Forest.onCircle
    split_ifs with hr
    · have h0 : 0 < r := pos_iff_ne_zero.2 fun h => by
        subst h
        have h1 : 0 < G.path 0 - Function.leftLim G.path 0 := hr
        rw [leftLim_eq_of_eq_bot _ (by simp)] at h1
        simp at h1
      have hh : Lev.height G.path r 0 = 0 := ite_eq_left h0
      rw [hh, sub_zero]
      unfold For.bdryPt
      cases s
      · exact ite_eq_right fun h => absurd (hs r hr) (not_le.2 h.2)
      · exact ite_eq_right fun h => lt_irrefl _ h.1
    · rfl
  unfold For.contourPt For.origin
  rw [hl, hb, hv]
  simp

end MoT.Zip

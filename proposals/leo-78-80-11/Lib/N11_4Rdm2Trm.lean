import IGBlueprint.Lib.N11_4Rdm2Defs
import IGBlueprint.Lib.N10_8FinSym
import IGBlueprint.Lib.N17_2Ends
import IGBlueprint.Lib.N12_1FinEnd
import IGBlueprint.Lib.N11_1FinAsmB

/-! # Node 11.4: the trimmed record of a middle chord, and windows

`trim_eq`: the trimmed record of the middle chord of the walks `w` after the path `u` is the Borel function `tau` of the record of `w` and
the crossing of `u`. `win_near`: the window of a gate lies in the region near the end. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Rdm2
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4ProtectedStroke
open IGBlueprint.R11w IGBlueprint.R11w.Redrawn IGBlueprint.R11w.Wall IGBlueprint.Lib.N11_4Rdd2 IGBlueprint.Lib.N11_4Rdl

/-- The trimmed record, from the record `S` of the walks and the crossing `q`. -/
def tau (D₀ D₁ : ℝ) (x : Walks × Curve) : (ℝ × ℝ) × Key := ((D₀, D₁), (fun t => walkArc x.1 t false, x.2))

theorem meas_tau (D₀ D₁ : ℝ) : Measurable (tau D₀ D₁) := by
  refine measurable_const.prodMk (Measurable.prodMk (measurable_pi_iff.2 fun t => ?_) measurable_snd)
  cases t
  · exact N12_1Fin.measurable_rev.comp (measurable_snd.comp (measurable_fst.comp measurable_fst))
  · exact N12_1Fin.measurable_rev.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))

theorem cut_eq {A : Labels} {p : Profile} {e : End} {J : Junction} (eA : J.A = A) (ep : J.p = p) (ee : J.e = e) {h : Fin A.w}
    (eh : (h : ℕ) = J.h) (t : Side) (D : ℝ) :
    cutOf J .redraw t D = if e.activePart (p.wall t) false then (A.edge h t).gate e (J.deep D) else extendedLevel e (J.deep D) := by
  subst eA ep ee
  obtain rfl : h = J.h := Fin.ext eh
  unfold cutOf
  by_cases hw : J.e.wallValue (J.p.wall t) ≠ 0
  · rw [show J.flank .redraw t = some (J.edgePiece t) by simp [Junction.flank, hw],
      ite_eq_left (show J.e.activePart (J.p.wall t) false from by simpa [End.activePart] using hw)]
    rfl
  · rw [show J.flank .redraw t = none by simp [Junction.flank, not_not.1 hw],
      ite_eq_right (show ¬ J.e.activePart (J.p.wall t) false from by simpa [End.activePart] using hw)]

theorem trim_eq {A : Scheme} {k : ℝ} {p : Profile} {L D D₀ D₁ : ℝ} {J₀ J₁ : Junction} (hB : Based p L A J₀ J₁) {C : Copy A}
    (ht : Tied p L J₀ J₁ C D D₀ D₁) (w : Walks) (u : Curve) :
    trim J₀ J₁ .redraw (mch k p J₀ D₀ D₁ w u) = tau D₀ D₁ ((recEnds C p L D w).1, (box₀ J₀).box.crossing u) := by
  have e1 : (mch k p J₀ D₀ D₁ w u).cross J₀ .redraw = (box₀ J₀).box.crossing u := by
    show (box₀ J₀).box.crossing (zoomEnd J₀.e (h₀ J₀ D₀) (zoomEnd J₀.e (-(h₀ J₀ D₀)) u)) = _
    rw [zoom_neg_cancel]
  have e2 : ∀ t : Side, ((mch k p J₀ D₀ D₁ w u).c t).betweenCuts
      (fun e => if e = J₀.e then cutOf J₀ .redraw t D₀ else cutOf J₁ .redraw t D₁) = walkArc (recEnds C p L D w).1 t false := by
    intro t
    have a : (mch k p J₀ D₀ D₁ w u).c t = walkArc w t false := by cases t <;> rfl
    have b : walkArc (recEnds C p L D w).1 t false = (walkArc w t false).betweenCuts (C.wCut p L D t false) := by
      cases t <;> exact N14_1.rev_rev_curve _
    rw [a, b]
    congr 1
    funext e
    have c₀ := cut_eq hB.lab₀ hB.prof hB.bot ht.edge₀ t D₀
    have c₁ := cut_eq hB.lab₁ (hB.ends.profile.symm.trans hB.prof) hB.top ht.edge₁ t D₁
    rw [← ht.deep₀] at c₀
    rw [← ht.deep₁] at c₁
    rw [hB.bot]
    cases e
    · rw [ite_eq_left rfl, c₀]; rfl
    · rw [ite_eq_right (by decide), c₁]; rfl
  exact Prod.ext rfl (Prod.ext (funext e2) e1)

/-! ### Windows -/

theorem InOrder.mono {a b : ChordData} {Z Z' : Region} (h : Z ⊆ Z') (H : InOrder a b Z') : InOrder a b Z :=
  fun O h1 h2 x x' y y' hx hx' => H O h1 (h2.trans (inter_subset_inter_right _ (preimage_mono h))) x x' y y' (h hx) (h hx')

/-- The window of a gate near the end `e` at the height `D` lies near that end. -/
theorem band_sub_near (e : End) {c D H R a : ℝ} (hc : |c - e.sign * D| ≤ H) (ha : H + R < a) : band c R ⊆ e.near (D - a) := by
  rintro z ⟨h1, h2⟩
  have h3 := abs_le.1 hc
  have n1 : z ≠ pole := fun h => h1 (Or.inl h)
  have n2 : z ≠ pt 0 := fun h => h2 (Or.inl h)
  have l1 : level z ≤ c + R := by
    by_contra h
    exact h1 (Or.inr ⟨n2, not_le.1 h⟩)
  have l2 : c - R ≤ level z := by
    by_contra h
    exact h2 (Or.inr ⟨n1, not_le.1 h⟩)
  cases e with
  | bottom =>
    have s : End.bottom.sign * D = -D := by show (-1) * D = _; ring
    rw [s] at h3
    exact Or.inr ⟨n1, show level z < -(D - a) by linarith [h3.2]⟩
  | top =>
    have s : End.top.sign * D = D := by show 1 * D = _; ring
    rw [s] at h3
    refine Or.inr ⟨fun h => n2 ?_, ?_⟩
    · exact N10_8Fin.exch_eq_pole.1 h
    · show level (exchange z) < -(D - a)
      rw [N10_8Fin.level_exch n2 n1]
      linarith [h3.1]

theorem agrees_union {a b : ChordData} {Z Z₀ Z₁ : Region} (h : Z ⊆ Z₀ ∪ Z₁) (h₀ : a.agrees b Z₀) (h₁ : a.agrees b Z₁) :
    a.agrees b Z := by
  refine ⟨?_, fun u hu hz => (h hz).elim (h₀.2.1 u hu) (h₁.2.1 u hu), fun u hu hz => (h hz).elim (h₀.2.2 u hu) (h₁.2.2 u hu)⟩
  ext q
  refine and_congr_left fun hq => ?_
  rcases h hq with h | h
  · have := congrArg (q ∈ ·) h₀.1
    simpa [h] using this
  · have := congrArg (q ∈ ·) h₁.1
    simpa [h] using this

end IGBlueprint.Lib.N11_4Rdm2

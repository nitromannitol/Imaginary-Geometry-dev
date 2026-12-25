import MoT.S16C3AD
import MoT.Sk16Fib
import MoT.S16C3BB

/-!
# Piece 16.C3a, part E: the pieces of the plane cut along both curves, seen from the two cuts

`Cfg γ h A B d c`: the plane is cut along `A` (list `d`), and `B` crosses the beads by the chords `c`. A piece of the other cut (first along `B`, then along the
chords of `A`) which has `A` on the bank `s` is a piece of this cut on the side `s` (`link`); so the two give the same bank times and, up to a dilation, the same
chart. Consequence `read`: the length of its bank `s`, on the times of `A`, is the part of the length of one bead of `d` in an interval of time.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint MoT.Anc MoT.Sk16
open IGBlueprint.Lib.N5_3Fin (Good)

namespace MoT.S16C3A

variable {γ : ℝ} {h : PlaneField} {A B : Curve} {d d' : CutData} {c c' : ℕ → Curve} {s : Side}

/-- `p` is a piece on the side `s` of the chord `c`. (The same words as `S13V.PieceOn`; `S13VA` cannot be imported together with `S08S1`: two modules of the
library which they use define the same name.) -/
abbrev PieceOn (c : Curve) (s : Side) (p : Piece) : Prop := IsPiece half (walls (sideOf s) fun _ : Fin 1 => c) p

/-- `A` has in every interval of time a point off `B`. -/
def Sparse (A B : Curve) : Prop := ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 → ∃ t ∈ Ioo u v, A.run t ∉ B.trace

/-- What is used of the two curves. -/
structure Two (A B : Curve) : Prop where
  onceA : S13C0.OnceDense A
  onceB : S13C0.OnceDense B
  offA : Sparse A B
  offB : Sparse B A

theorem Two.symm (H : Two A B) : Two B A := ⟨H.onceB, H.onceA, H.offB, H.offA⟩

theorem Two.walls (H : Two A B) (s : Side) : S13C0.GoodWalls (AB s A B) where
  once t := by unfold AB; split_ifs; exacts [H.onceA, H.onceB]
  along := by
    cases s
    · exact S13C0.noReverse_of_sparse (c := A) (c' := B) H.offA
    · exact S13C0.noReverse_of_sparse (c := B) (c' := A) H.offB

/-- The plane cut along `A`, crossed by `B`. -/
structure Cfg (γ : ℝ) (h : PlaneField) (A B : Curve) (d : CutData) (c : ℕ → Curve) : Prop where
  two : Two A B
  slit : IsSlitCut γ (h, fun _ => A) d
  geo : SlitGeometry A d
  cross : ∀ m, (d.out m).isSome → S28K1.IsCrossing (d.piece m) B (c m)
  good : ∀ m, (d.out m).isSome → Good (c m)

theorem opp_opp (s : Side) : s.opp.opp = s := by cases s <;> rfl

theorem pole_plane : pole ∉ planeRegion := fun ⟨z, _, e⟩ => OnePoint.coe_ne_infty z e

/-! ## One domain has one side -/

/-- A domain with `A` on the bank `s` and `B` on the other one has not `A` on the bank `s.opp`. -/
theorem one_side (H : Two A B) {P P' : Piece} (hP : IsPiece planeRegion (AB s A B) P) (hP' : IsPiece planeRegion (AB s.opp A B) P') : P.U ≠ P'.U := by
  intro hU
  have hpU : pole ∉ P.U := fun h => by
    obtain ⟨z, -, e⟩ := hP.1; rw [e] at h; exact pole_plane (connectedComponentIn_subset _ _ h).1
  obtain ⟨a, b, k, l, hdet, -, h2⟩ := S13C0.exists_mobius (hP.2 .left).1 (hU ▸ (hP'.2 .left).1) hpU
  have hs2 : s.sign * s.sign = 1 := S16C3B.sign_sq s
  -- a point of the bank `s` at which the change of charts is finite and not zero
  obtain ⟨x₀, hx₀, hn₀⟩ : ∃ x > 0, (a * (s.sign * x) + b) * (k * (s.sign * x) + l) ≠ 0 := by
    by_contra! hcon
    have e1 := mul_eq_zero.1 (hcon 1 one_pos)
    have e2 := mul_eq_zero.1 (hcon 2 two_pos)
    have e3 := mul_eq_zero.1 (hcon 3 three_pos)
    have two : ∀ {u v x y : ℝ}, x ≠ y → u * (s.sign * x) + v = 0 → u * (s.sign * y) + v = 0 → u = 0 ∧ v = 0 := fun {u v x y} hxy i j => by
      have h3 : u * s.sign * (x - y) = 0 := by linarith
      have h4 : u = 0 := by
        rcases mul_eq_zero.1 h3 with h5 | h5
        · exact (mul_eq_zero.1 h5).resolve_right (S16C3B.sign_ne s)
        · exact absurd (sub_eq_zero.1 h5) hxy
      exact ⟨h4, by rw [h4] at i; linarith⟩
    have n12 : (1 : ℝ) ≠ 2 := by norm_num
    have n13 : (1 : ℝ) ≠ 3 := by norm_num
    have n23 : (2 : ℝ) ≠ 3 := by norm_num
    have fin1 : ¬ (a = 0 ∧ b = 0) := fun h => by rw [h.1, h.2] at hdet; simp at hdet
    have fin2 : ¬ (k = 0 ∧ l = 0) := fun h => by rw [h.1, h.2] at hdet; simp at hdet
    rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2
    · exact fin1 (two n12 e1 e2)
    · rcases e3 with e3 | e3
      exacts [fin1 (two n13 e1 e3), fin2 (two n23 e2 e3)]
    · rcases e3 with e3 | e3
      exacts [fin1 (two n23 e2 e3), fin2 (two n13 e1 e3)]
    · exact fin2 (two n12 e1 e2)
  set N : ℝ → ℝ := fun x => a * (s.sign * x) + b with hN
  set D : ℝ → ℝ := fun x => k * (s.sign * x) + l with hD
  have hNc : Continuous N := by fun_prop
  have hDc : Continuous D := by fun_prop
  have hN0 : N x₀ ≠ 0 := left_ne_zero_of_mul hn₀
  have hD0 : D x₀ ≠ 0 := right_ne_zero_of_mul hn₀
  -- the side on which the image is
  obtain ⟨τ, hτ⟩ : ∃ τ : Side, 0 < τ.sign * (N x₀ * D x₀) := by
    rcases lt_or_gt_of_ne hn₀ with h | h
    · exact ⟨.left, by simp only [Side.sign]; linarith⟩
    · exact ⟨.right, by simp only [Side.sign]; linarith⟩
  have hop : IsOpen {x : ℝ | 0 < x ∧ 0 < τ.sign * (N x * D x) ∧ 0 < D x * D x₀} :=
    (isOpen_lt continuous_const continuous_id).inter ((isOpen_lt continuous_const (continuous_const.mul (hNc.mul hDc))).inter
      (isOpen_lt continuous_const (hDc.mul continuous_const)))
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 hop x₀ ⟨hx₀, hτ, mul_self_pos.2 hD0⟩
  rw [Real.ball_eq_Ioo] at hsub
  set J := Ioo (x₀ - ε) (x₀ + ε) with hJ
  have hDn : ∀ x ∈ J, D x ≠ 0 := fun x hx h0 => by have := (hsub hx).2.2; rw [h0, zero_mul] at this; exact lt_irrefl _ this
  let v : ℝ → ℝ := fun x => τ.sign * (N x / D x)
  have hv : MapsTo v J (Ioi 0) := fun x hx => by
    show 0 < τ.sign * (N x / D x)
    have h1 := (hsub hx).2.1
    have h3 : 0 < D x * D x := mul_self_pos.2 (hDn x hx)
    have e : τ.sign * (N x / D x) = τ.sign * (N x * D x) / (D x * D x) := by have := hDn x hx; field_simp
    rw [e]; exact div_pos h1 h3
  have hvc : ContinuousOn v J := continuousOn_const.mul (hNc.continuousOn.div hDc.continuousOn hDn)
  have hvd : ∀ x ∈ J, ∀ y ∈ J, x < y → 0 < s.sign * (N y / D y - N x / D x) := fun x hx y hy hxy => by
    have h1 : 0 < D x * D y := by
      have h2 := mul_pos (hsub hx).2.2 (hsub hy).2.2
      refine pos_of_mul_pos_left (b := D x₀ * D x₀) ?_ (mul_self_pos.2 hD0).le
      calc _ < _ := h2
        _ = _ := by ring
    have e : s.sign * (N y / D y - N x / D x) = (a * l - b * k) * (y - x) / (D x * D y) := by
      have n1 := hDn x hx
      have n2 := hDn y hy
      rw [div_sub_div _ _ n2 n1, mul_div_assoc', mul_comm (D x) (D y)]
      congr 1
      show s.sign * ((a * (s.sign * y) + b) * (k * (s.sign * x) + l) - (k * (s.sign * y) + l) * (a * (s.sign * x) + b)) = _
      calc _ = (s.sign * s.sign) * ((a * l - b * k) * (y - x)) := by ring
        _ = _ := by rw [hs2, one_mul]
    rw [e]; exact div_pos (mul_pos hdet (sub_pos.2 hxy)) h1
  obtain ⟨-, l0, -, l1, lc, lm, li, lf⟩ := hP.2 s
  obtain ⟨-, r0, -, r1, rc, rm, ri, rf⟩ := hP'.2 τ
  rw [AB_self] at lf
  have hpos : J ⊆ Ioi 0 := fun x hx => (hsub hx).1
  have hum : MapsTo (P.u s) J (Icc 0 1) := fun x hx => by
    have : P.u s x ∈ Ioo (P.a s) (P.b s) := li ▸ mem_image_of_mem _ (hpos hx)
    exact ⟨l0.trans this.1.le, this.2.le.trans l1⟩
  have hvm : MapsTo (fun x => P'.u τ (v x)) J (Icc 0 1) := fun x hx => by
    have : P'.u τ (v x) ∈ Ioo (P'.a τ) (P'.b τ) := ri ▸ mem_image_of_mem _ (hv hx)
    exact ⟨r0.trans this.1.le, this.2.le.trans r1⟩
  have hτ2 : τ.sign * τ.sign = 1 := S16C3B.sign_sq τ
  have same : ∀ x ∈ J, A.run (P.u s x) = (AB s.opp A B τ).run (P'.u τ (v x)) := fun x hx => by
    rw [← lf x (hpos hx), ← rf (v x) (hv hx), h2 _ (hDn x hx)]
    show P'.F (realPt (N x / D x)) = P'.F (realPt (τ.sign * (τ.sign * (N x / D x))))
    rw [← mul_assoc, hτ2, one_mul]
  have hJne : x₀ - ε < x₀ + ε := by linarith
  by_cases hs : τ = s
  · -- `A` runs on `B`
    have e : AB s.opp A B τ = B := by rw [hs, AB_flip, AB_self]
    obtain ⟨x₁, m1⟩ := nonempty_Ioo.2 hJne
    obtain ⟨x₂, m2⟩ := nonempty_Ioo.2 m1.2
    have m2' : x₂ ∈ J := ⟨m1.1.trans m2.1, m2.2⟩
    have i1 : P.u s x₁ ∈ Ioo (P.a s) (P.b s) := li ▸ mem_image_of_mem _ (hpos m1)
    have i2 : P.u s x₂ ∈ Ioo (P.a s) (P.b s) := li ▸ mem_image_of_mem _ (hpos m2')
    obtain ⟨t, ht, hn⟩ := H.offA _ _ (hum m1).1 (lm (hpos m1) (hpos m2') m2.1) (hum m2').2
    obtain ⟨x, hx, rfl⟩ : t ∈ P.u s '' Ioi 0 := li ▸ ⟨i1.1.trans ht.1, ht.2.trans i2.2⟩
    have hx' : x ∈ J := ⟨m1.1.trans ((lm.lt_iff_lt (hpos m1) hx).1 ht.1), ((lm.lt_iff_lt hx (hpos m2')).1 ht.2).trans m2'.2⟩
    refine hn ?_
    rw [same x hx', e]; exact Lib.N9_8.run_mem_trace B _
  · -- `A` runs back through itself
    obtain rfl : τ = s.opp := by cases τ <;> cases s <;> simp_all [Side.opp]
    have hso : s.opp.sign = -s.sign := by cases s <;> simp [Side.opp, Side.sign]
    obtain ⟨x, hx, hne⟩ := S13C0.noReverse_self H.onceA (x₀ - ε) (x₀ + ε) (P.u s) (fun x => P'.u s.opp (v x)) hJne (lc.mono hpos)
      (rc.comp hvc hv) (lm.mono hpos) (fun x hx y hy hxy => rm (hv hy) (hv hx) (by
        show s.opp.sign * (N y / D y) < s.opp.sign * (N x / D x)
        have := hvd x hx y hy hxy
        rw [hso]; linarith)) hum hvm
    exact hne (by rw [same x hx, AB_self])

/-! ## Finding the piece -/

variable (X : Cfg γ h A B d c)
include X

theorem Cfg.bead {m : ℕ} (hm : (d.out m).isSome) : IsPiece planeRegion (fun _ => A) (d.piece m) := (piece_of X.slit hm).1

theorem Cfg.field {m : ℕ} (hm : (d.out m).isSome) : fieldAt d.out m = chg γ hWin (localCoord (d.piece m).F) h := by
  obtain ⟨⟨l', g⟩, hg⟩ := Option.isSome_iff_exists.1 hm
  obtain ⟨l, k, u, hr, -, e⟩ := X.slit.1 m l' g hg
  obtain ⟨-, h1⟩ := S13C0.single_eq hr
  rw [S16C3B.fieldAt_eq hg, e, (Prod.mk.inj h1).1]

theorem Cfg.cover {q : Sph} (hq : q ∈ cutPlane A B) : ∃ m, (d.out m).isSome ∧ q ∈ (d.piece m).U := by
  have h1 : q ∈ (A.trace)ᶜ := fun h => hq.2 (Or.inl h)
  obtain ⟨m, ⟨hm, e⟩, -⟩ := X.geo.comps _ ⟨q, h1, rfl⟩
  exact ⟨m, hm, by rw [e]; exact mem_connectedComponentIn h1⟩

theorem Cfg.bead_unique {m m' : ℕ} (hm : (d.out m).isSome) (hm' : (d.out m').isSome) {q : Sph} (h1 : q ∈ (d.piece m).U) (h2 : q ∈ (d.piece m').U) :
    m = m' := by
  have c1 := piece_comp X.slit X.geo hm
  have c2 := piece_comp X.slit X.geo hm'
  exact (X.geo.comps _ c1).unique ⟨hm, rfl⟩ ⟨hm', (S28C3.comp_meet c1 c2 h1 h2).symm⟩

/-- Every component of the plane without both curves is a piece in a bead. -/
theorem Cfg.place {V : Region} (hV : IsComp (cutPlane A B) V) :
    ∃ (m : ℕ) (s : Side) (w : Piece), (d.out m).isSome ∧ PieceOn (c m) s w ∧ (d.piece m).F '' w.U = V := by
  obtain ⟨q, hq, e⟩ := hV
  have hqV : q ∈ V := e ▸ mem_connectedComponentIn hq
  obtain ⟨m, hm, hqm⟩ := X.cover hq
  obtain ⟨D, hD, h1⟩ := comp_down (X.bead hm) (X.good m hm) (X.cross m hm) ⟨q, hq, e⟩ hqV hqm
  obtain ⟨s, w, hw, h2⟩ : ∃ s w, PieceOn (c m) s w ∧ w.U = D := by
    obtain ⟨q, hq, rfl⟩ := S28C3.comp_pocket (X.good m hm) hD
    exact ⟨q.side, S28C3.pocket_piece (X.good m hm) hq⟩
  exact ⟨m, s, w, hm, hw, by rw [h2, h1]⟩

theorem Cfg.chord {m : ℕ} (hm : (d.out m).isSome) : ∃ θ, Tm (d.piece m).F (c m) B θ :=
  chord_tm X.two.onceA X.two.onceB (X.bead hm) (X.good m hm) (X.cross m hm)

theorem Cfg.ray {m : ℕ} (hm : (d.out m).isSome) (s : Side) : ∃ κ, Tm (d.piece m).F (rayCurve s) A κ ∧
    ∀ v ∈ Ioo (0 : ℝ) 1, ∀ x > 0, (rayCurve s).run v = realPt (s.sign * x) → κ v = (d.piece m).u s x := by
  obtain ⟨h1, h2⟩ := (X.bead hm).2 s
  obtain ⟨κ, k1, -, -, k2⟩ := ray_tm h2 h1.2.1 h1.2.2
  exact ⟨κ, k1, k2⟩

theorem Cfg.glue {m : ℕ} (hm : (d.out m).isSome) {w : Piece} (hw : PieceOn (c m) s w) {κ θ : ℝ → ℝ} (K : Tm (d.piece m).F (rayCurve s) A κ)
    (T : Tm (d.piece m).F (c m) B θ) : IsPiece planeRegion (AB s A B) (glue (d.piece m) w s κ θ) :=
  glue_piece (X.bead hm) (X.good m hm) (X.cross m hm) hw K T

theorem Cfg.is_comp {m : ℕ} (hm : (d.out m).isSome) {w : Piece} (hw : PieceOn (c m) s w) : IsComp (cutPlane A B) ((d.piece m).F '' w.U) := by
  have h1 := hw.1
  rw [S12E1.half_walls] at h1
  exact comp_up (X.bead hm) (X.good m hm) (X.cross m hm) h1

/-- **A piece of the other cut is a piece of this one, on the other side of the chord.** -/
theorem Cfg.link (Y : Cfg γ h B A d' c') {m' : ℕ} (hm' : (d'.out m').isSome) {w' : Piece} (hw' : PieceOn (c' m') s.opp w') :
    ∃ m w, (d.out m).isSome ∧ PieceOn (c m) s w ∧ (d.piece m).F '' w.U = (d'.piece m').F '' w'.U := by
  obtain ⟨m, σ, w, hm, hw, e⟩ := X.place (cutPlane_comm B A ▸ Y.is_comp hm' hw')
  suffices hσ : σ = s by subst hσ; exact ⟨m, w, hm, hw, e⟩
  by_contra hne
  obtain rfl : σ = s.opp := by cases σ <;> cases s <;> simp_all [Side.opp]
  obtain ⟨κ, K, -⟩ := X.ray hm s.opp
  obtain ⟨θ, T⟩ := X.chord hm
  obtain ⟨κ', K', -⟩ := Y.ray hm' s.opp
  obtain ⟨θ', T'⟩ := Y.chord hm'
  have h1 := X.glue hm hw K T
  have h2 := Y.glue hm' hw' K' T'
  rw [← AB_flip s.opp A B] at h2
  exact one_side X.two h1 h2 e

/-- The same, from this cut to the other. -/
theorem Cfg.back (Y : Cfg γ h B A d' c') {m : ℕ} (hm : (d.out m).isSome) {w : Piece} (hw : PieceOn (c m) s w) :
    ∃ m' w', (d'.out m').isSome ∧ PieceOn (c' m') s.opp w' ∧ (d'.piece m').F '' w'.U = (d.piece m).F '' w.U :=
  Y.link X hm (by rwa [opp_opp])

end MoT.S16C3A

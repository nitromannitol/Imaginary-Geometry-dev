import IGBlueprint.Lib.N40_2RepNull
import IGBlueprint.Lib.N40_2RepThetaB
import IGBlueprint.Lib.N22_1FinPost

/-!
# Node 40.2, repaired form: the invariant of a run

`Inv F p g S j θ c x`: the pair `x` of a state and a disk field describes the held ray `c` after its last change. The ray
is the ray before the change, continued by the path which `F` reads from `x`. `Inv.step`: after the next change the pair
is `(nxS x, nxB x)`, if this new pair is regular.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_2Rep
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N40_2Cor
open IGBlueprint.Lib.N29_1 (cutExteriorField cutCorrection)

variable {F : CircleWord → DiskField → Radial} {p : Seed} {g : PlaneField} {S : List (ℝ × ℤ)} {j : ℕ} {θ θ' : ℝ}
  {c : HeldRay} {x : St × DiskField} {y : St} {e : PlaneRay} {d : Radial}

/-- The path of the pair, without the continuous version. -/
def rd (F : CircleWord → DiskField → Radial) (x : St × DiskField) : Radial := F x.1.2.2.2.2 x.2

/-- The new pair is regular: its path is regular and its field fills the centre. -/
structure Ok (F : CircleWord → DiskField → Radial) (S : List (ℝ × ℤ)) (j : ℕ) (x : St × DiskField) : Prop where
  frm : From S j x.1.2.2.2.2 (rd F x)
  fil : Fills x.2

structure Inv (F : CircleWord → DiskField → Radial) (p : Seed) (g : PlaneField) (S : List (ℝ × ℤ)) (j : ℕ) (θ : ℝ)
    (c : HeldRay) (x : St × DiskField) : Prop where
  held : Held S j x.1 c.e
  ok : Ok F S j x
  ext : glued j c.e x.1.2.2.1 (rd F x) = c.e
  fld : cutExteriorField p c.e x.1.2.2.1 (shift g (θ * p.σ)) = restrictField punctured x.2
  stages : c.stages = x.1.2.2.2.1
  len : c.stages.length = j
  angle : c.angle = θ
  marks : ∀ u : ℝ≥0, c.marks (x.1.2.2.1 + u) = (rd F x).atCut x.1.2.2.2.2 u

/-- The state is a state of the continued ray. -/
theorem Held.glue (h : Held S j y e) (hj : j < S.length) (hd : From S j y.2.2.2.2 d) :
    Held S j y (glued j e y.2.2.1 d) := by
  have hs := glued_past h hj hd
  refine ⟨h.glued_gen hd, h.glued_nice hj hd, fun t => ?_, fun t => ?_, ?_, fun x hx => ?_, h.ord, h.shp⟩
  · rw [h.U t]; exact (hs.U (mem_Iic.2 (min_le_right _ _))).symm
  · rw [h.X t]; exact (hs.X (mem_Iic.2 (min_le_right _ _))).symm
  · rw [h.w]; exact congrArg _ (hs.U (mem_Iic.2 le_rfl)).symm
  · rw [h.v x hx, hs.U (mem_Iic.2 le_rfl), hs.X (mem_Iic.2 le_rfl)]

/-- To continue twice by the same path is to continue once. -/
theorem glued_glued (h : Held S j y e) (hj : j < S.length) (hd : From S j y.2.2.2.2 d) :
    glued j (glued j e y.2.2.1 d) y.2.2.1 d = glued j e y.2.2.1 d := by
  have hi := (glued_past h hj hd).inv le_rfl
  have hext {a b : PlaneRay} (h1 : a.U = b.U) (h2 : a.X = b.X) (h3 : a.η = b.η) : a = b := by
    obtain ⟨_, _, _⟩ := a; obtain ⟨_, _, _⟩ := b; simp_all
  refine hext (funext fun t => ?_) (funext fun t => ?_) (funext fun t => ?_)
  · show (if t < _ then (if t < _ then _ else _) else _) = if t < _ then _ else _
    split_ifs <;> rfl
  · show (if t < _ then (if t < _ then _ else _) else _) = if t < _ then _ else _
    split_ifs <;> rfl
  · show (if t < _ then (if t < _ then _ else _) else value ((glued j e y.2.2.1 d).inv _ _)) = if t < _ then _ else _
    split_ifs with h1
    · rfl
    · rw [hi]

theorem cis_inward (h : ∀ u : ℝ≥0, e.U (y.2.2.1 + u) = -d.W u) (u : ℝ≥0) :
    cis (d.W u) = cis ((e.inward y.2.2.1).W u) := by
  show _ = cis (-fracTurn (e.U y.2.2.1) - (e.U (y.2.2.1 + u) - e.U y.2.2.1))
  rw [h u]
  obtain ⟨n, hn⟩ := N22_1Fin.exists_turn (e.U y.2.2.1)
  have e1 : -fracTurn (e.U y.2.2.1) - (-d.W u - e.U y.2.2.1) = d.W u + n * fullTurn := by linarith
  rw [e1]
  unfold cis fullTurn
  refine Complex.exp_eq_exp_iff_exists_int.2 ⟨-n, ?_⟩
  push_cast; ring

theorem Inv.driver (h : Inv F p g S j θ c x) (u : ℝ≥0) : c.e.U (x.1.2.2.1 + u) = -(rd F x).W u := by
  conv_lhs => rw [← h.ext]
  exact cont_U_add u

/-- The field in the chart at the next change. -/
theorem Inv.cut_next (h : Inv F p g S j θ c x) {v : ℝ≥0} {x' : St × DiskField}
    (h1 : x'.1 = nxt S j (dlt p θ θ') θ x.1 (rd F x) v)
    (h2 : x'.2 = shift ((rd F x).rechart p.a p.σ p.b v x.2) ((θ' - θ) * p.σ)) :
    cutExteriorField p c.e x'.1.2.2.1 (shift g (θ' * p.σ)) = restrictField punctured x'.2 := by
  have hsv : x'.1.2.2.1 = x.1.2.2.1 + v := by rw [h1]; rfl
  have e1 : shift g (θ' * p.σ) = shift (shift g (θ * p.σ)) ((θ' - θ) * p.σ) := by
    refine N25_2.fld_ext fun φ => ?_
    simp only [N25_2Pin.shift_apply]; ring
  rw [hsv, e1, cut_shift h.held.gen, cut_rechart h.held.gen p _ v _ h.fld (cis_inward h.driver), h2, restrict_shift']

/-- The next state is a state of the ray before the change. -/
theorem Inv.held_next (h : Inv F p g S j θ c x) (hs : Stage p S j θ) {v : ℝ≥0} {y' : St}
    (h1 : y' = nxt S j (dlt p θ θ') θ x.1 (rd F x) v) : Held (turnS S (dlt p θ θ')) (j + 1) y' c.e := by
  have hn := h.held.next hs.shp.lt h.ok.frm (dlt p θ θ') θ v
  rwa [h.ext, ← h1] at hn

/-- One change of the angle, for a pair with the right state and the right field. -/
theorem Inv.step' (h : Inv F p g S j θ c x) (hs : Stage p S j θ) {v : ℝ≥0} {x' : St × DiskField}
    (h1 : x'.1 = nxt S j (dlt p θ θ') θ x.1 (rd F x) v)
    (hc : cutExteriorField p c.e x'.1.2.2.1 (shift g (θ' * p.σ)) = restrictField punctured x'.2)
    (hok : Ok F (turnS S (dlt p θ θ')) (j + 1) x') :
    Inv F p g (turnS S (dlt p θ θ')) (j + 1) θ' (changeF F c p g (x.1.2.2.1 + v) θ') x' := by
  have hn := h.held_next hs h1
  have hj' : j + 1 < (turnS S (dlt p θ θ')).length := by
    have := hs.shp.lt
    unfold turnS; simp; omega
  have hsv : x'.1.2.2.1 = x.1.2.2.1 + v := by rw [h1]; rfl
  have hw : (c.marks (x.1.2.2.1 + v)).turn ((θ' - c.angle) * p.σ / lam p.q) = x'.1.2.2.2.2 := by
    rw [h.marks v, h.angle, h1, atCut_eq_wd h.held.shp]; rfl
  have hb : c.e.inDisk p (x.1.2.2.1 + v) (shift g (θ' * p.σ)) = x'.2 := inDisk_eq hok.fil (hsv ▸ hc)
  have he : (changeF F c p g (x.1.2.2.1 + v) θ').e = glued (j + 1) c.e x'.1.2.2.1 (rd F x') := by
    unfold changeF
    simp only
    rw [hw, hb, h.len, hsv]; rfl
  have hst : (changeF F c p g (x.1.2.2.1 + v) θ').stages = x'.1.2.2.2.1 := by
    show c.stages ++ [(c.angle, _)] = _
    rw [h.stages, h.angle, h1]; rfl
  refine ⟨?_, hok, ?_, ?_, hst, ?_, rfl, fun u => ?_⟩
  · rw [he]; exact hn.glue hj' hok.frm
  · rw [he]; exact glued_glued hn hj' hok.frm
  · rw [he, cut_congr (glued_past hn hj' hok.frm)]; exact hc
  · show (c.stages ++ [_]).length = _
    rw [List.length_append, h.len]; rfl
  · unfold changeF
    simp only
    rw [hw, hb, hsv, ite_eq_right (by linarith [u.coe_nonneg]), add_sub_cancel_left, Real.toNNReal_coe]; rfl

/-- **One change of the angle.** -/
theorem Inv.step (h : Inv F p g S j θ c x) (hs : Stage p S j θ) {v : ℝ≥0} {x' : St × DiskField}
    (h1 : x'.1 = nxt S j (dlt p θ θ') θ x.1 (rd F x) v)
    (h2 : x'.2 = shift ((rd F x).rechart p.a p.σ p.b v x.2) ((θ' - θ) * p.σ))
    (hok : Ok F (turnS S (dlt p θ θ')) (j + 1) x') :
    Inv F p g (turnS S (dlt p θ θ')) (j + 1) θ' (changeF F c p g (x.1.2.2.1 + v) θ') x' :=
  h.step' hs h1 (h.cut_next h1 h2) hok

end IGBlueprint.Lib.N40_2Rep

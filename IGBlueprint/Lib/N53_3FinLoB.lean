import IGBlueprint.Lib.N53_3FinLoA
import IGBlueprint.Lib.N48_6FinRea
import IGBlueprint.Lib.N53_3FinDefs
import IGBlueprint.Lib.N17_2Step

/-!
# Node 53.3: the outer view of a marked cut is unique

`Turn`: one turn of the boundary circle of the chart, in the logarithmic plane: the flank, the arc of the upper wall, the arc of the next lower wall.
`turn_of`: each chart has a turn. `view_w`, `view_v`: the two marks of a valid view are those of the turn.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N53_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N53_2Fin (CCut Cell Contacts Raw Flank Fl lo up Joint Bdf Jt ShrU ShrD imp Om psi imp_eq imp_deck Phi_eq)
open IGBlueprint.Lib.N45_1Fin (Chart)
open IGBlueprint.Lib.N48_4Fin (sig_mem lt_sig)
open IGBlueprint.Lib.N29_5Fin (pk lt lineArc)
open IGBlueprint.Lib.N36_2Fin (dk dk_pk)

/-- **One turn of the boundary circle.** -/
structure Turn (c : ThinCut) (U : Window) (l h s : ℝ) (f : SphereMap) (a : ℝ → ℝ) (σ₁ τ₁ β : ℝ) : Prop where
  ch : Chart U s f
  bd : Bdf f s (Fl c.l c.cut) (fun t => Fl c.l c.cut t) (c.newEdge .left) (c.newEdge .right) a
  jo : Joint c l h σ₁ τ₁
  val : imp f s β = pt (lineArc (up c) σ₁)
  shU : ShrU f s (up c) (Real.sigmoid h) σ₁ (a (c.newEdge .right)) β
  shD : ShrD f s (deck 1 ∘ lo c) (Real.sigmoid l) τ₁ (a (c.newEdge .left) + 2 * π) β

variable {c : ThinCut} {G : HGraph} {U : Window} {T : Set ℂ} {l h s : ℝ} {f : SphereMap} {a : ℝ → ℝ} {σ₁ τ₁ β : ℝ} {o : OuterView}

theorem turn_of (C : Cell c U T l h) (hc : Chart U s f) : ∃ a σ₁ τ₁ β, Turn c U l h s f a σ₁ τ₁ β := by
  have hoff : ∀ z ∈ T, z ∉ Om U := fun z hz hO => C.dom.off z hO ⟨0, by rw [N53_2Fin.deck_zero']; exact hz⟩
  obtain ⟨a, ha⟩ := C.flank.exists_bdf hc hoff
  obtain ⟨σ₁, τ₁, J⟩ := C.joint
  have hJ := C.flank.jt C.raw hc C.dom ha
  have el : lt (Real.sigmoid l) = l := lt_sig l
  have eh : lt (Real.sigmoid h) = h := lt_sig h
  obtain ⟨β, b1, b2, b3⟩ := Jt.joint (μ := Real.sigmoid h) (ν := Real.sigmoid l) (by rw [el, eh]; exact hJ) (sig_mem h) (sig_mem l) J.s1 J.t1 J.eq J.min
  exact ⟨a, σ₁, τ₁, β, hc, ha, J, b1, b2, b3⟩

theorem Turn.le1 (t : Turn c U l h s f a σ₁ τ₁ β) : a (c.newEdge .right) ≤ β := t.shU.le t.jo.s1.1
theorem Turn.le2 (t : Turn c U l h s f a σ₁ τ₁ β) : β ≤ a (c.newEdge .left) + 2 * π := t.shD.le t.jo.t1.1

theorem Turn.inU (t : Turn c U l h s f a σ₁ τ₁ β) {x : ℝ} (hx : x ∈ Icc (a (c.newEdge .right)) β) :
    ∃ q ∈ Icc (Real.sigmoid h) σ₁, imp f s x = pt (lineArc (up c) q) ∧ (q = σ₁ → x = β) := by
  obtain ⟨k, -, k2, k3, k4, k5⟩ := t.shU
  obtain ⟨q, hq, e⟩ := intermediate_value_Icc t.jo.s1.1 k2 (by rw [k3, k4]; exact hx)
  exact ⟨q, hq, by rw [← e]; exact k5 q hq, fun h => by rw [← e, h, k4]⟩

theorem Turn.inD (t : Turn c U l h s f a σ₁ τ₁ β) {x : ℝ} (hx : x ∈ Icc β (a (c.newEdge .left) + 2 * π)) :
    ∃ q ∈ Icc (Real.sigmoid l) τ₁, imp f s x = pt (lineArc (deck 1 ∘ lo c) q) ∧ (q = τ₁ → x = β) := by
  obtain ⟨k, -, k2, k3, k4, k5⟩ := t.shD
  obtain ⟨q, hq, e⟩ := intermediate_value_Icc' t.jo.t1.1 k2 (by rw [k3, k4]; exact hx)
  exact ⟨q, hq, by rw [← e]; exact k5 q hq, fun h => by rw [← e, h, k4]⟩

/-- The contact is seen only at `β`. -/
theorem Turn.only (C : Cell c U T l h) (t : Turn c U l h s f a σ₁ τ₁ β) {x : ℝ} (hx : x ∈ Icc (a (c.newEdge .right)) (a (c.newEdge .left) + 2 * π))
    (e : imp f s x = pt (lineArc (up c) σ₁)) : x = β := by
  have J := t.jo
  rcases le_total x β with h1 | h1
  · obtain ⟨q, hq, e1, e2⟩ := t.inU ⟨hx.1, h1⟩
    refine e2 (N29_5Fin.lineArc_injOn C.raw.hP ⟨(sig_mem h).1.le.trans hq.1, hq.2.trans J.s1.2⟩ J.s01 (OnePoint.coe_injective (e1.symm.trans e)))
  · obtain ⟨q, hq, e1, e2⟩ := t.inD ⟨h1, hx.2⟩
    rw [J.eq] at e
    refine e2 (N29_5Fin.lineArc_injOn (N29_2.properLine_deck C.raw.hA 1) ⟨(sig_mem l).1.le.trans hq.1, hq.2.trans J.t1.2⟩ J.t01
      (OnePoint.coe_injective (e1.symm.trans e)))

/-- The value of a fresh arc is the value of the boundary function of the flank. -/
theorem fresh_val (C : Cell c U T l h) (hc : Chart U o.time o.f)
    (ha : Bdf o.f o.time (Fl c.l c.cut) (fun t => Fl c.l c.cut t) (c.newEdge .left) (c.newEdge .right) a) {j : ℤ} {σ : Side} {x : ℝ}
    (hf : fresh o c j σ x) : o.starts j = a (driver c) + j * fullTurn ∧ x = a (c.newEdge σ) + j * fullTurn := by
  have hd : driver c ∈ Icc (c.newEdge .left) (c.newEdge .right) := C.cut.drv
  have h01 : c.newEdge .left ≤ c.newEdge .right := C.flank.lt.le
  obtain ⟨b, -, -, b1, b2, b3⟩ := hf
  have key : ∀ t ∈ uIcc (driver c) (c.newEdge σ), t ∈ Icc (c.newEdge .left) (c.newEdge .right) → b t = a t + j * fullTurn := fun t ht ht' => by
    have h1 := (b3 t ht).2
    have h2 := ((ha.tend t ht').add_const (2 * π * (j : ℂ))).mul_const Complex.I
    have := N53_2Fin.half_neBot t
    have h3 := tendsto_nhds_unique h1 (h2.congr' ?_)
    · have h4 := mul_right_cancel₀ Complex.I_ne_zero h3
      have e : ((a t + j * fullTurn : ℝ) : ℂ) = (a t : ℂ) + 2 * π * j := by push_cast [fullTurn]; ring
      rw [← e] at h4
      exact Complex.ofReal_injective h4
    · filter_upwards [self_mem_nhdsWithin] with z hz
      have h3 : unpack (c.flank j (pt z)) = deck j (Fl c.l c.cut z) := by rw [C.flank_at j (le_of_lt hz), N29_5Fin.unpack_pk]
      show (psi o.f o.time (Fl c.l c.cut z) + 2 * π * j) * Complex.I = o.Φ (unpack (c.flank j (pt z)))
      rw [h3, show o.Φ (deck j (Fl c.l c.cut z)) = _ from Phi_eq (w := o.w) (v := o.v) hc ((N53_2Fin.deck_mem j).2 (C.flank.dom z hz)),
        N53_2Fin.psi_deck hc (C.flank.dom z hz)]
  refine ⟨b1.symm.trans (key _ left_mem_uIcc hd), b2.symm.trans (key _ right_mem_uIcc ?_)⟩
  cases σ
  exacts [⟨le_rfl, h01⟩, ⟨h01, le_rfl⟩]

/-- **The tip of a valid view.** -/
theorem view_w (C : Cell c (dom G c) T l h) (hv : valid G o c) (t : Turn c (dom G c) l h o.time o.f a σ₁ τ₁ β) : o.w = a (driver c) := by
  obtain ⟨-, -, -, -, -, -, h1⟩ := hv
  obtain ⟨-, x, -, y, -, h2, -⟩ := h1 0
  have := (fresh_val C t.ch t.bd h2).1
  simpa [OuterView.starts] using this

theorem prec_anti {A : Curve} {x y : Sph} (h1 : A.precedes x y) (h2 : A.precedes y x) : x = y := by
  have e := le_antisymm h1.2.2 h2.2.2
  have a1 := (N17_2Step.firstTime_spec h1.1).2
  have a2 := (N17_2Step.firstTime_spec h2.1).2
  rw [← a1, ← a2, e]

/-- **The vertex of a valid view.** -/
theorem view_v (C : Cell c (dom G c) T l h) (W : Contacts c.p c.d) (hv : valid G o c) (t : Turn c (dom G c) l h o.time o.f a σ₁ τ₁ β) :
    o.v + fullTurn = β := by
  have hv' := hv
  obtain ⟨-, -, -, -, -, -, h1⟩ := hv'
  obtain ⟨h0, x, hx, y, hy, h2, -, -, h3⟩ := h1 0
  have e1 := (fresh_val C t.ch t.bd h2).2
  have e2 := (fresh_val C t.ch t.bd h3).2
  have e0 : o.vertex 0 = o.v + fullTurn := by unfold OuterView.vertex; push_cast; ring
  have ht : fullTurn = 2 * π := rfl
  rw [e0] at hx hy h0
  refine t.only C ⟨?_, ?_⟩ ?_
  · have := hx.2; rw [e1] at this; simpa using this
  · have := hy.1; rw [e2, ht] at this; simpa [ht] using this
  · have h5 := t.jo.joins C W 0
    have h6 : o.impression (o.v + fullTurn) = imp o.f o.time (o.v + fullTurn) := imp_eq (w := o.w) (v := o.v) _
    rw [h6] at h0
    have h7 : dk 0 (pt (lineArc (up c) σ₁)) = pt (lineArc (up c) σ₁) := by
      have := imp_deck (f := o.f) (s := o.time) β 0
      rw [t.val] at this
      rw [← this]; simp [t.val]
    rw [h7] at h5
    exact prec_anti (h0.2.2.2 _ h5.1).1 (h5.2.2.2 _ h0.1).1

end IGBlueprint.Lib.N53_3Fin

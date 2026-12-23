import IGBlueprint.Lib.N53_2FinOut
import IGBlueprint.Lib.N53_2FinExp

/-!
# Node 53.2: the outer view of a cut

`fresh_at`: the two fresh arcs. `arcR`, `arcL`: the two arcs of the old walls. `viewStep`: a marked cut in the logarithmic plane has an outer view.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N53_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N45_1Fin (Chart)
open IGBlueprint.Lib.N29_5Fin (lineArc lt pk lineArc_one unpack_pk)
open IGBlueprint.Lib.N29_1 (ProperLine)
open IGBlueprint.Lib.N36_2Fin (dk dk_pk dk_vertex)
open IGBlueprint.Lib.N48_4Fin (sig_mem lt_sig sig_lt)

variable {c : ThinCut} {U : Window} {T : Set ℂ} {l h s w v : ℝ} {f : SphereMap} {a : ℝ → ℝ} {σ₁ τ₁ β : ℝ}

/-- **A fresh arc**, on the sheet `j`. -/
theorem fresh_at (C : Cell c U T l h) (hc : Chart U s f)
    (ha : Bdf f s (Fl c.l c.cut) (fun t => Fl c.l c.cut t) (c.newEdge .left) (c.newEdge .right) a)
    (hw : w = a (driver c)) (j : ℤ) (σ : Side) :
    fresh ⟨s, f, w, v⟩ c j σ (a (c.newEdge σ) + j * fullTurn) := by
  have hd := C.cut.drv
  have hsub : uIcc (driver c) (c.newEdge σ) ⊆ Icc (c.newEdge .left) (c.newEdge .right) := by
    refine Set.uIcc_subset_Icc hd ?_
    have h01 : c.newEdge .left ≤ c.newEdge .right := C.flank.lt.le
    cases σ
    exacts [⟨le_rfl, h01⟩, ⟨h01, le_rfl⟩]
  refine ⟨fun t => a t + j * fullTurn, fun x hx y hy hxy => add_lt_add_left (ha.mono (hsub hx) (hsub hy) hxy) _, (ha.cont.mono hsub).add continuousOn_const,
    by simp only [OuterView.starts, hw], rfl, fun t ht => ⟨?_, ?_⟩⟩
  · rw [imp_eq, imp_deck, ha.val t (hsub ht), C.flank_real, dk_pk]
  · have h1 := (ha.tend t (hsub ht)).add_const (2 * π * (j : ℂ))
    have h2 := h1.mul_const Complex.I
    have e : ((a t + j * fullTurn : ℝ) : ℂ) = (a t : ℂ) + 2 * π * j := by push_cast [fullTurn]; ring
    simp only
    rw [e]
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have h3 : unpack (c.flank j (pt z)) = deck j (Fl c.l c.cut z) := by rw [C.flank_at j (le_of_lt hz), unpack_pk]
    show (psi f s (Fl c.l c.cut z) + 2 * π * j) * Complex.I = (⟨s, f, w, v⟩ : OuterView).Φ (unpack (c.flank j (pt z)))
    rw [h3, Phi_eq hc ((deck_mem j).2 (C.flank.dom z hz)), psi_deck hc (C.flank.dom z hz)]

/-- **The arc of the upper wall.** -/
theorem arcR (C : Cell c U T l h) (hc : Chart U s f) (J : Joint c l h σ₁ τ₁) {X : ℝ} (hS : ShrU f s (up c) (Real.sigmoid h) σ₁ X β) (j : ℤ) :
    (⟨s, f, w, v⟩ : OuterView).arc (X + j * fullTurn) (β + j * fullTurn) =
      (c.shore j .right).between (c.foot j .right) (dk j (pt (lineArc (up c) σ₁))) := by
  obtain ⟨k, k1, k2, k3, k4, k5⟩ := hS
  rw [(C.side j .right).1, Joint.pR j σ₁, shore_eq, line_deck (C.line .right) j]
  refine Eq.trans ?_ (between_fun (sh_line (C.line .right) j) (Ioo_subset_Icc_self (sig_mem h)) J.s01 J.s1.1).symm
  symm
  unfold OuterView.arc
  simp only [imp_eq]
  exact arc_fun (imp_cont hc) (c := fun q => k q + j * fullTurn) (r := fun q => pt (lineArc (sh (wl c .right) j).pos q))
    (X := X + j * fullTurn) (β := β + j * fullTurn) J.s1.1 (k2.add continuousOn_const)
    (.inl fun x hx y hy hxy => add_le_add_left (k1.monotoneOn hx hy hxy) _) (by simp only [k3]) (by simp only [k4]) fun q hq => by
      rw [imp_deck, k5 q hq]; exact (up_dk c j q).symm

/-- **The arc of the next lower wall**, backwards. -/
theorem arcL (C : Cell c U T l h) (hc : Chart U s f) (J : Joint c l h σ₁ τ₁) {Y : ℝ} (hS : ShrD f s (deck 1 ∘ lo c) (Real.sigmoid l) τ₁ Y β) (j : ℤ) :
    (⟨s, f, w, v⟩ : OuterView).arc (β + j * fullTurn) (Y + j * fullTurn) =
      ((c.shore (j + 1) .left).between (c.foot (j + 1) .left) (dk j (pt (lineArc (up c) σ₁)))).rev := by
  obtain ⟨k, k1, k2, k3, k4, k5⟩ := hS
  have h1 := arc_fun (imp_cont hc) (c := fun q => k q + j * fullTurn) (r := fun q => pt (lineArc (sh (wl c .left) (j + 1)).pos q))
    (X := Y + j * fullTurn) (β := β + j * fullTurn) J.t1.1 (k2.add continuousOn_const)
    (.inr fun x hx y hy hxy => add_le_add_left (k1.antitoneOn hx hy hxy) _) (by simp only [k3]) (by simp only [k4]) fun q hq => by
      rw [imp_deck, k5 q hq]; exact (lo_dk c j q).symm
  rw [(C.side (j + 1) .left).1, J.pL j, shore_eq, line_deck (C.line .left) (j + 1)]
  rw [show (sh (wl c .left) (j + 1)).packedLine.between (pt (lineArc (sh (wl c .left) (j + 1)).pos (Real.sigmoid (tm l h .left)))) _ = _ from
    (between_fun (sh_line (C.line .left) (j + 1)) (Ioo_subset_Icc_self (sig_mem l)) J.t01 J.t1.1).trans h1]
  rw [rev_fun (F := fun u => imp f s (Y + j * fullTurn + u * (β + j * fullTurn - (Y + j * fullTurn))))
    ((imp_cont hc).comp (by fun_prop)).continuousOn]
  unfold OuterView.arc
  simp only [imp_eq]
  congr 1; funext u; congr 1; ring

/-- **The outer view of a cut.** -/
theorem viewStep : ViewStep := by
  intro G c T l h hv C W
  have hv' := hv
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hz, -⟩ := hv'
  obtain ⟨s, f, hc⟩ : ∃ s f, Chart (N53_1Fin.dom G c) s f := disk_chart (exp_zero C.sub C.neg)
    (exp_nontrivial C.sub C.one ((C.trc _).2 ((C.raw.memA l).2 le_rfl))) hz
  have hoff : ∀ z ∈ T, z ∉ Om (N53_1Fin.dom G c) := fun z hz hO => C.dom.off z hO ⟨0, by rw [deck_zero']; exact hz⟩
  obtain ⟨a, ha⟩ := C.flank.exists_bdf hc hoff
  obtain ⟨σ₁, τ₁, J⟩ := C.joint
  have hJ := C.flank.jt C.raw hc C.dom ha
  have el : lt (Real.sigmoid l) = l := lt_sig l
  have eh : lt (Real.sigmoid h) = h := lt_sig h
  obtain ⟨β, b1, b2, b3⟩ := Jt.joint (μ := Real.sigmoid h) (ν := Real.sigmoid l) (by rw [el, eh]; exact hJ) (sig_mem h) (sig_mem l) J.s1 J.t1 J.eq J.min
  have e1 := b2.le J.s1.1
  have e2 := b3.le J.t1.1
  have hd := C.cut.drv
  have h01 : c.newEdge .left ≤ c.newEdge .right := C.flank.lt.le
  have m1 : a (c.newEdge .left) ≤ a (driver c) := ha.mono.monotoneOn ⟨le_rfl, h01⟩ hd hd.1
  have m2 : a (driver c) ≤ a (c.newEdge .right) := ha.mono.monotoneOn hd ⟨h01, le_rfl⟩ hd.2
  have ht : fullTurn = 2 * π := rfl
  have hi : (⟨s, f, a (driver c), β - fullTurn⟩ : OuterView).impression = imp f s := funext imp_eq
  refine ⟨⟨s, f, a (driver c), β - fullTurn⟩, hv, C.feet, hc.norm, hc.cont, hi ▸ imp_cont hc, ⟨?_, ?_⟩, fun j => ?_⟩
  · show 0 ≤ a (driver c) - (β - fullTurn)
    linarith
  · show a (driver c) - (β - fullTurn) ≤ fullTurn
    linarith
  have eβ : (⟨s, f, a (driver c), β - fullTurn⟩ : OuterView).vertex j = β + j * fullTurn := by
    show β - fullTurn + (j + 1) * fullTurn = _; ring
  have e3 : (⟨s, f, a (driver c), β - fullTurn⟩ : OuterView).starts j = a (driver c) + j * fullTurn := rfl
  have e4 : (⟨s, f, a (driver c), β - fullTurn⟩ : OuterView).starts (j + 1) = a (driver c) + fullTurn + j * fullTurn := by
    show a (driver c) + ((j + 1 : ℤ) : ℝ) * fullTurn = _; push_cast; ring
  have e5 : (⟨s, f, a (driver c), β - fullTurn⟩ : OuterView).impression (β + j * fullTurn) = dk j (pt (lineArc (up c) σ₁)) := by
    rw [hi, imp_deck, b1]
  have e6 : a (c.newEdge .left) + ((j + 1 : ℤ) : ℝ) * fullTurn = a (c.newEdge .left) + 2 * π + j * fullTurn := by rw [← ht]; push_cast; ring
  unfold circleAt
  simp only [eβ, e5]
  refine ⟨J.joins C W j, a (c.newEdge .right) + j * fullTurn, ⟨by rw [e3]; linarith, by linarith⟩,
    a (c.newEdge .left) + ((j + 1 : ℤ) : ℝ) * fullTurn, ⟨by rw [e6]; linarith, by rw [e6, e4]; linarith⟩,
    fresh_at C hc ha rfl j .right, arcR C hc J b2 j, ?_, fresh_at C hc ha rfl (j + 1) .left⟩
  rw [e6]
  exact arcL C hc J b3 j

end IGBlueprint.Lib.N53_2Fin

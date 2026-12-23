import IGBlueprint.Lib.N72_3FinCfgOne
import IGBlueprint.Lib.N72_3FinCfgExe

/-!
# Node 72.3: `CfgStep`

**The band of the rest of a path at a collision.** `Cy.root`: all clauses of `Root` from the data of a collision. `cfgStep : CfgStep`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function
open scoped NNReal Real

namespace IGBlueprint.Lib.N72_3Fin.Cfg

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N72_3Fin.Roo
open Real (sigmoid)

theorem Cy.root {K : ℝ} {e : Prop} {a b : Passage} {T : Set Lens} {d : InwardLift} {s : ℝ} {E : ℂ → ℂ} {r : Radial} {x₀ y₀ y₁ t₁ q : ℝ}
    (h : Cy e a b T d s E (Yl r s) x₀ y₀ y₁ t₁ q) (hK : K < 8 → ∀ x : ℝ, ∃ y < x, a.pos y ∈ range b.pos) (hN : Nr r) : ∃ Y Z V q, Root K e r Y Z q V := by
  obtain ⟨θ, k⟩ := exists_ck (s := s) h.cY h.top
  obtain ⟨s₀, t₀, hc, h0, hsp⟩ := h.exists_last
  obtain ⟨e1, e2, e3⟩ := h.ends
  have hf := h.filled_eq
  refine ⟨Curve.ofFun (yf s (Yl r s)), Zb a b E x₀ y₁ q, ch (Fl a b E y₁ q) (Gl b E x₀) s₀ (sigmoid (y₁ + 1)) t₀ (sigmoid x₀), q, ?_⟩
  exact {
    foot := h.hq
    start := k.start h
    finish := k.one
    sub := (k.cover h).trans h.inside
    last := k.times_pole
    path := path_eq hN.gen hN.lim h.cY h.top
    endR := e1
    endL := e2
    walls := fun j => ⟨(e3 j).1, (e3 j).2, k.walls h j⟩
    weak := by rw [hf]; exact h.weakF
    conn := by rw [hf]; exact h.conn
    inside := by rw [hf]; exact h.inside
    disks := by rw [hf]; exact h.disks_sub
    cover := by rw [hf]; exact k.cover h
    split := by rw [hf]; exact hsp
    enter := h.enter
    base := h.base hc h0
    order := h.order
    once := k.once h
    inC := k.inC h (by rw [hsp]; exact subset_insert _ _)
    inV := k.inV h hc h0
    dense := by
      refine (k.dense h).trans (closure_mono ?_)
      rw [← hsp]; exact subset_union_left
    real := h.real
    line := fun he => h.line (h.sf.line he)
    rise := h.rise
    near := fun hK8 => h.near (hK hK8)
    inj := by rw [hf]; exact h.cone_inj
    cont := by rw [hf]; exact h.cone_cont }

/-- **The band of the rest at a collision.** -/
theorem cfgStep : CfgStep := by
  intro K c a b T d w v s r _ hS hK R hs hg hr hN
  obtain ⟨x₀, y₀, y₁, h⟩ := (exists_cg hS R hs hg hr hN).exists_cx
  obtain ⟨t₁, q, h⟩ := h.exists_cy
  obtain ⟨Y, Z, V, q, h⟩ := h.root hK hN
  exact ⟨Y, Z, V, q, h⟩

end IGBlueprint.Lib.N72_3Fin.Cfg

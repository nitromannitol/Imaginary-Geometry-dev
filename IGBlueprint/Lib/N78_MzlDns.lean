import IGBlueprint.Lib.N78_MzaLin
import IGBlueprint.Lib.N60_4FinSuf
import IGBlueprint.Lib.N47_3FinCrv
import IGBlueprint.Lib.N49_5FinLog
import IGBlueprint.Lib.N78_MxpCSta

/-!
# Node 78.1, `cx_mass`, `MovingPart`: curves which are in a set at a dense set of times

`Dns S c`: in every interval of times the curve `c` is once in `S`. `Dns.sub`: a part of the curve. `Dns.glue`: two curves one after the other; the second one may stand still. `Dns.map`: the image.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N78_Mzl
open IGBlueprint IGBlueprint.Lib

attribute [-instance] IGBlueprint.curveTopology

/-- In every interval of times the curve is once in `S`. -/
def Dns (S : Set Sph) (c : Curve) : Prop := ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ v ∈ Ioo a b, c.run v ∈ S

theorem push {φ : ℝ → ℝ} {c : Curve} {F : ℝ → Sph} {S S' : Set Sph} {a b : ℝ} (hm : MonotoneOn φ (Icc 0 1)) (hs : ∀ v ∈ Icc a b, ∃ u ∈ Icc (0 : ℝ) 1, φ u = v)
    (h : ∀ u ∈ Icc (0 : ℝ) 1, c.run u ∈ S → F (φ u) ∈ S') (hc : Dns S c) {α β : ℝ} (h0 : a ≤ α) (h1 : α < β) (h2 : β ≤ b) : ∃ v ∈ Ioo α β, F v ∈ S' := by
  obtain ⟨m, m1, m2⟩ := exists_between h1
  obtain ⟨n, n1, n2⟩ := exists_between m2
  obtain ⟨u, hu, eu⟩ := hs m ⟨h0.trans m1.le, m2.le.trans h2⟩
  obtain ⟨w, hw, ew⟩ := hs n ⟨h0.trans (m1.trans n1).le, n2.le.trans h2⟩
  have huw : u < w := by
    by_contra hn
    have := hm hw hu (not_lt.1 hn)
    rw [eu, ew] at this
    exact absurd n1 (not_lt.2 this)
  obtain ⟨v, hv, hv'⟩ := hc u w hu.1 huw hw.2
  have hvI : v ∈ Icc (0 : ℝ) 1 := ⟨hu.1.trans hv.1.le, hv.2.le.trans hw.2⟩
  exact ⟨φ v, ⟨m1.trans_le (eu ▸ hm hu hvI hv.1.le), (ew ▸ hm hvI hw hv.2.le).trans_lt n2⟩, h v hvI hv'⟩

theorem map_id (c : Curve) : c.map id = c := by
  have h : c.part 0 1 = c := N60_4Fin.part_all c
  conv_rhs => rw [← h]
  unfold Curve.map Curve.part
  congr 1
  funext s
  simp

/-- The clock of a part. -/
theorem part_time {Y : Curve} (hY : Y.start ≠ Y.finish) {a b : ℝ} (h0 : 0 ≤ a) (hab : a < b) (h1 : b ≤ 1) : ∃ g : ℝ → ℝ, MonotoneOn g (Icc 0 1) ∧ MapsTo g (Icc 0 1) (Icc a b) ∧
    (∀ v ∈ Icc a b, ∃ u ∈ Icc (0:ℝ) 1, g u = v) ∧ ∀ u ∈ Icc (0:ℝ) 1, (Y.part a b).run u = Y.run (g u) :=
  N78_Mza.exists_time (X := Y.part a b) hY (f := id) continuousOn_id h0 hab h1 (map_id _)

/-- **Two curves one after the other.** -/
theorem Dns.glue {S : Set Sph} {A X Y : Curve} (hA : A.start ≠ A.finish) (e : A = X.join Y) (hl : X.finish = Y.start) (hX : Dns S X) (hY : Dns S Y ∨ ∀ u ∈ Icc (0 : ℝ) 1, Y.run u = Y.run 0) : Dns S A := by
  obtain ⟨θ, hθ, e1, e2⟩ := N60_4Fin.join_split hl
  rw [← e] at e1 e2
  intro a b ha hab hb
  have key : ∀ {c : Curve} {s t : ℝ}, 0 ≤ s → s < t → t ≤ 1 → A.part s t = c → Dns S c → ∀ α β, s ≤ α → α < β → β ≤ t → ∃ v ∈ Ioo α β, A.run v ∈ S := by
    intro c s t hs hst ht hc hd α β h1 h2 h3
    obtain ⟨g, g1, g2, g3, g4⟩ := part_time hA hs hst ht
    exact push g1 g3 (fun u hu hu' => by rw [← g4 u hu, hc]; exact hu') hd h1 h2 h3
  rcases lt_or_ge a θ with h | h
  · obtain ⟨v, hv, hv'⟩ := key le_rfl (ha.trans_lt h) hθ.2 e1 hX a (min b θ) ha (lt_min hab h) (min_le_right _ _)
    exact ⟨v, ⟨hv.1, hv.2.trans_le (min_le_left _ _)⟩, hv'⟩
  · have hθ1 : θ < 1 := h.trans_lt (hab.trans_le hb)
    rcases hY with hY | hY
    · exact key hθ.1 hθ1 le_rfl e2 hY a b h hab hb
    · exfalso
      obtain ⟨g, g1, g2, g3, g4⟩ := part_time hA hθ.1 hθ1 le_rfl
      obtain ⟨r, hr, hr'⟩ := N49_5Fin.run_moves hA hθ.1 hθ1 le_rfl
      obtain ⟨u, hu, eu⟩ := g3 r hr
      obtain ⟨w, hw, ew⟩ := g3 θ ⟨le_rfl, hθ1.le⟩
      refine hr' ?_
      rw [← eu, ← ew, ← g4 u hu, ← g4 w hw, e2, hY u hu, hY w hw]

/-- **A part of the curve.** -/
theorem Dns.sub {S : Set Sph} {X : Curve} (hX : Dns S X) (h : X.start ≠ X.finish) {a b : ℝ} (h0 : 0 ≤ a) (hab : a < b) (h1 : b ≤ 1) (hn : (X.part a b).start ≠ (X.part a b).finish) :
    Dns S (X.part a b) := by
  obtain ⟨g, g1, g2, g3, g4⟩ := part_time h h0 hab h1
  intro α β hα hαβ hβ
  have hαI : α ∈ Icc (0 : ℝ) 1 := ⟨hα, hαβ.le.trans hβ⟩
  have hβI : β ∈ Icc (0 : ℝ) 1 := ⟨hα.trans hαβ.le, hβ⟩
  have hlt : g α < g β := by
    refine lt_of_le_of_ne (g1 hαI hβI hαβ.le) fun he => ?_
    obtain ⟨r, hr, hr'⟩ := N49_5Fin.run_moves hn hα hαβ hβ
    have hrI : r ∈ Icc (0 : ℝ) 1 := ⟨hα.trans hr.1, hr.2.trans hβ⟩
    refine hr' ?_
    rw [g4 r hrI, g4 α hαI]
    exact congrArg X.run (le_antisymm ((g1 hrI hβI hr.2).trans he.ge) (g1 hαI hrI hr.1))
  obtain ⟨v, hv, hv'⟩ := hX (g α) (g β) (h0.trans (g2 hαI).1) hlt ((g2 hβI).2.trans h1)
  obtain ⟨u, hu, rfl⟩ := g3 v ⟨(g2 hαI).1.trans hv.1.le, hv.2.le.trans (g2 hβI).2⟩
  refine ⟨u, ⟨?_, ?_⟩, by rw [g4 u hu]; exact hv'⟩
  · by_contra hc; exact absurd hv.1 (not_lt.2 (g1 hu hαI (not_lt.1 hc)))
  · by_contra hc; exact absurd hv.2 (not_lt.2 (g1 hβI hu (not_lt.1 hc)))

/-- **The image of the curve.** -/
theorem Dns.map {S S' : Set Sph} {X : Curve} (hX : Dns S X) {f : SphereMap} (hf : ContinuousOn f X.trace) (h : ∀ z ∈ S, f z ∈ S') : Dns S' (X.map f) := by
  obtain ⟨φ, f1, f2, f3, f4, f5, -⟩ := N78_MxpB.ThroughMap.map_clock hf
  intro a b ha hab hb
  exact push (F := (X.map f).run) f1 f4 (fun u hu hu' => by rw [f5 u hu]; exact h _ hu') hX ha hab hb

end IGBlueprint.Lib.N78_Mzl

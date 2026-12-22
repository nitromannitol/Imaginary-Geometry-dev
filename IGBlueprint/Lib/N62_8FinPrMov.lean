import IGBlueprint.Lib.N62_8FinPrPln
import IGBlueprint.Lib.N28_2FinTwoB

/-!
# Node 62.8: moved passages

`mvP v d a`: the passage `a` moved by `v`, with `d` added to its height. `mvP_root`: the ray from `z` is the moved ray from
zero. `mvP_helper`: the same for the rays of a family.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N62_8Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin

/-- The passage moved by `v`, with `d` added to its height. -/
def mvP (v : ℂ) (d : ℝ) (a : Passage) : Passage := ⟨a.I, fun t => a.pos t + v, a.arg, a.offset + d⟩

variable {v : ℂ} {d : ℝ} {a b : Passage} {k : ℝ}

theorem mvP_arc {s : ℝ} (h : a.localArc s) : (mvP v d a).localArc s := by
  obtain ⟨e, he, h1, h2, h3, h4, h5⟩ := h
  refine ⟨e, he, h1, h2.add continuousOn_const, fun x hx y hy hxy => h3 hx hy (add_right_cancel hxy), h4, fun p hp => ?_⟩
  show ArgOf (a.arg p.1 p.2) (a.pos p.2 + v - (a.pos p.1 + v))
  rw [add_sub_add_right_eq_sub]; exact h5 p hp

theorem mvP_path (h : IsPath a) : IsPath (mvP v d a) := ⟨h.ord, fun s hs => mvP_arc (h.arc s hs)⟩

theorem mvP_fresh {s : ℝ} (h : a.fresh s) : (mvP v d a).fresh s := by
  refine ⟨mvP_arc h.1, h.2.1, fun N hN hc => h.2.2 N hN ?_⟩
  have h1 : (mvP v d a).pos '' ((a.I ∩ Iic s) \ N) = (Homeomorph.addRight v) '' (a.pos '' ((a.I ∩ Iic s) \ N)) := by
    rw [← image_comp]; rfl
  have h2 : (Homeomorph.addRight v) (a.pos s) ∈ (Homeomorph.addRight v) '' closure (a.pos '' ((a.I ∩ Iic s) \ N)) := by
    rw [(Homeomorph.addRight v).image_closure, ← h1]; exact hc
  obtain ⟨y, hy, hye⟩ := h2
  rwa [(Homeomorph.addRight v).injective hye] at hy

theorem mvP_track {s u : ℝ} {σ : ℝ → ℝ} (h : Track a b k s u σ) : Track (mvP v d a) (mvP v d b) k s u σ := by
  refine ⟨h.cont, h.mono, fun r hr => congrArg (· + v) (h.pos r hr), fun x hx => ?_⟩
  filter_upwards [h.hgt x hx] with z hz h1 h2 h3
  have h4 := hz h1 h2 h3
  unfold hgt at h4 ⊢
  show a.offset + d + chi k * a.arg z.1 z.2 = b.offset + d + chi k * b.arg (σ z.1) (σ z.2)
  linarith

theorem deck_back (V : Window) (γ : Ray) (n : ℤ) :
    deck (-n) ∘ Ray.logPath V (γ.addIndex n) = deck 0 ∘ Ray.logPath V γ := by
  rw [N43_1Fin.logPath_addIndex]
  funext t
  show _ + fullTurn * (n : ℂ) * Complex.I + fullTurn * ((-n : ℤ) : ℂ) * Complex.I = _ + fullTurn * ((0 : ℤ) : ℂ) * Complex.I
  push_cast; ring

/-- **The ray from `z` is the moved ray from zero.** -/
theorem mvP_root (U : Window) (z : ℂ) (γ : Ray) (θ : ℝ) (n : ℤ) :
    mvP z (-(n * (sd k).r)) (Passage.fromRay (around U z) 0 (γ.addIndex n) (sd k) θ (-n)) = Passage.ray U z γ k θ := by
  have e1 : around (around U z) 0 = around U z := by rw [around_around, zero_add]
  have e2 := deck_back (around U z) γ n
  unfold Passage.ray Passage.fromRay Passage.logLine
  rw [e1, e2]
  unfold mvP Passage.project
  refine congrArg₂ (fun x y => (⟨_, x, _, y⟩ : Passage)) (funext fun t => ?_) ?_
  · show Complex.exp _ + 0 + z = _
    rw [add_zero]
  · show -θ * (sd k).σ - ((-n : ℤ) : ℝ) * (sd k).r + -(n * (sd k).r) = -θ * (sd k).σ - ((0 : ℤ) : ℝ) * (sd k).r
    push_cast; ring

theorem mvP_helper {V V' : Window} {z w : ℂ} (e : around V' w = around V (w + z)) (δ : Ray) {φ θ : ℝ}
    (h : -φ * chi k + d = -θ * chi k) : mvP z d (Passage.ray V' w δ k φ) = Passage.ray V (w + z) δ k θ := by
  unfold Passage.ray Passage.fromRay Passage.logLine
  rw [e]
  unfold mvP Passage.project
  refine congrArg₂ (fun x y => (⟨_, x, _, y⟩ : Passage)) (funext fun t => ?_) ?_
  · show Complex.exp _ + w + z = _
    rw [add_assoc]
  · show -φ * chi k - ((0 : ℤ) : ℝ) * _ + d = -θ * chi k - ((0 : ℤ) : ℝ) * _
    rw [Int.cast_zero, zero_mul, sub_zero, sub_zero]; exact h

/-! ### Fields -/

theorem restrict_move {U V W : Window} {u : ℂ} {c : ℝ} (hV : ∀ w ∈ points V, w + u ∈ points U) (hW : W ≤ V) (h : Fld U) :
    restrictField W (moveField V u c h) = moveField W u c h := by
  rw [← move_zero hW, move_move hV (fun w hw => by rw [add_zero]; exact hW hw), zero_add, add_zero]

theorem move_restrict {U V W : Window} {u : ℂ} {c : ℝ} (hV : V ≤ U) (hW : ∀ w ∈ points W, w + u ∈ points V) (h : Fld U) :
    moveField W u c (restrictField V h) = moveField W u c h := by
  rw [← move_zero hV, move_move (fun w hw => by rw [add_zero]; exact hV hw) hW, add_zero, zero_add]

/-- An ordinary cast does not depend on the sheet. -/
theorem cast_sheet {Ω S W : Type} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace W] {J : Measure W} {P : Measure Ω}
    {Λ : Measure S} {X : W → Ω} {Y : W → S} (hk : 0 < k) {b : Background} {θ : ℝ} {h : Ω → Fld b.U} {γ : Ω → Ray} {O : Window}
    {l l' : Sheet} {V : Window} {z : ℕ → ℂ} {φ : ℝ} {g : S → Fld V} {δ : S → ℕ → Ray}
    (C : Cast J P Λ X Y k b (sd k) θ h γ O l V z φ g δ) (hz : l'.z = l.z) (hl : l'.over O) :
    Cast J P Λ X Y k b (sd k) θ h γ O l' V z φ g δ := by
  have e : ∀ f : Fld b.U, l.field O (sd k) f = l'.field O (sd k) f := fun f => by rw [flow_field hk, flow_field hk]
  obtain ⟨c1, c2, c3, c4, c5, ⟨d1, d2, d3, d4, d5, d6, d7⟩, c7, c8, c9, c10, c11, c12, c13⟩ := C
  simp only [e] at c10 c12 c13
  exact ⟨c1, c2, c3, c4, c5, ⟨d1, d2, d3, d4, hz ▸ d5, d6, hl⟩, c7, c8, c9, c10, c11, c12, c13⟩

end IGBlueprint.Lib.N62_8Fin

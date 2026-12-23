import IGBlueprint.Lib.N53_1FinKFlw
import IGBlueprint.Lib.N53_1FinKNr

/-!
# Node 53.1, `HostStep`: the flow paths of a label from one mark

`one_mark`: if the two curves from the label share an early stretch with the two rays of a mark, before they leave the small set `V`, then the label has two flow
paths, and they bound the past of the mark up to `V`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N36_2Fin (ang)
open IGBlueprint.Lib.N47_2Fin.Pie (cds Ix)
open IGBlueprint.Lib.N28_4Fin (Ridge Mat crv)
open IGBlueprint.Lib.N62_8Fin (Sample Rigid Reads)
open IGBlueprint.Lib.N48_2Fin (Sc)
open IGBlueprint.Lib.N48_4Fin (Chd)

variable {ι : Type} {K : ℝ} {S₀ : Set Sample} {q : ℕ → ℂ} {w : ι → Window × Window} {h : HField} {x : ℂ} {V : Set ℂ}
  {E E' : ℂ → PlaneRay} {δ : ℤ} {AA PP : Passage} {s₀ s₁ t₀ t₁ : ℝ} {l : Lens} {qq : ℕ → ℂ} {i m : ℕ}
  {g : PlaneField} {R : Side → ℂ → Passage} {Bf : ℂ → ℝ} {v : ℂ} {Lr Rr : ℕ → Ray} {c : Contour} {B : Curve} {ℓ : ℂ}

/-- **One side.** -/
theorem one_side (G : Pln (dual K) E E' (range qq) δ AA PP s₀ s₁ t₀ t₁ l (qq i) (qq m)) (F : N32_2Fin.Full E E' (range qq) c c.through) (X : Sc (dual K) qq v Lr Rr c i m l B ℓ)
    (hB : Chd B) (D : Cdt (dual K) S₀ E E' (range qq) l (qq i) h g R Bf) (hRg : Rigid (dual K) S₀) (hRd : ∀ p ∈ S₀, Reads (dual K) p.1 p.2.2) (hV : V ⊆ H)
    (hcd : ∀ (e : Side) (p : Ix q w), (cds (dual K) (ang e) q w h p).trace ⊆ half) (e : Side) {a : Curve} (L : Lnc K q w h x e V a)
    (hS : (a.map (l.chartAt (qq i))).sharesEarly (crv (G.ray e) (qq m)) (l.chartAt (qq i) '' (pt '' V)))
    (hC : ∀ b, G.Lft e b → Cvr K q w h e (l.chartAt (qq i)) (G.ray e) b (points l.dom)) :
    ∃ (β : ℝ → ℂ) (T' : ℝ) (b : ℝ → ℂ) (T tT : ℝ), Flow K S₀ q w h x e β T' ∧ G.Lft e b ∧ Mat (G.ray e) (G.wall e) T tT ∧
      (∀ t ∈ Icc 0 T', β t ∈ V ∨ exchange (pt (β t)) ∈ (B.byLabel ℓ).trace) ∧
      (∀ z ∈ H, ∀ r ≤ T, l.liftMap z = b r → z ∈ V ∨ ∃ t ∈ Icc 0 T', z = β t) ∧
      ∀ y ∈ e.ray, exchange (realPt y) ∈ (B.byLabel ℓ).trace ↔ e.sign * (β T').re ≤ e.sign * y := by
  obtain ⟨b, hb⟩ := G.lift e
  obtain ⟨T, tT, hT, hl⟩ := G.least e
  obtain ⟨m1, m2, m3⟩ := Pln.mt_cpt X hB
  obtain ⟨T₁, ζ, Z⟩ := Pln.zet hb m1 m2 m3 (fun r hr => G.ray_mt F X hb r hr) hT hl
  obtain ⟨β, κ, r₀, r₁, ρ₁, W⟩ := G.exists_bet hb Z hT D.cont hV L.sub hS
  have hend : β (fin T r₁ ρ₁) = ζ T := by rw [W.two _ (W.r01.le.trans W.end_gt.le), W.k_end]
  refine ⟨β, fin T r₁ ρ₁, b, T, tT, W.flow_of Z hb hV L hT hl (hC b hb) (hcd e) D hRg hRd, hb, hT, fun t ht => ?_, fun z hz r hr hzr => ?_, fun y hy => ?_⟩
  · rcases le_or_gt t r₁ with h1 | h1
    · exact .inl (W.inV t ⟨ht.1, h1⟩)
    · have h2 := W.r01.le.trans h1.le
      rw [W.two t h2]
      exact .inr (Z.mem _ (W.k_le h2 ht.2)).1
  · have e1 : z = ζ r := G.lm_inj (subset_closure hz) (Z.cl _ (hr.trans Z.lt.le)) (hzr.trans (Z.val _ (hr.trans Z.lt.le)).symm)
    rcases le_or_gt r ρ₁ with h1 | h1
    · exact .inl (e1 ▸ W.pre r h1)
    · have h2 : r₁ ≤ r - (ρ₁ - r₁) := by linarith
      refine .inr ⟨r - (ρ₁ - r₁), ⟨W.r1_pos.le.trans h2, by unfold fin; linarith⟩, ?_⟩
      rw [W.two _ (W.r01.le.trans h2), W.lin _ h2, sub_add_cancel, e1]
  · have h1 : ζ T = (((ζ T).re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [Z.last.1])
    have h2 := Z.mem T le_rfl
    have h3 := Z.val T Z.lt.le
    rw [h1] at h2 h3
    rw [hend]
    exact G.past_side F X hB hb hT hl Z.last.2 h2 h3 hy

/-- **The two flow paths of the label.** -/
theorem one_mark (G : Pln (dual K) E E' (range qq) δ AA PP s₀ s₁ t₀ t₁ l (qq i) (qq m)) (F : N32_2Fin.Full E E' (range qq) c c.through) (X : Sc (dual K) qq v Lr Rr c i m l B ℓ)
    (hB : Chd B) (D : Cdt (dual K) S₀ E E' (range qq) l (qq i) h g R Bf) (hRg : Rigid (dual K) S₀) (hRd : ∀ p ∈ S₀, Reads (dual K) p.1 p.2.2) (hV : V ⊆ H)
    (hcd : ∀ (e : Side) (p : Ix q w), (cds (dual K) (ang e) q w h p).trace ⊆ half) {a : Side → Curve} (L : ∀ e, Lnc K q w h x e V (a e))
    (hS : ∀ e, ((a e).map (l.chartAt (qq i))).sharesEarly (crv (G.ray e) (qq m)) (l.chartAt (qq i) '' (pt '' V)))
    (hC : ∀ e, ∀ b, G.Lft e b → Cvr K q w h e (l.chartAt (qq i)) (G.ray e) b (points l.dom)) :
    ∃ y ∈ V, l.chartAt (qq i) (pt y) = pt (qq m) ∧ ∃ (β : Side → ℝ → ℂ) (T : Side → ℝ), (∀ e, Flow K S₀ q w h x e (β e) (T e)) ∧ Nr (B.byLabel ℓ) β T V := by
  choose β T' b T tT a1 a2 a3 a4 a5 a6 using fun e => one_side G F X hB D hRg hRd hV hcd e (L e) (hS e) (hC e)
  have h0 := N36_2Fin.share_start (hS .left)
  rw [N28_4Fin.run_zero (G.ridge .left)] at h0
  obtain ⟨_, ⟨y, hy, rfl⟩, e1⟩ := h0
  refine ⟨y, hy, e1, β, T', a1, a4, fun z hz hf => ?_, a6⟩
  rcases G.past_rim F X a2 a3 hz hf with h1 | ⟨s, r, hr, h1⟩
  · left
    have h2 := G.chart_inj ⟨z, hz, rfl⟩ ⟨y, hV hy, rfl⟩ (by rw [G.at_cl (subset_closure hz), h1, e1])
    rwa [OnePoint.coe_injective h2]
  · rcases a5 s z hz r hr h1 with h2 | ⟨t, ht, h2⟩
    exacts [.inl h2, .inr ⟨s, t, ht, h2⟩]

end IGBlueprint.Lib.N53_1Fin

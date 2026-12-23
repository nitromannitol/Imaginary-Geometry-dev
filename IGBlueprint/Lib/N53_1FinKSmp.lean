import IGBlueprint.Lib.N53_1FinKOne
import IGBlueprint.Lib.N53_1FinKCdt
import IGBlueprint.Lib.N53_1FinKLnc
import IGBlueprint.Lib.N53_1FinKStr

/-!
# Node 53.1, `HostStep`: one mark, from the data of a sample

`cvr_of`: the rays of a mark inside the disk are covered by the curves of the list. `mark_of`: if the curves from the label share an early stretch with the rays of
the mark `m`, then the label has two flow paths which bound the past of a point close to the label.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_4Fin (sd crv)
open IGBlueprint.Lib.N32_1Fin (World pth)
open IGBlueprint.Lib.N34_5Fin (wls Geo Sites)
open IGBlueprint.Lib.N36_2Fin (ang Wp stp)
open IGBlueprint.Lib.N43_1Fin (ratW)
open IGBlueprint.Lib.N47_2Fin.Pie (cds Ix)
open IGBlueprint.Lib.N48_2Fin (Sc)
open IGBlueprint.Lib.N48_4Fin (Chd)
open IGBlueprint.Lib.N62_8Fin (Sample Rigid Reads)
open IGBlueprint.Lib.N63_3Fin (Meet)

variable {ι : Type} {K : ℝ} {S₀ : Set Sample} {q : ℕ → ℂ} {w : ι → Window × Window} {h : HField} {x : ℂ} {V : Set ℂ}
  {E E' : ℂ → PlaneRay} {δ : ℤ} {AA PP : Passage} {s₀ s₁ t₀ t₁ : ℝ} {l : Lens} {qq : ℕ → ℂ} {i m : ℕ}

/-- **The rays of a mark in the disk are covered.** -/
theorem cvr_of (G : Pln (dual K) E E' (range qq) δ AA PP s₀ s₁ t₀ t₁ l (qq i) (qq m)) (hdy : N31_2Fin.dy ⊆ range qq)
    (hF : ∀ e : Side, ∀ v ∈ range qq, N31_7Fin.Fork (pth (e.select E E') v) (pth (e.select E E')))
    (hcF : ContinuousOn (l.chartAt (qq i)) (closure half))
    (hcd : ∀ (e : Side) (p : Ix q w), (cds (dual K) (ang e) q w h p).trace ⊆ half)
    (hP : ∀ (e : Side), ∀ u ∈ range qq, ∀ i₂ : Wp, u ∈ points (ratW _ i₂).1 → closure (points (ratW _ i₂).2) ⊆ points (l.window (qq i)) →
      Pcs (stp (e.select E E' u) (ratW _ i₂).1 u) fun p : Ix q w => (cds (dual K) (ang e) q w h p).map (l.chartAt (qq i)))
    (e : Side) {b : ℝ → ℂ} (hb : G.Lft e b) : Cvr K q w h e (l.chartAt (qq i)) (G.ray e) b (points l.dom) := by
  intro r hr
  have hW : World (dual K) (e.select E E') (e.opp.select E E') (range qq) := by
    cases e
    · exact G.W
    · exact G.W.sw
  have hray : G.ray e = pth (e.select E E') (qq m) := by cases e <;> rfl
  have hr' : pth (e.select E E') (qq m) r ∈ points (l.window (qq i)) := by
    rw [N34_5FinPrj.points_window, ← hray, ← hb.val r]
    exact ⟨_, ⟨_, hr, rfl⟩, rfl⟩
  rw [hray]
  exact ray_cover hW hdy (mem_range_self m) (hF e _ (mem_range_self m)) (l.window (qq i)).isOpen
    (fun p => hcF.mono ((hcd e p).trans subset_closure)) (fun p => G.chart_inj.mono (hcd e p)) (fun u hu => hP e u (hdy hu)) hr'

variable {g g' : PlaneField} {R : Side → ℂ → Passage} {v : ℂ} {Lr Rr : ℕ → Ray} {c : Contour} {B : Curve}

/-- **The flow paths of the label from one mark.** -/
theorem mark_of (h2 : 2 < dual K) (hS : Sites qq v) (Gg : Geo (dual K) qq Lr Rr c) (hl : l.atWalls (dual K) (wls (Lr i) (Rr i)) .right)
    (W : World (dual K) E E' (range qq)) (Fu : N32_2Fin.Full E E' (range qq) c c.through)
    (hE : ∀ i, ∃ j : ℤ, Lr i = ((E (qq i)).addIndex j).sequence) (hE' : ∀ i, ∃ j : ℤ, Rr i = ((E' (qq i)).addIndex j).sequence)
    (hSc : ∀ m, qq m ∈ points (l.window (qq i)) → ∃ ℓ, Sc (dual K) qq v Lr Rr c i m l B ℓ) (hB : Chd B)
    (hc : ContinuousOn (l.chartAt (qq i)) (closure half)) (hg : fieldCongr (sd (dual K)).r g g')
    (hR : ∀ e, ∀ v ∈ range qq, Rp (dual K) (ang e) (pth (e.select E E') v) (R e v))
    (hM : ∀ e, ∀ v ∈ range qq, ∀ e', ∀ v' ∈ range qq, Meet (dual K) (tst (dual K) S₀) g (R e v) (R e' v'))
    (hRg : Rigid (dual K) S₀) (hRd : ∀ p ∈ S₀, Reads (dual K) p.1 p.2.2) (hV : V ⊆ H) (hh : h = l.unsigned (dual K) (qq i) g')
    (hF : ∀ e : Side, ∀ v ∈ range qq, N31_7Fin.Fork (pth (e.select E E') v) (pth (e.select E E')))
    (hcd : ∀ (e : Side) (p : Ix q w), (cds (dual K) (ang e) q w h p).trace ⊆ half)
    (hP : ∀ (e : Side), ∀ u ∈ range qq, ∀ i₂ : Wp, u ∈ points (ratW _ i₂).1 → closure (points (ratW _ i₂).2) ⊆ points (l.window (qq i)) →
      Pcs (stp (e.select E E' u) (ratW _ i₂).1 u) fun p : Ix q w => (cds (dual K) (ang e) q w h p).map (l.chartAt (qq i)))
    {a : Side → Curve} (L : ∀ e, Lnc K q w h x e V (a e))
    (hSh : ∀ e : Side, ((a e).map (l.chartAt (qq i))).sharesEarly (crv (pth (e.select E E') (qq m)) (qq m)) (l.chartAt (qq i) '' (pt '' V))) :
    ∃ y ∈ V, ∃ (β : Side → ℝ → ℂ) (T : Side → ℝ), (∀ e, Flow K S₀ q w h x e (β e) (T e)) ∧ Nr (B.byLabel (-y⁻¹)) β T V := by
  have hm : qq m ∈ points (l.window (qq i)) := by
    have h0 := N36_2Fin.share_start (hSh .left)
    replace h0 : (crv (pth E (qq m)) (qq m)).run 0 ∈ l.chartAt (qq i) '' (pt '' V) := h0
    rw [N28_4Fin.run_zero (W.ridge (mem_range_self m))] at h0
    obtain ⟨_, ⟨y, hy, rfl⟩, e1⟩ := h0
    rw [N34_5FinPrj.chartAt_pt hl.1.1 _ (hV hy)] at e1
    rw [← OnePoint.coe_injective e1, N34_5FinPrj.points_window, ← N34_5FinPrj.project_image hl.1.1]
    exact ⟨_, ⟨y, hV hy, rfl⟩, rfl⟩
  obtain ⟨δ, A, P, s₀, s₁, t₀, t₁, G⟩ := pln_of h2 hS Gg hl hm W Fu hE hE'
  obtain ⟨ℓ, X⟩ := hSc m hm
  obtain ⟨Bf, D⟩ := cdt_of (S₀ := S₀) G hc hg hR hM
  rw [← hh] at D
  have hray : ∀ e, G.ray e = pth (e.select E E') (qq m) := fun e => by cases e <;> rfl
  obtain ⟨y, hy, e1, β, T, h3, h4⟩ := one_mark G Fu X hB D hRg hRd hV hcd L (fun e => by rw [hray]; exact hSh e)
    fun e b hb => cvr_of G hS.dy hF hc hcd hP e hb
  refine ⟨y, hy, β, T, h3, ?_⟩
  have h5 : exchange (pt ℓ) = pt y := by
    have h6 : exchange (pt ℓ) = pt (-ℓ⁻¹) := N48_2Fin.exch_pt (N43_5Fin.ne_zero_of_H X.lab)
    refine G.chart_inj ?_ ⟨y, hV hy, rfl⟩ (X.atq.trans e1.symm)
    rw [h6]; exact ⟨_, N48_2Fin.inv_H X.lab, rfl⟩
  have h6 : ℓ = -y⁻¹ := by
    have h7 := congrArg exchange h5
    rw [N48_2Fin.exch_exch, N48_2Fin.exch_pt (N43_5Fin.ne_zero_of_H (hV hy))] at h7
    exact OnePoint.coe_injective h7
  rwa [← h6]

end IGBlueprint.Lib.N53_1Fin

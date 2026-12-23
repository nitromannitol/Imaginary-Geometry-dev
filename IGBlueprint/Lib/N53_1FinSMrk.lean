import IGBlueprint.Lib.N53_1FinSRay
import IGBlueprint.Lib.N53_1FinSDefs
import IGBlueprint.Lib.N53_1FinKSmp

/-!
# Node 53.1, `SideStep`: the side of the past of a mark

`Sd A β T V`: a half disk with its flat side on the path of the side `e`, off both paths and off the small set `V`, has a point in the past `A` if its clock runs with
`e`, and a point outside if its clock runs the other way. `mark_sd`: this holds for the flow paths of a label which come from one mark ('mark_of' has the other clauses).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_4Fin (sd crv Mat)
open IGBlueprint.Lib.N32_1Fin (World pth Lf Rt)
open IGBlueprint.Lib.N34_5Fin (wls Geo Sites)
open IGBlueprint.Lib.N36_2Fin (ang Wp stp)
open IGBlueprint.Lib.N43_1Fin (ratW)
open IGBlueprint.Lib.N47_2Fin.Pie (cds Ix)
open IGBlueprint.Lib.N48_2Fin (exch_pt inv_H)
open IGBlueprint.Lib.N48_4Fin (Chd)
open IGBlueprint.Lib.N62_8Fin (Sample Rigid Reads)
open IGBlueprint.Lib.N63_3Fin (Meet)

/-- **The side of the past, off the set `V`.** -/
def Sd (A : Curve) (β : Side → ℝ → ℂ) (T : Side → ℝ) (V : Set ℂ) : Prop := ∀ (e : Side) (F : ℂ → ℂ) (δ : ℝ) (κ : ℝ → ℝ), Flp (β e) (T e) F δ κ →
  (∀ z ∈ Hd δ, F z ∉ V) → (∀ s, ∀ t ∈ Icc 0 (T s), β s t ∉ F '' halfDisk δ) →
    (Ori e κ (Ioo (-δ) δ) → ∃ z ∈ halfDisk δ, exchange (pt (F z)) ∈ A.trace) ∧ (Ori (ot e) κ (Ioo (-δ) δ) → ∃ z ∈ halfDisk δ, exchange (pt (F z)) ∉ A.trace)

variable {ι : Type} {K : ℝ} {S₀ : Set Sample} {q : ℕ → ℂ} {w : ι → Window × Window} {h : HField} {x : ℂ} {V : Set ℂ}
  {E E' : ℂ → PlaneRay} {δ : ℤ} {AA PP : Passage} {s₀ s₁ t₀ t₁ : ℝ} {l : Lens} {qq : ℕ → ℂ} {i m : ℕ}
  {g g' : PlaneField} {R : Side → ℂ → Passage} {Bf : ℂ → ℝ} {v : ℂ} {Lr Rr : ℕ → Ray} {c : Contour} {B : Curve} {ℓ : ℂ}

/-- **One side**: the path runs along the ray of the mark once it has left `V`, and it covers this ray. -/
theorem side_sd (G : Pln (dual K) E E' (range qq) δ AA PP s₀ s₁ t₀ t₁ l (qq i) (qq m)) (F : N32_2Fin.Full E E' (range qq) c c.through) (X : N48_2Fin.Sc (dual K) qq v Lr Rr c i m l B ℓ)
    (hB : Chd B) (D : Cdt (dual K) S₀ E E' (range qq) l (qq i) h g R Bf) (hRg : Rigid (dual K) S₀) (hRd : ∀ p ∈ S₀, Reads (dual K) p.1 p.2.2) (hV : V ⊆ H)
    (hcd : ∀ (e : Side) (p : Ix q w), (cds (dual K) (ang e) q w h p).trace ⊆ half) (e : Side) {a : Curve} (L : Lnc K q w h x e V a)
    (hS : (a.map (l.chartAt (qq i))).sharesEarly (crv (G.ray e) (qq m)) (l.chartAt (qq i) '' (pt '' V)))
    (hC : ∀ b, G.Lft e b → Cvr K q w h e (l.chartAt (qq i)) (G.ray e) b (points l.dom)) :
    ∃ (β : ℝ → ℂ) (T' : ℝ), Flow K S₀ q w h x e β T' ∧ ∃ (κ : ℝ → ℝ) (r₀ : ℝ), StrictMonoOn κ (Ici r₀) ∧
      (∀ t ∈ Icc 0 T', β t ∈ V ∨ r₀ ≤ t ∧ localCoord (l.chartAt (qq i)) (β t) = G.ray e (κ t)) ∧
      ∀ z ∈ H, localCoord (l.chartAt (qq i)) z ∈ range (G.ray e) → z ∈ V ∨ ∃ t ∈ Icc 0 T', z = β t := by
  obtain ⟨b, hb⟩ := G.lift e
  obtain ⟨T, tT, hT, hl⟩ := G.least e
  obtain ⟨m1, m2, m3⟩ := Pln.mt_cpt X hB
  obtain ⟨T₁, ζ, Z⟩ := Pln.zet hb m1 m2 m3 (fun r hr => G.ray_mt F X hb r hr) hT hl
  obtain ⟨β, κ, r₀, r₁, ρ₁, W⟩ := G.exists_bet hb Z hT D.cont hV L.sub hS
  refine ⟨β, fin T r₁ ρ₁, W.flow_of Z hb hV L hT hl (hC b hb) (hcd e) D hRg hRd, κ, r₀, W.km, fun t ht => ?_, fun z hz ⟨r, hr⟩ => ?_⟩
  · rcases le_or_gt t r₁ with h1 | h1
    · exact .inl (W.inV t ⟨ht.1, h1⟩)
    · have h2 := W.r01.le.trans h1.le
      have h3 := (W.k_le h2 ht.2).trans Z.lt.le
      refine .inr ⟨h2, ?_⟩
      rw [W.two t h2, G.loc_eq (Z.cl _ h3), Z.val _ h3, hb.val]
  · have h1 : l.liftMap z = b r := G.lm_over hb hz (by rw [hr, X.at_pt hz])
    have h2 : r < T := G.before hb hT (h1 ▸ G.lm_bij.mapsTo hz)
    have h3 := h2.le.trans Z.lt.le
    have e1 : z = ζ r := G.lm_inj (subset_closure hz) (Z.cl _ h3) (h1.trans (Z.val _ h3).symm)
    rcases le_or_gt r ρ₁ with h4 | h4
    · exact .inl (e1 ▸ W.pre r h4)
    · have h5 : r₁ ≤ r - (ρ₁ - r₁) := by linarith
      refine .inr ⟨r - (ρ₁ - r₁), ⟨W.r1_pos.le.trans h5, by unfold fin; linarith⟩, ?_⟩
      rw [W.two _ (W.r01.le.trans h5), W.lin _ h5, sub_add_cancel, e1]

/-- **The two flow paths of the label and the side of the past of the mark.** -/
theorem one_sd (G : Pln (dual K) E E' (range qq) δ AA PP s₀ s₁ t₀ t₁ l (qq i) (qq m)) (F : N32_2Fin.Full E E' (range qq) c c.through) (X : N48_2Fin.Sc (dual K) qq v Lr Rr c i m l B ℓ)
    (hB : Chd B) (D : Cdt (dual K) S₀ E E' (range qq) l (qq i) h g R Bf) (hRg : Rigid (dual K) S₀) (hRd : ∀ p ∈ S₀, Reads (dual K) p.1 p.2.2) (hV : V ⊆ H)
    (hcd : ∀ (e : Side) (p : Ix q w), (cds (dual K) (ang e) q w h p).trace ⊆ half) {a : Side → Curve} (L : ∀ e, Lnc K q w h x e V (a e))
    (hS : ∀ e, ((a e).map (l.chartAt (qq i))).sharesEarly (crv (G.ray e) (qq m)) (l.chartAt (qq i) '' (pt '' V)))
    (hC : ∀ e, ∀ b, G.Lft e b → Cvr K q w h e (l.chartAt (qq i)) (G.ray e) b (points l.dom)) :
    ∃ (β : Side → ℝ → ℂ) (T : Side → ℝ), (∀ e, Flow K S₀ q w h x e (β e) (T e)) ∧ Sd (B.byLabel ℓ) β T V := by
  choose β T' a1 κ' r₀ a2 a3 a4 using fun e => side_sd G F X hB D hRg hRd hV hcd e (L e) (hS e) (hC e)
  refine ⟨β, T', a1, fun e Φ ε κ hF hΦV hoff => ?_⟩
  obtain ⟨d, hd⟩ := G.W.alt _ G.hu
  obtain ⟨h1, -, -, -, h3⟩ := N32_3Fin.sideStep (dual K) E E' _ G.W X.sites.dy c _ F _ G.hu d hd
  have hinv : ∀ {w : ℂ}, -(-w⁻¹)⁻¹ = w := fun {w} => by rw [inv_neg, neg_neg, inv_inv]
  have hpast : ∀ w ∈ H, exchange (pt w) ∉ (B.byLabel ℓ).trace ↔ localCoord (l.chartAt (qq i)) w ∈ Lf E E' d (qq m) := fun w hw => by
    rw [exch_pt (N43_5Fin.ne_zero_of_H hw), X.off_iff (inv_H hw), hinv, h1]
  have hm : ∀ z ∈ halfDisk ε, Φ z ∈ H := fun z hz => hF.maps (hd_sub hz)
  have hΨ : Hfs (fun z => localCoord (l.chartAt (qq i)) (Φ z)) ε :=
    ⟨hF.pos, X.conf.1.continuousOn.comp hF.cont hF.maps, X.conf.1.comp hF.diff hm, fun z hz w hw e => hF.inj hz hw (X.conf.2.injOn (hm z hz) (hm w hw) e)⟩
  have hray : ∀ s, G.ray s = pth (s.select E E') (qq m) := fun s => by cases s <;> rfl
  have hc : ∀ x' : ℝ, |x'| < ε → r₀ e ≤ κ x' ∧ localCoord (l.chartAt (qq i)) (Φ x') = pth (e.select E E') (qq m) (κ' e (κ x')) := fun x' hx' => by
    obtain ⟨g1, g2⟩ := hF.clk x' hx'
    have g3 := hΦV _ (hd_real hx')
    rw [g2] at g3 ⊢
    rw [← hray]
    exact (a3 e _ (Ioo_subset_Icc_self g1)).resolve_left g3
  have ho : ∀ z ∈ halfDisk ε, localCoord (l.chartAt (qq i)) (Φ z) ∉ range (pth (e.select E E') (qq m)) := fun z hz h => by
    rw [← hray] at h
    rcases a4 e _ (hm z hz) h with h | ⟨t, ht, h⟩
    · exact hΦV z (hd_sub hz) h
    · exact hoff e t ht ⟨z, hz, h⟩
  have hor : ∀ s : Side, Ori s κ (Ioo (-ε) ε) → Ori s (fun x' => κ' e (κ x')) (Ioo (-ε) ε) := fun s hs => by
    cases s
    · exact fun a ha b hb hab => a2 e (hc b (abs_lt.2 hb)).1 (hc a (abs_lt.2 ha)).1 (hs ha hb hab)
    · exact fun a ha b hb hab => a2 e (hc a (abs_lt.2 ha)).1 (hc b (abs_lt.2 hb)).1 (hs ha hb hab)
  constructor
  · intro h
    obtain ⟨z, hz, h4⟩ := rt_of G.W G.hu hd e hΨ (fun x' hx' => (hc x' hx').2) ho (hor e h)
    refine ⟨z, hz, ?_⟩
    by_contra h5
    exact Set.disjoint_left.1 h3 ((hpast _ (hm z hz)).1 h5) h4
  · intro h
    obtain ⟨z, hz, h4⟩ := lf_of G.W G.hu hd e hΨ (fun x' hx' => (hc x' hx').2) ho (hor (ot e) h)
    exact ⟨z, hz, (hpast _ (hm z hz)).2 h4⟩

/-- **The side of the past from one mark.** The hypotheses are those of `mark_of`. -/
theorem mark_sd (h2 : 2 < dual K) (hS : Sites qq v) (Gg : Geo (dual K) qq Lr Rr c) (hl : l.atWalls (dual K) (wls (Lr i) (Rr i)) .right)
    (W : World (dual K) E E' (range qq)) (Fu : N32_2Fin.Full E E' (range qq) c c.through)
    (hE : ∀ i, ∃ j : ℤ, Lr i = ((E (qq i)).addIndex j).sequence) (hE' : ∀ i, ∃ j : ℤ, Rr i = ((E' (qq i)).addIndex j).sequence)
    (hSc : ∀ m, qq m ∈ points (l.window (qq i)) → ∃ ℓ, N48_2Fin.Sc (dual K) qq v Lr Rr c i m l B ℓ) (hB : Chd B)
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
    ∃ y ∈ V, ∃ (β : Side → ℝ → ℂ) (T : Side → ℝ), (∀ e, Flow K S₀ q w h x e (β e) (T e)) ∧ Sd (B.byLabel (-y⁻¹)) β T V := by
  have h0 := N36_2Fin.share_start (hSh .left)
  replace h0 : (crv (pth E (qq m)) (qq m)).run 0 ∈ l.chartAt (qq i) '' (pt '' V) := h0
  rw [N28_4Fin.run_zero (W.ridge (mem_range_self m))] at h0
  obtain ⟨_, ⟨y, hy, rfl⟩, e1⟩ := h0
  have hm : qq m ∈ points (l.window (qq i)) := by
    have e2 := e1
    rw [N34_5FinPrj.chartAt_pt hl.1.1 _ (hV hy)] at e2
    rw [← OnePoint.coe_injective e2, N34_5FinPrj.points_window, ← N34_5FinPrj.project_image hl.1.1]
    exact ⟨_, ⟨y, hV hy, rfl⟩, rfl⟩
  obtain ⟨δ, A, P, s₀, s₁, t₀, t₁, G⟩ := pln_of h2 hS Gg hl hm W Fu hE hE'
  obtain ⟨ℓ, X⟩ := hSc m hm
  obtain ⟨Bf, D⟩ := cdt_of (S₀ := S₀) G hc hg hR hM
  rw [← hh] at D
  have hray : ∀ e, G.ray e = pth (e.select E E') (qq m) := fun e => by cases e <;> rfl
  obtain ⟨β, T, h3, h4⟩ := one_sd G Fu X hB D hRg hRd hV hcd L (fun e => by rw [hray]; exact hSh e)
    fun e b hb => cvr_of G hS.dy hF hc hcd hP e hb
  refine ⟨y, hy, β, T, h3, ?_⟩
  have h5 : exchange (pt ℓ) = pt y := by
    have h6 : exchange (pt ℓ) = pt (-ℓ⁻¹) := exch_pt (N43_5Fin.ne_zero_of_H X.lab)
    refine G.chart_inj ?_ ⟨y, hV hy, rfl⟩ (X.atq.trans e1.symm)
    rw [h6]; exact ⟨_, inv_H X.lab, rfl⟩
  have h6 : ℓ = -y⁻¹ := by
    have h7 := congrArg exchange h5
    rw [N48_2Fin.exch_exch, exch_pt (N43_5Fin.ne_zero_of_H (hV hy))] at h7
    exact OnePoint.coe_injective h7
  rwa [← h6]

end IGBlueprint.Lib.N53_1Fin

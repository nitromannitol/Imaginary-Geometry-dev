import IGBlueprint.Lib.N53_1FinKSmp
import IGBlueprint.Lib.N53_1FinLat

/-!
# Node 53.1, `HostStep`: the data of one sample

`good_of`: from the marks close to the label to the label. `Gds`: the data of a disk at a mark of the plane, for one field. `Gds.good`: with these data the flow
paths of the label bound its past.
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
open IGBlueprint.Lib.N36_2Fin (ang Wp stp Once Fit)
open IGBlueprint.Lib.N43_1Fin (Basis ratW)
open IGBlueprint.Lib.N47_2Fin.Pie (cds Ix)
open IGBlueprint.Lib.N48_1Fin (pairG)
open IGBlueprint.Lib.N48_2Fin (Sc)
open IGBlueprint.Lib.N48_4Fin (Chd)
open IGBlueprint.Lib.N62_8Fin (Sample Rigid Reads)
open IGBlueprint.Lib.N63_3Fin (Meet)

local notation "I" => unitInterval

variable {ι : Type} {K : ℝ} {G : HGraph} {S : Set Sample} {q : ℕ → ℂ} {w : ι → Window × Window} {x : ℂ}

/-- **From the marks close to the label to the label.** -/
theorem good_of {h : HField} {A₀ B : Curve} (hBe : B = pairG K G (signedIn (dual K) h)) (R : N48_2Fin.Rv A₀ B) (hx : x ∈ H) (hO : Once B (-x⁻¹)) (hK : narrow K)
    (hRg : Rigid (dual K) S) (hP : ∀ e, Pers K q w h e) (hn : ∃ p : Ix q w, q p.1.1 = x) {U : ℕ → Set ℂ} (hU : Shr U x)
    (H1 : ∀ j, ∃ y ∈ closure (U j), ∃ (β : Side → ℝ → ℂ) (T : Side → ℝ), (∀ e, Flow K S q w h x e (β e) (T e)) ∧
      Nr (B.byLabel (-y⁻¹)) β T (closure (U j))) : HostGoodC K G S q w x h := by
  obtain ⟨-, -, β, T, hF, -⟩ := H1 0
  refine ⟨β, T, hF, ?_⟩
  have e0 : value (exchange (pt x)) = -x⁻¹ := by rw [N48_2Fin.exch_pt (N43_5Fin.ne_zero_of_H hx)]; rfl
  rw [e0, ← hBe]
  refine past_lim R hx hO (fun e => (hF e).pos.le) (fun e => (hF e).start) fun ε hε => ?_
  obtain ⟨j, hj⟩ := hU.sm ε hε
  obtain ⟨y, hy, β', T', hF', hN⟩ := H1 j
  have key : ∀ e, β e '' Icc 0 (T e) = β' e '' Icc 0 (T' e) ∧ β e (T e) = β' e (T' e) := fun e => by
    obtain ⟨κ, h0, h1, h2⟩ := flow_uniq (hP e) (lateGo hK hRg) hn (hF e) (hF' e)
    have hT : T e ∈ Icc 0 (T e) := ⟨(hF e).pos.le, le_rfl⟩
    exact ⟨by rw [(fol_img h2 h0 hT).1, h1], by rw [← h1]; exact (h2.pos _ hT).symm⟩
  exact ⟨y, hU.sub j hy, hj hy, closure (U j), hj, β', T', fun e => (key e).1, fun e => (key e).2, hN⟩

/-- **The data of one sample**: the disk `l` at the mark `qq i`, with the field `h`, the reversed curve `B`, and the short curves `a` from the label `x`. -/
structure Gds (K : ℝ) (S : Set Sample) (q : ℕ → ℂ) (w : ι → Window × Window) (x : ℂ) (U : ℕ → Set ℂ) (a : Side → ℕ → Curve) (qq : ℕ → ℂ) (v : ℂ) (i : ℕ) (h : HField)
    (l : Lens) (B : Curve) (Ls Rs : ℕ → Ray) (E E' : ℂ → PlaneRay) (c : Contour) (g g' : PlaneField) (R : Side → ℂ → Passage) : Prop where
  W : World (dual K) E E' (range qq)
  full : N32_2Fin.Full E E' (range qq) c c.through
  geo : Geo (dual K) qq Ls Rs c
  eL : ∀ m, ∃ j : ℤ, Ls m = ((E (qq m)).addIndex j).sequence
  eR : ∀ m, ∃ j : ℤ, Rs m = ((E' (qq m)).addIndex j).sequence
  ray : ∀ e, ∀ v ∈ range qq, Rp (dual K) (ang e) (pth (e.select E E') v) (R e v)
  meet : ∀ e, ∀ v ∈ range qq, ∀ e', ∀ v' ∈ range qq, Meet (dual K) (tst (dual K) S) g (R e v) (R e' v')
  fork : ∀ e : Side, ∀ v ∈ range qq, N31_7Fin.Fork (pth (e.select E E') v) (pth (e.select E E'))
  pcs : ∀ (e : Side), ∀ u ∈ range qq, ∀ i₂ : Wp, u ∈ points (ratW _ i₂).1 → closure (points (ratW _ i₂).2) ⊆ points (l.window (qq i)) →
      Pcs (stp (e.select E E' u) (ratW _ i₂).1 u) fun p : Ix q w => (cds (dual K) (ang e) q w h p).map (l.chartAt (qq i))
  early : ∀ j, ∃ m, ∀ e : Side, ((a e j).map (l.chartAt (qq i))).sharesEarly (planeBranch (qq m) (e.select (Ls m) (Rs m))) (l.chartAt (qq i) '' (pt '' U j))
  tr : ∀ e j, (a e j).trace ⊆ pt '' closure (U j)
  pre : ∀ e i j, U i ⊆ U j → (a e i).Prefix (a e j)
  cod : ∀ (e : Side) (p : Ix q w), q p.1.1 = x → ∀ j, U j ⊆ points (w p.1.2).1 → (a e j).Prefix (cds (dual K) (ang e) q w h p)
  loc : ∀ (e : Side) (p : Ix q w), LocI (cds (dual K) (ang e) q w h p)
  pers : ∀ e, Pers K q w h e
  half : ∀ (e : Side) (p : Ix q w), (cds (dual K) (ang e) q w h p).trace ⊆ half
  chd : Chd B
  once : Once B (-x⁻¹)
  sc : ∀ m, qq m ∈ points (l.window (qq i)) → ∃ ℓ, Sc (dual K) qq v Ls Rs c i m l B ℓ
  mem : v ∈ points (l.window (qq i))
  fit : Fit (dual K) (Ls i) (Rs i) l
  congr : fieldCongr (sd (dual K)).r g g'
  field : h = l.unsigned (dual K) (qq i) g'

namespace Gds
variable {U : ℕ → Set ℂ} {a : Side → ℕ → Curve} {qq : ℕ → ℂ} {v : ℂ} {i : ℕ} {h : HField} {l : Lens} {B : Curve} {Ls Rs : ℕ → Ray} {E E' : ℂ → PlaneRay}
  {c : Contour} {g g' : PlaneField} {R : Side → ℂ → Passage}
variable (M : Gds K S q w x U a qq v i h l B Ls Rs E E' c g g' R)
include M

theorem branch (e : Side) (m : ℕ) : planeBranch (qq m) (e.select (Ls m) (Rs m)) = crv (pth (e.select E E') (qq m)) (qq m) := by
  cases e with
  | left => obtain ⟨z, hz⟩ := M.eL m; exact (congrArg (Ray.limitPath ⊤ (qq m)) hz).trans ((M.W.nL _ (mem_range_self m)).limitPath z (qq m))
  | right => obtain ⟨z, hz⟩ := M.eR m; exact (congrArg (Ray.limitPath ⊤ (qq m)) hz).trans ((M.W.nR _ (mem_range_self m)).limitPath z (qq m))

theorem ridge (e : Side) (m : ℕ) : N28_4Fin.Ridge (pth (e.select E E') (qq m)) (qq m) := by
  cases e
  · exact M.W.ridge (mem_range_self m)
  · exact M.W.sw.ridge (mem_range_self m)

theorem cont : ContinuousOn (l.chartAt (qq i)) (closure IGBlueprint.half) := N36_2Fin.disk_cont M.geo M.fit

theorem inj : InjOn (l.chartAt (qq i)) IGBlueprint.half := by
  have hv := N36_2Fin.fit_valid M.fit
  rintro _ ⟨y, hy, rfl⟩ _ ⟨y', hy', rfl⟩ e
  rw [N34_5FinPrj.chartAt_pt hv _ hy, N34_5FinPrj.chartAt_pt hv _ hy'] at e
  rw [(N36_2Fin.prj_bij M.geo M.fit).injOn hy hy' (add_right_cancel (OnePoint.coe_injective e))]

theorem share (j : ℕ) : ∃ m, ∀ e : Side, ((a e j).map (l.chartAt (qq i))).sharesEarly (crv (pth (e.select E E') (qq m)) (qq m)) (l.chartAt (qq i) '' (pt '' closure (U j))) := by
  obtain ⟨m, hm⟩ := M.early j
  refine ⟨m, fun e => ?_⟩
  rw [← M.branch e m]
  obtain ⟨s, hs, t, ht, u, hu, v, hv, h5, h6⟩ := hm e
  exact ⟨s, hs, t, ht, u, hu, v, hv, h5.trans (image_mono (image_mono subset_closure)), h6⟩

/-- The short curves do not rest. -/
theorem moves (hU : Shr U x) (e : Side) (j : ℕ) : ∃ r ∈ I, (a e j).run r ≠ (a e j).run 0 := by
  obtain ⟨m, hm⟩ := M.share j
  have hth := (M.tr e j).trans (image_mono (hU.sub j))
  have hy := M.ridge e m
  obtain ⟨ρ₀, ρ₁, hρ, σ, -, -, h7, -⟩ := early_clk hy (M.cont.mono (hth.trans subset_closure)) (M.inj.mono hth) (hm e)
  by_contra hcon
  push Not at hcon
  obtain ⟨d, hd, -, hi⟩ := hy.arc ρ₀
  have m0 : ρ₀ ∈ Icc ρ₀ ρ₁ := ⟨le_rfl, hρ.le⟩
  have h1 : ρ₀ < min (ρ₀ + d) ρ₁ := lt_min (by linarith) hρ
  have m1 : min (ρ₀ + d) ρ₁ ∈ Icc ρ₀ ρ₁ := ⟨h1.le, min_le_right _ _⟩
  refine h1.ne' (hi ⟨by linarith, min_le_left _ _⟩ ⟨by linarith, by linarith⟩ (OnePoint.coe_injective ((h7 _ m1).2.symm.trans (Eq.trans ?_ (h7 _ m0).2))))
  rw [hcon _ (h7 _ m1).1, hcon _ (h7 _ m0).1]

/-- **The flow paths of the label bound its past.** -/
theorem good (hK : narrow K) (h2 : 2 < dual K) (hS : Sites qq v) (hRg : Rigid (dual K) S) (hRd : ∀ p ∈ S, Reads (dual K) p.1 p.2.2) (hw : Basis (points hWin) w)
    {n : ℕ} (hn : q n = x) (hx : x ∈ H) (hU : Shr U x) (hBe : B = pairG K G (signedIn (dual K) h)) : HostGoodC K G S q w x h := by
  obtain ⟨m₀, hm₀⟩ := hS.mem
  obtain ⟨ℓ, X⟩ := M.sc m₀ (hm₀ ▸ M.mem)
  refine good_of hBe X.rev hx M.once hK hRg M.pers ?_ hU fun j => ?_
  · obtain ⟨l, h1, -⟩ := hw.ex {x} H isCompact_singleton isConnected_singleton hWin.isOpen (singleton_subset_iff.2 hx) subset_rfl
    exact ⟨⟨(n, l), by show q n ∈ _; rw [hn]; exact h1 rfl⟩, hn⟩
  · obtain ⟨m, hm⟩ := M.share j
    exact mark_of h2 hS M.geo M.fit.1 M.W M.full M.eL M.eR M.sc M.chd M.cont M.congr M.ray M.meet hRg hRd (hU.sub j) M.field M.fork M.half M.pcs
      (fun e => lnc_of hw hn hU e (M.tr e) (M.pre e) (M.cod e) (M.loc e) (M.moves hU e) j) hm

end Gds
end IGBlueprint.Lib.N53_1Fin

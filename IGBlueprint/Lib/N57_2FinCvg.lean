import IGBlueprint.Lib.N57_2FinFib
import IGBlueprint.Lib.CurveBorel

/-!
# Node 57.2: the banks are the limit of the images of the later banks

`close_of`: after a cut at an early time the image of the later bank and the bank agree up to the cut, and the rest of both is on the early part of the path.
In `N57_2FinMst` this gives the convergence of the images to the banks.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N57_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin
open IGBlueprint.Lib.N57_1Fin (Cut)
open IGBlueprint.Lib.N49_2Fin (RR JR FineR cr tl ix lvl ul gq)
open IGBlueprint.Lib.N49_1Fin (RT Cu)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N59_2Fin (wc)

local notation "I" => unitInterval

variable {K : ℝ} {s : Side} {v : ℂ} {n : ℕ} {g : HField} {t : ℝ≥0} {κ κ' : ℝ≥0 → ℝ}

/-- A point of a bank is on the part after the cut or on the path before it. -/
theorem tail_pts {Z : BankPair} {X : Curve} {a : ℝ} (h : Is Z X) (hc : Cut X.run a) {s : Side} {w : Sph} (hw : w ∈ (Z s).trace)
    (hn : w ∉ (Tb Z X a s).trace) : w ∈ X.run '' Icc 0 a := by
  have hP := pre_of_ordered h.ord
  have tr := trunc_tb (ends_of h.ord) hc (bank_through hP hc)
  rw [trunc_iff hP tr hw] at hn
  have hwX := (hP.back s).1 hw
  exact ⟨_, ⟨(fmem X w).1, (not_le.1 hn).le⟩, first_run hwX⟩

/-- Curves with uniformly close clocks are close. -/
theorem fd_le_of {F G : ℝ → Sph} (hF : ContinuousOn F I) (hG : ContinuousOn G I) {η : ℝ} (h : ∀ u ∈ I, sdist (F u) (G u) ≤ η) :
    (Curve.ofFun F).fd (Curve.ofFun G) ≤ η := by
  let p : RawCurve := ⟨fun u => F u, continuousOn_iff_continuous_domRestrict.1 hF⟩
  let q : RawCurve := ⟨fun u => G u, continuousOn_iff_continuous_domRestrict.1 hG⟩
  rw [N17_2Chart.ofFun_eq (F := F) (p := p) fun _ => rfl, N17_2Chart.ofFun_eq (F := G) (p := q) fun _ => rfl, CurveBorel.fd_ofRaw]
  exact (CurveBorel.matchCost_le_mc p q (OrderIso.refl _)).trans (CurveBorel.mc_le _ _ _ fun u => h u u.2)

/-- **The image of the later bank is close to the bank.** -/
theorem close_of (h : Pth K s v g) (hv : v ∈ H) (c : Cl K s v n g t κ κ') {η : ℝ}
    (hη : ∀ p ∈ (liftC (RR K s v g)).run '' Icc 0 (κ (tl K s v n g + t)), ∀ q ∈ (liftC (RR K s v g)).run '' Icc 0 (κ (tl K s v n g + t)), sdist p q ≤ η) (h0 : 0 ≤ η)
    (e : Side) : ((Zb K s n (gN K s v n g) e).map (Ph (RR K s v g).W (tl K s v n g))).fd (geometricBanks K (s.rootWord K) v g e) ≤ η := by
  have L := c.L
  have G := img h.fine.whole' h.gen h.isb c.k L
  have hcut := L.k'.cut_later h.gen L.S.gen L.S.later L.S.whole L.pos L.cut
  obtain ⟨b, hb, hBt, τ, t1, t2, t3, t4, t5⟩ := (c.loc h hv).clk e
  change ∀ u ∈ Icc 0 b, (geometricBanks K (s.rootWord K) v g e).run (τ u) = Ph (RR K s v g).W (tl K s v n g) ((Zb K s n (gN K s v n g) e).run u) at t5
  set φ := Ph (RR K s v g).W (tl K s v n g) with hφ
  set Z := geometricBanks K (s.rootWord K) v g with hZ
  set Z' := Zb K s n (gN K s v n g) with hZ'
  set X := liftC (RR K s v g) with hX
  have hZs : (Z e).Simple := ((c.loc h hv).arc e).simple
  have hZs' : (Z' e).Simple := ((c.loc h hv).arc' e).simple
  have hsub' : (Z' e).trace ⊆ closure half := (walk_closed e).trans L.S.is.sub
  have hbI : b ∈ Icc (0:ℝ) b := ⟨hb.1.le, le_rfl⟩
  have hφc : ContinuousOn (fun u => φ ((Z' e).run u)) I :=
    ((Ph_cont h.gen).mono hsub').comp (N17_2Window.continuous_run _).continuousOn fun u hu => run_mem _ hu
  -- the clock of the bank
  let σ : ℝ → ℝ := fun u => if u ≤ b then τ u else τ b + (1 - τ b) * ((u - b) / (1 - b))
  have hb1 : 0 < 1 - b := by linarith [hb.2]
  have hτ1 := t4 b hbI
  have hσ1 : ∀ u ≤ b, σ u = τ u := fun u hu => ite_eq_left hu
  have hσ2 : ∀ u, b ≤ u → σ u = τ b + (1 - τ b) * ((u - b) / (1 - b)) := fun u hu => by
    rcases hu.eq_or_lt with rfl | hu
    · rw [hσ1 b le_rfl]; simp
    · exact ite_eq_right (not_le.2 hu)
  have hσc : ContinuousOn σ I := by
    have e1 : I = Icc 0 b ∪ Icc b 1 := (Icc_union_Icc_eq_Icc hb.1.le hb.2.le).symm
    rw [e1]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
    · exact t1.congr fun u hu => hσ1 u hu.2
    · refine ContinuousOn.congr (f := fun u => τ b + (1 - τ b) * ((u - b) / (1 - b))) (by fun_prop) fun u hu => hσ2 u hu.1
  have hq : ∀ u ∈ Icc b 1, (u - b) / (1 - b) ∈ Icc (0:ℝ) 1 := fun u hu => ⟨div_nonneg (by linarith [hu.1]) hb1.le, (div_le_one hb1).2 (by linarith [hu.2])⟩
  have hge : ∀ u ∈ Icc b 1, τ b ≤ σ u := fun u hu => by
    rw [hσ2 u hu.1]; nlinarith [(hq u hu).1, hτ1.2]
  have hσm : MonotoneOn σ I := fun x hx y hy hxy => by
    rcases le_total y b with hyb | hyb
    · rw [hσ1 x (hxy.trans hyb), hσ1 y hyb]
      exact t2.monotoneOn ⟨hx.1, hxy.trans hyb⟩ ⟨hy.1, hyb⟩ hxy
    · rcases le_total x b with hxb | hxb
      · rw [hσ1 x hxb]
        exact (t2.monotoneOn ⟨hx.1, hxb⟩ hbI hxb).trans (hge y ⟨hyb, hy.2⟩)
      · rw [hσ2 x hxb, hσ2 y hyb]
        have : (x - b) / (1 - b) ≤ (y - b) / (1 - b) := div_le_div_of_nonneg_right (by linarith) hb1.le
        nlinarith [hτ1.2]
  have hσ0 : σ 0 = 0 := by rw [hσ1 0 hb.1.le, t3]
  have hσe : σ 1 = 1 := by rw [hσ2 1 hb.2.le, div_self hb1.ne']; ring
  have hσI : MapsTo σ I I := fun u hu => ⟨hσ0 ▸ hσm ⟨le_rfl, zero_le_one⟩ hu hu.1, hσe ▸ hσm hu ⟨zero_le_one, le_rfl⟩ hu.2⟩
  have hσs : ∀ y ∈ I, ∃ u ∈ I, σ u = y := fun y hy => intermediate_value_Icc zero_le_one hσc (by rw [hσ0, hσe]; exact hy)
  have eZ : Z e = Curve.ofFun fun u => (Z e).run (σ u) := by
    conv_lhs => rw [← N62_7Fin.ofFun_run (Z e)]
    exact (N62_7Fin.ofFun_reparam (g := (Z e).run) (φ := σ) (N17_2Window.continuous_run _).continuousOn ⟨hσm, hσI, hσs⟩ fun u _ => rfl).symm
  have hcl : ContinuousOn (fun u => (Z e).run (σ u)) I := (N17_2Window.continuous_run _).comp_continuousOn hσc
  -- the rests are on the early path
  have r1 : ∀ x ∈ I, τ b ≤ x → (Z e).run x ∈ X.run '' Icc 0 (κ (tl K s v n g + t)) := fun x hx hbx => by
    have key : ∀ x ∈ I, τ b < x → (Z e).run x ∈ X.run '' Icc 0 (κ (tl K s v n g + t)) := fun x hx hbx => by
      refine tail_pts h.isb G.cut (run_mem _ hx) fun hm => ?_
      rw [G.eq e, N54_1Fin.trace_map_on ((Ph_cont h.gen).mono ((walk_closed e).trans G.half))] at hm
      obtain ⟨w, hw, e2⟩ := hm
      have hw' : w ∈ (Z' e).run '' Icc 0 b := hBt ▸ hw
      obtain ⟨u, hu, rfl⟩ := hw'
      have e3 : (Z e).run (τ u) = (Z e).run x := (t5 u hu).trans e2
      have e4 := hZs ⟨(t4 u hu).1, (t4 u hu).2.le⟩ hx e3
      exact absurd (t2.monotoneOn hu hbI hu.2) (not_le.2 (e4 ▸ hbx))
    rcases hbx.lt_or_eq with h1 | h1
    · exact key x hx h1
    · -- the point of the cut, by closedness
      have hcc : IsClosed (X.run '' Icc 0 (κ (tl K s v n g + t))) := (isCompact_Icc.image (N17_2Window.continuous_run X)).isClosed
      have hlt : τ b < 1 := hτ1.2
      rw [← h1]
      refine hcc.mem_of_tendsto (((N17_2Window.continuous_run (Z e)).tendsto (τ b)).mono_left (nhdsWithin_le_nhds (s := Ioi (τ b)))) ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hlt)] with y hy hy1
      exact key y ⟨hτ1.1.trans (le_of_lt hy), le_of_lt hy1⟩ hy
  have r2 : ∀ u ∈ Icc b 1, φ ((Z' e).run u) ∈ X.run '' Icc 0 (κ (tl K s v n g + t)) := fun u hu => by
    rcases hu.1.eq_or_lt with rfl | hlt
    · rw [← t5 b hbI]; exact r1 _ ⟨hτ1.1, hτ1.2.le⟩ le_rfl
    have huI : u ∈ I := ⟨hb.1.le.trans hu.1, hu.2⟩
    obtain ⟨x, hx, ex⟩ := tail_pts L.S.is hcut (run_mem (Z' e) huI) fun hm => by
      have hm' : (Z' e).run u ∈ (Z' e).run '' Icc 0 b := hBt ▸ hm
      obtain ⟨w, hw, e2⟩ := hm'
      have := hZs' ⟨hw.1, hw.2.trans hb.2.le⟩ huI e2
      exact absurd hw.2 (not_le.2 (this ▸ hlt))
    obtain ⟨p, rfl⟩ := L.k'.surj x ⟨hx.1, hx.2.trans_lt (L.k'.lt t)⟩
    rw [L.k'.run] at ex
    refine ⟨κ (tl K s v n g + p), ⟨by rw [← c.k.zero]; exact c.k.mono.monotone bot_le, c.k.mono.monotone (add_le_add_right (L.k'.mono.le_iff_le.1 hx.2) _)⟩, ?_⟩
    rw [c.k.run, later h.gen L.S.gen L.S.later, ← ex]
    show _ = Ph _ _ _
    unfold Ph
    rw [ite_eq_right (wp_ne _), wc_wp]
  rw [eZ]
  show (Curve.ofFun (φ ∘ (Z' e).run)).fd _ ≤ η
  refine fd_le_of hφc hcl fun u hu => ?_
  rcases le_total u b with hub | hub
  · show sdist (φ ((Z' e).run u)) ((Z e).run (σ u)) ≤ η
    rw [hσ1 u hub, t5 u ⟨hu.1, hub⟩, CurveBorel.sdist_self]; exact h0
  · exact hη _ (r2 u ⟨hub, hu.2⟩) _ (r1 _ (hσI hu) (hge u ⟨hub, hu.2⟩))

end IGBlueprint.Lib.N57_2Fin

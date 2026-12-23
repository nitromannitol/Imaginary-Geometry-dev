import IGBlueprint.Lib.N53_1FinSMrk
import IGBlueprint.Lib.N53_1FinKFin

/-!
# Node 53.1, `SideStep`: the flow paths of a label in the half-plane and the side of the past

`inside_lim`: the clause `InSide` for a label from the clause `Sd` for marks close to it. **`hostStepRS`**: `HostStepRS` is `HostStepR` with `HostGoodS` in place of
`HostGoodC`, so with the clause `InSide` added. The input is the open node 34.4, as for `hostStepR`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N32_3Fin (ctr seeds)
open IGBlueprint.Lib.N34_5Fin (Sites Open34_4)
open IGBlueprint.Lib.N36_2Fin (Once)
open IGBlueprint.Lib.N43_1Fin (Basis)
open IGBlueprint.Lib.N47_2Fin.Pie (cds Ix)
open IGBlueprint.Lib.N48_1Fin (pairG)
open IGBlueprint.Lib.N48_2Fin (Rv exch_pt)
open IGBlueprint.Lib.N62_8Fin (Sample Rigid Reads Carrier)

/-- A path does not rest on the flat side of a half disk. -/
theorem flat_moves {b : ℝ → ℂ} {T : ℝ} (hl : ∀ t ∈ Ioo 0 T, ∃ d > t, InjOn b (Icc t d)) {F : ℂ → ℂ} {δ : ℝ} {κ : ℝ → ℝ} (hF : Flp b T F δ κ) {s : Side}
    (ho : Ori s κ (Ioo (-δ) δ)) (x : ℂ) : ∃ y : ℝ, |y| < δ ∧ F y ≠ x := by
  by_contra hc
  push Not at hc
  have hδ := hF.pos
  set J := Ioo (-(δ / 2)) (δ / 2) with hJ
  have hsub : ∀ y ∈ Icc (-(δ / 2)) (δ / 2), |y| < δ := fun y hy => abs_lt.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hsub' : ∀ y ∈ J, |y| < δ := fun y hy => hsub y (Ioo_subset_Icc_self hy)
  have e0 : -(δ / 2) ∈ Icc (-(δ / 2)) (δ / 2) := ⟨le_rfl, by linarith⟩
  have e1 : δ / 2 ∈ Icc (-(δ / 2)) (δ / 2) := ⟨by linarith, le_rfl⟩
  set lo := min (κ (-(δ / 2))) (κ (δ / 2)) with hlo
  have lo0 : 0 < lo := lt_min (hF.clk _ (hsub _ e0)).1.1 (hF.clk _ (hsub _ e1)).1.1
  -- each value of the clock is above `lo` and is not the least one
  have hb : ∀ y ∈ J, lo ≤ κ y ∧ ∃ y' ∈ J, κ y' < κ y := fun y hy => by
    cases s
    · exact ⟨(min_le_right _ _).trans (ho (abs_lt.1 (hsub' y hy)) (abs_lt.1 (hsub _ e1)) hy.2).le, (y + δ / 2) / 2, ⟨by linarith [hy.1], by linarith [hy.2]⟩,
        ho (abs_lt.1 (hsub' y hy)) (abs_lt.1 (hsub' _ ⟨by linarith [hy.1], by linarith [hy.2]⟩)) (by linarith [hy.2])⟩
    · exact ⟨(min_le_left _ _).trans (ho (abs_lt.1 (hsub _ e0)) (abs_lt.1 (hsub' y hy)) hy.1).le, (y - δ / 2) / 2, ⟨by linarith [hy.1], by linarith [hy.2]⟩,
        ho (abs_lt.1 (hsub' _ ⟨by linarith [hy.1], by linarith [hy.2]⟩)) (abs_lt.1 (hsub' y hy)) (by linarith [hy.1])⟩
  have h0 : (0 : ℝ) ∈ J := ⟨by linarith, by linarith⟩
  have hbd : BddBelow (κ '' J) := ⟨lo, by rintro _ ⟨y, hy, rfl⟩; exact (hb y hy).1⟩
  have hne : (κ '' J).Nonempty := ⟨_, 0, h0, rfl⟩
  have h1 : lo ≤ sInf (κ '' J) := le_csInf hne (by rintro _ ⟨y, hy, rfl⟩; exact (hb y hy).1)
  have h2 : sInf (κ '' J) < T := (csInf_le hbd ⟨0, h0, rfl⟩).trans_lt (hF.clk 0 (hsub' 0 h0)).1.2
  obtain ⟨d, hd, hi⟩ := hl _ ⟨lo0.trans_le h1, h2⟩
  obtain ⟨_, ⟨y, hy, rfl⟩, h3⟩ := exists_lt_of_csInf_lt hne hd
  obtain ⟨y', hy', h4⟩ := (hb y hy).2
  have h5 : b (κ y') = b (κ y) := by rw [← (hF.clk y' (hsub' y' hy')).2, ← (hF.clk y (hsub' y hy)).2, hc y' (hsub' y' hy'), hc y (hsub' y hy)]
  exact h4.ne (hi ⟨csInf_le hbd ⟨y', hy', rfl⟩, (h4.trans h3).le⟩ ⟨csInf_le hbd ⟨y, hy, rfl⟩, h3.le⟩ h5)

variable {A₀ B : Curve} {x : ℂ}

/-- **The side of the past of the label**, from marks close to the label. -/
theorem inside_lim (R : Rv A₀ B) (hx : x ∈ H) (hO : Once B (-x⁻¹)) {β : Side → ℝ → ℂ} {T : Side → ℝ} (hl : ∀ e, ∀ t ∈ Ioo 0 (T e), ∃ d > t, InjOn (β e) (Icc t d))
    (H1 : ∀ ε > 0, ∃ y ∈ H, dist y x < ε ∧ ∃ V ⊆ ball x ε, ∃ (β' : Side → ℝ → ℂ) (T' : Side → ℝ), (∀ e, β e '' Icc 0 (T e) = β' e '' Icc 0 (T' e)) ∧
      (∀ e, ∃ σ : ℝ → ℝ, StrictMonoOn σ (Icc 0 (T e)) ∧ MapsTo σ (Ioo 0 (T e)) (Ioo 0 (T' e)) ∧ ∀ t ∈ Icc 0 (T e), β e t = β' e (σ t)) ∧
      Sd (B.byLabel (-y⁻¹)) β' T' V) : InSide (B.byLabel (-x⁻¹)) β T := by
  have key : ∀ (e : Side) (F : ℂ → ℂ) (δ : ℝ) (κ : ℝ → ℝ), Flp (β e) (T e) F δ κ → (∀ s, ∀ t ∈ Icc 0 (T s), β s t ∉ F '' halfDisk δ) →
      (Ori e κ (Ioo (-δ) δ) → ∃ z ∈ halfDisk δ, exchange (pt (F z)) ∈ (B.byLabel (-x⁻¹)).trace) ∧
      (Ori (ot e) κ (Ioo (-δ) δ) → ∃ z ∈ halfDisk δ, exchange (pt (F z)) ∉ (B.byLabel (-x⁻¹)).trace) := fun e F δ κ hF hoff => by
    -- a smaller half disk away from the label
    have main : ∀ s : Side, Ori s κ (Ioo (-δ) δ) → ∃ (r : ℝ) (y₁ : ℝ), |y₁| + r ≤ δ ∧ ∃ y ∈ H, (∀ z ∈ halfDisk r, exchange (pt (F (z + y₁))) ∈ (B.byLabel (-x⁻¹)).trace ↔
        exchange (pt (F (z + y₁))) ∈ (B.byLabel (-y⁻¹)).trace) ∧ ∃ κ', Ori s κ' (Ioo (-r) r) ∧
        ((Ori e κ' (Ioo (-r) r) → ∃ z ∈ halfDisk r, exchange (pt (F (z + y₁))) ∈ (B.byLabel (-y⁻¹)).trace) ∧
          (Ori (ot e) κ' (Ioo (-r) r) → ∃ z ∈ halfDisk r, exchange (pt (F (z + y₁))) ∉ (B.byLabel (-y⁻¹)).trace)) := fun s hs => by
      obtain ⟨y₁, hy₁, hne⟩ := flat_moves (hl e) hF hs x
      have G : Hfs F δ := ⟨hF.pos, hF.cont, hF.diff, hF.inj⟩
      have hε : 0 < dist (F y₁) x / 2 := half_pos (dist_pos.2 hne)
      set ε := dist (F y₁) x / 2 with hεd
      have G' := G.shift (x := y₁) (r := δ - |y₁|) (by linarith) (by linarith)
      obtain ⟨r, hr, hr', hn⟩ := near_of' G'.pos G'.cont (O := (closedBall x ε)ᶜ) isClosed_closedBall.isOpen_compl (by
        show F ((0 : ℂ) + y₁) ∉ closedBall x ε
        rw [zero_add, mem_closedBall]; linarith)
      have hrr : |y₁| + r ≤ δ := by linarith
      have hn' : ∀ z ∈ Hd r, F (z + y₁) ∉ ball x ε := fun z hz h => hn z hz (ball_subset_closedBall h)
      obtain ⟨δ', hδ', h1⟩ := near_tr R hx hO hε
      obtain ⟨y, hy, hyx, V, hV, β', T', a1, a2, a3⟩ := H1 (min ε δ') (lt_min hε hδ')
      obtain ⟨σ, b1, b2, b3⟩ := a2 e
      have hj : ∀ x' : ℝ, |x'| < r → |x' + y₁| < δ := fun x' hx' => (abs_add_le _ _).trans_lt (by linarith)
      have hc : ∀ x' : ℝ, |x'| < r → κ (x' + y₁) ∈ Ioo 0 (T e) := fun x' hx' => (hF.clk _ (hj x' hx')).1
      have hF' : Flp (β' e) (T' e) (fun z => F (z + y₁)) r (fun x' => σ (κ (x' + y₁))) := by
        refine ⟨hr, G.cont.comp (by fun_prop) fun z hz => hd_shift hrr hz, G.diff.comp (by fun_prop) fun z hz => hd_shift' hrr hz,
          fun z hz w hw e' => add_right_cancel (G.inj (hd_shift' hrr hz) (hd_shift' hrr hw) e'), fun z hz => hF.maps (hd_shift hrr hz), fun x' hx' => ⟨b2 (hc x' hx'), ?_⟩⟩
        show F ((x' : ℂ) + (y₁ : ℂ)) = _
        rw [← Complex.ofReal_add, (hF.clk _ (hj x' hx')).2, b3 _ (Ioo_subset_Icc_self (hc x' hx'))]
      refine ⟨r, y₁, hrr, y, hy, fun z hz => h1 y hy (hyx.trans_le (min_le_right _ _)) _ ?_, _, ?_, a3 e _ r _ hF' (fun z hz h => ?_) fun s' t ht h => ?_⟩
      · rintro ⟨w, hw, h⟩
        exact hn' z (hd_sub hz) (OnePoint.coe_injective h ▸ hw)
      · have hi : ∀ x' ∈ Ioo (-r) r, x' + y₁ ∈ Ioo (-δ) δ := fun x' hx' => abs_lt.1 (hj x' (abs_lt.2 hx'))
        have hc' : ∀ x' ∈ Ioo (-r) r, κ (x' + y₁) ∈ Icc 0 (T e) := fun x' hx' => Ioo_subset_Icc_self (hc x' (abs_lt.2 hx'))
        cases s
        · exact fun a ha b hb hab => b1 (hc' b hb) (hc' a ha) (hs (hi a ha) (hi b hb) (by linarith))
        · exact fun a ha b hb hab => b1 (hc' a ha) (hc' b hb) (hs (hi a ha) (hi b hb) (by linarith))
      · exact hn' z hz (ball_subset_ball (min_le_left _ _) (hV h))
      · obtain ⟨t', ht', h2⟩ := (a1 s').ge ⟨t, ht, rfl⟩
        obtain ⟨z, hz, h3⟩ := h
        exact hoff s' t' ht' ⟨_, hd_shift' hrr hz, h3.trans h2.symm⟩
    constructor
    · intro hs
      obtain ⟨r, y₁, hrr, y, -, h1, κ', h2, h3, -⟩ := main e hs
      obtain ⟨z, hz, h4⟩ := h3 h2
      exact ⟨_, hd_shift' hrr hz, (h1 z hz).2 h4⟩
    · intro hs
      obtain ⟨r, y₁, hrr, y, -, h1, κ', h2, -, h3⟩ := main (ot e) hs
      obtain ⟨z, hz, h4⟩ := h3 h2
      exact ⟨_, hd_shift' hrr hz, fun h => h4 ((h1 z hz).1 h)⟩
  intro e F δ κ hF hoff
  obtain ⟨k1, k2⟩ := key e F δ κ hF hoff
  cases e
  · exact ⟨fun h => (k2 h).imp fun z hz => ⟨hz.1, iff_of_false hz.2 Side.noConfusion⟩, fun h => (k1 h).imp fun z hz => ⟨hz.1, iff_of_true hz.2 rfl⟩⟩
  · exact ⟨fun h => (k1 h).imp fun z hz => ⟨hz.1, iff_of_true hz.2 rfl⟩, fun h => (k2 h).imp fun z hz => ⟨hz.1, iff_of_false hz.2 Side.noConfusion⟩⟩

/-- A connected set off the frontier which has a point outside a closed set is outside. -/
theorem out_of_conn {X : Type} [TopologicalSpace X] {s A : Set X} (hs : IsPreconnected s) (hA : IsClosed A) (hf : ∀ y ∈ s, y ∉ frontier A) {y : X} (hy : y ∈ s)
    (hyA : y ∉ A) {z : X} (hz : z ∈ s) : z ∉ A := by
  have hin : ∀ y ∈ s, y ∈ A → y ∈ interior A := fun y hy h => by
    by_contra hc
    exact hf y hy ⟨subset_closure h, hc⟩
  have h1 : s ⊆ interior A ∪ Aᶜ := fun y hy => by
    by_cases h : y ∈ A
    exacts [.inl (hin y hy h), .inr h]
  rcases hs.subset_or_subset isOpen_interior hA.isOpen_compl (disjoint_compl_right.mono_left interior_subset) h1 with h | h
  · exact absurd (interior_subset (h hy)) hyA
  · exact h hz

/-- **`InSide` for all points of the half disk.** By `PastC.rim` a half disk off both paths is in the past or outside, so one point of it decides. -/
theorem InSide.all {A : Curve} {β : Side → ℝ → ℂ} {T : Side → ℝ} (h : InSide A β T) (hP : PastC A β T) (hcl : IsClosed A.trace) {e : Side} {F : ℂ → ℂ} {δ : ℝ} {κ : ℝ → ℝ}
    (hF : Flp (β e) (T e) F δ κ) (hoff : ∀ s, ∀ t ∈ Icc 0 (T s), β s t ∉ F '' halfDisk δ) :
    (StrictMonoOn κ (Ioo (-δ) δ) → ∀ z ∈ halfDisk δ, (exchange (pt (F z)) ∈ A.trace ↔ e = .right)) ∧
      (StrictAntiOn κ (Ioo (-δ) δ) → ∀ z ∈ halfDisk δ, (exchange (pt (F z)) ∈ A.trace ↔ e = .left)) := by
  have hs : IsPreconnected ((fun z => exchange (pt (F z))) '' halfDisk δ) := (hd_conv δ).isPreconnected.image _
    ((N17_2Rev.continuous_exchange.comp OnePoint.continuous_coe).comp_continuousOn hF.diff.continuousOn)
  have hf : ∀ y ∈ (fun z => exchange (pt (F z))) '' halfDisk δ, y ∉ frontier A.trace := by
    rintro _ ⟨w, hw, rfl⟩ hf
    obtain ⟨s, t, ht, h3⟩ := hP.rim _ (hF.maps (hd_sub hw)) hf
    exact hoff s t ht ⟨w, hw, h3⟩
  have hom : ∀ z ∈ halfDisk δ, ∀ z' ∈ halfDisk δ, exchange (pt (F z)) ∈ A.trace → exchange (pt (F z')) ∈ A.trace := fun z hz z' hz' h1 => by
    by_contra h2
    exact out_of_conn hs hcl hf ⟨z', hz', rfl⟩ h2 ⟨z, hz, rfl⟩ h1
  obtain ⟨h1, h2⟩ := h e F δ κ hF hoff
  exact ⟨fun ho z hz => let ⟨z', hz', e'⟩ := h1 ho; ⟨fun g => e'.1 (hom z hz z' hz' g), fun g => hom z' hz' z hz (e'.2 g)⟩,
    fun ho z hz => let ⟨z', hz', e'⟩ := h2 ho; ⟨fun g => e'.1 (hom z hz z' hz' g), fun g => hom z' hz' z hz (e'.2 g)⟩⟩

variable {ι : Type} {K : ℝ} {G : HGraph} {S : Set Sample} {q : ℕ → ℂ} {w : ι → Window × Window}

namespace Gds
variable {U : ℕ → Set ℂ} {a : Side → ℕ → Curve} {qq : ℕ → ℂ} {v : ℂ} {i : ℕ} {h : HField} {l : Lens} {B : Curve} {Ls Rs : ℕ → Ray} {E E' : ℂ → PlaneRay}
  {c : Contour} {g g' : PlaneField} {R : Side → ℂ → Passage}
variable (M : Gds K S q w x U a qq v i h l B Ls Rs E E' c g g' R)
include M

/-- **The flow paths of the label bound its past, which is on the correct side of each.** -/
theorem good_s (hK : narrow K) (h2 : 2 < dual K) (hS : Sites qq v) (hRg : Rigid (dual K) S) (hRd : ∀ p ∈ S, Reads (dual K) p.1 p.2.2) (hw : Basis (points hWin) w)
    {n : ℕ} (hn : q n = x) (hx : x ∈ H) (hU : Shr U x) (hBe : B = pairG K G (signedIn (dual K) h)) : HostGoodS K G S q w x h := by
  obtain ⟨β, T, hF, hP⟩ := M.good hK h2 hS hRg hRd hw hn hx hU hBe
  refine ⟨β, T, hF, hP, ?_⟩
  have hp : ∃ p : Ix q w, q p.1.1 = x := by
    obtain ⟨l, h1, -⟩ := hw.ex {x} H isCompact_singleton isConnected_singleton hWin.isOpen (singleton_subset_iff.2 hx) subset_rfl
    exact ⟨⟨(n, l), by show q n ∈ _; rw [hn]; exact h1 rfl⟩, hn⟩
  obtain ⟨m₀, hm₀⟩ := hS.mem
  obtain ⟨ℓ, X⟩ := M.sc m₀ (hm₀ ▸ M.mem)
  have e0 : value (exchange (pt x)) = -x⁻¹ := by rw [exch_pt (N43_5Fin.ne_zero_of_H hx)]; rfl
  rw [e0, ← hBe]
  refine inside_lim X.rev hx M.once (fun e => (hF e).loc) fun ε hε => ?_
  obtain ⟨j, hj⟩ := hU.sm ε hε
  obtain ⟨m, hm⟩ := M.share j
  obtain ⟨y, hy, β', T', hF', hN⟩ := mark_sd h2 hS M.geo M.fit.1 M.W M.full M.eL M.eR M.sc M.chd M.cont M.congr M.ray M.meet hRg hRd (hU.sub j) M.field M.fork M.half M.pcs
    (fun e => lnc_of hw hn hU e (M.tr e) (M.pre e) (M.cod e) (M.loc e) (M.moves hU e) j) hm
  refine ⟨y, hU.sub j hy, hj hy, closure (U j), hj, β', T', fun e => ?_, fun e => ?_, hN⟩
  · obtain ⟨κ, h0, h1, h3⟩ := flow_uniq (M.pers e) (lateGo hK hRg) hp (hF e) (hF' e)
    rw [(fol_img h3 h0 ⟨(hF e).pos.le, le_rfl⟩).1, h1]
  · obtain ⟨κ, h0, h1, h3⟩ := flow_uniq (M.pers e) (lateGo hK hRg) hp (hF e) (hF' e)
    have m0 : (0 : ℝ) ∈ Icc 0 (T e) := ⟨le_rfl, (hF e).pos.le⟩
    have m1 : T e ∈ Icc 0 (T e) := ⟨(hF e).pos.le, le_rfl⟩
    refine ⟨κ, h3.mono, fun t ht => ⟨?_, ?_⟩, fun t ht => (h3.pos t ht).symm⟩
    · have := h3.mono m0 (Ioo_subset_Icc_self ht) ht.1
      rwa [h0] at this
    · have := h3.mono (Ioo_subset_Icc_self ht) m1 ht.2
      rwa [h1] at this

end Gds

/-- `HostStepS` for a carrier with the properties `Rigid` and `Reads`. -/
def HostStepRS : Prop := ∀ (K : ℝ) (G : HGraph), Inp K G → ∀ S : Set Sample, Carrier (dual K) S → Rigid (dual K) S →
  (∀ p ∈ S, Reads (dual K) p.1 p.2.2) → ∀ {ι : Type} [Countable ι] (q : ℕ → ℂ) (w : ι → Window × Window), denseList hWin q → Basis (points hWin) w →
    ∀ n, ∀ᵐ h ∂UU K, HostGoodS K G S q w (q n) h

/-- **The flow paths of a label bound its past, which is on the correct side of each.** -/
theorem hostStepRS (h4 : Open34_4) : HostStepRS := by
  intro K G hI S hS hRg hRd ι _ q w hq hw n
  obtain ⟨qq, hd, hr⟩ := N32_3Fin.exists_list 0
  obtain ⟨F, L, R, E⟩ := N48_2Fin.exists_env hI.narrow h4 hI.fill hd (hr ▸ N32_3Fin.dy_sub 0)
  obtain ⟨b, i, h0⟩ := exists_pos E.base
  have hx : q n ∈ H := hq.1 ⟨n, rfl⟩
  obtain ⟨D, hD, hDx, hU⟩ := shr_disks hx
  refine of_rw (E.base b) i h0 ?_
  filter_upwards [gds_ae E hI hr hS hq hw hx hD hDx b i] with h ⟨T, M⟩
  exact M.good_s hI.narrow E.wide (E.base b).sites hRg hRd hw rfl hx hU rfl

end IGBlueprint.Lib.N53_1Fin

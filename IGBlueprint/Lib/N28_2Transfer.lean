import IGBlueprint.Lib.N28_2Helper
import IGBlueprint.Lib.N28_2BridgeDefs
import IGBlueprint.Lib.N28_2RideCorr
import IGBlueprint.Lib.N27_3_Extend
import IGBlueprint.Lib.N27_5Germ
import IGBlueprint.Lib.N27_5Realize
import IGBlueprint.Lib.N27_5_RestrictSheet

/-! An ordinary helper across a part of the true line makes that part seen (node 28.2). -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N28_2

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1 IGBlueprint.Lib.N27_5

local notation "I" => unitInterval

/-! ### Parts of a passage piece -/

theorem part_Phi {F : ℝ → Sph} (hF : ContinuousOn F I)
    (hL : 0 < Curve.clock (IGBlueprint.Lib.N5_2.rawOf F) 1) (α β : I) (hαβ : (α : ℝ) ≤ β)
    (hlt : (IGBlueprint.Lib.N4_3Rep.Phi (IGBlueprint.Lib.N5_2.rawOf F) α : ℝ) <
      IGBlueprint.Lib.N4_3Rep.Phi (IGBlueprint.Lib.N5_2.rawOf F) β) :
    (Curve.ofFun F).part (IGBlueprint.Lib.N4_3Rep.Phi (IGBlueprint.Lib.N5_2.rawOf F) α)
        (IGBlueprint.Lib.N4_3Rep.Phi (IGBlueprint.Lib.N5_2.rawOf F) β) =
      Curve.ofFun (fun x => F (α + (β - α) * x)) := by
  set p := IGBlueprint.Lib.N5_2.rawOf F with hp
  set ρ0 : ℝ := (IGBlueprint.Lib.N4_3Rep.Phi p α : ℝ) with hρ0
  set ρ1 : ℝ := (IGBlueprint.Lib.N4_3Rep.Phi p β : ℝ) with hρ1
  let w : ℝ → I := fun x => projIcc 0 1 zero_le_one ((α : ℝ) + (β - α) * x)
  have hw : ∀ x ∈ I, ((w x : I) : ℝ) = α + (β - α) * x := fun x hx => by
    show ((projIcc (0 : ℝ) 1 zero_le_one _ : I) : ℝ) = _
    rw [projIcc_of_mem]
    have h1 := mul_nonneg (sub_nonneg.2 hαβ) hx.1
    have h2 := mul_le_mul_of_nonneg_left hx.2 (sub_nonneg.2 hαβ)
    exact ⟨by linarith [α.2.1], by linarith [β.2.2]⟩
  have hd : 0 < ρ1 - ρ0 := sub_pos.2 hlt
  let φ : ℝ → ℝ := fun x => ((IGBlueprint.Lib.N4_3Rep.Phi p (w x) : ℝ) - ρ0) / (ρ1 - ρ0)
  have hwc : Continuous w := continuous_projIcc.comp
    (continuous_const.add (continuous_const.mul continuous_id))
  have hφc : Continuous φ := ((continuous_subtype_val.comp
    ((IGBlueprint.Lib.N4_3Rep.Phi_continuous p).comp hwc)).sub continuous_const).div_const _
  have hwm : Monotone w := fun x y hxy =>
    monotone_projIcc zero_le_one
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hxy (sub_nonneg.2 hαβ)))
  have hmono : MonotoneOn φ I := fun x _ y _ hxy => by
    have h : (IGBlueprint.Lib.N4_3Rep.Phi p (w x) : ℝ) ≤ IGBlueprint.Lib.N4_3Rep.Phi p (w y) :=
      IGBlueprint.Lib.N4_3Rep.Phi_mono p (hwm hxy)
    exact div_le_div_of_nonneg_right (sub_le_sub_right h _) hd.le
  have hw0 : w 0 = α := by
    show projIcc (0 : ℝ) 1 zero_le_one ((α : ℝ) + (β - α) * 0) = α
    rw [mul_zero, add_zero, projIcc_val]
  have hw1 : w 1 = β := by
    show projIcc (0 : ℝ) 1 zero_le_one ((α : ℝ) + (β - α) * 1) = β
    rw [mul_one, add_sub_cancel, projIcc_val]
  have h0 : φ 0 = 0 := by
    show ((IGBlueprint.Lib.N4_3Rep.Phi p (w 0) : ℝ) - ρ0) / (ρ1 - ρ0) = 0
    rw [hw0, ← hρ0, sub_self, zero_div]
  have h1 : φ 1 = 1 := by
    show ((IGBlueprint.Lib.N4_3Rep.Phi p (w 1) : ℝ) - ρ0) / (ρ1 - ρ0) = 1
    rw [hw1, ← hρ1, div_self hd.ne']
  have hmap : ∀ x ∈ I, φ x ∈ I := fun x hx =>
    ⟨h0 ▸ hmono ⟨le_rfl, zero_le_one⟩ hx hx.1, h1 ▸ hmono hx ⟨zero_le_one, le_rfl⟩ hx.2⟩
  have e1 : Curve.ofFun (fun x => F (α + (β - α) * x)) =
      Curve.ofFun ((fun y => (Curve.ofFun F).run (ρ0 + (ρ1 - ρ0) * y)) ∘ φ) := by
    refine IGBlueprint.Lib.N5_2.ofFun_congr fun x hx => ?_
    show F _ = (Curve.ofFun F).run (ρ0 + (ρ1 - ρ0) * φ x)
    have : ρ0 + (ρ1 - ρ0) * φ x = IGBlueprint.Lib.N4_3Rep.Phi p (w x) := by
      show ρ0 + (ρ1 - ρ0) * (((IGBlueprint.Lib.N4_3Rep.Phi p (w x) : ℝ) - ρ0) / (ρ1 - ρ0)) = _
      rw [mul_div_cancel₀ _ hd.ne']
      ring
    rw [this, IGBlueprint.Lib.N5_2.run_Phi hF hL, hw x hx]
  have hGc : ContinuousOn (fun y => (Curve.ofFun F).run (ρ0 + (ρ1 - ρ0) * y)) I :=
    ((IGBlueprint.Lib.N17_2Window.continuous_run _).comp (continuous_const.add
      (continuous_const.mul continuous_id))).continuousOn
  rw [e1, IGBlueprint.Lib.N5_2.ofFun_comp hGc hmap hφc.continuousOn hmono h0 h1]
  rfl

theorem piece_part (b : Passage) {l r c d : ℝ} (hlr : l < r)
    (hc : ContinuousOn b.pos (Icc l r)) (hi : InjOn b.pos (Icc l r)) (hlc : l ≤ c)
    (hcd : c < d) (hdr : d ≤ r) :
    ∃ u v : ℝ, 0 ≤ u ∧ u < v ∧ v ≤ 1 ∧ (b.piece l r).part u v = b.piece c d := by
  have hrl : 0 < r - l := sub_pos.2 hlr
  set F : ℝ → Sph := fun x => pt (b.pos (l + (r - l) * x)) with hFdef
  have hmem : ∀ x ∈ I, l + (r - l) * x ∈ Icc l r := fun x hx => by
    have h1 := mul_nonneg hrl.le hx.1
    have h2 := mul_le_mul_of_nonneg_left hx.2 hrl.le
    exact ⟨by linarith, by linarith⟩
  have hF : ContinuousOn F I := OnePoint.continuous_coe.comp_continuousOn
    (hc.comp (by fun_prop : ContinuousOn (fun x => l + (r - l) * x) I) hmem)
  have hFi : InjOn F I := fun x hx y hy h => by
    have := hi (hmem x hx) (hmem y hy) (OnePoint.coe_injective h)
    exact mul_left_cancel₀ hrl.ne' (add_left_cancel this)
  have hFi1 : InjOn F (Icc 0 1) := hFi
  have hL : 0 < Curve.clock (IGBlueprint.Lib.N5_2.rawOf F) 1 := by
    have := clock_pos hF (c := 1) hFi1 1 (by norm_num) (by norm_num)
    exact this
  have hmemI : ∀ e : ℝ, l ≤ e → e ≤ r → (e - l) / (r - l) ∈ I := fun e h1 h2 =>
    ⟨div_nonneg (sub_nonneg.2 h1) hrl.le, (div_le_one hrl).2 (by linarith)⟩
  set α : I := ⟨_, hmemI c hlc (hcd.le.trans hdr)⟩ with hα
  set β : I := ⟨_, hmemI d (hlc.trans hcd.le) hdr⟩ with hβ
  have hαβ : (α : ℝ) < β := div_lt_div_of_pos_right (by linarith) hrl
  have hlt : (IGBlueprint.Lib.N4_3Rep.Phi (IGBlueprint.Lib.N5_2.rawOf F) α : ℝ) <
      IGBlueprint.Lib.N4_3Rep.Phi (IGBlueprint.Lib.N5_2.rawOf F) β := by
    refine lt_of_le_of_ne
      (IGBlueprint.Lib.N4_3Rep.Phi_mono _ (show α ≤ β from hαβ.le)) fun he => ?_
    have h := IGBlueprint.Lib.N4_3Rep.eq_of_Phi_eq _ hL (Subtype.ext he)
    rw [rawOf_apply hF, rawOf_apply hF] at h
    exact hαβ.ne (hFi α.2 β.2 h)
  refine ⟨_, _, (IGBlueprint.Lib.N4_3Rep.Phi _ α).2.1, hlt,
    (IGBlueprint.Lib.N4_3Rep.Phi _ β).2.2, ?_⟩
  show (Curve.ofFun F).part _ _ = b.piece c d
  rw [part_Phi hF hL α β hαβ.le hlt]
  refine IGBlueprint.Lib.N5_2.ofFun_congr fun x _ => ?_
  show pt (b.pos (l + (r - l) * ((α : ℝ) + ((β : ℝ) - α) * x))) = pt (b.pos (c + (d - c) * x))
  have e : l + (r - l) * ((α : ℝ) + ((β : ℝ) - α) * x) = c + (d - c) * x := by
    show l + (r - l) * ((c - l) / (r - l) + ((d - l) / (r - l) - (c - l) / (r - l)) * x) = _
    have := hrl.ne'
    field_simp
    ring
  rw [e]

theorem piece_trace (b : Passage) {l r : ℝ} (hlr : l < r) (hc : ContinuousOn b.pos (Icc l r))
    {U : Window} (hm : MapsTo b.pos (Icc l r) (points U)) :
    (b.piece l r).trace ⊆ onSphere U := by
  have hrl : 0 < r - l := sub_pos.2 hlr
  have hmem : ∀ u : I, l + (r - l) * (u : ℝ) ∈ Icc l r := fun u => by
    have h1 := mul_nonneg hrl.le u.2.1
    have h2 := mul_le_mul_of_nonneg_left u.2.2 hrl.le
    exact ⟨by linarith, by linarith⟩
  have hq : Continuous fun u : I => pt (b.pos (l + (r - l) * (u : ℝ))) :=
    OnePoint.continuous_coe.comp (hc.comp_continuous (by fun_prop) hmem)
  set q : RawCurve := ⟨_, hq⟩ with hqdef
  have he : b.piece l r = Curve.ofRaw q := IGBlueprint.Lib.N1_2.ofFun_eq_ofRaw (fun _ => rfl)
  rw [he, IGBlueprint.Lib.N19_2.trace_ofRaw]
  rintro _ ⟨u, rfl⟩
  exact ⟨_, hm (hmem u), rfl⟩

/-! ### Rational disks -/

theorem exists_qball {U : Set ℂ} (hU : IsOpen U) {P : ℂ} (hP : P ∈ U) :
    ∃ Q : Window, QBall Q ∧ P ∈ points Q ∧ IsCompact (closure (points Q)) ∧
      closure (points Q) ⊆ U := by
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.1 hU P hP
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show δ / 8 < δ / 4 by linarith)
  have hr0 : (0 : ℝ) < r := lt_trans (by positivity) hr1
  obtain ⟨u, hu1, hu2⟩ := exists_rat_btwn (show P.re - (r : ℝ) / 2 < P.re by linarith)
  obtain ⟨v, hv1, hv2⟩ := exists_rat_btwn (show P.im - (r : ℝ) / 2 < P.im by linarith)
  set c : ℂ := ⟨u, v⟩ with hc
  have hdist : dist P c < r := by
    rw [dist_eq_norm]
    refine lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _) ?_
    have h1 : |(P - c).re| < r / 2 := by
      show |P.re - (u : ℝ)| < r / 2
      rw [abs_lt]; constructor <;> linarith
    have h2 : |(P - c).im| < r / 2 := by
      show |P.im - (v : ℝ)| < r / 2
      rw [abs_lt]; constructor <;> linarith
    linarith
  have hQ : points (win (ball c (r : ℝ))) = ball c (r : ℝ) := isOpen_ball.interior_eq
  have hcl : closure (points (win (ball c (r : ℝ)))) = closedBall c (r : ℝ) := by
    rw [hQ, closure_ball c hr0.ne']
  refine ⟨win (ball c (r : ℝ)), ⟨u, v, r, by exact_mod_cast hr0, hQ⟩, ?_, ?_, ?_⟩
  · rw [hQ]; exact hdist
  · rw [hcl]; exact isCompact_closedBall _ _
  · rw [hcl]
    intro x hx
    refine hsub (mem_ball.2 ?_)
    have h1 := dist_triangle x c P
    rw [dist_comm c P] at h1
    have h2 := mem_closedBall.1 hx
    linarith

theorem listed_of_qball {D : Window} (h : QBall D) : Listed D := by
  obtain ⟨u, v, r, hr, hD⟩ := h
  refine ⟨u, v, r, hr, ?_⟩
  rw [hD, Complex.mk_eq_add_mul_I]
  norm_cast

/-! ### Transfer -/

/-- The part of the observation at one turn which belongs to the time `s`. -/
def SeenTurn (R : N27_5.Test) (p : Seed) (h : Fld ⊤) (γ : Ray) (s : ℝ) (j : ℤ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (D : Window) (l : Sheet), Listed D ∧ insideCompactly D ⊤ ∧
    Ray.atPoint ⊤ 0 γ s ∈ points D ∧ points D ⊆ Metric.ball (Ray.atPoint ⊤ 0 γ s) ε ∧
    l.z = 0 ∧ l.«over» D ∧ l.marked ⊤ γ s j ∧
    N27_5.Visible R (l.field D p h) (Passage.fromRay ⊤ 0 γ p 0 j) s

theorem across_seen {p : Seed} (hk : flowing p.q) {R : N27_5.Test} {x : PlanePair p}
    (hx : PlaneReg p x) (i j : ℤ) {t T : ℝ} (ha : Across p x i j t T (helperTest R p.q)) :
    ∀ s0 ∈ Icc t T, SeenTurn R p x.2.rep (x.1.addIndex i).sequence s0 j := by
  intro s0 hs0 ε hε
  obtain ⟨V, O, l, z, hV, hOV, -, hlz, hlO, hzO, y, hyB, hfield, r, s, v, w, hrt, hTs, -,
    hmaps, hmarked, hfresh, hagree⟩ := ha
  have hz : z ∈ points V := hOV.2 (subset_closure hzO)
  obtain ⟨hrec, htrim⟩ := hyB hV hz
  set β : ℝ := j * p.r / p.σ with hβ
  set b := Passage.ray V z y.1 p.q β with hb
  set a := strand p x i j with haa
  set Z := helperField V z y with hZ
  have haI : a.I = univ := (hx.strand i j).1
  have hapos : a.pos = x.1.η := (hx.strand i j).2.1
  have haloc : ∀ q, a.localArc q := (hx.strand i j).2.2
  have hac : Continuous a.pos := hapos ▸ hx.cont
  obtain ⟨hvw, hbI, hbf⟩ := hfresh
  have hbloc : ∀ q ∈ Icc v w, b.localArc q := fun q hq => (hbf q hq).1
  have hbc : ContinuousOn b.pos (Icc v w) := by
    intro q hq
    obtain ⟨d, hd, -, hc, -⟩ := hbloc q hq
    exact (hc.continuousAt
      (Icc_mem_nhds (by linarith) (by linarith))).continuousWithinAt
  have hbi : InjOn b.pos (Icc v w) := fun m hm n hn h =>
    fresh_inj (hbf m hm) (hbf n hn) h
  have hrs : r < s := by
    have h1 : (r : ℝ) < t := hrt
    linarith [hs0.1, hs0.2]
  obtain ⟨ψ, hψ⟩ := N27_3.corr_of_piece_eq (a := b) (b := a) hvw hrs hbc hbi hac.continuousOn
    (fun q _ => haloc q) hagree.1.symm
  have hs0' : s0 ∈ Ioo r s := ⟨lt_of_lt_of_le hrt hs0.1, lt_of_le_of_lt hs0.2 hTs⟩
  obtain ⟨v0, hv0, hψv0⟩ := hψ.onto (Ioo_subset_Icc_self hs0')
  have hv0' : v0 ∈ Ioo v w := by
    constructor
    · refine lt_of_le_of_ne hv0.1 fun h => ?_
      rw [← h, hψ.left] at hψv0
      exact hs0'.1.ne hψv0
    · refine lt_of_le_of_ne hv0.2 fun h => ?_
      rw [h, hψ.right] at hψv0
      exact hs0'.2.ne' hψv0
  set P := a.pos s0 with hP
  have hPb : b.pos v0 = P := by rw [hψ.pos v0 hv0, hψv0]
  have hPz : P ≠ z := by
    rw [← hPb]
    show Complex.exp (deck 0 (Ray.logPath (around V z) y.1 v0)) + z ≠ z
    intro h
    exact absurd h (by simp [Complex.exp_ne_zero])
  have hPO : P ∈ points O := hmaps (Ioo_subset_Icc_self hs0')
  obtain ⟨D, hD, hPD, hDc, hDcl⟩ := exists_qball (O.isOpen.inter (isOpen_ball (x := P) (ε := ε)))
    ⟨hPO, mem_ball_self hε⟩
  obtain ⟨A, hA, hPA, hAc, hAcl⟩ := exists_qball (D.isOpen.sdiff (isClosed_singleton (x := z)))
    (show P ∈ points D \ {z} from ⟨hPD, hPz⟩)
  have hDO : D ≤ O := fun q hq => (hDcl (subset_closure hq)).1
  have hOV' : O ≤ V := fun q hq => hOV.2 (subset_closure hq)
  have hDV : insideCompactly D V := ⟨hDc, fun q hq => hOV' (hDcl hq).1⟩
  have hAD : insideCompactly A D := ⟨hAc, fun q hq => (hAcl hq).1⟩
  have hAV : closure (points A) ⊆ points V := fun q hq =>
    hDV.2 (subset_closure (hAcl hq).1)
  have hzA : z ∉ closure (points A) := fun h => (hAcl h).2 rfl
  obtain ⟨r1, t1, hr1, ht1, -, hbc1, hm1, hi1, hhit⟩ := hrec A hA hAV hzA v0
    (hbf v0 (Ioo_subset_Icc_self hv0')) (by rw [hPb]; exact hPA)
  have h11 : (r1 : ℝ) < t1 := hr1.trans ht1
  set α := max v (r1 : ℝ) with hα
  set γ' := min w (t1 : ℝ) with hγ
  have hα0 : α < v0 := max_lt hv0'.1 hr1
  have hγ0 : v0 < γ' := lt_min hv0'.2 ht1
  have hαm : α ∈ Icc v w := ⟨le_max_left _ _, (hα0.trans hv0'.2).le⟩
  have hγm : γ' ∈ Icc v w := ⟨(hv0'.1.trans hγ0).le, min_le_left _ _⟩
  have h1 : ψ α < s0 := hψv0 ▸ hψ.mono hαm hv0 hα0
  have h2 : s0 < ψ γ' := hψv0 ▸ hψ.mono hv0 hγm hγ0
  obtain ⟨r0, hr0a, hr0b⟩ := exists_rat_btwn h1
  obtain ⟨t0, ht0a, ht0b⟩ := exists_rat_btwn h2
  have hmapsψ := hψ.maps hvw.le
  have hr0m : (r0 : ℝ) ∈ Icc r s :=
    ⟨(hmapsψ hαm).1.trans hr0a.le, (hr0b.trans hs0'.2).le⟩
  have ht0m : (t0 : ℝ) ∈ Icc r s :=
    ⟨(hs0'.1.trans ht0a).le, ht0b.le.trans (hmapsψ hγm).2⟩
  obtain ⟨v', hv', hψv'⟩ := hψ.onto hr0m
  obtain ⟨w', hw', hψw'⟩ := hψ.onto ht0m
  have hαv' : α < v' := (hψ.mono.lt_iff_lt hαm hv').1 (hψv' ▸ hr0a)
  have hv'0 : v' < v0 := (hψ.mono.lt_iff_lt hv' hv0).1 (by rw [hψv', hψv0]; exact hr0b)
  have h0w' : v0 < w' := (hψ.mono.lt_iff_lt hv0 hw').1 (by rw [hψw', hψv0]; exact ht0a)
  have hw'γ : w' < γ' := (hψ.mono.lt_iff_lt hw' hγm).1 (hψw' ▸ ht0b)
  have hv'w' : v' < w' := hv'0.trans h0w'
  have hr0t0 : (r0 : ℝ) < t0 := hr0b.trans ht0a
  have hsub : Icc v' w' ⊆ Icc v w := Icc_subset_Icc hv'.1 hw'.2
  have hsub1 : Icc v' w' ⊆ Icc (r1 : ℝ) t1 :=
    Icc_subset_Icc ((le_max_right _ _).trans hαv'.le) (hw'γ.le.trans (min_le_right _ _))
  -- every time of the chosen interval is read on the helper
  have hback : ∀ q ∈ Icc (r0 : ℝ) t0, ∃ q' ∈ Icc v' w', ψ q' = q := by
    intro q hq
    obtain ⟨q', hq', he⟩ := hψ.onto
      (show q ∈ Icc r s from ⟨hr0m.1.trans hq.1, hq.2.trans ht0m.2⟩)
    refine ⟨q', ⟨?_, ?_⟩, he⟩
    · exact (hψ.mono.le_iff_le hv' hq').1 (by rw [hψv', he]; exact hq.1)
    · exact (hψ.mono.le_iff_le hq' hw').1 (by rw [hψw', he]; exact hq.2)
  have hmapsA : MapsTo a.pos (Icc (r0 : ℝ) t0) (points A) := by
    intro q hq
    obtain ⟨q', hq', he⟩ := hback q hq
    rw [← he, ← hψ.pos q' (hsub hq')]
    exact hm1 (hsub1 hq')
  have hinj : InjOn a.pos (Icc (r0 : ℝ) t0) := by
    intro q1 hq1 q2 hq2 h
    obtain ⟨a1, ha1, e1⟩ := hback q1 hq1
    obtain ⟨a2, ha2, e2⟩ := hback q2 hq2
    rw [← e1, ← e2, ← hψ.pos a1 (hsub ha1), ← hψ.pos a2 (hsub ha2)] at h
    rw [← e1, ← e2, hbi (hsub ha1) (hsub ha2) h]
  have hpiece : b.piece v' w' = a.piece r0 t0 := by
    have hc : N27_3.Corr b a v' w' r0 t0 ψ :=
      { mono := hψ.mono.mono hsub
        cont := hψ.cont.mono hsub
        left := hψv'
        right := hψw'
        onto := fun q hq => by
          obtain ⟨q', hq', he⟩ := hback q hq
          exact ⟨q', hq', he⟩
        pos := fun q hq => hψ.pos q (hsub hq) }
    exact N27_3.piece_eq_of_corr hv'w' hr0t0 hc (hbc.mono hsub) hac.continuousOn
  have hsimple := piece_simple b h11 hbc1 hi1
  obtain ⟨u0, u1, hu0, hu01, hu1, hpart⟩ := piece_part b h11 hbc1 hi1
    (hsub1 (left_mem_Icc.2 hv'w'.le)).1 hv'w' (hsub1 (right_mem_Icc.2 hv'w'.le)).2
  have hhitD := htrim A D hA hD hDV hAD (b.piece r1 t1) hsimple.1 hsimple.2
    (piece_trace b h11 hbc1 hm1) hhit u0 u1 hu0 hu01 hu1
  rw [hpart, hpiece] at hhitD
  -- the fields agree
  have hfieldD : shift (l.field D p x.2.rep) (-a.offset) = restrictField D Z := by
    set c : ℝ := β * chi p.q with hc
    have hcj : c = j * p.r := by
      have e : p.σ = chi p.q := rfl
      rw [hc, hβ, e, div_mul_cancel₀ _ (chi_pos' hk).ne']
    have hoff : -a.offset = c := by
      show -(-0 * p.σ - (j : ℝ) * p.r) = c
      rw [hcj]; ring
    have hOfield : l.field O p x.2.rep = restrictField O (shift Z (-c)) := by
      rw [← hfield, neg_mul, ← hc, show shift Z (-c) = moveField V (-z) (-c) y.2 from
        (helper_shifted c y).symm]
      refine (N21_2.restrictField_pullAdd (U := around V z) (V := V) (W := O) hOV'
        (differentiable_id.add_const (-z)).differentiableOn (add_left_injective (-z)).injOn
        helper_maps continuousOn_const y.2).symm
    have hDfield : l.field D p x.2.rep = restrictField D (l.field O p x.2.rep) :=
      (restrict_sheet l p hlO le_top hDO x.2.rep).symm
    rw [hDfield, hOfield, N21_2.restrictField_trans hDO hOV', restrictField_shift_le
      (hDO.trans hOV'), hoff, N21_2.shift_shift_window, neg_add_cancel,
      N21_2.shift_zero_window]
  refine ⟨D, l, listed_of_qball hD, ⟨hDc, subset_univ _⟩, ?_, ?_, hlz,
    ⟨hlO.1.mono hDO, fun q hq => hlO.2 q (hDO hq)⟩, ?_, r0, t0, hr0b, ht0a, ?_, ?_, hinj, ?_⟩
  · rw [hx.point, ← hapos]
    exact hPD
  · intro q hq
    rw [hx.point, ← hapos]
    exact (hDcl (subset_closure hq)).2
  · exact hmarked s0 (Ioo_subset_Icc_self hs0')
  · show Icc (r0 : ℝ) t0 ⊆ a.I
    rw [haI]
    exact subset_univ _
  · exact fun q hq => hAD.2 (subset_closure (hmapsA hq))
  · show 0 < volume {q ∈ points D | R D (shift (l.field D p x.2.rep) (-a.offset)) q
      (a.piece r0 t0)}
    rw [hfieldD]
    exact hhitD

theorem across_atPlane {p : Seed} (hk : flowing p.q) {R : N27_5.Test} {x : PlanePair p}
    (hx : PlaneReg p x) (i : ℤ) {t T : ℝ}
    (ha : ∀ j : ℤ, Across p x i j t T (helperTest R p.q)) :
    ∀ s ∈ Icc t T, AtPlane R p x i s := fun s hs j =>
  across_seen hk hx i j (ha j) s hs

end IGBlueprint.Lib.N28_2

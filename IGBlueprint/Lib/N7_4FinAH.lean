import IGBlueprint.Lib.N7_4FinAG
import IGBlueprint.S07

/-!
# Node 7.4: one pass, exposed before the first line

`up_swap`: two payoffs with the same means over the first line in the region beyond every possible first
arc have the same means over the first line and the first pass in its pocket.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N7_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_2Fin
open IGBlueprint.Lib.N7_3Fin (Cst Emb Side1 Trav smp WK near realPt_mem realPt_inj sign_ne sign_opp realPt_zero)
open IGBlueprint.Lib.N8_1Fin (bk ret imgB measurable_imgB)
open IGBlueprint.Lib.N17_2Chart (aff)

variable {k : ℝ} {s : Side} {q : Profile}

/-- Pair laws exist at every launch on the side `s`. -/
def HasPair (k : ℝ) (s : Side) : Prop := ∀ (w : Word) (e : ℝ), w.ready → N7_4Fin.can k w = w → 0 ≤ s.sign * e →
  (oword k s w e).ready → Low k s w e → ∃ J, PairLaw k s w e J

theorem act_ready (hk : ordinary k) (hq : q.valid) (he : q.endsOK) : (q.actual k).ready := by
  refine N42_1Fin.ready_iff.2 ⟨N9_1Fin.ordered_wordFor hq k id, fun d => ?_⟩
  unfold Profile.actual
  by_cases hd : q.required d
  · rw [N9_1Fin.cum_required hd (hq.1 d) k id le_rfl, N8_1Fin.val_zero (hq.1 d)]
    have := (he d hd).1
    show -2 < avoid k + (q.wall d).bottom
    linarith [N7_2Fin.avoid_gt hk.1]
  · rw [N9_1Fin.cum_free hd k id le_rfl]
    exact hq.2 fun h => hd (Or.inl h)

/-- Almost every restricted path is a middle path. -/
theorem ae_mid (hk : ordinary k) (hq : q.valid) (he : q.endsOK) : ∀ᵐ M ∂q.restricted k, q.isMiddle M := by
  obtain ⟨-, h1, -, -, h2⟩ := IGBlueprint.n7_2 k q hk hq
  obtain ⟨-, -, a, ha, h3⟩ := h2 he
  have h4 : ∀ᵐ M ∂q.weighted k, q.isMiddle M :=
    (withDensity_absolutelyContinuous _ _).ae_le (h1.mono fun c h => h.1)
  rw [h3] at h4
  exact (Measure.ae_smul_measure_iff ha.ne').1 h4

/-- The paths that avoid the opposite wall if this is required. -/
def Av (s : Side) (q : Profile) : Set Curve := {M | q.required s.opp → Disjoint M.trace s.opp.physicalRay}

theorem measurableSet_Av : MeasurableSet (Av s q) := by
  by_cases h : q.required s.opp
  · have : Av s q = {c : Curve | Disjoint c.trace s.opp.physicalRay} := by ext c; simp [Av, h]
    rw [this]; exact N7_2Fin.measurableSet_av _
  · have : Av s q = univ := by ext c; simp [Av, h]
    rw [this]; exact MeasurableSet.univ

theorem avoids_iff (hs : q.required s) {M : Curve} (hM : M.Simple) : q.avoids M ↔ M ∈ Gd s ∧ M ∈ Av s q := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, hM, h2 s hs⟩, fun h => h2 _ h⟩
  · rintro ⟨⟨h1, -, h2⟩, h3⟩
    refine ⟨h1, fun d hd => ?_⟩
    rcases (show d = s ∨ d = s.opp by cases d <;> cases s <;> simp [Side.opp]) with rfl | rfl
    · exact h2
    · exact h3 hd

theorem measurableSet_avoids : MeasurableSet {c : Curve | q.avoids c} := N7_2Fin.measurableSet_avS q.required

/-- **Means over the restricted law** as means over the good lines. -/
theorem lint_restricted (hk : ordinary k) (hq : q.valid) (he : q.endsOK) (hs : q.required s)
    (Φ : Curve → ℝ≥0∞) : ∫⁻ M, Φ M ∂q.restricted k =
      ∫⁻ M in Gd s, (Av s q).indicator Φ M ∂chordal k (q.actual k) := by
  have h1 := ae_mid hk hq he
  unfold Profile.restricted at h1 ⊢
  rw [ae_restrict_iff' measurableSet_avoids] at h1
  rw [← lintegral_indicator measurableSet_avoids, ← lintegral_indicator (measurableSet_gd s)]
  refine lintegral_congr_ae ?_
  filter_upwards [h1] with M hM
  by_cases h : q.avoids M
  · obtain ⟨h2, h3⟩ := (avoids_iff hs (hM h).2.1).1 h
    rw [indicator_of_mem (show M ∈ {c | q.avoids c} from h), indicator_of_mem h2, indicator_of_mem h3]
  · rw [indicator_of_notMem (show M ∉ {c | q.avoids c} from h)]
    by_cases h2 : M ∈ Gd s
    · rw [indicator_of_mem h2, indicator_of_notMem fun h3 => h ((avoids_iff hs h2.2.1).2 ⟨h2, h3⟩)]
    · rw [indicator_of_notMem h2]

variable {Z Z' : Type}

/-- The value depends on the payoff along its parameter only. -/
theorem VV_slice {F : Z × Curve → ℝ≥0∞} {F' : Z' × Curve → ℝ≥0∞} {z : Z} {z' : Z'}
    (h : ∀ c, F (z, c) = F' (z', c)) (n : ℕ) : ∀ x : Cst, VV k s F n (z, x) = VV k s F' n (z', x) := by
  induction n with
  | zero => intro x; rfl
  | succ n ih =>
    intro x
    show ∫⁻ h, pay k s F (VV k s F n) ((z, x), smp k (x.2.1, h)) ∂WK k x.2.1 =
      ∫⁻ h, pay k s F' (VV k s F' n) ((z', x), smp k (x.2.1, h)) ∂WK k x.2.1
    refine lintegral_congr fun u => ?_
    unfold pay
    split_ifs
    · exact h _
    · exact ih _

theorem VV_zero (n : ℕ) : ∀ p : Z × Cst, VV k s (fun _ => 0) n p = 0 := by
  induction n with
  | zero => intro p; rfl
  | succ n ih =>
    intro p
    show ∫⁻ h, pay k s (fun _ => 0) (VV k s (fun _ => 0) n) (p, smp k (p.2.2.1, h)) ∂WK k p.2.2.1 = 0
    refine (lintegral_congr fun u => ?_).trans lintegral_zero
    unfold pay
    split_ifs
    · rfl
    · exact ih _

theorem aff_zero_id : aff 1 0 = id := by
  rw [← N17_2Chart.dilation_eq]; exact funext N8_1Fin.dilation_one

/-- The start of the recursion. -/
theorem out_start {w : Word} (hw : w.ready) (hc : N7_4Fin.can k w = w) :
    Out k s w id (Curve.const (pt 0)) w 0 where
  emb := by have := Emb.aff one_pos 0; rwa [aff_zero_id] at this
  trv := by
    show Trav s (aff 1 0) _
    rw [aff_zero_id]; exact N7_3Fin.trav_id s
  zero := rfl
  le := by rw [mul_zero]
  rdy := hw
  can := hc
  low := ⟨∅, finite_empty, fun y _ h1 h2 => absurd (h1.trans h2) (by rw [mul_zero]; exact lt_irrefl _)⟩
  obs := by
    refine ⟨{0}, finite_singleton _, fun y hy => ⟨fun _ => rfl, fun h1 h2 => ?_⟩⟩
    exfalso
    rcases lt_or_gt_of_ne (mul_ne_zero (sign_ne s) hy) with h | h
    · exact h1 ⟨y, by show 0 < s.opp.sign * y; rw [sign_opp]; linarith, rfl⟩
    · refine h2 ?_
      have h3 : ∀ᶠ x in 𝓝 y, 0 < s.sign * x :=
        (continuous_const.mul continuous_id).continuousAt.eventually (lt_mem_nhds h)
      exact h3.mono fun x hx => ⟨x, hx, rfl⟩

/-- A chart that keeps the ray `d` keeps the curves that avoid it. -/
theorem disj_map {f : SphereMap} (hf : Emb f) {d : Side} (h : ∀ y : ℝ, f (realPt y) ∈ d.physicalRay ↔ y ∈ d.ray)
    {c : Curve} (hc : c.trace ⊆ closure half) :
    Disjoint (c.map f).trace d.physicalRay ↔ Disjoint c.trace d.physicalRay := by
  rw [(N7_3Fin.map_facts hc hf.cont).2.2]
  constructor
  · intro H
    refine disjoint_left.2 ?_
    rintro _ hp ⟨y, hy, rfl⟩
    exact disjoint_left.1 H ⟨_, hp, rfl⟩ ((h y).2 hy)
  · intro H
    refine disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩ hq
    rcases N7_3Fin.closed_cases (hc hp) with h1 | h1 | ⟨x, rfl⟩
    · obtain ⟨v, -, hv⟩ := real_mem hq
      exact N7_3Fin.realPt_not_half v (hv ▸ hf.up h1)
    · rw [h1, hf.inf] at hq
      obtain ⟨v, -, hv⟩ := hq
      exact OnePoint.coe_ne_infty _ hv
    · exact disjoint_left.1 H hp ⟨x, (h x).1 hq, rfl⟩

theorem dil_ray {δ : ℝ} (hδ : 0 < δ) (d : Side) (y : ℝ) : dilation δ (realPt y) ∈ d.physicalRay ↔ y ∈ d.ray := by
  have h : dilation δ (realPt y) = realPt (δ * y) := by
    rw [N17_2Chart.dilation_eq, N7_3Fin.aff_realPt, add_zero]
  rw [h]
  constructor
  · rintro ⟨v, hv, e⟩
    rw [realPt_inj e] at hv
    have h2 : 0 < δ * (d.sign * y) := by have : 0 < d.sign * (δ * y) := hv; linarith [mul_left_comm d.sign δ y]
    exact (mul_pos_iff_of_pos_left hδ).1 h2
  · intro hy
    refine ⟨δ * y, ?_, rfl⟩
    show 0 < d.sign * (δ * y)
    rw [mul_left_comm]
    exact mul_pos hδ hy

theorem sub_map {c : Curve} {f : SphereMap} (hc : c.trace ⊆ closure half) (hf : Emb f) :
    (c.map f).trace ⊆ closure half := by
  rw [(N7_3Fin.map_facts hc hf.cont).2.2]
  rintro _ ⟨p, hp, rfl⟩
  exact hf.maps (hc hp)

/-- Dilations keep the good lines. -/
theorem gd_dil {δ : ℝ} (hδ : 0 < δ) {c : Curve} (hc : Line c) : c.map (dilation δ) ∈ Gd s ↔ c ∈ Gd s := by
  have hE := emb_dil hδ
  obtain ⟨-, h2, -⟩ := N7_3Fin.map_facts hc.sub hE.cont
  refine and_congr ?_ (and_congr ?_ (disj_map hE (dil_ray hδ s) hc.sub))
  · rw [h2]
    constructor
    · intro h
      have h3 : dilation δ c.finish = dilation δ pole := h.trans hE.inf.symm
      exact hE.inj (hc.sub (N7_3Fin.finish_mem _)) N17_2Chart.pole_mem h3
    · intro h; rw [h]; exact hE.inf
  · have hE' := emb_dil (inv_pos.2 hδ)
    have hback : (c.map (dilation δ)).map (dilation δ⁻¹) = c := by
      refine (N17_2Chart.map_map isClosed_closure.isCompact isClosed_closure.isCompact hc.sub hE.cont
        hE.maps hE'.cont).trans ((N17_2Chart.map_congr hc.sub fun p _ => ?_).trans (map_ident c))
      have h := N8_1Fin.dil_cancel (inv_ne_zero hδ.ne') p
      rwa [inv_inv] at h
    refine ⟨fun h => ?_, fun h => N7_3Fin.simple_map h hc.sub hE.cont hE.inj⟩
    have h1 := N7_3Fin.simple_map h (sub_map hc.sub hE) hE'.cont hE'.inj
    rwa [hback] at h1

/-- The payoff cut to the paths that avoid the opposite wall. -/
def cutF (s : Side) (q : Profile) (F : Curve × Curve → ℝ≥0∞) (p : Curve × Curve) : ℝ≥0∞ :=
  if p.1 ∈ Av s q then F p else 0

theorem measurable_cutF {F : Curve × Curve → ℝ≥0∞} (hF : Measurable F) : Measurable (cutF s q F) :=
  Measurable.ite (measurable_fst measurableSet_Av) hF measurable_const

/-- **The means at the end of the exposure.** -/
theorem term_form (hk : ordinary k) (hq : q.valid) (he : q.endsOK) (hs : q.required s) {F : Curve × Curve → ℝ≥0∞}
    (hF : Measurable F) {g : SphereMap} {A : Curve} {w : Word}
    (h : Fnl k s (N7_4Fin.can k (q.actual k)) g A w) :
    ∫⁻ m in Gd s, cutF s q F (m.map g, A) ∂chordal k w =
      ∫⁻ m, F (m.map (ret s A), A) ∂(thr s q A).restricted k := by
  obtain ⟨T, δ, hδ, hG, hlaw⟩ := thr_facts hk hq he hs h
  have hE := emb_dil hδ
  have hR : Emb (ret s A) := T.side.emb
  have hψ : Measurable fun m : Curve => cutF s q F (imgB (bk g, m), A) :=
    (measurable_cutF hF).comp ((measurable_imgB.comp (measurable_const.prodMk measurable_id)).prodMk measurable_const)
  have hD : Measurable fun c : Curve => c.map (dilation δ) := by
    rw [N17_2Chart.dilation_eq]
    exact N61_1.measurable_cmap (N17_2Chart.continuous_aff hδ 0)
  have hr := act_ready hk T.valid T.ends
  have h1 : ∫⁻ m in Gd s, cutF s q F (m.map g, A) ∂chordal k w =
      ∫⁻ m in Gd s, cutF s q F (imgB (bk g, m), A) ∂chordal k w := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_good_line hk h.rdy] with m hm
    rw [imgB_bk h.emb.cont hm.1.sub]
  rw [h1, lint_restricted hk T.valid T.ends hs, hlaw, ← lintegral_indicator (measurableSet_gd s),
    lintegral_map (hψ.indicator (measurableSet_gd s)) hD, ← lintegral_indicator (measurableSet_gd s)]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_line' hk hr] with m hm
  by_cases h2 : m ∈ Gd s
  · rw [indicator_of_mem h2, indicator_of_mem ((gd_dil hδ hm).2 h2)]
    have h3 : imgB (bk g, m.map (dilation δ)) = m.map (ret s A) := by
      rw [imgB_bk h.emb.cont (sub_map hm.sub hE), N17_2Chart.map_map isClosed_closure.isCompact
        isClosed_closure.isCompact hm.sub hE.cont hE.maps h.emb.cont]
      exact N17_2Chart.map_congr hm.sub hG.symm
    have h4 : m.map (ret s A) ∈ Av s q ↔ m ∈ Av s (thr s q A) := by
      refine forall_congr' fun _ => disj_map hR (fun y => ⟨T.side.of_opp, T.side.to_opp⟩) hm.sub
    unfold cutF
    rw [h3]
    by_cases h5 : m ∈ Av s (thr s q A)
    · rw [indicator_of_mem h5, ite_eq_left (h4.2 h5)]
    · rw [indicator_of_notMem h5, ite_eq_right fun h => h5 (h4.1 h)]
  · rw [indicator_of_notMem h2, indicator_of_notMem fun h => h2 ((gd_dil hδ hm).1 h)]

/-- **One pass, exposed before the first line.** -/
theorem up_swap (hk : ordinary k) (hPL : HasPair k s) (hq : q.valid) (he : q.endsOK) (hs : q.required s)
    (hz : ∀ i, (q.wall s).diff i ≠ 0) {F F' : Curve × Curve → ℝ≥0∞} (hF : Measurable F) (hF' : Measurable F')
    (hT : ∀ A, Thr k s q A → ∫⁻ m, F (m.map (ret s A), A) ∂(thr s q A).restricted k =
      ∫⁻ m, F' (m.map (ret s A), A) ∂(thr s q A).restricted k) (n : ℕ) :
    ∫⁻ M, VV k s F n (M, uini k s (q.wall s) M) ∂q.restricted k =
      ∫⁻ M, VV k s F' n (M, uini k s (q.wall s) M) ∂q.restricted k := by
  have hr := act_ready hk hq he
  have hc := can_facts hk.1 hr.1
  have form : ∀ {F : Curve × Curve → ℝ≥0∞}, Measurable F →
      ∫⁻ M, VV k s F n (M, uini k s (q.wall s) M) ∂q.restricted k =
        ∫⁻ M in Gd s, VV k s (cutF s q F) n (M.map id, xin k s (Curve.const (pt 0)) id 0
          (N7_4Fin.can k (q.actual k)) M) ∂chordal k (N7_4Fin.can k (q.actual k)) := by
    intro F hF
    rw [lint_restricted hk hq he hs, hc.1]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_good_line hk hr] with M ⟨hM, hg⟩
    rw [map_ident]
    by_cases h : M ∈ Av s q
    · rw [indicator_of_mem h, ← xin_uini hk hq hs hz hM hg hF]
      exact VV_slice (fun c => (ite_eq_left h).symm) n _
    · rw [indicator_of_notMem h]
      exact ((VV_slice (fun c => ite_eq_right h) n _).trans (VV_zero (Z := Curve) n (M, _))).symm
  rw [form hF, form hF']
  refine rec_eq hk hPL (measurable_cutF hF) (measurable_cutF hF') (fun g A w h => ?_) n _ _ _ _
    (out_start (hc.2.1.2 hr) hc.2.2.2)
  rw [term_form hk hq he hs hF h, term_form hk hq he hs hF' h]
  exact hT A (thr_facts hk hq he hs h).1

end IGBlueprint.Lib.N7_4Fin

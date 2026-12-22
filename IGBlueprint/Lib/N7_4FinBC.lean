import IGBlueprint.Lib.N7_4FinBB
import IGBlueprint.Lib.N8_2FinCutL
import IGBlueprint.Lib.N42_1FinStep
import IGBlueprint.Lib.N7_4FinAI
import IGBlueprint.Lib.N10_7FinRay

/-!
# Node 7.4: the pocket of a line, seen from a later time

`join_meet`: two pieces of a simple curve meet only at the joint. `cut_eta`: the trace of a stage after the
time `T`, read in the chart. `pk_cut`: the chart of the pocket of a line is the chart at the time `T` after the
chart of the pocket of the rest of the line, up to a dilation.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N7_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N17_2Chart (aff)
open IGBlueprint.Lib.N7_3Fin (Side1 Emb sign_opp realPt_mem)

variable {s : Side} {v : Word} {a d : Stage} {T : ℝ≥0}

/-- **Two pieces of a simple curve** meet only at the joint. -/
theorem join_meet {a b : Curve} (hab : a.finish = b.start) (hs : (a.join b).Simple) {p : Sph}
    (ha : p ∈ a.trace) (hb : p ∈ b.trace) : p = b.start := by
  obtain ⟨t, ht, rfl⟩ := ha
  obtain ⟨t', ht', e⟩ := hb
  have h1 : Curve.ofRaw (WindSwap.pj hab) = a.join b := (WindSwap.join_eq hab).symm
  let u : unitInterval := ⟨t / 2, by linarith [ht.1], by linarith [ht.2]⟩
  let m : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let u' : unitInterval := ⟨(t' + 1) / 2, by linarith [ht'.1], by linarith [ht'.2]⟩
  have e1 : WindSwap.pj hab u = a.run t := by
    rw [N7_3Fin.pj_apply]
    have h : (u : ℝ) ≤ 1 / 2 := by show t / 2 ≤ 1 / 2; linarith [ht.2]
    rw [ite_eq_left h]
    congr 1
    show 2 * (t / 2) = t
    ring
  have e2 : WindSwap.pj hab m = b.start := by
    rw [N7_3Fin.pj_apply, ite_eq_left (le_refl (1 / 2 : ℝ)), ← hab]
    congr 1
    show (2 : ℝ) * (1 / 2) = 1
    norm_num
  have e3 : WindSwap.pj hab u' = b.run t' := by
    rcases ht'.1.eq_or_lt with h0 | h0
    · have h3 : u' = m := Subtype.ext (by show (t' + 1) / 2 = 1 / 2; rw [← h0]; norm_num)
      rw [h3, e2, ← h0]; rfl
    · rw [N7_3Fin.pj_apply]
      have h : ¬ (u' : ℝ) ≤ 1 / 2 := by show ¬ (t' + 1) / 2 ≤ 1 / 2; linarith
      rw [ite_eq_right h]
      congr 1
      show 2 * ((t' + 1) / 2) - 1 = t'
      ring
  have h2 := N24_5Ray.eq_on_of_eq hs h1 (a := u) (b := u') (by rw [e1, e3, e]) (x := m)
    (by show t / 2 ≤ 1 / 2; linarith [ht.2]) (by show (1 : ℝ) / 2 ≤ (t' + 1) / 2; linarith [ht'.1])
  rw [← e2, h2, e1]

/-- The trace after the time `T`, read in the chart. -/
theorem cut_eta (ha : N8_2Fin.Pre a) (hl : a.life = ⊤) (hT : 0 < T) (hc : N8_2Fin.Cuts a T d) (u : ℝ≥0) :
    pt (a.η (T + u)) = a.zipChart T (pt (d.η u)) := by
  obtain ⟨c, hcG, hcW, hcη⟩ := ha.exists_full
  obtain ⟨b, hb, hbW, hbη⟩ := N8_2Fin.exists_rest hcG hT
  have hinj : ∀ x y : ℝ≥0, b.η x = b.η y → x = y := fun x y h => by
    have h1 := hbη x
    rw [h, ← hbη y, hcη _ (by rw [hl]; exact le_top), hcη _ (by rw [hl]; exact le_top)] at h1
    exact add_left_cancel (ha.inj (by rw [mem_ofPred_eq, hl]; exact ENNReal.coe_lt_top)
      (by rw [mem_ofPred_eq, hl]; exact ENNReal.coe_lt_top) (LiftedFuture.pt_injective h1))
  have hbP : N8_2Fin.Pre b := ⟨hb.1, fun x _ y _ h => hinj x y h, hb.2.2.1.1, hb.2.2.2,
    fun t ht => absurd ht (by rw [hb.2.1]; exact not_le.2 ENNReal.coe_lt_top)⟩
  have hdl : d.life = ⊤ := by rw [hc.life, hl]; exact ENNReal.top_sub_coe
  have h1 := N8_2Fin.eta_congr hc.pre hbP (t := u) (by rw [hdl]; exact ENNReal.coe_lt_top)
    (by rw [hb.2.1]; exact ENNReal.coe_lt_top) (fun r _ => by rw [hc.drv, hbW, hcW]) le_rfl
  rw [h1, ← hcη _ (by rw [hl]; exact le_top), hbη, N8_2Fin.zip_W hcW]

/-- The chart at a time before the end. -/
theorem zip_pre (hr : N42_1Fin.Reg v a) (hW : Continuous a.W) (hT : 0 < T) (ht : (T : ℝ≥0∞) < a.life) :
    N7_3Fin.Pre (a.zipChart T) := by
  obtain ⟨h1, -, h2, -⟩ := N10_7Fin.zp_stage (a := a) ⟨hr.gen, hW, hr.zero⟩ hT ht
  exact ⟨h1.cont, h1.injh, h2, h1.up, h1.diff⟩

theorem aff_aff (a b a' b' : ℝ) (p : Sph) : aff a b (aff a' b' p) = aff (a * a') (a * b' + b) p := by
  induction p using OnePoint.rec with
  | infty => rfl
  | coe z =>
    show pt ((a : ℂ) * ((a' : ℂ) * z + b') + b) = pt (((a * a' : ℝ) : ℂ) * z + ((a * b' + b : ℝ) : ℂ))
    congr 1
    push_cast
    ring

theorem pre_comp {f g : SphereMap} (hf : N7_3Fin.Pre f) (hg : Emb g) : N7_3Fin.Pre (f ∘ g) where
  cont := hf.cont.comp hg.cont hg.maps
  inj := hf.inj.comp (hg.inj.mono subset_closure) hg.up
  inf := by rw [Function.comp_apply, hg.inf, hf.inf]
  up := hf.up.comp hg.up
  diff := by
    refine (hf.diff.comp hg.diff hg.mapsH).congr fun z hz => ?_
    show value (f (g (pt z))) = value (f (pt (localCoord g z)))
    rw [hg.pt_eq hz]

/-- The rest of a line that ends at the pole and misses a ray is such a line. -/
theorem rest_gd (hr : N42_1Fin.Reg v a) (hp : N8_2Fin.Pre a) (hT : 0 < T)
    (hc : N8_2Fin.Cuts a T d) (hl : a.life = ⊤) (hg : a.path ∈ Gd s) (hd : Line d.path) :
    d.path ∈ Gd s := by
  have hG := hr.geo hT (by rw [hl]; exact le_top)
  have hdl : d.life = ⊤ := by rw [hc.life, hl]; exact ENNReal.top_sub_coe
  have hfin : d.path.finish = pole := StrongMarkov.path_finish' hc.pre.gen hdl
  obtain ⟨m1, m2, m3⟩ := N7_3Fin.map_facts hd.sub hc.cont
  have hj : (a.segment T).finish = (d.path.map (a.zipChart T)).start := by
    rw [m1, hc.tip, show d.path.start = pt 0 from hd.zero]
  have hA : a.path.trace = (a.segment T).trace ∪ a.zipChart T '' d.path.trace := by
    rw [hc.path, N7_3Fin.trace_join hj, m3]
  refine ⟨hfin, ?_, ?_⟩
  · have h1 : d.path.run 1 = pole := hfin
    intro x hx y hy h
    rcases hx.2.eq_or_lt with rfl | hx'
    · rcases hy.2.eq_or_lt with rfl | hy'
      · rfl
      · exact absurd (h.symm.trans h1) (hd.alive y ⟨hy.1, hy'⟩)
    · rcases hy.2.eq_or_lt with rfl | hy'
      · exact absurd (h.trans h1) (hd.alive x ⟨hx.1, hx'⟩)
      · exact hd.inj ⟨hx.1, hx'⟩ ⟨hy.1, hy'⟩ h
  · refine disjoint_left.2 ?_
    rintro _ hx ⟨x, hxs, rfl⟩
    rcases hG.bd s x hxs with h | ⟨y, hy, h⟩
    · rcases N42_1Fin.path_pt hc.pre.gen hdl hx with h2 | ⟨u, hu⟩
      · exact N42_1Fin.realPt_ne_pole x h2
      · rw [hu, ← cut_eta hp hl hT hc u] at h
        obtain ⟨t, ht, e⟩ := (N10_7Fin.mem_seg hr.gen).1 h
        have h3 := hr.inj (by rw [mem_ofPred_eq, hl]; exact le_top) (by rw [mem_ofPred_eq, hl]; exact le_top)
          (LiftedFuture.pt_injective e)
        have h4 : u = 0 := by
          have : T + u ≤ T + 0 := by rw [← h3, add_zero]; exact ht
          exact le_antisymm (le_of_add_le_add_left this) bot_le
        rw [h4, hc.pre.gen.1.1, ← N7_3Fin.realPt_zero] at hu
        have h5 := N7_3Fin.realPt_inj hu
        rw [h5] at hxs
        have h6 : 0 < s.sign * 0 := hxs
        rw [mul_zero] at h6
        exact lt_irrefl _ h6
    · exact disjoint_left.1 hg.2.2 (by rw [hA]; exact Or.inr ⟨_, hx, h⟩) ⟨y, hy, rfl⟩

/-- **The pocket of a line, seen from the time `T`.** -/
theorem pk_cut (hr : N42_1Fin.Reg v a) (hW : N8_2Fin.Pre a) (hT : 0 < T)
    (hc : N8_2Fin.Cuts a T d) (hl : a.life = ⊤) (ha : Line a.path) (hg : a.path ∈ Gd s) (hd : Line d.path) :
    d.path ∈ Gd s ∧ ∀ x x' : ℝ,
      a.zipChart T ((pk s d.path).chart (realPt x)) = (pk s a.path).chart (realPt x') →
      ∃ δ : ℝ, 0 < δ ∧ EqOn (a.zipChart T ∘ (pk s d.path).chart ∘ aff 1 x)
        ((pk s a.path).chart ∘ aff 1 x' ∘ dilation δ) (closure half) := by
  have hdg := rest_gd hr hW hT hc hl hg hd
  refine ⟨hdg, fun x x' hx => ?_⟩
  have hoo := opp_opp s
  have hlt : (T : ℝ≥0∞) < a.life := by rw [hl]; exact ENNReal.coe_lt_top
  have hG := hr.geo hT hlt.le
  have hP := zip_pre hr hW.cont hT hlt
  have h1 := side1_pk hd hdg
  have h2 := side1_pk ha hg
  have hF : N7_3Fin.Pre (a.zipChart T ∘ (pk s d.path).chart) := pre_comp hP h1.emb
  obtain ⟨m1, m2, m3⟩ := N7_3Fin.map_facts hd.sub hc.cont
  have hj : (a.segment T).finish = (d.path.map (a.zipChart T)).start := by
    rw [m1, hc.tip, show d.path.start = pt 0 from hd.zero]
  have hA : a.path.trace = (a.segment T).trace ∪ a.zipChart T '' d.path.trace := by
    rw [hc.path, N7_3Fin.trace_join hj, m3]
  have hrange : (a.zipChart T ∘ (pk s d.path).chart) '' half = (pk s a.path).chart '' half := by
    refine N7_3Fin.range_of_region h2 hF (fun p hp h => ?_) (fun p hp hn hh => ?_) ?_
    · have hp' : (pk s d.path).chart p ∈ half := h1.emb.up hp
      rw [hA] at h
      rcases h with h | ⟨c, hcd, e⟩
      · exact (hG.up hp').2 h
      · have h3 : a.zipChart T c ∈ half := by rw [e]; exact (hG.up hp').1
        rcases N7_3Fin.closed_cases (hd.sub hcd) with h4 | h4 | ⟨y, rfl⟩
        · rw [hP.inj h4 hp' e] at hcd
          exact (Side1.rgn h1).off p hp hcd
        · rw [h4, hP.inf] at h3
          exact N42_1Fin.pole_not_half h3
        · have h5 : a.zipChart T (realPt y) ∉ (a.segment T).trace := by rw [e]; exact (hG.up hp').2
          rcases lt_trichotomy (0 : ℝ) y with hy | hy | hy
          · rcases hG.bd .right y (by show 0 < (1 : ℝ) * y; linarith) with h6 | ⟨z, -, h6⟩
            · exact h5 h6
            · rw [h6] at h3; exact N7_3Fin.realPt_not_half z h3
          · rw [← hy, N7_3Fin.realPt_zero, hG.tip] at h5
            exact h5 (N7_3Fin.finish_mem _)
          · rcases hG.bd .left y (by show 0 < (-1 : ℝ) * y; linarith) with h6 | ⟨z, -, h6⟩
            · exact h5 h6
            · rw [h6] at h3; exact N7_3Fin.realPt_not_half z h3
    · rw [hA]
      rcases N7_3Fin.closed_cases hp with h | h | ⟨x, rfl⟩
      · exact absurd h hn
      · rw [h, hF.inf] at hh
        exact absurd hh N42_1Fin.pole_not_half
      · rcases le_or_gt 0 (s.opp.sign * x) with h3 | h3
        · exact Or.inr ⟨_, h1.right h3, rfl⟩
        · obtain ⟨u, hu, e⟩ := h1.to_opp (y := x) (by
            show 0 < s.opp.opp.sign * x
            rw [sign_opp]; linarith)
          rw [hoo] at hu
          rw [Function.comp_apply, ← e] at hh ⊢
          rcases hG.bd s u hu with h6 | ⟨z, -, h6⟩
          · exact Or.inl h6
          · rw [h6] at hh; exact absurd hh (N7_3Fin.realPt_not_half z)
    · obtain ⟨b, hb, -, -, hbZ, hbs, -⟩ := hr.exists_fine hT hlt.le
      obtain ⟨q, hq, e⟩ := N10_7Fin.rim_zip hb.good hT s one_pos (fun y hy h => by
        rw [hbs] at h
        refine disjoint_left.1 hg.2.2 (by rw [hA]; exact Or.inl h) ⟨_, ?_, rfl⟩
        show 0 < s.sign * (s.sign * y)
        rw [← mul_assoc, N7_3Fin.sign_sq]; linarith)
      rw [hbZ] at e
      have h7 : q ≠ pt 0 := fun h => by
        rw [h, hG.tip] at e
        have h9 : (a.segment T).finish ∈ a.path.trace := by rw [hA]; exact Or.inl (N7_3Fin.finish_mem _)
        rw [e] at h9
        refine hg.2.2.notMem_of_mem_left h9 ?_
        refine ⟨_, ?_, rfl⟩
        show 0 < s.sign * (s.sign * 1)
        rw [← mul_assoc, N7_3Fin.sign_sq]; norm_num
      have h8 : q ≠ pole := fun h => by
        rw [h, hG.inf] at e
        exact N42_1Fin.realPt_ne_pole _ e.symm
      rcases hq with h | h | ⟨u, hu, rfl⟩
      · exact absurd h h7
      · exact absurd h h8
      · obtain ⟨z, -, hz⟩ := Side1.free h1 (v := u) (by rw [hoo]; exact hu)
        refine ⟨z, s.sign * 1, by rw [Function.comp_apply, hz, e], ?_⟩
        rw [sign_opp, ← neg_mul_eq_neg_mul, ← mul_assoc, N7_3Fin.sign_sq]; norm_num
  obtain ⟨α, β, hα, hab⟩ := N7_3Fin.aff_of_range hF h2.emb hrange
  have hx' : x' = α * x + β := by
    have h3 := hab (realPt_mem x)
    rw [Function.comp_apply, hx, Function.comp_apply, N7_3Fin.aff_realPt] at h3
    exact N7_3Fin.realPt_inj (h2.emb.inj (realPt_mem _) (realPt_mem _) h3)
  refine ⟨α, hα, fun p hp => ?_⟩
  have h4 := hab ((Emb.aff one_pos x).maps hp)
  refine h4.trans ?_
  show (pk s a.path).chart (aff α β (aff 1 x p)) = (pk s a.path).chart (aff 1 x' (dilation α p))
  congr 1
  rw [N17_2Chart.dilation_eq, aff_aff, aff_aff, hx']
  congr 1 <;> ring

end IGBlueprint.Lib.N7_4Fin

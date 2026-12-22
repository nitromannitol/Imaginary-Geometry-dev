import IGBlueprint.Lib.N8_4FinBot
import IGBlueprint.Lib.N8_1FinLaw

/-!
# Node 8.4: the remaining wall of the first pass

`ins0 α r`: the wall `r` with a neutral interval of length `α` put at its bottom. `turn2`: along states in
the relation of `Bt` the remaining walls of the passes are those of the limit, moved, with short neutral
intervals at the bottom, and the charts of the retained regions converge.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N8_4Fin

open IGBlueprint IGBlueprint.Lib.N8_1Fin
open N17_2Chart (aff)
open IGBlueprint.Lib.N7_3Fin (Trav Last Emb realPt_mem sign_ne sign_sq sign_opp realPt_zero
  pass_end passWord_heights lam_pos aff_realPt valid_iff val_right Fit side1_incident hgt_pocket
  low_pocket low_ray last_alongRay breaks_valid)

/-- A neutral interval at the bottom. -/
def ins0 (α : ℝ) (r : Wall) : Wall := ⟨0, (α, r.bottom) :: r.steps⟩

theorem ins0_valid {α : ℝ} {r : Wall} (hr : r.valid) (h0 : 0 < α) (h : ∀ m ∈ r.steps, α < m.1) :
    (ins0 α r).valid := by
  rw [valid_iff] at hr ⊢
  refine ⟨List.pairwise_cons.2 ⟨fun m hm => h m hm, hr.1⟩, fun m hm => ?_⟩
  rcases List.mem_cons.1 hm with rfl | hm
  · exact h0
  · exact hr.2 m hm

theorem ins0_val {α : ℝ} {r : Wall} (hr : ∀ m ∈ r.steps, α < m.1) (x : ℝ) :
    (x < α → (ins0 α r).val x = 0) ∧ (α ≤ x → (ins0 α r).val x = r.val x) := by
  rw [N7_3Fin.val_eq, N7_3Fin.val_eq]
  simp only [ins0, List.map_cons, List.sum_cons]
  constructor
  · intro h
    have : (r.steps.map fun m => if m.1 ≤ x then m.2 else 0) = r.steps.map fun _ => (0 : ℝ) :=
      List.map_congr_left fun m hm => ite_eq_right (not_le.2 (h.trans (hr m hm)))
    rw [this, ite_eq_right (not_le.2 h)]
    simp
  · intro h
    rw [ite_eq_left h, zero_add]

/-- **Recognizing a wall with a short neutral interval.** -/
theorem wall_ins {k : ℝ} (hk : 0 < k) {s : Side} {u v : Wall} (hu : u.valid) (hv : v.valid)
    (hu0 : ∀ i, u.diff i ≠ 0) (hv0 : ∀ i, v.diff i ≠ 0) (hub : u.bottom ≠ 0) {T : ℝ ≃o ℝ} (h0 : T 0 = 0)
    {α : ℝ} (hα : 0 < α) (hαu : ∀ m ∈ u.steps, α < reO s T m.1) {S : Set ℝ}
    (hS : S.Finite) (h : ∀ y ∉ S, 0 < s.sign * y →
      (s.sign * T y ≤ α → (passWord k s v).heights k (T y) = -(s.sign * lam k)) ∧
      (α < s.sign * T y → (passWord k s v).heights k (T y) = (passWord k s u).heights k y)) :
    v = ins0 α (mvU (reO s T) u) := by
  have hr0 : reO s T 0 = 0 := by rw [reO_apply, mul_zero, h0, mul_zero]
  have hla : s.sign * lam k ≠ 0 := mul_ne_zero (sign_ne _) (lam_pos hk).ne'
  have habs : ∀ y : ℝ, 0 < s.sign * y → |y| = s.sign * y := fun y hy => abs_side hy.le
  set Su : Set ℝ := {r | s.sign * r ∈ S} ∪ {r | r ∈ u.steps.map Prod.fst} ∪
    {r | reO s T r ∈ v.steps.map Prod.fst} with hSu
  have hSuf : Su.Finite := by
    refine (Finite.union ?_ ?_).union ?_
    · exact hS.preimage fun x _ y _ e => mul_left_cancel₀ (sign_ne s) e
    · exact List.finite_toSet _
    · exact (List.finite_toSet (v.steps.map Prod.fst)).preimage (reO s T).injective.injOn
  have hoff : ∀ r, 0 < r → r ∉ Su → (reO s T r ≤ α → v.val (reO s T r) = 0) ∧
      (α < reO s T r → v.val (reO s T r) = u.val r) := by
    intro r hr hn
    simp only [hSu, mem_union, mem_ofPred_eq, not_or] at hn
    obtain ⟨⟨h1, h2⟩, h3⟩ := hn
    have hy : 0 < s.sign * (s.sign * r) := by rw [ss]; exact hr
    have h4 := h _ h1 hy
    have hy' : 0 < s.sign * T (s.sign * r) := by
      have := (reO s T).strictMono hr
      rwa [hr0] at this
    have e1 : |s.sign * r| = r := by rw [habs _ hy, ss]
    have e2 : |T (s.sign * r)| = reO s T r := habs _ hy'
    have hne : ∀ y : ℝ, 0 < s.sign * y → y ≠ 0 := by rintro y hy rfl; simp at hy
    have e3 := (passWord_heights (k := k) hu (hne _ hy) (by
        rw [e1]
        exact fun m hm e => h2 (List.mem_map.2 ⟨m, hm, e⟩))).1 hy
    have e4 := (passWord_heights (k := k) hv (hne _ hy') (by
        rw [e2]
        exact fun m hm e => h3 (List.mem_map.2 ⟨m, hm, e⟩))).1 hy'
    rw [e1] at e3
    rw [e2] at e4
    constructor
    · intro h5
      have h6 := h4.1 h5
      rw [e4] at h6
      have h7 : s.sign * lam k * v.val (reO s T r) = 0 := by linarith
      exact (mul_eq_zero.1 h7).resolve_left hla
    · intro h5
      have h6 := h4.2 h5
      rw [e4, e3] at h6
      linarith [mul_left_cancel₀ hla h6]
  have hstep : ∀ m ∈ (mvU (reO s T) u).steps, α < m.1 := fun m hm => by
    obtain ⟨m', hm', rfl⟩ := List.mem_map.1 hm
    exact hαu m' hm'
  have hval := mvU_valid hr0 hu
  refine wall_ext hv (ins0_valid hval hα hstep) hv0 ?_ fun x hx => ?_
  · rw [N7_3Fin.diff_iff]
    intro m hm
    rcases List.mem_cons.1 hm with rfl | hm
    · exact hub
    · exact (N7_3Fin.diff_iff _).1 (mvU_diff hu0) m hm
  obtain ⟨r, rfl⟩ := (reO s T).surjective x
  have hr : 0 ≤ r := by rwa [← hr0, (reO s T).le_iff_le] at hx
  have h1 : ∀ᶠ z in 𝓝[>] r, z ∉ Su := by
    filter_upwards [(off_finite hSuf r).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
      with z h6 h7 using h6 (ne_of_gt h7)
  have h2 : ∀ᶠ z in 𝓝[>] r, v.val (reO s T z) = v.val (reO s T r) := by
    have h3 := val_right v (reO s T r)
    rw [← map_nhdsGT] at h3
    exact h3
  rcases lt_or_ge (reO s T r) α with h3 | h3
  · have h4 : ∀ᶠ z in 𝓝[>] r, reO s T z < α :=
      (((reO s T).continuous.tendsto r).mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds h3)
    obtain ⟨z, h5, h6, h7, h8⟩ := (h1.and (h2.and (h4.and self_mem_nhdsWithin))).exists
    rw [(ins0_val hstep _).1 h3, ← h6]
    exact (hoff z (hr.trans_lt h8) h5).1 h7.le
  · obtain ⟨z, h5, h6, h7, h8⟩ := (h1.and (h2.and ((val_right u r).and self_mem_nhdsWithin))).exists
    rw [(ins0_val hstep _).2 h3, ← h6, mvU_val, ← h7]
    exact (hoff z (hr.trans_lt h8) h5).2 (h3.trans_lt ((reO s T).strictMono h8))

variable {k : ℝ} {s : Side}

/-- The chart beyond the last curve, with the heights read in it. -/
structure Tp (s : Side) (c : Curve) (θ : SphereMap) (Θ : ℝ ≃o ℝ) : Prop where
  last : Last s θ c
  real : ∀ y, 0 ≤ s.opp.sign * y → θ (realPt y) = realPt (Θ y)
  zero : Θ 0 = 0

theorem tp_active (k : ℝ) {w : Word} {a : Stage} (ha : Fit s w a) (hl : a.life = ⊤) :
    ∃ θ Θ B, Tp s a.path θ Θ ∧ (∀ v y, B v y = if y ∈ s.opp.ray then Word.heights v k (Θ y)
      else -(s.sign * lam k)) ∧ ∀ (u : Wall) (x : St), Inv k s u x → Ok k s u θ B x := by
  have hfin : a.path.finish = pole := StrongMarkov.path_finish' ha.gen hl
  obtain ⟨-, h1⟩ := side1_incident ha.walk ha.simple hfin
  set r := incident a.path s.opp.sign with hr
  obtain ⟨Θ, h0, hΘ⟩ := exists_theta h1
  refine ⟨r.chart, Θ, fun w => r.pocketHeights w k, ⟨h1.last, hΘ, h0⟩, fun v y => ?_,
    fun u x hx => ⟨⟨_, N4_5PointMean.piecewiseConstant_heights h1.chord k x.2.1⟩,
      hgt_pocket hx.trav hx.hgt h1 ha.thin, low_pocket hx.trav hx.hgt h1 ha.thin⟩⟩
  unfold Pocket.pocketHeights
  rw [h1.side]
  beta_reduce
  by_cases hy : y ∈ s.opp.ray
  · rw [ite_eq_left hy, ite_eq_left hy]
    congr 1
    show (value (r.chart (realPt y))).re = Θ y
    rw [hΘ y (le_of_lt hy)]
    rfl
  · rw [ite_eq_right hy, ite_eq_right hy, sign_opp, neg_mul]

/-- **The retained regions converge and the remaining walls get short neutral intervals.** -/
theorem turn2 (hk : ordinary k) {us : ℕ → Wall} {u : Wall} {β : ℝ} (hβ : β ≠ 0) {T : ℕ → ℝ ≃o ℝ}
    {I : ℕ → Set ℝ} {X : ℕ → St} {x : St} {y : ℝ} {n : ℕ → ℝ} {c : Curve}
    {θ : SphereMap} {Θ : ℝ ≃o ℝ} {B : Word → ℝ → ℝ} (hT : Tp s c θ Θ) (hC : Rl k s T I X x)
    (hb : Bt k s β T I X x y n)
    (hX : ∀ j, Inv k s (us j) (X j)) (hx : Inv k s u x) (oX : ∀ j, Ok k s (us j) θ B (X j))
    (ox : Ok k s u θ B x)
    (hB : ∀ᶠ j in atTop, ∃ S : Set ℝ, S.Finite ∧ ∀ z ∉ S,
      (T j (Θ z) ∈ I j → B (X j).2.1 (Θ.symm (T j (Θ z))) = -(s.sign * lam k)) ∧
      (T j (Θ z) ∉ I j → B (X j).2.1 (Θ.symm (T j (Θ z))) = B x.2.1 z))
    (hN : ∀ᶠ r in 𝓝[>] (s.sign * Θ.symm y), B x.2.1 (s.sign * r) = s.sign * lam k * (β - 1))
    {ps : ℕ → Pass} {p : Pass}
    (hp : p.k = k ∧ p.side = s ∧ p.data = u ∧ p.arc = arcOf x c)
    (hps : ∀ j, (ps j).k = k ∧ (ps j).side = s ∧ (ps j).data = us j ∧ (ps j).arc = arcOf (X j) c) :
    p.remaining.valid ∧ (∀ j, ((ps j).remaining).valid) ∧ p.remaining.bottom = β ∧
      Emb p.retained.chart ∧ (∀ j, Emb (ps j).retained.chart) ∧
      CC (fun j => (ps j).retained.chart) p.retained.chart ∧
      ∃ (T : ℕ → ℝ ≃o ℝ) (α : ℕ → ℝ), Near T ∧ Tendsto α atTop (𝓝 0) ∧
        ∀ᶠ j in atTop, 0 < α j ∧ (∀ m ∈ (mvU (T j) p.remaining).steps, α j < m.1) ∧
          (ps j).remaining = ins0 (α j) (mvU (T j) p.remaining) := by
  -- the ends of the passes
  have hend : ∀ (q : Pass) (v : Wall) (y : St), q.k = k ∧ q.side = s ∧ q.data = v ∧
      q.arc = arcOf y c → Inv k s v y → Ok k s v θ B y → q.remaining.valid ∧
        (∀ i, q.remaining.diff i ≠ 0) ∧ (∀ r, 0 ≤ r → q.remaining.val r ≤ 0) ∧
        Emb q.retained.chart ∧ q.retained.chart (pt 0) = pt 0 ∧
        q.retained.chart (realPt s.opp.sign) = realPt s.opp.sign ∧
        ∃ a b : ℝ, 0 < a ∧ s.sign * b ≤ 0 ∧
          EqOn q.retained.chart (ch y ∘ θ ∘ aff a b) (closure half) ∧
          ∃ S : Set ℝ, S.Finite ∧ ∀ z ∉ S,
            (passWord k s q.remaining).heights k z = B y.2.1 (a * z + b) := by
    intro q v y hq hy oy
    obtain ⟨rfl, rfl, rfl, h4⟩ := hq
    obtain ⟨J, hJ⟩ := oy.jump
    obtain ⟨-, -, -, -, -, g6, g7, g8, g9, a, b, ha, hb, he, hS⟩ :=
      pass_end hk.1 hy.trav hT.last h4 hJ oy.hgt oy.low
    refine ⟨g6.1, g6.2.1, g7, g9.emb, g9.ends.1, ?_, a, b, ha, hb, he, hS⟩
    have := g8.2.2.1
    rwa [g9.side] at this
  obtain ⟨r1, r2, -, r4, r5, r6, a, b, ha, hb0, he, S, hS, hSv⟩ := hend p u x hp hx ox
  have H := fun j => hend (ps j) (us j) (X j) (hps j) (hX j) (oX j)
  choose q1 q2 _ q4 q5 q6 a' b' ha' hb' he' S' hS' hSv' using H
  have hob : ∀ {t : ℝ}, s.sign * t ≤ 0 → 0 ≤ s.opp.sign * t := fun {t} h => by
    rw [sign_opp]; linarith
  have hθm := hT.last.emb.maps
  -- the start of the arcs
  have hΘb : Θ b = y := by
    have h1 := he (realPt_mem 0)
    rw [realPt_zero, r5, Function.comp_apply, Function.comp_apply, ← realPt_zero, aff_realPt, mul_zero,
      zero_add, hT.real b (hob hb0), realPt_zero, ← hb.hy] at h1
    exact (N7_3Fin.realPt_inj (hx.trav.emb.inj (realPt_mem y) (realPt_mem _) h1)).symm
  have hΘb' : ∀ᶠ j in atTop, Θ (b' j) = T j y := by
    filter_upwards [hb.hyT] with j hj
    have h1 := he' j (realPt_mem 0)
    rw [realPt_zero, q5 j, Function.comp_apply, Function.comp_apply, ← realPt_zero, aff_realPt, mul_zero,
      zero_add, hT.real (b' j) (hob (hb' j)), realPt_zero, ← hj] at h1
    exact (N7_3Fin.realPt_inj ((hX j).trav.emb.inj (realPt_mem _) (realPt_mem _) h1)).symm
  let U : ℕ → ℝ ≃o ℝ := fun j => (Θ.trans (T j)).trans Θ.symm
  have hU : ∀ j z, U j z = Θ.symm (T j (Θ z)) := fun j z => rfl
  have hUl : ∀ z, Tendsto (fun j => U j z) atTop (𝓝 z) := fun z => by
    have := (Θ.symm.continuous.tendsto (Θ z)).comp (hC.lim (Θ z))
    rwa [Θ.symm_apply_apply] at this
  have hbU : ∀ᶠ j in atTop, b' j = U j b := by
    filter_upwards [hΘb'] with j hj
    rw [hU, hΘb, ← hj, Θ.symm_apply_apply]
  have hbl : Tendsto b' atTop (𝓝 b) := (hUl b).congr' (hbU.mono fun j hj => hj.symm)
  -- the scales
  have hFc : CC (fun j => ch (X j) ∘ θ) (ch x ∘ θ) :=
    hC.chart.comp (CC.const hT.last.emb.cont) (fun _ => hθm) hθm
  have hlin : Tendsto (fun j => a' j * s.opp.sign + b' j) atTop (𝓝 (a * s.opp.sign + b)) := by
    refine tendsto_realPt (hFc.inv (hx.trav.emb.comp hT.last.emb).inj (fun j => realPt_mem _)
      (realPt_mem _) ?_)
    have e : ∀ j, (ch (X j) ∘ θ) (realPt (a' j * s.opp.sign + b' j)) = realPt s.opp.sign := fun j => by
      rw [← q6 j, he' j (realPt_mem _)]
      show _ = (ch (X j) ∘ θ) (aff _ _ (realPt _))
      rw [aff_realPt]
    have e' : (ch x ∘ θ) (realPt (a * s.opp.sign + b)) = realPt s.opp.sign := by
      conv_rhs => rw [← r6, he (realPt_mem _)]
      show _ = (ch x ∘ θ) (aff _ _ (realPt _))
      rw [aff_realPt]
    simp only [e, e']
    exact tendsto_const_nhds
  have hal : Tendsto a' atTop (𝓝 a) := by
    have h1 := (hlin.sub hbl).mul_const s.opp.sign
    simpa [mul_assoc, sign_sq] using h1
  have hRc : CC (fun j => (ps j).retained.chart) p.retained.chart :=
    (hFc.comp (cc_aff hal hbl ha) (fun j => (Emb.aff (ha' j) (b' j)).maps) (Emb.aff ha b).maps).congr
      (.of_forall he') he
  -- the bottom value
  have hbot : p.remaining.bottom = β := by
    rw [← val_zero r1]
    have h1 : Tendsto (fun r : ℝ => a * r + s.sign * b) (𝓝[>] 0) (𝓝[>] (s.sign * Θ.symm y)) := by
      rw [← hΘb, Θ.symm_apply_apply]
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun r : ℝ => a * r + s.sign * b) (𝓝 0) (𝓝 (a * 0 + s.sign * b)) :=
          ((continuous_const.mul continuous_id).add continuous_const).tendsto _
        rw [mul_zero, zero_add] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with r hr
        have : 0 < a * r := mul_pos ha hr
        show s.sign * b < _
        linarith
    have h2 : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∉ {r | r ∈ p.remaining.steps.map Prod.fst} :=
      ((off_finite (List.finite_toSet (p.remaining.steps.map Prod.fst)) 0).filter_mono
        nhdsWithin_le_nhds).mp (by
          filter_upwards [self_mem_nhdsWithin] with r hr h using h (ne_of_gt hr))
    obtain ⟨r, h3, h4, h5, h6, h7⟩ := ((h1.eventually hN).and ((off_side s hS 0).and
      (h2.and ((val_right p.remaining 0).and self_mem_nhdsWithin)))).exists
    have hr0 : 0 < r := h7
    have h8 : 0 < s.sign * (s.sign * r) := by rw [ss]; exact hr0
    have h9 : |s.sign * r| = r := by rw [abs_side h8.le, ss]
    have h10 := (passWord_heights (k := k) (s := s) r1 (y := s.sign * r) (by
      intro e; rw [e] at h8; simp at h8) (by
        rw [h9]; exact fun m hm e => h5 (List.mem_map.2 ⟨m, hm, e⟩))).1 h8
    rw [hSv _ h4, h9, h6] at h10
    have e1 : a * (s.sign * r) + b = s.sign * (a * r + s.sign * b) := by
      rw [mul_add, ss]; ring
    rw [e1, h3] at h10
    linarith [mul_left_cancel₀ (mul_ne_zero (sign_ne s) (lam_pos hk.1).ne') h10]
  -- the motion
  let V : ℕ → ℝ ≃o ℝ := fun j => ((affO a b ha).trans (U j)).trans (affO (a' j) (b' j) (ha' j)).symm
  have hV : ∀ j z, V j z = (U j (a * z + b) - b' j) / a' j := fun j z => by
    show (affO (a' j) (b' j) (ha' j)).symm (U j (affO a b ha z)) = _
    rw [affO_symm, affO_apply]
  have hV' : ∀ j z, a' j * V j z + b' j = U j (a * z + b) := fun j z => by
    rw [hV, mul_div_cancel₀ _ (ha' j).ne', sub_add_cancel]
  have hV0 : ∀ᶠ j in atTop, V j 0 = 0 := by
    filter_upwards [hbU] with j hj
    rw [hV, mul_zero, zero_add, ← hj, sub_self, zero_div]
  have hTn : Near fun j => reO s (V j) := by
    refine ⟨fun r => ?_, hV0.mono fun j hj => by rw [reO_apply, mul_zero, hj, mul_zero]⟩
    simp only [reO_apply, hV]
    have h2 := (((hUl (a * (s.sign * r) + b)).sub hbl).div hal ha.ne').const_mul s.sign
    have h3 : s.sign * ((a * (s.sign * r) + b - b) / a) = r := by
      rw [add_sub_cancel_right, mul_div_cancel_left₀ _ ha.ne', ss]
    rwa [h3] at h2
  let α : ℕ → ℝ := fun j => s.sign * ((Θ.symm (n j) - b' j) / a' j)
  have hαl : Tendsto α atTop (𝓝 0) := by
    have h1 := (Θ.symm.continuous.tendsto y).comp hb.nl
    rw [← hΘb, Θ.symm_apply_apply] at h1
    have h2 := ((h1.sub hbl).div hal ha.ne').const_mul s.sign
    rwa [sub_self, zero_div, mul_zero] at h2
  have hαp : ∀ᶠ j in atTop, 0 < α j := by
    filter_upwards [hb.nT, hΘb'] with j h1 h2
    have h3 := (sign_mv (T := Θ.symm) s (n j) (T j y)).not
    rw [not_le, not_le, ← h2, Θ.symm_apply_apply, h2] at h3
    have h4 := h3.2 h1.1
    show 0 < s.sign * (_ / _)
    rw [← mul_div_assoc, mul_sub]
    exact div_pos (by linarith) (ha' j)
  have hstep : ∀ᶠ j in atTop, ∀ m ∈ (mvU (reO s (V j)) p.remaining).steps, α j < m.1 := by
    have h1 : ∀ m ∈ p.remaining.steps, ∀ᶠ j in atTop, α j < reO s (V j) m.1 := fun m hm =>
      hαl.eventually_lt (hTn.1 m.1) (((valid_iff _).1 r1).2 m hm)
    have h2 := (List.finite_toSet p.remaining.steps).eventually_all.2 h1
    filter_upwards [h2] with j h3 m hm
    obtain ⟨m', hm', rfl⟩ := List.mem_map.1 hm
    exact h3 m' hm'
  refine ⟨r1, q1, hbot, r4, q4, hRc, fun j => reO s (V j), α, hTn, hαl, ?_⟩
  filter_upwards [hαp, hstep, hB, hV0, hb.In, hΘb'] with j h1 h2 ⟨Sb, hSb, h3⟩ h4 h5 h6
  refine ⟨h1, h2, wall_ins hk.1 r1 (q1 j) r2 (q2 j) (by rw [hbot]; exact hβ) h4 h1
    (fun m hm => h2 _ (List.mem_map.2 ⟨m, hm, rfl⟩))
    (S := S ∪ (V j ⁻¹' S' j ∪ affO a b ha ⁻¹' Sb))
    (hS.union (((hS' j).preimage (OrderIso.injective _).injOn).union
      (hSb.preimage (OrderIso.injective _).injOn))) fun z hz hzp => ?_⟩
  simp only [mem_union, not_or] at hz
  have h7 := h3 _ hz.2.2
  rw [affO_apply] at h7
  have e1 : (passWord k s (ps j).remaining).heights k (V j z) =
      B (X j).2.1 (Θ.symm (T j (Θ (a * z + b)))) := by
    rw [hSv' j _ hz.2.1, hV', hU]
  rw [e1, hSv z hz.1]
  have h8 : T j (Θ (a * z + b)) ∈ I j ↔ s.sign * V j z ≤ α j := by
    rw [h5]
    show s.sign * T j y ≤ _ ∧ _ ↔ _
    have g1 : s.sign * T j y ≤ s.sign * T j (Θ (a * z + b)) := by
      rw [sign_mv, ← hΘb, sign_mv]
      rw [mul_add]
      have := mul_pos ha hzp
      linarith [mul_left_comm s.sign a z]
    rw [and_iff_right g1]
    have g2 := sign_mv (T := Θ.symm) s (T j (Θ (a * z + b))) (n j)
    rw [← g2, ← hU, ← hV']
    show _ ↔ _ ≤ s.sign * (_ / _)
    rw [← mul_div_assoc, le_div_iff₀ (ha' j), mul_sub, mul_add]
    constructor <;> intro h <;> linarith [mul_left_comm s.sign (a' j) (V j z), mul_comm (s.sign * V j z) (a' j)]
  rw [h8] at h7
  exact ⟨h7.1, fun h => h7.2 (not_le.2 h)⟩

end IGBlueprint.Lib.N8_4Fin

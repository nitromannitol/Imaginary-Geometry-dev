import IGBlueprint.Lib.N8_2FinFen
import IGBlueprint.Lib.N9_4FinPair
import IGBlueprint.Lib.N9_4FinCnjA

/-!
# Node 12.2: symmetric reference law, the first arc at the end of the first pass

Node 8.2 with tests of both arcs of the double pass. `pay_axis2`: the second pass with converging first arcs. `arc_far`: the
arcs of passes that end with a last piece from a remote mark converge to the arc that ends along the boundary. `far_det2`:
the payoffs.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N12_2Fin.BalP

open IGBlueprint
open IGBlueprint.Lib.N8_1Fin IGBlueprint.Lib.N8_2Fin IGBlueprint.Lib.N9_4Fin
open IGBlueprint.Lib.N7_3Fin (Fit Facts Emb realPt_mem)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel
attribute [-instance] curveTopology

/-- Uniformly continuous tests of two arcs. -/
def UC2 (g : Curve × Curve → ℝ≥0∞) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ a b : Curve × Curve, dist a b ≤ δ → g a ≤ g b + ε

/-- The test of the shield when the first arc is known. -/
def gOf (g : Curve × Curve → ℝ≥0∞) (A : Curve) (c : Curve) : ℝ≥0∞ := g (A, c.rev)

variable {g : Curve × Curve → ℝ≥0∞}

theorem dnPay_gOf (g : Curve × Curve → ℝ≥0∞) (s : Side) (A : Curve) : dnPay (gOf g A) s A = dnPay2 g s A := by
  funext D
  unfold dnPay gOf dnPay2
  rw [N6_5Fin.rev_rev]

theorem gOf_cont (hg : Continuous g) (A : Curve) : Continuous (gOf g A) :=
  hg.comp (continuous_const.prodMk N17_2Rev.continuous_rev)

theorem gOf_uc (hU : UC2 g) (A : Curve) : UC (gOf g A) := fun ε hε => by
  obtain ⟨δ, hδ, h⟩ := hU ε hε
  exact ⟨δ, hδ, fun a b hab => h _ _ (max_le (by rw [_root_.dist_self]; exact hδ.le) ((N17_2Rev.dist_rev_le _ _).trans hab))⟩

variable {k w₀ : ℝ} {m : ℕ}

/-- **The second pass with a bottom step that disappears, and converging first arcs.** -/
theorem pay_axis2 (hk : ordinary k) (h81 : StageJoin k) (HD : ∀ u : Wall, u.valid → Dbl k .right u)
    (hw : 0 < w₀) (hg : Continuous g) (hU : UC2 g) {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (hb : ∀ c, g c ≤ M) (n : ℕ) {A : Curve} {As : ℕ → Curve} (hAt : Tendsto As atTop (𝓝 A)) (hA : Emb (ret .left A))
    (hAs : ∀ j, Emb (ret .left (As j))) (hR : CC (fun j => ret .left (As j)) (ret .left A))
    {d : Fin m → ℝ} (hd : ∀ i, d i ≠ 0) {y : Fin m → ℝ}
    {ys : ℕ → Fin m → ℝ} (hys : Tendsto ys atTop (𝓝 y)) (h0 : ∀ i, 0 < y i) (hy : StrictMono y)
    {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0)) (hv : ∀ j, (ax w₀ (e j) d (ys j)).valid) :
    val k .right (dnPay2 g .left A) n (ini k .right ⟨w₀, mk d y⟩) ≤
      liminf (fun j => val k .right (dnPay2 g .left (As j)) (n + 1) (ini k .right (ax w₀ (e j) d (ys j))))
        atTop := by
  have h1 := pay_axis hk h81 HD hw (gOf_cont hg A) (gOf_uc hU A) hM (fun c => hb _) n hA hAs hR hd hys h0 hy he hv
  rw [dnPay_gOf] at h1
  refine h1.trans ?_
  have hF := aeFit hk .right
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  obtain ⟨δ, hδ, h2⟩ := hU ε (ENNReal.coe_pos.2 hε)
  have h4 : ∀ᶠ j in atTop, val k .right (dnPay (gOf g A) .left (As j)) (n + 1) (ini k .right (ax w₀ (e j) d (ys j))) ≤
      val k .right (dnPay2 g .left (As j)) (n + 1) (ini k .right (ax w₀ (e j) d (ys j))) + ε := by
    filter_upwards [Metric.tendsto_nhds.1 hAt δ hδ] with j hj
    refine val_near hk hF (n + 1) rfl ⟨_, _, inv_ini (hv j), rfl⟩ (tipped_bs _) (tipped_bs _) fun c hc => ?_
    rw [← dnPay_gOf]
    refine h2 _ _ (max_le ?_ (by rw [_root_.dist_self]; exact hδ.le))
    rw [dist_comm]; exact hj.le
  rw [← tsub_le_iff_right]
  refine le_trans ?_ (liminf_le_liminf (h4.mono fun j hj => tsub_le_iff_right.2 hj))
  exact (ENNReal.liminf_sub_const _ _ _).ge

/-! ### The arcs -/

/-- Points far away are mapped close to the image of infinity. -/
theorem near_pole {q : SphereMap} (hq : ContinuousOn q (closure half)) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : ℝ, ∀ p ∈ closure half, (∀ z : ℂ, p = pt z → ρ ≤ ‖z‖) → dist (q p) (q pole) ≤ ε := by
  have h1 := Metric.tendsto_nhds.1 (hq pole N17_2Chart.pole_mem) ε hε
  obtain ⟨U, hU, h2⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 h1
  have h3 : Tendsto (fun z : ℂ => (z : Sph)) (Bornology.cobounded ℂ) (𝓝 pole) := by
    rw [Metric.cobounded_eq_cocompact, ← Filter.coclosedCompact_eq_cocompact]
    exact OnePoint.tendsto_coe_infty
  have h4 := h3 hU
  rw [← comap_norm_atTop, mem_map, mem_comap] at h4
  obtain ⟨V, hV, h5⟩ := h4
  obtain ⟨ρ, hρ⟩ := mem_atTop_sets.1 hV
  refine ⟨ρ, fun p hp h => ?_⟩
  induction p using OnePoint.rec with
  | infty => exact (_root_.dist_self (q pole)).le.trans hε.le
  | coe z => exact (h2 ⟨h5 (hρ _ (h z rfl)), hp⟩ : dist _ _ < ε).le

theorem start_join' {a b : Curve} (h : a.finish = b.start) : (a.join b).start = a.start := by
  rw [WindSwap.join_eq h, N4_3Rep.start_ofRaw, N7_3Fin.pj_apply]
  simp [Curve.start]

/-- The ray is a segment and the rest of the ray. -/
theorem ray_join {Y : ℝ} (hY : Y < 0) : (linePiece 0 Y).join (N7_3Fin.tail .left Y) = alongRay .left := by
  have hs : 0 < Side.left.sign * Y := by simp only [Side.sign]; linarith
  obtain ⟨-, l1, l2⟩ := N7_3Fin.trav_translate hs
  obtain ⟨t1, t2, t3, t4⟩ := N7_3Fin.tail_facts .left Y
  have lf : (linePiece 0 Y).finish = realPt Y := by
    rw [finish_line, show pt 0 = realPt 0 from rfl, N7_3Fin.translate_realPt, zero_add]
  have hab : (linePiece 0 Y).finish = (N7_3Fin.tail .left Y).start := by rw [lf, t1]
  have hL := N7_3Fin.last_alongRay .left
  refine simple_eq (N7_3Fin.simple_join hab l1 t3 fun p h1 h2 => ?_) (N7_3Fin.alongRay_simple _) ?_ ?_ ?_
  · rw [t1]
    rw [l2] at h1; rw [t4] at h2
    obtain ⟨y, ⟨h3, h4⟩, rfl⟩ := h1
    rcases h2 with h2 | ⟨z, h5, h6⟩
    · exact absurd h2 (OnePoint.coe_ne_infty _)
    · obtain rfl := N7_3Fin.realPt_inj h6
      have : z = Y := by
        have h5' : Side.left.sign * Y ≤ Side.left.sign * z := h5
        simp only [Side.sign] at h4 h5'
        linarith
      rw [this]
  · rw [N7_3Fin.trace_join hab, l2, t4, N7_3Fin.alongRay_trace, union_insert, ← image_union]
    congr 2
    ext y
    simp only [mem_union, mem_ofPred_eq]
    constructor
    · rintro (h | h)
      · exact h.1
      · exact hs.le.trans h
    · intro h
      rcases le_total (Side.left.sign * y) (Side.left.sign * Y) with h1 | h1
      · exact .inl ⟨h, h1⟩
      · exact .inr h1
  · rw [start_join' hab, hL.walk.start]
    exact (cont_line Y).2
  · rw [N8_4Fin.finish_join' hab, t2, hL.fin]

/-- **The first arcs converge.** -/
theorem arc_far {u : Wall} {x : St} (hI : Inv k .left u x) {X : ℕ → St} {Y : ℕ → ℝ} (hY : ∀ j, Y j < 0)
    (hYt : Tendsto Y atTop atBot) (hXp : ∀ j, (X j).1 = arcOf x (linePiece 0 (Y j)))
    (hXc : ∀ j, EqOn (ch (X j)) (ch x ∘ translate (Y j : ℂ)) (closure half)) {c : ℕ → Curve}
    (hc : ∀ j, Cont (c j)) {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    (hRa : ∀ j, ∀ z ∈ (c j).finiteTrace, R j ≤ ‖z + (Y j : ℂ)‖) :
    Tendsto (fun j => arcOf (X j) (c j)) atTop (𝓝 (arcOf x (alongRay .left))) := by
  have hcx := ch_cont x
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨ρ, hρ⟩ := near_pole hcx (ε := ε / 8) (by positivity)
  filter_upwards [hR.eventually_ge_atTop ρ, hYt.eventually_le_atBot (-ρ)] with j h1 h2
  obtain ⟨t1, t2, t3, t4⟩ := N7_3Fin.tail_facts .left (Y j)
  have hte : Emb (translate (Y j : ℂ)) := N8_2Fin.emb_translate _
  have ts : (N7_3Fin.tail .left (Y j)).trace ⊆ closure half := by
    rw [t4]
    rintro p (rfl | ⟨y, -, rfl⟩)
    · exact N17_2Chart.pole_mem
    · exact realPt_mem _
  have lf : (linePiece 0 (Y j)).finish = realPt (Y j) := by
    rw [finish_line, show pt 0 = realPt 0 from rfl, N7_3Fin.translate_realPt, zero_add]
  have hab : (linePiece 0 (Y j)).finish = (N7_3Fin.tail .left (Y j)).start := by rw [lf, t1]
  have l0 := cont_line (Y j)
  have ml := N7_3Fin.map_facts l0.1 hcx
  have mt := N7_3Fin.map_facts ts hcx
  have mc := N7_3Fin.map_facts (hc j).1 (ch_cont (X j))
  have hj1 : x.1.finish = ((linePiece 0 (Y j)).map (ch x)).start := by rw [ml.1, l0.2]; exact hI.trav.tip
  have hj2 : ((linePiece 0 (Y j)).map (ch x)).finish = ((N7_3Fin.tail .left (Y j)).map (ch x)).start := by
    rw [ml.2.1, mt.1, hab]
  have hXf : (X j).1.finish = ch x (realPt (Y j)) := by
    rw [hXp j]
    show (x.1.join ((linePiece 0 (Y j)).map (ch x))).finish = _
    rw [N8_4Fin.finish_join' hj1, ml.2.1, lf]
  have e1 : arcOf x (alongRay .left) = (X j).1.join ((N7_3Fin.tail .left (Y j)).map (ch x)) := by
    rw [← ray_join (hY j), hXp j]
    show x.1.join (((linePiece 0 (Y j)).join (N7_3Fin.tail .left (Y j))).map (ch x)) =
      (x.1.join ((linePiece 0 (Y j)).map (ch x))).join _
    rw [map_join' hab l0.1 ts hcx, join_assoc' hj1 hj2]
  have d1 : dist ((N7_3Fin.tail .left (Y j)).map (ch x)) (.const (ch x pole)) ≤ Real.pi / 2 * (ε / 8) := by
    refine dist_const_le (by positivity) fun q hq => ?_
    rw [mt.2.2] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    refine hρ p (ts hp) fun z hz => ?_
    rw [t4] at hp
    rcases hp with hp | ⟨y, hy, rfl⟩
    · exact absurd (hz.symm.trans hp) (OnePoint.coe_ne_infty _)
    · have : (y : ℂ) = z := OnePoint.coe_injective hz
      rw [← this, Complex.norm_real, Real.norm_eq_abs]
      have hy' : Side.left.sign * Y j ≤ Side.left.sign * y := hy
      simp only [Side.sign] at hy'
      exact le_trans (by linarith) (neg_le_abs y)
  have d2 : dist ((c j).map (ch (X j))) (.const (ch x pole)) ≤ Real.pi / 2 * (ε / 8) := by
    refine dist_const_le (by positivity) fun q hq => ?_
    rw [mc.2.2] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    rw [hXc j ((hc j).1 hp)]
    refine hρ _ (hte.maps ((hc j).1 hp)) fun z hz => ?_
    induction p using OnePoint.rec with
    | infty => exact absurd (hz.symm.trans hte.inf) (OnePoint.coe_ne_infty _)
    | coe w =>
      have : w + (Y j : ℂ) = z := OnePoint.coe_injective hz
      rw [← this]
      exact h1.trans (hRa j w hp)
  have h5 := CurveMeas.dist_join_le (a := (X j).1) (b := (c j).map (ch (X j))) (a' := (X j).1)
    (b' := (N7_3Fin.tail .left (Y j)).map (ch x))
    (by rw [mc.1, (hc j).2, hXf, hXc j zero_mem, Function.comp_apply, show pt 0 = realPt 0 from rfl,
      N7_3Fin.translate_realPt, zero_add]) (by rw [mt.1, t1, hXf])
  rw [e1]
  refine lt_of_le_of_lt h5 (max_lt (by rw [_root_.dist_self]; exact hε) ?_)
  have h6 := dist_triangle_right ((c j).map (ch (X j))) ((N7_3Fin.tail .left (Y j)).map (ch x)) (.const (ch x pole))
  nlinarith [Real.pi_le_four]

theorem far_det2 (hk : ordinary k) (h81 : StageJoin k) (HD : ∀ u : Wall, u.valid → Dbl k .right u)
    (hw : 0 < w₀) (hg : Continuous g) (hU : UC2 g) {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (hb : ∀ c, g c ≤ M) (m : ℕ) {u : Wall} {x : St} (hI : Inv k .left u x) (hr : ¬ x.2.1.ready)
    (hE : sit .left x.2.1 = ∅) (ht : x.2.1.total .left = -2 - w₀)
    (hA : ∃ h, (upPass k .left u h).arc = arcOf x (alongRay .left)) {us : ℕ → Wall} {X : ℕ → St}
    (hX : ∀ j, Inv k .left (us j) (X j)) {Y : ℕ → ℝ} (hY : ∀ j, Y j < 0) (hYt : Tendsto Y atTop atBot) {c : ℝ}
    (ho : ∀ j, (ext x.2.1 (Y j) c).ordered) (hXp : ∀ j, (X j).1 = arcOf x (linePiece 0 (Y j)))
    (hXw : ∀ j, (X j).2.1 = (ext x.2.1 (Y j) c).atNewRoot k (Y j))
    (hXc : ∀ j, EqOn (ch (X j)) (ch x ∘ translate (Y j : ℂ)) (closure half)) {a : ℕ → Stage}
    (ha : ∀ j, Fit .left (X j).2.1 (a j)) (hl : ∀ j, (a j).life = ⊤)
    (hAj : ∀ j, ∃ h, (upPass k .left (us j) h).arc = arcOf (X j) (a j).path) {R : ℕ → ℝ}
    (hR0 : ∀ j, 0 < R j) (hR : Tendsto R atTop atTop)
    (hRa : ∀ j, ∀ z ∈ (a j).path.finiteTrace, R j ≤ ‖z + (Y j : ℂ)‖) :
    Ψ2 k .left g m u (arcOf x (alongRay .left)) ≤
      liminf (fun j => Ψ2 k .left g (m + 1) (us j) (arcOf (X j) (a j).path)) atTop := by
  obtain ⟨g1, g2, g3, l, d, y, ys, e, h1, h2, h3, h4, h5, h6, h7⟩ := end_conv hk hI hr hE hw ht hA hX hY hYt ho
    hXw hXc ha hl hAj hR0 hR hRa
  have hAt := arc_far hI hY hYt hXp hXc (c := fun j => (a j).path) (fun j => ⟨(ha j).walk.sub, (ha j).walk.start⟩) hR hRa
  obtain ⟨N, hN⟩ := eventually_atTop.1 h7
  have hNt : Tendsto (fun j => j + N) atTop atTop := tendsto_add_atTop_nat N
  rw [← liminf_nat_add _ N]
  have h8 := pay_axis2 hk h81 HD hw hg hU hM hb m (hAt.comp hNt) g1 (fun j => g2 (j + N)) (g3.sub hNt) h1
    (h4.comp hNt) h2 h3 (h5.comp hNt) fun j => (hN (j + N) (Nat.le_add_left _ _)).2
  unfold Ψ2
  rw [h6]
  refine h8.trans (le_of_eq (congrArg (fun f => liminf f atTop) (funext fun j => ?_)))
  rw [(hN (j + N) (Nat.le_add_left _ _)).1]
  rfl

end IGBlueprint.Lib.N12_2Fin.BalP

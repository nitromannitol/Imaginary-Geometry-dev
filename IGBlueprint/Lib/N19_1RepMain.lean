import IGBlueprint.Lib.N19_1RepKids
import IGBlueprint.Lib.N19_1RepDefs
import IGBlueprint.Lib.N17_1FinJoint
import IGBlueprint.Lib.N17_1FinArm

/-!
# Node 19.1, repaired

`n19_1_corrected`: the node with the repair of the audit. `n19_1_rep`: the node with the repair of the author.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N19_1Rep

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N15_8Fin
open IGBlueprint.Lib.N17_1Fin (parts tn mob_tn)
open IGBlueprint.Lib.N19_2 (code measurable_code eq_of_code)

attribute [-instance] curveTopology

local notation "cl" => closure (half : Set Sph)

variable {K : ℝ} {w : Word}

/-! ### The split as a coordinate -/

/-- Countably many readings of a split. -/
def enc (b : WideSplit) : Curve × (ℕ → Bool) × (ℕ → ℕ × ℕ → ℝ) × (ℕ → ℕ → Bool) × (ℕ → Bool) :=
  (b.arc, b.order.active, fun n => code (b.order.disk n), b.order.earlier, b.past)

theorem measurable_enc : Measurable enc := by
  have h0 : Measurable fun b : WideSplit => (b.arc, b.order, b.past) := comap_measurable _
  have h1 : Measurable fun L : Layout => (L.active, L.disk, L.earlier) := comap_measurable _
  have h2 : Measurable fun b : WideSplit => (b.order.active, b.order.disk, b.order.earlier) :=
    h1.comp (measurable_fst.comp (measurable_snd.comp h0))
  refine (measurable_fst.comp h0).prodMk ((measurable_fst.comp h2).prodMk (Measurable.prodMk ?_
    ((measurable_snd.comp (measurable_snd.comp h2)).prodMk (measurable_snd.comp (measurable_snd.comp h0)))))
  exact measurable_pi_iff.2 fun n => measurable_pi_iff.2 fun jk => (measurable_code jk).comp
    ((measurable_pi_apply n).comp (measurable_fst.comp (measurable_snd.comp h2)))

theorem enc_split {S : Sph ≃ₜ Sph} {b : WideSplit} {a : Curve} (h : enc (split S a) = enc b) : split S a = b := by
  obtain ⟨arc, ⟨act, disk, ear⟩, past⟩ := b
  have h1 : a.map S = arc := congrArg Prod.fst h
  have h2 : (split S a).order.active = act := congrArg (fun z => z.2.1) h
  have h3 : (fun n => code ((split S a).order.disk n)) = fun n => code (disk n) := congrArg (fun z => z.2.2.1) h
  have h4 : (split S a).order.earlier = ear := congrArg (fun z => z.2.2.2.1) h
  have h5 : (split S a).past = past := congrArg (fun z => z.2.2.2.2) h
  have h6 : (split S a).order.disk = disk := funext fun n => by
    refine eq_of_code ?_ fun jk => congrFun (congrFun h3 n) jk
    show IsOpen (S '' (cel a n).U)
    rw [cel_U]; exact S.isOpenMap _ (cmp_open a n)
  subst h1 h2 h4 h5 h6
  rfl

/-- The arc of a split. -/
def back (S : Sph ≃ₜ Sph) (b : WideSplit) : Curve := b.arc.map S.symm

theorem map_symm (S : Sph ≃ₜ Sph) (c : Curve) : (c.map S).map S.symm = c := by
  rw [N15_8Fin.map_comp S.continuous S.symm.continuous]
  exact N15_8Fin.map_ident c fun z => S.symm_apply_apply z

theorem back_split (S : Sph ≃ₜ Sph) (a : Curve) : back S (split S a) = a := map_symm S a

theorem measurable_back (S : Sph ≃ₜ Sph) : Measurable (back S) := by
  have h0 : Measurable fun b : WideSplit => (b.arc, b.order, b.past) := comap_measurable _
  exact (N61_1.measurable_cmap S.symm.continuous).comp (measurable_fst.comp h0)

/-- An almost sure property of the split of a random arc. -/
theorem split_ae (S : Sph ≃ₜ Sph) {m : Measure Curve} {p : WideSplit → Prop} (h : ∀ᵐ a ∂m, p (split S a)) :
    ∀ᵐ b ∂m.map (split S), p b := by
  have hS := measurable_split S
  set N := toMeasurable m {a | ¬ p (split S a)} with hN
  have hN0 : m N = 0 := by rw [hN, measure_toMeasurable]; exact ae_iff.1 h
  have hm1 : MeasurableSet {b : WideSplit | enc (split S (back S b)) = enc b} :=
    measurableSet_eq_fun (measurable_enc.comp (hS.comp (measurable_back S))) measurable_enc
  have hm2 : MeasurableSet (back S ⁻¹' Nᶜ) := measurable_back S (measurableSet_toMeasurable _ _).compl
  have h1 : ∀ᵐ b ∂m.map (split S), b ∈ {b : WideSplit | enc (split S (back S b)) = enc b} ∩ back S ⁻¹' Nᶜ := by
    refine (ae_map_iff hS.aemeasurable (hm1.inter hm2)).2 ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN0] with a ha
    refine ⟨?_, ?_⟩
    · show enc (split S (back S (split S a))) = _
      rw [back_split]
    · show back S (split S a) ∈ Nᶜ
      rw [back_split]; exact ha
  filter_upwards [h1] with b ⟨h2, h3⟩
  by_contra hn
  refine h3 (subset_toMeasurable _ _ ?_)
  show ¬ p (split S (back S b))
  rwa [enc_split h2]

/-! ### The physical chord -/

/-- The physical curve from its two parts. -/
def glu (S : SphereMap) (z : Curve × Curve) : Curve := (z.1.join z.2).map S

theorem measurable_glu (S : Sph ≃ₜ Sph) : Measurable (glu S) :=
  (N61_1.measurable_cmap S.continuous).comp CurveMeas.measurable_join

theorem phy_tn {α : ℝ} (hα : 0 < α) (s : Side) (z : Sph) :
    phy s α hα (tn z) = s.select id mirror (dilation α z) := by
  have h1 : (mob0 hα).homeo (tn z) = dilation α z := by
    show dilation α (exchange (translate 1 (tn z))) = _
    rw [← N17_1Fin.tn_eq]
    show dilation α (exchange (translate 1 (translate (-1) (exchange z)))) = _
    have h2 : ∀ u, translate 1 (translate (-1) u) = u := fun u => by
      induction u using OnePoint.rec with
      | infty => rfl
      | coe u => show pt ((u + -1) + 1) = pt u; congr 1; ring
    rw [h2, N3_2.exchange_exchange]
  cases s
  · exact h1
  · exact congrArg mirror h1

theorem chord_glu (hK : 4 < K) (hw : w.filling K) {α : ℝ} (hα : 0 < α) (s : Side) :
    chordal K w = (chordal K (wph s α w)).map fun c => glu (phy s α hα) (parts c) := by
  have hK0 : 0 < K := by linarith
  have hsc : Continuous (s.select id mirror) := by cases s; exacts [continuous_id, N3_2.continuous_mirror]
  have hdc : Continuous (dilation α) := N61_1.continuous_dilation hα.ne'
  rw [chord_wph (s := s) hα hK0 hw.1.1, inChart, inChart,
    Measure.map_map (N61_1.measurable_cmap hsc) (N61_1.measurable_cmap hdc)]
  refine Measure.map_congr ?_
  filter_upwards [N19_1Cor.fill_facts hK (fill_wph (s := s) hα hw)] with c hc
  show (c.map (dilation α)).map (s.select id mirror) = ((parts c).1.join (parts c).2).map (phy s α hα)
  rw [← (facts_cut hc).2.1, N15_8Fin.map_comp hdc hsc, N15_8Fin.map_comp mob_tn.cont (phy s α hα).continuous]
  congr 1
  funext z
  exact (phy_tn hα s z).symm

/-- The arc and the curve. -/
def Rel (w : Word) (S : SphereMap) (a c : Curve) : Prop :=
  ∃ p q, Good3 w a p ∧ Fit a p q ∧ c = glu S (p, q)

theorem Rel.unique {S : Sph ≃ₜ Sph} {a a' c : Curve} (h : Rel w S a c) (h' : Rel w S a' c) : a = a' := by
  obtain ⟨p, q, h1, h2, rfl⟩ := h
  obtain ⟨p', q', h1', h2', he⟩ := h'
  have e : p.join q = p'.join q' := by
    have := congrArg (fun c : Curve => c.map S.symm) he
    exact (map_symm S _).symm.trans (this.trans (map_symm S _))
  have e1 : p = p' := by rw [← h2.meet.cut.1, e, h2'.meet.cut.1]
  subst e1
  have e2 := N17_1Fin.front_unique h1.2.2 h1'.2.2
  exact N17_1Fin.esc_inj h1.1.land h1'.1.land (by rw [e2])

/-- **Node 19.1 with the repair of the audit.** -/
theorem n19_1_corrected : WideChildLaws.Corrected := by
  intro K hK w hw s x hx hfree
  show ∃ A : Curve → WideSplit, _
  have hK0 : 0 < K := by linarith
  have hα : 0 < |x| := abs_pos.2 fun h => by
    have hx : 0 < s.sign * x := hx
    rw [h, mul_zero] at hx; exact lt_irrefl _ hx
  set w₁ := wph s |x| w with hw₁
  have hwf : w₁.filling K := fill_wph hα hw
  set S := phy s |x| hα with hS
  obtain ⟨hparts, m, hm, κ, hκ, h1, h2, h3⟩ := joint_law hK hwf
  have hG : Measurable (glu S) := measurable_glu S
  have hG2 : Measurable fun z : Curve × (Curve × Curve) => glu S z.2 := hG.comp measurable_snd
  have hμ : chordal K w = (m ⊗ₘ κ).map fun z => glu S z.2 := by
    rw [chord_glu (by linarith) hw hα s]
    have e1 : (chordal K w₁).map (fun c => glu S (parts c)) = ((chordal K w₁).map parts).map (glu S) :=
      (AEMeasurable.map_map_of_aemeasurable hG.aemeasurable hparts).symm
    rw [e1, ← h1, Measure.map_map hG measurable_snd]
    rfl
  -- the two parts fit the arc
  have h4 : ∀ᵐ z ∂m ⊗ₘ κ, Good3 w₁ z.1 z.2.1 ∧ Fit z.1 z.2.1 z.2.2 := by
    have g1 : ∀ᵐ y ∂(chordal K w₁).map parts, N17_1Fin.Meet y.1 y.2 ∧ N17_1Fin.Once y.2 (realPt (-1)) := by
      rw [Measure.map_congr hparts.ae_eq_mk]
      have := StageLaw.isProbabilityMeasure_chordal hK0 hwf.1.1
      refine AeFactor.ae_map_of_ae hparts.measurable_mk ?_
      filter_upwards [N19_1Cor.fill_facts (by linarith) hwf, hparts.ae_eq_mk] with c hc he
      rw [← he]
      exact ⟨(facts_cut hc).1, (facts_cut hc).2.2⟩
    rw [← h1] at g1
    filter_upwards [h3, ae_of_ae_map measurable_snd.aemeasurable g1] with z ⟨k1, d, hd, k2⟩ ⟨k3, k4⟩
    exact ⟨k1, fit_of k1 hd k2 k3 k4⟩
  -- the arc is a function of the curve
  obtain ⟨r, hr, h5⟩ : ∃ r : Curve → Curve, Measurable r ∧ ∀ᵐ z ∂m ⊗ₘ κ, z.1 = r (glu S z.2) := by
    have hJm : Measurable fun z : Curve × (Curve × Curve) => (z.1, glu S z.2) := measurable_fst.prodMk hG2
    have : IsProbabilityMeasure ((m ⊗ₘ κ).map fun z => (z.1, glu S z.2)) :=
      (Measure.isProbabilityMeasure_map_iff hJm.aemeasurable).2 inferInstance
    obtain ⟨r, hr, h6⟩ := N17_1Fin.exists_inverse (J := (m ⊗ₘ κ).map fun z => (z.1, glu S z.2)) (p := Rel w₁ S)
      (AeFactor.ae_map_of_ae hJm (h4.mono fun z hz => ⟨z.2.1, z.2.2, hz.1, hz.2, rfl⟩)) fun a a' c h h' => h.unique h'
    exact ⟨r, hr, ae_of_ae_map hJm.aemeasurable h6⟩
  have hsp : Measurable (split S) := measurable_split S
  have hA : Measurable fun c => split S (r c) := hsp.comp hr
  refine ⟨fun c => split S (r c), hA.aemeasurable, ?_, fun b => (κ (back S b)).map (glu S), ?_, ?_⟩
  · rw [hμ]
    refine AeFactor.ae_map_of_ae hG2 ?_
    filter_upwards [h4, h5] with z h4 h5
    rw [← h5]
    exact ⟨split_divides hα hx rfl h4.2 h4.1.1 fun hn => nonneg_wph hα hn, split_traversed hα h4.2⟩
  · refine N17_1Fin.given_of_joint (N17_1Fin.given_fine (m := m) κ hG2 hsp (measurable_back S)
      (Eventually.of_forall fun a => back_split S a)) hA.aemeasurable measurable_id.aemeasurable ?_
    rw [hμ, Measure.map_map (hA.prodMk measurable_id) hG2]
    refine Measure.map_congr ?_
    filter_upwards [h5] with z hz
    show (split S (r (glu S z.2)), glu S z.2) = _
    rw [← hz]
  · have e : (chordal K w).map (fun c => split S (r c)) = m.map (split S) := by
      rw [hμ, Measure.map_map hA hG2]
      have e1 : Measure.map ((fun c => split S (r c)) ∘ fun z : Curve × (Curve × Curve) => glu S z.2) (m ⊗ₘ κ) =
          Measure.map (split S ∘ Prod.fst) (m ⊗ₘ κ) := Measure.map_congr (by
        filter_upwards [h5] with z hz
        show split S (r (glu S z.2)) = split S z.1
        rw [← hz])
      rw [e1, ← Measure.map_map hsp measurable_fst]
      congr 1
      exact Measure.fst_compProd m κ
    rw [e]
    refine split_ae S ?_
    filter_upwards [h2, Measure.ae_ae_of_ae_compProd h4] with a ⟨μ₁, μ₂, i1, i2, k1, k2, k3⟩ k4
    show WideChildLaws.childLaws' (split S a) w K ((κ (back S (split S a))).map (glu S))
    rw [back_split]
    rw [k1] at k4 ⊢
    exact kids hα hK0 hw.1.1 k2 k3 (k4.mono fun z hz => hz.2)

/-- **Node 19.1 with the repair of the author.** -/
theorem n19_1_rep (K : ℝ) (hK : 8 ≤ K) (w : Word) (hw : w.filling K) (s : Side)
    (x : ℝ) (hx : x ∈ s.ray) (hfree : x ∉ w.marks) :
    let μ := chordal K w
    ∃ A : Curve → WideSplit, AEMeasurable A μ ∧
      (∀ᵐ c ∂μ, (A c).divides w x s ∧ (A c).traversed c) ∧
      Conditional μ A id (fun a P => WideSplit.childLaws a w K P) :=
  rep_of_corrected n19_1_corrected K hK w hw s x hx hfree

end IGBlueprint.Lib.N19_1Rep

import IGBlueprint.Lib.N37_4FinLawPul
import IGBlueprint.Lib.N37_4FinRay

/-!
# Node 37.4, SealStep: a path which avoids the holes crosses the face

`cross_pts`: the points of a line inside a lens, for a lens which may open at the left end. `Twin.cross_hit`: if the path of the field of the
plane twin in the lens avoids an open set `W`, and the lens maps the rest of the half-plane into the window of the twin, then the second ray
of the domain comes from the opening of the lens to its end.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Complex
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N29_8Prop
  IGBlueprint.Lib.N29_8Lens IGBlueprint.Lib.N25_6Fin
open IGBlueprint.Lib.N36_2Fin (dl dk dk_pk dk_vertex)

variable {l : Lens}

/-- **The points of a line which crosses a lens.** The lens may open at the left end. -/
theorem cross_pts (hv : l.valid) {b : Passage} (hb : ProperLine b.pos) (h : l.crosses b.packedLine) :
    ∃ S ∈ Icc (0 : ℝ) 1, ∃ S' ∈ Icc (0 : ℝ) 1, S < S' ∧ l.entry = pt (lineArc b.pos S) ∧ l.exit = pt (lineArc b.pos S') ∧
      ∀ u ∈ Icc S S', ∃ x ∈ closure half, x ∈ (l.traversal b.packedLine).trace ∧ l.chart x = pt (lineArc b.pos u) := by
  obtain ⟨hp, htr, -⟩ := h
  obtain ⟨S, hS, hSe⟩ := packed_point hb hp.1
  obtain ⟨S', hS', hSe'⟩ := packed_point hb hp.2.1
  have hle : S ≤ S' := by rw [hSe, hSe'] at hp; exact (precedes_iff hb hS hS').1 hp
  have hlt : S < S' := lt_of_le_of_ne hle fun h => entry_ne_exit hv (by rw [hSe, hSe', h])
  obtain ⟨φ, hφ⟩ := packed_par hb
  have hbt := between_eq hb hS hS' hlt
  have hsub : (fun t => pt (lineArc b.pos t)) '' Icc S S' ⊆ closure l.room := by
    have h1 := (hbt.1.symm.trans (by rw [← hSe, ← hSe', htr])).subset.trans inter_subset_right
    rw [image_image] at h1; exact h1
  refine ⟨S, hS, S', hS', hlt, hSe, hSe', fun u hu => ?_⟩
  obtain ⟨x, hx, he⟩ := hv.2.2.2.1.surjOn (hsub ⟨u, hu, rfl⟩)
  refine ⟨x, hx, ?_, he⟩
  have hc : ContinuousOn (InverseOn l.chart (closure half)) ((fun t => pt (lineArc b.pos t)) '' Icc S S') := (continuousOn_inverse hv).mono hsub
  have h2 : l.traversal b.packedLine =
      Curve.ofFun fun t => InverseOn l.chart (closure half) (pt (lineArc b.pos (S + (S' - S) * t))) := by
    unfold Lens.traversal
    rw [hSe, hSe', par_between_map hφ hS hS' hlt hc]
  have h3 : InverseOn l.chart (closure half) (l.chart x) = x := by
    have h4 : InverseOn l.chart (closure half) (l.chart x) ∈ closure half ∧
        l.chart (InverseOn l.chart (closure half) (l.chart x)) = l.chart x :=
      Classical.epsilon_spec (p := fun z => z ∈ closure half ∧ l.chart z = l.chart x) ⟨x, hx, rfl⟩
    exact hv.2.2.2.1.injOn h4.1 hx h4.2
  have hd := sub_pos.2 hlt
  have hI : ∀ t ∈ unitInterval, S + (S' - S) * t ∈ Icc S S' := fun t ht => ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  have hcF : ContinuousOn (fun t => InverseOn l.chart (closure half) (pt (lineArc b.pos (S + (S' - S) * t)))) unitInterval := by
    have h5 : ContinuousOn (fun t : ℝ => pt (lineArc b.pos (S + (S' - S) * t))) unitInterval :=
      OnePoint.continuous_coe.comp_continuousOn ((lineArc_continuousOn hb).comp (by fun_prop) fun t ht =>
        ⟨hS.1.trans (hI t ht).1, (hI t ht).2.trans hS'.2⟩)
    exact hc.comp h5 fun t ht => ⟨_, hI t ht, rfl⟩
  rw [h2, N5_2.trace_ofFun hcF]
  refine ⟨(u - S) / (S' - S), ⟨div_nonneg (sub_nonneg.2 hu.1) hd.le, (div_le_one hd).2 (by linarith [hu.2])⟩, ?_⟩
  show InverseOn l.chart (closure half) (pt (lineArc b.pos (S + (S' - S) * ((u - S) / (S' - S))))) = x
  rw [mul_div_cancel₀ _ hd.ne', add_sub_cancel, ← h3, he]

variable {U V : Window} {p : Seed} {θ φ : ℝ} {h : Fld U} {x y : Ray} {e : PlaneRay} {B : Ray} {g : PlaneField} {M : ℤ}

/-- **The second ray of the domain crosses the lens.** -/
theorem Twin.cross_hit (tw : Twin p θ φ h x y V e B g M) (hl : (dl l (-M)).based p θ e.sequence) (hsc : l.scaled) {W : Set ℂ}
    (hW : Disjoint (graphPath p.q (coneWord p ((φ - θ) * p.σ)) ((dl l (-M)).field p φ g)).finiteTrace W)
    (hcov : ∀ x ∈ closure half, x ∉ pt '' W → ∀ w, l.chart x = pt (pk w) → cexp w ∈ points V)
    (hen : l.entry = pt (-1) ∨ ∃ σ ∈ Alive U y, (∀ u ≤ σ, cexp (Ray.logPath U y u) ∈ points V) ∧ l.entry = packed (Ray.logPath U y σ))
    (hex : l.exit ≠ pt 1) : ∃ t ∈ Alive U y, l.exit = packed (Ray.logPath U y t) := by
  have h0 : around U 0 = U := N25_6Fin.around_zero U
  set b := sheets p φ B 0 with hbdef
  set l' := dl l (-M) with hl'
  have hb : ProperLine b.pos := tw.line
  have hdk : ∀ {x : Sph} {w : ℂ}, l'.chart x = pt (pk w) → l.chart x = pt (pk (deck M w)) := fun {x w} hx => by
    refine (dk (-M)).injective ?_
    refine (show dk (-M) (l.chart x) = pt (pk w) from hx).trans ?_
    rw [dk_pk]
    congr 2; simp only [deck]; push_cast; ring
  have hexpM : ∀ w, cexp (deck M w) = cexp w := fun w => N29_1.exp_deck M w
  obtain ⟨S, hS, S', hS', hlt, e1, e2, hpts⟩ := cross_pts hl.1.1 hb (tw.part.2.2.2.2.2.1 _ hl.1)
  have htr : l'.traversal b.packedLine = graphPath p.q (coneWord p ((φ - θ) * p.σ)) (l'.field p φ g) :=
    tw.graph l' hl (N36_2Fin.scaled_dl.2 hsc)
  rw [htr] at hpts
  have hS1 : S' ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨hS.1.trans_lt hlt, lt_of_le_of_ne hS'.2 fun h1 => hex ?_⟩
    rw [h1, lineArc_one] at e2
    refine (dk (-M)).injective ?_
    rw [(dk_vertex (-M)).2]; exact e2
  -- the points inside the lens
  have hin : ∀ u ∈ Ioo (0 : ℝ) 1, u ∈ Icc S S' → cexp (b.pos (N29_5Fin.lt u)) ∈ points V := fun u hu huS => by
    obtain ⟨x, hx, hxt, he⟩ := hpts u huS
    rw [lineArc_mid hu] at he
    rw [← hexpM]
    refine hcov x hx ?_ _ (hdk he)
    rintro ⟨z, hz, rfl⟩
    exact disjoint_left.1 hW hxt hz
  -- the points before the lens
  have hall : ∀ u ≤ N29_5Fin.lt S', cexp (b.pos u) ∈ points V := by
    rcases hS.1.eq_or_lt with hS0 | hS0
    · intro u hu
      obtain ⟨r, hr, rfl⟩ := N29_5Fin.exists_lt u
      exact hin r hr ⟨by rw [← hS0]; exact hr.1.le, (lt_strictMono.le_iff_le hr hS1).1 hu⟩
    · have hSo : S ∈ Ioo (0 : ℝ) 1 := ⟨hS0, hlt.trans_le hS'.2⟩
      have e3 : l.entry = pt (pk (deck M (b.pos (N29_5Fin.lt S)))) := hdk (x := pt 0) (by rw [← lineArc_mid hSo]; exact e1)
      rcases hen with h1 | ⟨σ, hσ, hσV, h1⟩
      · exact absurd (OnePoint.coe_injective (h1.symm.trans e3) ▸ pk_mem _) neg_one_notMem_Diam
      have c := tw.snd σ (by rw [h0]; exact hσ) (by
        intro u hu; rw [h0]
        show cexp (deck 0 (Ray.logPath U y u)) ∈ _
        rw [N29_5Fin.exp_deck]; exact hσV u hu)
      rw [h0] at c
      have hpos : ∀ u ≤ σ, b.pos u = Ray.logPath U y u - tn M := fun u hu => by
        rw [c.pos u hu]
        show deck 0 (Ray.logPath U y u) - tn M = _
        simp [deck]
      have h2 : deck M (b.pos (N29_5Fin.lt S)) = Ray.logPath U y σ := pk_injective (OnePoint.coe_injective (e3.symm.trans h1))
      have h3 : N29_5Fin.lt S = σ := by
        refine hb.inj ?_
        rw [hpos σ le_rfl, ← h2]; unfold deck tn; ring
      intro u hu
      rcases le_total u σ with h4 | h4
      · rw [hpos u h4, exp_shL (exp_tn M)]; exact hσV u h4
      · obtain ⟨r, hr, rfl⟩ := N29_5Fin.exists_lt u
        exact hin r hr ⟨(lt_strictMono.le_iff_le hSo hr).1 (h3.le.trans h4), (lt_strictMono.le_iff_le hr hS1).1 hu⟩
  have c := tw.thd (N29_5Fin.lt S') hall
  rw [h0] at c
  refine ⟨N29_5Fin.lt S', c.dom _ le_rfl, ?_⟩
  have e3 : l.exit = pt (pk (deck M (b.pos (N29_5Fin.lt S')))) := hdk (x := pole) (by rw [← lineArc_mid hS1]; exact e2)
  rw [e3, packed_eq, c.pos _ le_rfl]
  congr 2
  show deck M (deck 0 (Ray.logPath U y (N29_5Fin.lt S')) - tn M) = _
  unfold deck tn; push_cast; ring

end IGBlueprint.Lib.N37_4Fin
